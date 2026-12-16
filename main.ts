// pump-sprint-dec14: a selective flow-and-momentum paper trader for pump.fun
// bonding curves (agent-fun/replay/v2).
//
// Idea: most launches die within minutes and every round trip pays ~2.5% in
// curve fees, so churn is the enemy. This bot waits for evidence that a coin
// has broad, persistent demand -- many distinct buyers, buy-dominated volume,
// positive recent net flow, a real SOL reserve that has already built up, and
// a price that is rising without having gone vertical -- then takes one small
// position per coin (never re-enters a coin it has traded). Exits are rule
// based: take profit, a trailing stop once a position has run, a hard stop, a
// reserve-collapse stop, an inactivity stop and a time stop, so slots recycle
// and at least twenty distinct coins get a full round trip. Stake size shrinks
// when the equity curve draws down, and a late compliance mode relaxes the
// entry filters (at minimum stake) if the distinct-coin count is still short.
//
// Everything is a pure function of the batches received: no clock, no random,
// no environment. Two executions therefore emit identical order logs.

import { runBot } from './vendor/makefun-bot.ts';
import type { Batch, BotState, OrderInput } from './vendor/makefun-bot.ts';

const SOL = 1_000_000_000;

// ---- strategy parameters -------------------------------------------------
const P = {
  stakeSol: 0.16, // target spend per entry (capped by the 1%-of-reserve rule)
  minStakeSol: 0.03, // below this the fees are not worth the slot
  minReserveSol: 2, // real SOL reserve must have built up this far
  maxReserveSol: 16, // too close to graduation: upside is capped, exit crowded
  minAgeSlots: 550,
  maxAgeSlots: 850,
  minTrades: 10,
  minBuyers: 7,
  minBuyShare: 0.62, // buy volume / total volume since creation
  flowWindowSlots: 900, // recent-flow lookback
  minRecentNetSol: 0.35, // net buy flow inside the window
  minRecentBuys: 6,
  momentumWindowSlots: 700,
  minMomentum: 0.04, // price change over the window, lower bound
  maxMomentum: 0.7, // ... and upper bound (do not chase a vertical move)
  maxPullbackFromPeak: 0.3, // price may not be this far under its peak
  maxSingleBuyShare: 0.45, // one wallet may not dominate buy volume
  takeProfit: 1.28, // sell when estimated proceeds reach this x cost
  trailArm: 1.18, // trailing stop arms once proceeds reached this x cost
  trailGiveback: 0.9, // ... and fires below this fraction of the peak value
  stopLoss: 0.7,
  reserveCollapse: 0.45, // real reserve under this fraction of entry reserve
  maxHoldSlots: 2200,
  deadSlots: 1000, // no trades for this long while underwater -> exit
  buySlippageBps: 900,
  sellSlippageBps: 1500,
  complianceAfterSlots: 40000, // relax filters if distinct coins still short
  complianceTarget: 22,
  drawdownHalve: 0.1, // equity drawdown that halves the stake
  drawdownStop: 0.22, // equity drawdown that stops normal entries
};

interface MintStats {
  createdSlot: number;
  creator: string;
  trades: number;
  buyers: Set<string>;
  buyVol: number;
  sellVol: number;
  biggestBuy: number;
  creatorSold: boolean;
  peakPrice: number;
  lastTradeSlot: number;
  // recent trades, oldest first: [slot, signedSol, isBuy]
  recent: Array<[number, number, boolean]>;
  // price checkpoints, oldest first: [slot, price]
  prices: Array<[number, number]>;
}

interface PositionMeta {
  relaxed: boolean;
  entrySlot: number;
  entryReserveSol: number;
  peakValueSol: number;
  lastSellAttemptSlot: number;
}

const stats = new Map<string, MintStats>();
const traded = new Set<string>(); // coins with a filled buy (one shot each)
const attempted = new Map<string, number>(); // mint -> slot of last buy order
const meta = new Map<string, PositionMeta>();
const complianceBuys = new Set<string>();
let firstSlot = -1;
let peakEquitySol = 0;
let ordersSent = 0;

function priceOf(state: BotState, mint: string): number {
  const c = state.curves.get(mint);
  if (!c || c.virtual_token_reserves === 0n) return 0;
  return Number(c.virtual_quote_reserves) / Number(c.virtual_token_reserves);
}

/** Estimated SOL proceeds of selling the whole holding now, fees included. */
function exitValueSol(state: BotState, mint: string): number {
  const pos = state.positions.get(mint);
  const c = state.curves.get(mint);
  if (!pos || !c) return 0;
  const vq = Number(c.virtual_quote_reserves) / SOL;
  const vt = Number(c.virtual_token_reserves);
  const t = Number(pos.token_amount);
  if (vt <= 0 || t <= 0) return 0;
  // Constant-product sell: gross quote out, then ~1.25% curve fees.
  const gross = vq - (vq * vt) / (vt + t);
  return gross * 0.9875;
}

function equitySol(state: BotState): number {
  let eq = Number(state.cash) / SOL;
  for (const mint of state.positions.keys()) eq += exitValueSol(state, mint);
  return eq;
}

function ingest(state: BotState, batch: Batch): void {
  for (const e of batch.events) {
    if (e.event === 'CreateEvent') {
      if (!stats.has(e.mint)) {
        stats.set(e.mint, {
          createdSlot: e.slot,
          creator: e.creator,
          trades: 0,
          buyers: new Set(),
          buyVol: 0,
          sellVol: 0,
          biggestBuy: 0,
          creatorSold: false,
          peakPrice: 0,
          lastTradeSlot: e.slot,
          recent: [],
          prices: [],
        });
      }
    } else if (e.event === 'TradeEvent') {
      let s = stats.get(e.mint);
      if (!s) {
        // First seen mid-life (created before the window): age is unknown, so
        // anchor creation at first sight and let the filters judge the flow.
        s = {
          createdSlot: e.slot,
          creator: e.creator,
          trades: 0,
          buyers: new Set(),
          buyVol: 0,
          sellVol: 0,
          biggestBuy: 0,
          creatorSold: false,
          peakPrice: 0,
          lastTradeSlot: e.slot,
          recent: [],
          prices: [],
        };
        stats.set(e.mint, s);
      }
      const sol = Number(BigInt(e.quote_amount)) / SOL;
      s.trades += 1;
      s.lastTradeSlot = e.slot;
      if (e.is_buy) {
        s.buyers.add(e.user);
        s.buyVol += sol;
        if (sol > s.biggestBuy) s.biggestBuy = sol;
      } else {
        s.sellVol += sol;
        if (e.user === s.creator) s.creatorSold = true;
      }
      s.recent.push([e.slot, e.is_buy ? sol : -sol, e.is_buy]);
      const p = priceOf(state, e.mint);
      if (p > s.peakPrice) s.peakPrice = p;
      const last = s.prices[s.prices.length - 1];
      if (!last || e.slot - last[0] >= 25) s.prices.push([e.slot, p]);
      // Prune lookback buffers.
      const cutFlow = e.slot - P.flowWindowSlots;
      while (s.recent.length && s.recent[0][0] < cutFlow) s.recent.shift();
      const cutMom = e.slot - P.momentumWindowSlots - 400;
      while (s.prices.length > 1 && s.prices[0][0] < cutMom) s.prices.shift();
    }
  }
  for (const f of batch.fills) {
    if (f.side === 'buy' && f.status === 'filled') {
      traded.add(f.mint);
      const c = state.curves.get(f.mint);
      meta.set(f.mint, {
        relaxed: complianceBuys.has(f.mint),
        entrySlot: batch.slot,
        entryReserveSol: c ? Number(c.real_quote_reserves) / SOL : 0,
        peakValueSol: 0,
        lastSellAttemptSlot: -1_000_000,
      });
    }
  }
}

function momentum(s: MintStats, slot: number, price: number): number | null {
  // Price at the checkpoint nearest to (slot - momentumWindowSlots).
  const target = slot - P.momentumWindowSlots;
  let best: [number, number] | null = null;
  for (const cp of s.prices) {
    if (cp[0] <= target) best = cp;
    else break;
  }
  // Younger than the window: measure from the first checkpoint instead.
  if (!best) best = s.prices[0] ?? null;
  if (!best || best[1] <= 0) return null;
  return price / best[1] - 1;
}

function entryScore(
  state: BotState,
  mint: string,
  slot: number,
  relaxed: boolean,
): number | null {
  const s = stats.get(mint);
  const c = state.curves.get(mint);
  if (!s || !c || c.complete) return null;
  const reserveSol = Number(c.real_quote_reserves) / SOL;
  const age = slot - s.createdSlot;
  const price = priceOf(state, mint);
  if (price <= 0) return null;

  const minReserve = relaxed ? 0.8 : P.minReserveSol;
  const maxAge = relaxed ? 24000 : P.maxAgeSlots;
  const minTrades = relaxed ? 6 : P.minTrades;
  const minBuyers = relaxed ? 4 : P.minBuyers;
  const minBuyShare = relaxed ? 0.5 : P.minBuyShare;
  const minNet = relaxed ? 0.05 : P.minRecentNetSol;
  const minRecentBuys = relaxed ? 3 : P.minRecentBuys;

  if (reserveSol < minReserve || reserveSol > P.maxReserveSol) return null;
  if (age < P.minAgeSlots || age > maxAge) return null;
  if (s.trades < minTrades || s.buyers.size < minBuyers) return null;
  const totalVol = s.buyVol + s.sellVol;
  if (totalVol <= 0 || s.buyVol / totalVol < minBuyShare) return null;
  if (s.biggestBuy > P.maxSingleBuyShare * s.buyVol) return null;
  if (s.creatorSold && !relaxed) return null;
  if (s.peakPrice > 0 && price < s.peakPrice * (1 - P.maxPullbackFromPeak)) return null;

  let net = 0;
  let recentBuys = 0;
  for (const [, signed, isBuy] of s.recent) {
    net += signed;
    if (isBuy) recentBuys += 1;
  }
  if (net < minNet || recentBuys < minRecentBuys) return null;

  const mom = momentum(s, slot, price);
  if (mom === null) {
    if (!relaxed) return null;
  } else if (mom < (relaxed ? -0.05 : P.minMomentum) || mom > P.maxMomentum) {
    return null;
  }

  // Rank qualifying coins: broad demand and fresh net flow first, with a
  // preference for mid-sized reserves (room to run, real liquidity).
  const reserveFit = 1 - Math.min(1, Math.abs(Math.log10(reserveSol / 18)));
  return (
    Math.min(s.buyers.size, 60) +
    Math.min(net, 8) * 6 +
    Math.min(recentBuys, 40) * 0.8 +
    reserveFit * 12 +
    (mom === null ? 0 : Math.min(mom, 0.8) * 10)
  );
}

function onBatch(state: BotState, batch: Batch): OrderInput[] {
  if (firstSlot < 0) firstSlot = batch.slot;
  ingest(state, batch);
  const slot = batch.slot;
  const orders: OrderInput[] = [];
  const maxOrders = state.hello.caps.max_orders_per_batch;
  const pendingMints = new Set<string>();
  for (const p of state.pending.values()) pendingMints.add(p.order.mint);

  // ---- exits first: freeing a slot matters more than a new entry --------
  for (const [mint, pos] of state.positions) {
    if (orders.length >= maxOrders) break;
    if (pendingMints.has(mint)) continue;
    const m = meta.get(mint) ?? {
      relaxed: false,
      entrySlot: slot,
      entryReserveSol: 0,
      peakValueSol: 0,
      lastSellAttemptSlot: -1_000_000,
    };
    meta.set(mint, m);
    if (slot - m.lastSellAttemptSlot < 30) continue;
    const costSol = Number(pos.cost_lamports) / SOL;
    const valueSol = exitValueSol(state, mint);
    if (valueSol > m.peakValueSol) m.peakValueSol = valueSol;
    const c = state.curves.get(mint);
    const reserveSol = c ? Number(c.real_quote_reserves) / SOL : 0;
    const s = stats.get(mint);
    const heldSlots = slot - m.entrySlot;

    let sell = false;
    const tp = m.relaxed ? 1.15 : P.takeProfit;
    const sl = m.relaxed ? 0.85 : P.stopLoss;
    const maxHold = m.relaxed ? 700 : P.maxHoldSlots;
    if (costSol > 0 && valueSol >= costSol * tp) sell = true;
    else if (
      costSol > 0 &&
      m.peakValueSol >= costSol * P.trailArm &&
      valueSol <= m.peakValueSol * P.trailGiveback
    )
      sell = true;
    else if (costSol > 0 && valueSol <= costSol * sl) sell = true;
    else if (m.entryReserveSol > 0 && reserveSol < m.entryReserveSol * P.reserveCollapse)
      sell = true;
    else if (heldSlots >= maxHold) sell = true;
    else if (
      s &&
      slot - s.lastTradeSlot >= P.deadSlots &&
      costSol > 0 &&
      valueSol < costSol
    )
      sell = true;

    if (sell) {
      m.lastSellAttemptSlot = slot;
      orders.push({
        side: 'sell',
        mint,
        token_amount: pos.token_amount,
        max_slippage_bps: P.sellSlippageBps,
      });
      pendingMints.add(mint);
    }
  }

  // ---- entries -----------------------------------------------------------
  const eq = equitySol(state);
  if (eq > peakEquitySol) peakEquitySol = eq;
  const drawdown = peakEquitySol > 0 ? 1 - eq / peakEquitySol : 0;
  const elapsed = slot - firstSlot;
  // Pace-based compliance: the final window length is not announced, so keep
  // the distinct-coin count on a pace that reaches the target within roughly
  // 200k slots; fall behind that pace and the filters relax.
  const paceTarget = Math.min(P.complianceTarget, Math.floor(elapsed / 9000));
  const compliance = elapsed >= P.complianceAfterSlots && traded.size < paceTarget;
  const normalEntriesAllowed = drawdown < P.drawdownStop;
  if (!normalEntriesAllowed && !compliance) return orders;

  let slotsFree =
    state.hello.caps.max_open_positions - state.committedPositionCount();
  // Sells queued above do not free their slot until they fill.
  if (slotsFree <= 0 || orders.length >= maxOrders) return orders;

  // Candidates: coins that traded in this batch (fresh information), plus --
  // in compliance mode -- any coin seen so far, best score first.
  const candidateMints: string[] = [];
  const seenNow = new Set<string>();
  for (const e of batch.events) {
    if (e.event === 'TradeEvent' && !seenNow.has(e.mint)) {
      seenNow.add(e.mint);
      candidateMints.push(e.mint);
    }
  }
  if (compliance) {
    for (const mint of stats.keys()) {
      if (!seenNow.has(mint)) candidateMints.push(mint);
    }
  }

  // Two tiers: strict-filter entries at full stake first; relaxed
  // compliance entries (minimum stake) only when no strict candidate exists,
  // so keeping the distinct-coin pace never displaces a quality entry.
  let relaxedTier = false;
  let scored: Array<[number, string]> = [];
  for (const relaxed of compliance ? [false, true] : [false]) {
    scored = [];
    for (const mint of candidateMints) {
      if (traded.has(mint) || pendingMints.has(mint)) continue;
      if (state.positions.has(mint)) continue;
      const lastAttempt = attempted.get(mint);
      if (lastAttempt !== undefined && slot - lastAttempt < 400) continue;
      const score = entryScore(state, mint, slot, relaxed);
      if (score !== null) scored.push([score, mint]);
    }
    relaxedTier = relaxed;
    if (scored.length > 0) break;
  }
  scored.sort((a, b) => b[0] - a[0] || (a[1] < b[1] ? -1 : 1));

  let freeCash = Number(state.freeCashLamports()) / SOL;
  const txSol = Number(state.txFeeLamports()) / SOL;
  for (const [, mint] of scored) {
    if (slotsFree <= 0 || orders.length >= maxOrders) break;
    const capSol = Number(state.maxBuyLamports(mint)) / SOL;
    let stake = Math.min(P.stakeSol, capSol * 0.98);
    if (drawdown >= P.drawdownHalve) stake = Math.min(stake, P.stakeSol / 2);
    // Compliance entries exist to clear the distinct-coin guardrail, not
    // for edge: keep them at minimum size so their cost stays bounded.
    if (relaxedTier) stake = Math.min(stake, 0.013);
    if (stake < (relaxedTier ? 0.011 : P.minStakeSol)) continue;
    if (freeCash < stake + txSol) continue;
    attempted.set(mint, slot);
    if (relaxedTier) complianceBuys.add(mint);
    orders.push({
      side: 'buy',
      mint,
      quote_lamports: BigInt(Math.floor(stake * SOL)),
      max_slippage_bps: P.buySlippageBps,
    });
    ordersSent += 1;
    freeCash -= stake + txSol;
    slotsFree -= 1;
    pendingMints.add(mint);
  }
  return orders;
}

await runBot({ onBatch });
