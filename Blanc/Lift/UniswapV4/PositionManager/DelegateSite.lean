import Blanc.Lift.UniswapV4.PositionManager.MulticallSites
import Blanc.Lift.UniswapV4.PositionManager.GasEntry
import Blanc.Lift.UniswapV4.PoolManager.SwapKeyHashed
import Blanc.Lift.SpineJumpIn

/-!
# The position manager's `DELEGATECALL` is reached only in a `multicall` frame

Goal `blanc-uniswap-line-v1`, walk theorem W-i (finding F-A of the U4 stop).
`delegate_site_selector`: in **every run** of a frame of the position manager's code entered at
pc `0` with an empty stack (finished, reverted, exceptionally halted or faulted), a node at the
`DELEGATECALL` (`0x1be1`, the code's only one: `message_opcode_cases`) puts the frame's selector
word at `multicall(bytes[])`'s (`0xac9650d8`). `delegatecall_entrySelector` states it for any
`DELEGATECALL` the frame reaches, in the calldata-selector form the integrity statements read.

The route is `PoolManager.callback_site_selector`'s. The prologue and the selector's read are the
position manager's `CallSites.selector_spine`. From the dispatch at `0x28`:

* a selector compared before `multicall`'s (the thirty of `preSels`) is a known constant, so the
  prefix lemma follows the decided dispatch into that selector's body (`preSels_scan`);
* any other selector but `multicall`'s falls through those thirty comparisons and `multicall`'s
  own (`dispatch_ladder`, one comparison at a time), and the prefix lemma covers the rest of the
  dispatch from `0x17c`, with the selector unknown (`scanRest`).

Each scan stays in the census `notDelegateB` over every certificate entry but five (`delegateK`):
the dispatch (`0`), the `multicall` arm (`361`) and the three entries of its loop that hold or
reach `0x1be1` (`102`, `187`, `188`), closed by kernel evaluation (`notDelegate_closed`).
-/

namespace Blanc.Lift

open Jaune

/-! ### A comparison ladder of a selector dispatch, over any code -/

/-- `DUP1; PUSH c; EQ; PUSH d; JUMPI` at `p` through the decoder `dec`, with `q` at each of the
five instructions. -/
def rungOk (dec : Nat → Option Op) (q : Nat → Bool) (p : Nat) (bs ds : Bytes) : Bool :=
  if hb : bs.length ≤ 32 then
    if hd : ds.length ≤ 32 then
      nextAtD dec p (.plain (.dup 0)) && nextAtD dec (p + 1) (.push bs hb) &&
        nextAtD dec (p + 1 + (NextOp.push bs hb).size) (.plain .eq) &&
        nextAtD dec (p + 1 + (NextOp.push bs hb).size + 1) (.push ds hd) &&
        jumpAtD dec (p + 1 + (NextOp.push bs hb).size + 1 + (NextOp.push ds hd).size) .jumpi &&
        q p && q (p + 1) && q (p + 1 + (NextOp.push bs hb).size) &&
        q (p + 1 + (NextOp.push bs hb).size + 1) &&
        q (p + 1 + (NextOp.push bs hb).size + 1 + (NextOp.push ds hd).size)
    else false
  else false

/-- The instruction after a comparison at `p`. -/
def rungNext (p : Nat) (bs ds : Bytes) : Nat := p + bs.length + ds.length + 5

/-- A run of comparisons from `p`, each checked by `rungOk`. -/
def ladderOk (dec : Nat → Option Op) (q : Nat → Bool) : Nat → List (Bytes × Bytes) → Bool
  | _, [] => true
  | p, (bs, ds) :: L => rungOk dec q p bs ds && ladderOk dec q (rungNext p bs ds) L

/-- The instruction after the ladder from `p`. -/
def ladderEnd : Nat → List (Bytes × Bytes) → Nat
  | p, [] => p
  | p, (bs, ds) :: L => ladderEnd (rungNext p bs ds) L

/-- **One comparison of a dispatch, not taken**, over any code read through an agreeing decoder:
with the selector on top and other than the compared constant, `q` holds over the five
instructions and the walk continues after them with the stack unchanged. -/
theorem dispatch_rung {q : Nat → Bool} {c : ByteArray} {dec : Nat → Option Op}
    (hdec : ∀ pc, dec pc = c.getOp pc) {ctx : CallContext} {nd : Frame.Run.Node} {p : Nat}
    {bs ds : Bytes} {sel : U256} {rest : List U256}
    (hctx : nd.start.context = ctx) (hcode : ctx.code = c) (hpc : nd.start.pc = p)
    (hst : nd.start.state.stack = sel :: rest) (ne : sel ≠ bs.toU256)
    (hok : rungOk dec q p bs ds = true)
    (k : ∀ nx : Frame.Run.Node, nx.start.context = ctx → nx.start.pc = rungNext p bs ds →
      nx.start.state.stack = sel :: rest → ∀ x ∈ Frame.Run.spine nx.run, q x.start.pc = true) :
    ∀ x ∈ Frame.Run.spine nd.run, q x.start.pc = true := by
  unfold rungOk at hok
  split at hok
  case isFalse => cases hok
  rename_i hb
  split at hok
  case isFalse => cases hok
  rename_i hd
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨o0, o1⟩, o2⟩, o3⟩, o4⟩, q0⟩, q1⟩, q2⟩, q3⟩, q4⟩ := hok
  have hop (pc : Nat) (n : NextOp) (h : nextAtD dec pc n = true) : ctx.code.getOp pc = some (.next n) := by
    rw [hcode]; exact getOp_of_nextAtD hdec h
  apply walk_next (Q := fun p => q p = true) (n := .plain (.dup 0)) hctx hpc (hop _ _ o0) q0
  intro n1 hc1 hp1 r1
  have hs1 := (step_dup (by rw [hst]; rfl) r1).1
  rw [hst] at hs1
  apply walk_next (Q := fun p => q p = true) (n := .push bs hb) hc1 hp1 (hop _ _ o1) q1
  intro n2 hc2 hp2 r2
  have hs2 := (step_push r2).1
  rw [hs1] at hs2
  apply walk_next (Q := fun p => q p = true) (n := .plain .eq) hc2 hp2 (hop _ _ o2) q2
  intro n3 hc3 hp3 r3
  have hs3 := (step_binary (op := .eq) rfl hs2 r3).1
  apply walk_next (Q := fun p => q p = true) (n := .push ds hd) hc3 hp3 (hop _ _ o3) q3
  intro n4 hc4 hp4 r4
  have hs4 := (step_push r4).1
  rw [hs3] at hs4
  apply walk_jump (Q := fun p => q p = true) (j := .jumpi) hc4 hp4
    (by rw [hcode]; exact getOp_of_jumpAtD hdec o4) q4
  intro n5 r' hc5 hj hpc' hst'
  obtain ⟨hpcj, -, pb⟩ := jumpi_run hs4 hj
  have hz : U256.eqCheck bs.toU256 sel = 0 := U256.eqCheck_eq_zero_iff.mpr (fun h => ne h.symm)
  have hs5 : n5.start.state.stack = sel :: rest := by
    rw [← hst']
    have := pb.machine.stack
    change n4.start.state.stack = _ ++ r'.state.stack at this
    rw [hs4] at this
    simpa only [List.cons_append, List.nil_append, List.cons.injEq, true_and] using this.symm
  refine k n5 hc5 ?_ hs5
  rw [← hpc', hpcj, hp4]
  simp only [hz, ↓reduceIte, NextOp.size, rungNext]
  omega

/-- **A ladder of comparisons, none taken**: with the selector on top and other than every
compared constant, `q` holds over the ladder and the walk continues after it. -/
theorem dispatch_ladder {q : Nat → Bool} {c : ByteArray} {dec : Nat → Option Op}
    (hdec : ∀ pc, dec pc = c.getOp pc) {ctx : CallContext} (hcode : ctx.code = c)
    {sel : U256} {rest : List U256} :
    ∀ (L : List (Bytes × Bytes)) (p : Nat) (nd : Frame.Run.Node),
      nd.start.context = ctx → nd.start.pc = p → nd.start.state.stack = sel :: rest →
      (∀ e ∈ L, sel ≠ Bytes.toU256 e.1) → ladderOk dec q p L = true →
      (∀ nx : Frame.Run.Node, nx.start.context = ctx → nx.start.pc = ladderEnd p L →
        nx.start.state.stack = sel :: rest → ∀ x ∈ Frame.Run.spine nx.run, q x.start.pc = true) →
      ∀ x ∈ Frame.Run.spine nd.run, q x.start.pc = true
  | [], _, nd, hctx, hpc, hst, _, _, k => k nd hctx hpc hst
  | (bs, ds) :: L, p, nd, hctx, hpc, hst, hne, hok, k => by
    simp only [ladderOk, Bool.and_eq_true] at hok
    refine dispatch_rung hdec hctx hcode hpc hst (hne _ List.mem_cons_self) hok.1 ?_
    intro nx hcx hpx hsx
    exact dispatch_ladder hdec hcode L _ nx hcx hpx hsx
      (fun e he => hne e (List.mem_cons_of_mem _ he)) hok.2 k

end Blanc.Lift

namespace Blanc.Lift.UniswapV4.PositionManager.DelegateSite

open Jaune Blanc.Lift Blanc.Chain
open CallSites (decT decT_apply)

/-- A program point other than the `DELEGATECALL` site. -/
def notDelegateB (p : Nat) : Bool := p != 0x1be1

/-- The entries but the dispatch's (`0`), the `multicall` arm (`361`) and the three of its loop
that hold or reach `0x1be1` (`102`, `187`, `188`). -/
def delegateK : List Nat :=
  (List.range 369).filter (fun k => !([0, 102, 187, 188, 361] : List Nat).contains k)

theorem notDelegate_b0 :
    scanClosedOnB cert (fun p _ => notDelegateB p) delegateK (List.range' 1 101) = true := by
  decide +kernel

theorem notDelegate_b1 :
    scanClosedOnB cert (fun p _ => notDelegateB p) delegateK (List.range' 103 84) = true := by
  decide +kernel

theorem notDelegate_b2 :
    scanClosedOnB cert (fun p _ => notDelegateB p) delegateK (List.range' 189 86) = true := by
  decide +kernel

theorem notDelegate_b3 :
    scanClosedOnB cert (fun p _ => notDelegateB p) delegateK (List.range' 275 86) = true := by
  decide +kernel

theorem notDelegate_b4 :
    scanClosedOnB cert (fun p _ => notDelegateB p) delegateK (List.range' 362 7) = true := by
  decide +kernel

/-- The batches cover `delegateK`. -/
theorem delegateK_covered : delegateK.all (fun k => ([List.range' 1 101, List.range' 103 84,
    List.range' 189 86, List.range' 275 86, List.range' 362 7] : List (List Nat)).any
      (fun Ks => Ks.contains k)) = true := by
  decide +kernel

/-- **The census is closed** over every entry of `delegateK`. -/
theorem notDelegate_closed :
    ScanClosed cert (fun p a => (fun p _ => notDelegateB p) p a = true) delegateK := by
  refine scanClosed_of_batches [List.range' 1 101, List.range' 103 84, List.range' 189 86,
    List.range' 275 86, List.range' 362 7] ?_ ?_
  · intro k hk
    have hcov := List.all_eq_true.mp delegateK_covered k hk
    simp only [List.any_eq_true, List.contains_iff_mem] at hcov
    exact hcov
  · intro Ks hKs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hKs
    rcases hKs with rfl | rfl | rfl | rfl | rfl
    · exact notDelegate_b0
    · exact notDelegate_b1
    · exact notDelegate_b2
    · exact notDelegate_b3
    · exact notDelegate_b4

/-- The thirty comparisons before `multicall`'s, from `0x28`. -/
def preRungs : List (Bytes × Bytes) := GasEntry.missed.take 30

/-- The thirty-one comparisons up to and including `multicall`'s. -/
def rungs31 : List (Bytes × Bytes) := GasEntry.missed.take 31

/-- The selectors the dispatch compares before `multicall`'s. -/
def preSels : List U256 := preRungs.map (fun e => Bytes.toU256 e.1)

/-- **A selector compared before `multicall`'s** checks, and its scan stays in the census. -/
theorem preSels_scan : preSels.all (fun c =>
    checkNodeD decT cert.entries 0 0x28 [.const c] CallSites.tail28 &&
      scanInB (fun p _ => notDelegateB p) delegateK
        (treeScan cert.entries 0x28 [.const c] CallSites.tail28)) = true := by
  decide +kernel

/-- The fall-through continuation of a tree, `n` nodes on. -/
def fallAfter : Nat → SFunc → SFunc
  | n + 1, .next _ f => fallAfter n f
  | n + 1, .branchTo f _ => fallAfter n f
  | n + 1, .branch f _ => fallAfter n f
  | n + 1, .dest f => fallAfter n f
  | _, f => f

/-- The dispatch after `multicall`'s comparison (`0x17c`). -/
def tailRest : SFunc := fallAfter 155 CallSites.tail28

theorem checkRest : checkNode code cert.entries 0 0x17c [.unk] tailRest = true :=
  checkNode_of_fast codeTrie (by decide +kernel)

theorem scanRest :
    scanInB (fun p _ => notDelegateB p) delegateK (treeScan cert.entries 0x17c [.unk] tailRest) =
      true := by
  decide +kernel

theorem ladder31 : ladderOk decT notDelegateB 0x28 rungs31 = true := by decide +kernel

theorem ladder31_end : ladderEnd 0x28 rungs31 = 0x17c := by decide +kernel

/-- `multicall`'s is the thirty-first comparison. -/
theorem rungs31_eq : rungs31 = preRungs ++ [([0xac, 0x96, 0x50, 0xd8], [0x01, 0xfa])] := by
  decide +kernel

theorem short_notDelegate {nd : Frame.Run.Node} (hcode : nd.start.context.code = code)
    (hpc : nd.start.pc = 0x0e) : ∀ x ∈ Frame.Run.spine nd.run, notDelegateB x.start.pc = true :=
  CallSites.short_scan (q := notDelegateB) (by decide +kernel) (by decide +kernel) hcode hpc

/-- From the dispatch's `0x28` on, for a selector other than `multicall`'s: no node at `0x1be1`. -/
theorem from28 {nd : Frame.Run.Node} {sel : U256} {base : List U256}
    (hcode : nd.start.context.code = code) (hp : nd.start.pc = 0x28)
    (hs : nd.start.state.stack = sel :: base) (hne : sel ≠ MulticallSites.sel) :
    ∀ x ∈ Frame.Run.spine nd.run, notDelegateB x.start.pc = true := by
  have hc := Cert.checked_of_check cert_check
  have closed := notDelegate_closed
  by_cases hpre : sel ∈ preSels
  · have hall := List.all_eq_true.mp preSels_scan sel hpre
    rw [Bool.and_eq_true] at hall
    have hchk := checkNode_of_fast codeTrie hall.1
    have hscan := (scanIn_of_scanInB hall.2 :
      ScanIn (fun p a => (fun p _ => notDelegateB p) p a = true) delegateK _)
    rw [← hp] at hchk hscan
    rcases prefix_scan hc closed _ nd (Nat.lt_succ_self _) hcode 0 [.const sel]
        CallSites.tail28 0 [sel] base hchk (by rw [hs]; rfl) (.cons rfl .nil) hscan with
      h | ⟨hret, -⟩
    · exact fun x hx => NodeIn.pc (Q := fun p => notDelegateB p = true) (h x hx)
    · exact absurd hret (by simp only [List.mem_singleton, reduceCtorEq, not_false_eq_true])
  have hall : ∀ e ∈ rungs31, sel ≠ Bytes.toU256 e.1 := by
    intro e he
    rw [rungs31_eq, List.mem_append, List.mem_singleton] at he
    rcases he with he | rfl
    · exact fun h => hpre (h ▸ List.mem_map_of_mem he)
    · exact hne
  refine dispatch_ladder decT_apply hcode rungs31 0x28 nd rfl hp hs hall ladder31 ?_
  intro m hm hq hsm
  rw [ladder31_end] at hq
  have hcodem : m.start.context.code = code := by rw [hm, hcode]
  have hchk := checkRest
  have hscan := (scanIn_of_scanInB scanRest :
    ScanIn (fun p a => (fun p _ => notDelegateB p) p a = true) delegateK _)
  rw [← hq] at hchk hscan
  rcases prefix_scan hc closed _ m (Nat.lt_succ_self _) hcodem 0 [.unk] tailRest 0 [sel] base
      hchk (by rw [hsm]; rfl) (.cons trivial .nil) hscan with h | ⟨hret, -⟩
  · exact fun x hx => NodeIn.pc (Q := fun p => notDelegateB p = true) (h x hx)
  · exact absurd hret (by simp only [List.mem_singleton, reduceCtorEq, not_false_eq_true])

/-- **The `DELEGATECALL` site is reached only by a call selecting `multicall`**: in every run of a
frame of the position manager's code entered at pc `0` with an empty stack, a node at `0x1be1`
puts the frame's selector word (the calldata's first word shifted right by `0xe0`) at
`multicall(bytes[])`'s. -/
theorem delegate_site_selector {F x : Frame.Run.Node} (hcode : F.start.context.code = code)
    (hpc : F.start.pc = 0) (hst : F.start.state.stack = [])
    (hx : x ∈ Frame.Run.spine F.run) (hxp : x.start.pc = 0x1be1) :
    Bytes.toU256 (F.start.context.calldata.sliceD 0 32 0) >>> (Bytes.toU256 [0xe0]).toNat =
      MulticallSites.sel := by
  by_contra hsel
  have h := CallSites.selector_spine (Q := fun p => notDelegateB p = true)
    (List.all_eq_true.mp (show CallSites.selectorPrologue.all notDelegateB = true by decide +kernel))
    (fun _ => short_notDelegate) (fun _ hc hp _ hs => from28 hc hp hs hsel) hcode hpc hst rfl x hx
  rw [hxp] at h
  exact absurd h (by decide)

/-- A calldata selector is a four-byte number. -/
theorem calldataSelector_lt (cd : Bytes) : calldataSelector cd < 2 ^ 32 := by
  have hlen : ((cd ++ List.replicate 4 0).take 4).length = 4 := by
    rw [List.length_take, List.length_append, List.length_replicate]
    omega
  obtain ⟨b0, b1, b2, b3, hbytes⟩ := List.length_eq_four.mp hlen
  unfold calldataSelector
  rw [hbytes]
  change (Bytes.toU256.go 0 0 0 0 [0, 0, 0, 0, b0, b1, b2, b3]).toNat < _
  rw [Bytes.toU256_go_eight, UInt64.ofBytes_eq_halves]
  have hw (z : UInt32) : z.toUInt64.toNat = z.toNat := rfl
  simpa only [hw, show UInt32.ofBytes 0 0 0 0 = 0 from rfl, U256.toNat, U128.toNat,
    show (0 : UInt32).toUInt64 <<< 32 = 0 from rfl, UInt64.zero_or, Nat.zero_shiftLeft, Nat.zero_or,
    show (0 : UInt64).toNat = 0 from rfl] using UInt32.toNat_lt (UInt32.ofBytes b0 b1 b2 b3)

/-- The dispatcher's selector word gives the calldata selector. -/
theorem calldataSelector_of_word {cd : Bytes} {n : Nat} (hn : n < 2 ^ 32)
    (h : Bytes.toU256 (cd.sliceD 0 32 0) >>> (Bytes.toU256 [0xe0]).toNat = Nat.toU256 n) :
    calldataSelector cd = n := by
  have hword := UniswapV4.PoolManager.calldataWord_shr_of_selector (cd := cd) rfl
    (calldataSelector_lt cd)
  have heq := congrArg U256.toNat (hword.symm.trans h)
  rwa [U256.toNat_toU256_of_lt (by have := calldataSelector_lt cd; omega),
    U256.toNat_toU256_of_lt (by omega)] at heq

/-- **Every `DELEGATECALL` a position-manager frame reaches is in a `multicall` frame**: in every
run of a frame of the position manager's code entered at pc `0` with an empty stack, a node at a
`DELEGATECALL` (whether or not it spawns) is at `0x1be1`, and the frame's calldata selector is
`multicall(bytes[])`'s (`entrySelector F = selMulticall`, by unfolding). -/
theorem delegatecall_entrySelector {F x : Frame.Run.Node} (hcode : F.start.context.code = code)
    (hpc : F.start.pc = 0) (hst : F.start.state.stack = [])
    (hx : x ∈ Frame.Run.spine F.run)
    (hop : x.start.context.code.getOp x.start.pc = some (.next (.message .delegatecall))) :
    x.start.pc = 0x1be1 ∧
      calldataSelector F.start.context.calldata = selector "multicall(bytes[])" := by
  have hsite := (delegatecall_site_operand hcode hpc hx hop).1
  refine ⟨hsite, ?_⟩
  have hw := delegate_site_selector hcode hpc hst hx hsite
  have hnum : selector "multicall(bytes[])" = 0xac9650d8 := by decide +kernel
  rw [hnum]
  exact calldataSelector_of_word (by decide) hw

end Blanc.Lift.UniswapV4.PositionManager.DelegateSite
