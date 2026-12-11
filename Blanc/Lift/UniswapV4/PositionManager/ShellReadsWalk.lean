import Blanc.Lift.SpineAll
import Blanc.Lift.SpineTransient
import Blanc.Lift.WordBits
import Blanc.Chain.AddrWords
import Blanc.Lift.UniswapV4.PositionManager.ShellLock
import Blanc.Lift.UniswapV4.PositionManager.ShellReads

/-! # What holds at the handlers' lock reads, walked from the frame's first instruction

The handlers of the position manager's action loop read the lock word (`handlerReadPcs`, each a
`TLOAD`). Two entry points reach them: `modifyLiquiditiesWithoutUnlock` and `unlockCallback`. This
module walks each from the frame's first instruction, node by node (`SpineAll`), and shows what
holds at every read the frame makes.

* `withoutUnlock_held`: for `modifyLiquiditiesWithoutUnlock`, the address part of the lock word
  of the frame's recipient holds the frame's caller at every read, provided the frame's calls
  return that address part as they found it. The walk passes the decoders, reaches the
  `isNotLocked` check (its `TLOAD` is not a handler read: `reads_noSub`), stores `CALLER` into the
  lock word with `TSTORE`, and enters the action loop (`177`), whose closure has no `TSTORE`
  (`loop_noTStore`).
* `withoutUnlock_spawnHeld`: the same walk shows the holder is the frame's caller at every call
  the frame makes (`SpawnHeld`), with the same proviso. Both are cases of `withoutUnlock_armBy`,
  which walks the arm for any property that holds at nodes running neither a `TLOAD` nor a message
  operation (`AwayBy`), at the `isNotLocked` check, and wherever the holder is the caller
  (`held_regionBy`, the action loop).
* `callback_fromManager`: for `unlockCallback`, the frame's caller is the pool manager at every
  read: the `onlyPoolManager` check (`0x18b5`) comes before any, and its failing side reverts.

The walk up to the wrapper is `dispatch_spineAll` (the dispatcher's prologue and its first compare)
and `route_spineAll` (the selector ladder). Regions without a `TLOAD` are closed by
`Away.region`; the action loop by `held_region`.
-/

namespace Blanc.Lift.UniswapV4.PositionManager.ShellReadsWalk

open Jaune Blanc.Lift Blanc.Chain ShellMasks ShellLock ShellReads
open PoolManager (SelectorRoute findSelector)

/-! ### The reads -/

/-- Is the operation `SUB`. -/
def isSub : Option Op → Bool
  | some (.next (.plain .sub)) => true
  | _ => false

/-- Every handler read is a `TLOAD`. -/
theorem reads_tload : ∀ r ∈ handlerReadPcs, notTLoad (code.getOp r) = false := by
  decide +kernel

/-- No handler read is the `TLOAD` of a `SUB; PUSH32 k; TLOAD` (the `isNotLocked` check's). -/
theorem reads_noSub : ∀ r ∈ handlerReadPcs, isSub (code.getOp (r - 34)) = false := by
  decide +kernel

/-- `Φ` holds at every node of the position manager's code away from the handlers' reads. -/
def Away (Φ : Frame.Run.Node → Prop) : Prop :=
  ∀ x : Frame.Run.Node, x.start.context.code = code → x.start.pc ∉ handlerReadPcs → Φ x

theorem Away.here {Φ : Frame.Run.Node → Prop} (away : Away Φ) {x : Frame.Run.Node}
    (hcode : x.start.context.code = code)
    (hok : notTLoad (x.start.context.code.getOp x.start.pc) = true) : Φ x :=
  away x hcode fun hr => by
    rw [hcode, reads_tload _ hr] at hok
    cases hok

theorem Away.tree {Φ : Frame.Run.Node → Prop} (away : Away Φ) {x : Frame.Run.Node} {f : SFunc}
    {e : Option Frame.Run.Node} (hs : SFunc.RunPrefix cert x f e) (hf : notTLoad f.headOp = true)
    (hcode : x.start.context.code = code) : Φ x :=
  away.here hcode (by rw [hs.headOp_eq]; exact hf)

/-- Admits every operation but a `TLOAD` and a message operation. -/
def plainOp : Option Op → Bool
  | some (.next (.message _)) => false
  | o => notTLoad o

theorem notTLoad_of_plainOp {o : Option Op} (h : plainOp o = true) : notTLoad o = true := by
  rcases o with _ | op
  · rfl
  · cases op with
    | next n => cases n <;> first | exact h | cases h
    | _ => exact h

/-- `Φ` holds at every node of the position manager's code whose operation is neither a `TLOAD`
nor a message operation. A walk that crosses only such nodes before the action loop proves `Φ`
there, whether `Φ` constrains the reads (`Away`) or the calls (`SpawnHeld`). -/
def AwayBy (Φ : Frame.Run.Node → Prop) : Prop :=
  ∀ x : Frame.Run.Node, x.start.context.code = code → plainOp (code.getOp x.start.pc) = true → Φ x

theorem Away.by {Φ : Frame.Run.Node → Prop} (away : Away Φ) : AwayBy Φ :=
  fun _ hcode hok => away.here hcode (by rw [hcode]; exact notTLoad_of_plainOp hok)

theorem AwayBy.tree {Φ : Frame.Run.Node → Prop} (away : AwayBy Φ) {x : Frame.Run.Node} {f : SFunc}
    {e : Option Frame.Run.Node} (hs : SFunc.RunPrefix cert x f e) (hf : plainOp f.headOp = true)
    (hcode : x.start.context.code = code) : Φ x :=
  away x hcode (by rw [← hcode, hs.headOp_eq]; exact hf)

/-- A walk's invariant in an away region: the position manager's code, and `K` along the rest. -/
def InCode (K : Frame.Run.Node → Prop) (x : Frame.Run.Node) : Prop :=
  x.start.context.code = code ∧ SpineAll K x

/-- **A region with no `TLOAD`** satisfies `Φ` at every node. -/
theorem Away.region {Φ K : Frame.Run.Node → Prop} (away : Away Φ) {mask : List Bool}
    (hent : entriesOpsOk notTLoad cert.prog mask = true) {nd : Frame.Run.Node} {f : SFunc}
    {endN : Option Frame.Run.Node} (hs : SFunc.RunPrefix cert nd f endN)
    (hf : f.opsOk notTLoad mask = true) (h0 : InCode K nd)
    (hend : ∀ mid, endN = some mid → InCode K mid → SpineAll Φ mid) : SpineAll Φ nd :=
  hs.spineAll_of_tree (inv := InCode K) hent (fun _ hx hok => away.here hx.1 hok)
    (fun _ _ hx _ hpn => ⟨by rw [(parentNext_context hpn).1]; exact hx.1, hx.2.tail hpn⟩) hf h0 hend

/-- **A region with neither a `TLOAD` nor a message operation** satisfies `Φ` at every node. -/
theorem AwayBy.region {Φ K : Frame.Run.Node → Prop} (away : AwayBy Φ) {mask : List Bool}
    (hent : entriesOpsOk plainOp cert.prog mask = true) {nd : Frame.Run.Node} {f : SFunc}
    {endN : Option Frame.Run.Node} (hs : SFunc.RunPrefix cert nd f endN)
    (hf : f.opsOk plainOp mask = true) (h0 : InCode K nd)
    (hend : ∀ mid, endN = some mid → InCode K mid → SpineAll Φ mid) : SpineAll Φ nd :=
  hs.spineAll_of_tree (inv := InCode K) hent (fun x hx hok => away x hx.1 (hx.1 ▸ hok))
    (fun _ _ hx _ hpn => ⟨by rw [(parentNext_context hpn).1]; exact hx.1, hx.2.tail hpn⟩) hf h0 hend

/-- The two calldata decoders the shells call (`157`, `176`). -/
def decoderMask : List Bool := (List.range cert.prog.length).map [157, 176].contains

theorem decoders_noTLoad : entriesOpsOk notTLoad cert.prog decoderMask = true := by decide +kernel

theorem decoders_plain : entriesOpsOk plainOp cert.prog decoderMask = true := by decide +kernel

/-! ### The action loop -/

/-- The address part of the lock word of `a`. -/
def holder (a : Address) (x : Frame.Run.Node) : Address :=
  wordAddr (lockOf x.start.state.world a).toNat

/-- A call node returns the holder as it found it. -/
def KeepsHolder (a : Address) (c : Frame.Run.Node) : Prop :=
  IsCallNode c = true → ∀ n, c.parentNext = some n → holder a n = holder a c

/-- At a read, the holder is `v`. -/
def Held (a v : Address) (x : Frame.Run.Node) : Prop := x.start.pc ∈ handlerReadPcs → holder a x = v

theorem holder_step {a : Address} {x y : Frame.Run.Node} (keeps : KeepsHolder a x)
    (hop : x.start.context.code.getOp x.start.pc ≠ some (.next (.plain .tstore)))
    (hpn : x.parentNext = some y) : holder a y = holder a x := by
  by_cases spawned : IsCallNode x = true
  · exact keeps spawned y hpn
  · have unchanged := quiet_parentNext_transient (Bool.eq_false_iff.mpr spawned) hpn hop
    unfold holder lockOf
    rw [unchanged]

theorem loop_noTStore : entriesOpsOk notTStore cert.prog loopMask = true := by decide +kernel

/-- **The action loop keeps the holder at every node**: no `TSTORE` in its closure, its calls
return it; so any `Φ` that the holder `v` gives holds throughout. -/
theorem held_regionBy {Φ : Frame.Run.Node → Prop} {a v : Address} (loop : ∀ x, holder a x = v → Φ x)
    {nd : Frame.Run.Node} {f : SFunc} {endN : Option Frame.Run.Node}
    (hs : SFunc.RunPrefix cert nd f endN) (hf : f.opsOk notTStore loopMask = true)
    (hk : SpineAll (KeepsHolder a) nd) (hv : holder a nd = v)
    (hend : ∀ mid, endN = some mid → SpineAll (KeepsHolder a) mid ∧ holder a mid = v →
      SpineAll Φ mid) : SpineAll Φ nd :=
  hs.spineAll_of_tree (Φ := Φ) (inv := fun x => SpineAll (KeepsHolder a) x ∧ holder a x = v)
    loop_noTStore
    (fun x hx _ => loop x hx.2)
    (fun _ _ hx hok hpn =>
      ⟨hx.1.tail hpn, (holder_step hx.1.head (ne_tstore_of_notTStore hok) hpn).trans hx.2⟩)
    hf ⟨hk, hv⟩ hend

/-- **The action loop keeps the holder**: no `TSTORE` in its closure, its calls return it. -/
theorem held_region {a v : Address} {nd : Frame.Run.Node} {f : SFunc} {endN : Option Frame.Run.Node}
    (hs : SFunc.RunPrefix cert nd f endN) (hf : f.opsOk notTStore loopMask = true)
    (hk : SpineAll (KeepsHolder a) nd) (hv : holder a nd = v)
    (hend : ∀ mid, endN = some mid → SpineAll (KeepsHolder a) mid ∧ holder a mid = v →
      SpineAll (Held a v) mid) : SpineAll (Held a v) nd :=
  held_regionBy (Φ := Held a v) (fun _ h _ => h) hs hf hk hv hend

/-- At a call, the holder is `v`. -/
def SpawnHeld (a v : Address) (x : Frame.Run.Node) : Prop :=
  ∀ s, nodeSpawn x = some s → holder a x = v

/-- A node whose operation is no message operation spawns nothing. -/
theorem spawnHeld_of_op {a v : Address} {x : Frame.Run.Node} {o : Option Op}
    (hop : x.start.context.code.getOp x.start.pc = o) (quiet : ∀ m, o ≠ some (.next (.message m))) :
    SpawnHeld a v x := fun _ sp => by
  obtain ⟨m, hm⟩ := nodeSpawn_getOp sp
  exact (quiet m (hop.symm.trans hm)).elim

/-- `SpawnHeld` holds away from the reads and the calls. -/
theorem spawnHeld_away (a v : Address) : AwayBy (SpawnHeld a v) := fun x hcode hok =>
  spawnHeld_of_op rfl fun m h => by rw [← hcode, h] at hok; cases hok

/-! ### Walking -/

theorem push_eq {s s' : Frame.State} {v : U256} {xs : List U256} (h : s'.stack = v :: s.stack)
    (hs : s.stack = xs) : s'.stack = v :: xs := by
  rw [h, hs]

theorem pop2 {s s' : Frame.State} {d w a b : U256} {rest : List U256}
    (hs : s.stack = a :: b :: rest) (pb : PopBurn [d, w] s s') : b = w ∧ s'.stack = rest := by
  have h : s.stack = [d, w] ++ s'.stack := pb.machine.stack
  rw [hs] at h
  simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
  exact ⟨h.2.1, h.2.2.symm⟩

theorem burn_eq {s s' : Frame.State} {xs : List U256} (hb : Burn s s') (hs : s.stack = xs) :
    s'.stack = xs := by
  rw [← hs]
  exact hb.machine.stack.symm

set_option hygiene false in
/-- One operation other than a jump, away from the reads; `run` is the step, in context `ctx`. -/
macro "a_next" : tactic => `(tactic| (
  refine SpineAll.next hs (away.tree hs rfl ((congrArg CallContext.code hc).trans hctx))
    fun nx hpn run hc' _ hs => ?_
  rw [hc] at run
  replace hc := hc'.trans hc
  replace hk := hk.tail hpn
  clear hc' hpn))

set_option hygiene false in
/-- A `JUMPDEST`, away from the reads; `hb` is the step. -/
macro "a_dest" : tactic => `(tactic| (
  refine SpineAll.dest hs (away.tree hs rfl ((congrArg CallContext.code hc).trans hctx))
    fun nx hpn hb hc' hs => ?_
  replace hc := hc'.trans hc
  replace hk := hk.tail hpn
  clear hc' hpn))

set_option hygiene false in
/-- A conditional jump inside the tree, away from the reads: two goals, falling through first. -/
macro "a_branch" : tactic => `(tactic| (
  refine SpineAll.branch hs (away.tree hs rfl ((congrArg CallContext.code hc).trans hctx))
    (fun nx d hpn pb hc' hs => ?_) (fun nx d w hw hpn pb hc' hs => ?_) <;>
  (replace hc := hc'.trans hc
   replace hk := hk.tail hpn
   clear hc' hpn)))

set_option hygiene false in
/-- A leaf region with no `TLOAD` (a revert). -/
macro "a_revert" : tactic => `(tactic|
  exact away.region decoders_plain hs rfl ⟨(congrArg CallContext.code hc).trans hctx, hk⟩
    fun _ h _ => nomatch h)

set_option hygiene false in
/-- A call of a decoder (`157`, `176`): the walk goes on where it returns. -/
macro "a_call" : tactic => `(tactic| (
  refine SpineAll.callNext hs (away.tree hs rfl ((congrArg CallContext.code hc).trans hctx)) ?_ ?_
  · intro nx g _ hg hpn _ hs
    exact away.region decoders_plain hs (entry_opsOk decoders_plain (by decide +kernel) hg)
      ⟨by rw [(parentNext_context hpn).1, hc]; exact hctx, hk.tail hpn⟩ fun _ h _ => nomatch h
  intro nx mid g _ hg hpn _ sub hcm hs
  refine away.region decoders_plain sub (entry_opsOk decoders_plain (by decide +kernel) hg)
    ⟨by rw [(parentNext_context hpn).1, hc]; exact hctx, hk.tail hpn⟩ fun mid' h hmid => ?_
  cases Option.some.inj h
  replace hc := hcm.trans hc
  replace hk := hmid.2
  clear hmid sub hcm hpn hg))

/-- **The selector ladder**: following the route enters its body with the context kept. -/
theorem route_spineAllBy {Φ K : Frame.Run.Node → Prop} (away : AwayBy Φ) {sel : U256} {tree target : SFunc}
    {idx : Nat} (route : SelectorRoute sel tree idx) (entry : cert.prog[idx]? = some target)
    {nd : Frame.Run.Node} {endN : Option Frame.Run.Node} {ctx : CallContext} {rest : List U256}
    (hs : SFunc.RunPrefix cert nd tree endN) (hc : nd.start.context = ctx) (hctx : ctx.code = code)
    (hk : SpineAll K nd) (hst : nd.start.state.stack = sel :: rest)
    (k : ∀ nx, SFunc.RunPrefix cert nx target endN → nx.start.context = ctx → SpineAll K nx →
      SpineAll Φ nx) : SpineAll Φ nd := by
  induction route generalizing nd with
  | hit eq =>
    a_next
    have hst := push_eq (step_dup (i := 0) (v := sel) (by rw [hst]; rfl) run).1 hst
    a_next
    have hst := push_eq (step_push run).1 hst
    a_next
    have hst := (step_binary (op := .eq) rfl hst run).1
    a_next
    have hst := push_eq (step_push run).1 hst
    refine SpineAll.branchTo hs (away.tree hs rfl ((congrArg CallContext.code hc).trans hctx))
      (fun nx _ _ pb _ _ => ?_) (fun nx g _ _ _ hg hpn _ hc' hs => ?_)
    · exact ((U256.eqCheck_eq_zero_iff.mp (pop2 hst pb).1) eq.symm).elim
    · cases Option.some.inj (hg.symm.trans entry)
      exact k nx hs (hc'.trans hc) (hk.tail hpn)
  | miss ne _ ih =>
    a_next
    have hst := push_eq (step_dup (i := 0) (v := sel) (by rw [hst]; rfl) run).1 hst
    a_next
    have hst := push_eq (step_push run).1 hst
    a_next
    have hst := (step_binary (op := .eq) rfl hst run).1
    a_next
    have hst := push_eq (step_push run).1 hst
    refine SpineAll.branchTo hs (away.tree hs rfl ((congrArg CallContext.code hc).trans hctx))
      (fun nx _ hpn pb hc' hs => ?_) (fun nx _ _ w hw _ _ pb _ _ => ?_)
    · exact ih entry hs (hc'.trans hc) (hk.tail hpn) (pop2 hst pb).2
    · rw [← (pop2 hst pb).1] at hw
      exact (ne (U256.eqCheck_ne_zero_iff.mp hw).symm).elim

/-- **From the frame's first instruction to a selector's wrapper**: the dispatcher's prologue
(the call data is at least four bytes long, so the short-input side is not taken), its first
compare, which the selector misses, and the ladder. -/
theorem dispatch_spineAllBy {Φ K : Frame.Run.Node → Prop} (away : AwayBy Φ) {sel : U256} {idx : Nat}
    {target : SFunc} (route : SelectorRoute sel t_0032_c0 idx) (entry : cert.prog[idx]? = some target)
    (first : sel ≠ Bytes.toU256 [0x2a, 0x3e, 0x3a]) {F : Frame.Run.Node} {ctx : CallContext}
    (hs : SFunc.RunPrefix cert F t_0000_c0 none) (hc : F.start.context = ctx) (hctx : ctx.code = code)
    (hk : SpineAll K F) (hst : F.start.state.stack = [])
    (selector : Bytes.toU256 (ctx.calldata.sliceD 0 32 0) >>> (Bytes.toU256 [0xe0]).toNat = sel)
    (long : 4 ≤ ctx.calldata.length) (sized : ctx.calldata.length < 2 ^ 128)
    (arm : ∀ nd, SFunc.RunPrefix cert nd target none → nd.start.context = ctx → SpineAll K nd →
      SpineAll Φ nd) : SpineAll Φ F := by
  dsimp only [t_0000_c0] at hs
  a_next
  have hst := push_eq (step_push run).1 hst
  a_next
  have hst := push_eq (step_push run).1 hst
  a_next
  have hst := (step_mstore hst run).1
  a_next
  have hst := push_eq (step_push run).1 hst
  a_next
  have hst := push_eq (step_calldatasize run).1 hst
  a_next
  have hst := (step_binary (op := .lt) rfl hst run).1
  a_next
  have hst := (step_unary (op := .iszero) rfl hst run).1
  a_next
  have hst := push_eq (step_push run).1 hst
  a_branch
  · refine (U256.eqCheck_eq_zero_iff.mp (pop2 hst pb).1 (U256.ltCheck_eq_zero_of_toNat_le ?_)).elim
    rw [U256.toNat_toU256_of_lt (by omega)]
    exact long
  · have hst := (pop2 hst pb).2
    dsimp only [t_0022_c0] at hs
    a_dest
    have hst := burn_eq hb hst
    a_next
    have hst := push_eq (step_push run).1 hst
    a_next
    have hst := (step_calldataload hst run).1
    a_next
    have hst := push_eq (step_push run).1 hst
    a_next
    have hst := (step_binary_shift (op := .shr) rfl hst run).1
    rw [show (Bytes.toU256 []).toNat = 0 from rfl, selector] at hst
    a_next
    have hst := push_eq (step_dup (i := 0) (v := sel) (by rw [hst]; rfl) run).1 hst
    a_next
    have hst := push_eq (step_push run).1 hst
    a_next
    have hst := (step_binary (op := .eq) rfl hst run).1
    a_next
    have hst := push_eq (step_push run).1 hst
    a_branch
    · exact route_spineAllBy away route entry hs hc hctx hk (pop2 hst pb).2 arm
    · rw [← (pop2 hst pb).1] at hw
      exact (first (U256.eqCheck_ne_zero_iff.mp hw).symm).elim

/-- **The selector ladder**, for a property that holds away from the reads. -/
theorem route_spineAll {Φ K : Frame.Run.Node → Prop} (away : Away Φ) {sel : U256} {tree target : SFunc}
    {idx : Nat} (route : SelectorRoute sel tree idx) (entry : cert.prog[idx]? = some target)
    {nd : Frame.Run.Node} {endN : Option Frame.Run.Node} {ctx : CallContext} {rest : List U256}
    (hs : SFunc.RunPrefix cert nd tree endN) (hc : nd.start.context = ctx) (hctx : ctx.code = code)
    (hk : SpineAll K nd) (hst : nd.start.state.stack = sel :: rest)
    (k : ∀ nx, SFunc.RunPrefix cert nx target endN → nx.start.context = ctx → SpineAll K nx →
      SpineAll Φ nx) : SpineAll Φ nd :=
  route_spineAllBy away.by route entry hs hc hctx hk hst k

/-- **From the frame's first instruction to a selector's wrapper**, for a property that holds away
from the reads. -/
theorem dispatch_spineAll {Φ K : Frame.Run.Node → Prop} (away : Away Φ) {sel : U256} {idx : Nat}
    {target : SFunc} (route : SelectorRoute sel t_0032_c0 idx) (entry : cert.prog[idx]? = some target)
    (first : sel ≠ Bytes.toU256 [0x2a, 0x3e, 0x3a]) {F : Frame.Run.Node} {ctx : CallContext}
    (hs : SFunc.RunPrefix cert F t_0000_c0 none) (hc : F.start.context = ctx) (hctx : ctx.code = code)
    (hk : SpineAll K F) (hst : F.start.state.stack = [])
    (selector : Bytes.toU256 (ctx.calldata.sliceD 0 32 0) >>> (Bytes.toU256 [0xe0]).toNat = sel)
    (long : 4 ≤ ctx.calldata.length) (sized : ctx.calldata.length < 2 ^ 128)
    (arm : ∀ nd, SFunc.RunPrefix cert nd target none → nd.start.context = ctx → SpineAll K nd →
      SpineAll Φ nd) : SpineAll Φ F :=
  dispatch_spineAllBy away.by route entry first hs hc hctx hk hst selector long sized arm

/-! ### The two arms -/

/-- **The `modifyLiquiditiesWithoutUnlock` arm, from its wrapper**, for any `Φ` that holds at the
nodes before the action loop and that the holder `CALLER` gives. Before the loop the walk crosses
only operations that are neither a `TLOAD` nor a message operation (`away`), and the `isNotLocked`
check's `TLOAD`, which follows a `SUB` (`check`); then `CALLER` is stored into the lock word, and
the loop keeps it (`loop`). -/
theorem withoutUnlock_armBy {Φ : Frame.Run.Node → Prop} {nd : Frame.Run.Node} {ctx : CallContext}
    (away : AwayBy Φ)
    (check : ∀ x, x.start.context.code = code →
      x.start.context.code.getOp x.start.pc = some (.next (.plain .tload)) →
      isSub (code.getOp (x.start.pc - 34)) = true → Φ x)
    (loop : ∀ x, holder ctx.recipient x = ctx.caller → Φ x)
    (hs : SFunc.RunPrefix cert nd t_0236_c349 none) (hc : nd.start.context = ctx)
    (hctx : ctx.code = code) (hk : SpineAll (KeepsHolder ctx.recipient) nd) :
    SpineAll Φ nd := by
  dsimp only [t_0236_c349] at hs
  a_dest
  a_next
  refine SpineAll.jump hs (away.tree hs rfl ((congrArg CallContext.code hc).trans hctx))
    fun nx g _ hg hpn _ hc' hs => ?_
  cases Option.some.inj (hg.symm.trans (show cert.prog[90]? = some t_14d7_c90 from rfl))
  replace hc := hc'.trans hc
  replace hk := hk.tail hpn
  clear hc' hpn hg
  dsimp only [t_14d7_c90] at hs
  a_dest
  iterate 7 a_next
  a_branch
  · dsimp only [t_14e4_c90] at hs
    iterate 6 a_next
    a_branch
    · dsimp only [t_14f6_c90] at hs
      iterate 7 a_next
      a_call
      dsimp only [t_1503_c90] at hs
      a_dest
      iterate 6 a_next
      a_branch
      · dsimp only [t_1516_c90] at hs
        iterate 7 a_next
        a_call
        dsimp only [t_1523_c90] at hs
        a_dest
        iterate 5 a_next
        -- the `SUB; PUSH32 lockKey; TLOAD` of the `isNotLocked` check
        have hS : isSub (code.getOp nx.start.pc) = true := by
          rw [← (congrArg CallContext.code hc).trans hctx, hs.headOp_eq]
          rfl
        refine SpineAll.next hs (away.tree hs rfl ((congrArg CallContext.code hc).trans hctx))
          fun p hpn _ hc' hpcP hs => ?_
        replace hc := hc'.trans hc
        replace hk := hk.tail hpn
        clear hc' hpn
        refine SpineAll.next hs (away.tree hs rfl ((congrArg CallContext.code hc).trans hctx))
          fun t hpn _ hc' hpcT hs => ?_
        replace hc := hc'.trans hc
        replace hk := hk.tail hpn
        clear hc' hpn
        have hT : t.start.pc - 34 = nx.start.pc := by
          rw [hpcT, hpcP]
          simp only [NextOp.size, List.length_cons, List.length_nil]
          omega
        refine SpineAll.next hs (check t ((congrArg CallContext.code hc).trans hctx)
          hs.headOp_eq (by rw [hT]; exact hS)) fun nx hpn _ hc' _ hs => ?_
        replace hc := hc'.trans hc
        replace hk := hk.tail hpn
        clear hc' hpn
        iterate 2 a_next
        a_branch
        · dsimp only [t_1554_c90] at hs
          iterate 2 a_next
          a_next
          have hst := (step_caller run).1
          a_next
          have hst := push_eq (step_push run).1 hst
          -- the `TSTORE` of `CALLER` into the lock word
          refine SpineAll.next hs (away.tree hs rfl ((congrArg CallContext.code hc).trans hctx))
            fun nx hpn run hc' _ hs => ?_
          rw [hc] at run
          have hlock : holder ctx.recipient nx = ctx.caller := by
            unfold holder lockOf lockKey
            rw [(step_tstore_world hst run).2.2.2.1]
            exact wordAddr_toNat _
          replace hc := hc'.trans hc
          replace hk := hk.tail hpn
          clear hc' hpn
          refine SpineAll.next hs (away.tree hs rfl ((congrArg CallContext.code hc).trans hctx))
            fun nx hpn run hc' _ hs => ?_
          have hlock : holder ctx.recipient nx = ctx.caller := by
            unfold holder
            rw [(step_push run).2.2]
            exact hlock
          replace hc := hc'.trans hc
          replace hk := hk.tail hpn
          clear hc' hpn
          -- the action loop, then the release of the lock
          have hM : nx.start.context.code.getOp nx.start.pc ≠ some (.next (.plain .tstore)) := by
            rw [hs.headOp_eq]
            exact ne_tstore_of_notTStore rfl
          refine SpineAll.callNext hs (away.tree hs rfl ((congrArg CallContext.code hc).trans hctx))
            ?_ ?_
          · intro e _ _ hg hpn _ hs
            exact held_regionBy loop hs (entry_opsOk loop_noTStore (by decide +kernel) hg)
              (hk.tail hpn) ((holder_step hk.head hM hpn).trans hlock) fun _ h _ => nomatch h
          · intro e mid _ _ hg hpn _ sub hcm hs
            refine held_regionBy loop sub (entry_opsOk loop_noTStore (by decide +kernel) hg)
              (hk.tail hpn) ((holder_step hk.head hM hpn).trans hlock) fun mid' h hmid => ?_
            cases Option.some.inj h
            exact away.region decoders_plain hs rfl
              ⟨by rw [hcm, hc]; exact hctx, hmid.1⟩ fun _ h _ => nomatch h
        · a_revert
      · a_revert
    · a_revert
  · a_revert

/-- **The `modifyLiquiditiesWithoutUnlock` arm, from its wrapper**: at every read, the holder is
the frame's caller. Before the action loop no read is reached (the decoders and reverts have no
`TLOAD`, and the `isNotLocked` check's `TLOAD` follows a `SUB` that no read does); then `CALLER` is
stored into the lock word, and the loop keeps it. -/
theorem withoutUnlock_arm {nd : Frame.Run.Node} {ctx : CallContext}
    (hs : SFunc.RunPrefix cert nd t_0236_c349 none) (hc : nd.start.context = ctx)
    (hctx : ctx.code = code) (hk : SpineAll (KeepsHolder ctx.recipient) nd) :
    SpineAll (Held ctx.recipient ctx.caller) nd :=
  withoutUnlock_armBy (Away.by fun _ _ hr h => absurd h hr)
    (fun _ _ _ hS hr => absurd (reads_noSub _ hr) (by rw [hS]; decide)) (fun _ h _ => h) hs hc hctx hk

/-- **The `modifyLiquiditiesWithoutUnlock` arm, from its wrapper**: at every call, the holder is
the frame's caller. Before the action loop the frame makes no call; then `CALLER` is stored into
the lock word, and the loop keeps it. -/
theorem withoutUnlock_armSpawns {nd : Frame.Run.Node} {ctx : CallContext}
    (hs : SFunc.RunPrefix cert nd t_0236_c349 none) (hc : nd.start.context = ctx)
    (hctx : ctx.code = code) (hk : SpineAll (KeepsHolder ctx.recipient) nd) :
    SpineAll (SpawnHeld ctx.recipient ctx.caller) nd :=
  withoutUnlock_armBy (spawnHeld_away _ _)
    (fun _ _ hop _ => spawnHeld_of_op hop fun _ h => by cases h) (fun _ h _ _ => h) hs hc hctx hk

/-- The pool manager, which `onlyPoolManager` admits. -/
def poolManager : Address := 0x000000000004444c5dc75cB358380D2e3dE08A90

/-- **The `unlockCallback` arm, from its wrapper**: if the walk reaches a read, the frame's caller
is the pool manager. The `onlyPoolManager` check (`0x18b5`) comes first; its failing side
reverts, and before it no read is reached. -/
theorem callback_arm {nd : Frame.Run.Node} {ctx : CallContext}
    (hs : SFunc.RunPrefix cert nd t_0209_c358 none) (hc : nd.start.context = ctx)
    (hctx : ctx.code = code) :
    SpineAll (fun x => x.start.pc ∈ handlerReadPcs → ctx.caller = poolManager) nd := by
  have away : AwayBy (fun x => x.start.pc ∈ handlerReadPcs → ctx.caller = poolManager) :=
    Away.by fun _ _ hr h => absurd h hr
  have hk : SpineAll (fun _ => True) nd := fun _ _ => trivial
  dsimp only [t_0209_c358] at hs
  a_dest
  a_next
  refine SpineAll.jump hs (away.tree hs rfl ((congrArg CallContext.code hc).trans hctx))
    fun nx g _ hg hpn _ hc' hs => ?_
  cases Option.some.inj (hg.symm.trans (show cert.prog[99]? = some t_1884_c99 from rfl))
  replace hc := hc'.trans hc
  replace hk := hk.tail hpn
  clear hc' hpn hg
  dsimp only [t_1884_c99] at hs
  a_dest
  iterate 2 a_next
  a_branch
  · dsimp only [t_188a_c99] at hs
    iterate 7 a_next
    a_branch
    · dsimp only [t_1896_c99] at hs
      iterate 6 a_next
      a_branch
      · dsimp only [t_18a8_c99] at hs
        iterate 7 a_next
        a_call
        dsimp only [t_18b5_c99] at hs
        a_dest
        a_next
        have hst : nx.start.state.stack = nx.start.state.stack := rfl
        a_next
        have hst := push_eq (step_push run).1 hst
        a_next
        have hst := push_eq (step_push run).1 hst
        a_next
        have hst := push_eq (step_push run).1 hst
        a_next
        have hst := (step_binary_shift (op := .shl) rfl hst run).1
        a_next
        have hst := (step_binary (op := .sub) rfl hst run).1
        a_next
        have hst := push_eq (step_push run).1 hst
        a_next
        have hst := (step_binary (op := .and) rfl hst run).1
        a_next
        have hst := push_eq (step_caller run).1 hst
        a_next
        have hst := (step_binary (op := .sub) rfl hst run).1
        a_next
        have hst := push_eq (step_push run).1 hst
        a_branch
        · have same : ctx.caller = poolManager :=
            Address.toU256_inj ((WordBits.U256.sub_eq_zero_iff'.mp (pop2 hst pb).1).trans (by decide +kernel))
          exact fun _ _ _ => same
        · a_revert
      · a_revert
    · a_revert
  · a_revert

/-! ### From the frame's first instruction -/

private theorem routeOf {sel : U256} {idx : Nat}
    (found : (findSelector sel 60 t_0032_c0).map Subtype.val = some idx) :
    Nonempty (SelectorRoute sel t_0032_c0 idx) := by
  cases routeEq : findSelector sel 60 t_0032_c0 with
  | none => rw [routeEq] at found; cases found
  | some route =>
    rw [routeEq, Option.map_some, Option.some.injEq] at found
    exact ⟨found ▸ route.property⟩

/-- **`modifyLiquiditiesWithoutUnlock`, from the frame's first instruction**: at every handler read
of the frame, the address part of its recipient's lock word is the frame's caller, provided the
frame's calls return that address part as they found it. -/
theorem withoutUnlock_held {F : Frame.Run.Node} {ctx : CallContext}
    (selector : Bytes.toU256 (ctx.calldata.sliceD 0 32 0) >>> (Bytes.toU256 [0xe0]).toNat =
      Shell.selector .withoutUnlock)
    (long : 4 ≤ ctx.calldata.length) (sized : ctx.calldata.length < 2 ^ 128)
    (hs : SFunc.RunPrefix cert F t_0000_c0 none) (hc : F.start.context = ctx)
    (hctx : ctx.code = code) (hst : F.start.state.stack = [])
    (hk : SpineAll (KeepsHolder ctx.recipient) F) : SpineAll (Held ctx.recipient ctx.caller) F := by
  obtain ⟨route⟩ := routeOf (sel := Shell.selector .withoutUnlock) (idx := 349) (by decide +kernel)
  exact dispatch_spineAll (Φ := Held ctx.recipient ctx.caller) (fun _ _ hr h => absurd h hr) route
    (target := t_0236_c349) rfl
    (by decide) hs hc hctx hk hst selector long sized
    fun _ hs hc hk => withoutUnlock_arm hs hc hctx hk

/-- **`modifyLiquiditiesWithoutUnlock`, from the frame's first instruction**: at every call the
frame makes, the address part of its recipient's lock word is the frame's caller, provided the
frame's calls return that address part as they found it. -/
theorem withoutUnlock_spawnHeld {F : Frame.Run.Node} {ctx : CallContext}
    (selector : Bytes.toU256 (ctx.calldata.sliceD 0 32 0) >>> (Bytes.toU256 [0xe0]).toNat =
      Shell.selector .withoutUnlock)
    (long : 4 ≤ ctx.calldata.length) (sized : ctx.calldata.length < 2 ^ 128)
    (hs : SFunc.RunPrefix cert F t_0000_c0 none) (hc : F.start.context = ctx)
    (hctx : ctx.code = code) (hst : F.start.state.stack = [])
    (hk : SpineAll (KeepsHolder ctx.recipient) F) :
    SpineAll (SpawnHeld ctx.recipient ctx.caller) F := by
  obtain ⟨route⟩ := routeOf (sel := Shell.selector .withoutUnlock) (idx := 349) (by decide +kernel)
  exact dispatch_spineAllBy (spawnHeld_away _ _) route (target := t_0236_c349) rfl
    (by decide) hs hc hctx hk hst selector long sized
    fun _ hs hc hk => withoutUnlock_armSpawns hs hc hctx hk

/-- **`unlockCallback`, from the frame's first instruction**: if the frame reaches a handler read,
its caller is the pool manager. -/
theorem callback_fromManager {F : Frame.Run.Node} {ctx : CallContext}
    (selector : Bytes.toU256 (ctx.calldata.sliceD 0 32 0) >>> (Bytes.toU256 [0xe0]).toNat =
      Bytes.toU256 [0x91, 0xdd, 0x73, 0x46])
    (long : 4 ≤ ctx.calldata.length) (sized : ctx.calldata.length < 2 ^ 128)
    (hs : SFunc.RunPrefix cert F t_0000_c0 none) (hc : F.start.context = ctx)
    (hctx : ctx.code = code) (hst : F.start.state.stack = []) :
    SpineAll (fun x => x.start.pc ∈ handlerReadPcs → ctx.caller = poolManager) F := by
  obtain ⟨route⟩ := routeOf (sel := Bytes.toU256 [0x91, 0xdd, 0x73, 0x46]) (idx := 358)
    (by decide +kernel)
  exact dispatch_spineAll (Φ := fun x => x.start.pc ∈ handlerReadPcs → ctx.caller = poolManager)
    (K := fun _ => True) (fun _ _ hr h => absurd h hr) route
    (target := t_0209_c358) rfl (by decide) hs hc hctx (fun _ _ => trivial) hst selector long sized
    fun _ hs hc _ => callback_arm hs hc hctx

end Blanc.Lift.UniswapV4.PositionManager.ShellReadsWalk
