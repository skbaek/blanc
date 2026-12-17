import Jaune.WordFacts
import Jaune.FrameRun.Entered
import Blanc.Lift.StorageQuiet
import Blanc.Lift.SpinePrefixStep

/-! # Solidity selector trees over a certified frame prefix

Both arms of each ordering test must pass the check. Equality tests alone
identify handlers, so coverage does not depend on sorted or distinct literals. -/

namespace Blanc.Lift.BinaryDispatch

open Jaune Blanc.Chain

/-- Revert with an empty byte slice. -/
def reject : SFunc :=
  .next (.push [0] (by decide)) (.next (.plain (.dup 0)) (.last .revert))

/-- The tree can only dispatch to approved selector/index pairs or revert. -/
inductive Covered (allow : U256 → Nat → Bool) (fallback : Nat) : SFunc → Prop where
  | stop : Covered allow fallback reject
  | exit {bs : Bytes} {hb : bs.length ≤ 32} :
      Covered allow fallback (.next (.push bs hb) (.jump fallback))
  | label {t : SFunc} (rest : Covered allow fallback t) : Covered allow fallback (.dest t)
  | test {bs ds : Bytes} {hb : bs.length ≤ 32} {hd : ds.length ≤ 32} {f : SFunc} {i : Nat}
      (ok : allow (Bytes.toU256 bs) i = true) (rest : Covered allow fallback f) :
      Covered allow fallback (.next (.plain (.dup 0)) (.next (.push bs hb) (.next (.plain .eq)
        (.next (.push ds hd) (.branchTo f i)))))
  | fork {bs ds : Bytes} {hb : bs.length ≤ 32} {hd : ds.length ≤ 32} {f g : SFunc}
      (left : Covered allow fallback f) (right : Covered allow fallback g) :
      Covered allow fallback (.next (.plain (.dup 0)) (.next (.push bs hb) (.next (.plain .gt)
        (.next (.push ds hd) (.branch f g)))))

/-- Compute a proof for a finite tree. Running out of depth is inconclusive. -/
def verify (allow : U256 → Nat → Bool) (fallback : Nat) :
    Nat → (t : SFunc) → Option (PLift (Covered allow fallback t))
  | _ + 1, .next (.push [0] _) (.next (.plain (.dup 0)) (.last .revert)) => some ⟨.stop⟩
  | _ + 1, .next (.push _ _) (.jump i) =>
      if h : i = fallback then some ⟨h.symm ▸ Covered.exit (fallback := fallback)⟩ else none
  | n + 1, .dest t => (verify allow fallback n t).map fun r => ⟨.label r.down⟩
  | n + 1, .next (.plain (.dup 0)) (.next (.push bs _) (.next (.plain .eq)
      (.next (.push _ _) (.branchTo f i)))) =>
      if h : allow (Bytes.toU256 bs) i = true then
        (verify allow fallback n f).map fun r => ⟨.test h r.down⟩
      else none
  | n + 1, .next (.plain (.dup 0)) (.next (.push _ _) (.next (.plain .gt)
      (.next (.push _ _) (.branch f g)))) => do
      let l ← verify allow fallback n f
      let r ← verify allow fallback n g
      return ⟨.fork l.down r.down⟩
  | _, _ => none

variable {R : Frame.Run.Node → Option Frame.Run.Node → Prop} [LoglessStep R] [SpineCut R]
  {c : Cert} {allow : U256 → Nat → Bool} {fallback : Nat} {t : SFunc}
  {ctx : CallContext} {sel : U256} {M : Memory} {W : World} {nd : Frame.Run.Node}

/-- A hit preserves context, selector stack, memory and world. Cuts and
reverts have no handler obligation. -/
theorem Covered.enter (tree : Covered allow fallback t)
    (bad : c.prog[fallback]? = some (.dest reject))
    (hs : SFunc.RunPrefix c nd t none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = [sel]) (hm : nd.start.state.memory.ByteEq M)
    (hw : nd.start.state.world = W)
    (stop : ∀ x, SFunc.RunPrefix c x (.last .revert) none → R x none)
    (body : ∀ i f x, allow sel i = true → c.prog[i]? = some f → SFunc.RunPrefix c x f none →
      x.start.context = ctx → x.start.state.stack = [sel] → x.start.state.memory.ByteEq M →
      x.start.state.world = W → R x none) : R nd none := by
  induction tree generalizing nd with
  | stop =>
    unfold reject at hs
    step_spine_all
    exact stop _ hs
  | exit =>
    step_spine
    apply cpsPre_jump bad hs hc hst hm hw
    intro nx hs hc hst hm hw
    unfold reject at hs
    step_spine_all
    exact stop _ hs
  | label _ ih =>
    step_spine
    exact ih hs hc hst hm hw
  | test ok _ ih =>
    step_spine_all
    apply cpsPre_branchTo hs hc hst hm hw
    · intro nx _ run cx st mem w
      exact ih run cx st mem w
    · intro nx f nz found run cx st mem w
      exact body _ _ nx ((U256.eqCheck_ne_zero_iff.mp nz) ▸ ok) found run cx st mem w
  | fork _ _ ihl ihr =>
    step_spine_all
    apply cpsPre_branch hs hc hst hm hw
    · intro nx _ run cx st mem w
      exact ihl run cx st mem w
    · intro nx _ run cx st mem w
      exact ihr run cx st mem w

/-- Common nonpayable prologue with the free memory pointer set to 128. -/
def entry (ds : Bytes) (hd : ds.length ≤ 32) (tree : SFunc) : SFunc :=
  let load := SFunc.next (.push [0] (by decide)) (.next (.plain .calldataload)
    (.next (.push [0xe0] (by decide)) (.next (.plain .shr) tree)))
  let size := SFunc.dest (.next (.plain .pop) (.next (.push [4] (by decide))
    (.next (.plain .calldatasize) (.next (.plain .lt) (.next (.push ds hd)
      (.branch load (.dest reject)))))))
  .next (.push [0x80] (by decide)) (.next (.push [0x40] (by decide)) (.next (.plain .mstore)
    (.next (.plain .callvalue) (.next (.plain (.dup 0)) (.next (.plain .iszero)
      (.next (.push [0, 0x10] (by decide)) (.branch reject size)))))))

/-- The high four bytes of the calldata word, padded with zero. -/
def word (cd : Bytes) : U256 := Bytes.toU256 (cd.sliceD 0 32 0) >>> (Bytes.toU256 [0xe0]).toNat

/-- Execute the prologue and checked search, including partial runs. -/
theorem dispatch {n : Nat} {ds : Bytes} {hd : ds.length ≤ 32}
    (checked : (verify allow fallback n t).isSome = true)
    (bad : c.prog[fallback]? = some (.dest reject))
    (hs : SFunc.RunPrefix c nd (entry ds hd t) none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = []) (hm : nd.start.state.memory.ByteEq M)
    (hw : nd.start.state.world = W)
    (stop : ∀ x, SFunc.RunPrefix c x (.last .revert) none → R x none)
    (body : ∀ i f x, allow (word ctx.calldata) i = true → c.prog[i]? = some f →
      SFunc.RunPrefix c x f none → x.start.context = ctx → x.start.state.stack = [word ctx.calldata] →
      x.start.state.memory.ByteEq (M.write 0x40 (Bytes.toU256 [0x80]).toBytes) →
      x.start.state.world = W → R x none) : R nd none := by
  dsimp only [entry] at hs
  repeat step_spine_input
  apply cpsPre_branch hs hc hst hm hw
  · intro nx _ hs hc hst hm hw
    unfold reject at hs
    step_spine_all
    exact stop _ hs
  · intro nx _ hs hc hst hm hw
    repeat step_spine_input
    apply cpsPre_branch hs hc hst hm hw
    · intro nx _ hs hc hst hm hw
      iterate 4 step_spine_input
      exact ((verify allow fallback n t).get checked).down.enter bad hs hc hst hm hw stop body
    · intro nx _ hs hc hst hm hw
      unfold reject at hs
      step_spine_all
      exact stop _ hs

/-- Candidate lookup for a compiler's binary search. Correctness for a
particular tree is checked separately by `verify` over *all* equality arms. -/
def handler (fallback : Nat) (sel : U256) : Nat → SFunc → Nat
  | n + 1, .dest t => handler fallback sel n t
  | n + 1, .next (.plain (.dup 0)) (.next (.push bs _) (.next (.plain .eq)
      (.next (.push _ _) (.branchTo f i)))) =>
      if Bytes.toU256 bs = sel then i else handler fallback sel n f
  | n + 1, .next (.plain (.dup 0)) (.next (.push bs _) (.next (.plain .gt)
      (.next (.push _ _) (.branch f g)))) =>
      handler fallback sel n (if sel.toNat < (Bytes.toU256 bs).toNat then g else f)
  | _, _ => fallback

/-- Entry data for a certified nonpayable dispatcher. -/
structure Search (c : Cert) where
  ds : Bytes
  hd : ds.length ≤ 32
  tree : SFunc
  depth : Nat
  fallback : Nat
  start : c.prog[0]? = some (entry ds hd tree)
  bad : c.prog[fallback]? = some (.dest reject)
  checked : (verify (fun s i => handler fallback s depth tree == i) fallback depth tree).isSome = true

/-- Index of the only handler reachable for this input, defaulting to rejection. -/
def Search.index (d : Search c) (s : U256) := handler d.fallback s d.depth d.tree

/-- Memory seen by the handler after the initial free pointer write. -/
def initial : Memory := Memory.empty.write 0x40 (Bytes.toU256 [0x80]).toBytes

/-- Eliminate dispatch on a frame starting from its semantic entry state. -/
theorem Search.run (d : Search c) {F : Frame.Run.Node} {code : ByteArray}
    (certified : Cert.check code c = true) (bytes : F.start.context.code = code)
    (entered : F.start.Entered) (selector : word F.start.context.calldata = sel)
    (stop : ∀ x, SFunc.RunPrefix c x (.last .revert) none → R x none)
    (body : ∀ f x, c.prog[d.index sel]? = some f → SFunc.RunPrefix c x f none →
      x.start.context = F.start.context → x.start.state.stack = [sel] →
      x.start.state.memory.ByteEq initial → x.start.state.world = F.start.state.world → R x none) :
    R F none := by
  obtain ⟨f, found, run⟩ := lift_prefix_node certified bytes entered.pc
  cases Option.some.inj (found.symm.trans d.start)
  have empty : F.start.state.memory = Memory.empty := entered.memory
  have mem : F.start.state.memory.ByteEq Memory.empty := by rw [empty]; exact fun _ => rfl
  refine dispatch d.checked d.bad run rfl entered.stack mem
    rfl stop ?_
  intro i f x ok entry hs hc hst hm hw
  rw [selector] at ok hst
  cases beq_iff_eq.mp ok
  exact body f x entry hs hc hst hm hw

/-- Route a known selector directly to the corresponding implementation. -/
theorem Search.toHandler (d : Search c) {F : Frame.Run.Node} {code : ByteArray} {target : SFunc}
    (certified : Cert.check code c = true) (bytes : F.start.context.code = code)
    (entered : F.start.Entered) (selector : word F.start.context.calldata = sel)
    (lookup : c.prog[d.index sel]? = some target)
    (stop : ∀ x, SFunc.RunPrefix c x (.last .revert) none → R x none)
    (body : ∀ x, SFunc.RunPrefix c x target none → x.start.context = F.start.context →
      x.start.state.stack = [sel] → x.start.state.memory.ByteEq initial →
      x.start.state.world = F.start.state.world → R x none) : R F none := by
  refine d.run certified bytes entered selector stop ?_
  intro f x found
  cases Option.some.inj (found.symm.trans lookup)
  exact body x

/-- Outside the listed selectors, a verified mask closed under internal jumps
and calls gives storage preservation, including the fallback case. -/
theorem Search.quiet (d : Search c) {F : Frame.Run.Node} {code : ByteArray} {mask : List Bool}
    {active : List U256} (certified : Cert.check code c = true) (bytes : F.start.context.code = code)
    (entered : F.start.Entered)
    (checked : entriesOpsOk storageQuietOp c.prog mask = true)
    (covered : (verify (fun s i => mask.getD i false || active.contains s)
      d.fallback d.depth d.tree).isSome = true)
    (outside : word F.start.context.calldata ∉ active) : StorageQuiet F none := by
  obtain ⟨f, found, run⟩ := lift_prefix_node certified bytes entered.pc
  cases Option.some.inj (found.symm.trans d.start)
  refine dispatch covered d.bad run rfl entered.stack (fun _ => rfl) rfl
    (fun _ h => StorageQuiet.revert h) ?_
  intro i f x ok entry run _ _ _ _
  simp only [Bool.or_eq_true, List.contains_iff_mem] at ok
  have free := ok.resolve_right outside
  exact StorageQuiet.of_tree checked run (entry_opsOk checked free entry)

end Blanc.Lift.BinaryDispatch
