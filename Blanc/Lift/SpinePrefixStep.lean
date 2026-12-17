import Blanc.Lift.SpinePrefixRun
import Blanc.Lift.SpineStep

/-!
# Walking a prefix run: the `cpsStep_*` lemmas for `SFunc.RunPrefix`

A walk over `SFunc.RunSpine` proves a continuation property `R` backwards over the steps it
passes (`SpineStep R`, or the weaker `LoglessStep R` when `R` speaks of the logs). Over a prefix run it must also hold where the frame stopped: at a `cut`
whose operation is quiet and not a store, `R` must hold of a node with no continuation
(`SpineCut R`). For the walks' usual `R` (every store and call ahead of the node is as the walk
says) this is immediate: the node's spine is itself, and it neither stores nor calls.

Each `cpsPre_X` below is `cpsStep_X` (`Blanc/Lift/SpineStep.lean`) with `SFunc.RunPrefix` for
`SFunc.RunSpine`, `SpineCut R` added, and one more case, the cut. The tactics `step_spine`,
`step_spine_all` and `step_spine_input` gain rules for prefix runs, tried before the old ones, so a
walk's tactic script is unchanged when its relation becomes `RunPrefix`.
-/

namespace Blanc.Lift

open Jaune Blanc.Chain

/-- A continuation property that holds where a frame stopped after an operation that cannot
call out, finish the frame, or write persistent storage. -/
class SpineCut (R : Frame.Run.Node → Option Frame.Run.Node → Prop) : Prop where
  cut {nd : Frame.Run.Node} {op : Op} (hop : nd.start.getOp = some op) (quiet : OpQuiet (some op) = true)
    (noStore : op ≠ .next (.plain .sstore)) (last : nd.parentNext = none) : R nd none

/-- Follow a resolved jump to its checked program entry. -/
theorem cpsPre_jump {R : Frame.Run.Node → Option Frame.Run.Node → Prop} [walk : LoglessStep R] [cutR : SpineCut R]
    {c : Cert} {nd : Frame.Run.Node} {endN : Option Frame.Run.Node} {idx : Nat} {f : SFunc} {ctx : CallContext}
    {M : Memory} {W : World} {d : U256} {rest : List U256}
    (entry : c.prog[idx]? = some f) (hs : SFunc.RunPrefix c nd (.jump idx) endN)
    (hc : nd.start.context = ctx) (hst : nd.start.state.stack = d :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (k : ∀ nx, SFunc.RunPrefix c nx f endN → nx.start.context = ctx → nx.start.state.stack = rest →
      nx.start.state.memory.ByteEq M → nx.start.state.world = W → R nx endN) : R nd endN := by
  cases hs with
  | cut hop hpn => exact cutR.cut hop rfl (by intro h; cases h) hpn
  | jump _ hg hop hn pb run =>
    cases Option.some.inj (hg.symm.trans entry)
    have st := pb.stack_eq
    rw [hst, List.singleton_append] at st
    exact walk.step hop rfl (by intro h; cases h) (by intro _ h; cases h) hn (k _ run ((Blanc.Lift.parentNext_context hn).1.trans hc)
      (List.cons.inj st).2.symm (fun j => (congrArg (fun m => m.byteAt j) pb.memory_eq).trans (hm j))
      (pb.world_eq.trans hw))

section CpsPrefixWorld

variable {c : Cert} {nd : Frame.Run.Node} {f : SFunc} {endN : Option Frame.Run.Node}
  {R : Frame.Run.Node → Option Frame.Run.Node → Prop} [walk : LoglessStep R] [cutR : SpineCut R] {ctx : CallContext} {mem : Memory} {W : Jaune.World}

theorem cpsPre_push {bs : Bytes} {hb : bs.length ≤ 32} {st : List U256}
    (hs : SFunc.RunPrefix c nd (.next (.push bs hb) f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = st) (hmem : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = W)
    (k : ∀ nx, SFunc.RunPrefix c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = bs.toU256 :: st → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = W → R nx endN) :
    R nd endN := by
  cases hs with
  | cut hop hpn => exact cutR.cut hop rfl (by intro h; cases h) hpn
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hmem', hw'⟩ := step_push hrun
    have hc' := (parentNext_context hpn).1.trans hctx
    rw [hst] at hst'
    have hm' : _ := fun j => (congrArg (fun m => m.byteAt j) hmem').trans (hmem j)
    exact walk.step hop rfl (by intro h; cases h) (by intro _ h; cases h) hpn (k _ hs' hc' hst' hm' (hw'.trans hw))

theorem cpsPre_dup {i : Fin 16} {st : List U256} {v : U256}
    (hs : SFunc.RunPrefix c nd (.next (.plain (.dup i)) f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = st) (hv : st[i.val]? = some v)
    (hmem : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = W)
    (k : ∀ nx, SFunc.RunPrefix c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = v :: st → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = W → R nx endN) :
    R nd endN := by
  cases hs with
  | cut hop hpn => exact cutR.cut hop rfl (by intro h; cases h) hpn
  | next hop hrun hpn _ hs' =>
    have hv' : nd.start.state.stack[i.val]? = some v := by rw [hst]; exact hv
    obtain ⟨hst', hmem', hw'⟩ := step_dup hv' hrun
    have hc' := (parentNext_context hpn).1.trans hctx
    rw [hst] at hst'
    have hm' : _ := fun j => (congrArg (fun m => m.byteAt j) hmem').trans (hmem j)
    exact walk.step hop rfl (by intro h; cases h) (by intro _ h; cases h) hpn (k _ hs' hc' hst' hm' (hw'.trans hw))

theorem cpsPre_swap {i : Fin 16} {x y : U256} {xs : List U256}
    (hs : SFunc.RunPrefix c nd (.next (.plain (.swap i)) f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = x :: xs) (hy : xs[i.val]? = some y)
    (hmem : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = W)
    (k : ∀ nx, SFunc.RunPrefix c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = y :: xs.set i.val x → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = W → R nx endN) :
    R nd endN := by
  cases hs with
  | cut hop hpn => exact cutR.cut hop rfl (by intro h; cases h) hpn
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hmem', hw'⟩ := step_swap hst hy hrun
    have hc' := (parentNext_context hpn).1.trans hctx
    have hm' : _ := fun j => (congrArg (fun m => m.byteAt j) hmem').trans (hmem j)
    exact walk.step hop rfl (by intro h; cases h) (by intro _ h; cases h) hpn (k _ hs' hc' hst' hm' (hw'.trans hw))

theorem cpsPre_pop {x : U256} {rest : List U256}
    (hs : SFunc.RunPrefix c nd (.next (.plain .pop) f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = x :: rest) (hmem : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = W)
    (k : ∀ nx, SFunc.RunPrefix c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = rest → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = W → R nx endN) :
    R nd endN := by
  cases hs with
  | cut hop hpn => exact cutR.cut hop rfl (by intro h; cases h) hpn
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hmem', hw'⟩ := step_pop hst hrun
    have hc' := (parentNext_context hpn).1.trans hctx
    have hm' : _ := fun j => (congrArg (fun m => m.byteAt j) hmem').trans (hmem j)
    exact walk.step hop rfl (by intro h; cases h) (by intro _ h; cases h) hpn (k _ hs' hc' hst' hm' (hw'.trans hw))

theorem cpsPre_unary {op : PlainOp} {fn : U256 → U256} {cost : Nat} {x : U256} {rest : List U256}
    (hne : op ≠ .sstore) (hf : PlainOp.family op = .word (.unary fn cost))
    (hs : SFunc.RunPrefix c nd (.next (.plain op) f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = x :: rest) (hmem : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = W)
    (k : ∀ nx, SFunc.RunPrefix c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = fn x :: rest → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = W → R nx endN) :
    R nd endN := by
  cases hs with
  | cut hop hpn => exact cutR.cut hop rfl (fun h => hne (by cases h; rfl)) hpn
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hmem', hw'⟩ := step_unary hf hst hrun
    have hc' := (parentNext_context hpn).1.trans hctx
    have hm' : _ := fun j => (congrArg (fun m => m.byteAt j) hmem').trans (hmem j)
    exact walk.step hop rfl (fun h => hne (by cases h; rfl))
      (fun _ h => by cases h; cases hf) hpn
      (k _ hs' hc' hst' hm' (hw'.trans hw))

theorem cpsPre_binary {op : PlainOp} {fn : U256 → U256 → U256} {cost : Nat} {x y : U256}
    {rest : List U256} (hne : op ≠ .sstore) (hf : PlainOp.family op = .word (.binary fn cost))
    (hs : SFunc.RunPrefix c nd (.next (.plain op) f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = x :: y :: rest) (hmem : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = W)
    (k : ∀ nx, SFunc.RunPrefix c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = fn x y :: rest → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = W → R nx endN) :
    R nd endN := by
  cases hs with
  | cut hop hpn => exact cutR.cut hop rfl (fun h => hne (by cases h; rfl)) hpn
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hmem', hw'⟩ := step_binary hf hst hrun
    have hc' := (parentNext_context hpn).1.trans hctx
    have hm' : _ := fun j => (congrArg (fun m => m.byteAt j) hmem').trans (hmem j)
    exact walk.step hop rfl (fun h => hne (by cases h; rfl))
      (fun _ h => by cases h; cases hf) hpn
      (k _ hs' hc' hst' hm' (hw'.trans hw))

theorem cpsPre_binary_shift {op : PlainOp} {fn : U256 → U256 → U256} {cost : Nat} {x y : U256}
    {rest : List U256} (hne : op ≠ .sstore)
    (hf : PlainOp.family op = .word { WordRow.binary fn cost with available := OpcodeRules.shifts })
    (hs : SFunc.RunPrefix c nd (.next (.plain op) f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = x :: y :: rest) (hmem : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = W)
    (k : ∀ nx, SFunc.RunPrefix c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = fn x y :: rest → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = W → R nx endN) :
    R nd endN := by
  cases hs with
  | cut hop hpn => exact cutR.cut hop rfl (fun h => hne (by cases h; rfl)) hpn
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hmem', hw'⟩ := step_binary_shift hf hst hrun
    have hc' := (parentNext_context hpn).1.trans hctx
    have hm' : _ := fun j => (congrArg (fun m => m.byteAt j) hmem').trans (hmem j)
    exact walk.step hop rfl (fun h => hne (by cases h; rfl))
      (fun _ h => by cases h; cases hf) hpn
      (k _ hs' hc' hst' hm' (hw'.trans hw))

theorem cpsPre_mload {i : U256} {rest : List U256}
    (hs : SFunc.RunPrefix c nd (.next (.plain .mload) f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = i :: rest) (hmem : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = W)
    (k : ∀ nx, SFunc.RunPrefix c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = mem.wordAt i.toNat :: rest → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = W → R nx endN) :
    R nd endN := by
  cases hs with
  | cut hop hpn => exact cutR.cut hop rfl (by intro h; cases h) hpn
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hmem', hw'⟩ := step_mload hst hrun
    have hc' := (parentNext_context hpn).1.trans hctx
    rw [Memory.wordAt_eq_of_agreeOn (hmem.agreeOn i.toNat (i.toNat + 32))] at hst'
    exact walk.step hop rfl (by intro h; cases h) (by intro _ h; cases h) hpn
      (k _ hs' hc' hst' (hmem'.trans hmem) (hw'.trans hw))

theorem cpsPre_mstore {i x : U256} {rest : List U256}
    (hs : SFunc.RunPrefix c nd (.next (.plain .mstore) f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = i :: x :: rest) (hmem : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = W)
    (k : ∀ nx, SFunc.RunPrefix c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = rest →
      nx.start.state.memory.ByteEq (mem.write i.toNat x.toBytes) →
      nx.start.state.world = W → R nx endN) :
    R nd endN := by
  cases hs with
  | cut hop hpn => exact cutR.cut hop rfl (by intro h; cases h) hpn
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hmem', hw'⟩ := step_mstore hst hrun
    have hc' := (parentNext_context hpn).1.trans hctx
    have hmw : _ := fun j =>
      (congrArg (fun m => m.byteAt j) hmem').trans (byteEq_write hmem i.toNat x.toBytes j)
    exact walk.step hop rfl (by intro h; cases h) (by intro _ h; cases h) hpn (k _ hs' hc' hst' hmw (hw'.trans hw))

theorem cpsPre_mstore_opaque {i x : U256} {rest : List U256}
    (hs : SFunc.RunPrefix c nd (.next (.plain .mstore) f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = i :: x :: rest) (hmem : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = W)
    (k : ∀ nx (mem' : Memory), SFunc.RunPrefix c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = rest → nx.start.state.memory.ByteEq mem' →
      nx.start.state.world = W → mem'.ByteEq (mem.write i.toNat x.toBytes) →
      R nx endN) :
    R nd endN :=
  cpsPre_mstore hs hctx hst hmem hw fun nx hs' hc' hst' hm' hw' =>
    k nx (mem.write i.toNat x.toBytes) hs' hc' hst' hm' hw' (fun _ => rfl)

theorem cpsPre_keccak256 {i sz : U256} {rest : List U256}
    (hs : SFunc.RunPrefix c nd (.next (.plain .keccak256) f) endN)
    (hctx : nd.start.context = ctx) (hst : nd.start.state.stack = i :: sz :: rest)
    (hmem : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = W)
    (k : ∀ nx, SFunc.RunPrefix c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = keccakBytes (mem.read i.toNat sz.toNat).1 :: rest →
      nx.start.state.memory.ByteEq mem → nx.start.state.world = W → R nx endN) :
    R nd endN := by
  cases hs with
  | cut hop hpn => exact cutR.cut hop rfl (by intro h; cases h) hpn
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hmem', hw'⟩ := step_keccak256 hst hrun
    have hc' := (parentNext_context hpn).1.trans hctx
    have readEq : (nd.start.state.memory.read i.toNat sz.toNat).1 = (mem.read i.toNat sz.toNat).1 :=
      Memory.read_eq_of_agreeOn (hmem.agreeOn _ _)
    rw [readEq] at hst'
    exact walk.step hop rfl (by intro h; cases h) (by intro _ h; cases h) hpn
      (k _ hs' hc' hst' (hmem'.trans hmem) (hw'.trans hw))

/-- `SLOAD` reads the word stored at the key in the world carried so far. -/
theorem cpsPre_sload {skey : U256} {rest : List U256}
    (hs : SFunc.RunPrefix c nd (.next (.plain .sload) f) endN)
    (hctx : nd.start.context = ctx) (hst : nd.start.state.stack = skey :: rest)
    (hmem : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = W)
    (k : ∀ nx, SFunc.RunPrefix c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = (Jaune.State.get W.state ctx.recipient).storage.get skey :: rest →
      nx.start.state.memory.ByteEq mem → nx.start.state.world = W → R nx endN) :
    R nd endN := by
  cases hs with
  | cut hop hpn => exact cutR.cut hop rfl (by intro h; cases h) hpn
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hmem', hw'⟩ := step_sload hst hrun
    have hc' := (parentNext_context hpn).1.trans hctx
    rw [hw, hctx] at hst'
    have hm' : _ := fun j => (congrArg (fun m => m.byteAt j) hmem').trans (hmem j)
    exact walk.step hop rfl (by intro h; cases h) (by intro _ h; cases h) hpn
      (k _ hs' hc' hst' hm' (hw'.trans hw))

theorem cpsPre_tload {skey : U256} {rest : List U256}
    (hs : SFunc.RunPrefix c nd (.next (.plain .tload) f) endN)
    (hctx : nd.start.context = ctx) (hst : nd.start.state.stack = skey :: rest)
    (hmem : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = W)
    (k : ∀ nx, SFunc.RunPrefix c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = (W.transientStorage.getD ctx.recipient .empty).get skey :: rest →
      nx.start.state.memory.ByteEq mem → nx.start.state.world = W → R nx endN) :
    R nd endN := by
  cases hs with
  | cut hop hpn => exact cutR.cut hop rfl (by intro h; cases h) hpn
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hmem', hw'⟩ := step_tload hst hrun
    have hc' := (parentNext_context hpn).1.trans hctx
    rw [hw, hctx] at hst'
    have hm' : _ := fun j => (congrArg (fun m => m.byteAt j) hmem').trans (hmem j)
    exact walk.step hop rfl (by intro h; cases h) (by intro _ h; cases h) hpn
      (k _ hs' hc' hst' hm' (hw'.trans hw))

theorem cpsPre_dest
    (hs : SFunc.RunPrefix c nd (.dest f) endN) (hctx : nd.start.context = ctx) {st : List U256}
    (hst : nd.start.state.stack = st) (hmem : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = W)
    (k : ∀ nx, SFunc.RunPrefix c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = st → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = W → R nx endN) :
    R nd endN := by
  cases hs with
  | cut hop hpn => exact cutR.cut hop rfl (by intro h; cases h) hpn
  | dest hop hpn hb hs' =>
    have hc' := (parentNext_context hpn).1.trans hctx
    have hs1 : _ := (Burn.stack_eq hb).trans hst
    have hm1 : _ := fun j => (congrArg (fun m => m.byteAt j) (Burn.memory_eq hb)).trans (hmem j)
    exact walk.step hop rfl (by intro h; cases h) (by intro _ h; cases h) hpn
      (k _ hs' hc' hs1 hm1 ((Burn.world_eq hb).trans hw))

theorem cpsPre_branch {g : SFunc} {d w : U256} {rest : List U256}
    (hs : SFunc.RunPrefix c nd (.branch f g) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = d :: w :: rest) (hmem : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = W)
    (kz : ∀ nx, w = 0 → SFunc.RunPrefix c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = rest → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = W → R nx endN)
    (knz : ∀ nx, w ≠ 0 → SFunc.RunPrefix c nx g endN → nx.start.context = ctx →
      nx.start.state.stack = rest → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = W → R nx endN) :
    R nd endN := by
  cases hs with
  | cut hop hpn => exact cutR.cut hop rfl (by intro h; cases h) hpn
  | zero d' hop hpn pb hs' =>
    have hc' := (parentNext_context hpn).1.trans hctx
    have hpb := pb.stack_eq
    rw [hst] at hpb
    obtain ⟨_, hwr⟩ := List.cons.inj hpb
    obtain ⟨hw0, hst'⟩ := List.cons.inj hwr
    have hm1 : _ := fun j => (congrArg (fun m => m.byteAt j) (PopBurn.memory_eq pb)).trans (hmem j)
    exact walk.step hop rfl (by intro h; cases h) (by intro _ h; cases h) hpn
      (kz _ hw0 hs' hc' hst'.symm hm1 ((PopBurn.world_eq pb).trans hw))
  | succ d' w' hwnz hop hpn pb hs' =>
    have hc' := (parentNext_context hpn).1.trans hctx
    have hpb := pb.stack_eq
    rw [hst] at hpb
    obtain ⟨_, hwr⟩ := List.cons.inj hpb
    obtain ⟨hweq, hst'⟩ := List.cons.inj hwr
    have hm1 : _ := fun j => (congrArg (fun m => m.byteAt j) (PopBurn.memory_eq pb)).trans (hmem j)
    exact walk.step hop rfl (by intro h; cases h) (by intro _ h; cases h) hpn
      (knz _ (by rw [hweq]; exact hwnz) hs' hc' hst'.symm hm1 ((PopBurn.world_eq pb).trans hw))

theorem cpsPre_branchTo {idx : Nat} {d w : U256} {rest : List U256}
    (hs : SFunc.RunPrefix c nd (.branchTo f idx) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = d :: w :: rest) (hmem : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = W)
    (kz : ∀ nx, w = 0 → SFunc.RunPrefix c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = rest → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = W → R nx endN)
    (knz : ∀ nx g, w ≠ 0 → c.prog[idx]? = some g → SFunc.RunPrefix c nx g endN → nx.start.context = ctx →
      nx.start.state.stack = rest → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = W → R nx endN) :
    R nd endN := by
  cases hs with
  | cut hop hpn => exact cutR.cut hop rfl (by intro h; cases h) hpn
  | toZero d' hop hpn pb hs' =>
    have hc' := (parentNext_context hpn).1.trans hctx
    have hpb := pb.stack_eq
    rw [hst] at hpb
    obtain ⟨_, hwr⟩ := List.cons.inj hpb
    obtain ⟨hw0, hst'⟩ := List.cons.inj hwr
    have hm1 : _ := fun j => (congrArg (fun m => m.byteAt j) (PopBurn.memory_eq pb)).trans (hmem j)
    exact walk.step hop rfl (by intro h; cases h) (by intro _ h; cases h) hpn
      (kz _ hw0 hs' hc' hst'.symm hm1 ((PopBurn.world_eq pb).trans hw))
  | toSucc d' w' hwnz hg hop hpn pb hs' =>
    have hc' := (parentNext_context hpn).1.trans hctx
    have hpb := pb.stack_eq
    rw [hst] at hpb
    obtain ⟨_, hwr⟩ := List.cons.inj hpb
    obtain ⟨hweq, hst'⟩ := List.cons.inj hwr
    have hm1 : _ := fun j => (congrArg (fun m => m.byteAt j) (PopBurn.memory_eq pb)).trans (hmem j)
    exact walk.step hop rfl (by intro h; cases h) (by intro _ h; cases h) hpn
      (knz _ _ (by rw [hweq]; exact hwnz) hg hs' hc' hst'.symm hm1 ((PopBurn.world_eq pb).trans hw))

/-- A context word is pushed without changing memory or world. -/
theorem cpsPre_contextWord {op : PlainOp} {word : CallContext → U256} {st : List U256}
    (plainOnly : op ≠ .sstore ∧ ∀ n, op ≠ .log n)
    (effect : ∀ {cx : CallContext} {s s' : Frame.State}, NextOp.Run cx s (.plain op) s' →
      s'.stack = word cx :: s.stack ∧ s'.memory = s.memory ∧ s'.world = s.world)
    (hs : SFunc.RunPrefix c nd (.next (.plain op) f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = st) (hmem : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = W)
    (k : ∀ nx, SFunc.RunPrefix c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = word ctx :: st → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = W → R nx endN) : R nd endN := by
  cases hs with
  | cut hop hpn => exact cutR.cut hop rfl (fun h => plainOnly.1 (NextOp.plain.inj (Op.next.inj h))) hpn
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hmem', hw'⟩ := effect hrun
    rw [hst, hctx] at hst'
    exact walk.step hop rfl (fun h => plainOnly.1 (NextOp.plain.inj (Op.next.inj h)))
      (fun n h => plainOnly.2 n (NextOp.plain.inj (Op.next.inj h))) hpn
      (k _ hs' ((parentNext_context hpn).1.trans hctx) hst'
        (fun j => (congrArg (fun m => m.byteAt j) hmem').trans (hmem j)) (hw'.trans hw))

theorem cpsPre_caller {st : List U256}
    (hs : SFunc.RunPrefix c nd (.next (.plain .caller) f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = st) (hmem : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = W)
    (k : ∀ nx, SFunc.RunPrefix c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = ctx.caller.toU256 :: st → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = W → R nx endN) : R nd endN :=
  cpsPre_contextWord (by decide) (word := fun cx => cx.caller.toU256) step_caller hs hctx hst hmem hw k

theorem cpsPre_calldataload {offset : U256} {rest : List U256}
    (hs : SFunc.RunPrefix c nd (.next (.plain .calldataload) f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = offset :: rest) (hmem : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = W)
    (k : ∀ nx, SFunc.RunPrefix c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = Bytes.toU256 (ctx.calldata.sliceD offset.toNat 32 0) :: rest → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = W → R nx endN) : R nd endN := by
  cases hs with
  | cut hop hpn => exact cutR.cut hop rfl (by intro h; cases h) hpn
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hmem', hw'⟩ := step_calldataload hst hrun
    rw [hctx] at hst'
    exact walk.step hop rfl (by intro h; cases h) (by intro _ h; cases h) hpn
      (k _ hs' ((parentNext_context hpn).1.trans hctx) hst'
        (fun j => (congrArg (fun m => m.byteAt j) hmem').trans (hmem j)) (hw'.trans hw))

/-- An internal return pops its destination and resumes the original caller. -/
theorem cpsPre_ret {d : U256} {rest : List U256}
    (hs : SFunc.RunPrefix c nd .ret endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = d :: rest) (hm : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = W)
    (k : ∀ nx, endN = some nx → nx.start.context = ctx → nx.start.state.stack = rest →
      nx.start.state.memory.ByteEq mem → nx.start.state.world = W → R nx endN) : R nd endN := by
  cases hs with
  | cut hop hpn => exact cutR.cut hop rfl (by intro h; cases h) hpn
  | ret d' hop hn pb =>
    have stack := pb.stack_eq
    rw [hst, List.singleton_append] at stack
    exact walk.step hop rfl (by intro h; cases h) (by intro _ h; cases h) hn (k _ rfl ((parentNext_context hn).1.trans hc)
      (List.cons.inj stack).2.symm (fun j => (congrArg (fun m => m.byteAt j) pb.memory_eq).trans (hm j))
      (pb.world_eq.trans hw))

end CpsPrefixWorld


open Lean in
macro_rules
  | `(tactic| step_spine) => do
    let hs := mkIdent `hs
    let hc := mkIdent `hc
    let hst := mkIdent `hst
    let hm := mkIdent `hm
    let hw := mkIdent `hw
    let nx := mkIdent `nx
    `(tactic|
      first
      | (apply Blanc.Lift.cpsPre_push $hs $hc $hst $hm $hw; intro $nx $hs $hc $hst $hm $hw)
      | (apply Blanc.Lift.cpsPre_dup $hs $hc $hst rfl $hm $hw; intro $nx $hs $hc $hst $hm $hw)
      | (apply Blanc.Lift.cpsPre_swap $hs $hc $hst rfl $hm $hw; intro $nx $hs $hc $hst $hm $hw)
      | (apply Blanc.Lift.cpsPre_binary (by decide) rfl $hs $hc $hst $hm $hw; intro $nx $hs $hc $hst $hm $hw)
      | (apply Blanc.Lift.cpsPre_mstore $hs $hc $hst $hm $hw; intro $nx $hs $hc $hst $hm $hw)
      | (apply Blanc.Lift.cpsPre_mload $hs $hc $hst $hm $hw; intro $nx $hs $hc $hst $hm $hw)
      | (apply Blanc.Lift.cpsPre_unary (by decide) rfl $hs $hc $hst $hm $hw; intro $nx $hs $hc $hst $hm $hw)
      | (apply Blanc.Lift.cpsPre_pop $hs $hc $hst $hm $hw; intro $nx $hs $hc $hst $hm $hw)
      | (apply Blanc.Lift.cpsPre_dest $hs $hc $hst $hm $hw; intro $nx $hs $hc $hst $hm $hw)
      | (apply Blanc.Lift.cpsPre_binary_shift (by decide) rfl $hs $hc $hst $hm $hw; intro $nx $hs $hc $hst $hm $hw)
      | (apply Blanc.Lift.cpsPre_keccak256 $hs $hc $hst $hm $hw; intro $nx $hs $hc $hst $hm $hw)
      | (apply Blanc.Lift.cpsPre_sload $hs $hc $hst $hm $hw; intro $nx $hs $hc $hst $hm $hw)
      | (apply Blanc.Lift.cpsPre_caller $hs $hc $hst $hm $hw; intro $nx $hs $hc $hst $hm $hw))

open Lean in
macro_rules
  | `(tactic| step_spine_input) => do
    let hs := mkIdent `hs
    let hc := mkIdent `hc
    let hst := mkIdent `hst
    let hm := mkIdent `hm
    let hw := mkIdent `hw
    let nx := mkIdent `nx
    `(tactic|
      first
      | step_spine
      | (apply Blanc.Lift.cpsPre_tload $hs $hc $hst $hm $hw; intro $nx $hs $hc $hst $hm $hw)
      | (apply Blanc.Lift.cpsPre_contextWord (by decide) (word := CallContext.value) step_callvalue $hs $hc $hst $hm $hw; intro $nx $hs $hc $hst $hm $hw)
      | (apply Blanc.Lift.cpsPre_contextWord (by decide) (word := fun cx => cx.calldata.length.toU256) step_calldatasize $hs $hc $hst $hm $hw; intro $nx $hs $hc $hst $hm $hw)
      | (apply Blanc.Lift.cpsPre_calldataload $hs $hc $hst $hm $hw; intro $nx $hs $hc $hst $hm $hw))

end Blanc.Lift
