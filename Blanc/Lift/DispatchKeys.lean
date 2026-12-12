import Blanc.Lift.BinaryDispatch
import Blanc.Lift.LocalFrameStorage
import Blanc.Lift.StoreKeys
import Blanc.Lift.StorePrefix

/-! # Store-key analysis after a checked selector search -/

namespace Blanc.Lift.BinaryDispatch

open Jaune Blanc.Chain Blanc.Lift.Keys

/-- Only the frame size is known at these internal entry points. -/
def unknownEntries (c : Cert) (ids : List Nat) : List (Option KState) :=
  c.entries.zipIdx.map fun (e, i) =>
    if ids.contains i then some ⟨List.replicate e.frame.length .top, .top, .top⟩ else none

/-- The dispatcher passes one selector word to each handler. -/
def handlerState : KState := ⟨[.top], .top, .top⟩

/-- Accepted keys, witnessed by words hashed on the spine of this frame. -/
def AcceptedAt (base : U256) (F : Frame.Run.Node) (ok : SVal → Bool) (x : Frame.Run.Node) : Prop :=
  ∃ v, ok v = true ∧ v.Matches base ((Frame.Run.spine F.run).flatMap nodePre) (SStoreKey x)

abbrev Accepted := AcceptedAt 0

/-- A key checked against its earlier hashes is accepted in any enclosing
frame whose spine contains the checked region. -/
theorem acceptedIn {F x : Frame.Run.Node} {ok okT : SVal → Bool} {base : U256}
    (keys : StoreKeysOk base [] ok okT x)
    (loc : (⟨some F⟩ : SpineOrigin).At x) : SpineSStoreP x (AcceptedAt base F ok) := by
  intro y mem st
  obtain ⟨P, L, split, atY⟩ := keys.keyOk_of_mem mem
  refine (atY.mono ?_).1 st.1
  intro p hp
  rw [List.nil_append, List.mem_flatMap] at hp
  obtain ⟨z, member, hashed⟩ := hp
  apply List.mem_flatMap.mpr
  refine ⟨z, (loc F rfl).subset ?_, hashed⟩
  rw [split]
  exact List.mem_append_left _ member

variable {c : Cert} {F : Frame.Run.Node} {code : ByteArray}

/-- Apply the checked store-key analysis only to the selected handlers and their
internal callees. The hash witnesses are taken from the original frame. -/
theorem Search.keysWith (d : Search c) {transfer : KeyStep} {base : U256} {ann : List (Option KState)} {ok : SVal → Bool}
    {sels : List U256} (certified : Cert.check code c = true)
    (bytes : F.start.context.code = code) (entered : F.start.Entered)
    (sound : StepSound transfer base F.start.context)
    (checked : entriesKWith transfer c.prog c.entries ann ok (fun _ => true) = true)
    (targets : sels.all (fun s => targetOk ann (d.index s) handlerState) = true)
    (which : word F.start.context.calldata ∈ sels) : SpineSStoreP F (AcceptedAt base F ok) := by
  let origin : SpineOrigin := ⟨some F⟩
  suffices h : LocatedStores origin (AcceptedAt base F ok) F none from
    (h fun _ eq => by cases Option.some.inj eq; exact List.suffix_rfl).done
  refine d.run certified bytes entered rfl (fun _ h _ => StoresToReturn.halt h) ?_
  intro f x found run ctx stack _ _ loc _ y mem st
  obtain ⟨t, _, le, valid⟩ := entriesKWith_entry checked (List.all_eq_true.mp targets _ which) found
  have start : handlerState.Matches base [] x.start.state :=
    ⟨⟨[_], [], stack, .cons trivial .nil⟩, trivial, trivial⟩
  have keys := SFunc.RunPrefix.keys_of_treeWith checked run (by rw [ctx]; exact sound)
    valid (start.of_le le)
    (fun _ eq => by cases eq)
  exact acceptedIn keys loc y mem st

/-- Standard storage analysis without a distinguished caller. -/
theorem Search.keys (d : Search c) {ann : List (Option KState)} {ok : SVal → Bool}
    {sels : List U256} (certified : Cert.check code c = true)
    (bytes : F.start.context.code = code) (entered : F.start.Entered)
    (checked : entriesK c.prog c.entries ann ok (fun _ => true) = true)
    (targets : sels.all (fun s => targetOk ann (d.index s) handlerState) = true)
    (which : word F.start.context.calldata ∈ sels) : SpineSStoreP F (Accepted F ok) :=
  d.keysWith (transfer := kNext) certified bytes entered (fun hk hm run => kNext_sound hk hm run)
    checked targets which

/-- Use the distinguished word of the storage analysis for the frame's caller.
All other instructions use the standard transfer. -/
def callerStep : KeyStep
  | .plain .caller, a => some ⟨.base 0 :: a.stk, a.m0, a.m1⟩
  | n, a => kNext n a

theorem callerStep_sound (ctx : CallContext) : StepSound callerStep ctx.caller.toU256 ctx := by
  intro H s s' n a a' hk hm run
  unfold callerStep at hk
  split at hk
  · cases Option.some.inj hk
    obtain ⟨stack, mem, _⟩ := step_caller run
    obtain ⟨⟨words, tail, before, vals⟩, m0, m1⟩ := hm
    refine ⟨⟨_ :: words, tail, by rw [stack, before]; rfl, .cons ?_ ?_⟩, ?_, ?_⟩
    · rw [SVal.Matches, U256.add_zero]
    · exact vals.imp fun _ _ h => h.mono (fun _ p => List.mem_append_left _ p)
    · rw [mem]
      exact m0.mono (fun _ p => List.mem_append_left _ p)
    · rw [mem]
      exact m1.mono (fun _ p => List.mem_append_left _ p)
  · exact kNext_sound hk hm run

/-- No persistent writes by this frame, even when it can call other frames.
The statement deliberately concerns only its own spine. -/
theorem Search.noStores (d : Search c) {mask : List Bool} {sel : U256} {target : SFunc}
    (certified : Cert.check code c = true) (bytes : F.start.context.code = code)
    (entered : F.start.Entered) (selector : word F.start.context.calldata = sel)
    (found : c.prog[d.index sel]? = some target)
    (checked : entriesNoSStore c.prog mask = true) (free : target.noSStore mask = true) :
    SpineSStoreP F (fun _ => False) := by
  apply StoresToReturn.done
  exact d.toHandler certified bytes entered selector found (fun _ h => StoresToReturn.halt h)
    fun _ h _ _ _ _ => StoresToReturn.quiet checked h free

/-- No external messages or self-destruction in the remaining frame. -/
def LocalOps (x : Frame.Run.Node) (_ : Option Frame.Run.Node) : Prop :=
  SpineAll (fun y => localStorageOp y.start.getOp = true) x

/-- A storage-quiet handler in particular makes no external calls. -/
theorem LocalOps.of_quiet {x : Frame.Run.Node} (quiet : StorageQuiet x none) : LocalOps x none := by
  intro n mem
  have ok : storageQuietOp n.start.getOp = true := quiet n mem
  unfold localStorageOp
  split
  · rename_i eq
    rw [eq] at ok
    cases ok
  · rename_i eq
    rw [eq] at ok
    cases ok
  · rfl

private theorem local_op {op : Op} (quiet : OpQuiet (some op) = true) :
    localStorageOp (some op) = true := by
  unfold localStorageOp
  split
  · rename_i h
    rw [h] at quiet
    cases quiet
  · rename_i h
    rw [h] at quiet
    cases quiet
  · rfl

instance : SpineStep LocalOps where
  step hop quiet _ next k := SpineAll.cons next (by rw [hop]; exact local_op quiet) k

instance : SpineCut LocalOps where
  cut hop quiet _ last := SpineAll.last last (by rw [hop]; exact local_op quiet)

/-- Opcode restrictions for a handler, including every step of its dispatch. -/
def HandlerOps (ok : Option Op → Bool) (x : Frame.Run.Node) (_ : Option Frame.Run.Node) : Prop :=
  SpineAll (fun y => ok y.start.getOp = true) x

/-- A permitted set can extend the local operations with selected message kinds. -/
theorem Search.handlerOps (d : Search c) {mask : List Bool} {sels : List U256}
    {ok : Option Op → Bool}
    (admitLocal : ∀ op, localStorageOp op = true → ok op = true)
    (certified : Cert.check code c = true) (bytes : F.start.context.code = code)
    (entered : F.start.Entered) (checked : entriesOpsOk ok c.prog mask = true)
    (targets : sels.all (fun s => mask.getD (d.index s) false) = true)
    (which : word F.start.context.calldata ∈ sels) : HandlerOps ok F none := by
  let : SpineStep (HandlerOps ok) := {
    step := fun hop quiet _ next k =>
      SpineAll.cons next (by rw [hop]; exact admitLocal _ (local_op quiet)) k }
  let : SpineCut (HandlerOps ok) := {
    cut := fun hop quiet _ last =>
      SpineAll.last last (by rw [hop]; exact admitLocal _ (local_op quiet)) }
  refine d.run (R := HandlerOps ok) certified bytes entered rfl ?_ ?_
  · intro x h
    refine SpineAll.halt (Φ := fun y => ok y.start.getOp = true) h ?_
    change ok (x.start.context.code.getOp x.start.pc) = true
    rw [h.headOp_eq]
    exact admitLocal _ rfl
  · intro f x found run _ _ _ _
    have free := entry_opsOk checked (List.all_eq_true.mp targets _ which) found
    exact run.spineAll_of_tree (inv := fun _ => True) checked (fun _ _ accepted => accepted)
      (fun _ _ _ _ _ => trivial) free trivial fun _ eq => by cases eq

/-- A separate check of the absence of messages allows an account's unwritten
slots to be compared at entry and exit. -/
theorem Search.localOps (d : Search c) {mask : List Bool} {sels : List U256}
    (certified : Cert.check code c = true) (bytes : F.start.context.code = code)
    (entered : F.start.Entered) (checked : entriesOpsOk localStorageOp c.prog mask = true)
    (targets : sels.all (fun s => mask.getD (d.index s) false) = true)
    (which : word F.start.context.calldata ∈ sels) : LocalOps F none :=
  d.handlerOps (fun _ h => h) certified bytes entered checked targets which

end Blanc.Lift.BinaryDispatch
