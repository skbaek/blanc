import Blanc.Lift.SpineStoreWalk
import Blanc.Lift.SpinePred
import Blanc.Lift.MemFacts
import Blanc.Lift.WordBits
import Blanc.Lift.SpinePrefixStep

/-! # Walking every store and every spawn ahead of a node

`Ahead F S C nd` says: if `nd` is a node of `F`'s own spine, every store ahead of it on that spine
satisfies `S` and every spawn ahead of it satisfies `C`. One walk of a certified tree proves both
kinds of fact, through message operations and stores (which a `SpineStep` walk cannot cross).

The walk is over a prefix run (`SFunc.RunPrefix`, `Blanc/Lift/SpinePrefixRun.lean`), so it covers
every frame, whatever its exit: where the frame stopped (`cut`), `Ahead` asks only the node's own
case (`ahead_end`, the `SpineCut` instance). -/

namespace Blanc.Lift

open Jaune Blanc.Chain

/-- Every store and every spawn ahead of `nd` on `F`'s own spine is as `S` and `C` say. -/
def Ahead (F : Frame.Run.Node) (S : Frame.Run.Node → Prop) (C : Frame.Run.Node → Spawn → Prop)
    (nd : Frame.Run.Node) (_ : Option Frame.Run.Node) : Prop :=
  Frame.Run.spine nd.run <:+ Frame.Run.spine F.run → ∀ x ∈ Frame.Run.spine nd.run,
    (IsSStoreNode x → S x) ∧ ∀ s, nodeSpawn x = some s → C x s

section

variable {F : Frame.Run.Node} {S : Frame.Run.Node → Prop} {C : Frame.Run.Node → Spawn → Prop}

private theorem ahead_cons {nd nx : Frame.Run.Node} {endN : Option Frame.Run.Node}
    (next : nd.parentNext = some nx)
    (here : nd ∈ Frame.Run.spine F.run → (IsSStoreNode nd → S nd) ∧ ∀ s, nodeSpawn nd = some s → C nd s)
    (k : Ahead F S C nx endN) : Ahead F S C nd endN := by
  intro loc x hx
  rw [spine_of_parentNext_some next] at loc hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact here (loc.subset List.mem_cons_self)
  · exact k ((List.suffix_cons _ _).trans loc) x hx

private theorem notStore {nd : Frame.Run.Node} {op : Op}
    (hop : nd.start.context.code.getOp nd.start.pc = some op) (ne : op ≠ .next (.plain .sstore)) :
    ¬ IsSStoreNode nd := fun st => ne (Option.some.inj (hop.symm.trans st.1))

private theorem notSpawn {nd : Frame.Run.Node} {op : Op}
    (hop : nd.start.context.code.getOp nd.start.pc = some op) (ne : ∀ m, op ≠ .next (.message m))
    (s : Spawn) : nodeSpawn nd ≠ some s := fun sp => by
  obtain ⟨m, hm⟩ := nodeSpawn_getOp sp
  exact ne m (Option.some.inj (hop.symm.trans hm))

instance : SpineStep (Ahead F S C) where
  step hop quiet noStore next k := ahead_cons next (fun _ =>
    ⟨fun st => (notStore hop noStore st).elim, fun s sp => (notSpawn hop (fun m h => by
      subst h; cases quiet) s sp).elim⟩) k

/-- At the frame's last node, `Ahead` is the node's own case. -/
theorem ahead_end {nd : Frame.Run.Node} {endN : Option Frame.Run.Node} (last : nd.parentNext = none)
    (here : (IsSStoreNode nd → S nd) ∧ ∀ s, nodeSpawn nd = some s → C nd s) : Ahead F S C nd endN := by
  intro _ x hx
  rw [spine_of_parentNext_none last] at hx
  cases List.mem_singleton.mp hx
  exact here

instance : SpineCut (Ahead F S C) where
  cut hop quiet noStore last := ahead_end last
    ⟨fun st => (notStore hop noStore st).elim, fun s sp => (notSpawn hop (fun m h => by
      subst h; cases quiet) s sp).elim⟩

/-- A cut at a tree position whose head operation is neither a store nor a message. -/
private theorem cutHere {nd : Frame.Run.Node} {f : SFunc}
    (hop : nd.start.context.code.getOp nd.start.pc = f.headOp)
    (hq : ∀ op, f.headOp = some op → op ≠ .next (.plain .sstore) ∧ ∀ m, op ≠ .next (.message m)) :
    (IsSStoreNode nd → S nd) ∧ ∀ s, nodeSpawn nd = some s → C nd s := by
  refine ⟨fun st => ?_, fun s sp => ?_⟩
  · exact ((hq _ (hop.symm.trans st.1)).1 rfl).elim
  · obtain ⟨m, hm⟩ := nodeSpawn_getOp sp
    exact ((hq _ (hop.symm.trans hm)).2 m rfl).elim

variable {c : Cert} {nd : Frame.Run.Node} {f : SFunc} {endN : Option Frame.Run.Node}

/-- Pass a store, proving `S` of it. -/
theorem Ahead.store (run : SFunc.RunPrefix c nd (.next (.plain .sstore) f) endN)
    (atNode : IsSStoreNode nd → S nd)
    (k : ∀ nx, nd.parentNext = some nx →
      NextOp.Run nd.start.context nd.start.state (.plain .sstore) nx.start.state →
      SFunc.RunPrefix c nx f endN → Ahead F S C nx endN) : Ahead F S C nd endN := by
  cases run with
  | cut hop hpn =>
    exact ahead_end hpn ⟨atNode, fun s sp => (notSpawn hop (fun _ h => by cases h) s sp).elim⟩
  | next hop hrun hpn _ hs' =>
    exact ahead_cons hpn (fun _ => ⟨atNode, fun s sp => (notSpawn hop (fun _ h => by cases h) s sp).elim⟩)
      (k _ hpn hrun hs')

/-- Pass a message operation, proving `C` of its spawn. -/
theorem Ahead.message {op : MessageOp} (run : SFunc.RunPrefix c nd (.next (.message op) f) endN)
    (atNode : ∀ s, nodeSpawn nd = some s → C nd s)
    (k : ∀ nx, nd.parentNext = some nx →
      NextOp.Run nd.start.context nd.start.state (.message op) nx.start.state →
      SFunc.RunPrefix c nx f endN → Ahead F S C nx endN) : Ahead F S C nd endN := by
  cases run with
  | cut hop hpn =>
    exact ahead_end hpn ⟨fun st => (notStore hop (fun h => by cases h) st).elim, atNode⟩
  | next hop hrun hpn _ hs' =>
    exact ahead_cons hpn (fun _ => ⟨fun st => (notStore hop (fun h => by cases h) st).elim, atNode⟩)
      (k _ hpn hrun hs')

/-- Pass a `STATICCALL`: its child reads its input from the walk's memory; the caller resumes
with one status word, the reply written to the output window, and any world. -/
theorem Ahead.staticcall {ctx : CallContext} {mem : Memory} {gas target ii size oi os : U256}
    {rest : List U256} (hn : ctx.block.rules.stateGas = none)
    (run : SFunc.RunPrefix c nd (.next (.message .staticcall) f) endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = gas :: target :: ii :: size :: oi :: os :: rest)
    (hm : nd.start.state.memory.ByteEq mem)
    (atNode : ∀ s, nodeSpawn nd = some s →
      s.child.message.context.calldata = (mem.read ii.toNat size.toNat).1 → C nd s)
    (k : ∀ nx (flag : U256) (bytes : Bytes), SFunc.RunPrefix c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = flag :: rest → bytes.length ≤ os.toNat →
      nx.start.state.memory.ByteEq (mem.write oi.toNat bytes) → Ahead F S C nx endN) :
    Ahead F S C nd endN := by
  have hop : nd.start.context.code.getOp nd.start.pc = some (.next (.message .staticcall)) := by
    cases run with
    | cut hop _ => exact hop
    | next hop _ _ _ _ => exact hop
  refine Ahead.message run ?_ ?_
  · intro s sp
    obtain ⟨pending, actual⟩ := message_spawn_of_nodeSpawn hop sp
    have data := (message_step_spawn_eq_of_staticcall hst (hc ▸ hn) actual).2.2.2.2.1
    exact atNode s sp (data.trans (Memory.read_eq_of_agreeOn (hm.agreeOn _ _)))
  · intro nx next step tail
    obtain ⟨⟨flag, stack⟩, bytes, len, memory⟩ := NextOp.staticcall_run_effects hst step
    exact k nx flag bytes tail ((parentNext_context next).1.trans hc) stack len
      (byteEq_of_eq memory (byteEq_write (fun j => (Memory.byteAt_extends _ _ j).trans (hm j)) _ _))

/-- Pass a `CALL`, as `Ahead.staticcall`. -/
theorem Ahead.call {ctx : CallContext} {mem : Memory} {gas target value ii size oi os : U256}
    {rest : List U256} (hn : ctx.block.rules.stateGas = none)
    (run : SFunc.RunPrefix c nd (.next (.message .call) f) endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = gas :: target :: value :: ii :: size :: oi :: os :: rest)
    (hm : nd.start.state.memory.ByteEq mem)
    (atNode : ∀ s, nodeSpawn nd = some s →
      s.child.message.context.calldata = (mem.read ii.toNat size.toNat).1 → C nd s)
    (k : ∀ nx (flag : U256) (bytes : Bytes), SFunc.RunPrefix c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = flag :: rest → bytes.length ≤ os.toNat →
      nx.start.state.memory.ByteEq (mem.write oi.toNat bytes) → Ahead F S C nx endN) :
    Ahead F S C nd endN := by
  have hop : nd.start.context.code.getOp nd.start.pc = some (.next (.message .call)) := by
    cases run with
    | cut hop _ => exact hop
    | next hop _ _ _ _ => exact hop
  refine Ahead.message run ?_ ?_
  · intro s sp
    obtain ⟨pending, actual⟩ := message_spawn_of_nodeSpawn hop sp
    have data := (message_step_spawn_eq_of_call hst (hc ▸ hn) actual).2.2.2.2.2.1
    exact atNode s sp (data.trans (Memory.read_eq_of_agreeOn (hm.agreeOn _ _)))
  · intro nx next step tail
    obtain ⟨⟨flag, stack⟩, bytes, len, memory⟩ := NextOp.call_run_effects hst step
    exact k nx flag bytes tail ((parentNext_context next).1.trans hc) stack len
      (byteEq_of_eq memory (byteEq_write (fun j => (Memory.byteAt_extends _ _ j).trans (hm j)) _ _))

/-- The last instruction of a frame neither stores nor spawns. -/
theorem Ahead.last {l : HaltOp} (run : SFunc.RunPrefix c nd (.last l) endN) : Ahead F S C nd endN := by
  cases run with
  | cut hop hpn =>
    exact ahead_end hpn ⟨fun st => (notStore hop (fun h => by cases h) st).elim,
      fun s sp => (notSpawn hop (fun _ h => by cases h) s sp).elim⟩
  | last hop _ hpn _ =>
    intro _ x hx
    rw [spine_of_parentNext_none hpn] at hx
    cases List.mem_singleton.mp hx
    exact ⟨fun st => (notStore hop (fun h => by cases h) st).elim,
      fun s sp => (notSpawn hop (fun _ h => by cases h) s sp).elim⟩

/-- Enter an internal helper, retaining its return continuation. -/
theorem Ahead.enterCall {idx : Nat} {g : SFunc} {ctx : CallContext} {mem : Memory} {W : World}
    {d : U256} {rest : List U256} (found : c.prog[idx]? = some g)
    (run : SFunc.RunPrefix c nd (.callNext idx f) endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = d :: rest) (hm : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = W)
    (k : ∀ nx ek, SFunc.RunPrefix c nx g ek → nx.start.context = ctx →
      nx.start.state.stack = rest → nx.start.state.memory.ByteEq mem → nx.start.state.world = W →
      (∀ mid, ek = some mid → SFunc.RunPrefix c mid f endN) → Ahead F S C nx ek) :
    Ahead F S C nd endN := by
  cases run with
  | cut hop hpn => exact SpineCut.cut (R := Ahead F S C) hop rfl (by intro h; cases h) hpn
  | callHalt d hg hop next burn subrun =>
    cases Option.some.inj (hg.symm.trans found)
    have st := burn.stack_eq
    rw [hst, List.singleton_append] at st
    exact SpineStep.step (R := Ahead F S C) hop rfl (by intro h; cases h) next
      (k _ none subrun ((parentNext_context next).1.trans hc) (List.cons.inj st).2.symm
        (byteEq_of_eq burn.memory_eq hm) (burn.world_eq.trans hw) (fun _ h => by cases h))
  | @callRet _ nx mid _ e _ _ _ d _ hg hop next burn subrun _ cont =>
    cases Option.some.inj (hg.symm.trans found)
    have st := burn.stack_eq
    rw [hst, List.singleton_append] at st
    exact SpineStep.step (R := Ahead F S C) hop rfl (by intro h; cases h) next
      (k nx (some mid) subrun ((parentNext_context next).1.trans hc) (List.cons.inj st).2.symm
        (byteEq_of_eq burn.memory_eq hm) (burn.world_eq.trans hw)
        (fun _ h => by cases Option.some.inj h; exact cont))

/-- Pass an internal helper whose result is not tracked: the body only has to hand `Ahead` back
to its return, and the caller resumes with the helper's declared number of results above the
helper's frame, in the same context. -/
theorem Ahead.callOver {idx : Nat} {g : SFunc} {e : Entry} {ctx : CallContext} {d : U256}
    {rest : List U256} (found : c.prog[idx]? = some g) (entry : c.entries[idx]? = some e)
    (run : SFunc.RunPrefix c nd (.callNext idx f) endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = d :: rest)
    (body : ∀ nx ek, SFunc.RunPrefix c nx g ek → nx.start.context = ctx →
      nx.start.state.stack = rest → (∀ mid, ek = some mid → Ahead F S C mid none) → Ahead F S C nx ek)
    (k : ∀ mid (out : List U256), out.length = e.rets → mid.start.context = ctx →
      mid.start.state.stack = out ++ rest.drop e.frame.length → SFunc.RunPrefix c mid f endN →
      Ahead F S C mid endN) : Ahead F S C nd endN := by
  cases run with
  | cut hop hpn => exact SpineCut.cut (R := Ahead F S C) hop rfl (by intro h; cases h) hpn
  | callHalt d hg hop next burn subrun =>
    cases Option.some.inj (hg.symm.trans found)
    have st := burn.stack_eq
    rw [hst, List.singleton_append] at st
    exact SpineStep.step (R := Ahead F S C) hop rfl (by intro h; cases h) next
      (body _ none subrun ((parentNext_context next).1.trans hc) (List.cons.inj st).2.symm
        (fun _ h => by cases h))
  | @callRet _ nx mid _ e' _ _ _ d he hg hop next burn subrun hstack cont =>
    cases Option.some.inj (hg.symm.trans found)
    cases Option.some.inj (he.symm.trans entry)
    have st := burn.stack_eq
    rw [hst, List.singleton_append] at st
    have enterStack : nx.start.state.stack = rest := (List.cons.inj st).2.symm
    have enterCtx := (parentNext_context next).1.trans hc
    obtain ⟨out, len, stack⟩ := hstack
    rw [enterStack] at stack
    have midCtx := subrun.end_context.1.trans enterCtx
    exact SpineStep.step (R := Ahead F S C) hop rfl (by intro h; cases h) next
      (body nx (some mid) subrun enterCtx enterStack
        (fun _ h => by cases Option.some.inj h; exact k mid out len midCtx stack cont))

/-- An input to an actually reached hash along the walk is in the frame's hash list. -/
theorem Ahead.hashInput {i len : U256} {rest : List U256} {mem : Memory}
    (run : SFunc.RunPrefix c nd (.next (.plain .keccak256) f) endN)
    (stack : nd.start.state.stack = i :: len :: rest) (memory : nd.start.state.memory.ByteEq mem)
    (k : (mem.read i.toNat len.toNat).1 ∈ (Frame.Run.spine F.run).filterMap (fun y => hashedAt? (bare y)) →
      Ahead F S C nd endN) : Ahead F S C nd endN := by
  intro loc
  have observed : nd ∈ Frame.Run.spine F.run := loc.subset (spine_self_mem nd)
  have op : nd.start.context.code.getOp nd.start.pc = some (.next (.plain .keccak256)) := by
    cases run with
    | cut hop _ => exact hop
    | next hop _ _ _ _ => exact hop
  have raw := nodeHash_keccak op stack
  have readEq : (nd.start.state.memory.read i.toNat len.toNat).1 = (mem.read i.toNat len.toNat).1 :=
    Memory.read_eq_of_agreeOn (memory.agreeOn _ _)
  have input : hashedAt? (bare nd) = some (mem.read i.toNat len.toNat).1 := by
    unfold nodeHash at raw
    cases input : hashedAt? (bare nd) with
    | none => rw [input] at raw; cases raw
    | some bytes =>
      rw [input, Option.toList_some, List.singleton_inj, readEq] at raw
      exact congrArg some raw
  exact k (List.mem_filterMap.mpr ⟨nd, observed, input⟩) loc

/-- Walk a mapping hash and expose both its exact digest and its recorded input. -/
theorem Ahead.mappingHash {ctx : CallContext} {mem : Memory} {W : World}
    {key base : U256} {rest : List U256}
    (run : SFunc.RunPrefix c nd (.next (.plain .keccak256) f) endN)
    (hc : nd.start.context = ctx) (hst : nd.start.state.stack = 0 :: 64 :: rest)
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = W)
    (input : (mem.read 0 64).1 = key.toBytes ++ base.toBytes)
    (k : ∀ nx, SFunc.RunPrefix c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = keccakTwoWords key base :: rest → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = W →
      key.toBytes ++ base.toBytes ∈ (Frame.Run.spine F.run).filterMap (fun y => hashedAt? (bare y)) →
      Ahead F S C nx endN) : Ahead F S C nd endN := by
  refine Ahead.hashInput run hst hm ?_
  intro observed
  change (mem.read 0 64).1 ∈ _ at observed
  rw [input] at observed
  refine cpsPre_keccak256 (R := Ahead F S C) run hc hst hm hw ?_
  intro nx next cx stack memory world
  change nx.start.state.stack = keccakBytes (mem.read 0 64).1 :: rest at stack
  rw [input] at stack
  exact k nx next cx stack memory world observed

/-! ### Regions with neither a store nor a message -/

/-- Decides conservatively that every path through `f` runs no `SSTORE` and no message
operation, through entries in `mask`. -/
def SFunc.aheadQuiet (mask : List Bool) : SFunc → Bool
  | .next (.message _) _ => false
  | .next n f => !nextOpIsSStore n && f.aheadQuiet mask
  | .pcAt _ f => f.aheadQuiet mask
  | .dest f => f.aheadQuiet mask
  | .branch f g => f.aheadQuiet mask && g.aheadQuiet mask
  | .branchTo f k => f.aheadQuiet mask && mask.getD k false
  | .jump k => mask.getD k false
  | .callNext k f => mask.getD k false && f.aheadQuiet mask
  | .last _ => true
  | .ret => true
  | .undefined => true

/-- Checks that `mask` marks entries closed under calls and jumps with neither stores nor
messages. -/
def entriesAheadQuiet (fs : List SFunc) (mask : List Bool) : Bool :=
  mask.length == fs.length &&
    (List.range fs.length).all fun k => !mask.getD k false || (fs[k]?.elim false (SFunc.aheadQuiet mask))

private theorem entry_aheadQuiet {fs : List SFunc} {mask : List Bool} {k : Nat} {g : SFunc}
    (hent : entriesAheadQuiet fs mask = true) (hmk : mask.getD k false = true)
    (hg : fs[k]? = some g) : g.aheadQuiet mask = true := by
  unfold entriesAheadQuiet at hent
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true'] at hent
  have hk : k < fs.length := (List.getElem?_eq_some_iff.mp hg).1
  rcases hent.2 k hk with hfalse | hok
  · rw [hmk] at hfalse; cases hfalse
  · simp only [hg, Option.elim_some] at hok
    exact hok

private theorem quietHere {nd : Frame.Run.Node} {op : Op}
    (hop : nd.start.context.code.getOp nd.start.pc = some op) (ns : op ≠ .next (.plain .sstore))
    (nm : ∀ m, op ≠ .next (.message m)) :
    nd ∈ Frame.Run.spine F.run → (IsSStoreNode nd → S nd) ∧ ∀ s, nodeSpawn nd = some s → C nd s :=
  fun _ => ⟨fun st => (notStore hop ns st).elim, fun s sp => (notSpawn hop nm s sp).elim⟩

private theorem headQuiet_of_aheadQuiet {mask : List Bool} {f : SFunc} (hf : f.aheadQuiet mask = true) :
    ∀ op, f.headOp = some op → op ≠ .next (.plain .sstore) ∧ ∀ m, op ≠ .next (.message m) := by
  intro op hop
  cases f with
  | next n f =>
    simp only [SFunc.headOp, Option.some.injEq] at hop
    subst hop
    cases n with
    | message m => simp only [SFunc.aheadQuiet] at hf; cases hf
    | plain p =>
      simp only [SFunc.aheadQuiet, Bool.and_eq_true, Bool.not_eq_true'] at hf
      refine ⟨fun h => ?_, fun _ h => by cases h⟩
      cases Op.next.inj h
      cases hf.1
    | _ => exact ⟨(by intro h; cases h), fun _ h => by cases h⟩
  | undefined => simp only [SFunc.headOp, reduceCtorEq] at hop
  | _ =>
    simp only [SFunc.headOp, Option.some.injEq] at hop
    subst hop
    exact ⟨(by intro h; cases h), fun _ h => by cases h⟩

/-- A certified region with neither stores nor messages passes `Ahead` to its continuation. -/
theorem SFunc.RunPrefix.ahead_of_quiet {c : Cert} {mask : List Bool} {nd : Frame.Run.Node} {f : SFunc}
    {endN : Option Frame.Run.Node} (hent : entriesAheadQuiet c.prog mask = true)
    (hs : SFunc.RunPrefix c nd f endN) (hf : f.aheadQuiet mask = true)
    (hend : ∀ mid, endN = some mid → Ahead F S C mid none) : Ahead F S C nd endN := by
  induction hs with
  | zero _ hop hpn _ _ ih =>
    simp only [SFunc.aheadQuiet, Bool.and_eq_true] at hf
    exact ahead_cons hpn (quietHere hop (by intro h; cases h) (fun _ h => by cases h)) (ih hf.1 hend)
  | succ _ _ _ hop hpn _ _ ih =>
    simp only [SFunc.aheadQuiet, Bool.and_eq_true] at hf
    exact ahead_cons hpn (quietHere hop (by intro h; cases h) (fun _ h => by cases h)) (ih hf.2 hend)
  | toZero _ hop hpn _ _ ih =>
    simp only [SFunc.aheadQuiet, Bool.and_eq_true] at hf
    exact ahead_cons hpn (quietHere hop (by intro h; cases h) (fun _ h => by cases h)) (ih hf.1 hend)
  | toSucc _ _ _ hg hop hpn _ _ ih =>
    simp only [SFunc.aheadQuiet, Bool.and_eq_true] at hf
    exact ahead_cons hpn (quietHere hop (by intro h; cases h) (fun _ h => by cases h))
      (ih (entry_aheadQuiet hent hf.2 hg) hend)
  | last hop _ hpn _ =>
    intro loc x hx
    rw [spine_of_parentNext_none hpn] at hx loc
    cases List.mem_singleton.mp hx
    exact quietHere (F := F) (S := S) (C := C) hop (by intro h; cases h) (fun _ h => by cases h)
      (loc.subset List.mem_cons_self)
  | @next nd nx n f endN hAt _ hpn _ _ ih =>
    cases n with
    | message m => simp only [SFunc.aheadQuiet] at hf; cases hf
    | push bs hb =>
      simp only [SFunc.aheadQuiet, Bool.and_eq_true] at hf
      exact ahead_cons hpn (quietHere hAt (by intro h; cases h) (fun _ h => by cases h)) (ih hf.2 hend)
    | dupn i =>
      simp only [SFunc.aheadQuiet, Bool.and_eq_true] at hf
      exact ahead_cons hpn (quietHere hAt (by intro h; cases h) (fun _ h => by cases h)) (ih hf.2 hend)
    | swapn i =>
      simp only [SFunc.aheadQuiet, Bool.and_eq_true] at hf
      exact ahead_cons hpn (quietHere hAt (by intro h; cases h) (fun _ h => by cases h)) (ih hf.2 hend)
    | exchange i =>
      simp only [SFunc.aheadQuiet, Bool.and_eq_true] at hf
      exact ahead_cons hpn (quietHere hAt (by intro h; cases h) (fun _ h => by cases h)) (ih hf.2 hend)
    | plain op =>
      simp only [SFunc.aheadQuiet, Bool.and_eq_true, Bool.not_eq_true'] at hf
      refine ahead_cons hpn (quietHere hAt ?_ (fun _ h => by cases h)) (ih hf.2 hend)
      intro h
      cases Op.next.inj h
      cases hf.1
  | dest hop hpn _ _ ih =>
    exact ahead_cons hpn (quietHere hop (by intro h; cases h) (fun _ h => by cases h)) (ih hf hend)
  | jump _ hg hop hpn _ _ ih =>
    simp only [SFunc.aheadQuiet] at hf
    exact ahead_cons hpn (quietHere hop (by intro h; cases h) (fun _ h => by cases h))
      (ih (entry_aheadQuiet hent hf hg) hend)
  | ret _ hop hpn _ =>
    exact ahead_cons hpn (quietHere hop (by intro h; cases h) (fun _ h => by cases h)) (hend _ rfl)
  | callHalt _ hg hop hpn _ _ ih =>
    simp only [SFunc.aheadQuiet, Bool.and_eq_true] at hf
    exact ahead_cons hpn (quietHere hop (by intro h; cases h) (fun _ h => by cases h))
      (ih (entry_aheadQuiet hent hf.1 hg) (fun _ h => by cases h))
  | callRet _ _ hg hop hpn _ _ _ _ ih1 ih2 =>
    simp only [SFunc.aheadQuiet, Bool.and_eq_true] at hf
    exact ahead_cons hpn (quietHere hop (by intro h; cases h) (fun _ h => by cases h))
      (ih1 (entry_aheadQuiet hent hf.1 hg) (fun _ h => by cases Option.some.inj h; exact ih2 hf.2 hend))
  | pcAt hAt _ hpn _ _ _ ih =>
    exact ahead_cons hpn (quietHere hAt (by intro h; cases h) (fun _ h => by cases h)) (ih hf hend)
  | cut hop hpn => exact ahead_end hpn (cutHere hop (headQuiet_of_aheadQuiet hf))

/-- Decides conservatively that every path through `f` runs no `SSTORE`, no message operation and
no return: it halts in this frame. Helpers it calls are checked by `quiet`, entries it jumps to by
`closed`. -/
def SFunc.aheadClosed (quiet closed : List Bool) : SFunc → Bool
  | .next (.message _) _ => false
  | .next n f => !nextOpIsSStore n && f.aheadClosed quiet closed
  | .pcAt _ f => f.aheadClosed quiet closed
  | .dest f => f.aheadClosed quiet closed
  | .branch f g => f.aheadClosed quiet closed && g.aheadClosed quiet closed
  | .branchTo f k => f.aheadClosed quiet closed && closed.getD k false
  | .jump k => closed.getD k false
  | .callNext k f => quiet.getD k false && f.aheadClosed quiet closed
  | .last _ => true
  | .ret => false
  | .undefined => true

/-- Checks that `closed` marks entries that halt in their frame with neither stores nor messages. -/
def entriesAheadClosed (fs : List SFunc) (quiet closed : List Bool) : Bool :=
  closed.length == fs.length &&
    (List.range fs.length).all fun k =>
      !closed.getD k false || (fs[k]?.elim false (SFunc.aheadClosed quiet closed))

private theorem entry_aheadClosed {fs : List SFunc} {quiet closed : List Bool} {k : Nat} {g : SFunc}
    (hent : entriesAheadClosed fs quiet closed = true) (hmk : closed.getD k false = true)
    (hg : fs[k]? = some g) : g.aheadClosed quiet closed = true := by
  unfold entriesAheadClosed at hent
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true'] at hent
  have hk : k < fs.length := (List.getElem?_eq_some_iff.mp hg).1
  rcases hent.2 k hk with hfalse | hok
  · rw [hmk] at hfalse; cases hfalse
  · simp only [hg, Option.elim_some] at hok
    exact hok

private theorem headQuiet_of_aheadClosed {quiet closed : List Bool} {f : SFunc}
    (hf : f.aheadClosed quiet closed = true) :
    ∀ op, f.headOp = some op → op ≠ .next (.plain .sstore) ∧ ∀ m, op ≠ .next (.message m) := by
  intro op hop
  cases f with
  | next n f =>
    simp only [SFunc.headOp, Option.some.injEq] at hop
    subst hop
    cases n with
    | message m => simp only [SFunc.aheadClosed] at hf; cases hf
    | plain p =>
      simp only [SFunc.aheadClosed, Bool.and_eq_true, Bool.not_eq_true'] at hf
      refine ⟨fun h => ?_, fun _ h => by cases h⟩
      cases Op.next.inj h
      cases hf.1
    | _ => exact ⟨(by intro h; cases h), fun _ h => by cases h⟩
  | undefined => simp only [SFunc.headOp, reduceCtorEq] at hop
  | _ =>
    simp only [SFunc.headOp, Option.some.injEq] at hop
    subst hop
    exact ⟨(by intro h; cases h), fun _ h => by cases h⟩

/-- A certified region that halts in its frame with neither stores nor messages satisfies
`Ahead`, whatever its declared end. -/
theorem SFunc.RunPrefix.ahead_of_closed {c : Cert} {quiet closed : List Bool} {nd : Frame.Run.Node}
    {f : SFunc} {endN : Option Frame.Run.Node} (hq : entriesAheadQuiet c.prog quiet = true)
    (hent : entriesAheadClosed c.prog quiet closed = true)
    (hs : SFunc.RunPrefix c nd f endN) (hf : f.aheadClosed quiet closed = true) : Ahead F S C nd endN := by
  induction hs with
  | zero _ hop hpn _ _ ih =>
    simp only [SFunc.aheadClosed, Bool.and_eq_true] at hf
    exact ahead_cons hpn (quietHere hop (by intro h; cases h) (fun _ h => by cases h)) (ih hf.1)
  | succ _ _ _ hop hpn _ _ ih =>
    simp only [SFunc.aheadClosed, Bool.and_eq_true] at hf
    exact ahead_cons hpn (quietHere hop (by intro h; cases h) (fun _ h => by cases h)) (ih hf.2)
  | toZero _ hop hpn _ _ ih =>
    simp only [SFunc.aheadClosed, Bool.and_eq_true] at hf
    exact ahead_cons hpn (quietHere hop (by intro h; cases h) (fun _ h => by cases h)) (ih hf.1)
  | toSucc _ _ _ hg hop hpn _ _ ih =>
    simp only [SFunc.aheadClosed, Bool.and_eq_true] at hf
    exact ahead_cons hpn (quietHere hop (by intro h; cases h) (fun _ h => by cases h))
      (ih (entry_aheadClosed hent hf.2 hg))
  | last hop _ hpn _ =>
    intro loc x hx
    rw [spine_of_parentNext_none hpn] at hx loc
    cases List.mem_singleton.mp hx
    exact quietHere (F := F) (S := S) (C := C) hop (by intro h; cases h) (fun _ h => by cases h)
      (loc.subset List.mem_cons_self)
  | @next nd nx n f endN hAt _ hpn _ _ ih =>
    cases n with
    | message m => simp only [SFunc.aheadClosed] at hf; cases hf
    | push bs hb =>
      simp only [SFunc.aheadClosed, Bool.and_eq_true] at hf
      exact ahead_cons hpn (quietHere hAt (by intro h; cases h) (fun _ h => by cases h)) (ih hf.2)
    | dupn i =>
      simp only [SFunc.aheadClosed, Bool.and_eq_true] at hf
      exact ahead_cons hpn (quietHere hAt (by intro h; cases h) (fun _ h => by cases h)) (ih hf.2)
    | swapn i =>
      simp only [SFunc.aheadClosed, Bool.and_eq_true] at hf
      exact ahead_cons hpn (quietHere hAt (by intro h; cases h) (fun _ h => by cases h)) (ih hf.2)
    | exchange i =>
      simp only [SFunc.aheadClosed, Bool.and_eq_true] at hf
      exact ahead_cons hpn (quietHere hAt (by intro h; cases h) (fun _ h => by cases h)) (ih hf.2)
    | plain op =>
      simp only [SFunc.aheadClosed, Bool.and_eq_true, Bool.not_eq_true'] at hf
      refine ahead_cons hpn (quietHere hAt ?_ (fun _ h => by cases h)) (ih hf.2)
      intro h
      cases Op.next.inj h
      cases hf.1
  | dest hop hpn _ _ ih =>
    exact ahead_cons hpn (quietHere hop (by intro h; cases h) (fun _ h => by cases h)) (ih hf)
  | jump _ hg hop hpn _ _ ih =>
    simp only [SFunc.aheadClosed] at hf
    exact ahead_cons hpn (quietHere hop (by intro h; cases h) (fun _ h => by cases h))
      (ih (entry_aheadClosed hent hf hg))
  | ret => simp only [SFunc.aheadClosed] at hf; cases hf
  | callHalt _ hg hop hpn _ sub _ =>
    simp only [SFunc.aheadClosed, Bool.and_eq_true] at hf
    exact ahead_cons hpn (quietHere hop (by intro h; cases h) (fun _ h => by cases h))
      (show Ahead F S C _ none from
        sub.ahead_of_quiet hq (entry_aheadQuiet hq hf.1 hg) (fun _ h => by cases h))
  | callRet _ _ hg hop hpn _ sub _ _ _ ih2 =>
    simp only [SFunc.aheadClosed, Bool.and_eq_true] at hf
    exact ahead_cons hpn (quietHere hop (by intro h; cases h) (fun _ h => by cases h))
      (show Ahead F S C _ (some _) from sub.ahead_of_quiet hq (entry_aheadQuiet hq hf.1 hg)
        (fun _ h => by cases Option.some.inj h; exact ih2 hf.2))
  | pcAt hAt _ hpn _ _ _ ih =>
    exact ahead_cons hpn (quietHere hAt (by intro h; cases h) (fun _ h => by cases h)) (ih hf)
  | cut hop hpn => exact ahead_end hpn (cutHere hop (headQuiet_of_aheadClosed hf))

end

/-! ### Two nodes on each other's spines are one node -/

/-- A node heads its own spine. -/
theorem spine_head_self (nd : Frame.Run.Node) : (Frame.Run.spine nd.run)[0]? = some nd := by
  rcases nd with ⟨start, exit, run⟩
  cases run <;> simp only [Frame.Run.spine, List.getElem?_cons_zero]

/-- Two nodes each on the other's spine are the same node. -/
theorem spine_mem_antisymm {a b : Frame.Run.Node} (ha : a ∈ Frame.Run.spine b.run)
    (hb : b ∈ Frame.Run.spine a.run) : a = b := by
  obtain ⟨i, hi, hia⟩ := List.getElem_of_mem ha
  have at_i : (Frame.Run.spine b.run)[i]? = some a := by rw [List.getElem?_eq_getElem hi, hia]
  obtain ⟨j, le, at_j⟩ := mem_spine_drop b.run at_i hb
  have zero := spine_index_unique b.run at_j (spine_head_self b)
  rw [zero, Nat.le_zero] at le
  rw [le] at at_i
  exact Option.some.inj (at_i.symm.trans (spine_head_self b))

/-! ### The first byte of a call's data decides its selector -/

/-- Leading zero bytes do not change a word. -/
theorem toU256_replicate_zero (n : Nat) (xs : Bytes) :
    Bytes.toU256 (List.replicate n 0 ++ xs) = Bytes.toU256 xs := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, List.cons_append, Bytes.toU256_zero_cons, ih]

/-- Call data whose first byte (zero when it is empty) differs from a four-byte selector's first
byte does not carry that selector. -/
theorem calldataSelector_ne_of_head {cd S : Bytes} (hS : S.length = 4) (head : cd.headD 0 ≠ S.headD 0) :
    calldataSelector cd ≠ (Bytes.toU256 S).toNat := by
  intro eq
  unfold calldataSelector at eq
  have words := U256.toNat_inj _ _ eq
  have hL : ((cd ++ List.replicate 4 0).take 4).length = 4 := by
    rw [List.length_take, List.length_append, List.length_replicate]
    omega
  have padded := congrArg U256.toBytes
    (show Bytes.toU256 (List.replicate 28 0 ++ (cd ++ List.replicate 4 0).take 4) =
        Bytes.toU256 (List.replicate 28 0 ++ S) by
      rw [toU256_replicate_zero, toU256_replicate_zero, words])
  rw [Bytes.toBytes_toU256 _ (by rw [List.length_append, List.length_replicate, hL]),
    Bytes.toBytes_toU256 _ (by rw [List.length_append, List.length_replicate, hS])] at padded
  have same := List.append_cancel_left padded
  apply head
  have first : ((cd ++ List.replicate 4 0).take 4).headD 0 = cd.headD 0 := by cases cd <;> rfl
  rw [← first, same]

/-- The first byte read from memory: the byte at the offset, or zero for an empty read. -/
theorem Memory.read_headD (m : Memory) (i sz : Nat) :
    (m.read i sz).1.headD 0 = if sz = 0 then 0 else m.byteAt i := by
  rw [Memory.read_eq_map]
  cases sz with
  | zero => rfl
  | succ n =>
    rw [List.range_succ_eq_map]
    simp only [List.map_cons, List.headD_cons, Nat.add_zero, Nat.add_one_ne_zero, ite_false]

/-- A write at or above `0x60` keeps the word at `0x40` (the free-memory pointer). -/
theorem Memory.wordAt_fmp_write (M : Memory) {i : Nat} (bs : Bytes) (h : 0x60 ≤ i) :
    (M.write i bs).wordAt 0x40 = M.wordAt 0x40 :=
  Memory.wordAt_eq_of_agreeOn (Memory.agreeOn_write_of_disjoint M i _ _ bs (Or.inr h))

/-- The first byte read at `i` after a write at `i` and a later write strictly above it. -/
theorem Memory.read_headD_write_write (M : Memory) {i j n : Nat} (xs ys : Bytes) (hij : i < j)
    (hx : xs ≠ []) (hn : n ≠ 0) :
    (((M.write i xs).write j ys).read i n).1.headD 0 = xs.headD 0 := by
  rw [Memory.read_headD, if_neg hn, Memory.byteAt_write_of_lt hij,
    Memory.byteAt_write_in (Nat.le_refl i) (by have := List.length_pos_of_ne_nil hx; omega)]
  rw [Nat.sub_self]
  cases xs with
  | nil => exact (hx rfl).elim
  | cons => rfl

/-- A small sum of words does not wrap. -/
theorem toNat_add_small {x y : U256} (h : x.toNat + y.toNat < 2 ^ 256) : (x + y).toNat = x.toNat + y.toNat := by
  rw [WordBits.toNat_add_lt, Nat.mod_eq_of_lt h]

/-! ### Steps the shared `step_spine` set does not cover -/

/-- `EXTCODESIZE` pushes one word in place of its operand and keeps memory and world. -/
theorem step_extcodesize {ctx : CallContext} {s s' : Frame.State} {a : U256} {rest : List U256}
    (hs : s.stack = a :: rest) (run : NextOp.Run ctx s (.plain .extcodesize) s') :
    ∃ v, s'.stack = v :: rest ∧ s'.memory = s.memory ∧ s'.world = s.world := by
  obtain ⟨pc, h⟩ := nodeRun_plain (NodeRun.of_nextOpRun run)
  simp only [PlainOp.step, PlainOp.stepCore, PlainOp.family, Family.step, Frame.State.liftRead] at h
  split at h
  · cases h
  · rename_i m t hm
    cases h
    obtain ⟨-, key, m1, hpop, -, -, -, hdone⟩ := ReadRow.step_ok hm
    simp only [ReadTarget.pop, Machine.popToAddress] at hpop
    split at hpop
    · cases hpop
    rename_i x m' hp
    cases hpop
    obtain ⟨rest', hs', rfl⟩ := InstructionStep.pop_eq_ok hp
    obtain ⟨_, _, hm1⟩ := hdone
    have hkeeps := Frame.State.applyReadTouch_keeps ctx.block.rules t (s.withMachine m)
    refine ⟨Nat.toU256 (s.readView.world.state.get x.toAddress).code.size, ?_, ?_, hkeeps.2.1⟩
    · rw [Frame.State.stack, hkeeps.1, Frame.State.withMachine_machine, hm1]
      have hs1 : s.stack = x :: rest' := hs'
      rw [hs] at hs1
      rw [(List.cons.inj hs1).2]
    · rw [Frame.State.memory, hkeeps.1, Frame.State.withMachine_machine, hm1]

section

variable {R : Frame.Run.Node → Option Frame.Run.Node → Prop} [walk : SpineStep R] [cutR : SpineCut R]
  {c : Cert} {nd : Frame.Run.Node} {f : SFunc} {endN : Option Frame.Run.Node}
  {ctx : CallContext} {mem : Memory} {W : World}

theorem cpsPre_gas {st : List U256}
    (hs : SFunc.RunPrefix c nd (.next (.plain .gas) f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = st) (hmem : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = W)
    (k : ∀ nx (g : U256), SFunc.RunPrefix c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = g :: st → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = W → R nx endN) : R nd endN := by
  cases hs with
  | cut hop hpn => exact cutR.cut hop rfl (by intro h; cases h) hpn
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hmem', hw'⟩ := step_gas hrun
    rw [hst] at hst'
    exact walk.step hop rfl (by intro h; cases h) hpn (k _ _ hs' ((parentNext_context hpn).1.trans hctx)
      hst' (byteEq_of_eq hmem' hmem) (hw'.trans hw))

theorem cpsPre_returndatasize {st : List U256}
    (hs : SFunc.RunPrefix c nd (.next (.plain .returndatasize) f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = st) (hmem : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = W)
    (k : ∀ nx (r : U256), SFunc.RunPrefix c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = r :: st → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = W → R nx endN) : R nd endN := by
  cases hs with
  | cut hop hpn => exact cutR.cut hop rfl (by intro h; cases h) hpn
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hmem', hw'⟩ := step_returndatasize hrun
    rw [hst] at hst'
    exact walk.step hop rfl (by intro h; cases h) hpn (k _ _ hs' ((parentNext_context hpn).1.trans hctx)
      hst' (byteEq_of_eq hmem' hmem) (hw'.trans hw))

theorem cpsPre_extcodesize {a : U256} {rest : List U256}
    (hs : SFunc.RunPrefix c nd (.next (.plain .extcodesize) f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = a :: rest) (hmem : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = W)
    (k : ∀ nx (v : U256), SFunc.RunPrefix c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = v :: rest → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = W → R nx endN) : R nd endN := by
  cases hs with
  | cut hop hpn => exact cutR.cut hop rfl (by intro h; cases h) hpn
  | next hop hrun hpn _ hs' =>
    obtain ⟨v, hst', hmem', hw'⟩ := step_extcodesize hst hrun
    exact walk.step hop rfl (by intro h; cases h) hpn (k _ v hs' ((parentNext_context hpn).1.trans hctx)
      hst' (byteEq_of_eq hmem' hmem) (hw'.trans hw))

theorem cpsPre_calldatacopy {d o sz : U256} {rest : List U256}
    (hs : SFunc.RunPrefix c nd (.next (.plain .calldatacopy) f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = d :: o :: sz :: rest) (hmem : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = W)
    (k : ∀ nx, SFunc.RunPrefix c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = rest →
      nx.start.state.memory.ByteEq (mem.write d.toNat (ctx.calldata.sliceD o.toNat sz.toNat 0)) →
      nx.start.state.world = W → R nx endN) : R nd endN := by
  cases hs with
  | cut hop hpn => exact cutR.cut hop rfl (by intro h; cases h) hpn
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hmem', hw'⟩ := step_calldatacopy hst hrun
    rw [hctx] at hmem'
    exact walk.step hop rfl (by intro h; cases h) hpn (k _ hs' ((parentNext_context hpn).1.trans hctx)
      hst' (byteEq_of_eq hmem' (byteEq_write hmem _ _)) (hw'.trans hw))

theorem cpsPre_log {n : Fin 5} {off sz : U256} {topics rest : List U256}
    (hs : SFunc.RunPrefix c nd (.next (.plain (.log n)) f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = off :: sz :: topics ++ rest) (hlen : topics.length = n.val)
    (hmem : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = W)
    (k : ∀ nx, SFunc.RunPrefix c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = rest → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = W → R nx endN) : R nd endN := by
  cases hs with
  | cut hop hpn => exact cutR.cut hop rfl (by intro h; cases h) hpn
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hmem', hw'⟩ := step_log hst hlen hrun
    exact walk.step hop rfl (by intro h; cases h) hpn (k _ hs' ((parentNext_context hpn).1.trans hctx)
      hst' (fun j => (hmem' j).trans (hmem j)) (hw'.trans hw))

end

end Blanc.Lift
