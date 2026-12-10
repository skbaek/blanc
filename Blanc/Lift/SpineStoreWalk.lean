import Blanc.Lift.SpineStep
import Blanc.Lift.SpinePrefixStep

/-! # Continuation proofs to individual persistent stores

The walks are over prefix runs (`SFunc.RunPrefix`, `Blanc/Lift/SpinePrefixRun.lean`), so they cover
every frame, whatever its exit. Two facts about prefix runs come first: a run that returns has no
cut (`SFunc.RunPrefix.toSpine`), and a store-free tree stores nothing on a prefix run
(`SFunc.RunPrefix.noSStore_of_tree`). -/

namespace Blanc.Lift

open Jaune Blanc.Chain

/-- A prefix run that returns has no cut: it is a `RunSpine`. -/
theorem SFunc.RunPrefix.toSpine {c : Cert} {nd mid : Frame.Run.Node} {f : SFunc}
    (hs : SFunc.RunPrefix c nd f (some mid)) : SFunc.RunSpine c nd f (some mid) := by
  generalize hend : (some mid : Option Frame.Run.Node) = endN at hs ⊢
  induction hs generalizing mid with
  | zero d hop hpn pb _ ih => exact .zero d hop hpn pb (ih hend)
  | succ d w hw hop hpn pb _ ih => exact .succ d w hw hop hpn pb (ih hend)
  | toZero d hop hpn pb _ ih => exact .toZero d hop hpn pb (ih hend)
  | toSucc d w hw hg hop hpn pb _ ih => exact .toSucc d w hw hg hop hpn pb (ih hend)
  | last => cases hend
  | next hop hrun hpn hstep _ ih => exact .next hop hrun hpn hstep (ih hend)
  | dest hop hpn hb _ ih => exact .dest hop hpn hb (ih hend)
  | jump d hg hop hpn pb _ ih => exact .jump d hg hop hpn pb (ih hend)
  | ret d hop hpn pb => exact .ret d hop hpn pb
  | callHalt => cases hend
  | callRet d he hg hop hpn pb _ hstack _ ih1 ih2 =>
    exact .callRet d he hg hop hpn pb (ih1 rfl) hstack (ih2 hend)
  | pcAt hop hrun hpn hstep hpc _ ih => exact .pcAt hop hrun hpn hstep hpc (ih hend)
  | cut => cases hend

/-- A node that is not a store, followed by a spine whose stores satisfy `P`. -/
private theorem sstoreP_cons {nd nx : Frame.Run.Node} {P : Frame.Run.Node → Prop}
    (hpn : nd.parentNext = some nx)
    (hne : nd.start.context.code.getOp nd.start.pc ≠ some (.next (.plain .sstore)))
    (rest : SpineSStoreP nx P) : SpineSStoreP nd P := by
  intro w hw hst
  rw [spine_of_parentNext_some hpn, List.mem_cons] at hw
  rcases hw with rfl | hw
  · exact (not_isSStore_of_code_ne hne hst).elim
  · exact rest w hw hst

/-- A frame's last node that is not a store. -/
private theorem sstoreP_end {nd : Frame.Run.Node} {P : Frame.Run.Node → Prop}
    (hpn : nd.parentNext = none)
    (hne : nd.start.context.code.getOp nd.start.pc ≠ some (.next (.plain .sstore))) :
    SpineSStoreP nd P := by
  intro w hw hst
  rw [spine_of_parentNext_none hpn, List.mem_singleton] at hw
  subst hw
  exact (not_isSStore_of_code_ne hne hst).elim

/-- The head operation of a store-free tree is not a store. -/
private theorem headOp_ne_sstore {mask : List Bool} {f : SFunc} (hf : f.noSStore mask = true) :
    f.headOp ≠ some (.next (.plain .sstore)) := by
  intro h
  cases f <;> simp only [SFunc.headOp, reduceCtorEq, Option.some.injEq, Op.next.injEq,
    NextOp.plain.injEq] at h
  subst h
  simp only [SFunc.noSStore, nextOpIsSStore, Bool.not_true, Bool.false_and, Bool.false_eq_true] at hf

/-- An entry the store-free mask marks is store-free. -/
private theorem entryNoSStore {fs : List SFunc} {mask : List Bool} {k : Nat} {g : SFunc}
    (hent : entriesNoSStore fs mask = true) (hmk : mask.getD k false = true)
    (hg : fs[k]? = some g) : g.noSStore mask = true := by
  unfold entriesNoSStore at hent
  have pass := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hent).2 k
    (List.mem_range.mpr (List.getElem?_eq_some_iff.mp hg).1)
  simpa only [hmk, Bool.not_true, Bool.false_or, hg, Option.elim_some] using pass

/-- `SFunc.RunSpine.noSStore_of_tree` for a prefix run: a store-free tree stores nothing. -/
theorem SFunc.RunPrefix.noSStore_of_tree {c : Cert} {mask : List Bool}
    {nd : Frame.Run.Node} {f : SFunc} {endN : Option Frame.Run.Node} {P : Frame.Run.Node → Prop}
    (hent : entriesNoSStore c.prog mask = true)
    (hs : SFunc.RunPrefix c nd f endN) (hf : f.noSStore mask = true)
    (hend : ∀ mid, endN = some mid → SpineSStoreP mid P) :
    SpineSStoreP nd P := by
  induction hs generalizing P with
  | zero _ hop hpn _ _ ih =>
    simp only [SFunc.noSStore, Bool.and_eq_true] at hf
    exact sstoreP_cons hpn (by rw [hop]; intro h; cases h) (ih hf.1 hend)
  | succ _ _ _ hop hpn _ _ ih =>
    simp only [SFunc.noSStore, Bool.and_eq_true] at hf
    exact sstoreP_cons hpn (by rw [hop]; intro h; cases h) (ih hf.2 hend)
  | toZero _ hop hpn _ _ ih =>
    simp only [SFunc.noSStore, Bool.and_eq_true] at hf
    exact sstoreP_cons hpn (by rw [hop]; intro h; cases h) (ih hf.1 hend)
  | toSucc _ _ _ hg hop hpn _ _ ih =>
    simp only [SFunc.noSStore, Bool.and_eq_true] at hf
    exact sstoreP_cons hpn (by rw [hop]; intro h; cases h) (ih (entryNoSStore hent hf.2 hg) hend)
  | last hop _ hpn _ =>
    exact sstoreP_end hpn (by rw [show _ = some (Op.halt _) from hop]; intro h; cases h)
  | next hAt _ hpn _ _ ih =>
    simp only [SFunc.noSStore, Bool.and_eq_true, Bool.not_eq_true'] at hf
    refine sstoreP_cons hpn ?_ (ih hf.2 hend)
    rw [hAt]
    intro h
    cases Op.next.inj (Option.some.inj h)
    cases hf.1
  | dest hop hpn _ _ ih => exact sstoreP_cons hpn (by rw [hop]; intro h; cases h) (ih hf hend)
  | jump _ hg hop hpn _ _ ih =>
    simp only [SFunc.noSStore] at hf
    exact sstoreP_cons hpn (by rw [hop]; intro h; cases h) (ih (entryNoSStore hent hf hg) hend)
  | ret _ hop hpn _ => exact sstoreP_cons hpn (by rw [hop]; intro h; cases h) (hend _ rfl)
  | callHalt _ hg hop hpn _ _ ih =>
    simp only [SFunc.noSStore, Bool.and_eq_true] at hf
    exact sstoreP_cons hpn (by rw [hop]; intro h; cases h)
      (ih (entryNoSStore hent hf.1 hg) (fun _ hc => by cases hc))
  | callRet _ _ hg hop hpn _ _ _ _ ih1 ih2 =>
    simp only [SFunc.noSStore, Bool.and_eq_true] at hf
    exact sstoreP_cons hpn (by rw [hop]; intro h; cases h)
      (ih1 (entryNoSStore hent hf.1 hg) (fun _ hc => by cases hc; exact ih2 hf.2 hend))
  | pcAt hAt _ hpn _ _ _ ih =>
    exact sstoreP_cons hpn (by rw [hAt]; intro h; cases h) (ih hf hend)
  | cut hop hpn => exact sstoreP_end hpn (hop ▸ headOp_ne_sstore hf)

/-- A continuation proof aimed at one actual persistent store. The suffix condition
keeps each location tied to the original frame, including inside an internal helper. -/
def BeforeStore (F w : Frame.Run.Node) (P : Prop) (nd : Frame.Run.Node)
    (_ : Option Frame.Run.Node) : Prop :=
  Frame.Run.spine nd.run <:+ Frame.Run.spine F.run → w ∈ Frame.Run.spine nd.run →
    IsSStoreNode w → P

instance {F w : Frame.Run.Node} {P : Prop} : SpineStep (BeforeStore F w P) where
  step hop _ noStore next k loc later stored := by
    rw [spine_of_parentNext_some next] at loc later
    apply k ((List.suffix_cons _ _).trans loc) _ stored
    rcases List.mem_cons.mp later with rfl | later
    · exact (noStore (Option.some.inj (hop.symm.trans stored.1))).elim
    · exact later

instance {F w : Frame.Run.Node} {P : Prop} : SpineCut (BeforeStore F w P) where
  cut hop _ noStore last := by
    intro _ later stored
    rw [spine_of_parentNext_none last, List.mem_singleton] at later
    subst later
    exact (noStore (Option.some.inj (hop.symm.trans stored.1))).elim

/-- Close a region checked to contain no store, with a separate rule for its return. -/
theorem BeforeStore.close {c : Cert} {mask : List Bool} {F w nd : Frame.Run.Node} {P : Prop} {f : SFunc} {endN : Option Frame.Run.Node}
    (checked : entriesNoSStore c.prog mask = true)
    (run : SFunc.RunPrefix c nd f endN) (quiet : f.noSStore mask = true)
    (after : ∀ mid, endN = some mid → SpineSStoreP mid (fun _ => False)) : BeforeStore F w P nd endN :=
  fun _ later stored => (run.noSStore_of_tree checked quiet after w later stored).elim

/-- The actual next store is the target if its remaining continuation has no store. -/
theorem BeforeStore.atStore {c : Cert} {mask : List Bool} {F w nd : Frame.Run.Node} {P : Prop} {f : SFunc}
    {endN : Option Frame.Run.Node} (checked : entriesNoSStore c.prog mask = true)
    (run : SFunc.RunPrefix c nd (.next (.plain .sstore) f) endN)
    (quiet : f.noSStore mask = true) (after : ∀ mid, endN = some mid → SpineSStoreP mid (fun _ => False))
    (atNode : nd = w → P) : BeforeStore F w P nd endN := by
  cases run with
  | cut _ hpn =>
    intro _ later _
    rw [spine_of_parentNext_none hpn, List.mem_singleton] at later
    exact atNode later.symm
  | next _ _ next _ tail =>
    intro _ later stored
    rw [spine_of_parentNext_some next] at later
    rcases List.mem_cons.mp later with rfl | later
    · exact atNode rfl
    · exact (tail.noSStore_of_tree checked quiet after w later stored).elim

/-- Enter an internal helper actually reached before the target store, retaining its continuation
when it returns. -/
theorem BeforeStore.enterCall {cert : Cert} {F w nd : Frame.Run.Node} {P : Prop} {idx : Nat} {g f : SFunc}
    {endN : Option Frame.Run.Node} {ctx : CallContext} {mem : Memory} {W : World} {d : U256}
    {rest : List U256} (found : cert.prog[idx]? = some g)
    (run : SFunc.RunPrefix cert nd (.callNext idx f) endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = d :: rest) (hm : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = W)
    (k : ∀ nx ek, SFunc.RunPrefix cert nx g ek → nx.start.context = ctx →
      nx.start.state.stack = rest → nx.start.state.memory.ByteEq mem → nx.start.state.world = W →
      (∀ mid, ek = some mid → SFunc.RunPrefix cert mid f endN) → BeforeStore F w P nx ek) :
    BeforeStore F w P nd endN := by
  cases run with
  | cut hop hpn => exact SpineCut.cut (R := BeforeStore F w P) hop rfl (by intro h; cases h) hpn
  | callHalt d hg hop next burn subrun =>
    cases Option.some.inj (hg.symm.trans found)
    have st := burn.stack_eq
    rw [hst, List.singleton_append] at st
    exact SpineStep.step (R := BeforeStore F w P) hop rfl (by intro h; cases h) next
      (k _ none subrun ((parentNext_context next).1.trans hc) (List.cons.inj st).2.symm
        (byteEq_of_eq burn.memory_eq hm) (burn.world_eq.trans hw) (fun _ h => by cases h))
  | @callRet _ nx mid _ e _ _ _ d _ hg hop next burn subrun _ cont =>
    cases Option.some.inj (hg.symm.trans found)
    have st := burn.stack_eq
    rw [hst, List.singleton_append] at st
    exact SpineStep.step (R := BeforeStore F w P) hop rfl (by intro h; cases h) next
      (k nx (some mid) subrun ((parentNext_context next).1.trans hc) (List.cons.inj st).2.symm
        (byteEq_of_eq burn.memory_eq hm) (burn.world_eq.trans hw)
        (fun _ h => by cases Option.some.inj h; exact cont))

/-- Writing the key at zero and then the base at 32 prepares exactly the ordinary mapping input. -/
theorem readMapping (mem : Memory) (key base : U256) :
    (((mem.write 0 key.toBytes).write 32 base.toBytes).read 0 64).1 = key.toBytes ++ base.toBytes := by
  have first : ((mem.write 0 key.toBytes).write 32 base.toBytes).wordAt 0 = key := by
    rw [Memory.wordAt_write_disjoint _ _ _ _ (.inr (by decide)), Memory.wordAt_write_self]
  rw [show (64 : Nat) = 32 + 32 from rfl, Memory.read_append, Memory.read_wordAt_bytes,
    Memory.read_wordAt_bytes, first, Memory.wordAt_write_self]

/-- An input to an actually reached hash along the walk is in the original spine's hash list. -/
theorem BeforeStore.hashInput {cert : Cert} {F w nd : Frame.Run.Node} {P : Prop} {f : SFunc} {endN : Option Frame.Run.Node}
    {i len : U256} {rest : List U256} {mem : Memory}
    (run : SFunc.RunPrefix cert nd (.next (.plain .keccak256) f) endN)
    (stack : nd.start.state.stack = i :: len :: rest) (memory : nd.start.state.memory.ByteEq mem)
    (k : (mem.read i.toNat len.toNat).1 ∈ (Frame.Run.spine F.run).filterMap (fun y => hashedAt? (bare y)) →
      BeforeStore F w P nd endN) : BeforeStore F w P nd endN := by
  intro loc later stored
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
  exact k (List.mem_filterMap.mpr ⟨nd, observed, input⟩) loc later stored

/-- Walk a mapping hash and expose both its exact digest and its recorded input. -/
theorem BeforeStore.mappingHash {cert : Cert} {F w nd : Frame.Run.Node} {P : Prop} {f : SFunc}
    {endN : Option Frame.Run.Node} {ctx : CallContext} {mem : Memory} {W : World}
    {key base : U256} {rest : List U256}
    (run : SFunc.RunPrefix cert nd (.next (.plain .keccak256) f) endN)
    (hc : nd.start.context = ctx) (hst : nd.start.state.stack = 0 :: 64 :: rest)
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = W)
    (input : (mem.read 0 64).1 = key.toBytes ++ base.toBytes)
    (k : ∀ nx, SFunc.RunPrefix cert nx f endN → nx.start.context = ctx →
      nx.start.state.stack = keccakTwoWords key base :: rest → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = W →
      key.toBytes ++ base.toBytes ∈ (Frame.Run.spine F.run).filterMap (fun y => hashedAt? (bare y)) →
      BeforeStore F w P nx endN) : BeforeStore F w P nd endN := by
  refine BeforeStore.hashInput (F := F) (w := w) (P := P) run hst hm ?_
  intro observed
  change (mem.read 0 64).1 ∈ _ at observed
  rw [input] at observed
  refine cpsPre_keccak256 (R := BeforeStore F w P) run hc hst hm hw ?_
  intro nx next cx stack memory world
  change nx.start.state.stack = keccakBytes (mem.read 0 64).1 :: rest at stack
  rw [input] at stack
  exact k nx next cx stack memory world observed

end Blanc.Lift
