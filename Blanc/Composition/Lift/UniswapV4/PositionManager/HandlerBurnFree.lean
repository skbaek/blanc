import Blanc.Composition.Lift.UniswapV4.PositionManager.HandlerBurn
import Blanc.Composition.Lift.UniswapV4.PositionManager.HandlerMint
import Blanc.Lift.UniswapV4.PositionManager.Permit2Chains

/-! # The burn's front stretch, with the paths its clears need

Row B2f of goal `blanc-uniswap-line-v1`, brief `v4-mac-burnwalk-20261212` (part 15, steps 2 and 3).
`burnFrontFree` walks the burn's front stretch as `HandlerBurn.burnFrontOrdered` does, by the same
proof, and hands its stores more:

* the record clear (`0x4255`, `RecordClearNode`) gets that no store lies between the check's node and
  it (`StoreFree`, WSL's `HandlerMint` notion). Each helper on the way (`guardWalkZ`, `positionV`,
  `liquidityS`, `ownerReadSZ`) is walked a second time, in the frame of its own first node, with
  every store asked to lie at or after the helper's return (`storeFree_of_walk`); the steps between
  carry it (`Spared`);
* the owner clear (`0x502b`) gets the record clear before it and that from there only balance words
  are stored, and nothing is called (`BalPath`), carried through solmate's `_burn` (`burnTokenP`, a
  copy of `HandlerBurn.burnTokenS` over `Pathed`).
-/

namespace Blanc.Lift.UniswapV4.PositionManager.HandlerBurn

open Jaune Blanc.Lift Blanc.Chain
open ApprovalWalk SubscribeWalk HandlerKit HandlerFmp TailKit
open Blanc.Lift.UniswapV4.PositionManager.GasToCall (lockKey lockWord)
open HandlerMint (StoreFree Spared)

/-! ### No store between two nodes -/

/-- `StoreFree` composes. -/
theorem storeFree_trans {a b c : Frame.Run.Node} (h : StoreFree a b) (k : StoreFree b c) : StoreFree a c := by
  obtain ⟨p, eqp, hp⟩ := h
  obtain ⟨q, eqq, hq⟩ := k
  refine ⟨p ++ q, by rw [List.append_assoc, eqq, eqp], fun w hw => ?_⟩
  exact (List.mem_append.mp hw).elim (hp w) (hq w)

/-- **No store before `mid`** if every store on `nd`'s spine lies on `mid`'s, `mid` on `nd`'s. -/
theorem storeFree_of_stores {nd mid : Frame.Run.Node} (mem : mid ∈ Frame.Run.spine nd.run)
    (h : ∀ x ∈ Frame.Run.spine nd.run, IsSStoreNode x → x ∈ Frame.Run.spine mid.run) : StoreFree nd mid := by
  obtain ⟨pre, eq⟩ := spine_suffix_of_mem mem
  refine ⟨pre, eq, fun w hw st => ?_⟩
  have inNd : w ∈ Frame.Run.spine nd.run := eq ▸ List.mem_append_left _ hw
  have inMid := h w inNd st
  obtain ⟨i, hi, hiw⟩ := List.getElem_of_mem hw
  obtain ⟨j, hj, hjw⟩ := List.getElem_of_mem inMid
  have e1 : (Frame.Run.spine nd.run)[i]? = some w := by
    rw [← eq, List.getElem?_append_left hi, List.getElem?_eq_getElem hi, hiw]
  have e2 : (Frame.Run.spine nd.run)[pre.length + j]? = some w := by
    rw [← eq, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
      List.getElem?_eq_getElem hj, hjw]
  have := spine_index_unique nd.run e1 e2
  omega

/-- **A second walk of a helper, from its own first node, with every store asked to lie at or after
its return `mid`**, shows that no store lies before `mid`. -/
theorem storeFree_of_walk {nd mid : Frame.Run.Node} {ek : Option Frame.Run.Node}
    (mem : mid ∈ Frame.Run.spine nd.run)
    (h : SAhead nd nd (fun y => y ∈ Frame.Run.spine mid.run) (fun _ _ => True) nd ek) : StoreFree nd mid :=
  storeFree_of_stores mem fun y hy st =>
    (h (List.suffix_refl _) (.refl _) (List.suffix_refl _) y hy).1 st

/-- The second walk's obligation at the helper's return. -/
theorem tail_here {nd mid0 mid : Frame.Run.Node} {ek : Option Frame.Run.Node} (e0 : ek = some mid0)
    (same : ek = some mid) :
    SAhead nd nd (fun y => y ∈ Frame.Run.spine mid0.run) (fun _ _ => True) mid none := by
  cases Option.some.inj (e0.symm.trans same)
  exact fun _ _ _ _ hy => ⟨fun _ => hy, fun _ _ => trivial⟩

/-- A run of an `SSTORE` that goes on is a store node. -/
theorem isSStore_of_prefix {c : Cert} {nd nx : Frame.Run.Node} {f : SFunc} {e : Option Frame.Run.Node}
    (hs : SFunc.RunPrefix c nd (.next (.plain .sstore) f) e) (hpn : nd.parentNext = some nx) :
    IsSStoreNode nd := by
  cases hs with
  | cut _ last => rw [last] at hpn; cases hpn
  | next hop run next step _ => exact (isSStore_of_runSpine_sstore hop run next step).1

/-- **A store node runs in a frame that is not static**: `SSTORE` halts in a static one. -/
theorem isStatic_of_sstore {x : Frame.Run.Node} (st : IsSStoreNode x) : x.start.context.isStatic = false := by
  obtain ⟨hop, pc, s, hh⟩ := st
  rcases x with ⟨r, out, run⟩
  cases run <;> simp only [Frame.Run.Node.head, reduceCtorEq] at hh
  rename_i hs _
  change r.context.code.getOp r.pc = _ at hop
  unfold step at hs
  rw [show r.getOp = some (Op.next (NextOp.plain PlainOp.sstore)) from hop] at hs
  simp only [NextOp.step] at hs
  have h := (ofHalt_next (Except.ok.inj hs)).1
  simp only [PlainOp.step, PlainOp.stepCore, PlainOp.family, Family.step, Frame.State.liftStore] at h
  split at h
  · cases h
  · rename_i m t hm
    obtain ⟨_, _, _, ns, -⟩ := SstoreRow.step_ok hm
    exact ns

/-- A node whose operation sends no message spawns nothing. -/
theorem nodeSpawn_eq_none {nd : Frame.Run.Node} {op : Op}
    (hop : nd.start.context.code.getOp nd.start.pc = some op) (nm : ∀ m, op ≠ .next (.message m)) :
    nodeSpawn nd = none := by
  cases h : nodeSpawn nd with
  | none => rfl
  | some s => exact (not_spawn_of_op hop (fun m e => nm m (Option.some.inj e)) s h).elim

/-- Pass a mapping hash with no store since `a`. -/
theorem spared_mappingHash {F g a : Frame.Run.Node} {S : Frame.Run.Node → Prop}
    {C : Frame.Run.Node → Spawn → Prop} {c : Cert} {nd : Frame.Run.Node} {f : SFunc}
    {endN : Option Frame.Run.Node} {ctx : CallContext} {mem : Memory} {W : World}
    {key base : U256} {rest : List U256}
    (run : SFunc.RunPrefix c nd (.next (.plain .keccak256) f) endN)
    (hc : nd.start.context = ctx) (hst : nd.start.state.stack = 0 :: 64 :: rest)
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = W)
    (input : (mem.read 0 64).1 = key.toBytes ++ base.toBytes)
    (k : ∀ nx, SFunc.RunPrefix c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = keccakTwoWords key base :: rest → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = W → key.toBytes ++ base.toBytes ∈ hashed F →
      Spared a (SAhead F g S C) nx endN) : Spared a (SAhead F g S C) nd endN := by
  intro sf loc pre
  have seen : key.toBytes ++ base.toBytes ∈ hashed F := by
    refine List.mem_filterMap.mpr ⟨nd, loc.subset pre.mem, ?_⟩
    have hop : (bare nd).node.start.getOp = some (.next (.plain .keccak256)) := by
      cases run with
      | cut op _ => exact op
      | next op _ _ _ _ => exact op
    have stack : (bare nd).node.start.state.machine.stack = 0 :: 64 :: rest := hst
    unfold hashedAt?
    rw [hop, stack]
    exact congrArg some ((Memory.read_eq_of_agreeOn (hm.agreeOn 0 64)).trans input)
  refine (cpsPre_keccak256 (R := Spared a (SAhead F g S C)) run hc hst hm hw ?_) sf loc pre
  intro nx hs hc hst hm hw
  change nx.start.state.stack = keccakBytes (mem.read 0 64).1 :: rest at hst
  rw [input] at hst
  exact k nx hs hc hst hm hw seen

/-! ### Only balance words stored, and nothing called, since a node -/

/-- **A balance word store**: its key is the balance word of an account the frame hashed. -/
def BalStoreOf (F w : Frame.Run.Node) : Prop :=
  ∃ k : U256, k.toBytes ++ (3 : U256).toBytes ∈ hashed F ∧ SStoreKey w = keccakTwoWords k 3

/-- **From `x₁` (excluded) to `nd`, no call and only balance word stores**: `nd` lies after `x₁` on
its spine. -/
def BalPath (F x₁ nd : Frame.Run.Node) : Prop :=
  ∃ pre, x₁ :: pre ++ Frame.Run.spine nd.run = Frame.Run.spine x₁.run ∧
    ∀ w ∈ pre, nodeSpawn w = none ∧ (IsSStoreNode w → BalStoreOf F w)

theorem BalPath.start {F x₁ nx : Frame.Run.Node} (hpn : x₁.parentNext = some nx) : BalPath F x₁ nx :=
  ⟨[], by rw [spine_of_parentNext_some hpn]; rfl, fun _ h => by cases h⟩

theorem BalPath.step {F x₁ nd nx : Frame.Run.Node} (h : BalPath F x₁ nd) (next : nd.parentNext = some nx)
    (ns : nodeSpawn nd = none) (bal : IsSStoreNode nd → BalStoreOf F nd) : BalPath F x₁ nx := by
  obtain ⟨pre, eq, hp⟩ := h
  refine ⟨pre ++ [nd], ?_, fun w hw => ?_⟩
  · rw [← eq, spine_of_parentNext_some next]
    simp only [List.cons_append, List.append_assoc, List.singleton_append, List.nil_append]
  · rcases List.mem_append.mp hw with m | m
    · exact hp w m
    · rw [List.mem_singleton.mp m]; exact ⟨ns, bal⟩

/-- A balance word store extends the path. -/
theorem BalPath.storeStep {F x₁ nd : Frame.Run.Node} {c : Cert} {f : SFunc} {e : Option Frame.Run.Node}
    (h : BalPath F x₁ nd) (hs : SFunc.RunPrefix c nd (.next (.plain .sstore) f) e)
    (bal : BalStoreOf F nd) {nx : Frame.Run.Node} (next : nd.parentNext = some nx) : BalPath F x₁ nx := by
  have hop : nd.start.context.code.getOp nd.start.pc = some (.next (.plain .sstore)) := by
    cases hs with
    | cut op _ => exact op
    | next op _ _ _ _ => exact op
  exact h.step next (nodeSpawn_eq_none hop fun m e => by cases e) fun _ => bal

/-- **A walk relation from a node reached by a `BalPath` from `x₁`.** -/
def Pathed (F x₁ : Frame.Run.Node) (R : Frame.Run.Node → Option Frame.Run.Node → Prop)
    (nd : Frame.Run.Node) (endN : Option Frame.Run.Node) : Prop :=
  BalPath F x₁ nd → R nd endN

instance {F x₁ : Frame.Run.Node} {R : Frame.Run.Node → Option Frame.Run.Node → Prop} [SpineStep R] :
    SpineStep (Pathed F x₁ R) where
  step {nd _ op _} hop quiet noStore next k := fun p =>
    SpineStep.step hop quiet noStore next (k (p.step next (nodeSpawn_eq_none (op := op) hop (by
      intro m h; subst h; cases quiet)) fun st => (noStore (Option.some.inj (hop.symm.trans st.1))).elim))

instance {F x₁ : Frame.Run.Node} {R : Frame.Run.Node → Option Frame.Run.Node → Prop} [SpineCut R] :
    SpineCut (Pathed F x₁ R) where
  cut hop quiet noStore last := fun _ => SpineCut.cut hop quiet noStore last

/-- Pass a mapping hash along a `BalPath`. -/
theorem pathed_mappingHash {F g x₁ : Frame.Run.Node} {S Q : Frame.Run.Node → Prop}
    {C : Frame.Run.Node → Spawn → Prop} {nd : Frame.Run.Node} {f : SFunc}
    {ek : Option Frame.Run.Node} {ctx : CallContext} {mem : Memory} {W : World}
    {key base : U256} {rest : List U256}
    (run : SFunc.RunPrefix cert nd (.next (.plain .keccak256) f) ek)
    (hc : nd.start.context = ctx) (hst : nd.start.state.stack = 0 :: 64 :: rest)
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = W)
    (input : (mem.read 0 64).1 = key.toBytes ++ base.toBytes)
    (k : ∀ nx, SFunc.RunPrefix cert nx f ek → nx.start.context = ctx →
      nx.start.state.stack = keccakTwoWords key base :: rest → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = W → key.toBytes ++ base.toBytes ∈ hashed F →
      Pathed F x₁ (ToBoundary F g S C Q) nx ek) : Pathed F x₁ (ToBoundary F g S C Q) nd ek := by
  intro p loc pre
  have seen : key.toBytes ++ base.toBytes ∈ hashed F := by
    refine List.mem_filterMap.mpr ⟨nd, loc.subset pre.mem, ?_⟩
    have hop : (bare nd).node.start.getOp = some (.next (.plain .keccak256)) := by
      cases run with
      | cut op _ => exact op
      | next op _ _ _ _ => exact op
    have stack : (bare nd).node.start.state.machine.stack = 0 :: 64 :: rest := hst
    unfold hashedAt?
    rw [hop, stack]
    exact congrArg some ((Memory.read_eq_of_agreeOn (hm.agreeOn 0 64)).trans input)
  refine (cpsPre_keccak256 (R := Pathed F x₁ (ToBoundary F g S C Q)) run hc hst hm hw ?_) p loc pre
  intro nx hs hc hst hm hw
  change nx.start.state.stack = keccakBytes (mem.read 0 64).1 :: rest at hst
  rw [input] at hst
  exact k nx hs hc hst hm hw seen

/-- **The burn's record clear** (`0x4255`): a store node that sets `tok`'s record word, whose key
the frame hashed, to zero. -/
def RecordClearNode (F : Frame.Run.Node) (tok : U256) (x : Frame.Run.Node) : Prop :=
  IsSStoreNode x ∧ tok.toBytes ++ (9 : U256).toBytes ∈ hashed F ∧ SStoreKey x = keccakTwoWords tok 9 ∧
    SStoreVal x = 0

/-- **A store of `_burn` other than the owner clear**: a balance word, or `tok`'s approval word,
whose key the frame hashed. -/
def SideStore (F : Frame.Run.Node) (tok : U256) (x : Frame.Run.Node) : Prop :=
  (∃ k : U256, k.toBytes ++ (3 : U256).toBytes ∈ hashed F ∧ SStoreKey x = keccakTwoWords k 3) ∨
    (tok.toBytes ++ (4 : U256).toBytes ∈ hashed F ∧ SStoreKey x = keccakTwoWords tok 4)

variable {F g : Frame.Run.Node} {S : Frame.Run.Node → Prop} {C : Frame.Run.Node → Spawn → Prop}
  {nd : Frame.Run.Node}

/-- **Solmate's `_burn` at `0x4faa`** (`burnTokenS`), along a `BalPath` from `x₁`: the owner clear
gets the path from `x₁` to it. -/
theorem burnTokenP {Q : Frame.Run.Node → Prop} {M : Memory} {W : World} {tok ret : U256} {rest : List U256}
    {ek : Option Frame.Run.Node} (guard : GuardAt F g tok) {x₁ : Frame.Run.Node}
    (cleared : BurnRecordCleared F tok W)
    (hS : ∀ x, Frame.Run.spine g.run <:+ Frame.Run.spine F.run → StaticPrefix g x →
      ReachesBoundary F Q x → BurnStoreOf F tok x → SideStore F tok x → S x)
    (hOwn : ∀ x, Frame.Run.spine g.run <:+ Frame.Run.spine F.run → StaticPrefix g x →
      ReachesBoundary F Q x → BurnStoreOf F tok x → tok.toBytes ++ (2 : U256).toBytes ∈ hashed F →
      SStoreKey x = keccakTwoWords tok 2 → BalPath F x₁ x → S x)
    (hs : SFunc.RunPrefix cert nd t_4faa_c320 ek) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = tok :: ret :: rest) (hm : nd.start.state.memory.ByteEq M)
    (hw : nd.start.state.world = W)
    (k : ∀ mid (M' : Memory), ek = some mid → mid.start.context = F.start.context →
      mid.start.state.stack = rest → mid.start.state.memory.ByteEq M' → (FmpOk M → FmpOk M') →
      AllocatedMemoryKept M M' → BurnRecordCleared F tok mid.start.state.world →
      ToBoundary F g S C Q mid none) :
    Pathed F x₁ (ToBoundary F g S C Q) nd ek := by
  dsimp only [t_4faa_c320] at hs
  iterate 15 step_spine
  clear * - guard cleared hS hOwn k hs hc hst hm hw
  apply pathed_mappingHash hs hc hst hm hw (readMapping _ _ _)
  intro nx hs hc hst hm hw _
  clear * - guard cleared hS hOwn k hs hc hst hm hw
  show Pathed F x₁ (ToBoundary F g S C Q) nx ek
  step_spine_all
  clear * - guard cleared hS hOwn k hs hc hst hm hw
  refine cpsPre_enterCall (R := Pathed F x₁ (ToBoundary F g S C Q)) (fun _ _ _ h => h) (show cert.prog[209]? = some t_25e3_c209 from rfl) hs hc hst hm hw ?_
  intro nx ek' hs hc hst hm hw cont
  dsimp only [t_25e3_c209] at hs
  step_spine_all
  refine cpsPre_branch (R := Pathed F x₁ (ToBoundary F g S C Q)) hs hc hst hm hw ?_ ?_
  · intro nx _ hs hc hst hm hw
    show Pathed F x₁ (ToBoundary F g S C Q) nx ek'
    dsimp only [t_25e9_c209] at hs
    refine cpsPre_ret (R := Pathed F x₁ (ToBoundary F g S C Q)) hs hc hst hm hw ?_
    intro mid same hc hst hm hw
    have hs := cont mid same
    clear * - guard cleared hS hOwn k hs hc hst hm hw
    show Pathed F x₁ (ToBoundary F g S C Q) mid ek
    dsimp only [t_4fcc_c320] at hs
    iterate 9 step_spine
    clear * - guard cleared hS hOwn k hs hc hst hm hw
    apply pathed_mappingHash hs hc hst hm hw (readMapping _ _ _)
    intro nx hs hc hst hm hw seen3
    clear * - guard cleared hS hOwn k hs hc hst hm hw seen3
    show Pathed F x₁ (ToBoundary F g S C Q) nx ek
    iterate 5 step_spine
    simp only [List.set] at hst
    have bal3 : BalStoreOf F nx := ⟨_, seen3, by
      simp only [SStoreKey, hst, List.headD_cons]
      rfl⟩
    obtain ⟨k3, seen3, key3⟩ := bal3
    intro p
    have pStep : ∀ {y}, nx.parentNext = some y → BalPath F x₁ y := fun h =>
      BalPath.storeStep p hs ⟨_, seen3, key3⟩ h
    refine ToBoundary.store hs (fun loc pre reached _ => hS _ loc pre reached (Or.inl ⟨_, seen3, key3⟩) (Or.inl ⟨_, seen3, key3⟩)) ?_
    intro nx hpn run hs
    have p' := pStep hpn
    clear pStep
    refine (show Pathed F x₁ (ToBoundary F g S C Q) nx ek → _ from fun h => h p') ?_
    have keq := key3
    unfold SStoreKey at keq
    rw [hst, List.headD_cons] at keq
    obtain ⟨hst, hm', -, -, keep, -, -⟩ := step_sstore_world hst run
    have cleared1 : BurnRecordCleared F tok nx.start.state.world := fun apart => by
      rw [hc] at keep
      rw [keep _ (by rw [keq]; exact apart k3 3 (Or.inr (Or.inl rfl)) seen3), hw]
      exact cleared apart
    have hc : nx.start.context = F.start.context := (parentNext_context hpn).1.trans hc
    have hm : nx.start.state.memory.ByteEq _ := byteEq_of_eq hm' hm
    generalize hw : nx.start.state.world = W1 at cleared1
    clear * - guard cleared1 hS hOwn k hs hc hst hm hw
    show Pathed F x₁ (ToBoundary F g S C Q) nx ek
    iterate 9 step_spine
    clear * - guard cleared1 hS hOwn k hs hc hst hm hw
    apply pathed_mappingHash hs hc hst hm hw (readMapping _ _ _)
    intro nx hs hc hst hm hw seen2
    clear * - guard cleared1 hS hOwn k hs hc hst hm hw seen2
    show Pathed F x₁ (ToBoundary F g S C Q) nx ek
    step_spine_all
    refine cpsPre_jump (show cert.prog[325]? = some t_5010_c325 from rfl) hs hc hst hm hw ?_
    intro nx hs hc hst hm hw
    clear * - guard cleared1 hS hOwn k hs hc hst hm hw seen2
    dsimp only [t_5010_c325] at hs
    step_spine_all
    simp only [List.set] at hst
    intro p
    have key2 : SStoreKey nx = keccakTwoWords tok 2 := by
      simp only [SStoreKey, hst, List.headD_cons]
      rfl
    refine ToBoundary.store hs (fun loc pre reached _ => hOwn _ loc pre reached (Or.inr ⟨g, guard, loc, pre,
      Or.inr ⟨2, Or.inl rfl, seen2, key2, ?_⟩⟩) seen2 key2 p) ?_
    · simp only [SStoreVal, hst, List.tail_cons, List.headD_cons]
      exact clearedWord_toAddress _
    intro nx hpn run hs
    obtain ⟨hst, hm', -, -, keep, -, -⟩ := step_sstore_world hst run
    rw [hc, hw] at keep
    have cleared2 : BurnRecordCleared F tok nx.start.state.world := fun apart => by
      rw [keep _ (apart _ 2 (Or.inl rfl) seen2)]
      exact cleared1 apart
    have hc : nx.start.context = F.start.context := (parentNext_context hpn).1.trans hc
    have hm : nx.start.state.memory.ByteEq _ := byteEq_of_eq hm' hm
    generalize hw : nx.start.state.world = W2 at cleared2
    clear * - guard cleared2 hS hOwn k hs hc hst hm hw
    show ToBoundary F g S C Q nx ek
    iterate 9 step_spine
    clear * - guard cleared2 hS hOwn k hs hc hst hm hw
    apply ToBoundary.mappingHash hs hc hst hm hw (readMapping _ _ _)
    intro nx hs hc hst hm hw seen4
    clear * - guard cleared2 hS hOwn k hs hc hst hm hw seen4
    show ToBoundary F g S C Q nx ek
    step_spine_all
    refine cpsPre_jump (show cert.prog[328]? = some t_503d_c328 from rfl) hs hc hst hm hw ?_
    intro nx hs hc hst hm hw
    clear * - guard cleared2 hS hOwn k hs hc hst hm hw seen4
    dsimp only [t_503d_c328] at hs
    step_spine_all
    simp only [List.set] at hst
    have key4 : SStoreKey nx = keccakTwoWords tok 4 := by
      simp only [SStoreKey, hst, List.headD_cons]
      rfl
    refine ToBoundary.store hs (fun loc pre reached _ => hS _ loc pre reached (Or.inr ⟨g, guard, loc, pre,
      Or.inr ⟨4, Or.inr rfl, seen4, key4, ?_⟩⟩) (Or.inr ⟨seen4, key4⟩)) ?_
    · simp only [SStoreVal, hst, List.tail_cons, List.headD_cons]
      exact clearedWord_toAddress _
    intro nx hpn run hs
    obtain ⟨hst, hm', -, -, keep, -, -⟩ := step_sstore_world hst run
    rw [hc, hw] at keep
    have cleared3 : BurnRecordCleared F tok nx.start.state.world := fun apart => by
      rw [keep _ (apart _ 4 (Or.inr (Or.inr rfl)) seen4)]
      exact cleared2 apart
    have hc : nx.start.context = F.start.context := (parentNext_context hpn).1.trans hc
    have hm : nx.start.state.memory.ByteEq _ := byteEq_of_eq hm' hm
    generalize hw : nx.start.state.world = W3 at cleared3
    clear * - guard cleared3 hS hOwn k hs hc hst hm hw
    show ToBoundary F g S C Q nx ek
    step_spine_all
    refine cpsPre_log (R := ToBoundary F g S C Q) (topics := [_, _, _, _]) hs hc hst rfl hm hw ?_
    intro nx hs hc hst hm hw
    refine cpsPre_ret (R := ToBoundary F g S C Q) hs hc hst hm hw ?_
    intro mid same hc hst hm hwm
    refine k mid _ same hc hst hm (fun f => fmpOk_carry hm (by fmp_simp) f) ?_ (hwm ▸ cleared3)
    constructor
    · fmp_simp
      exact Nat.le_refl _
    · intro j low _
      simp (disch := (apply Nat.le_trans _ low; rw [U256.length_toBytes]; decide)) only
        [Memory.byteAt_write_of_ge]
  · intro nx _ hs _ _ _ _
    show Pathed F x₁ (ToBoundary F g S C Q) nx ek'
    exact fun _ => ToBoundary.closed hs ⟨⟨_, _, quiet_checked, closed_checked, by decide +kernel⟩, by decide +kernel⟩

/-- **The burn's front stretch** (`burnFrontOrdered`), with the record clear's `StoreFree` from
the check's node and the owner clear's `BalPath` from the record clear. -/
theorem burnFrontFree {R : World → U256 → U256 → Prop} (read : BurnRead F S C R)
    (rules : F.start.context.block.rules.stateGas = none)
    {x0 x4 : U256}
    (hRec : ∀ g x, GuardAt F g x0 → (loadedOwner F.start.context g.start.state.world x0).toU256 ≠ 0 →
      Frame.Run.spine g.run <:+ Frame.Run.spine F.run → StaticPrefix g x →
      ReachesBoundary F (BurnBoundary F g x0 x4 R) x → StoreFree g x → RecordClearNode F x0 x → S x)
    (hS : ∀ x, BurnStoreOf F x0 x → BurnOrderOf F x0 x4 R x → SideStore F x0 x → S x)
    (hOwn : ∀ g x₁ x, GuardAt F g x0 → (loadedOwner F.start.context g.start.state.world x0).toU256 ≠ 0 →
      Frame.Run.spine g.run <:+ Frame.Run.spine F.run → StaticPrefix g x →
      ReachesBoundary F (BurnBoundary F g x0 x4 R) x → BurnStoreOf F x0 x → x0.toBytes ++ (2 : U256).toBytes ∈ hashed F →
      SStoreKey x = keccakTwoWords x0 2 → StoreFree g x₁ → RecordClearNode F x0 x₁ → BalPath F x₁ x → S x)
    (safe : SendsSafe C)
    {ek : Option Frame.Run.Node} {M : Memory} {W : World} {x1 x2 x3 ret : U256}
    {rest : List U256}
    (hs : SFunc.RunPrefix cert nd t_41c1_c272 ek) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = x0 :: x1 :: x2 :: x3 :: x4 :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (k : ∀ g mid (p1 tl o info liq tu : U256) (M' : Memory), GuardAt F g x0 →
      (loadedOwner F.start.context g.start.state.world x0).toU256 ≠ 0 →
      BurnPositionAt F g x0 M' p1 tl info tu → R g.start.state.world x0 liq →
      SFunc.RunPrefix cert mid t_425f_c317 ek → mid.start.context = F.start.context →
      mid.start.state.stack = x4 :: p1 :: tl :: x1 :: x2 :: x3 :: o :: info :: liq :: tu :: x0 ::
        ret :: rest →
      mid.start.state.memory.ByteEq M' → FmpOk M' → BurnRecordCleared F x0 mid.start.state.world →
      SAhead F g S C mid ek)
    (fmp : FmpOk M) : Ahead F S C nd ek := by
  refine SAhead.start fun g0 _ => ?_
  dsimp only [t_41c1_c272] at hs
  step_spine_all
  simp only [List.set] at hst
  rcases tload_pc_or hs with last | pcR
  · cases hs with
    | cut hop hpn => exact SpineCut.cut (R := SAhead F g0 S C) hop rfl (by intro h; cases h) hpn
    | next _ _ hpn _ _ => rw [last] at hpn; cases hpn
  generalize hr : nx = r at hs hc hst hm hw pcR ⊢
  refine SAhead.rebase ?_
  have hwR := hw
  refine cpsPre_tload (R := SAhead F r S C) hs hc hst hm hw ?_
  intro nx hs hc hst hm hw
  step_spine_all
  clear * - rules read hRec hS hOwn safe k hs hc hst hm hw fmp pcR hwR
  refine SAhead.enterCall (show cert.prog[167]? = some t_32b6_c167 from rfl) hs hc hst hm hw ?_
  intro gN ek' _ gpc hs hc hst hm gw cont
  refine SAhead.rebaseFrom fun locR _ => ?_
  have lockRead : LockReadAt F gN :=
    ⟨r, locR.subset (spine_self_mem r), fun hcode hstart => by rw [pcR hcode hstart]; decide,
      hwR.trans gw.symm⟩
  clear pcR hwR locR
  have gc := hc
  have sfG : ∀ mid0, ek' = some mid0 → StoreFree gN mid0 := fun mid0 e0 =>
    storeFree_of_walk (Permit2.runSpine_end_mem (by rw [e0] at hs; exact hs.toSpine) mid0 rfl)
      (guardWalkZ (F := gN) hs rfl hst hm gw fun mid _ _ same _ _ _ _ _ _ _ => tail_here e0 same)
  refine guardWalkZ hs hc hst hm gw ?_
  intro mid v M1 same hc hst hm hw pass owner fm1
  have sfM := sfG mid same
  clear sfG
  have ownerNZ : (loadedOwner F.start.context gN.start.state.world x0).toU256 ≠ 0 := by
    rw [gw]
    exact owner
  clear owner
  have f1 := fm1 fmp
  clear fm1 fmp
  have hs := cont mid same
  clear cont same
  refine (show Spared gN (SAhead F gN S C) mid ek → SAhead F gN S C mid ek from fun h => h sfM) ?_
  clear sfM
  dsimp only [t_41f1_c272] at hs
  step_spine_all
  refine cpsPre_branch (R := Spared gN (SAhead F gN S C)) hs hc hst hm hw ?_ ?_
  · intro nx nz hs hc hst hm hw
    have pc : gN.start.pc = 0x32b6 := by rw [gpc]; decide +kernel
    have v0 : v ≠ 0 := by intro h; rw [h] at nz; exact absurd nz (by decide)
    have key : Bytes.toU256 [10, 237, 214, 189, 225, 14, 58, 162, 173, 236, 9, 43, 2, 163, 227, 232, 5,
        121, 85, 22, 205, 164, 31, 39, 170, 20, 91, 143, 48, 10, 248, 122] = lockKey := by decide +kernel
    have pass' := pass v0
    rw [key] at pass'
    have guard : GuardAt F gN x0 := ⟨pc, gc, by rw [gw]; exact pass', lockRead⟩
    clear * - rules read hRec hS hOwn safe k hs hc hst hm hw guard f1 ownerNZ gw
    show Spared gN (SAhead F gN S C) nx ek
    dsimp only [t_41f7_c272] at hs
    step_spine_all
    have f1 := fmpOk_carry hm (by first | (fmp_simp; done) | rfl) f1
    refine cpsPre_enterCall (R := Spared gN (SAhead F gN S C)) (fun _ _ _ h => h)
      (show cert.prog[160]? = some t_2669_c160 from rfl) hs hc hst hm hw ?_
    intro nx ek' hs hc hst hm hw cont sfN
    have sf2 : ∀ mid0, ek' = some mid0 → StoreFree nx mid0 := fun mid0 e0 =>
      storeFree_of_walk (Permit2.runSpine_end_mem (by rw [e0] at hs; exact hs.toSpine) mid0 rfl)
        (positionV (F := nx) f1 hs rfl hst hm hw fun mid _ _ _ same _ _ _ _ _ _ _ _ _ _ => tail_here e0 same)
    refine positionV f1 hs hc hst hm hw ?_
    intro mid i0 i1 M2 same hc hst hm f2 world record low high seen key
    have sfM := storeFree_trans sfN (sf2 mid same)
    clear sf2 sfN
    rw [← gw] at record key seen
    have pos : BurnPositionAt F gN x0 M2 i1
        ((Bytes.toU256 [2]).signextend (i0 >>> (Bytes.toU256 [8]).toNat)) i0
        ((Bytes.toU256 [2]).signextend (i0 >>> (Bytes.toU256 [32]).toNat)) :=
      ⟨record, rfl, rfl, low, high, seen, key⟩
    have hs := cont mid same
    clear * - rules read hRec hS hOwn safe k hs hc hst hm guard f2 ownerNZ pos world gw sfM
    have hw := world.trans gw.symm
    refine (show Spared gN (SAhead F gN S C) mid ek → SAhead F gN S C mid ek from fun h => h sfM) ?_
    clear sfM
    dsimp only [t_4200_c272] at hs
    step_spine_all
    simp only [List.set] at hst
    have f2 := fmpOk_carry hm (by first | (fmp_simp; done) | rfl) f2
    refine cpsPre_enterCall (R := Spared gN (SAhead F gN S C)) (fun _ _ _ h => h)
      (show cert.prog[161]? = some t_2e68_c161 from rfl) hs hc hst hm hw ?_
    intro nx ek' hs hc hst hm hw cont sfN
    rcases read guard pos f2 hs hc hst hm hw with done | ⟨dest, v, retEq, stack, value⟩
    · exact done
    have sf2 : ∀ mid0, ek' = some mid0 → StoreFree nx mid0 := fun mid0 e0 =>
      storeFree_of_walk (Permit2.runSpine_end_mem (by rw [e0] at hs; exact hs.toSpine) mid0 rfl)
        (liquidityS (F := nx) (by rw [hc]; exact rules) (fun _ _ _ _ _ _ => trivial) f2 hs rfl hst hm hw
          fun mid _ _ same _ _ _ _ _ => tail_here e0 same)
    refine liquidityS rules safe f2 hs hc hst hm hw ?_
    intro mid l0 M3 same hc hst hm f3 kept
    have sfM := storeFree_trans sfN (sf2 mid same)
    clear sf2 sfN
    have destEq : dest = mid := Option.some.inj (retEq.symm.trans same)
    subst dest
    have value : R gN.start.state.world x0 ((Nat.toU256 (2 ^ 128 - 1)).and l0) :=
      (List.cons.inj (stack.symm.trans hst)).1 ▸ value
    have pos := pos.keep kept
    have hs := cont mid same
    clear * - rules value hRec hS hOwn safe k hs hc hst hm guard f3 ownerNZ pos sfM
    refine (show Spared gN (SAhead F gN S C) mid ek → SAhead F gN S C mid ek from fun h => h sfM) ?_
    clear sfM
    dsimp only [t_4222_c272] at hs
    obtain ⟨W2, hw⟩ : ∃ W2, mid.start.state.world = W2 := ⟨_, rfl⟩
    step_spine_all
    refine cpsPre_jump (show cert.prog[303]? = some t_4237_c303 from rfl) hs hc hst hm hw ?_
    intro nx hs hc hst hm hw
    dsimp only [t_4237_c303] at hs
    step_spine_all
    simp only [List.set] at hst
    have f3 := fmpOk_carry hm (by first | (fmp_simp; done) | rfl) f3
    clear * - rules value hRec hS hOwn safe k hs hc hst hm hw guard f3 ownerNZ pos
    refine cpsPre_enterCall (R := Spared gN (SAhead F gN S C)) (fun _ _ _ h => h)
      (show cert.prog[137]? = some t_2648_c137 from rfl) hs hc hst hm hw ?_
    intro nx ek' hs hc hst hm hw cont sfN
    have sf2 : ∀ mid0, ek' = some mid0 → StoreFree nx mid0 := fun mid0 e0 =>
      storeFree_of_walk (Permit2.runSpine_end_mem (by rw [e0] at hs; exact hs.toSpine) mid0 rfl)
        (ownerReadSZ (F := nx) hs hc hst hm hw fun mid _ same _ _ _ _ _ _ _ _ => tail_here e0 same)
    refine ownerReadSZ hs hc hst hm hw ?_
    intro mid M1 same hc hst hm hw seen2 _ fm kept
    have sfM := storeFree_trans sfN (sf2 mid same)
    clear sf2 sfN
    have pos := pos.keep kept
    have hs := cont mid same
    have f4 := fm f3
    refine (show Spared gN (SAhead F gN S C) mid ek → SAhead F gN S C mid ek from fun h => h sfM) ?_
    dsimp only [t_4241_c303] at hs
    clear * - rules value hRec hS hOwn safe k hs hc hst hm hw guard f4 ownerNZ pos
    iterate 12 step_spine
    simp only [List.set] at hst
    apply spared_mappingHash hs hc hst hm hw (readMapping _ _ _)
    intro nx hs hc hst hm hw seen9
    have pos := pos.keep (M' := (M1.write (Bytes.toU256 []).toNat x0.toBytes).write
      (Bytes.toU256 [32]).toNat (Bytes.toU256 [9]).toBytes)
      ((AllocatedMemoryKept.scratch (by decide)).trans (AllocatedMemoryKept.scratch (by decide)))
    have f4 := fmpOk_carry hm (by first | (fmp_simp; done) | rfl) f4
    clear * - rules value hRec hS hOwn safe k hs hc hst hm hw guard seen9 f4 ownerNZ pos
    show Spared gN (SAhead F gN S C) nx ek
    step_spine_all
    refine cpsPre_jump (show cert.prog[317]? = some t_4255_c317 from rfl) hs hc hst hm hw ?_
    intro nx hs hc hst hm hw
    dsimp only [t_4255_c317] at hs
    step_spine
    simp only [List.set] at hst
    intro sfx
    have key9 : SStoreKey nx = keccakTwoWords x0 9 := by
      simp only [SStoreKey, hst, List.headD_cons]
      rfl
    have val0 : SStoreVal nx = 0 := by
      simp only [SStoreVal, hst, List.tail_cons, List.headD_cons]
      rfl
    set x₁ := nx with hx₁
    refine ToBoundary.ahead (Q := BurnBoundary F gN x0 x4 R) ?_
    refine ToBoundary.store hs (fun loc pre reached st => hRec gN x₁ guard ownerNZ loc pre reached sfx
      ⟨st, seen9, key9, val0⟩) ?_
    have stOf : ∀ y, x₁.parentNext = some y → IsSStoreNode x₁ := fun _ h => isSStore_of_prefix hs h
    intro nx hpn run hs
    have p0 : BalPath F x₁ nx := BalPath.start hpn
    have st₁ := stOf nx hpn
    clear stOf
    obtain ⟨hst, hm', -, written, -, -, -⟩ := step_sstore_world hst run
    rw [hc] at written
    have cleared : BurnRecordCleared F x0 nx.start.state.world := fun _ => by
      rw [show (Bytes.toU256 [9] : U256) = 9 from rfl] at written
      exact written
    have hc : nx.start.context = F.start.context := (parentNext_context hpn).1.trans hc
    have hm : nx.start.state.memory.ByteEq _ := byteEq_of_eq hm' hm
    generalize hw : nx.start.state.world = W3 at cleared
    clear * - rules value hRec hS hOwn safe k hs hc hst hm hw guard f4 ownerNZ pos p0 sfx seen9 key9 val0 st₁ cleared
    refine (show Pathed F x₁ (ToBoundary F gN S C (BurnBoundary F gN x0 x4 R)) nx ek → _ from
      fun h => h p0) ?_
    clear p0
    step_spine_all
    have f4 := fmpOk_carry hm (by first | (fmp_simp; done) | rfl) f4
    refine cpsPre_enterCall (R := Pathed F x₁ (ToBoundary F gN S C (BurnBoundary F gN x0 x4 R)))
      (fun _ _ _ h => h) (show cert.prog[320]? = some t_4faa_c320 from rfl) hs hc hst hm hw ?_
    intro nx ek' hs hc hst hm hw cont
    refine burnTokenP guard cleared (fun x loc pre reached store side =>
        hS x store ⟨gN, guard, ownerNZ, loc, pre, reached⟩ side)
      (fun x loc pre reached store seen key path => hOwn gN x₁ x guard ownerNZ loc pre reached store seen key sfx
        ⟨st₁, seen9, key9, val0⟩ path) hs hc hst hm hw ?_
    intro mid M5 same hc hst hm f5 kept clearedM
    refine ToBoundary.done ?_ ?_
    · exact k gN mid _ _ _ _ _ _ _ guard ownerNZ (pos.keep kept) value (cont mid same) hc hst hm (f5 f4) clearedM
    · exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, pos.keep kept, value, cont mid same, hc,
        hst, hm, f5 f4⟩
  · intro nx _ hs _ _ _ _
    exact fun _ => SAhead.closed quiet_checked closed_checked hs (by decide +kernel)

end Blanc.Lift.UniswapV4.PositionManager.HandlerBurn
