import Blanc.Lift.UniswapV4.PoolManager.ClearDispatchSpine
import Blanc.Lift.UniswapV4.PoolManager.SwapKeyHashed
import Blanc.Uniswap.V4.Proof.SegmentQuietAccountingSpine

/-! Certified dispatch coverage for the manager's read-only selectors. -/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.UniswapV4.PoolManager

/-- A selected frame executes no persistent store, transient store, or child message. -/
def getterOb : NodeOb where
  sstore := fun _ _ => False
  tstore := fun _ _ => False
  call := fun _ _ => False

private theorem getter_at_non_next {w : Frame.Run.Node} {H : List Bytes}
    (h : ∀ n, w.start.context.code.getOp w.start.pc ≠ some (.next n)) : getterOb.At H w := by
  refine ⟨fun hs => h _ hs.1, fun ht => h _ ht, fun hc => ?_, fun _ => trivial⟩
  obtain ⟨op, hop⟩ := isCallNode_getOp hc
  exact h _ hop

private theorem getter_at_next {w : Frame.Run.Node} {H : List Bytes} {op : NextOp}
    (hop : NextOp.At w.start.context.code w.start.pc op)
    (safe : nextOpPreservesWorld op = true) : getterOb.At H w := by
  refine ⟨fun hs => ?_, fun ht => ?_, fun hc => ?_, fun _ => trivial⟩
  · have he := Op.next.inj (Option.some.inj (hop.symm.trans hs.1))
    subst op
    cases safe
  · have he := Op.next.inj (Option.some.inj (hop.symm.trans ht))
    subst op
    cases safe
  · obtain ⟨msg, hm⟩ := isCallNode_getOp hc
    have he := Op.next.inj (Option.some.inj (hop.symm.trans hm))
    subst op
    cases safe

private theorem getter_entry_checked {c : Cert} {mask : List Bool} {k : Nat} {f : SFunc}
    (checked : entriesNoWorldWrite c.prog mask = true) (hk : mask.getD k false = true)
    (found : c.prog[k]? = some f) : f.noWorldWrite mask = true := by
  unfold entriesNoWorldWrite at checked
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true'] at checked
  rcases checked.2 k (List.getElem?_eq_some_iff.mp found).1 with miss | hit
  · rw [hk] at miss
    cases miss
  · simpa only [found, Option.elim_some] using hit

private theorem getter_tree {c : Cert} {mask : List Bool} {n : Frame.Run.Node} {f : SFunc}
    {endN : Option Frame.Run.Node} {H : List Bytes}
    (checked : entriesNoWorldWrite c.prog mask = true)
    (run : SFunc.RunSpine c n f endN) (safe : f.noWorldWrite mask = true)
    (rest : ∀ H' mid, endN = some mid → SpineHist getterOb H' mid) :
    SpineHist getterOb H n := by
  induction run generalizing H with
  | zero _ hop hn _ _ ih =>
    exact spineHist_cons hn (getter_at_non_next (by rw [hop]; intro _ h; cases h))
      (ih (Bool.and_eq_true_iff.mp safe).1 rest)
  | succ _ _ _ hop hn _ _ ih =>
    exact spineHist_cons hn (getter_at_non_next (by rw [hop]; intro _ h; cases h))
      (ih (Bool.and_eq_true_iff.mp safe).2 rest)
  | toZero _ hop hn _ _ ih =>
    exact spineHist_cons hn (getter_at_non_next (by rw [hop]; intro _ h; cases h))
      (ih (Bool.and_eq_true_iff.mp safe).1 rest)
  | toSucc _ _ _ found hop hn _ _ ih =>
    exact spineHist_cons hn (getter_at_non_next (by rw [hop]; intro _ h; cases h))
      (ih (getter_entry_checked checked (Bool.and_eq_true_iff.mp safe).2 found) rest)
  | last hop _ hn _ =>
    unfold SpineHist
    rw [spine_of_parentNext_none hn]
    exact ⟨getter_at_non_next (by rw [hop]; intro _ h; cases h), trivial⟩
  | next hop _ hn _ _ ih =>
    obtain ⟨safeOp, safeTail⟩ := Bool.and_eq_true_iff.mp safe
    exact spineHist_cons hn (getter_at_next hop safeOp) (ih safeTail rest)
  | dest hop hn _ _ ih =>
    exact spineHist_cons hn (getter_at_non_next (by rw [hop]; intro _ h; cases h)) (ih safe rest)
  | jump _ found hop hn _ _ ih =>
    exact spineHist_cons hn (getter_at_non_next (by rw [hop]; intro _ h; cases h))
      (ih (getter_entry_checked checked safe found) rest)
  | ret _ hop hn _ =>
    exact spineHist_cons hn (getter_at_non_next (by rw [hop]; intro _ h; cases h)) (rest _ _ rfl)
  | callHalt _ found hop hn _ _ ih =>
    exact spineHist_cons hn (getter_at_non_next (by rw [hop]; intro _ h; cases h))
      (ih (getter_entry_checked checked (Bool.and_eq_true_iff.mp safe).1 found) (fun _ _ h => by cases h))
  | callRet _ _ found hop hn _ _ _ _ ih₁ ih₂ =>
    obtain ⟨safeCall, safeTail⟩ := Bool.and_eq_true_iff.mp safe
    exact spineHist_cons hn (getter_at_non_next (by rw [hop]; intro _ h; cases h))
      (ih₁ (getter_entry_checked checked safeCall found) (fun _ _ h => by cases h; exact ih₂ safeTail rest))
  | pcAt hop _ hn _ _ _ ih =>
    exact spineHist_cons hn (getter_at_next hop rfl) (ih safe rest)

private def getterRoutes : List (Nat × Nat) :=
  [(0x01ffc9a7, 207), (0x1e2eaeaf, 212), (0x35fd631a, 215), (0x598af9e7, 221),
   (0x8da5cb5b, 227), (0x97e8cd4e, 228), (0x9bf6645f, 229), (0xb6363cf2, 231),
   (0xdbd035ff, 232), (0xf02de3b2, 233), (0xf135baaa, 234)]

/-- The raw four-byte selectors of the checked manager readers, including the first inlined body. -/
def GetterSelector (n : Nat) : Prop := n ∈ 0x00fdd58e :: getterRoutes.map Prod.fst

instance (n : Nat) : Decidable (GetterSelector n) :=
  inferInstanceAs (Decidable (n ∈ 0x00fdd58e :: getterRoutes.map Prod.fst))

private def getterMask : List Bool :=
  (List.range cert.prog.length).map fun k =>
    ([9, 43, 126, 127, 141, 147, 148, 150] ++ getterRoutes.map Prod.snd).contains k

private theorem getterMask_checked : entriesNoWorldWrite cert.prog getterMask = true := by
  decide +kernel

private theorem getterRoutes_checked : getterRoutes.all (fun (sel, k) =>
    decide (sel < 2 ^ 32) && decide (Nat.toU256 sel ≠ Bytes.toU256 [0xfd, 0xd5, 0x8e]) &&
    decide ((findSelector (Nat.toU256 sel) 32 c0_dispatch_head).map Subtype.val = some k) &&
    getterMask.getD k false) = true := by
  decide +kernel

private theorem getter_inline_checked : t_2cd5_c0.noWorldWrite getterMask = true := by
  decide +kernel

private theorem getter_inline_dispatch {n : Frame.Run.Node} {ctx : CallContext} {mem : Memory}
    (selector : Bytes.toU256 (ctx.calldata.sliceD 0 32 0) >>> (Bytes.toU256 [0xe0]).toNat =
      Bytes.toU256 [0xfd, 0xd5, 0x8e])
    (hs : SFunc.RunSpine cert n t_0000_c0 none) (hc : n.start.context = ctx)
    (hst : n.start.state.stack = []) (hm : n.start.state.memory.ByteEq mem) :
    SpineSegH getterOb (fun _ _ => False) [] n none := by
  dsimp only [t_0000_c0] at hs
  step_clear_spine_all
  apply cpsH_branch hs hc hst hm
  · intro nd _ hs hc hst hm
    dsimp only [t_000f_c0] at hs
    step_clear_spine_all
    exact cpsH_last_revert hs
  · intro nd _ hs hc hst hm
    dsimp only [t_0012_c0] at hs
    step_clear_spine_all
    norm_stack_runp hst
    rw [show (Bytes.toU256 []).toNat = 0 from rfl, selector] at hst
    apply cpsH_branch hs hc hst hm
    · intro _ hz _ _ _ _
      exact (U256.eqCheck_eq_zero_iff.mp hz rfl).elim
    · intro nd _ hs _ _ _
      exact ⟨[], fun _ => getter_tree getterMask_checked hs getter_inline_checked (fun _ _ h => by cases h),
        fun _ h => by cases h⟩

/-- Any stopping frame at the deployed dispatch entry selected by a checked getter obeys
the no-store and no-child spine obligations. The checked tree includes its reverting branches. -/
theorem getterSelector_spineHist {F : Frame.Run.Node} {ex : Frame.Exit}
    (codeEq : F.start.context.code = managerCode) (entered : F.start.Entered)
    (exitEq : F.exit = .ok ex) (stops : Stops ex)
    (selector : GetterSelector (calldataSelector F.start.context.calldata)) :
    SpineHist getterOb [] F := by
  rcases F with ⟨r, out, run⟩
  obtain rfl : out = .ok ex := exitEq
  obtain ⟨f, found, spine⟩ := lift_sound_spine cert_check (cert_law _)
    (codeEq.trans code_eq_managerCode.symm) entered.pc stops run
  rw [show cert.prog[0]? = some t_0000_c0 from rfl, Option.some.injEq] at found
  subst f
  apply SpineSegH.spineHist (Q := fun _ _ => False)
  rcases List.mem_cons.mp selector with inline | regular
  · have sel := calldataWord_shr_of_selector inline (by decide)
    exact getter_inline_dispatch sel spine rfl entered.stack (Memory.ByteEq.refl _)
  · obtain ⟨⟨sel, k⟩, mem, eq⟩ := List.mem_map.mp regular
    have checked := List.all_eq_true.mp getterRoutes_checked (sel, k) mem
    simp only [Bool.and_eq_true, decide_eq_true_eq] at checked
    obtain ⟨⟨⟨bound, notFirst⟩, lookup⟩, marked⟩ := checked
    have word := calldataWord_shr_of_selector eq.symm bound
    exact manager_dispatch_spine word notFirst lookup spine rfl entered.stack (Memory.ByteEq.refl _)
      (fun _ _ found run _ _ _ => ⟨[], fun _ => getter_tree getterMask_checked run
        (getter_entry_checked getterMask_checked marked found) (fun _ _ h => by cases h), fun _ h => by cases h⟩)

end Blanc.V4.Proof
