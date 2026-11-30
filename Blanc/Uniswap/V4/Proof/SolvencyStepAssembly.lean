import Blanc.Chain.DoneCallFacts
import Blanc.Uniswap.V4.Proof.SolvencyStepOther
import Blanc.Uniswap.V4.Proof.SolvencyDrop
import Blanc.Uniswap.V4.Proof.SegmentAssembly

/-!
# The step outside manager segments, assembled (history part D6)

Goal `blanc-uniswap-line-v1`, unit hist-d6. `StepOtherTokenStatement` and `StepOtherEtherStatement`
from the next-boundary lemma (`next_boundary_succ`), the stack's lock facts across one arrival
(`stackLocks_next`), what the arrival drops and opens (`OtherConfig.dropsQuiet`), the premise's
charges (`stepNext_token`) and the transient drop (`solvInvToken_drop`), given **what is not yet
proved**, each a named statement:

* `NextWorldsStatement` (rows 2-4, 7-11, the transient drop): from `a` to the next place `b`, the
  manager's words are kept and its code persists, or `a` and `b` lie outside every frame with the
  persistent words kept and the transient words dropped;
* `OuterReturnLockedStatement` (clause (iii) at a return from an outermost manager frame): when the
  frames open at `a` include one running as the manager and those open at `b` do not, `b` is
  locked (from `FinishLocked`, tied to that frame's last place);
* `EtherNextStatement` (the ether version of the world facts): what is in flight plus the entry
  slack, less the manager's ether, does not rise;
* `ManagerFramesStatement` (in `SolvencyStepOther.lean`): a manager frame entered from the root on
  is a `ManagerFrame`, so its first step spawns nothing (`ManagerEntryNotCallStatement`).
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.V4

open Classical

/-! ## The facts not yet proved -/

/-- **The world facts of a step outside manager segments.** -/
def NextWorlds (hist : History) (a b : hist.Place) : Prop :=
  (WordsEq (hist.world a) (hist.world b) ∧ ManagerCoded hist b) ∨
    (Outside hist a ∧ Outside hist b ∧
      (∀ k, sload manager (hist.world b) k = sload manager (hist.world a) k) ∧
      (∀ k, tload manager (hist.world b) k = 0) ∧ ManagerCoded hist b)

/-- **Rows 2-4 and 7-11, with the transient drop**: every step outside manager segments has
`NextWorlds`, given the manager's code at `a`. -/
def NextWorldsStatement : Prop :=
  ∀ (hist : History) (p a b : hist.Place), OtherConfig hist p a b → ManagerCoded hist a → NextWorlds hist a b

/-- **Clause (iii) at a return from an outermost manager frame.** -/
def OuterReturnLockedStatement : Prop :=
  ∀ (hist : History) (tok : Address) (bal : World → Nat) (p a b : hist.Place), OtherConfig hist p a b →
    StackLocks hist tok bal p a → ManagerCoded hist a →
    (∀ ctx ∈ (hist.pt b).openFrames, RunsAs manager ctx = false) →
    (∃ ctx ∈ (hist.pt a).openFrames, RunsAs manager ctx = true) → Locked (hist.world b)

/-- **The ether world facts of a step outside manager segments**: the manager's ether falls only by
what is in flight at `a` (a paying call's value, which moves at the child's entry), and rises at
least by the entry slack at `b` (a call's value into a manager frame). -/
def EtherNextStatement : Prop :=
  ∀ (hist : History) (p a b : hist.Place), OtherConfig hist p a b → hist.EtherBelowFrom p →
    ManagerCoded hist a →
    etherInFlight hist b + etherSlack hist b + etherBalance (hist.world a) ≤
      etherInFlight hist a + etherSlack hist a + etherBalance (hist.world b)

/-! ## The ether invariant across one step -/

/-- **The ether invariant carried with the ether moved by in-flight value and entry slack.** -/
theorem solvInvEther_transport_flight {hist : History} {p a b : hist.Place} {L : Finset Bytes}
    (hab : a ≤ b) (ha : SolvInvEther hist p L a) (hw : WordsEq (hist.world a) (hist.world b))
    (hf : FreshIn (seeded hist p L a) (seeded hist p L b) (hist.world a))
    (hc : ParseZero (seeded hist p L a) (seeded hist p L b) (hist.world a))
    (hlocks : StackLocks hist 0 etherBalance p b)
    (hu : effUnposted hist 0 etherBalance p b 0 ≤ effUnposted hist 0 etherBalance p a 0)
    (hfl : etherInFlight hist b + etherSlack hist b + etherBalance (hist.world a) ≤
      etherInFlight hist a + etherSlack hist a + etherBalance (hist.world b))
    (hcode : ManagerCoded hist b) : SolvInvEther hist p L b := by
  obtain ⟨G, hrel, hle⟩ := ha.backed
  have hsub := seeded_mono (p := p) L hab
  refine ⟨hcode, unattributedKept_words hab ha.kept hw, ha.origins.transport hab hw.1, lockFacts_transport hab ha.lock hw hf, hlocks,
    extendGhost (seeded hist p L a) G, relOn_words hw (relOn_extend hsub hf hc hrel), ?_⟩
  unfold lhsEther at hle ⊢
  rw [book_words hw, book_extend G hsub hf hc]
  have h1 : ((effUnposted hist 0 etherBalance p b 0 : Int) : ℚ) ≤ ((effUnposted hist 0 etherBalance p a 0 : Int) : ℚ) := by
    exact_mod_cast hu
  have h2 : ((etherInFlight hist b : Nat) : ℚ) + ((etherSlack hist b : Nat) : ℚ) +
      ((etherBalance (hist.world a) : Nat) : ℚ) ≤
      ((etherInFlight hist a : Nat) : ℚ) + ((etherSlack hist a : Nat) : ℚ) +
      ((etherBalance (hist.world b) : Nat) : ℚ) := by exact_mod_cast hfl
  linarith

/-! ## Clause (iii) at the next place -/

theorem OtherConfig.noFrame {hist : History} {tok : Address} {bal : World → Nat} {p a b : hist.Place}
    (hRL : OuterReturnLockedStatement) (h : OtherConfig hist p a b) (hL : StackLocks hist tok bal p a)
    (hcode : ManagerCoded hist a) (hw : WordsEq (hist.world a) (hist.world b))
    (hall : ∀ ctx ∈ (hist.pt b).openFrames, RunsAs manager ctx = false) : Locked (hist.world b) := by
  by_cases hm : ∃ ctx ∈ (hist.pt a).openFrames, RunsAs manager ctx = true
  · exact hRL hist tok bal p a b h hL hcode hall hm
  · refine (locked_words hw).mpr (hL.noFrameLocked fun ctx hctx => ?_)
    cases hx : RunsAs manager ctx with
    | false => rfl
    | true => exact absurd ⟨ctx, hctx, hx⟩ hm

/-- Outside every frame no transfer is open, so the premise admits no fall into `b`. -/
theorem balance_not_lowered_outside {hist : History} {c : Token} {p q a b : hist.Place} (hpa : p ≤ a)
    (hnx : b.val = a.val + 1) (hbq : b ≤ q) (hhon : Token.HonestOn manager c hist p q)
    (hres : (hist.pt b).restored = false) (hoa : Outside hist a) :
    c.balance (hist.world a) manager ≤ c.balance (hist.world b) manager := by
  have hpb : p < b := by show p.val < b.val; have : p.val ≤ a.val := hpa; omega
  have hon := (hhon b hpb hbq).1
  rw [scanBefore_next hnx] at hon
  have hprev : (scan hist c.addr (fun w => c.balance w manager) p a).prev = some (hist.world a) := by
    rw [← scanBefore_next hnx, hnx]
    exact scanBefore_prev _ _ _ _ _ _ _ (getElem?_pt hist a)
  by_contra hlt
  obtain ⟨x, hx, -⟩ := hon (hist.world a) hprev hres (Nat.lt_of_not_le hlt)
  rw [(scan_outside hoa c.addr (fun w => c.balance w manager) p).1] at hx
  cases hx

/-- Outside every frame no transfer is open, so the ether premise's analogue is the world fact. -/
theorem etherFlight_outside {hist : History} {j : hist.Place} (h : Outside hist j) :
    etherInFlight hist j = 0 ∧ etherSlack hist j = 0 := by
  unfold etherInFlight etherSlack
  rw [h.2.1]
  exact ⟨rfl, rfl⟩

/-! ## Row 2: a step of another frame, at the places -/

/-- **`NextWorlds` at a step of another frame** (row 2): when `b` is a visit that does not start a
frame, `a` is the previous visit of the same frame (a plain step or a call that finished at entry)
or that frame's return boundary; the frame does not run as the manager, so J1 (`head_keeps`) keeps
the manager's words and code, or the two worlds are the same. -/
theorem OtherConfig.worlds_cont {hist : History} {p a b : hist.Place} (h : OtherConfig hist p a b)
    (hca : ManagerCoded hist a) {v' : Frame.Run.Visit} (hv' : (hist.pt b).visit = some v')
    (hfs : v'.frameStart = false) : WordsEq (hist.world a) (hist.world b) ∧ ManagerCoded hist b := by
  rcases h.pair.cont v' hv' hfs with ⟨v, hv, hctx, hcont⟩ | ⟨-, hw⟩
  · have hrun : RunsAs manager v.node.start.context = false := hctx ▸ h.not_manager_cont hv' hfs
    have hne : v.node.start.context.recipient ≠ manager := fun he => by
      unfold RunsAs at hrun; rw [he, beq_self_eq_true] at hrun; cases hrun
    have hwa : hist.world a = v.node.start.state.world :=
      visit_world hist a.val (hist.pt a) v (getElem?_pt hist a) hv
    have hwb : hist.world b = v'.node.start.state.world :=
      visit_world hist b.val (hist.pt b) v' (getElem?_pt hist b) hv'
    have hp : v.node.start.state.world.state.Protected manager := by rw [← hwa]; exact hca.prot
    have hk := head_keeps manager v.node hne hp
    unfold HeadKeeps at hk
    have hk' : AccountKept manager (hist.world a) (hist.world b) := by
      rcases hcont with ⟨pc, st, hh, hst⟩ | ⟨f, res, pc, st, hh, hst⟩
      · rw [hh] at hk; rw [hwa, hwb, hst]; exact hk
      · rw [hh] at hk; rw [hwa, hwb, hst]; exact hk
    exact ⟨WordsEq.of_kept hk', hca.of_code hk'.code⟩
  · have hw' : hist.world b = hist.world a := hw
    rw [hw']
    exact ⟨WordsEq.refl _, by unfold ManagerCoded; rw [hw']; exact hca⟩

/-- Both stores and the code survive an actual child entry. This holds for every spawning
frame, including an outer manager calling a hook and an external frame calling the manager. -/
theorem OtherConfig.worlds_child {hist : History} {p a b : hist.Place} (h : OtherConfig hist p a b)
    (hc : ManagerCoded hist a) {v : Frame.Run.Visit} (hv : (hist.pt a).visit = some v)
    {f : Frame} {cr : Frame.Running} {raw : Except Fault Frame.Exit} {pc : Nat} {s : Frame.State}
    (head : v.node.head = .callRan f cr raw pc s) :
    WordsEq (hist.world a) (hist.world b) ∧ ManagerCoded hist b := by
  obtain ⟨j, w, hj, hw, _, _, start, _⟩ := history_child_entry_at hv head h.kept
  have eq : j = b := Fin.ext (hj.trans h.next.symm)
  subst j
  have before := visit_world hist a.val (hist.pt a) v (getElem?_pt hist a) hv
  have after := visit_world hist b.val (hist.pt b) w (getElem?_pt hist b) hw
  rw [start] at after
  change hist.world a = _ at before
  change hist.world b = _ at after
  have size := hc.size_ne
  rw [before] at size
  obtain ⟨hs, ht, hcode⟩ := callRan_entry_words head size
  rw [← before, ← after] at hs ht hcode
  exact ⟨⟨hs, ht⟩, hc.of_code hcode⟩

/-! ## The assembled steps -/

/-- **`StepOtherTokenStatement`**, from the facts not yet proved. -/
theorem stepOther_token {rules : Prop} (hMF : ManagerFramesStatement) (hW : NextWorldsStatement)
    (hRL : OuterReturnLockedStatement) : StepOtherTokenStatement rules := by
  intro _ hO hist hcov c p q a b L hseg hres hr hpa hba hnb hbq hhon hs inv
  have hnx := next_boundary_succ hr hnb hres hseg
  have h : OtherConfig hist p a b := ⟨hcov, hr, hpa, hba, hnx, hres, hseg⟩
  have hab : a ≤ b := by show a.val ≤ b.val; omega
  rcases hW hist p a b h inv.code with ⟨hw, hcb⟩ | ⟨hoa, hob, hsl, htl, hcb⟩
  · exact stepNext_token hr hpa hnx hbq hhon hs inv hres hw hcb
      (stackLocks_next hnx hres inv.locks (locked_words hw) (fun T e hP => h.pushed hO hMF hcb _ _ T e hP)
        (h.noFrame hRL inv.locks inv.code hw))
      (h.pushedAllow hO hMF _ _) (h.dropsQuiet hO hMF _ _ _)
  · exact solvInvToken_drop hr hpa hab hbq hs (parseZero_seeded hab hbq hs inv.origins) inv
      hoa hob hsl htl (balance_not_lowered_outside hpa hnx hbq hhon hres hoa) hcb

/-- **`StepOtherEtherStatement`**, from the facts not yet proved. -/
theorem stepOther_ether {rules : Prop} (hMF : ManagerFramesStatement) (hW : NextWorldsStatement)
    (hRL : OuterReturnLockedStatement) (hE : EtherNextStatement) : StepOtherEtherStatement rules := by
  intro _ hO hist hcov p q a b L hseg hres hr hpa hba hnb hbq heth hs inv
  have hnx := next_boundary_succ hr hnb hres hseg
  have h : OtherConfig hist p a b := ⟨hcov, hr, hpa, hba, hnx, hres, hseg⟩
  have hab : a ≤ b := by show a.val ≤ b.val; omega
  have hc := parseZero_seeded hab hbq hs inv.origins
  have hfl := hE hist p a b h heth inv.code
  rcases hW hist p a b h inv.code with ⟨hw, hcb⟩ | ⟨hoa, hob, hsl, htl, hcb⟩
  · exact solvInvEther_transport_flight hab inv hw (freshIn_seeded hr hpa hab hbq hs inv.kept) hc
      (stackLocks_next hnx hres inv.locks (locked_words hw) (fun T e hP => h.pushed hO hMF hcb _ _ T e hP)
        (h.noFrame hRL inv.locks inv.code hw))
      (effUnposted_next hnx hres (h.dropsQuiet hO hMF _ _ _)) hfl hcb
  · have hbal : etherBalance (hist.world a) ≤ etherBalance (hist.world b) := by
      rw [(etherFlight_outside hoa).1, (etherFlight_outside hoa).2, (etherFlight_outside hob).1,
        (etherFlight_outside hob).2] at hfl
      omega
    exact solvInvEther_drop hr hpa hab hbq hs hc inv hoa hob hsl htl hbal hcb

/-- The ghost relation at every boundary follows from code persistence and the world changes
outside segments. The manager's segment rules supply exactly the same-frame case. -/
theorem ghostInduction_of_segments (stored : ManagerStoredCodeStatement) (worlds : NextWorldsStatement)
    (price : PriorKeepsPriceStatement) :
    GhostInductionStatement SegmentRulesDone := by
  apply induction_ghost_of_step ghostBase
  intro hI hO hist hcov p q a b L
  by_cases same : SameManagerFrame hist a b
  · exact stepSame_ghost hI hO.1 stored price hcov same
  cases restored : (hist.pt b).restored with
  | true => exact stepUndo_ghost restored
  | false =>
    intro rooted hpa bound next hbq apart inv
    have cfg : OtherConfig hist p a b :=
      ⟨hcov, rooted, hpa, bound, next_boundary_succ rooted next restored same, restored, same⟩
    have hab := le_of_lt next.1
    rcases worlds hist p a b cfg inv.code with ⟨hw, hc⟩ | ⟨_, _, hs, ht, hc⟩
    · exact stepNext_ghost rooted hpa hab hbq apart inv hw hc
    · exact ghostInv_drop rooted hpa hab hbq apart (parseZero_seeded hab hbq apart inv.origins)
        inv hs ht hc

/-- The combined solvency interface supplies the segment rules for the ghost induction. -/
theorem ghostInduction_of_worlds (stored : ManagerStoredCodeStatement) (worlds : NextWorldsStatement)
    (price : PriorKeepsPriceStatement) : GhostInductionStatement :=
  fun interface => ghostInduction_of_segments stored worlds price interface.1

end Blanc.V4.Proof
