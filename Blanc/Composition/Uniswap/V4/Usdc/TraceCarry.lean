import Blanc.Composition.Uniswap.V4.Usdc.TraceRoute
import Blanc.Composition.Uniswap.V4.Proof.HashedBy

/-! # Wiring and initialization throughout committed execution

The fork condition here is just absence of state gas. The stronger
historical restrictions on signatures are unnecessary for this carry.
-/

namespace Blanc.V4.Usdc.Trace

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.Chain.PlaceCarry Blanc.Lift
open Blanc.V4.Headline ProxyWalk

variable {F T : Frame.Run.Node} {hist : History} {run : List Item}
    {r : Address} {i : Nat} {w : World}

/-- The part of the stored state that identifies the current implementation. -/
def Ready (words : U256 → U256) : Prop :=
  ((words usdcImplSlot.toU256).toNat = usdcImpl.toNat ∧
    (words usdcAdminSlot.toU256).toNat = usdcAdmin.toNat) ∧
  ((words (8 : Nat).toU256).toNat / 2 ^ 160 % 2 ^ 8 ≠ 0 ∧
    (words (18 : Nat).toU256).toNat % 2 ^ 8 = 3)

theorem ready_iff : Ready (wordsOf usdc w) ↔ UsdcWired w ∧ UsdcInitialized w := Iff.rfl

def NoAdmin (T : Frame.Run.Node) : Prop :=
  ∀ F, VisitIn T F → F.start.context.caller ≠ usdcAdmin

structure Kept (hist : History) (run : List Item) (T F : Frame.Run.Node) : Prop extends Routed F where
  visit : VisitIn T F
  finished : Frame.rawFinished F.exit = true
  track : Tracks hist run F

theorem Kept.child (frm : Kept hist run T F) (wired : UsdcWired F.start.state.world)
    (c : RanAt F i) (success : succeeded c.made.result = true) :
    Kept hist run T c.childNode := by
  have visit : VisitIn F c.childNode := visitIn_child (visitIn_self F) c.node_mem rfl
  have facts : c.childNode.start.Entered ∧ c.childNode.start.context.block = F.start.context.block := by
    obtain ⟨u, hu, start, eq⟩ := visit
    rw [← eq]
    exact ⟨Frame.Run.visits_entered F.run frm.fresh hu start, Frame.Run.visits_block F.run hu⟩
  refine ⟨⟨facts.1, ?_, frm.codes.child c, frm.childRoute wired c⟩,
    visitIn_child frm.visit c.node_mem rfl, ?_, ?_⟩
  · rw [facts.2]
    exact frm.legacy
  · exact Frame.raw_commits_of_settlementCommits
      ((succeeded_bind_settle c.f c.raw).symm.trans success)
  · exact fun p hp => frm.track p (hashedBy_sub (c.child_mem success) p hp)

theorem Kept.implementation (frm : Kept hist run T F)
    (who : F.start.context.recipient = usdc) (impl : F.start.context.code = mainnetCodes.v22) :
    UsdcFrame mainnetCodes .v22 F.start.context.block.fork F :=
  ⟨⟨beq_iff_eq.mpr who, impl, rfl, frm.fresh, fun _ => frm.codes.checker⟩, frm.finished⟩

theorem Kept.localCase (frm : Kept hist run T F) (silent : NoAdmin T)
    (wired : UsdcWired F.start.state.world) :
    (F.start.context.recipient = usdc → SpineSStoreP F (fun _ => False)) ∨
      (F.start.context.recipient = usdc ∧ F.start.context.code = mainnetCodes.v22) := by
  by_cases who : F.start.context.recipient = usdc
  · rcases frm.route who with proxy | impl | lib
    · left
      intro _ x mem store
      have admin := ((proxy_frame proxy frm.fresh x mem).2.2.1 store.1).1
      rw [adminWord who wired] at admin
      exact silent F frm.visit (Address.toU256_inj admin)
    · exact .inr ⟨who, impl⟩
    · exact .inl fun _ x mem store => (libraryOps lib frm.fresh mem).2.2 store
  exact .inl fun h => (who h).elim

theorem Kept.stores (frm : Kept hist run T F) (silent : NoAdmin T)
    (apart : UsdcSlotsApart hist run r) (who : F.start.context.recipient = usdc)
    (start : Ready (wordsOf usdc F.start.state.world)) : SpineSStoreP F Stable := by
  obtain ⟨wired, init⟩ := ready_iff.mp start
  rcases frm.localCase silent wired with quiet | ⟨_, impl⟩
  · exact fun x mem store => (quiet who x mem store).elim
  obtain ⟨_, st, done⟩ := rawFinished_form frm.finished
  exact stable (frm.implementation who impl) rfl init
    (w := st.world) (by rw [done]; rfl) apart frm.track

theorem readyRules (silent : NoAdmin T) (apart : UsdcSlotsApart hist run r) :
    PlaceRules usdc Ready (Kept hist run T) where
  sstore := by
    intro F i c frm upTo who store
    have mem : nextNode c ∈ Frame.Run.spine F.run := List.mem_of_getElem? c.onSpine
    have recipient : F.start.context.recipient = usdc := by
      rw [← spine_context F.run (nextNode c) mem]
      exact who
    have safe := frm.stores silent apart recipient (PlacePoints.spine_start_inv upTo) _ mem store
    have before := ready_iff.mp (upTo i le_rfl _ c.onSpine)
    rw [← PlacePoints.post_words c store who]
    exact ready_iff.mpr (safe.keeps (y := ⟨_, c.out, c.rest⟩) store rfl who before.1 before.2)
  noDestruct := by
    intro F i c frm _ who
    let x : Frame.Run.Node := ⟨c.r, c.out, .halt c.stepped⟩
    have mem : x ∈ Frame.Run.spine F.run := List.mem_of_getElem? c.onSpine
    exact frm.noDestruct (F := F) (by rw [← spine_context F.run x mem]; exact who) mem
  descend := by
    intro F i c frm upTo _ success
    exact frm.child (ready_iff.mp (PlacePoints.spine_start_inv upTo)).1 c success

theorem Kept.ready (frm : Kept hist run T F) (silent : NoAdmin T)
    (apart : UsdcSlotsApart hist run r) (start : Ready (wordsOf usdc F.start.state.world)) :
    (∀ x ∈ Frame.Run.spine F.run, Ready (wordsOf usdc x.start.state.world)) ∧
      (∀ e, F.exit = .ok e → Ready (wordsOf usdc e.state.world)) ∧
      ∀ z, Item.step z ∈ everywhere (did F.run) → Ready (wordsOf usdc z.state.world) := by
  obtain ⟨spine, finish, seen⟩ := place_carry_frame (readyRules silent apart)
    ProxyCarry.code_size_ne F frm frm.codes.proxy start
  exact ⟨spine, fun _ he => finish _ he frm.finished, seen⟩

end Blanc.V4.Usdc.Trace
