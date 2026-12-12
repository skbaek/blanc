import Blanc.Uniswap.V4.Usdc.UpgraderCarry
import Blanc.Uniswap.V4.Usdc.PlacePoints
import Blanc.Uniswap.V4.Usdc.ProxySuccess
import Blanc.Uniswap.V4.Usdc.ChangeAdminEffect
import Blanc.Chain.DeletionWord
import Blanc.Chain.RootDeletion
import Blanc.Uniswap.V4.Proof.F7BeforeHook

/-! # An upgrader's death implies the admin is home

Goal `blanc-uniswap-line-v1`, the USDC upgraders (part 9, A4). Where a root's settlement schedules
the upgrader `upg` for deletion, USDC's admin word is `usdcAdmin` in the world the root settles to
(`death_home`). `root_deletion_word` carries "`upg` scheduled for deletion implies the admin word is
`usdcAdmin`" through the root; its obligations:

* every `SSTORE` into the admin word writes `usdcAdmin` (`Root.admin_stores` with targets
  `[usdcAdmin]`);
* a frame entered with the admin word `usdcAdmin` finishes with it (`place_carry_frameD`, the
  frame predicate `VisitIn`);
* a visit running as `upg` at `SELFDESTRUCT` sees the admin word at `usdcAdmin`: by
  `UpgraderDiesAfterHandback` an earlier node of its frame's spine called slot 1 (USDC, carried by
  `upgrader_root_spines`) with `changeAdmin`, and that call succeeded; the child ran the proxy
  (no precompile answers at USDC's address) and finished, so its caller is the admin
  (`proxy_caller_admin_at`, with (M) for the implementation), its argument is `usdcAdmin` (the
  frame predicate's targets) and it leaves the admin word at its argument (`changeAdmin_effect`);
  the caller resumes with that word and keeps it to the `SELFDESTRUCT` (`spine_suffix_word`).
-/

namespace Blanc.V4.Usdc.UpgraderDeath

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.Chain.PlaceCarry Blanc.V4.Headline
  Blanc.V4.Usdc Blanc.V4.Usdc.ProxyWindows Blanc.V4.Usdc.ProxyWalk Blanc.V4.Usdc.PlacePoints
  Blanc.V4.Usdc.UpgraderCarry

/-! ## 1. A successful call before a later node of the spine ran its child -/

/-- **A successful call from a spine node that is not the spine's last ran its child**, unless the
child was entered to a successful result at once (`ran` excludes that): the node is a `RanAt` of
the frame, with the call's child frame, and the call kept. -/
theorem call_ranAt {F x : Frame.Run.Node} {c : Frame.Run.Call} (hc : c ∈ Frame.Run.calls F.run)
    {i j : Nat} (hi : (Frame.Run.spine F.run)[i]? = some c.site.node)
    (hj : (Frame.Run.spine F.run)[j]? = some x) (hij : i < j)
    (ok : succeeded c.result = true) (ran : ∀ res, enter c.child ≠ .done (.ok res)) :
    ∃ rc : RanAt F i, rc.f = c.child ∧ succeeded rc.made.result = true := by
  obtain ⟨p0, pc0, hsp⟩ := Frame.Run.calls_step_spawn hc
  have hlen : 1 < (Frame.Run.spine c.site.node.run).length := by
    rw [spine_drop_length F.run hi]
    have := (List.getElem?_eq_some_iff.mp hj).1
    omega
  obtain ⟨n, hran⟩ : ∃ n, c.ran = some n := by
    cases hr : c.ran with
    | some n => exact ⟨n, rfl⟩
    | none =>
      have hd := (Frame.Run.calls_ran_eq_none_iff hc).mp hr
      cases hres : c.result with
      | error => rw [hres] at ok; cases ok
      | ok res => exact (ran res (hres ▸ hd)).elim
  obtain ⟨hentN, hresN⟩ := Frame.Run.calls_ran_eq_some hc hran
  revert hi hsp hlen
  rcases c.site.node with ⟨r, out, t⟩
  intro hi hsp hlen
  change step r = _ at hsp
  cases t with
  | halt => simp only [Frame.Run.spine, List.length_singleton, Nat.lt_irrefl] at hlen
  | callDoneEnd => simp only [Frame.Run.spine, List.length_singleton, Nat.lt_irrefl] at hlen
  | callRanEnd => simp only [Frame.Run.spine, List.length_singleton, Nat.lt_irrefl] at hlen
  | next hs => rw [hs] at hsp; cases hsp
  | callDone hs he =>
    rw [hs] at hsp
    cases hsp
    rw [hentN] at he
    cases he
  | @callRan f p pc cr raw state hs he child hres rest =>
    rw [hs] at hsp
    cases hsp
    rw [hentN] at he
    cases he
    have hexit : n.exit = raw :=
      ((Jaune.Frame.run_iff _ _).mp ⟨n.run⟩).symm.trans ((Jaune.Frame.run_iff _ _).mp ⟨child⟩)
    refine ⟨⟨r, c.child, p, pc, n.start, raw, state, out, hs, hentN, child, hres, rest, hi⟩, rfl, ?_⟩
    change succeeded (raw >>= settle c.child) = true
    rw [← hexit, ← hresN]
    exact ok

/-- The node a call's caller resumes at is the next node of the spine. -/
theorem RanAt.next_onSpine {F : Frame.Run.Node} {i : Nat} (rc : RanAt F i) :
    (Frame.Run.spine F.run)[i + 1]? = some ⟨⟨rc.pc, rc.r.context, rc.state⟩, rc.out, rc.rest⟩ := by
  have hd := spine_drop F.run i _ rc.onSpine
  have h1 : (Frame.Run.spine (Frame.Run.callRan rc.stepped rc.entered rc.child rc.returned rc.rest))[1]? =
      some ⟨⟨rc.pc, rc.r.context, rc.state⟩, rc.out, rc.rest⟩ := by
    rw [Frame.Run.spine, List.getElem?_cons_succ]
    exact spine_zero rc.rest
  change (Frame.Run.spine (Frame.Run.callRan rc.stepped rc.entered rc.child rc.returned rc.rest)) = _ at hd
  rw [hd, List.getElem?_drop] at h1
  exact h1

end Blanc.V4.Usdc.UpgraderDeath
