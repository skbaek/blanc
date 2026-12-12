import Blanc.Composition.Uniswap.V4.Usdc.BookStorage
import Blanc.Composition.Uniswap.V4.Usdc.MainnetAssembly

/-! # A USDC frame either spares the books or carries their invariants -/

namespace Blanc.V4.Usdc.Books

open Jaune Blanc.Chain Blanc.V4.Headline ProxyWindows PlacePoints

variable {F : Frame.Run.Node} {v : UsdcVersion} {fork : Fork} {w : World}

/-- The owner did not request an allowance or validate a grant in this frame. -/
structure NoGrant (F : Frame.Run.Node) : Prop where
  caller : F.start.context.caller ≠ manager
  recovered : ¬ RecoveredTo F manager
  approved : ¬ Approved1271 F manager

theorem noAllowance_frame (scope : UsdcForkScope fork)
    (frame : UsdcFrame mainnetCodes v fork F) (formed : UsdcFrameWellFormed F.start.state.world)
    (apart : ∀ b, UsdcFrameApart F
      [(mapPre (addrWord manager) 10, 0), (usdcAllowancePre manager b, 0)])
    (denied : NoGrant F) (exit : exitWorld? F.exit = some w)
    (prior : NoAllowance (F.start.state.world.state.get usdc).storage) :
    SparesKeys BookKey F ∨ NoAllowance (w.state.get usdc).storage := by
  by_cases quiet : QuietFrame F
  · exact .inl quiet.spares
  right
  intro b
  by_contra pos
  rcases mainnetAllowance_quiet scope frame formed (apart b) (prior b) exit pos with
      silent | caller | recovered | approved
  · exact quiet silent
  · exact denied.caller caller.symm
  · exact denied.recovered recovered
  · exact denied.approved approved

theorem covered_frame (scope : UsdcForkScope fork)
    (frame : UsdcFrame mainnetCodes v fork F) (formed : UsdcFrameWellFormed F.start.state.world)
    (apart : ∀ a, UsdcFrameApart F [(mapPre (addrWord a) 9, 0)])
    (exit : exitWorld? F.exit = some w)
    (prior : Covered (decide (v = .v22)) (F.start.state.world.state.get usdc).storage) :
    SparesKeys BookKey F ∨ Covered (decide (v = .v22)) (w.state.get usdc).storage := by
  rcases mainnetLedger_quiet scope frame formed exit with quiet | keep
  · exact .inl quiet.spares
  exact .inr ((covered_iff v w).mpr (keep apart ((covered_iff v _).mp prior)))

/-- A proxy call can write the wiring slots. The linked library has no
persistent writes. Both leave changes to the books to their children. -/
theorem frame_cases {hist : History} {n0 k e : Nat} {S : UsdcPlaceSetup}
    (P : UsdcPlaceInputs hist n0 k e S) (main : S.codes = mainnetCodes)
    {root : TopLevel.Execution} (hca : CodesAtRoot (usdc :: S.members) S.codeOf root)
    (hent : root.running.Entered) (frm : UsdcFrm S root F)
    (scope : UsdcForkScope F.start.context.block.fork)
    (recipient : F.start.context.recipient = usdc)
    (apart : UsdcListedApart usdcSeedPres) (finished : Frame.rawFinished F.exit = true) :
    SparesKeys BookKey F ∨ ∃ i, UsdcFrame mainnetCodes i F.start.context.block.fork F := by
  obtain ⟨entered, -, held⟩ := PlacePoints.visit_facts P hca hent frm.1
  obtain ⟨a, mem, code⟩ := frm.2.1 recipient
  rcases List.mem_cons.mp mem with rfl | mem
  · exact .inl (proxy_spares_books scope (code.trans P.proxyOf) entered apart)
  rcases P.memberKinds a mem with ⟨i, hi, lib⟩ | hl
  · right
    rw [← main]
    exact ⟨i, ⟨⟨beq_iff_eq.mpr recipient, code.trans hi, rfl, entered, fun h => by
      rw [held _ (List.mem_cons_of_mem _ (lib h).1), (lib h).2]⟩, finished⟩⟩
  · rw [main] at hl
    exact .inl (quiet_of_library scope rfl (code.trans hl) entered).spares

end Blanc.V4.Usdc.Books
