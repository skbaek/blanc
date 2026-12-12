import Blanc.Composition.Uniswap.V4.Usdc.BookFrames
import Blanc.Chain.ScanWindow

/-! # The USDC books through a block of the proxy history

Only the implementation cases require a proof about the book.
The library is quiet and the proxy spares the relevant keys.
The checkpoint invariant supplies the guard and the frame facts
even for calls inside rolled-back executions. -/

namespace Blanc.V4.Usdc.Books

open Jaune Blanc.Chain Blanc.Chain.PlaceCarry Blanc.V4.Headline ProxyWindows PlacePoints

variable {hist : History} {n0 k e : Nat} {S : UsdcPlaceSetup}
    {Q : Storage → Prop} {r : Block.Run hist.cfg}

/-- The obligation on implementations reached in one block. -/
def KeepsBook (Q : Storage → Prop) (r : Block.Run hist.cfg) : Prop :=
  ∀ root ∈ r.body.executions, ∀ u ∈ root.run.visits, u.frameStart = true →
    u.node.start.context.recipient = usdc →
    UsdcForkScope u.node.start.context.block.fork →
    UsdcFrameWellFormed u.node.start.state.world →
    ∀ v, UsdcFrame mainnetCodes v u.node.start.context.block.fork u.node →
    ∀ w, exitWorld? u.node.exit = some w →
    Q (u.node.start.state.world.state.get usdc).storage →
    SparesKeys BookKey u.node ∨ Q (w.state.get usdc).storage

/-- A block in an identified stretch, with code and checkpoint facts. -/
structure Ready (hist : History) (n0 : Nat) (r : Block.Run hist.cfg) (k e : Nat)
    (S : UsdcPlaceSetup) : Prop where
  inputs : UsdcPlaceInputs hist n0 k e S
  main : S.codes = mainnetCodes
  mapping : S.codeOf = WindowAssembly.codeMap mainnetCodeOf
  addresses : ∀ v ∈ S.impls, v ∈ usdcRunsAs
  final : WindowAssembly.FinalTargets S.impls S.admins
  parent : CodesHeld (usdc :: S.members) S.codeOf r.parent.state
  roots : ∀ root ∈ r.body.executions, RootsIn hist k e root ∧
    UsdcInv S.impls S.admins (wordsOf usdc root.frame.checkpoint.world)

/-- The root facts shared by the storage and routing arguments. -/
structure CheckedRoot (hist : History) (k e : Nat) (S : UsdcPlaceSetup)
    (root : TopLevel.Execution) : Prop where
  inRange : RootsIn hist k e root
  codes : CodesAtRoot (usdc :: S.members) S.codeOf root
  entered : root.running.Entered
  start : UsdcInv S.impls S.admins (wordsOf usdc root.running.state.world)

theorem through_block_writes (ready : Ready hist n0 r k e S) (fork : HistoryFork r.fork)
    (apart : UsdcListedApart usdcSeedPres)
    {R : U256 → U256 → U256 → Prop} (reads : RespectsWrites R Q)
    (writes : ∀ root, CheckedRoot hist k e S root → ∀ F, VisitIn (CallView.rootNode root) F →
      F.start.context.recipient = usdc → SparesKeys BookKey F → WritesOnly R usdc F)
    (keep : ∀ root ∈ r.body.executions, CheckedRoot hist k e S root →
      ∀ u ∈ root.run.visits, u.frameStart = true → u.node.start.context.recipient = usdc →
      UsdcForkScope u.node.start.context.block.fork → UsdcFrameWellFormed u.node.start.state.world →
      ∀ v, UsdcFrame mainnetCodes v u.node.start.context.block.fork u.node →
      ∀ x, u.node.exit = .ok x → Q (u.node.start.state.world.state.get usdc).storage →
      SparesKeys BookKey u.node ∨ Q (x.state.world.state.get usdc).storage) :
    Q (r.parent.state.get usdc).storage → Q (r.post.state.get usdc).storage := by
  have P := ready.inputs
  refine block_carry P.memberCodes List.mem_cons_self r fork ready.parent ?_ ?_
  · intro root hr codes
    obtain ⟨hroot, checkpoint⟩ := ready.roots root hr
    exact guard_at_root P hroot codes (r.executions_run_entered root hr).2
      (running_inv P codes checkpoint)
  intro root hr codes
  obtain ⟨hroot, checkpoint⟩ := ready.roots root hr
  have entered := (r.executions_run_entered root hr).2
  have start := running_inv P codes checkpoint
  refine ownFramesCarry_writes reads (P.memberCodes.size_ne usdc List.mem_cons_self)
    root.run (codes usdc List.mem_cons_self).entry [] true true [] 0 ?_
  intro u hu fresh recipient x hx finished prior
  have visit : u ∈ root.run.visits := List.mem_filterMap.mpr ⟨_, hu, rfl⟩
  obtain ⟨inv, frm⟩ := visits_at_root P hroot codes entered start u visit
  have scope : UsdcForkScope u.node.start.context.block.fork := by
    rw [Frame.Run.visits_block root.run visit]
    exact P.forks root hroot
  have checked : CheckedRoot hist k e S root := ⟨hroot, codes, entered, start⟩
  have spare := writes root checked u.node (frm fresh).1 recipient
  rcases frame_cases P ready.main codes entered (frm fresh) scope recipient apart finished with
    spared | ⟨v, frame⟩
  · exact .inl (spare spared)
  exact (keep root hr checked u visit fresh recipient scope inv.2.2 v frame x hx prior).imp_left spare

theorem through_block (ready : Ready hist n0 r k e S) (fork : HistoryFork r.fork)
    (apart : UsdcListedApart usdcSeedPres) (reads : RespectsKeys BookKey Q)
    (keep : KeepsBook Q r) :
    Q (r.parent.state.get usdc).storage → Q (r.post.state.get usdc).storage := by
  refine through_block_writes ready fork apart (RespectsKeys.writes reads) ?_ ?_
  · exact fun _ _ _ _ _ q => ⟨q.spared, q.noDelete, q.noStateGas⟩
  intro root hr _ u visit fresh recipient scope wf v frame x hx prior
  exact keep root hr u visit fresh recipient scope wf v frame x.state.world
    (by rw [hx]; exact exitWorld?_ok x) prior

theorem keeps_noAllowance
    (denied : ∀ root ∈ r.body.executions, ∀ u ∈ root.run.visits, u.frameStart = true →
      u.node.start.context.recipient = usdc →
      ∀ v, UsdcFrame mainnetCodes v u.node.start.context.block.fork u.node → NoGrant u.node)
    (apart : ∀ root ∈ r.body.executions, ∀ u ∈ root.run.visits, u.frameStart = true →
      u.node.start.context.recipient = usdc →
      ∀ v, UsdcFrame mainnetCodes v u.node.start.context.block.fork u.node →
      ∀ b, UsdcFrameApart u.node
        [(mapPre (addrWord manager) 10, 0), (usdcAllowancePre manager b, 0)]) :
    KeepsBook NoAllowance r := by
  intro root hr u hu fresh recipient scope formed v frame w exit
  exact noAllowance_frame scope frame formed (apart root hr u hu fresh recipient v frame)
    (denied root hr u hu fresh recipient v frame) exit

end Blanc.V4.Usdc.Books
