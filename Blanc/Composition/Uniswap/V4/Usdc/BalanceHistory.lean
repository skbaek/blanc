import Blanc.Composition.Uniswap.V4.Usdc.BookHistory
import Blanc.Composition.Uniswap.V4.Usdc.BookDispatch
import Blanc.Composition.Uniswap.V4.Usdc.BookCutover

/-! # USDC balance coverage over the full upgrade history

Each implementation frame carries the accounting invariant for its own
balance representation. The proxy can change representations exactly in
the direction admitted by the cutover. -/

namespace Blanc.V4.Usdc.Books

open Jaune Blanc.Chain Blanc.Chain.PlaceCarry Blanc.V4.Headline ProxyWindows PlacePoints WindowAssembly

variable {hist : History} {n0 k e : Nat} {r : Block.Run hist.cfg} {S : UsdcPlaceSetup}
    {root : TopLevel.Execution} {F : Frame.Run.Node} {v : UsdcVersion}

/-- The V2.2 runtime has 23464 bytes. Its length distinguishes the final
address from every other member and the final version from the legacy ones. -/
private theorem final_member (a : Address) (member : a ∈ usdcRunsAs) :
    (mainnetCodeOf a).size = 23464 ↔ a = usdcImpl := by
  simp only [usdcRunsAs, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem final_version (i : UsdcVersion) :
    (mainnetCodes.code i).size = 23464 ↔ i = .v22 := by
  cases i <;> decide +kernel

private theorem final_size (t : Address) (ht : t ∈ usdcRunsAs) (i : UsdcVersion)
    (size : (mainnetCodeOf t).size = (mainnetCodes.code i).size) :
    t = usdcImpl ↔ i = .v22 :=
  (final_member t ht).symm.trans
    ((iff_of_eq (congrArg (fun n => n = 23464) size)).trans (final_version i))

theorem current_iff (ready : Ready hist n0 r k e S) (checked : CheckedRoot hist k e S root)
    (inside : VisitIn (CallView.rootNode root) F) (recipient : F.start.context.recipient = usdc)
    (frame : UsdcFrame mainnetCodes v F.start.context.block.fork F) :
    Current (F.start.state.world.state.get usdc).storage ↔ v = .v22 := by
  have route := routed_visits (ready.inputs.atRoot checked.inRange) checked.codes checked.entered
    checked.start F inside recipient
  rcases route with proxy | library | ⟨t, ht, slot, code⟩
  · have bad : (mainnetCodes.code v).size ≠ proxyCode.size := by cases v <;> decide +kernel
    exact (bad (congrArg ByteArray.size (frame.code.symm.trans proxy))).elim
  · rw [ready.main] at library
    have bad : (mainnetCodes.code v).size ≠ mainnetCodes.lib.size := by cases v <;> decide +kernel
    exact (bad (congrArg ByteArray.size (frame.code.symm.trans library))).elim
  have member := ready.addresses t ht
  rw [ready.mapping, codeMap_of member] at code
  have version := final_size t member v (congrArg ByteArray.size (code.symm.trans frame.code))
  change wordsOf usdc F.start.state.world usdcImplSlot.toU256 = usdcImpl.toU256 ↔ _
  rw [slot, ← version]
  exact ⟨Address.toU256_inj, congrArg Address.toU256⟩

def BalanceApart (F : Frame.Run.Node) : Prop :=
  ∀ a, UsdcFrameApart F [(mapPre (addrWord a) 9, 0)]

theorem backed_frame (ready : Ready hist n0 r k e S) (checked : CheckedRoot hist k e S root)
    (inside : VisitIn (CallView.rootNode root) F) (recipient : F.start.context.recipient = usdc)
    (scope : UsdcForkScope F.start.context.block.fork)
    (formed : UsdcFrameWellFormed F.start.state.world)
    (frame : UsdcFrame mainnetCodes v F.start.context.block.fork F) (apart : BalanceApart F)
    {x : Frame.Exit} (ok : F.exit = .ok x)
    (prior : Backed (F.start.state.world.state.get usdc).storage) :
    SparesKeys BookKey F ∨ Backed (x.state.world.state.get usdc).storage := by
  have version := current_iff ready checked inside recipient frame
  have exit : exitWorld? F.exit = some x.state.world := by rw [ok]; exact exitWorld?_ok x
  have convert := covered_frame scope frame formed apart exit
  by_cases late : v = .v22
  · rw [decide_eq_true late] at convert
    have tag := version.mpr late
    have final := current_exit ready.inputs checked.inRange ready.final checked.codes checked.entered
      checked.start inside tag ok frame.committed
    apply Or.imp_right (fun p => Or.inr (And.intro final p))
    exact convert (prior.elim (packed_of_raw F.start.state.world) And.right)
  rw [decide_eq_false late] at convert
  have raw := prior.resolve_right (fun h => late (version.mp h.1))
  exact (convert raw).imp_right Or.inl

theorem through_balance_block (ready : Ready hist n0 r k e S) (fork : HistoryFork r.fork)
    (listed : UsdcListedApart usdcSeedPres)
    (apart : ∀ root ∈ r.body.executions, ∀ u ∈ root.run.visits, u.frameStart = true →
      u.node.start.context.recipient = usdc →
      ∀ v, UsdcFrame mainnetCodes v u.node.start.context.block.fork u.node → BalanceApart u.node) :
    Backed (r.parent.state.get usdc).storage → Backed (r.post.state.get usdc).storage := by
  refine through_block_writes ready fork listed backed_writes ?_ ?_
  · intro root checked F inside recp
    exact book_writes ready.inputs checked.inRange ready.final checked.codes checked.entered
      checked.start inside recp
  intro root hr checked u hu fresh recp scope formed v frame x ok
  exact backed_frame ready checked ⟨u, hu, fresh, rfl⟩ recp scope formed frame
    (apart root hr u hu fresh recp v frame) ok

theorem balances_at_creation {upgraderCode : UsdcWindow → ByteArray}
    (cfg : hist.cfg = mainnetChainConfig)
    (windows : UsdcWindowPremises hist n0 mainnetCodeOf upgraderCode)
    (time : (hist.runs[proxyTo - n0]'windows.covers.2).block.header.timestamp ≤ 1737649007)
    (initial : UsdcSeedAt hist (proxyFrom - n0))
    (apart : UsdcHashedApart hist mainnetCodes (proxyFrom + 1 - n0) (proxyTo - n0))
    (U : UpgraderWindowFacts hist n0 upgraderCode)
    (listed : UsdcListedApart usdcSeedPres) (sep : OnFrames hist n0 BalanceApart) :
    Covered true ((hist.runs[proxyTo - n0]'windows.covers.2).post.state.get usdc).storage := by
  have forks := mainnetForksInRange cfg windows.numbered windows.covers.2 time
  have I := mainnetAssemblyInputs initial forks apart
  have start := windows.covers.1
  have order : proxyFrom ≤ proxyTo := by decide
  have held : Backed ((hist.runs[proxyTo - n0]'windows.covers.2).post.state.get usdc).storage := by
    refine through_ready (History.mainnet_forksSatisfy hist cfg) windows I U
      (Q := Backed) (fun h => .inl (seed initial listed h).2) ?_ _ windows.covers.2 (by omega) (by omega)
    intro i r found lower upper k e S ready fork
    refine through_balance_block ready fork listed ?_
    exact fun root hr => sep root ⟨i, r, found, by omega, by omega, hr⟩
  exact held.elim (packed_of_raw (stateWorld (hist.runs[proxyTo - n0]'windows.covers.2).post.state)) And.right

end Blanc.V4.Usdc.Books
