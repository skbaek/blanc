import Blanc.Composition.Uniswap.V4.Proof.RulesAtRoot
import Blanc.Composition.Uniswap.V4.Usdc.ProxyWithin
import Blanc.Composition.Uniswap.V4.Usdc.TraceCalls
import Blanc.Composition.Uniswap.V4.Usdc.TraceEvery
import Blanc.Composition.Uniswap.V4.Usdc.TraceSpine

/-! # The USDC rules for one recorded execution

A top-level call can itself start the token use. Code at the proxy account
rules out creation there. When the top-level call fails, no changes inside
it are part of the committed account history.
-/

namespace Blanc.V4.Usdc.Trace

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.Chain.PlaceCarry Blanc.Lift
open Blanc.V4.Headline Blanc.V4.Proof

variable {hist : History} {run items : List Item} {r : Address} {root : TopLevel.Execution}
    {F : Frame.Run.Node} {use : Option Call}

theorem During.both (h : During hist run (rootNode root) use F)
    (silent : NoAdmin (rootNode root)) (apart : UsdcSlotsApart hist run r)
    (recent : root.running.context.block.fork ∈ managerForks) :
    ∀ c body post, Item.call c body post ∈ everywhere (did F.run) →
      TransferTakesAtMost usdcBook c body post ∧ BalanceAnsweredTruly usdcBook c :=
  h.calls silent apart recent (fun c _ => ProxyWithin.doneAt c)
    (fun c site => ProxyWithin.ranAt c site.frm (fun _ => site.wired) site.track apart)

structure Current (hist : History) (run : List Item) (root : TopLevel.Execution) : Prop where
  fresh : root.running.Entered
  proxy : RootCodeAt root usdc PlacePoints.proxyCode
  impl : root.running.state.world.state.getCode usdcImpl = mainnetCodes.v22
  checker : root.running.state.world.state.getCode usdcSignatureChecker = mainnetCodes.lib
  target : root.frame.message.kind = .call →
    root.frame.message.target = some root.frame.message.context.recipient
  start : Ready (wordsOf usdc root.frame.checkpoint.world)
  track : succeeded root.settled = true → Tracks hist run (rootNode root)

theorem Current.coded (h : Current hist run root) :
    (root.frame.checkpoint.world.state.get usdc).code.size ≠ 0 := by
  change (root.frame.checkpoint.world.state.getCode usdc).size ≠ 0
  rw [h.proxy.checkpoint]
  exact ProxyCarry.code_size_ne

theorem Current.entry (h : Current hist run root) :
    wordsOf usdc root.running.state.world = wordsOf usdc root.frame.checkpoint.world :=
  words_eq_of_storage ((enterWith_keeps_account usdc root.frame root.frame.checkpoint
    (protected_of_code h.coded) h.proxy.depositOther).1 root.running root.entered).storage

theorem Current.routed (h : Current hist run root) : Routed (rootNode root) :=
  ⟨h.fresh, h.proxy.noStateGas, ⟨h.proxy.entry, h.impl, h.checker⟩,
    fun who => .inl (h.proxy.executes who)⟩

theorem Current.enters (h : Current hist run root) (who : root.running.context.recipient = usdc) :
    entersToken usdc (ownCall root).made.call = true := by
  rw [(Frame.enterWith_run root.entered).2.1] at who
  have kind := h.proxy.depositOther.resolve_right (fun other => other who)
  simp only [entersToken, ownCall, topCall, kind, h.target kind, who, Option.isNone_none, Bool.true_or,
    and_self, decide_true]

def rootUse (root : TopLevel.Execution) : Option Call :=
  let made := (ownCall root).made.call
  if entersToken usdc made then some made else none

theorem Current.during (h : Current hist run root) (ok : succeeded root.settled = true) :
    During hist run (rootNode root) (rootUse root) (rootNode root) := by
  have finished := Frame.raw_commits_of_settlementCommits
    ((succeeded_bind_settle root.frame root.outcome).symm.trans ok)
  refine ⟨⟨h.routed, visitIn_self _, finished, h.track ok⟩, ?_, ?_⟩
  · change Ready (wordsOf usdc root.running.state.world)
    rw [h.entry]
    exact h.start
  · intro who _ _
    have ctx := (Frame.enterWith_run root.entered).2.1
    exact ⟨(ownCall root).made.call,
      ⟨congrArg CallContext.caller ctx, congrArg CallContext.calldata ctx, rfl⟩,
      h.enters who, ite_eq_left (h.enters who)⟩

theorem Current.rules (h : Current hist run root) (entry : FrameEntryFacts (rootNode root))
    (silent : NoAdmin (rootNode root)) (apart : UsdcSlotsApart hist run r)
    (recent : root.running.context.block.fork ∈ managerForks) :
    RulesOver usdcBook root.running.state.world [executionDid root] (settledWorld root) :=
  RulesOver.of_executionDid root reads_proxy h.coded h.proxy.depositOther
    (fun ok => (movements entry silent apart).movesFrom reads_proxy _ (h.during ok))
    (fun ok => (h.during ok).both silent apart recent)

end Blanc.V4.Usdc.Trace
