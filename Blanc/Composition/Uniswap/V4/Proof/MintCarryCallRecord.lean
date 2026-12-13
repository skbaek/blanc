import Blanc.Composition.Uniswap.V4.Proof.MintCarryCallGuard
import Blanc.Composition.Uniswap.V4.Proof.HistoricalMintWalk
import Blanc.Composition.Uniswap.V4.Proof.HistoricalBurnAmount

/-! # The record at every manager liquidity call

Use the record in the call's own world. A mint either names the position just written or
finds an already filed different key. A burn uses the exact debit, even after clearing the
token. These are the two branches needed when the mint carry crosses a manager call.
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.Lift Blanc.V4 Blanc.V4.Headline
open Blanc.Lift.UniswapV4.PositionManager
open Blanc.Lift.UniswapV4.PositionManager.HandlerEntry (HandlerSpec)
open Blanc.Lift.UniswapV4.PositionManager.ActionBodies
  (body0b body0d body0e body11 body12 body13 body14 body15 body16)
open HistoricalMint

/-- The history supplies the manager's installed code at the read and excludes precompiles. -/
theorem burnRecordSpec {F : Frame.Run.Node} (frame : PosmFrame F)
    (installed : ∀ g ∈ Frame.Run.spine F.run, g.start.state.world.state.getCode manager = managerCode)
    (ordinary : ¬ F.start.context.block.rules.isPrecompile manager) :
    HandlerSpec F (fun _ => True) (RecordCall F) t_41c1_c272 5 := by
  have recipient : F.start.context.recipient = Posm.addr := beq_iff_eq.mp frame.runsAs
  intro nd ek M args ret rest len bound fmp hs hc hst hm k
  match args, len, bound, hst with
  | [x0, x1, x2, x3, x4], _, bound, hst =>
    refine HandlerBurn.burnFrontOrdered (R := fun w t v => v.toNat = Lp.liquidity w t)
      (burnRead_exact frame.noStateGas RecordCall.safe recipient installed ordinary)
      frame.noStateGas (fun _ _ _ => trivial) RecordCall.safe hs hc hst hm rfl ?_ fmp
    intro g mid p1 tl o info liq tu M' guard _ pos amount hs hc hst hm f clearedM
    refine HandlerBurnCall.burnLiquidityExact frame.noStateGas ?_ pos bound f hs hc hst hm rfl ?_
    · intro x s loc pre spawn _ _ target _ bytes _ _ _ _ made message
      have caller := posm_spawn_caller frame (loc.subset pre.mem) spawn target
      have delta := burnLiquidityAsked recipient loc pre
        (installed g (loc.subset (spine_self_mem g))) amount bytes
      refine Or.inr ?_
      unfold SubscribeWalk.word at bytes
      rw [recipient] at bytes
      have named : positionNamed made = Lp.position (nodeWorldN g) x0 :=
        positionNamed_posmCall ((congrArg (fun m : Message => m.context.calldata) message).trans bytes)
          ((congrArg (fun m : Message => m.context.caller) message).trans caller)
      rw [named]
      exact delta
    · intro nx a0 a1 a2 a3 a4 a5 a6 b M'' hs hc hst hm f' bridged
      exact HandlerBurnNotify.burnNotify frame.noStateGas (fun _ _ => trivial)
        (fun _ _ _ head => RecordCall.of_head (by rw [head]; decide)) guard f' ⟨_, clearedM, bridged⟩
        hs hc hst hm k

/-- Reading the called position needs no assumption about which key occupied the id prefix. -/
theorem mintRecordCall {F x : Frame.Run.Node} {s : Spawn} (frame : PosmFrame F)
    (mem : x ∈ Frame.Run.spine F.run) (spawn : nodeSpawn x = some s)
    (facts : ∀ P : Pos, P.owner = Posm.addr → NamesPosition s P → MintCallFacts F x P) :
    RecordCall F x s := by
  intro t target _ salt made message
  have caller := posm_spawn_caller frame mem spawn target
  have owner : (positionNamed made).owner = Posm.addr :=
    (congrArg (fun m : Message => m.context.caller) message).trans caller
  have named : (positionNamed made).salt = t := by
    change Nat.toU256 (calldataWord made.message.context.calldata 8) = _
    rw [message, salt, toU256_toNat]
  have names : NamesPosition s (positionNamed made) := by
    refine ⟨?_, ?_, ?_, ?_, by rw [named]; exact salt⟩ <;> rw [← message] <;> rfl
  have current := facts _ owner names
  rw [← named]
  refine Or.inl ⟨current.owner, current.seen, ?_⟩
  by_cases other : FiledOther (positionNamed made) (nodeWorldN x)
  · exact Or.inr other
  apply Or.inl
  refine (current.exactAt (.inr ?_)).position
  unfold FiledOther at other
  exact or_iff_not_imp_left.mpr fun nz => Classical.byContradiction fun diff => other ⟨nz, diff⟩

/-- Record or full debit for arbitrary action lists in either request entry. -/
theorem callRecord {F : Frame.Run.Node}
    (entry : entrySelector F = selModifyLiquiditiesWithoutUnlock ∨ entrySelector F = selCallbackEntry)
    (frame : PosmFrame F) (sized : FrameSized F)
    (coded : (F.start.state.world.state.get Posm.addr).code.size ≠ 0)
    (apart : PosmPreApart (ownHashes F))
    (installed : ∀ g ∈ Frame.Run.spine F.run, g.start.state.world.state.getCode manager = managerCode)
    (ordinary : ¬ F.start.context.block.rules.isPrecompile manager)
    (t : U256) : CallRecordAt F t := by
  intro finished x mem s spawn
  have mint := mintRecordSpec (C := RecordCall F) frame coded apart finished
    (fun _ _ hx sp => mintRecordCall frame hx sp)
  have specs := ShellLoop.allSpecs
    (CallGuard.increaseSpec frame coded)
    (CallGuard.decreaseSpec frame coded)
    mint (burnRecordSpec frame installed ordinary)
    (CallGuard.deltasSpec frame coded)
    (mintDeltasRecordSpec frame.noStateGas RecordCall.safe mint)
    ⟨body0b frame.noStateGas RecordCall.safe, body0d frame.noStateGas RecordCall.safe,
      body0e frame.noStateGas RecordCall.safe, body11 frame.noStateGas RecordCall.safe,
      body12 frame.noStateGas RecordCall.safe, body13 frame.noStateGas RecordCall.safe,
      body14 frame.noStateGas RecordCall.safe, body15 frame.noStateGas RecordCall.safe,
      body16 frame.noStateGas RecordCall.safe⟩
  exact (requestWalk specs entry frame sized x mem).2 s spawn t

end Blanc.V4.Proof
