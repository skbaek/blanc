import Blanc.Chain.DelegateOperand
import Blanc.Chain.NodeKindFacts
import Blanc.Chain.SpawnFinished
import Blanc.Chain.SpineCallRecord
import Jaune.FrameRun.Entered

/-! # A successful direct delegation ran the target's code -/

namespace Blanc.Chain.CallView

open Jaune

private theorem ran {f : Frame} {t : Address} (addr : f.message.codeAddress = some t)
    (ordinary : ¬ f.message.context.block.rules.isPrecompile t) :
    ∀ res, enter f ≠ .done (.ok res) := by
  intro res
  unfold enter enterWith
  simp only [addr, decide_eq_false ordinary, Bool.and_false]
  split <;> intro h <;> cases h

private theorem returned {F : Frame.Run.Node} {i : Nat} (c : RanAt F i)
    (kind : c.f.message.kind = .call)
    {out g meter w sub trail} (ok : c.made.result = .ok (.success out g meter w sub trail))
    (fin : Frame.rawFinished c.childNode.exit = true) :
    ∃ s, c.childNode.exit = .ok (.finished out s) := by
  obtain ⟨bytes, st, eq⟩ := rawFinished_form fin
  change (c.childNode.exit >>= settle c.f) = _ at ok
  rw [eq] at ok
  change settle c.f (.finished bytes st) = _ at ok
  simp only [settle, kind, Frame.Result.ofSuccess] at ok
  cases ok
  exact ⟨st, eq⟩

/-- Recover the actual execution from a successful delegated call and
its direct target. The entry context keeps the site's recipient and block. -/
theorem delegateRun {F x : Frame.Run.Node} {sp : Spawn} {p : Pending}
    {gas : U256} {t : Address} {rest : List U256} {code : ByteArray}
    (entered : F.start.Entered) (finished : Frame.rawFinished F.exit = true)
    (mem : x ∈ Frame.Run.spine F.run) (op : x.start.getOp = some (.next (.message .delegatecall)))
    (spawn : nodeSpawn x = some sp)
    (message : MessageOp.step x.start.context x.start.state .delegatecall = .spawn sp.child p)
    (rules : x.start.context.block.rules.stateGas = none)
    (stack : x.start.state.stack = gas :: t.toU256 :: rest)
    (source : x.start.state.world.state.getCode t = code) (direct : ¬ isValidDelegation code)
    (ordinary : ¬ x.start.context.block.rules.isPrecompile t)
    {out g meter w sub trail} (ok : sp.result = .ok (.success out g meter w sub trail)) :
    ∃ (i : Nat) (c : RanAt F i), c.childNode.start.Entered ∧
      c.childNode.start.context = sp.child.message.context ∧
      c.childNode.start.context.recipient = x.start.context.recipient ∧
      c.childNode.start.context.block = x.start.context.block ∧
      c.childNode.start.context.code = code ∧
      ∃ s, c.childNode.exit = .ok (.finished out s) := by
  obtain ⟨kind, _, block⟩ := delegatecall_spawn_fields rules message
  have addr := delegatecall_spawn_codeAddress rules stack source direct message
  obtain ⟨i, c, site, child, result, _, fin⟩ :=
    spawn_ranAt mem spawn finished (ran addr (by rw [block]; exact ordinary))
      ⟨_, _, _, _, _, _, ok⟩
  obtain ⟨d, found, same, _⟩ := spine_call_record mem spawn
  have bound := Frame.Run.calls_site_gasMeasure_lt F.run entered found
  rw [same, ← site] at bound
  have fresh := step_spawn_enter_entered c.stepped c.entered bound
  have context : c.childNode.start.context = sp.child.message.context :=
    (Frame.enterWith_run (f := c.f) (start := c.f.startState) c.entered).2.1.trans
      (congrArg (fun f : Frame => f.message.context) child)
  have route := delegate_spawn_route c.stepped (show c.node.start.context.block.rules.stateGas = none
    by rw [site]; exact rules) (.inl (show c.node.start.getOp = _ by rw [site]; exact op))
  refine ⟨i, c, fresh, context, ?_, ?_, ?_, returned c (by rw [child]; exact kind)
    (result.trans ok) fin⟩
  · rw [context]
    exact delegatecall_spawn_recipient rules message
  · rw [context, block]
  rw [context, ← child, route.2 t (by rw [child]; exact addr)]
  change c.node.start.state.world.state.getCode t = code
  rw [site, source]

end Blanc.Chain.CallView
