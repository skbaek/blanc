import Blanc.Lift.SpinePrefixStep

/-! # Exponentiation in a prefix walk -/

namespace Blanc.Lift

open Jaune Blanc.Chain

/-- Pass EXP, whose gas cost depends on its exponent, with a step-and-cut continuation. -/
theorem cpsPre_exp {R : Frame.Run.Node → Option Frame.Run.Node → Prop} [LoglessStep R] [SpineCut R]
    {cert : Cert} {nd : Frame.Run.Node} {endN : Option Frame.Run.Node}
    {f : SFunc} {ctx : CallContext}
    {x y : U256} {rest : List U256} {mem : Memory} {w : World}
    (hs : SFunc.RunPrefix cert nd (.next (.plain .exp) f) endN)
    (hc : nd.start.context = ctx) (hst : nd.start.state.stack = x :: y :: rest)
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = w)
    (k : ∀ nx, SFunc.RunPrefix cert nx f endN → nx.start.context = ctx →
      nx.start.state.stack = U256.exp x y :: rest → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = w → R nx endN) :
    R nd endN := by
  cases hs with
  | cut hop last => exact SpineCut.cut hop rfl (by intro h; cases h) last
  | next hop run next _ tail =>
    refine LoglessStep.step hop rfl (by intro h; cases h) (by intro _ h; cases h) next ?_
    obtain ⟨_, ⟨base, exponent⟩, rest', stack, memory, world, out⟩ := step_word_ok rfl run
    change nd.start.state.stack = base :: exponent :: rest' at stack
    rw [hst] at stack
    obtain ⟨rfl, fields⟩ := List.cons.inj stack
    obtain ⟨rfl, rfl⟩ := List.cons.inj fields
    exact k _ tail ((parentNext_context next).1.trans hc) out (memory ▸ hm)
      (world.trans hw)

end Blanc.Lift
