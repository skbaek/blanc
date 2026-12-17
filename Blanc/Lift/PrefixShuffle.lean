import Blanc.Lift.ShuffleInputs
import Blanc.Lift.SpinePrefixStep

/-! Stack shuffles with an unknown input in a prefix walk. -/

namespace Blanc.Lift

open Jaune Blanc.Chain

/-- The source word of DUP need not be known in advance. A successful step
supplies the word, while a cut needs no assumption about the stack length. -/
theorem cpsPre_dupInput {R : Frame.Run.Node → Option Frame.Run.Node → Prop} [LoglessStep R] [SpineCut R]
    {cert : Cert} {nd : Frame.Run.Node} {endN : Option Frame.Run.Node} {f : SFunc}
    {ctx : CallContext} {i : Fin 16} {st : List U256} {mem : Memory} {w : World}
    (hs : SFunc.RunPrefix cert nd (.next (.plain (.dup i)) f) endN)
    (hc : nd.start.context = ctx) (hst : nd.start.state.stack = st)
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = w)
    (k : ∀ nx v, SFunc.RunPrefix cert nx f endN → nx.start.context = ctx →
      nx.start.state.stack = v :: st → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = w → R nx endN) : R nd endN := by
  cases get : st[i.val]? with
  | some v => exact cpsPre_dup hs hc hst get hm hw (fun nx => k nx v)
  | none =>
    cases hs with
    | cut hop last => exact SpineCut.cut hop rfl (by intro h; cases h) last
    | next _ run _ _ _ =>
      obtain ⟨value, valid⟩ := step_dup_input run
      rw [hst, get] at valid
      cases valid

end Blanc.Lift
