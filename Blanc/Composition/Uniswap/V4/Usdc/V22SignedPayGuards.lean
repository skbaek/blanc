import Blanc.Composition.Uniswap.V4.Usdc.V22SignedPayTime
import Blanc.Composition.Uniswap.V4.Usdc.V2PermitFrame

/-! # The two balance-word checks before a V2.2 authorized payment

Each blacklist lookup uses scratch words zero and one. The caller supplies
the invariant for either a decoded signature or the initial free pointer.
-/

namespace Blanc.V4.Usdc.Authorization.SignedPay22

open Jaune Blanc.Chain Blanc.Lift Blanc.V4.Headline SolcPush
open Blanc.Lift.Usdc.Impl Signature

variable {F x y : Frame.Run.Node} {m : Memory} {a b : U256} {st : List U256}
  {Q : Prop} {P : Memory → Prop}

private theorem flag {g : SFunc} {d : U256} (got : cert.prog[83]? = some g)
    (hs : SFunc.RunSpine cert x g (some y)) (hst : x.start.state.stack = a :: d :: st)
    (hm : x.start.state.memory.ByteEq m) :
    AtReturn (fun z => (∃ v, z.start.state.stack = v :: st) ∧
      ∃ u v : U256, z.start.state.memory.ByteEq ((m.write 0 u.toBytes).write 32 v.toBytes))
      x (some y) := by
  cases Option.some.inj (got.symm.trans (show cert.prog[83]? = some t_3f6a_c83 from rfl))
  have hc : x.start.context = x.start.context := rfl
  have hw : x.start.state.world = x.start.state.world := rfl
  unfold t_3f6a_c83 at hs
  step_spine_all
  refine cpsStep_ret hs hc hst hm hw ?_
  intro z ended _ stack mem _ node eq
  cases Option.some.inj (ended.symm.trans eq)
  exact ⟨⟨_, stack⟩, _, _, mem⟩

private def test (i : Fin 16) (back next : UInt8 × UInt8) (bad tail : SFunc) : SFunc :=
  .dest <| .next (.plain (.dup i)) <| .next (tag back) <| .next (.plain (.dup 1)) <|
    .next (tag (0x3f, 0x6a)) <| .callNext 83 <| .dest <| .next (.plain .iszero) <|
    .next (tag next) <| .branch bad tail

private theorem pass {i : Fin 16} {back next : UInt8 × UInt8} {bad tail : SFunc}
    (reject : noRet (List.replicate cert.prog.length false) bad = true)
    (hs : SFunc.RunSpine cert x (test i back next bad tail) (some y))
    (hc : x.start.context = F.start.context) (hst : x.start.state.stack = st)
    (read : st[i.val]? = some a) (hm : x.start.state.memory.ByteEq m) (ok : P m)
    (keep : ∀ n u v, P n → P ((n.write 0 (U256.toBytes u)).write 32 (U256.toBytes v)))
    (k : ∀ (z : Frame.Run.Node) (n : Memory), SFunc.RunSpine cert z tail (some y) →
      z.start.context = F.start.context → z.start.state.stack = a :: st →
      z.start.state.memory.ByteEq n → P n → LocatedReturn F (fun _ => Q) z (some y)) :
    LocatedReturn F (fun _ => Q) x (some y) := by
  have hw : x.start.state.world = x.start.state.world := rfl
  unfold test at hs
  step_spine_all
  refine cpsStep_dup hs hc hst read hm hw ?_
  intro z hs hc hst hm hw
  step_spine_all
  refine LocatedReturn.callMemory hs hc hst hm hw ?_
  intro g inner n got run _ stack mem _ _ hs hc
  obtain ⟨⟨v, hst⟩, u, w, hm⟩ := flag got run stack mem n rfl
  have hw : n.start.state.world = n.start.state.world := rfl
  step_spine_all
  refine cpsStep_branch hs hc hst hm hw ?_ ?_
  · intro _ _ run _ _ _ _
    exact (run.noRet_some_false noReturnTable reject).elim
  intro z _ hs hc hst hm _
  exact k z _ hs hc hst hm (keep _ u w ok)

/-- The pause test and two calls of entry 83 leave the checked accounts on top. -/
def guards (i : Fin 16) (t : Grant.Checks) (one two : UInt8 × UInt8) (tail : SFunc) : SFunc :=
  .dest <| .next (byte 1) <| .next (.plain .sload) <| .next Guards.shift <|
    .next (.plain (.swap 0)) <| .next (.plain .div) <| .next (byte 255) <| .next (.plain .and) <|
    .next (.plain .iszero) <| .next (tag t.active) <| .branch t.paused <|
    test i one t.unlocked t.first (test i two t.ready t.second tail)

theorem guarded {i : Fin 16} {t : Grant.Checks} {one two : UInt8 × UInt8} {tail : SFunc}
    (hs : SFunc.RunSpine cert x (guards i t one two tail) (some y))
    (paused : noRet (List.replicate cert.prog.length false) t.paused = true)
    (first : noRet (List.replicate cert.prog.length false) t.first = true)
    (second : noRet (List.replicate cert.prog.length false) t.second = true)
    (hc : x.start.context = F.start.context) (hst : x.start.state.stack = st)
    (owner : st[i.val]? = some a) (recipient : (a :: st)[i.val]? = some b)
    (hm : x.start.state.memory.ByteEq m) (ok : P m)
    (keep : ∀ n u v, P n → P ((n.write 0 (U256.toBytes u)).write 32 (U256.toBytes v)))
    (k : ∀ (z : Frame.Run.Node) (n : Memory), SFunc.RunSpine cert z tail (some y) →
      z.start.context = F.start.context → z.start.state.stack = b :: a :: st →
      z.start.state.memory.ByteEq n → P n → LocatedReturn F (fun _ => Q) z (some y)) :
    LocatedReturn F (fun _ => Q) x (some y) := by
  have hw : x.start.state.world = x.start.state.world := rfl
  unfold guards Guards.shift at hs
  step_spine_all
  refine cpsStep_branch hs hc hst hm hw ?_ ?_
  · intro _ _ run _ _ _ _
    exact (run.noRet_some_false noReturnTable paused).elim
  intro z _ hs hc hst hm _
  refine pass first hs hc hst owner hm ok keep ?_
  intro n m hs hc hst hm ok
  exact pass second hs hc hst recipient hm ok keep k

end Blanc.V4.Usdc.Authorization.SignedPay22
