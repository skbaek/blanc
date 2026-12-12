import Blanc.Composition.Uniswap.V4.Usdc.V22SignedPayGuards
import Blanc.Composition.Uniswap.V4.Usdc.V22SignedPayPack
import Blanc.Composition.Uniswap.V4.Usdc.V2GrantFrame
import Blanc.Lift.AllocatedMemory

/-! # Both V2.2 payment formats forward the signed source account -/

namespace Blanc.V4.Usdc.Authorization.SignedPay22

open Jaune Blanc.Chain Blanc.Lift Blanc.V4.Headline SolcPush
open Blanc.Lift.Usdc.Impl Signature Permit22

variable {F x y : Frame.Run.Node} {fork : Fork} {m : Memory}
  {sig ptr s r v nonce expiry start value recipient raw : U256} {rest : List U256}
  {t : Grant.Route} {one two : UInt8 × UInt8}

def fixedCall (t : Grant.Route) : SFunc :=
  .dest <| .next (tag (0x39, 0xe4)) <|
    .next (.plain (.dup 11)) <| .next (.plain (.dup 11)) <| .next (.plain (.dup 11)) <|
    .next (.plain (.dup 11)) <| .next (.plain (.dup 11)) <| .next (.plain (.dup 11)) <|
    .next (.plain (.dup 11)) <| .next (.plain (.dup 11)) <| .next (.plain (.dup 11)) <|
    .next (tag t.dest) <| .callNext t.target t_39e4_c15

def bytesCall (t : Grant.Route) : SFunc :=
  .dest <| .next (tag (0x2d, 0x6f)) <|
    .next (.plain (.dup 9)) <| .next (.plain (.dup 9)) <| .next (.plain (.dup 9)) <|
    .next (.plain (.dup 9)) <| .next (.plain (.dup 9)) <| .next (.plain (.dup 9)) <|
    .next (.plain (.dup 9)) <| .next (tag t.dest) <| .callNext t.target t_2d6f_c43

structure Rejects (t : Grant.Route) : Prop where
  paused : noRet (List.replicate cert.prog.length false) t.checks.paused = true
  first : noRet (List.replicate cert.prog.length false) t.checks.first = true
  second : noRet (List.replicate cert.prog.length false) t.checks.second = true

theorem fixed {dest : UInt8 × UInt8} {i : Nat} (target : PaymentBody i)
    (scope : fork.ruleSet.stateGas = none) (frame : UsdcFrame mainnetCodes .v22 fork F)
    (guard : Guard F .v22 .pay) (reject : Rejects t)
    (entry : cert.prog[t.target]? = some (pack dest i))
    (hs : SFunc.RunSpine cert x (guards 8 t.checks one two (fixedCall t)) (some y))
    (hc : x.start.context = F.start.context)
    (hst : x.start.state.stack = s :: r :: v :: nonce :: expiry :: start :: value :: recipient :: raw :: rest)
    (hm : x.start.state.memory.ByteEq m) (base : m.wordAt 64 = 128) :
    LocatedReturn F (fun _ => Accepted F raw.toAddress ∧ TransferSite F raw.toAddress) x (some y) := by
  refine guarded (a := raw) (b := recipient) (P := fun n => n.wordAt 64 = 128)
    hs reject.paused reject.first reject.second hc hst rfl rfl hm base ?_ ?_
  · intro n u w h
    exact (scratch_wordAt n u w).trans h
  intro z n hs hc hst hm base
  have hw : z.start.state.world = z.start.state.world := rfl
  unfold fixedCall tag at hs
  step_spine_all
  refine LocatedReturn.callMemory hs hc hst hm hw ?_
  intro g inner mid got run ctx stack mem _ loc _ _
  cases Option.some.inj (got.symm.trans entry)
  have ok := packed target scope frame guard run ctx stack mem base loc mid rfl
  exact fun _ _ _ => ok

theorem dynamic (target : PaymentBody t.target)
    (scope : fork.ruleSet.stateGas = none) (frame : UsdcFrame mainnetCodes .v22 fork F)
    (guard : Guard F .v22 .pay) (reject : Rejects t)
    (hs : SFunc.RunSpine cert x (guards 6 t.checks one two (bytesCall t)) (some y))
    (hc : x.start.context = F.start.context)
    (hst : x.start.state.stack = sig :: nonce :: expiry :: start :: value :: recipient :: raw :: rest)
    (hm : x.start.state.memory.ByteEq m) (ok : Saved sig ptr m) (room : ptr.toNat ≤ 2 ^ 65) :
    LocatedReturn F (fun _ => Accepted F raw.toAddress ∧ TransferSite F raw.toAddress) x (some y) := by
  refine guarded (a := raw) (b := recipient) (P := Saved sig ptr)
    hs reject.paused reject.first reject.second hc hst rfl rfl hm ok ?_ ?_
  · intro n u w h
    exact (h.scratch u (by decide)).scratch w (by decide)
  intro z n hs hc hst hm saved
  have hw : z.start.state.world = z.start.state.world := rfl
  unfold bytesCall tag at hs
  step_spine_all
  refine LocatedReturn.callMemory hs hc hst hm hw ?_
  intro g inner mid got run ctx stack mem _ loc _ _
  have result := verified target scope frame guard got run ctx stack mem saved room loc mid rfl
  exact fun _ _ _ => result

end Blanc.V4.Usdc.Authorization.SignedPay22
