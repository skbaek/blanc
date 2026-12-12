import Blanc.Lift.ClaimReturn
import Blanc.Lift.ZeroResult
import Blanc.Composition.Uniswap.V4.Usdc.V22SignatureEncoder

/-! # A nonzero first word from the V2.2 signature library -/

namespace Blanc.V4.Usdc.Authorization.Signature

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.BinaryDispatch Blanc.V4.Headline
open Blanc.Lift.Usdc.Lib
open Blanc.Lift.UniswapV4.PoolManager (HaltOp.run_return_finished Memory.read_eq_of_byteEq')

variable {F x : Frame.Run.Node} {m : Memory} {a : Address}
  {rest : List U256} {e : Option Frame.Run.Node}

def Positive (F : Frame.Run.Node) : Prop :=
  ∃ out st, F.exit = .ok (.finished out st) ∧ 32 ≤ out.length ∧ replyWord out 0 ≠ 0

private theorem firstWord {i n : Nat} (empty : m.wordAt i = 0)
    (bound : 32 ≤ (m.read i n).1.length) : replyWord (m.read i n).1 0 = 0 := by
  simp only [replyWord, Nat.mul_zero, List.drop_zero, List.take_append_of_le_length bound]
  rw [Memory.read_length] at bound
  rw [show n = 32 + (n - 32) by omega, Memory.read_append, Memory.read_wordAt_bytes,
    List.take_append_of_le_length (by rw [U256.length_toBytes]),
    List.take_of_length_le (by rw [U256.length_toBytes]), U256.toU256_toBytes, empty]
  rfl

theorem result (positive : Positive F) (hs : SFunc.RunPrefix cert x t_0102_c13 e)
    (ok : Answer F a rest x) : LocatedClaim F (Accepted F a) x e := by
  obtain ⟨flag, hst, safe, valid⟩ := ok
  by_cases flagZero : flag = 0
  · subst flag
    have hc : x.start.context = x.start.context := rfl
    have hm : x.start.state.memory.ByteEq x.start.state.memory := fun _ => rfl
    have hw : x.start.state.world = x.start.state.world := rfl
    have : SpineStep (fun n e => LocatedClaim F (Accepted F a) n e) :=
      inferInstanceAs (SpineStep (LocatedClaim F (Accepted F a)))
    have : SpineCut (fun n e => LocatedClaim F (Accepted F a) n e) :=
      inferInstanceAs (SpineCut (LocatedClaim F (Accepted F a)))
    unfold t_0102_c13 at hs
    step_spine_all
    refine LocatedClaim.returned hs ?_
    intro data st eq halt
    obtain ⟨out, s, exit, size, nonzero⟩ := positive
    cases eq.symm.trans exit
    have bytes := (HaltOp.run_return_finished hst halt).1
    rw [bytes, Memory.read_eq_of_byteEq' hm] at size nonzero
    exact (nonzero (firstWord (Memory.zeroResult _ safe) size)).elim
  exact fun _ => FinishAhead.of_all (fun _ => valid flagZero) (fun _ _ => trivial)

private def inside : List Bool := [false, true, true, true, true, true, true,
  true, true, true, true, true, true, false]

private theorem internal : entriesNoFinish true cert.prog inside = true := by decide +kernel

theorem invoke {d digest raw ret free : U256}
    (legacy : F.start.context.block.rules.stateGas = none) (asUsdc : RunsAs usdc F.start.context = true)
    (positive : Positive F) (hs : SFunc.RunPrefix cert x (.callNext 6 t_0102_c13) e)
    (hc : x.start.context = F.start.context)
    (hst : x.start.state.stack = d :: 128 :: digest :: raw :: ret :: rest)
    (hm : x.start.state.memory.ByteEq m) (base : Buffer free m)
    (low : 128 ≤ free.toNat) (high : free.toNat ≤ 2 ^ 65)
    (size : (m.wordAt 128).toNat ≤ 2 ^ 64) :
    LocatedClaim F (Accepted F raw.toAddress) x e := by
  refine LocatedClaim.resume internal rfl hs hc hst hm ?_
  intro g inner y got run context stack memory loc cont
  rcases checked legacy asUsdc got run context stack memory base low high size loc y rfl with ok | ans
  · exact fun _ => FinishAhead.of_all (fun _ => ok) (fun _ _ => trivial)
  exact result positive cont ans

end Blanc.V4.Usdc.Authorization.Signature
