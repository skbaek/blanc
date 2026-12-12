import Blanc.Lift.ReturnDataStep
import Blanc.Lift.ReturnDataWord
import Blanc.Composition.Uniswap.V4.Usdc.V22SignatureReply

/-! # The V2.2 signature checker copies the reply before testing it -/

namespace Blanc.V4.Usdc.Authorization.Signature

open Jaune Blanc.Chain Blanc.Lift Blanc.V4.Headline SolcPush
open Blanc.Lift.Usdc.Lib

variable {F x y : Frame.Run.Node} {m : Memory} {out : Bytes}
  {p digest raw ret ptr flag z u v a b : U256} {rest : List U256}

def Recorded (F : Frame.Run.Node) (raw flag : U256) (out : Bytes) : Prop :=
  flag ≠ 0 → 32 ≤ out.length → replyWord out 0 = magic1271 → Approved1271 F raw.toAddress

private theorem copied (m : Memory) (room : flag ≠ 0 → ptr.toNat + 32 < 2 ^ 256)
    (within : (0 : Nat) + out.length.toU256.toNat ≤ out.length)
    (valid : Recorded F raw flag out) :
    Reply F raw flag ptr ((m.write ptr.toNat out.length.toU256.toBytes).write
      (ptr + 32).toNat (out.sliceD 0 out.length.toU256.toNat 0)) := by
  intro yes size magic
  have offset : (ptr + 32).toNat = ptr.toNat + 32 := by
    rw [U256.toNat_add, show (32 : U256).toNat = 32 from rfl, Nat.lowBits_eq_of_lt (room yes)]
  rw [offset, Memory.wordAt_write_disjoint _ _ _ _ (.inr (Nat.le_refl _)),
    Memory.wordAt_write_self] at size
  have bound : 32 ≤ out.length := by omega
  rw [Memory.wordAt_write_sliceD _ _ _ _ _ size within] at magic
  exact valid yes bound (by
    simpa only [replyWord, Nat.mul_zero, List.drop_zero, List.take_append_of_le_length bound] using magic)

private theorem nonempty (hs : SFunc.RunPrefix cert x t_03a8_c2 (some y))
    (hst : x.start.state.stack = a :: b :: flag :: u :: v :: z :: p :: digest :: raw :: ret :: rest)
    (hm : x.start.state.memory.ByteEq m) (free : 128 ≤ (m.wordAt 64).toNat)
    (room : (m.wordAt 64).toNat + 32 < 2 ^ 256) (scratch : m.wordAt 0 = 0)
    (valid : Recorded F raw flag out) :
    WithReply out (AtReturn (Answer F raw.toAddress rest)) x (some y) := by
  have hc : x.start.context = x.start.context := rfl
  have hw : x.start.state.world = x.start.state.world := rfl
  unfold t_03a8_c2 at hs
  step_spine_all
  refine cpsPre_returndatasize_reply hs hc hst hm hw ?_
  intro n hs hc hst hm hw
  step_spine_all
  refine cpsPre_returndatasize_reply hs hc hst hm hw ?_
  intro n hs hc hst hm hw
  step_spine_all
  refine cpsPre_returndatasize_reply hs hc hst hm hw ?_
  intro n hs hc hst hm hw
  step_spine_all
  refine cpsPre_returndatacopy_reply hs hc hst hm hw ?_
  intro n hs hc hst within hm hw
  step_spine_all
  refine cpsPre_jump (show cert.prog[3]? = some t_03ce_c3 from rfl) hs hc hst hm hw ?_
  intro n hs _ stack mem _ _
  refine reply hs.toSpine stack mem ?_ (copied _ (fun _ => room) within valid)
  have off : 32 ≤ (m.wordAt 64 + 32).toNat := by
    rw [U256.toNat_add, show (32 : U256).toNat = 32 from rfl, Nat.lowBits_eq_of_lt room]
    omega
  rw [show (Bytes.toU256 [64]).toNat = 64 from rfl, show Bytes.toU256 [32] = 32 from rfl,
    Memory.wordAt_write_disjoint _ _ _ _ (.inr off),
    Memory.wordAt_write_disjoint _ _ _ _ (.inr (show 32 ≤ (m.wordAt 64).toNat by omega)),
    Memory.wordAt_write_disjoint _ _ _ _ (.inr (show 32 ≤ 64 by decide)), scratch]

def afterCall : SFunc :=
  (.next (.plain (.swap 1)) (.next (.plain .pop) (.next (.plain .pop)
    (.next (.plain .returndatasize) (.next (.plain (.dup 0)) (.next (byte 0)
    (.next (.plain (.dup 1)) (.next (.plain .eq) (.next (tag (3,0xc9)) (.branch t_03a8_c2 t_03c9_c2))))))))))

theorem afterStatic (hs : SFunc.RunSpine cert x afterCall (some y))
    (hst : x.start.state.stack = flag :: a :: b :: u :: v :: z :: p :: digest :: raw :: ret :: rest)
    (hm : x.start.state.memory.ByteEq m) (free : 128 ≤ (m.wordAt 64).toNat)
    (room : (m.wordAt 64).toNat + 32 < 2 ^ 256) (scratch : m.wordAt 0 = 0)
    (empty : flag ≠ 0 → m.wordAt 96 = 0) (valid : Recorded F raw flag x.start.state.machine.returnData) :
    AtReturn (Answer F raw.toAddress rest) x (some y) := by
  have hc : x.start.context = x.start.context := rfl
  have hw : x.start.state.world = x.start.state.world := rfl
  have hs := hs.toPrefix
  unfold afterCall at hs
  apply WithReply.here
  generalize x.start.state.machine.returnData = output at valid ⊢
  step_spine_all
  refine cpsPre_returndatasize_reply hs hc hst hm hw ?_
  intro n hs hc hst hm hw
  step_spine_all
  refine cpsPre_branch hs hc hst hm hw ?_ ?_
  · intro n _ run _ stack mem _
    exact nonempty run stack mem free room scratch valid
  intro n _ hs hc hst hm hw
  unfold t_03c9_c2 at hs
  refine cpsPre_dest hs hc hst hm hw ?_
  intro n hs hc hst hm hw
  refine cpsPre_push hs hc hst hm hw ?_
  intro n hs hc hst hm hw
  refine cpsPre_swap hs hc hst rfl hm hw ?_
  intro n hs hc hst hm hw
  refine cpsPre_pop hs hc hst hm hw ?_
  intro n hs _ stack mem _ _
  refine reply hs.toSpine stack mem scratch ?_
  intro nz size
  change 32 ≤ (m.wordAt 96).toNat at size
  rw [empty nz] at size
  exact (show ¬ 32 ≤ (0 : U256).toNat by decide) size |>.elim

/-- The library requests no output copy at the call itself. The later
RETURNDATACOPY supplies the word checked by the library. -/
theorem staticResult {gas target ii size oi : U256}
    (hs : SFunc.RunSpine cert x (.next (.message .staticcall) afterCall) (some y))
    (legacy : x.start.context.block.rules.stateGas = none)
    (asUsdc : RunsAs usdc x.start.context = true)
    (hst : x.start.state.stack = gas :: target :: ii :: size :: oi :: 0 ::
      a :: b :: u :: v :: z :: p :: digest :: raw :: ret :: rest)
    (hm : x.start.state.memory.ByteEq m)
    (recipient : target.toAddress = raw.toAddress)
    (selector : calldataSelector (m.read ii.toNat size.toNat).1 = selIsValidSignature)
    (free : 128 ≤ (m.wordAt 64).toNat) (room : (m.wordAt 64).toNat + 32 < 2 ^ 256)
    (scratch : m.wordAt 0 = 0) (empty : m.wordAt 96 = 0) :
    LocatedReturn F (Answer F raw.toAddress rest) x (some y) := by
  intro loc
  cases hs with
  | @next _ n _ _ _ hop run next _ tail =>
    have same : n.start.state.memory.ByteEq m := by
      obtain ⟨_, bytes, len, mem⟩ := NextOp.staticcall_run_effects hst run
      change bytes.length ≤ 0 at len
      intro i
      rw [mem, Memory.byteAt_write, ite_eq_right (by omega), Memory.byteAt_extends]
      exact hm _
    change AtReturn (Answer F raw.toAddress rest) n (some y)
    rcases staticCallNode_effects hop next legacy hst with
      ⟨fail, _⟩ | ⟨sp, spawn, kind, static, _, dest, data, _, stack, _, g, meter, sub, trail, result⟩
    · exact afterStatic tail fail same free room scratch (fun _ => empty) (fun yes => (yes rfl).elim)
    refine afterStatic tail stack same free room scratch (fun _ => empty) ?_
    intro _ bound magic
    obtain ⟨c, found, site, child, outcome⟩ :=
      spine_call_record ((loc F rfl).subset (spine_self_mem x)) spawn
    refine ⟨c, found, by rw [site]; exact asUsdc, by rw [child]; exact kind,
      by rw [child]; exact static, by rw [child, dest, recipient], ?_,
      _, g, meter, _, sub, trail, outcome.trans result, bound, magic⟩
    rw [child, data, Memory.read_eq_of_agreeOn (hm.agreeOn _ _)]
    exact selector

end Blanc.V4.Usdc.Authorization.Signature
