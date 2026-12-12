import Blanc.Lift.LocatedReturn
import Blanc.Lift.SolcRecovery
import Blanc.Lift.Usdc.Lib.Cert
import Blanc.Composition.Uniswap.V4.Usdc.V2Recovery
import Blanc.Composition.Uniswap.V4.Usdc.V2Dispatch

/-! # The returning path of ECRecover in the V2 family

A failure flag and a zero signer both lead to rejection. The word
returned to the caller therefore names a recorded signer. -/

namespace Blanc.V4.Usdc.Authorization.Recover

open Jaune Blanc.Chain Blanc.Lift Blanc.V4.Headline SolcPush SolcRecovery
open Blanc.Lift.Usdc.ImplV2 (t_50f7_c6 t_51ad_c6)

structure Tags where
  success : UInt8 × UInt8
  nonzero : UInt8 × UInt8
  invalid : SFunc
  directReturn : Bool

def minus32 : NextOp := .push (List.replicate 31 255 ++ [224]) (by decide)

def read (t : Tags) : SFunc :=
  (.dest (.next (.plain .pop) (.next (.plain .pop) (.next (byte 64) (.next (.plain .mload)
    (.next minus32 (.next (.plain .add) (.next (.plain .mload)
    (.next (.plain (.swap 1)) (.next (.plain .pop) (.next (.plain .pop)
    (.next addressMask (.next (.plain (.dup 1)) (.next (.plain .and)
    (.next (tag t.nonzero) (.branch t.invalid
      (if t.directReturn then Blanc.Lift.Usdc.Lib.t_061f_c5 else t_51ad_c6)))))))))))))))))

def afterCall (t : Tags) : SFunc :=
  (.next (.plain .iszero) (.next (.plain (.dup 0))
    (.next (.plain .iszero) (.next (tag t.success) (.branch t_50f7_c6 (read t))))))

def invoke (t : Tags) : SFunc := .next (.message .staticcall) (afterCall t)

def Signer (F : Frame.Run.Node) (rest : List U256) (y : Frame.Run.Node) : Prop :=
  ∃ a : Address, y.start.state.stack = a.toU256 :: rest ∧ RecoveredTo F a

/-- The caller can still allocate its return word above the pointer. -/
def ReadySigner (F : Frame.Run.Node) (rest : List U256) (y : Frame.Run.Node) : Prop :=
  Signer F rest y ∧ 96 ≤ (y.start.state.memory.wordAt 64).toNat

variable {F x mid : Frame.Run.Node} {c : Cert} {t : Tags} {mask : List Bool}
  {p z a b u d ret last : U256} {rest : List U256}

private theorem beforeInput (p : U256) :
    Bytes.toU256 (List.replicate 31 255 ++ [224]) + (32 + p) = p := by
  rw [← WordBits.U256.add_assoc, show Bytes.toU256 (List.replicate 31 255 ++ [224]) + 32 = 0 from rfl,
    U256.add_comm, U256.add_zero]

private theorem readSigner (room : Room p) (checked : entriesNoRet c.prog mask = true)
    (reject : noRet mask t.invalid = true)
    (hs : SFunc.RunSpine c x (read t) (some mid))
    (hst : x.start.state.stack = 0 :: last :: 1 :: 0 :: z :: a :: b :: u :: d :: ret :: rest)
    (base : x.start.state.memory.wordAt 64 = 32 + p)
    (reply : x.start.state.memory.wordAt p.toNat = 0 ∨
      ∃ r, x.start.state.memory.wordAt p.toNat = r.toU256 ∧ RecoveredTo F r) :
    LocatedReturn F (ReadySigner F rest) x (some mid) := by
  have : SpineStep (fun n e => LocatedReturn F (ReadySigner F rest) n e) :=
    inferInstanceAs (SpineStep (LocatedReturn F (ReadySigner F rest)))
  have hc : x.start.context = x.start.context := rfl
  have hm : x.start.state.memory.ByteEq x.start.state.memory := fun _ => rfl
  have hw : x.start.state.world = x.start.state.world := rfl
  unfold read minus32 at hs
  step_spine_all
  rw [show (Bytes.toU256 [64]).toNat = 64 from rfl, base, beforeInput] at hst
  refine cpsStep_branch hs hc hst hm hw (fun _ _ run _ _ _ _ =>
    (run.noRet_some_false checked reject).elim) ?_
  intro y nz hs hc hst hm hw
  rcases reply with zero | ⟨signer, word, witness⟩
  · rw [zero] at nz
    exact (nz rfl).elim
  split at hs
  all_goals
    step_spine_all
    refine cpsStep_ret hs hc hst hm hw ?_
    intro r ended _ stack memory _ _ node eq
    cases Option.some.inj (ended.symm.trans eq)
    rw [word] at stack
    refine ⟨⟨signer, stack, witness⟩, ?_⟩
    obtain ⟨low, high⟩ := room
    rw [Memory.wordAt_eq_of_agreeOn (memory.agreeOn _ _), base, U256.toNat_add,
      show (32 : U256).toNat = 32 from rfl, Nat.lowBits_eq_of_lt (by omega)]
    omega

private theorem checkStatus {flag : U256} (room : Room p)
    (checked : entriesNoRet c.prog mask = true) (reject : noRet mask t.invalid = true)
    (hs : SFunc.RunSpine c x (afterCall t) (some mid))
    (hst : x.start.state.stack = flag :: last :: 1 :: 0 :: z :: a :: b :: u :: d :: ret :: rest)
    (ok : flag ≠ 0 → x.start.state.memory.wordAt 64 = 32 + p ∧
      (x.start.state.memory.wordAt p.toNat = 0 ∨
        ∃ r, x.start.state.memory.wordAt p.toNat = r.toU256 ∧ RecoveredTo F r)) :
    LocatedReturn F (ReadySigner F rest) x (some mid) := by
  have : SpineStep (fun n e => LocatedReturn F (ReadySigner F rest) n e) :=
    inferInstanceAs (SpineStep (LocatedReturn F (ReadySigner F rest)))
  have hc : x.start.context = x.start.context := rfl
  have hm : x.start.state.memory.ByteEq x.start.state.memory := fun _ => rfl
  have hw : x.start.state.world = x.start.state.world := rfl
  unfold afterCall at hs
  step_spine_all
  refine cpsStep_branch hs hc hst hm hw (fun _ _ run _ _ _ _ =>
    (run.noRet_some_false checked rfl).elim) ?_
  intro y nz run _ stack same _
  have zero := U256.eqCheck_ne_zero_iff.mp nz
  obtain ⟨base, reply⟩ := ok (U256.eqCheck_eq_zero_iff.mp zero)
  rw [zero] at stack
  refine readSigner room checked reject run stack (p := p) ?_ ?_
  · exact (Memory.wordAt_eq_of_agreeOn (same.agreeOn _ _)).trans base
  · rw [Memory.wordAt_eq_of_agreeOn (same.agreeOn p.toNat (p.toNat + 32))]
    exact reply

theorem signer {gas size : U256} (checked : entriesNoRet c.prog mask = true)
    (reject : noRet mask t.invalid = true) (scope : UsdcForkScope x.start.context.block.fork)
    (legacy : x.start.context.block.rules.stateGas = none) (asUsdc : RunsAs usdc x.start.context = true)
    (hs : SFunc.RunSpine c x (invoke t) (some mid))
    (hst : x.start.state.stack = gas :: 1 :: (32 + p) :: size :: p :: 32 ::
      last :: 1 :: 0 :: z :: a :: b :: u :: d :: ret :: rest)
    (room : Room p) (base : x.start.state.memory.wordAt 64 = 32 + p)
    (zero : x.start.state.memory.wordAt p.toNat = 0) :
    LocatedReturn F (ReadySigner F rest) x (some mid) := by
  intro loc y eq
  unfold invoke at hs
  cases hs with
  | next hop _ next _ sub =>
    have mem := (loc F rfl).subset (spine_self_mem x)
    rcases recoveryWord scope asUsdc mem hop next hst rfl rfl zero with fail | ⟨stack, reply⟩
    · exact checkStatus room checked reject sub fail (fun h => (h rfl).elim) (loc.next next) y eq
    · exact checkStatus room checked reject sub stack
        (fun _ => ⟨returnBase hop next legacy hst room base stack, reply⟩) (loc.next next) y eq

theorem recover {ctx : CallContext} {m : Memory} (checked : entriesNoRet c.prog mask = true)
    (reject : noRet mask t.invalid = true) (scope : UsdcForkScope ctx.block.fork)
    (legacy : ctx.block.rules.stateGas = none) (asUsdc : RunsAs usdc ctx = true)
    (hs : SFunc.RunSpine c x (prepare (invoke t)) (some mid)) (hc : x.start.context = ctx)
    (hst : x.start.state.stack = z :: a :: b :: u :: d :: ret :: rest)
    (hm : x.start.state.memory.ByteEq m) (room : Room (m.wordAt 64)) :
    LocatedReturn F (ReadySigner F rest) x (some mid) := by
  refine ready hs hc hst hm room ?_
  intro y gas size last run context stack base zero
  exact signer checked reject (by rw [context]; exact scope) (by rw [context]; exact legacy)
    (by rw [context]; exact asUsdc) run stack room base zero

structure Checks where
  tags : Tags
  allowed : UInt8 × UInt8
  join : UInt8 × UInt8
  run : UInt8 × UInt8
  index : Nat
  high : SFunc
  bad : SFunc

def join (h : Checks) : SFunc :=
  (.dest (.next (.plain .iszero) (.next (tag h.run) (.branch h.bad (prepare (invoke h.tags))))))

def parity (h : Checks) : SFunc :=
  (.next (.plain .pop) (.next (.plain (.dup 3)) (.next (byte 255) (.next (.plain .and)
    (.next (byte 28) (.next (.plain .eq) (.next (.plain .iszero) (join h))))))))

def allowed (h : Checks) : SFunc :=
  (.dest (.next (.plain (.dup 3)) (.next (byte 255) (.next (.plain .and) (.next (byte 27)
    (.next (.plain .eq) (.next (.plain .iszero) (.next (.plain (.dup 0))
    (.next (.plain .iszero) (.next (tag h.join) (.branchTo (parity h) h.index)))))))))))

def maxS : NextOp := .push
  [0x7f, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
   0x5d, 0x57, 0x6e, 0x73, 0x57, 0xa4, 0x50, 0x1d, 0xdf, 0xe9, 0x2f, 0x46, 0x68, 0x1b, 0x20, 0xa0] (by decide)

def helper (h : Checks) : SFunc :=
  (.dest (.next (byte 0) (.next maxS (.next (.plain (.dup 2)) (.next (.plain .gt)
    (.next (.plain .iszero) (.next (tag h.allowed) (.branch h.high (allowed h)))))))))

structure Checked (c : Cert) (i : Nat) (h : Checks) (mask : List Bool) : Prop where
  entry : c.prog[i]? = some (helper h)
  lookup : c.prog[h.index]? = some (join h)
  table : entriesNoRet c.prog mask = true
  high : noRet mask h.high = true
  bad : noRet mask h.bad = true
  invalid : noRet mask h.tags.invalid = true

variable {i : Nat} {h : Checks} {ctx : CallContext} {m : Memory}

private theorem joined {dest flag : U256} (checked : Checked c i h mask)
    (scope : UsdcForkScope ctx.block.fork) (legacy : ctx.block.rules.stateGas = none)
    (asUsdc : RunsAs usdc ctx = true)
    (hs : SFunc.RunSpine c x (.branch h.bad (prepare (invoke h.tags))) (some mid)) (hc : x.start.context = ctx)
    (hst : x.start.state.stack = dest :: flag :: z :: a :: b :: u :: d :: ret :: rest)
    (hm : x.start.state.memory.ByteEq m) (room : Room (m.wordAt 64)) :
    LocatedReturn F (ReadySigner F rest) x (some mid) := by
  have : SpineStep (fun n e => LocatedReturn F (ReadySigner F rest) n e) :=
    inferInstanceAs (SpineStep (LocatedReturn F (ReadySigner F rest)))
  have hw : x.start.state.world = x.start.state.world := rfl
  refine cpsStep_branch hs hc hst hm hw (fun _ _ run _ _ _ _ =>
    (run.noRet_some_false checked.table checked.bad).elim) ?_
  intro y _ run context stack same _
  exact recover checked.table checked.invalid scope legacy asUsdc run context stack same room

theorem Checked.result {g : SFunc} (checked : Checked c i h mask)
    (scope : UsdcForkScope ctx.block.fork) (legacy : ctx.block.rules.stateGas = none)
    (asUsdc : RunsAs usdc ctx = true) (got : c.prog[i]? = some g)
    (hs : SFunc.RunSpine c x g (some mid)) (hc : x.start.context = ctx)
    (hst : x.start.state.stack = a :: b :: u :: d :: ret :: rest)
    (hm : x.start.state.memory.ByteEq m) (room : Room (m.wordAt 64)) :
    LocatedReturn F (ReadySigner F rest) x (some mid) := by
  have : SpineStep (fun n e => LocatedReturn F (ReadySigner F rest) n e) :=
    inferInstanceAs (SpineStep (LocatedReturn F (ReadySigner F rest)))
  have hw : x.start.state.world = x.start.state.world := rfl
  cases Option.some.inj (got.symm.trans checked.entry)
  unfold helper at hs
  step_spine_all
  refine cpsStep_branch hs hc hst hm hw (fun _ _ run _ _ _ _ =>
    (run.noRet_some_false checked.table checked.high).elim) ?_
  intro y _ hs hc hst hm hw
  unfold allowed at hs
  step_spine_all
  refine cpsStep_branchTo hs hc hst hm hw ?_ ?_
  · intro z _ hs hc hst hm hw
    unfold parity at hs
    step_spine_all
    exact joined checked scope legacy asUsdc hs hc hst hm room
  · intro z g _ found hs hc hst hm hw
    cases Option.some.inj (found.symm.trans checked.lookup)
    unfold join at hs
    step_spine_all
    exact joined checked scope legacy asUsdc hs hc hst hm room

open Blanc.Lift.Usdc.ImplV2 in
def v2Tags : Checks :=
  ⟨⟨(0x51, 0x00), (0x51, 0xad), t_5147_c6, false⟩,
    (0x50, 0x36), (0x50, 0x4e), (0x50, 0xa4), 6, t_4fe6_c91, t_5054_c6⟩

open Blanc.Lift.Usdc.ImplV2 in
theorem v2 : Checked cert 91 v2Tags (List.replicate cert.prog.length false) :=
  ⟨rfl, rfl, by decide +kernel, rfl, rfl, rfl⟩

open Blanc.Lift.Usdc.ImplV2_1 in
def v21Tags : Checks :=
  ⟨⟨(0x4a, 0x89), (0x4b, 0x36), t_4ad0_c7, false⟩,
    (0x49, 0xbf), (0x49, 0xd7), (0x4a, 0x2d), 7, t_496f_c89, t_49dd_c7⟩

open Blanc.Lift.Usdc.ImplV2_1 in
theorem v21 : Checked cert 89 v21Tags (List.replicate cert.prog.length false) :=
  ⟨rfl, rfl, by decide +kernel, rfl, rfl, rfl⟩

open Blanc.Lift.Usdc.Lib in
def libraryTags : Checks :=
  ⟨⟨(0x05, 0x72), (0x06, 0x1f), t_05b9_c5, true⟩,
    (0x04, 0xa8), (0x04, 0xc0), (0x05, 0x16), 5, t_0458_c11, t_04c6_c5⟩

open Blanc.Lift.Usdc.Lib in
theorem library : Checked cert 11 libraryTags (List.replicate cert.prog.length false) :=
  ⟨rfl, rfl, by decide +kernel, rfl, rfl, rfl⟩

end Blanc.V4.Usdc.Authorization.Recover
