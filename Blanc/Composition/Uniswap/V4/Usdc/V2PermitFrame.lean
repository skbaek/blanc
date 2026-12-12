import Blanc.Lift.DispatchEffects
import Blanc.Composition.Uniswap.V4.Usdc.V2BoolFrame
import Blanc.Uniswap.V4.Usdc.V2Guards
import Blanc.Composition.Uniswap.V4.Usdc.V2PermitBody

/-! # Permit and authorization checks before a signed allowance update -/

namespace Blanc.V4.Usdc.Authorization.Grant

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.BinaryDispatch Blanc.V4.Headline SolcPush Guards
open Blanc.Lift.Usdc.ImplV2 (t_35eb_c23 t_0470_c111 t_09db_c116)
open Blanc.Lift.UniswapV4.PoolManager (mask160 mask160_and_toAddress_toU256)

structure Checks where
  active : UInt8 × UInt8
  unlocked : UInt8 × UInt8
  ready : UInt8 × UInt8
  paused : SFunc
  first : SFunc
  second : SFunc

def guarded (i : Fin 16) (t : Checks) (tail : SFunc) : SFunc :=
  (.dest (.next (byte 1) (.next (.plain .sload) (.next shift
    (.next (.plain (.swap 0)) (.next (.plain .div) (.next (byte 255) (.next (.plain .and)
    (.next (.plain .iszero) (.next (tag t.active) (.branch t.paused
      (account i t.unlocked t.first (account i t.ready t.second tail)))))))))))))

variable {F x y : Frame.Run.Node} {c : Cert} {m : Memory} {Q : Prop} {mask : List Bool}
  {a b : U256} {fork : Fork} {version : UsdcVersion}

private theorem accountPass {i : Fin 16} {pc : UInt8 × UInt8} {bad tail : SFunc}
    {st : List U256} (table : entriesNoRet c.prog mask = true) (reject : noRet mask bad = true)
    (hs : SFunc.RunSpine c x (account i pc bad tail) (some y))
    (hc : x.start.context = F.start.context) (hst : x.start.state.stack = st)
    (read : ∀ d, (d :: st)[i.val]? = some a)
    (hm : x.start.state.memory.ByteEq m) (base : m.wordAt 64 = 128)
    (k : ∀ (z : Frame.Run.Node) (n : Memory), SFunc.RunSpine c z tail (some y) →
      z.start.context = F.start.context → z.start.state.stack = a :: st →
      z.start.state.memory.ByteEq n → n.wordAt 64 = 128 → LocatedReturn F (fun _ => Q) z (some y)) :
    LocatedReturn F (fun _ => Q) x (some y) := by
  have : SpineStep (fun n e => LocatedReturn F (fun _ => Q) n e) :=
    inferInstanceAs (SpineStep (LocatedReturn F (fun _ => Q)))
  have hw : x.start.state.world = x.start.state.world := rfl
  unfold account at hs
  step_spine_all
  refine cpsStep_dup hs hc hst (read _) hm hw ?_
  intro z hs hc hst hm hw
  step_spine_all
  refine cpsStep_dup hs hc hst (read _) hm hw ?_
  intro z hs hc hst hm hw
  step_spine_all
  refine cpsStep_branch hs hc hst hm hw (fun _ _ run _ _ _ _ =>
    (run.noRet_some_false table reject).elim) ?_
  intro z _ hs hc hst hm _
  refine k z _ hs hc hst hm ?_
  rw [Memory.wordAt_write_disjoint _ _ _ _ (.inl (Nat.le_refl 64)),
    Memory.wordAt_write_disjoint _ _ _ _ (.inl (show 32 ≤ 64 by decide)), base]

theorem passes {i : Fin 16} {t : Checks} {tail : SFunc} {st : List U256}
    (table : entriesNoRet c.prog mask = true) (paused : noRet mask t.paused = true)
    (first : noRet mask t.first = true) (second : noRet mask t.second = true)
    (hs : SFunc.RunSpine c x (guarded i t tail) (some y))
    (hc : x.start.context = F.start.context) (hst : x.start.state.stack = st)
    (one : ∀ d, (d :: st)[i.val]? = some a) (two : ∀ d, (d :: a :: st)[i.val]? = some b)
    (hm : x.start.state.memory.ByteEq m) (base : m.wordAt 64 = 128)
    (k : ∀ (z : Frame.Run.Node) (n : Memory), SFunc.RunSpine c z tail (some y) →
      z.start.context = F.start.context → z.start.state.stack = b :: a :: st →
      z.start.state.memory.ByteEq n → n.wordAt 64 = 128 → LocatedReturn F (fun _ => Q) z (some y)) :
    LocatedReturn F (fun _ => Q) x (some y) := by
  have : SpineStep (fun n e => LocatedReturn F (fun _ => Q) n e) :=
    inferInstanceAs (SpineStep (LocatedReturn F (fun _ => Q)))
  have hw : x.start.state.world = x.start.state.world := rfl
  unfold guarded shift at hs
  step_spine_all
  refine cpsStep_branch hs hc hst hm hw (fun _ _ run _ _ _ _ =>
    (run.noRet_some_false table paused).elim) ?_
  intro z _ run ctx stack mem _
  refine accountPass table first run ctx stack one mem base ?_
  intro z n run ctx stack mem ptr
  exact accountPass table second run ctx stack two mem ptr k

structure PermitRoute where
  abi : BoolFrame.Tags
  checks : Checks
  resume : UInt8 × UInt8
  dest : UInt8 × UInt8

def invokePermit (t : PermitRoute) : SFunc :=
  (.dest (.next (tag t.resume) (.next (.plain (.dup 9)) (.next (.plain (.dup 9))
    (.next (.plain (.dup 9)) (.next (.plain (.dup 9)) (.next (.plain (.dup 9))
    (.next (.plain (.dup 9)) (.next (.plain (.dup 9)) (.next (tag t.dest) (.callNext 71 t_35eb_c23)))))))))))

def permitArgs (t : BoolFrame.Tags) : SFunc :=
  (.dest (.next (.plain .pop) (.next addressMask (.next (.plain (.dup 1))
    (.next (.plain .calldataload) (.next (.plain (.dup 1)) (.next (.plain .and)
    (.next (.plain (.swap 1)) (.next (byte 32) (.next (.plain (.dup 1))
    (.next (.plain .add) (.next (.plain .calldataload) (.next (.plain (.swap 0))
    (.next (.plain (.swap 1)) (.next (.plain .and) (.next (.plain (.swap 0))
    (.next (byte 64) (.next (.plain (.dup 1)) (.next (.plain .add)
    (.next (.plain .calldataload) (.next (.plain (.swap 0)) (.next (byte 96)
    (.next (.plain (.dup 1)) (.next (.plain .add) (.next (.plain .calldataload)
    (.next (.plain (.swap 0)) (.next (byte 255) (.next (byte 128) (.next (.plain (.dup 2))
    (.next (.plain .add) (.next (.plain .calldataload) (.next (.plain .and)
    (.next (.plain (.swap 0)) (.next (byte 160) (.next (.plain (.dup 1))
    (.next (.plain .add) (.next (.plain .calldataload) (.next (.plain (.swap 0))
    (.next (byte 192) (.next (.plain .add) (.next (.plain .calldataload)
    (.next (tag t.entry) (.callNext t.index t_0470_c111)))))))))))))))))))))))))))))))))))))))))))

open Blanc.Lift.Usdc.ImplV2 in
def routeV2 : PermitRoute :=
  ⟨⟨(4, 0x70), (0x0b, 0xdc), (0x34, 0x50), 23⟩,
    ⟨(0x34, 0xda), (0x35, 0x5b), (0x35, 0xdc), t_3474_c23, t_350b_c23, t_358c_c23⟩,
    (0x35, 0xeb), (0x47, 0x5b)⟩

open Blanc.Lift.Usdc.ImplV2_1 in
def routeV21 : PermitRoute :=
  ⟨⟨(4, 0x52), (0x0b, 0x19), (0x30, 0x92), 24⟩,
    ⟨(0x31, 0x1c), (0x31, 0x9d), (0x32, 0x1e), t_30b6_c24, t_314d_c24, t_31ce_c24⟩,
    (0x32, 0x2d), (0x41, 0x0c)⟩

private theorem permitCall {t : PermitRoute} {u : Permit.Tags} {j : Recover.Digest}
    {h : Recover.Checks} {s r v deadline amount spender ret : U256} {rest : List U256}
    (entry : c.prog[71]? = some (Permit.body u))
    (found : c.prog[u.index]? = some (Recover.digest j)) (checked : Recover.Checked c j.index h mask)
    (expired : noRet mask u.expired = true) (denied : noRet mask u.denied = true)
    (scope : UsdcForkScope fork) (frame : UsdcFrame mainnetCodes version fork F)
    (hs : SFunc.RunSpine c x (invokePermit t) (some y)) (hc : x.start.context = F.start.context)
    (hst : x.start.state.stack = spender :: (owner F).toU256 :: s :: r :: v :: deadline ::
      amount :: spender :: (owner F).toU256 :: ret :: rest)
    (hm : x.start.state.memory.ByteEq m) (base : m.wordAt 64 = 128) :
    LocatedReturn F (fun _ => RecoveredTo F (owner F)) x (some y) := by
  have : SpineStep (fun n e => LocatedReturn F (fun _ => RecoveredTo F (owner F)) n e) :=
    inferInstanceAs (SpineStep (LocatedReturn F (fun _ => RecoveredTo F (owner F))))
  have hw : x.start.state.world = x.start.state.world := rfl
  unfold invokePermit at hs
  step_spine_all
  refine LocatedReturn.callMemory hs hc hst hm hw ?_
  intro inner start z lookup run ctx stack mem _ loc _ _
  have matched := Permit.result entry found checked expired denied (frame.fork.symm ▸ scope)
    (legacy scope frame.toUsdcRuns (spine_self_mem F)) frame.runsAs lookup run ctx stack mem base loc z rfl
  rw [toAddress_toU256] at matched
  exact fun _ _ _ => matched

private theorem permit {code : ByteArray} {u : Permit.Tags} {j : Recover.Digest}
    {h : Recover.Checks} (routes : Routes version c) (t : PermitRoute)
    (scope : UsdcForkScope fork) (frame : UsdcFrame mainnetCodes version fork F)
    (runtime : mainnetCodes.code version = code) (certified : Cert.check code c = true)
    (sel : word F.start.context.calldata = 0xd505accf)
    (lookup : c.prog[routes.search.index 0xd505accf]? =
      some (BoolFrame.wrapper t.abi 224 (permitArgs t.abi)))
    (helper : c.prog[t.abi.index]? = some (guarded 7 t.checks (invokePermit t)))
    (entry : c.prog[71]? = some (Permit.body u))
    (found : c.prog[u.index]? = some (Recover.digest j)) (checked : Recover.Checked c j.index h mask)
    (expired : noRet mask u.expired = true) (denied : noRet mask u.denied = true)
    (paused : noRet mask t.checks.paused = true) (first : noRet mask t.checks.first = true)
    (second : noRet mask t.checks.second = true) (quiet : List Bool)
    (internal : entriesNoFinish true c.prog quiet = true) (marked : quiet.getD t.abi.index false = true) :
    RecoveredTo F (owner F) := by
  apply LocatedClaim.committed frame.committed
  refine routes.enter frame.toUsdcRuns runtime certified sel lookup (fun _ hs _ => FinishAhead.revert hs) ?_
  intro x hs hc hst hm hw
  unfold BoolFrame.wrapper at hs
  repeat step_spine_input
  refine cpsPre_branch hs hc hst hm hw ?_ ?_
  · intro nx _ hs hc hst hm hw
    unfold t_09db_c116 at hs
    step_spine_all
    exact fun _ => FinishAhead.revert hs
  intro nx _ hs hc hst hm hw
  unfold permitArgs at hs
  repeat step_spine_input
  change _ = _ :: _ :: _ :: _ :: _ :: _ :: _ ::
    (mask160 &&& calldataWord F.start.context 4) :: _ :: [0xd505accf] at hst
  rw [WordBits.U256.and_comm mask160, mask160_and_toAddress_toU256] at hst
  refine LocatedClaim.call internal marked hs hc hst hm ?_
  intro inner start z got run ctx stack mem loc
  cases Option.some.inj (got.symm.trans helper)
  have ptr : initial.wordAt 64 = 128 := by
    unfold initial
    rw [Memory.wordAt_write_self]
    rfl
  have ok := passes checked.table paused first second run ctx stack (fun _ => rfl) (fun _ => rfl)
    mem ptr (Q := RecoveredTo F (owner F)) (fun _ _ run ctx stack mem ptr =>
      permitCall entry found checked expired denied scope frame run ctx stack mem ptr)
  exact ok loc z rfl

open Blanc.Lift.Usdc.ImplV2 in
theorem permitV2 (scope : UsdcForkScope fork) (frame : UsdcFrame mainnetCodes .v2 fork F)
    (sel : word F.start.context.calldata = 0xd505accf) : RecoveredTo F (owner F) :=
  permit v2Routes routeV2 scope frame rfl cert_check sel rfl rfl Permit.bodyV2 Recover.digestV2
    Recover.v2 rfl rfl rfl rfl rfl
    ((List.range cert.prog.length).map fun i => [6, 23, 71, 81, 84, 91].contains i)
    (by decide +kernel) (by decide +kernel)

open Blanc.Lift.Usdc.ImplV2_1 in
theorem permitV21 (scope : UsdcForkScope fork) (frame : UsdcFrame mainnetCodes .v21 fork F)
    (sel : word F.start.context.calldata = 0xd505accf) : RecoveredTo F (owner F) :=
  permit v21Routes routeV21 scope frame rfl cert_check sel rfl rfl Permit.bodyV21 Recover.digestV21
    Recover.v21 rfl rfl rfl rfl rfl
    ((List.range cert.prog.length).map fun i => [7, 24, 71, 79, 83, 89].contains i)
    (by decide +kernel) (by decide +kernel)

end Blanc.V4.Usdc.Authorization.Grant
