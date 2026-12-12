import Blanc.Composition.Uniswap.V4.Usdc.V2Accounting
import Blanc.Composition.Uniswap.V4.Usdc.V2GrantBody
import Blanc.Composition.Uniswap.V4.Usdc.V2PermitFrame

/-! # Signer recovery from the three signed authorization entry points -/

namespace Blanc.V4.Usdc.Authorization.Grant

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.BinaryDispatch Blanc.V4.Headline SolcPush
open Blanc.Lift.UniswapV4.PoolManager (mask160 mask160_and_toAddress_toU256)
open Blanc.Lift.Usdc.ImplV2

structure Route where
  input : UInt8 × UInt8
  entry : UInt8 × UInt8
  index : Nat
  checks : Checks
  dest : UInt8 × UInt8
  target : Nat

def invoke (t : Route) : SFunc :=
  (.dest (.next (tag (0x31,0xd0)) (.next (.plain (.dup 11)) (.next (.plain (.dup 11))
    (.next (.plain (.dup 11)) (.next (.plain (.dup 11)) (.next (.plain (.dup 11))
    (.next (.plain (.dup 11)) (.next (.plain (.dup 11)) (.next (.plain (.dup 11))
    (.next (.plain (.dup 11)) (.next (tag t.dest) (.callNext t.target t_31d0_c25)))))))))))))

def arguments (t : Route) : SFunc :=
  (.dest (.next (.plain .pop) (.next addressMask (.next (.plain (.dup 1))
    (.next (.plain .calldataload) (.next (.plain (.dup 1)) (.next (.plain .and)
    (.next (.plain (.swap 1)) (.next (byte 32) (.next (.plain (.dup 1))
    (.next (.plain .add) (.next (.plain .calldataload) (.next (.plain (.swap 0))
    (.next (.plain (.swap 1)) (.next (.plain .and) (.next (.plain (.swap 0))
    (.next (byte 64) (.next (.plain (.dup 1)) (.next (.plain .add)
    (.next (.plain .calldataload) (.next (.plain (.swap 0)) (.next (byte 96)
    (.next (.plain (.dup 1)) (.next (.plain .add) (.next (.plain .calldataload)
    (.next (.plain (.swap 0)) (.next (byte 128) (.next (.plain (.dup 1))
    (.next (.plain .add) (.next (.plain .calldataload) (.next (.plain (.swap 0))
    (.next (byte 160) (.next (.plain (.dup 1)) (.next (.plain .add)
    (.next (.plain .calldataload) (.next (.plain (.swap 0)) (.next (byte 255)
    (.next (byte 192) (.next (.plain (.dup 2)) (.next (.plain .add)
    (.next (.plain .calldataload) (.next (.plain .and) (.next (.plain (.swap 0))
    (.next (byte 224) (.next (.plain (.dup 1)) (.next (.plain .add)
    (.next (.plain .calldataload) (.next (.plain (.swap 0)) (.next (tag (1,0))
    (.next (.plain .add) (.next (.plain .calldataload) (.next (tag t.entry) (.callNext t.index t_0470_c111)))))))))))))))))))))))))))))))))))))))))))))))))))))

def wrapper (t : Route) : SFunc :=
  (.dest (.next (tag (4,0x70)) (.next (byte 4) (.next (.plain (.dup 0))
    (.next (.plain .calldatasize) (.next (.plain .sub) (.next (tag (1,32))
    (.next (.plain (.dup 1)) (.next (.plain .lt) (.next (.plain .iszero)
    (.next (tag t.input) (.branch t_09db_c116 (arguments t)))))))))))))

def route72 : Route :=
  ⟨(0x0a, 0xb2), (0x30, 0x33), 25,
    ⟨(0x30, 0xbd), (0x31, 0x3e), (0x31, 0xbf), t_3057_c25, t_30ee_c25, t_316f_c25⟩,
    (0x44, 0x56), 72⟩

def route70 : Route :=
  ⟨(0x0b, 0x69), (0x32, 0x8f), 21,
    ⟨(0x33, 0x19), (0x33, 0x9a), (0x34, 0x1b), t_32b3_c21, t_334a_c21, t_33cb_c21⟩,
    (0x46, 0x25), 70⟩

def route66 : Route :=
  ⟨(0x0c, 0xee), (0x37, 0x61), 14,
    ⟨(0x37, 0xeb), (0x38, 0x6c), (0x38, 0xed), t_3785_c14, t_381c_c14, t_389d_c14⟩,
    (0x49, 0x76), 66⟩

def region : List Bool :=
  (List.range cert.prog.length).map fun i =>
    [5, 6, 14, 21, 25, 66, 70, 72, 75, 77, 79, 81, 83, 84, 85, 88, 89, 91, 93].contains i

theorem noFinish : entriesNoFinish true cert.prog region = true := by decide +kernel

variable {F x y : Frame.Run.Node} {t : Route} {u : Encoding} {m : Memory} {fork : Fork}

private theorem invokeSigned {s r v nonce before after amount spender ret : U256} {rest : List U256}
    (entry : cert.prog[t.target]? = some (signed u))
    (denied : noRet (List.replicate cert.prog.length false) u.denied = true)
    (scope : UsdcForkScope fork) (frame : UsdcFrame mainnetCodes .v2 fork F)
    (hs : SFunc.RunSpine cert x (invoke t) (some y)) (hc : x.start.context = F.start.context)
    (hst : x.start.state.stack = spender :: (owner F).toU256 :: s :: r :: v :: nonce :: before ::
      after :: amount :: spender :: (owner F).toU256 :: ret :: rest)
    (hm : x.start.state.memory.ByteEq m) (base : m.wordAt 64 = 128) :
    LocatedReturn F (fun _ => RecoveredTo F (owner F)) x (some y) := by
  have : SpineStep (fun n e => LocatedReturn F (fun _ => RecoveredTo F (owner F)) n e) :=
    inferInstanceAs (SpineStep (LocatedReturn F (fun _ => RecoveredTo F (owner F))))
  have hw : x.start.state.world = x.start.state.world := rfl
  unfold invoke at hs
  step_spine_all
  refine LocatedReturn.callMemory hs hc hst hm hw ?_
  intro inner start z lookup run ctx stack mem _ loc _ _
  have matched := signedResult entry denied scope frame lookup run ctx stack mem base loc z rfl
  rw [toAddress_toU256] at matched
  exact fun _ _ _ => matched

private theorem authorize {sel : U256} (t : Route)
    (scope : UsdcForkScope fork) (frame : UsdcFrame mainnetCodes .v2 fork F)
    (selector : word F.start.context.calldata = sel)
    (lookup : cert.prog[v2Routes.search.index sel]? = some (wrapper t))
    (helper : cert.prog[t.index]? = some (guarded 9 t.checks (invoke t)))
    (entry : cert.prog[t.target]? = some (signed u))
    (denied : noRet (List.replicate cert.prog.length false) u.denied = true)
    (paused : noRet (List.replicate cert.prog.length false) t.checks.paused = true)
    (first : noRet (List.replicate cert.prog.length false) t.checks.first = true)
    (second : noRet (List.replicate cert.prog.length false) t.checks.second = true)
    (marked : region.getD t.index false = true) : RecoveredTo F (owner F) := by
  apply LocatedClaim.committed frame.committed
  refine v2Routes.enter frame.toUsdcRuns rfl cert_check selector lookup (fun _ hs _ => FinishAhead.revert hs) ?_
  intro x hs hc hst hm hw
  unfold wrapper at hs
  repeat step_spine_input
  refine cpsPre_branch hs hc hst hm hw ?_ ?_
  · intro nx _ hs hc hst hm hw
    unfold t_09db_c116 at hs
    step_spine_all
    exact fun _ => FinishAhead.revert hs
  intro nx _ hs hc hst hm hw
  unfold arguments at hs
  repeat step_spine_input
  change _ = _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ ::
    (mask160 &&& calldataWord F.start.context 4) :: _ :: [sel] at hst
  rw [WordBits.U256.and_comm mask160, mask160_and_toAddress_toU256] at hst
  refine LocatedClaim.call noFinish marked hs hc hst hm ?_
  intro inner start z got run ctx stack mem loc
  cases Option.some.inj (got.symm.trans helper)
  have ptr : initial.wordAt 64 = 128 := by
    unfold initial
    rw [Memory.wordAt_write_self]
    rfl
  have ok := passes Recover.v2.table paused first second run ctx stack (fun _ => rfl) (fun _ => rfl)
    mem ptr (Q := RecoveredTo F (owner F)) (fun _ _ run ctx stack mem ptr =>
      invokeSigned entry denied scope frame run ctx stack mem ptr)
  exact ok loc z rfl

theorem signerV2 (scope : UsdcForkScope fork) (frame : UsdcFrame mainnetCodes .v2 fork F)
    (which : word F.start.context.calldata ∈ selectors .v2 .grant) : RecoveredTo F (owner F) := by
  simp only [selectors, List.mem_cons, List.not_mem_nil, or_false] at which
  rcases which with sel | sel | sel | sel
  · exact authorize route72 scope frame sel rfl rfl signed72 rfl rfl rfl rfl (by decide +kernel)
  · exact authorize route70 scope frame sel rfl rfl signed70 rfl rfl rfl rfl (by decide +kernel)
  · exact permitV2 scope frame sel
  · exact authorize route66 scope frame sel rfl rfl signed66 rfl rfl rfl rfl (by decide +kernel)

end Blanc.V4.Usdc.Authorization.Grant

namespace Blanc.V4.Usdc

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.BinaryDispatch Blanc.V4.Headline Authorization

/-- The only remaining implementation check is the V2.2 library signature
for the first ABI argument. Rescue is delegated to the history induction,
as in `mainnetLedger`. -/
theorem mainnetAllowanceCases {F : Frame.Run.Node} {fork : Fork} {v : UsdcVersion}
    {a b : Address} {w : World} (scope : UsdcForkScope fork)
    (frame : UsdcFrame mainnetCodes v fork F) (formed : UsdcFrameWellFormed F.start.state.world)
    (apart : UsdcFrameApart F [(mapPre (addrWord a) 10, 0), (usdcAllowancePre a b, 0)])
    (zero : usdcBook.allowance F.start.state.world a b = 0)
    (exit : exitWorld? F.exit = some w) (pos : usdcBook.allowance w a b ≠ 0) :
    (word F.start.context.calldata = 0xb2118a8d ∧ SpineSStoreP F (fun _ => False)) ∨
    (a = F.start.context.caller ∨ RecoveredTo F a ∨ Approved1271 F a) ∨
    (v = .v22 ∧ word F.start.context.calldata ∈ selectors .v22 .grant ∧ a = Grant.owner F) := by
  by_cases first : v = .v1
  · subst v
    exact .inr (.inl (v1_allowance rfl a fork F scope frame formed b apart zero w exit pos))
  rcases Accounting.classify first scope frame formed exit with rescue | recorded
  · exact .inl rescue
  right
  rcases recorded.allowance apart zero pos with caller | signed
  · exact .inl (.inl caller)
  have eq := Grant.mainnetOwner scope frame signed exit apart (by rwa [zero])
  subst a
  cases v with
  | v1 => exact (first rfl).elim
  | v2 => exact .inl (.inr (.inl (Grant.signerV2 scope frame signed)))
  | v21 => exact .inl (.inr (.inl (Grant.permitV21 scope frame (List.mem_singleton.mp signed))))
  | v22 => exact .inr ⟨rfl, signed, rfl⟩
end Blanc.V4.Usdc
