import Blanc.Lift.Usdc.Impl.Lift
import Blanc.Lift.Usdc.ImplV1.Lift
import Blanc.Lift.Usdc.ImplV2.Lift
import Blanc.Lift.Usdc.ImplV2_1.Lift
import Blanc.Lift.SpineFinish
import Blanc.Chain.SegmentBridgeEnd
import Blanc.Uniswap.V4.Usdc.FrameInterface
import Blanc.Uniswap.V4.Usdc.ProxyWalk

/-! # USDC's implementations do not answer the proxy's admin selectors

Goal `blanc-uniswap-line-v1`, the USDC upgraders. An implementation frame whose calldata selects
`changeAdmin`, `upgradeTo` or `upgradeToAndCall` (as the proxy's dispatcher decodes the selector,
`ProxyWalk.selW`) does not finish: the implementation's dispatcher misses all three and it has no
fallback, so it reverts (or faults) whatever the rest of its calldata.

* `UsdcAdminSelectorsMiss codes I`: the interface fact, beside (D), (L), (E′), (E″).
* `v22_admin_miss`: v2.2's, from the certified lift.
-/

namespace Blanc.V4.Usdc

open Jaune Blanc.Chain Blanc.Lift

/-- **The proxy's admin selectors**, as its dispatcher decodes them. -/
def AdminSelector (ctx : CallContext) : Prop :=
  ProxyWalk.selW ctx = ProxyWalk.selChangeAdmin ∨ ProxyWalk.selW ctx = ProxyWalk.selUpgradeTo ∨
    ProxyWalk.selW ctx = ProxyWalk.selUpgradeToAndCall

/-- **(M) Implementation `I` misses the proxy's admin selectors.** Every frame entered fresh that
runs `I`'s code, whose calldata selects `changeAdmin`, `upgradeTo` or `upgradeToAndCall`, does
not finish. -/
def UsdcAdminSelectorsMiss (codes : UsdcCodes) (I : UsdcVersion) : Prop :=
  ∀ F : Frame.Run.Node, F.start.Entered → F.start.context.code = codes.code I →
    AdminSelector F.start.context → Frame.rawFinished F.exit = false

/-- A frame none of whose spine nodes finishes does not finish. -/
theorem rawFinished_false_of_ahead {F : Frame.Run.Node} {C : Frame.Run.Node → Spawn → Prop}
    (h : FinishAhead (fun _ => False) C F none) : Frame.rawFinished F.exit = false := by
  cases fin : Frame.rawFinished F.exit with
  | false => rfl
  | true =>
    obtain ⟨last, listed, finished⟩ := spine_last_finish F.run fin
    exact ((h last (List.mem_of_getLast? listed)).1 finished).elim

/-- The selector as a `SHR` by 224 computes it is the proxy's decoding. -/
theorem shr_selector (x : U256) :
    x >>> (Bytes.toU256 [224]).toNat = (x / Nat.toU256 (2 ^ 224)) &&& Nat.toU256 0xffffffff := by
  apply U256.toNat_inj
  rw [U256.toNat_shiftRight, show (Bytes.toU256 [224]).toNat = 224 from rfl, Nat.shiftRight_eq_div_pow,
    show x / Nat.toU256 (2 ^ 224) &&& Nat.toU256 0xffffffff =
      U256.and (x / Nat.toU256 (2 ^ 224)) (Nat.toU256 0xffffffff) from rfl,
    U256.toNat_and, U256.toNat_div (by decide), show (Nat.toU256 (2 ^ 224)).toNat = 2 ^ 224 from rfl,
    show (Nat.toU256 0xffffffff).toNat = 2 ^ 32 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  have := x.toNat_lt
  symm
  apply Nat.mod_eq_of_lt
  rw [Nat.div_lt_iff_lt_mul (by positivity)]
  omega

/-- The selector word the implementations' dispatchers compute (`CALLDATALOAD 0`, `SHR 224`) is
the proxy's. -/
theorem shr_selW (ctx : CallContext) :
    Bytes.toU256 (List.sliceD ctx.calldata (Bytes.toU256 [0]).toNat 32 0) >>> (Bytes.toU256 [224]).toNat =
      ProxyWalk.selW ctx :=
  shr_selector _

/-- **A linear dispatcher ladder that misses `sel`**: compare-and-branch rungs (`DUP1`, `PUSH`
selector, `EQ`, `PUSH` destination, `JUMPI`), none of whose selectors is `sel`, ending at a block
that reverts. -/
inductive MissLadder (sel : U256) : SFunc → Prop
  | last {bs : Bytes} {hb : bs.length ≤ 32} :
      MissLadder sel (.dest (.next (.push bs hb) (.next (.plain (.dup 0)) (.last .revert))))
  | step {bs dest : Bytes} {hb : bs.length ≤ 32} {hd : dest.length ≤ 32} {tail : SFunc} {idx : Nat}
      (ne : Bytes.toU256 bs ≠ sel) (next : MissLadder sel tail) :
      MissLadder sel (.next (.plain (.dup 0)) (.next (.push bs hb) (.next (.plain .eq)
        (.next (.push dest hd) (.branchTo tail idx)))))

/-- A run along a missing ladder, with the selector on top of the stack, finishes nowhere. -/
theorem MissLadder.ahead {c : Cert} {sel : U256} {f : SFunc} (L : MissLadder sel f)
    {C : Frame.Run.Node → Spawn → Prop} {ctx : CallContext} {mem : Memory} {W : World}
    {rest : List U256} {nd : Frame.Run.Node} (hs : SFunc.RunPrefix c nd f none)
    (hc : nd.start.context = ctx) (hst : nd.start.state.stack = sel :: rest)
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = W) :
    FinishAhead (fun _ => False) C nd none := by
  induction L generalizing nd mem with
  | last =>
    step_spine_all
    exact FinishAhead.revert hs
  | step ne _ ih =>
    step_spine_all
    apply cpsPre_branchTo hs hc hst hm hw
    · intro nx _ hs hc hst hm hw
      exact ih hs hc hst hm hw
    · intro _ _ hit _ _ _ _ _ _
      exact (ne (U256.eqCheck_ne_zero_iff.mp hit)).elim

/-- One step of a dispatcher walk to a revert: a straight step, a branch (the side the
stack's concrete condition rules out closed), a jump, or a `REVERT` leaf. -/
syntax "miss_step" : tactic

open Lean in
macro_rules
  | `(tactic| miss_step) => do
    let hs := mkIdent `hs
    let hc := mkIdent `hc
    let hst := mkIdent `hst
    let hm := mkIdent `hm
    let hw := mkIdent `hw
    let nx := mkIdent `nx
    let hz := mkIdent `hz
    let g := mkIdent `g
    let found := mkIdent `found
    let key := mkIdent `key
    `(tactic|
      first
      | rw [$key:ident] at $hst:ident
      | exact FinishAhead.revert $hs
      | step_spine_input
      | (apply cpsPre_jump rfl $hs $hc $hst $hm $hw; intro $nx $hs $hc $hst $hm $hw)
      | ((refine cpsPre_branch $hs $hc $hst $hm $hw (fun $nx $hz $hs $hc $hst $hm $hw => ?_)
            (fun $nx $hz $hs $hc $hst $hm $hw => ?_)) <;> try exact absurd $hz (by decide +kernel))
      | ((refine cpsPre_branchTo $hs $hc $hst $hm $hw (fun $nx $hz $hs $hc $hst $hm $hw => ?_)
            (fun $nx $g $hz $found $hs $hc $hst $hm $hw => ?_)) <;>
          (try exact absurd $hz (by decide +kernel)) <;> try cases ($found:term)))

/-- The selector word v1's dispatcher computes (`DIV` by `2 ^ 224`, `AND 0xffffffff`) is the
proxy's. -/
theorem v1_selW (ctx : CallContext) :
    (Bytes.toU256 [255, 255, 255, 255]).and
      (Bytes.toU256 (List.sliceD ctx.calldata (Bytes.toU256 [0]).toNat 32 0) /
        Bytes.toU256 [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) = ProxyWalk.selW ctx := by
  rw [show Bytes.toU256 [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = Nat.toU256 (2 ^ 224) by decide,
    show Bytes.toU256 [255, 255, 255, 255] = Nat.toU256 0xffffffff by decide,
    show (Bytes.toU256 [0]).toNat = 0 from rfl]
  exact WordBits.U256.and_comm _ _

namespace V22Miss

open Blanc.Lift.Usdc.Impl

theorem walk {F : Frame.Run.Node} (hcode : F.start.context.code = code) (hpc : F.start.pc = 0)
    {sel : U256} (key : Bytes.toU256 (List.sliceD F.start.context.calldata (Bytes.toU256 [0]).toNat 32 0) >>>
      (Bytes.toU256 [224]).toNat = sel)
    (hsel : sel = ProxyWalk.selChangeAdmin ∨ sel = ProxyWalk.selUpgradeTo ∨ sel = ProxyWalk.selUpgradeToAndCall) :
    FinishAhead (fun _ => False) (fun _ _ => True) F none := by
  obtain ⟨f, entry, hs⟩ := lift_prefix_node cert_check hcode hpc
  rw [show cert.prog[0]? = some t_0000_c0 from rfl] at entry
  cases Option.some.inj entry
  have hc : F.start.context = F.start.context := rfl
  have hst : F.start.state.stack = F.start.state.stack := rfl
  have hm : F.start.state.memory.ByteEq F.start.state.memory := fun _ => rfl
  have hw : F.start.state.world = F.start.state.world := rfl
  rcases hsel with rfl | rfl | rfl
  all_goals
    repeat' miss_step

end V22Miss

namespace V21Miss

open Blanc.Lift.Usdc.ImplV2_1

theorem walk {F : Frame.Run.Node} (hcode : F.start.context.code = code) (hpc : F.start.pc = 0)
    {sel : U256} (key : Bytes.toU256 (List.sliceD F.start.context.calldata (Bytes.toU256 [0]).toNat 32 0) >>>
      (Bytes.toU256 [224]).toNat = sel)
    (hsel : sel = ProxyWalk.selChangeAdmin ∨ sel = ProxyWalk.selUpgradeTo ∨ sel = ProxyWalk.selUpgradeToAndCall) :
    FinishAhead (fun _ => False) (fun _ _ => True) F none := by
  obtain ⟨f, entry, hs⟩ := lift_prefix_node cert_check hcode hpc
  rw [show cert.prog[0]? = some t_0000_c0 from rfl] at entry
  cases Option.some.inj entry
  have hc : F.start.context = F.start.context := rfl
  have hst : F.start.state.stack = F.start.state.stack := rfl
  have hm : F.start.state.memory.ByteEq F.start.state.memory := fun _ => rfl
  have hw : F.start.state.world = F.start.state.world := rfl
  rcases hsel with rfl | rfl | rfl
  all_goals
    repeat' miss_step

end V21Miss

namespace V2Miss

open Blanc.Lift.Usdc.ImplV2

theorem walk {F : Frame.Run.Node} (hcode : F.start.context.code = code) (hpc : F.start.pc = 0)
    {sel : U256} (key : Bytes.toU256 (List.sliceD F.start.context.calldata (Bytes.toU256 [0]).toNat 32 0) >>>
      (Bytes.toU256 [224]).toNat = sel)
    (hsel : sel = ProxyWalk.selChangeAdmin ∨ sel = ProxyWalk.selUpgradeTo ∨ sel = ProxyWalk.selUpgradeToAndCall) :
    FinishAhead (fun _ => False) (fun _ _ => True) F none := by
  obtain ⟨f, entry, hs⟩ := lift_prefix_node cert_check hcode hpc
  rw [show cert.prog[0]? = some t_0000_c0 from rfl] at entry
  cases Option.some.inj entry
  have hc : F.start.context = F.start.context := rfl
  have hst : F.start.state.stack = F.start.state.stack := rfl
  have hm : F.start.state.memory.ByteEq F.start.state.memory := fun _ => rfl
  have hw : F.start.state.world = F.start.state.world := rfl
  rcases hsel with rfl | rfl | rfl
  all_goals
    repeat' miss_step

end V2Miss

namespace V1Miss

open Blanc.Lift.Usdc.ImplV1

theorem walk {F : Frame.Run.Node} (hcode : F.start.context.code = code) (hpc : F.start.pc = 0)
    {sel : U256} (key : (Bytes.toU256 [255, 255, 255, 255]).and
      (Bytes.toU256 (List.sliceD F.start.context.calldata (Bytes.toU256 [0]).toNat 32 0) /
        Bytes.toU256 [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) = sel)
    (hsel : sel = ProxyWalk.selChangeAdmin ∨ sel = ProxyWalk.selUpgradeTo ∨ sel = ProxyWalk.selUpgradeToAndCall) :
    FinishAhead (fun _ => False) (fun _ _ => True) F none := by
  obtain ⟨f, entry, hs⟩ := lift_prefix_node cert_check hcode hpc
  rw [show cert.prog[0]? = some t_0000_c0 from rfl] at entry
  cases Option.some.inj entry
  have hc : F.start.context = F.start.context := rfl
  have hst : F.start.state.stack = F.start.state.stack := rfl
  have hm : F.start.state.memory.ByteEq F.start.state.memory := fun _ => rfl
  have hw : F.start.state.world = F.start.state.world := rfl
  rcases hsel with rfl | rfl | rfl
  all_goals
    iterate 16 miss_step
    all_goals first
      | (refine MissLadder.ahead ?_ hs hc hst hm hw
         repeat (first | exact .last | apply MissLadder.step (by decide +kernel)))
      | repeat' miss_step

end V1Miss

/-- **v1 misses the admin selectors** (from the certified lift of the deployed runtime). -/
theorem v1_admin_miss {codes : UsdcCodes} (runtime : codes.v1 = Blanc.Lift.Usdc.ImplV1.code) :
    UsdcAdminSelectorsMiss codes .v1 := by
  intro F entered hcode hsel
  exact rawFinished_false_of_ahead (V1Miss.walk (hcode.trans runtime) entered.pc
    (v1_selW _) hsel)

/-- **v2.1 misses the admin selectors** (from the certified lift of the deployed runtime). -/
theorem v21_admin_miss {codes : UsdcCodes} (runtime : codes.v21 = Blanc.Lift.Usdc.ImplV2_1.code) :
    UsdcAdminSelectorsMiss codes .v21 := by
  intro F entered hcode hsel
  exact rawFinished_false_of_ahead (V21Miss.walk (hcode.trans runtime) entered.pc
    (shr_selW _) hsel)

/-- **v2 misses the admin selectors** (from the certified lift of the deployed runtime). -/
theorem v2_admin_miss {codes : UsdcCodes} (runtime : codes.v2 = Blanc.Lift.Usdc.ImplV2.code) :
    UsdcAdminSelectorsMiss codes .v2 := by
  intro F entered hcode hsel
  exact rawFinished_false_of_ahead (V2Miss.walk (hcode.trans runtime) entered.pc
    (shr_selW _) hsel)

/-- **v2.2 misses the admin selectors** (from the certified lift of the deployed runtime). -/
theorem v22_admin_miss {codes : UsdcCodes} (runtime : codes.v22 = Blanc.Lift.Usdc.Impl.code) :
    UsdcAdminSelectorsMiss codes .v22 := by
  intro F entered hcode hsel
  exact rawFinished_false_of_ahead (V22Miss.walk (hcode.trans runtime) entered.pc
    (shr_selW _) hsel)

end Blanc.V4.Usdc
