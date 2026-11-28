import Blanc.Lift.UniswapV4.PoolManager.Lift
import Blanc.Lift.UniswapV4.PoolManager.Layout
import Blanc.Lift.UniswapV4.PoolManager.AccountingRule
import Blanc.Lift.CallBoundary
import Blanc.Chain.TokenPremise
import Blanc.Uniswap.V4.Layout
import Jaune.WordFacts

/-!
# Slice 2 (`sync` / `settle` / `take` / `_accountDelta`): bytecode lift & I1/I2 rules

Lifts the Uniswap v4 `PoolManager` accounting primitives over `SFunc.RunP (StepIn T) cert.prog`
from `PoolManager.lift`:

1. **Transient slot bridges** (`syncedCurrencySlotU256`, `syncedReserveSlotU256`,
   `unlockedSlotU256`, `countSlotU256`) checked against `Blanc.V4` via `decide +kernel`.
2. **Internal callees**: `c126`/`c127` (address decode), `c128` (`SafeCast.toInt128`), `c123`
   (checked `a - b`), `c173` (checked `int128` add), `c138`/`c53` (`balanceOf` return decode),
   `c149` (`CurrencyLibrary.balanceOfSelf`, extracting spawned `STATICCALL` `balanceOf(manager)`
   with explicit `AllStaticWorldPreserved T`), `c193`/`c129`/`c157` (`_accountDelta` and
   `_accountPoolBalanceDelta`), and `c130` (ERC-20 `transfer`, extracting spawned `CALL`
   `transfer(to, amount)`).
3. **Top-level ERC-20 entries**: `sync` (`c0 -> c230`), `settle` (`c0 -> c210 -> c131 -> c45`),
   and `take` (`c0 -> c209 -> c128 -> c129 -> c130`), composing directly with `AccountingRule`.
-/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift Blanc.Chain Blanc.V4

/-! ### Part A: Transient slot constants, word bridges, and `V4.Layout` connections -/

/-- `CurrencyReserves.CURRENCY_SLOT` (`keccak256("Currency") - 1`) as pushed in bytecode. -/
def syncedCurrencySlotU256 : U256 :=
  Bytes.toU256 [0x27, 0xe0, 0x98, 0xc5, 0x05, 0xd4, 0x4e, 0xc3, 0x57, 0x40, 0x04, 0xbc, 0xa0, 0x52,
    0xaa, 0xbf, 0x76, 0xbd, 0x35, 0x00, 0x4c, 0x18, 0x20, 0x99, 0xd8, 0xc5, 0x75, 0xfb, 0x23, 0x85,
    0x93, 0xb9]

/-- `CurrencyReserves.RESERVES_OF_SLOT` (`keccak256("ReservesOf") - 1`) as pushed in bytecode. -/
def syncedReserveSlotU256 : U256 :=
  Bytes.toU256 [0x1e, 0x07, 0x45, 0xa7, 0xdb, 0x16, 0x23, 0x98, 0x1f, 0x0b, 0x2a, 0x5d, 0x42, 0x32,
    0x36, 0x4c, 0x00, 0x78, 0x72, 0x66, 0xeb, 0x75, 0xad, 0x54, 0x6f, 0x19, 0x0e, 0x6c, 0xeb, 0xe9,
    0xbd, 0x95]

/-- `Lock.IS_UNLOCKED_SLOT` (`keccak256("Unlocked") - 1`) as pushed in bytecode. -/
def unlockedSlotU256 : U256 :=
  Bytes.toU256 [0xc0, 0x90, 0xfc, 0x46, 0x83, 0x62, 0x4c, 0xfc, 0x38, 0x84, 0xe9, 0xd8, 0xde, 0x5e,
    0xca, 0x13, 0x2f, 0x2d, 0x0e, 0xc0, 0x62, 0xaf, 0xf7, 0x5d, 0x43, 0xc0, 0x46, 0x5d, 0x5c, 0xee,
    0xab, 0x23]

/-- `NonzeroDeltaCount` slot (`keccak256("NonzeroDeltaCount") - 1`) as pushed in bytecode. -/
def countSlotU256 : U256 :=
  Bytes.toU256 [0x7d, 0x4b, 0x31, 0x64, 0xc6, 0xe4, 0x5b, 0x97, 0xe7, 0xd8, 0x7b, 0x71, 0x25, 0xa4,
    0x4c, 0x58, 0x28, 0xd0, 0x05, 0xaf, 0x88, 0xf9, 0xd7, 0x51, 0xcf, 0xd7, 0x87, 0x29, 0xc5, 0xd9,
    0x9a, 0x0b]

/-- 20-byte address mask `0xffffffffffffffffffffffffffffffffffffffff`. -/
def mask160 : U256 :=
  Bytes.toU256 [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
    0xff, 0xff, 0xff, 0xff, 0xff, 0xff]

/-- Transient delta slot `keccak256(abi.encode(target, currency))`. -/
def deltaSlotU256 (target currency : U256) : U256 :=
  ((target &&& mask160).toBytes ++ (currency &&& mask160).toBytes).keccak

theorem syncedCurrencySlotU256_eq :
    syncedCurrencySlotU256 = V4.syncedCurrencySlot.toU256 := by
  decide +kernel

theorem syncedReserveSlotU256_eq :
    syncedReserveSlotU256 = V4.syncedReserveSlot.toU256 := by
  decide +kernel

theorem unlockedSlotU256_eq :
    unlockedSlotU256 = V4.unlockedSlot.toU256 := by
  decide +kernel

theorem countSlotU256_eq :
    countSlotU256 = V4.countSlot.toU256 := by
  decide +kernel

theorem transient_slots_pairwise_ne :
    syncedCurrencySlotU256 ≠ syncedReserveSlotU256 ∧
      syncedCurrencySlotU256 ≠ unlockedSlotU256 ∧
      syncedCurrencySlotU256 ≠ countSlotU256 ∧
      syncedReserveSlotU256 ≠ unlockedSlotU256 ∧
      syncedReserveSlotU256 ≠ countSlotU256 ∧
      unlockedSlotU256 ≠ countSlotU256 := by
  decide

private theorem u256_sub_eq_zero {a b : U256} (h : a - b = 0) : a = b := by
  have hn := congrArg U256.toNat h
  rw [U256.toNat_sub, U256.toNat_zero, Nat.lowBits] at hn
  have ha := @U256.toNat_lt a
  have hb := @U256.toNat_lt b
  by_cases hle : b.toNat ≤ a.toNat
  · have heq : (2 ^ 256 + a.toNat - b.toNat) % 2 ^ 256 = a.toNat - b.toNat := by
      rw [show 2 ^ 256 + a.toNat - b.toNat = 2 ^ 256 + (a.toNat - b.toNat) by omega,
        Nat.add_mod_left]
      exact Nat.mod_eq_of_lt (by omega)
    rw [heq] at hn
    exact U256.toNat_inj a b (by omega)
  · have hlt : (2 ^ 256 + a.toNat - b.toNat) % 2 ^ 256 = 2 ^ 256 + a.toNat - b.toNat :=
      Nat.mod_eq_of_lt (by omega)
    rw [hlt] at hn
    omega

theorem u256_sub_eq_zero_iff_eq {a b : U256} : a - b = 0 ↔ a = b :=
  ⟨u256_sub_eq_zero, fun h => by
    subst h
    apply U256.toNat_inj
    rw [U256.toNat_sub, U256.toNat_zero, Nat.lowBits,
      show 2 ^ 256 + a.toNat - a.toNat = 2 ^ 256 by omega, Nat.mod_self]⟩

private theorem mask160_parts :
    mask160.1.1 = 0 ∧ mask160.1.2 = 0xffffffff ∧
      mask160.2.1 = 0xffffffffffffffff ∧ mask160.2.2 = 0xffffffffffffffff :=
  ⟨by decide, by decide, by decide, by decide⟩

theorem mask160_and_toAddress_toU256 (x : U256) :
    (x &&& mask160) = x.toAddress.toU256 := by
  rcases x with ⟨⟨hi1, hi0⟩, ⟨lo1, lo0⟩⟩
  rcases mask160_parts with ⟨hm1, hm2, hm3, hm4⟩
  have h1 : hi1 &&& mask160.1.1 = 0 := by
    rw [hm1, ← UInt64.toNat_inj]
    simp only [UInt64.toNat_and, UInt64.toNat_zero, Nat.and_zero]
  have h2 : hi0 &&& mask160.1.2 = hi0.toUInt32.toUInt64 := by
    rw [hm2, ← UInt64.toNat_inj, toUInt64_toUInt32, UInt64.toNat_and, UInt64.toNat_mod,
      show (0xffffffff : UInt64).toNat = 2 ^ 32 - 1 from rfl,
      show (4294967296 : UInt64).toNat = 2 ^ 32 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  have h3 : lo1 &&& mask160.2.1 = lo1 := by
    rw [hm3, ← UInt64.toNat_inj, UInt64.toNat_and,
      show (0xffffffffffffffff : UInt64).toNat = 2 ^ 64 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_eq_of_lt lo1.toBitVec.isLt
  have h4 : lo0 &&& mask160.2.2 = lo0 := by
    rw [hm4, ← UInt64.toNat_inj, UInt64.toNat_and,
      show (0xffffffffffffffff : UInt64).toNat = 2 ^ 64 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_eq_of_lt lo0.toBitVec.isLt
  exact Prod.ext (Prod.ext h1 h2) (Prod.ext h3 h4)

private theorem u256_and_comm (a b : U256) : a &&& b = b &&& a := by
  rcases a with ⟨⟨a1, a2⟩, ⟨a3, a4⟩⟩
  rcases b with ⟨⟨b1, b2⟩, ⟨b3, b4⟩⟩
  exact Prod.ext
    (Prod.ext (UInt64.and_comm a1 b1) (UInt64.and_comm a2 b2))
    (Prod.ext (UInt64.and_comm a3 b3) (UInt64.and_comm a4 b4))

theorem u256_toAddress_of_and_mask160 {x : U256} (h : x = x &&& mask160) :
    x.toAddress.toU256 = x := by
  rw [← mask160_and_toAddress_toU256 x, ← h]

theorem mask160_and_toAddress (x : U256) :
    (x &&& mask160).toAddress = x.toAddress := by
  rw [mask160_and_toAddress_toU256, toAddress_toU256]

theorem wordAddr_eq_toAddress (x : U256) :
    wordAddr x.toNat = x.toAddress := by
  have hmod : (x &&& mask160).toNat = x.toNat % 2 ^ 160 := by
    rw [mask160_and_toAddress_toU256]
    rcases x with ⟨⟨hi1, hi0⟩, lo⟩
    have hhi0 : hi0.toNat < 2 ^ 64 := hi0.toBitVec.isLt
    have hlo : lo.toNat < 2 ^ 128 := U128.toNat_lt
    have hx_lhs : (Address.toU256 (U256.toAddress ((hi1, hi0), lo))).toNat =
        (hi0.toNat % 2 ^ 32) * 2 ^ 128 + lo.toNat := by
      change ((((0 : UInt64).toNat <<< 64 ||| hi0.toUInt32.toUInt64.toNat) <<< 128) ||| lo.toNat) = _
      rw [UInt64.toNat_zero, Nat.zero_shiftLeft, Nat.zero_or, toUInt64_toUInt32, UInt64.toNat_mod,
        show (4294967296 : UInt64).toNat = 2 ^ 32 from rfl,
        ← Nat.shiftLeft_add_eq_or_of_lt hlo, Nat.shiftLeft_eq]
    have hx_rhs : U256.toNat ((hi1, hi0), lo) =
        (hi1.toNat * 2 ^ 64 + hi0.toNat) * 2 ^ 128 + lo.toNat := by
      change (((hi1.toNat <<< 64 ||| hi0.toNat) <<< 128) ||| lo.toNat) = _
      rw [← Nat.shiftLeft_add_eq_or_of_lt hhi0, ← Nat.shiftLeft_add_eq_or_of_lt hlo,
        Nat.shiftLeft_eq, Nat.shiftLeft_eq]
    have hdiv : hi0.toNat = (hi0.toNat / 2 ^ 32) * 2 ^ 32 + hi0.toNat % 2 ^ 32 :=
      (Nat.div_add_mod' _ _).symm
    have hrewrite :
        (hi1.toNat * 2 ^ 64 + hi0.toNat) * 2 ^ 128 + lo.toNat =
          (hi1.toNat * 2 ^ 32 + hi0.toNat / 2 ^ 32) * 2 ^ 160 +
            (hi0.toNat % 2 ^ 32 * 2 ^ 128 + lo.toNat) := by
      nth_rw 1 [hdiv]
      ring
    have hlt_low : hi0.toNat % 2 ^ 32 * 2 ^ 128 + lo.toNat < 2 ^ 160 := by
      have hmod32 : hi0.toNat % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
      omega
    rw [hx_lhs, hx_rhs, hrewrite, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hlt_low]
  have h160 : bits x.toNat 0 160 = (x &&& mask160).toNat := by
    unfold bits
    rw [Nat.pow_zero, Nat.div_one, hmod]
  unfold wordAddr
  rw [h160, toU256_toNat, mask160_and_toAddress_toU256, toAddress_toU256]

theorem v4_syncedCurrency_eq_tload (w : World) :
    V4.syncedCurrency w =
      ((w.transientStorage.getD manager .empty).get syncedCurrencySlotU256).toAddress := by
  unfold V4.syncedCurrency Blanc.Chain.tload
  rw [← syncedCurrencySlotU256_eq]
  exact wordAddr_eq_toAddress _

theorem v4_syncedReserve_eq_tload (w : World) :
    V4.syncedReserve w =
      ((w.transientStorage.getD manager .empty).get syncedReserveSlotU256).toNat := by
  unfold V4.syncedReserve Blanc.Chain.tload
  rw [← syncedReserveSlotU256_eq]

theorem v4_unlocked_eq_tload (w : World) :
    V4.Unlocked w ↔ (w.transientStorage.getD manager .empty).get unlockedSlotU256 ≠ 0 := by
  unfold V4.Unlocked Blanc.Chain.tload
  rw [← unlockedSlotU256_eq]
  refine ⟨fun h h0 => h (by rw [h0]; rfl), fun h h0 => h ?_⟩
  have hnat := congrArg Nat.toU256 h0
  rw [toU256_toNat] at hnat
  exact hnat

theorem deltaSlotU256_eq_v4 (target currency : Address) :
    deltaSlotU256 target.toU256 currency.toU256 =
      (keccakN (V4.deltaPre target currency)).toU256 := by
  unfold deltaSlotU256 V4.deltaPre Blanc.Chain.addrWord Blanc.Chain.keccakN
  rw [mask160_and_toAddress_toU256, mask160_and_toAddress_toU256,
    toAddress_toU256, toAddress_toU256, toU256_toNat]

theorem tokenReader_bal_eq_of_storage_eq {tok : Address} (R : Token.Reader tok)
    {w₁ w₂ : World}
    (h : ∀ a k, (w₁.state.get a).storage.get k = (w₂.state.get a).storage.get k) :
    R.bal w₁ manager = R.bal w₂ manager :=
  congrFun (R.loc w₁ w₂ (fun a _ k => h a k)) manager

/-! ### Part B: `Memory` helpers and `SFunc.RunP (StepIn T)` stepping combinators -/

theorem Memory.byteEq_write_congr {m₁ m₂ : Memory} (h : m₁.ByteEq m₂) (i : Nat) (bs : Bytes) :
    (m₁.write i bs).ByteEq (m₂.write i bs) := by
  intro j
  rw [Memory.byteAt_write, Memory.byteAt_write]
  split
  · rfl
  · exact h j

theorem Memory.read_eq_of_byteEq' {m₁ m₂ : Memory} (h : m₁.ByteEq m₂) (i sz : Nat) :
    (m₁.read i sz).1 = (m₂.read i sz).1 :=
  Memory.read_eq_of_agreeOn (h.agreeOn i (i + sz))

theorem Memory.wordAt_write_take32 (m : Memory) (oi : Nat) (out : Bytes)
    (hout : 32 ≤ out.length) :
    (m.write oi (out.take 32)).wordAt oi = Bytes.toU256 (out.take 32) := by
  unfold Memory.wordAt
  have hlen : (out.take 32).length = 32 := by rw [List.length_take]; omega
  nth_rw 2 [← hlen]
  rw [Memory.read_write_exact]

/-- Outcome obligation for internal callees: asserts `P` on `.returned s'`, rejects
`.halted (.finished _ _)` as unreachable, and vacuously accepts revert/halt exits. -/
def ReturnsPred (P : Frame.State → Prop) : Outcome → Prop
  | .returned s' => P s'
  | .halted (.finished _ _) => False
  | .halted _ => True

/-- Outcome obligation for top-level entries stopping via `STOP`/`RETURN`. -/
def FinishedPred (P : Bytes → Frame.State → Prop) : Outcome → Prop
  | .halted (.finished out s') => P out s'
  | .returned _ => False
  | .halted _ => True

theorem HaltOp.run_revert_ne_finished {ctx : CallContext} {s : Frame.State} {out : Bytes}
    {s' : Frame.State} (h : HaltOp.run ctx s .revert = .ok (.finished out s')) : False := by
  dsimp only [HaltOp.run, Frame.Exit.catchHalt] at h
  split at h
  · cases h
  · rename_i heq
    cases h
    simp only [bind, Except.bind, pure, Except.pure] at heq
    split at heq
    · cases heq
    · split at heq
      · cases heq
      · split at heq
        · cases heq
        · exact absurd (Except.ok.inj (Except.ok.inj heq)) (by intro hf; cases hf)

theorem runp_last_revert_ret {T : Frame.Run.Node} {ctx : CallContext} {s : Frame.State}
    {o : Outcome} {P : Frame.State → Prop}
    (hs : SFunc.RunP (StepIn T) cert.prog ctx s (.last .revert) o) :
    ReturnsPred P o := by
  cases hs with
  | @last _ _ e h =>
    cases e with
    | finished _ _ => exact absurd h HaltOp.run_revert_ne_finished
    | reverted _ _ => trivial
    | halted _ _ => trivial

theorem runp_last_revert_fin {T : Frame.Run.Node} {ctx : CallContext} {s : Frame.State}
    {o : Outcome} {P : Bytes → Frame.State → Prop}
    (hs : SFunc.RunP (StepIn T) cert.prog ctx s (.last .revert) o) :
    FinishedPred P o := by
  cases hs with
  | @last _ _ e h =>
    cases e with
    | finished _ _ => exact absurd h HaltOp.run_revert_ne_finished
    | reverted _ _ => trivial
    | halted _ _ => trivial

theorem runp_last_stop {T : Frame.Run.Node} {ctx : CallContext} {s : Frame.State}
    {o : Outcome} {P : Bytes → Frame.State → Prop}
    (hp : P [] s)
    (hs : SFunc.RunP (StepIn T) cert.prog ctx s (.last .stop) o) :
    FinishedPred P o := by
  cases hs with
  | last h =>
    simp only [HaltOp.run, Except.ok.injEq] at h
    subst h
    exact hp

/-- Syntactic check that an `SFunc` block contains only straight-line steps leading to `REVERT`. -/
def sfuncIsRevertOnly : SFunc → Bool
  | .last .revert => true
  | .dest f => sfuncIsRevertOnly f
  | .next _ f => sfuncIsRevertOnly f
  | .pcAt _ f => sfuncIsRevertOnly f
  | .branch f g => sfuncIsRevertOnly f && sfuncIsRevertOnly g
  | _ => false

theorem runp_revertOnly_ret {T : Frame.Run.Node} {ctx : CallContext} {s : Frame.State}
    {f : SFunc} {o : Outcome} {P : Frame.State → Prop}
    (hrev : sfuncIsRevertOnly f = true)
    (hs : SFunc.RunP (StepIn T) cert.prog ctx s f o) :
    ReturnsPred P o := by
  induction f generalizing s o with
  | last l =>
    cases l with
    | revert => exact runp_last_revert_ret hs
    | stop | return_ | selfdestruct => cases hrev
  | dest f' ih =>
    cases hs with
    | dest _ hs' => exact ih hrev hs'
  | next _ f' ih =>
    cases hs with
    | next _ hs' => exact ih hrev hs'
  | pcAt _ f' ih =>
    cases hs with
    | pcAt _ _ hs' => exact ih hrev hs'
  | branch f₁ f₂ ih₁ ih₂ =>
    simp only [sfuncIsRevertOnly, Bool.and_eq_true] at hrev
    cases hs with
    | zero _ _ hs' => exact ih₁ hrev.1 hs'
    | succ _ _ _ _ hs' => exact ih₂ hrev.2 hs'
  | branchTo _ _ | jump _ | ret | callNext _ _ | undefined =>
    cases hrev

theorem HaltOp.run_return_finished {ctx : CallContext} {s : Frame.State} {oi os : U256}
    {rest : List U256} {out : Bytes} {s' : Frame.State}
    (hst : s.stack = oi :: os :: rest)
    (h : HaltOp.run ctx s .return_ = .ok (.finished out s')) :
    out = (s.memory.read oi.toNat os.toNat).1 ∧ s'.world = s.world := by
  dsimp only [HaltOp.run, Frame.Exit.catchHalt] at h
  split at h
  · cases h
  · rename_i heq
    cases h
    simp only [bind, Except.bind, pure, Except.pure, Frame.State.popToNat,
      Frame.State.liftMachineValue, Frame.State.withMachine, Machine.popToNat, Machine.pop] at heq
    have hm_stk : s.machine.stack = oi :: os :: rest := hst
    rw [hm_stk] at heq
    dsimp only at heq
    cases hcg : Frame.State.chargeGas _ {
        s with machine := { s.machine with stack := rest } } with
    | error _ => rw [hcg] at heq; cases heq
    | ok s₃ =>
      rw [hcg] at heq
      obtain ⟨m, hm_cg, hm_eq⟩ := liftMachine_ok hcg
      dsimp only [Machine.chargeGas] at hm_cg
      split at hm_cg
      · cases hm_cg
      · cases hm_cg
        rw [hm_eq] at heq
        dsimp only [Frame.State.readMemory, Machine.readMemory, Frame.State.withMachine] at heq
        cases heq
        exact ⟨rfl, rfl⟩

theorem runp_last_return_fin {T : Frame.Run.Node} {ctx : CallContext} {s : Frame.State}
    {oi os : U256} {rest : List U256} {mem : Memory} {w0 : World} {o : Outcome}
    {P : Bytes → Frame.State → Prop}
    (hp : ∀ s', s'.world = w0 → P (mem.read oi.toNat os.toNat).1 s')
    (hs : SFunc.RunP (StepIn T) cert.prog ctx s (.last .return_) o)
    (hst : s.stack = oi :: os :: rest) (hm : s.memory.ByteEq mem) (hw : s.world = w0) :
    FinishedPred P o := by
  cases hs with
  | @last _ _ e h =>
    cases e with
    | finished out s' =>
      obtain ⟨hout, hw'⟩ := HaltOp.run_return_finished hst h
      rw [hout, Memory.read_eq_of_byteEq' hm]
      exact hp _ (hw'.trans hw)
    | reverted _ _ => trivial
    | halted _ _ => trivial

theorem runp_revertOnly_fin {T : Frame.Run.Node} {ctx : CallContext} {s : Frame.State}
    {f : SFunc} {o : Outcome} {P : Bytes → Frame.State → Prop}
    (hrev : sfuncIsRevertOnly f = true)
    (hs : SFunc.RunP (StepIn T) cert.prog ctx s f o) :
    FinishedPred P o := by
  induction f generalizing s o with
  | last l =>
    cases l with
    | revert => exact runp_last_revert_fin hs
    | stop | return_ | selfdestruct => cases hrev
  | dest f' ih =>
    cases hs with
    | dest _ hs' => exact ih hrev hs'
  | next _ f' ih =>
    cases hs with
    | next _ hs' => exact ih hrev hs'
  | pcAt _ f' ih =>
    cases hs with
    | pcAt _ _ hs' => exact ih hrev hs'
  | branch f₁ f₂ ih₁ ih₂ =>
    simp only [sfuncIsRevertOnly, Bool.and_eq_true] at hrev
    cases hs with
    | zero _ _ hs' => exact ih₁ hrev.1 hs'
    | succ _ _ _ _ hs' => exact ih₂ hrev.2 hs'
  | branchTo _ _ | jump _ | ret | callNext _ _ | undefined =>
    cases hrev

theorem runp_ret {T : Frame.Run.Node} {ctx : CallContext} {s : Frame.State}
    {d : U256} {rest : List U256} {mem : Memory} {w0 : World} {o : Outcome}
    {P : Frame.State → Prop}
    (hs : SFunc.RunP (StepIn T) cert.prog ctx s .ret o)
    (hst : s.stack = d :: rest) (hmem : s.memory.ByteEq mem) (hw : s.world = w0)
    (hp : ∀ s', s'.stack = rest → s'.memory.ByteEq mem → s'.world = w0 → P s') :
    ReturnsPred P o := by
  cases hs with
  | ret d' pb =>
    have hst' := pb.stack_eq
    rw [hst, List.singleton_append] at hst'
    have hs1 : _ := (List.cons.inj hst').2.symm
    have hm1 : _ := fun j => (congrArg (fun m => m.byteAt j) pb.memory_eq).trans (hmem j)
    exact hp _ hs1 hm1 (pb.world_eq.trans hw)

theorem runp_dest {T : Frame.Run.Node} {ctx : CallContext} {s : Frame.State} {f : SFunc}
    {st : List U256} {mem : Memory} {w0 : World} {o : Outcome} {Q : Outcome → Prop}
    (hs : SFunc.RunP (StepIn T) cert.prog ctx s (.dest f) o)
    (hst : s.stack = st) (hmem : s.memory.ByteEq mem) (hw : s.world = w0)
    (k : ∀ s', SFunc.RunP (StepIn T) cert.prog ctx s' f o → s'.stack = st →
      s'.memory.ByteEq mem → s'.world = w0 → Q o) :
    Q o := by
  cases hs with
  | dest burn hs' =>
    have hm1 : _ := fun j => (congrArg (fun m => m.byteAt j) burn.memory_eq).trans (hmem j)
    exact k _ hs' (burn.stack_eq.trans hst) hm1 (burn.world_eq.trans hw)

theorem runp_branch {T : Frame.Run.Node} {ctx : CallContext} {s : Frame.State} {f g : SFunc}
    {d w : U256} {rest : List U256} {mem : Memory} {w0 : World} {o : Outcome} {Q : Outcome → Prop}
    (hs : SFunc.RunP (StepIn T) cert.prog ctx s (.branch f g) o)
    (hst : s.stack = d :: w :: rest) (hmem : s.memory.ByteEq mem) (hw : s.world = w0)
    (kz : ∀ s', w = 0 → SFunc.RunP (StepIn T) cert.prog ctx s' f o → s'.stack = rest →
      s'.memory.ByteEq mem → s'.world = w0 → Q o)
    (knz : ∀ s', w ≠ 0 → SFunc.RunP (StepIn T) cert.prog ctx s' g o → s'.stack = rest →
      s'.memory.ByteEq mem → s'.world = w0 → Q o) :
    Q o := by
  cases hs with
  | zero d' pb hs' =>
    have hpb := pb.stack_eq
    rw [hst] at hpb
    obtain ⟨_, hwr⟩ := List.cons.inj hpb
    obtain ⟨hw0, hstk⟩ := List.cons.inj hwr
    have hm1 : _ := fun j => (congrArg (fun m => m.byteAt j) pb.memory_eq).trans (hmem j)
    exact kz _ hw0 hs' hstk.symm hm1 (pb.world_eq.trans hw)
  | succ d' w' hnz pb hs' =>
    have hpb := pb.stack_eq
    rw [hst] at hpb
    obtain ⟨_, hwr⟩ := List.cons.inj hpb
    obtain ⟨hw', hstk⟩ := List.cons.inj hwr
    have hm1 : _ := fun j => (congrArg (fun m => m.byteAt j) pb.memory_eq).trans (hmem j)
    exact knz _ (by rw [hw']; exact hnz) hs' hstk.symm hm1 (pb.world_eq.trans hw)

theorem runp_branchTo {T : Frame.Run.Node} {ctx : CallContext} {s : Frame.State}
    {f : SFunc} {kIdx : Nat} {d w : U256} {rest : List U256} {mem : Memory} {w0 : World}
    {o : Outcome} {Q : Outcome → Prop}
    (hs : SFunc.RunP (StepIn T) cert.prog ctx s (.branchTo f kIdx) o)
    (hst : s.stack = d :: w :: rest) (hmem : s.memory.ByteEq mem) (hw : s.world = w0)
    (kz : ∀ s', w = 0 → SFunc.RunP (StepIn T) cert.prog ctx s' f o → s'.stack = rest →
      s'.memory.ByteEq mem → s'.world = w0 → Q o)
    (knz : ∀ s' g, w ≠ 0 → cert.prog[kIdx]? = some g →
      SFunc.RunP (StepIn T) cert.prog ctx s' g o → s'.stack = rest →
      s'.memory.ByteEq mem → s'.world = w0 → Q o) :
    Q o := by
  cases hs with
  | toZero d' pb hs' =>
    have hpb := pb.stack_eq
    rw [hst] at hpb
    obtain ⟨_, hwr⟩ := List.cons.inj hpb
    obtain ⟨hw0, hstk⟩ := List.cons.inj hwr
    have hm1 : _ := fun j => (congrArg (fun m => m.byteAt j) pb.memory_eq).trans (hmem j)
    exact kz _ hw0 hs' hstk.symm hm1 (pb.world_eq.trans hw)
  | toSucc d' w' hnz hg pb hs' =>
    have hpb := pb.stack_eq
    rw [hst] at hpb
    obtain ⟨_, hwr⟩ := List.cons.inj hpb
    obtain ⟨hw', hstk⟩ := List.cons.inj hwr
    have hm1 : _ := fun j => (congrArg (fun m => m.byteAt j) pb.memory_eq).trans (hmem j)
    exact knz _ _ (by rw [hw']; exact hnz) hg hs' hstk.symm hm1 (pb.world_eq.trans hw)

theorem runp_jump {T : Frame.Run.Node} {ctx : CallContext} {s : Frame.State}
    {jIdx : Nat} {d : U256} {rest : List U256} {mem : Memory} {w0 : World}
    {o : Outcome} {Q : Outcome → Prop}
    (hs : SFunc.RunP (StepIn T) cert.prog ctx s (.jump jIdx) o)
    (hst : s.stack = d :: rest) (hmem : s.memory.ByteEq mem) (hw : s.world = w0)
    (k : ∀ s' g, cert.prog[jIdx]? = some g → SFunc.RunP (StepIn T) cert.prog ctx s' g o →
      s'.stack = rest → s'.memory.ByteEq mem → s'.world = w0 → Q o) :
    Q o := by
  cases hs with
  | jump d' hg pb hs' =>
    have hpb := pb.stack_eq
    rw [hst, List.singleton_append] at hpb
    have hs1 : _ := (List.cons.inj hpb).2.symm
    have hm1 : _ := fun j => (congrArg (fun m => m.byteAt j) pb.memory_eq).trans (hmem j)
    exact k _ _ hg hs' hs1 hm1 (pb.world_eq.trans hw)

theorem runp_callNext_ret {T : Frame.Run.Node} {ctx : CallContext} {s : Frame.State}
    {kIdx : Nat} {f : SFunc} {d : U256} {rest : List U256} {mem : Memory} {w0 : World}
    {o : Outcome} {Pc : Frame.State → Frame.State → Prop} {Q : Frame.State → Prop}
    (hs : SFunc.RunP (StepIn T) cert.prog ctx s (.callNext kIdx f) o)
    (hst : s.stack = d :: rest) (hmem : s.memory.ByteEq mem) (hw : s.world = w0)
    (hcallee : ∀ s₁ g o_k, cert.prog[kIdx]? = some g → s₁.stack = rest → s₁.memory.ByteEq mem →
      s₁.world = w0 → SFunc.RunP (StepIn T) cert.prog ctx s₁ g o_k → ReturnsPred (Pc s₁) o_k)
    (hcont : ∀ s₁ s₂, s₁.stack = rest → s₁.memory.ByteEq mem → s₁.world = w0 →
      Pc s₁ s₂ → SFunc.RunP (StepIn T) cert.prog ctx s₂ f o → ReturnsPred Q o) :
    ReturnsPred Q o := by
  cases hs with
  | @callHalt _ _ e _ _ _ d' hg pb hs' =>
    have hpb := pb.stack_eq
    rw [hst, List.singleton_append] at hpb
    have hs1 : _ := (List.cons.inj hpb).2.symm
    have hm1 : _ := fun j => (congrArg (fun m => m.byteAt j) pb.memory_eq).trans (hmem j)
    have hr := hcallee _ _ (.halted e) hg hs1 hm1 (pb.world_eq.trans hw) hs'
    cases e with
    | finished _ _ => exact False.elim hr
    | reverted _ _ => trivial
    | halted _ _ => trivial
  | callRet d' hg pb hs1 hs2 =>
    have hpb := pb.stack_eq
    rw [hst, List.singleton_append] at hpb
    have hs' : _ := (List.cons.inj hpb).2.symm
    have hm1 : _ := fun j => (congrArg (fun m => m.byteAt j) pb.memory_eq).trans (hmem j)
    have hw1 : _ := pb.world_eq.trans hw
    have hpc := hcallee _ _ (.returned _) hg hs' hm1 hw1 hs1
    exact hcont _ _ hs' hm1 hw1 hpc hs2

theorem runp_callNext_fin {T : Frame.Run.Node} {ctx : CallContext} {s : Frame.State}
    {kIdx : Nat} {f : SFunc} {d : U256} {rest : List U256} {mem : Memory} {w0 : World}
    {o : Outcome} {Pc : Frame.State → Frame.State → Prop} {Q : Bytes → Frame.State → Prop}
    (hs : SFunc.RunP (StepIn T) cert.prog ctx s (.callNext kIdx f) o)
    (hst : s.stack = d :: rest) (hmem : s.memory.ByteEq mem) (hw : s.world = w0)
    (hcallee : ∀ s₁ g o_k, cert.prog[kIdx]? = some g → s₁.stack = rest → s₁.memory.ByteEq mem →
      s₁.world = w0 → SFunc.RunP (StepIn T) cert.prog ctx s₁ g o_k → ReturnsPred (Pc s₁) o_k)
    (hcont : ∀ s₁ s₂, s₁.stack = rest → s₁.memory.ByteEq mem → s₁.world = w0 →
      Pc s₁ s₂ → SFunc.RunP (StepIn T) cert.prog ctx s₂ f o → FinishedPred Q o) :
    FinishedPred Q o := by
  cases hs with
  | @callHalt _ _ e _ _ _ d' hg pb hs' =>
    have hpb := pb.stack_eq
    rw [hst, List.singleton_append] at hpb
    have hs1 : _ := (List.cons.inj hpb).2.symm
    have hm1 : _ := fun j => (congrArg (fun m => m.byteAt j) pb.memory_eq).trans (hmem j)
    have hr := hcallee _ _ (.halted e) hg hs1 hm1 (pb.world_eq.trans hw) hs'
    cases e with
    | finished _ _ => exact False.elim hr
    | reverted _ _ => trivial
    | halted _ _ => trivial
  | callRet d' hg pb hs1 hs2 =>
    have hpb := pb.stack_eq
    rw [hst, List.singleton_append] at hpb
    have hs' : _ := (List.cons.inj hpb).2.symm
    have hm1 : _ := fun j => (congrArg (fun m => m.byteAt j) pb.memory_eq).trans (hmem j)
    have hw1 : _ := pb.world_eq.trans hw
    have hpc := hcallee _ _ (.returned _) hg hs' hm1 hw1 hs1
    exact hcont _ _ hs' hm1 hw1 hpc hs2

theorem runp_push {T : Frame.Run.Node} {ctx : CallContext} {s : Frame.State}
    {bs : Bytes} {hb : bs.length ≤ 32} {f : SFunc} {st : List U256} {mem : Memory} {w0 : World}
    {o : Outcome} {Q : Outcome → Prop}
    (hs : SFunc.RunP (StepIn T) cert.prog ctx s (.next (.push bs hb) f) o)
    (hst : s.stack = st) (hmem : s.memory.ByteEq mem) (hw : s.world = w0)
    (k : ∀ s', SFunc.RunP (StepIn T) cert.prog ctx s' f o → s'.stack = bs.toU256 :: st →
      s'.memory.ByteEq mem → s'.world = w0 → Q o) :
    Q o := by
  cases hs with
  | next hstep hs' =>
    obtain ⟨hst', hm', hw'⟩ := step_push hstep.run
    rw [hst] at hst'
    exact k _ hs' hst' (fun j => (congrArg (fun m => m.byteAt j) hm').trans (hmem j)) (hw'.trans hw)

theorem runp_dup {T : Frame.Run.Node} {ctx : CallContext} {s : Frame.State}
    {i : Fin 16} {f : SFunc} {st : List U256} {v : U256} {mem : Memory} {w0 : World}
    {o : Outcome} {Q : Outcome → Prop}
    (hs : SFunc.RunP (StepIn T) cert.prog ctx s (.next (.plain (.dup i)) f) o)
    (hst : s.stack = st) (hv : st[i.val]? = some v) (hmem : s.memory.ByteEq mem) (hw : s.world = w0)
    (k : ∀ s', SFunc.RunP (StepIn T) cert.prog ctx s' f o → s'.stack = v :: st →
      s'.memory.ByteEq mem → s'.world = w0 → Q o) :
    Q o := by
  cases hs with
  | next hstep hs' =>
    obtain ⟨hst', hm', hw'⟩ := step_dup (hst ▸ hv) hstep.run
    rw [hst] at hst'
    exact k _ hs' hst' (fun j => (congrArg (fun m => m.byteAt j) hm').trans (hmem j)) (hw'.trans hw)

theorem runp_swap {T : Frame.Run.Node} {ctx : CallContext} {s : Frame.State}
    {i : Fin 16} {f : SFunc} {x y : U256} {xs : List U256} {mem : Memory} {w0 : World}
    {o : Outcome} {Q : Outcome → Prop}
    (hs : SFunc.RunP (StepIn T) cert.prog ctx s (.next (.plain (.swap i)) f) o)
    (hst : s.stack = x :: xs) (hy : xs[i.val]? = some y) (hmem : s.memory.ByteEq mem) (hw : s.world = w0)
    (k : ∀ s', SFunc.RunP (StepIn T) cert.prog ctx s' f o → s'.stack = y :: xs.set i.val x →
      s'.memory.ByteEq mem → s'.world = w0 → Q o) :
    Q o := by
  cases hs with
  | next hstep hs' =>
    obtain ⟨hst', hm', hw'⟩ := step_swap hst hy hstep.run
    exact k _ hs' hst' (fun j => (congrArg (fun m => m.byteAt j) hm').trans (hmem j)) (hw'.trans hw)

theorem runp_pop {T : Frame.Run.Node} {ctx : CallContext} {s : Frame.State}
    {f : SFunc} {x : U256} {rest : List U256} {mem : Memory} {w0 : World}
    {o : Outcome} {Q : Outcome → Prop}
    (hs : SFunc.RunP (StepIn T) cert.prog ctx s (.next (.plain .pop) f) o)
    (hst : s.stack = x :: rest) (hmem : s.memory.ByteEq mem) (hw : s.world = w0)
    (k : ∀ s', SFunc.RunP (StepIn T) cert.prog ctx s' f o → s'.stack = rest →
      s'.memory.ByteEq mem → s'.world = w0 → Q o) :
    Q o := by
  cases hs with
  | next hstep hs' =>
    obtain ⟨hst', hm', hw'⟩ := step_pop hst hstep.run
    exact k _ hs' hst' (fun j => (congrArg (fun m => m.byteAt j) hm').trans (hmem j)) (hw'.trans hw)

theorem runp_unary {T : Frame.Run.Node} {ctx : CallContext} {s : Frame.State}
    {op : PlainOp} {fn : U256 → U256} {cost : Nat}
    (hf : PlainOp.family op = .word (.unary fn cost))
    {f : SFunc} {x : U256} {rest : List U256} {mem : Memory} {w0 : World}
    {o : Outcome} {Q : Outcome → Prop}
    (hs : SFunc.RunP (StepIn T) cert.prog ctx s (.next (.plain op) f) o)
    (hst : s.stack = x :: rest) (hmem : s.memory.ByteEq mem) (hw : s.world = w0)
    (k : ∀ s', SFunc.RunP (StepIn T) cert.prog ctx s' f o → s'.stack = fn x :: rest →
      s'.memory.ByteEq mem → s'.world = w0 → Q o) :
    Q o := by
  cases hs with
  | next hstep hs' =>
    obtain ⟨hst', hm', hw'⟩ := step_unary hf hst hstep.run
    exact k _ hs' hst' (fun j => (congrArg (fun m => m.byteAt j) hm').trans (hmem j)) (hw'.trans hw)

theorem runp_binary {T : Frame.Run.Node} {ctx : CallContext} {s : Frame.State}
    {op : PlainOp} {fn : U256 → U256 → U256} {cost : Nat}
    (hf : PlainOp.family op = .word (.binary fn cost))
    {f : SFunc} {x y : U256} {rest : List U256} {mem : Memory} {w0 : World}
    {o : Outcome} {Q : Outcome → Prop}
    (hs : SFunc.RunP (StepIn T) cert.prog ctx s (.next (.plain op) f) o)
    (hst : s.stack = x :: y :: rest) (hmem : s.memory.ByteEq mem) (hw : s.world = w0)
    (k : ∀ s', SFunc.RunP (StepIn T) cert.prog ctx s' f o → s'.stack = fn x y :: rest →
      s'.memory.ByteEq mem → s'.world = w0 → Q o) :
    Q o := by
  cases hs with
  | next hstep hs' =>
    obtain ⟨hst', hm', hw'⟩ := step_binary hf hst hstep.run
    exact k _ hs' hst' (fun j => (congrArg (fun m => m.byteAt j) hm').trans (hmem j)) (hw'.trans hw)

theorem runp_binary_shift {T : Frame.Run.Node} {ctx : CallContext} {s : Frame.State}
    {op : PlainOp} {fn : U256 → U256 → U256} {cost : Nat}
    (hf : PlainOp.family op = .word { WordRow.binary fn cost with available := OpcodeRules.shifts })
    {f : SFunc} {x y : U256} {rest : List U256} {mem : Memory} {w0 : World}
    {o : Outcome} {Q : Outcome → Prop}
    (hs : SFunc.RunP (StepIn T) cert.prog ctx s (.next (.plain op) f) o)
    (hst : s.stack = x :: y :: rest) (hmem : s.memory.ByteEq mem) (hw : s.world = w0)
    (k : ∀ s', SFunc.RunP (StepIn T) cert.prog ctx s' f o → s'.stack = fn x y :: rest →
      s'.memory.ByteEq mem → s'.world = w0 → Q o) :
    Q o := by
  cases hs with
  | next hstep hs' =>
    obtain ⟨hst', hm', hw'⟩ := step_binary_shift hf hst hstep.run
    exact k _ hs' hst' (fun j => (congrArg (fun m => m.byteAt j) hm').trans (hmem j)) (hw'.trans hw)

theorem runp_mload {T : Frame.Run.Node} {ctx : CallContext} {s : Frame.State}
    {f : SFunc} {i : U256} {rest : List U256} {mem : Memory} {w0 : World}
    {o : Outcome} {Q : Outcome → Prop}
    (hs : SFunc.RunP (StepIn T) cert.prog ctx s (.next (.plain .mload) f) o)
    (hst : s.stack = i :: rest) (hmem : s.memory.ByteEq mem) (hw : s.world = w0)
    (k : ∀ s', SFunc.RunP (StepIn T) cert.prog ctx s' f o → s'.stack = mem.wordAt i.toNat :: rest →
      s'.memory.ByteEq mem → s'.world = w0 → Q o) :
    Q o := by
  cases hs with
  | next hstep hs' =>
    obtain ⟨hst', hm', hw'⟩ := step_mload hst hstep.run
    rw [Memory.wordAt_eq_of_byteEq hmem] at hst'
    exact k _ hs' hst' (fun j => (hm' j).trans (hmem j)) (hw'.trans hw)

theorem runp_mstore {T : Frame.Run.Node} {ctx : CallContext} {s : Frame.State}
    {f : SFunc} {i x : U256} {rest : List U256} {mem : Memory} {w0 : World}
    {o : Outcome} {Q : Outcome → Prop}
    (hs : SFunc.RunP (StepIn T) cert.prog ctx s (.next (.plain .mstore) f) o)
    (hst : s.stack = i :: x :: rest) (hmem : s.memory.ByteEq mem) (hw : s.world = w0)
    (k : ∀ s', SFunc.RunP (StepIn T) cert.prog ctx s' f o → s'.stack = rest →
      s'.memory.ByteEq (mem.write i.toNat x.toBytes) → s'.world = w0 → Q o) :
    Q o := by
  cases hs with
  | next hstep hs' =>
    obtain ⟨hst', hm', hw'⟩ := step_mstore hst hstep.run
    exact k _ hs' hst'
      (fun j => (congrArg (fun m => m.byteAt j) hm').trans
        (Memory.byteEq_write_congr hmem i.toNat x.toBytes j)) (hw'.trans hw)

theorem runp_keccak256 {T : Frame.Run.Node} {ctx : CallContext} {s : Frame.State}
    {f : SFunc} {i sz : U256} {rest : List U256} {mem : Memory} {w0 : World}
    {o : Outcome} {Q : Outcome → Prop}
    (hs : SFunc.RunP (StepIn T) cert.prog ctx s (.next (.plain .keccak256) f) o)
    (hst : s.stack = i :: sz :: rest) (hmem : s.memory.ByteEq mem) (hw : s.world = w0)
    (k : ∀ s', SFunc.RunP (StepIn T) cert.prog ctx s' f o →
      s'.stack = (mem.read i.toNat sz.toNat).1.keccak :: rest →
      s'.memory.ByteEq mem → s'.world = w0 → Q o) :
    Q o := by
  cases hs with
  | next hstep hs' =>
    obtain ⟨hst', hm', hw'⟩ := step_keccak256 hst hstep.run
    rw [Memory.read_eq_of_byteEq' hmem] at hst'
    exact k _ hs' hst' (fun j => (hm' j).trans (hmem j)) (hw'.trans hw)

theorem runp_calldataload {T : Frame.Run.Node} {ctx : CallContext} {s : Frame.State}
    {f : SFunc} {i : U256} {rest : List U256} {mem : Memory} {w0 : World}
    {o : Outcome} {Q : Outcome → Prop}
    (hs : SFunc.RunP (StepIn T) cert.prog ctx s (.next (.plain .calldataload) f) o)
    (hst : s.stack = i :: rest) (hmem : s.memory.ByteEq mem) (hw : s.world = w0)
    (k : ∀ s', SFunc.RunP (StepIn T) cert.prog ctx s' f o →
      s'.stack = Bytes.toU256 (ctx.calldata.sliceD i.toNat 32 0) :: rest →
      s'.memory.ByteEq mem → s'.world = w0 → Q o) :
    Q o := by
  cases hs with
  | next hstep hs' =>
    obtain ⟨hst', hm', hw'⟩ := step_calldataload hst hstep.run
    exact k _ hs' hst' (fun j => (congrArg (fun m => m.byteAt j) hm').trans (hmem j)) (hw'.trans hw)

theorem runp_calldatasize {T : Frame.Run.Node} {ctx : CallContext} {s : Frame.State}
    {f : SFunc} {st : List U256} {mem : Memory} {w0 : World}
    {o : Outcome} {Q : Outcome → Prop}
    (hs : SFunc.RunP (StepIn T) cert.prog ctx s (.next (.plain .calldatasize) f) o)
    (hst : s.stack = st) (hmem : s.memory.ByteEq mem) (hw : s.world = w0)
    (k : ∀ s', SFunc.RunP (StepIn T) cert.prog ctx s' f o →
      s'.stack = ctx.calldata.length.toU256 :: st →
      s'.memory.ByteEq mem → s'.world = w0 → Q o) :
    Q o := by
  cases hs with
  | next hstep hs' =>
    obtain ⟨hst', hm', hw'⟩ := step_calldatasize hstep.run
    rw [hst] at hst'
    exact k _ hs' hst' (fun j => (congrArg (fun m => m.byteAt j) hm').trans (hmem j)) (hw'.trans hw)

theorem runp_callvalue {T : Frame.Run.Node} {ctx : CallContext} {s : Frame.State}
    {f : SFunc} {st : List U256} {mem : Memory} {w0 : World}
    {o : Outcome} {Q : Outcome → Prop}
    (hs : SFunc.RunP (StepIn T) cert.prog ctx s (.next (.plain .callvalue) f) o)
    (hst : s.stack = st) (hmem : s.memory.ByteEq mem) (hw : s.world = w0)
    (k : ∀ s', SFunc.RunP (StepIn T) cert.prog ctx s' f o → s'.stack = ctx.value :: st →
      s'.memory.ByteEq mem → s'.world = w0 → Q o) :
    Q o := by
  cases hs with
  | next hstep hs' =>
    obtain ⟨hst', hm', hw'⟩ := step_callvalue hstep.run
    rw [hst] at hst'
    exact k _ hs' hst' (fun j => (congrArg (fun m => m.byteAt j) hm').trans (hmem j)) (hw'.trans hw)

theorem runp_caller {T : Frame.Run.Node} {ctx : CallContext} {s : Frame.State}
    {f : SFunc} {st : List U256} {mem : Memory} {w0 : World}
    {o : Outcome} {Q : Outcome → Prop}
    (hs : SFunc.RunP (StepIn T) cert.prog ctx s (.next (.plain .caller) f) o)
    (hst : s.stack = st) (hmem : s.memory.ByteEq mem) (hw : s.world = w0)
    (k : ∀ s', SFunc.RunP (StepIn T) cert.prog ctx s' f o →
      s'.stack = ctx.caller.toU256 :: st → s'.memory.ByteEq mem → s'.world = w0 → Q o) :
    Q o := by
  cases hs with
  | next hstep hs' =>
    obtain ⟨hst', hm', hw'⟩ := step_caller hstep.run
    rw [hst] at hst'
    exact k _ hs' hst' (fun j => (congrArg (fun m => m.byteAt j) hm').trans (hmem j)) (hw'.trans hw)

theorem runp_address {T : Frame.Run.Node} {ctx : CallContext} {s : Frame.State}
    {f : SFunc} {st : List U256} {mem : Memory} {w0 : World}
    {o : Outcome} {Q : Outcome → Prop}
    (hs : SFunc.RunP (StepIn T) cert.prog ctx s (.next (.plain .address) f) o)
    (hst : s.stack = st) (hmem : s.memory.ByteEq mem) (hw : s.world = w0)
    (k : ∀ s', SFunc.RunP (StepIn T) cert.prog ctx s' f o →
      s'.stack = ctx.recipient.toU256 :: st → s'.memory.ByteEq mem → s'.world = w0 → Q o) :
    Q o := by
  cases hs with
  | next hstep hs' =>
    obtain ⟨hst', hm', hw'⟩ := step_address hstep.run
    rw [hst] at hst'
    exact k _ hs' hst' (fun j => (congrArg (fun m => m.byteAt j) hm').trans (hmem j)) (hw'.trans hw)

theorem runp_gas {T : Frame.Run.Node} {ctx : CallContext} {s : Frame.State}
    {f : SFunc} {st : List U256} {mem : Memory} {w0 : World}
    {o : Outcome} {Q : Outcome → Prop}
    (hs : SFunc.RunP (StepIn T) cert.prog ctx s (.next (.plain .gas) f) o)
    (hst : s.stack = st) (hmem : s.memory.ByteEq mem) (hw : s.world = w0)
    (k : ∀ s' g, SFunc.RunP (StepIn T) cert.prog ctx s' f o → s'.stack = g :: st →
      s'.memory.ByteEq mem → s'.world = w0 → Q o) :
    Q o := by
  cases hs with
  | next hstep hs' =>
    obtain ⟨hst', hm', hw'⟩ := step_gas hstep.run
    rw [hst] at hst'
    exact k _ _ hs' hst' (fun j => (congrArg (fun m => m.byteAt j) hm').trans (hmem j)) (hw'.trans hw)

theorem runp_tload {T : Frame.Run.Node} {ctx : CallContext} {s : Frame.State}
    {f : SFunc} {tkey : U256} {rest : List U256} {mem : Memory} {w0 : World}
    {o : Outcome} {Q : Outcome → Prop}
    (hs : SFunc.RunP (StepIn T) cert.prog ctx s (.next (.plain .tload) f) o)
    (hst : s.stack = tkey :: rest) (hmem : s.memory.ByteEq mem) (hw : s.world = w0)
    (k : ∀ s', SFunc.RunP (StepIn T) cert.prog ctx s' f o →
      s'.stack = (w0.transientStorage.getD ctx.recipient .empty).get tkey :: rest →
      s'.memory.ByteEq mem → s'.world = w0 → Q o) :
    Q o := by
  cases hs with
  | next hstep hs' =>
    obtain ⟨hst', hm', hw'⟩ := step_tload hst hstep.run
    rw [hw] at hst'
    exact k _ hs' hst' (fun j => (congrArg (fun m => m.byteAt j) hm').trans (hmem j)) (hw'.trans hw)

theorem runp_tstore {T : Frame.Run.Node} {ctx : CallContext} {s : Frame.State}
    {f : SFunc} {tkey val : U256} {rest : List U256} {mem : Memory}
    {o : Outcome} {Q : Outcome → Prop}
    (hs : SFunc.RunP (StepIn T) cert.prog ctx s (.next (.plain .tstore) f) o)
    (hst : s.stack = tkey :: val :: rest) (hmem : s.memory.ByteEq mem)
    (k : ∀ s', SFunc.RunP (StepIn T) cert.prog ctx s' f o → s'.stack = rest →
      s'.memory.ByteEq mem →
      s'.world.state = s.world.state →
      (s'.world.transientStorage.getD ctx.recipient .empty).get tkey = val →
      (∀ k', k' ≠ tkey →
        (s'.world.transientStorage.getD ctx.recipient .empty).get k' =
          (s.world.transientStorage.getD ctx.recipient .empty).get k') →
      (∀ a', a' ≠ ctx.recipient →
        s'.world.transientStorage.getD a' .empty = s.world.transientStorage.getD a' .empty) →
      Q o) :
    Q o := by
  cases hs with
  | next hstep hs' =>
    obtain ⟨hst', hm', hwst, hself, hotherk, hothera⟩ := step_tstore_world hst hstep.run
    exact k _ hs' hst' (fun j => (congrArg (fun m => m.byteAt j) hm').trans (hmem j))
      hwst hself hotherk hothera

theorem runp_returndatasize {T : Frame.Run.Node} {ctx : CallContext} {s : Frame.State}
    {f : SFunc} {st : List U256} {mem : Memory} {w0 : World}
    {o : Outcome} {Q : Outcome → Prop}
    (hs : SFunc.RunP (StepIn T) cert.prog ctx s (.next (.plain .returndatasize) f) o)
    (hst : s.stack = st) (hmem : s.memory.ByteEq mem) (hw : s.world = w0)
    (k : ∀ s', SFunc.RunP (StepIn T) cert.prog ctx s' f o →
      s'.stack = s.machine.returnData.length.toU256 :: st →
      s'.memory.ByteEq mem → s'.world = w0 → Q o) :
    Q o := by
  cases hs with
  | next hstep hs' =>
    obtain ⟨hst', hm', hw'⟩ := step_returndatasize hstep.run
    rw [hst] at hst'
    exact k _ hs' hst' (fun j => (congrArg (fun m => m.byteAt j) hm').trans (hmem j)) (hw'.trans hw)

theorem runp_staticcall {T : Frame.Run.Node} {ctx : CallContext} {s : Frame.State}
    {f : SFunc} {gas target ii sz oi os : U256} {rest : List U256} {mem : Memory}
    {o : Outcome} {Q : Outcome → Prop}
    (hs : SFunc.RunP (StepIn T) cert.prog ctx s (.next (.message .staticcall) f) o)
    (hst : s.stack = gas :: target :: ii :: sz :: oi :: os :: rest)
    (hm : s.memory.ByteEq mem) (hn : ctx.block.rules.stateGas = none)
    (k_fail : ∀ s', SFunc.RunP (StepIn T) cert.prog ctx s' f o →
      s'.stack = (0 : U256) :: rest → s'.world = s.world → Q o)
    (k_ok : ∀ s' c out gasLeft sg w' sub trail,
      SFunc.RunP (StepIn T) cert.prog ctx s' f o →
      c ∈ Frame.Run.calls T.run →
      c.site.node.start.context = ctx →
      c.child.message.kind = .call →
      c.child.message.context.isStatic = true →
      c.child.message.context.recipient = target.toAddress →
      c.child.message.context.calldata = (mem.read ii.toNat sz.toNat).1 →
      c.child.enteredWorld = s.world →
      c.result = .ok (.success out gasLeft sg w' sub trail) →
      s'.stack = (1 : U256) :: rest →
      s'.world = w' →
      s'.machine.returnData = out →
      s'.memory = (s.memory.extends [(ii.toNat, sz.toNat), (oi.toNat, os.toNat)]).write
        oi.toNat (out.take os.toNat) →
      Q o) :
    Q o := by
  cases hs with
  | next hstep hs' =>
    rcases stepIn_staticcall_effects hst hn hstep with
        ⟨hstk, hw⟩ |
        ⟨c, hc, hctx, hk, hist, hrec, hcd, hew, out, gasLeft, sg, w', sub, trail,
         hres, hstk, hw, hrd, hmem⟩
    · exact k_fail _ hs' hstk hw
    · rw [Memory.read_eq_of_byteEq' hm] at hcd
      exact k_ok _ c out gasLeft sg w' sub trail hs' hc hctx hk hist hrec hcd hew
        hres hstk hw hrd hmem

theorem runp_call {T : Frame.Run.Node} {ctx : CallContext} {s : Frame.State}
    {f : SFunc} {gas target value ii sz oi os : U256} {rest : List U256} {mem : Memory}
    {o : Outcome} {Q : Outcome → Prop}
    (hs : SFunc.RunP (StepIn T) cert.prog ctx s (.next (.message .call) f) o)
    (hst : s.stack = gas :: target :: value :: ii :: sz :: oi :: os :: rest)
    (hm : s.memory.ByteEq mem) (hn : ctx.block.rules.stateGas = none)
    (k_fail : ∀ s', SFunc.RunP (StepIn T) cert.prog ctx s' f o →
      s'.stack = (0 : U256) :: rest → s'.world = s.world → Q o)
    (k_ok : ∀ s' c out gasLeft sg w' sub trail,
      SFunc.RunP (StepIn T) cert.prog ctx s' f o →
      c ∈ Frame.Run.calls T.run →
      c.site.node.start.context = ctx →
      c.child.message.kind = .call →
      c.child.message.context.isStatic = ctx.isStatic →
      c.child.message.context.caller = ctx.recipient →
      c.child.message.context.recipient = target.toAddress →
      c.child.message.context.value = value →
      c.child.message.context.calldata = (mem.read ii.toNat sz.toNat).1 →
      c.child.enteredWorld = s.world →
      c.result = .ok (.success out gasLeft sg w' sub trail) →
      s'.stack = (1 : U256) :: rest →
      s'.world = w' →
      s'.machine.returnData = out →
      s'.memory = (s.memory.extends [(ii.toNat, sz.toNat), (oi.toNat, os.toNat)]).write
        oi.toNat (out.take os.toNat) →
      Q o) :
    Q o := by
  cases hs with
  | next hstep hs' =>
    rcases stepIn_call_spawn_or_refuse hst hn hstep with
        ⟨hstk, hw⟩ |
        ⟨c, hc, hctx, hk, hist, hcal, hrec, hval, hcd, hew, r, hres, hr⟩
    · exact k_fail _ hs' hstk hw
    · rcases hr with ⟨_, hstk, hw⟩ |
          ⟨out, gasLeft, sg, w', sub, trail, rfl, hstk, hw, hrd, hmem⟩
      · exact k_fail _ hs' hstk hw
      · rw [Memory.read_eq_of_byteEq' hm] at hcd
        exact k_ok _ c out gasLeft sg w' sub trail hs' hc hctx hk hist hcal hrec hval hcd hew
          hres hstk hw hrd hmem

private theorem fin16_0 : (0 : Fin 16).val = 0 := rfl
private theorem fin16_1 : (1 : Fin 16).val = 1 := rfl
private theorem fin16_2 : (2 : Fin 16).val = 2 := rfl
private theorem fin16_3 : (3 : Fin 16).val = 3 := rfl
private theorem fin16_4 : (4 : Fin 16).val = 4 := rfl
private theorem fin16_5 : (5 : Fin 16).val = 5 := rfl
private theorem fin16_6 : (6 : Fin 16).val = 6 := rfl
private theorem fin16_7 : (7 : Fin 16).val = 7 := rfl
private theorem fin16_8 : (8 : Fin 16).val = 8 := rfl
private theorem fin16_9 : (9 : Fin 16).val = 9 := rfl
private theorem fin16_10 : (10 : Fin 16).val = 10 := rfl
private theorem fin16_11 : (11 : Fin 16).val = 11 := rfl
private theorem fin16_12 : (12 : Fin 16).val = 12 := rfl
private theorem fin16_13 : (13 : Fin 16).val = 13 := rfl
private theorem fin16_14 : (14 : Fin 16).val = 14 := rfl
private theorem fin16_15 : (15 : Fin 16).val = 15 := rfl

macro "norm_stack_runp " h:Lean.Parser.Tactic.locationHyp : tactic =>
  `(tactic| simp only [fin16_0, fin16_1, fin16_2, fin16_3, fin16_4, fin16_5, fin16_6, fin16_7,
    fin16_8, fin16_9, fin16_10, fin16_11, fin16_12, fin16_13, fin16_14, fin16_15, List.set] at $h)

/-- Tactic stepping straight-line `SFunc.RunP (StepIn T)` instructions with hypotheses named
`hs`, `hst`, `hm`, `hw`. -/
syntax "step_runp" : tactic

open Lean in
macro_rules
  | `(tactic| step_runp) => do
    let hs := mkIdent `hs
    let hst := mkIdent `hst
    let hm := mkIdent `hm
    let hw := mkIdent `hw
    let s := mkIdent `s
    `(tactic|
      first
      | (apply runp_dest $hs $hst $hm $hw; intro $s $hs $hst $hm $hw)
      | (apply runp_push $hs $hst $hm $hw; intro $s $hs $hst $hm $hw)
      | (apply runp_dup $hs $hst rfl $hm $hw; intro $s $hs $hst $hm $hw)
      | (apply runp_swap $hs $hst rfl $hm $hw; intro $s $hs $hst $hm $hw)
      | (apply runp_pop $hs $hst $hm $hw; intro $s $hs $hst $hm $hw)
      | (apply runp_unary rfl $hs $hst $hm $hw; intro $s $hs $hst $hm $hw)
      | (apply runp_binary rfl $hs $hst $hm $hw; intro $s $hs $hst $hm $hw)
      | (apply runp_binary_shift rfl $hs $hst $hm $hw; intro $s $hs $hst $hm $hw)
      | (apply runp_mstore $hs $hst $hm $hw; intro $s $hs $hst $hm $hw)
      | (apply runp_mload $hs $hst $hm $hw; intro $s $hs $hst $hm $hw)
      | (apply runp_keccak256 $hs $hst $hm $hw; intro $s $hs $hst $hm $hw)
      | (apply runp_calldataload $hs $hst $hm $hw; intro $s $hs $hst $hm $hw)
      | (apply runp_calldatasize $hs $hst $hm $hw; intro $s $hs $hst $hm $hw)
      | (apply runp_callvalue $hs $hst $hm $hw; intro $s $hs $hst $hm $hw)
      | (apply runp_caller $hs $hst $hm $hw; intro $s $hs $hst $hm $hw)
      | (apply runp_address $hs $hst $hm $hw; intro $s $hs $hst $hm $hw)
      | (apply runp_tload $hs $hst $hm $hw; intro $s $hs $hst $hm $hw)
      | (apply runp_returndatasize $hs $hst $hm $hw; intro $s $hs $hst $hm $hw))

macro "step_runp_all" : tactic => `(tactic| repeat step_runp)

private theorem Burn.returnData_eq {s s' : Frame.State} (h : Burn s s') :
    s'.machine.returnData = s.machine.returnData :=
  h.machine.returnData.symm

private theorem PopBurn.returnData_eq {xs : List U256} {s s' : Frame.State}
    (h : PopBurn xs s s') : s'.machine.returnData = s.machine.returnData :=
  h.machine.returnData.symm

private theorem step_word_returnData {ctx : CallContext} {s s' : Frame.State} {op : PlainOp}
    {row : WordRow} (hf : PlainOp.family op = .word row)
    (run : NextOp.Run ctx s (.plain op) s') :
    s'.machine.returnData = s.machine.returnData := by
  have nr := NodeRun.of_nextOpRun run
  cases nr with
  | next pc h =>
    have h1 := (ofHalt_next h).1
    unfold NextOp.step PlainOp.run PlainOp.runCore Family.run at h1
    rw [hf] at h1
    obtain ⟨m, hm, hm_eq⟩ := liftMachine_ok h1
    have hrd := WordRow.step_returnData row ctx.block.rules.opcodes ⟨pc, ctx⟩ s.machine
    rw [hm] at hrd
    rw [hm_eq]
    exact hrd
  | callDone _ h => exact absurd h ofHalt_ne_spawn
  | callRan _ h => exact absurd h ofHalt_ne_spawn

private theorem step_push_returnData {ctx : CallContext} {s s' : Frame.State}
    {bs : Bytes} {hb : bs.length ≤ 32} (run : NextOp.Run ctx s (.push bs hb) s') :
    s'.machine.returnData = s.machine.returnData := by
  have nr := NodeRun.of_nextOpRun run
  cases nr with
  | next pc h =>
    have h1 := (ofHalt_next h).1
    obtain ⟨m, hm, hm_eq⟩ := liftMachine_ok h1
    have hrd := WordRow.step_returnData (NextOp.pushRow bs) ctx.block.rules.opcodes ⟨pc, ctx⟩ s.machine
    rw [hm] at hrd
    rw [hm_eq]
    exact hrd
  | callDone _ h => exact absurd h ofHalt_ne_spawn
  | callRan _ h => exact absurd h ofHalt_ne_spawn

private theorem step_shuffle_returnData {ctx : CallContext} {s s' : Frame.State} {op : PlainOp}
    {row : ShuffleRow} (hf : PlainOp.family op = .shuffle row)
    (run : NextOp.Run ctx s (.plain op) s') :
    s'.machine.returnData = s.machine.returnData := by
  have nr := NodeRun.of_nextOpRun run
  cases nr with
  | next _ h =>
    have h1 := (ofHalt_next h).1
    unfold NextOp.step PlainOp.run PlainOp.runCore Family.run at h1
    rw [hf] at h1
    obtain ⟨m, hm, hm_eq⟩ := liftMachine_ok h1
    obtain ⟨_, _, _, _, _, _, _, hm_m⟩ := ShuffleRow.step_ok hm
    rw [hm_eq, hm_m]
    rfl
  | callDone _ h => exact absurd h ofHalt_ne_spawn
  | callRan _ h => exact absurd h ofHalt_ne_spawn

theorem runp_dest_rd {T : Frame.Run.Node} {ctx : CallContext} {s : Frame.State} {f : SFunc}
    {st : List U256} {mem : Memory} {w0 : World} {rdOut : Bytes} {o : Outcome} {Q : Outcome → Prop}
    (hs : SFunc.RunP (StepIn T) cert.prog ctx s (.dest f) o)
    (hst : s.stack = st) (hmem : s.memory.ByteEq mem) (hw : s.world = w0)
    (hrd : s.machine.returnData = rdOut)
    (k : ∀ s', SFunc.RunP (StepIn T) cert.prog ctx s' f o → s'.stack = st →
      s'.memory.ByteEq mem → s'.world = w0 → s'.machine.returnData = rdOut → Q o) :
    Q o := by
  cases hs with
  | dest burn hs' =>
    have hm1 : _ := fun j => (congrArg (fun m => m.byteAt j) burn.memory_eq).trans (hmem j)
    exact k _ hs' (burn.stack_eq.trans hst) hm1 (burn.world_eq.trans hw)
      ((Burn.returnData_eq burn).trans hrd)

theorem runp_branch_rd {T : Frame.Run.Node} {ctx : CallContext} {s : Frame.State} {f g : SFunc}
    {d w : U256} {rest : List U256} {mem : Memory} {w0 : World} {rdOut : Bytes}
    {o : Outcome} {Q : Outcome → Prop}
    (hs : SFunc.RunP (StepIn T) cert.prog ctx s (.branch f g) o)
    (hst : s.stack = d :: w :: rest) (hmem : s.memory.ByteEq mem) (hw : s.world = w0)
    (hrd : s.machine.returnData = rdOut)
    (kz : ∀ s', w = 0 → SFunc.RunP (StepIn T) cert.prog ctx s' f o → s'.stack = rest →
      s'.memory.ByteEq mem → s'.world = w0 → s'.machine.returnData = rdOut → Q o)
    (knz : ∀ s', w ≠ 0 → SFunc.RunP (StepIn T) cert.prog ctx s' g o → s'.stack = rest →
      s'.memory.ByteEq mem → s'.world = w0 → s'.machine.returnData = rdOut → Q o) :
    Q o := by
  cases hs with
  | zero d' pb hs' =>
    have hpb := pb.stack_eq
    rw [hst] at hpb
    obtain ⟨_, hwr⟩ := List.cons.inj hpb
    obtain ⟨hw0, hstk⟩ := List.cons.inj hwr
    have hm1 : _ := fun j => (congrArg (fun m => m.byteAt j) pb.memory_eq).trans (hmem j)
    exact kz _ hw0 hs' hstk.symm hm1 (pb.world_eq.trans hw) ((PopBurn.returnData_eq pb).trans hrd)
  | succ d' w' hnz pb hs' =>
    have hpb := pb.stack_eq
    rw [hst] at hpb
    obtain ⟨_, hwr⟩ := List.cons.inj hpb
    obtain ⟨hw', hstk⟩ := List.cons.inj hwr
    have hm1 : _ := fun j => (congrArg (fun m => m.byteAt j) pb.memory_eq).trans (hmem j)
    exact knz _ (by rw [hw']; exact hnz) hs' hstk.symm hm1 (pb.world_eq.trans hw)
      ((PopBurn.returnData_eq pb).trans hrd)

theorem runp_jump_rd {T : Frame.Run.Node} {ctx : CallContext} {s : Frame.State}
    {jIdx : Nat} {d : U256} {rest : List U256} {mem : Memory} {w0 : World} {rdOut : Bytes}
    {o : Outcome} {Q : Outcome → Prop}
    (hs : SFunc.RunP (StepIn T) cert.prog ctx s (.jump jIdx) o)
    (hst : s.stack = d :: rest) (hmem : s.memory.ByteEq mem) (hw : s.world = w0)
    (hrd : s.machine.returnData = rdOut)
    (k : ∀ s' g, cert.prog[jIdx]? = some g → SFunc.RunP (StepIn T) cert.prog ctx s' g o →
      s'.stack = rest → s'.memory.ByteEq mem → s'.world = w0 →
      s'.machine.returnData = rdOut → Q o) :
    Q o := by
  cases hs with
  | jump d' hg pb hs' =>
    have hpb := pb.stack_eq
    rw [hst, List.singleton_append] at hpb
    have hs1 : _ := (List.cons.inj hpb).2.symm
    have hm1 : _ := fun j => (congrArg (fun m => m.byteAt j) pb.memory_eq).trans (hmem j)
    exact k _ _ hg hs' hs1 hm1 (pb.world_eq.trans hw) ((PopBurn.returnData_eq pb).trans hrd)

theorem runp_push_rd {T : Frame.Run.Node} {ctx : CallContext} {s : Frame.State}
    {bs : Bytes} {hb : bs.length ≤ 32} {f : SFunc} {st : List U256} {mem : Memory} {w0 : World}
    {rdOut : Bytes} {o : Outcome} {Q : Outcome → Prop}
    (hs : SFunc.RunP (StepIn T) cert.prog ctx s (.next (.push bs hb) f) o)
    (hst : s.stack = st) (hmem : s.memory.ByteEq mem) (hw : s.world = w0)
    (hrd : s.machine.returnData = rdOut)
    (k : ∀ s', SFunc.RunP (StepIn T) cert.prog ctx s' f o → s'.stack = bs.toU256 :: st →
      s'.memory.ByteEq mem → s'.world = w0 → s'.machine.returnData = rdOut → Q o) :
    Q o := by
  cases hs with
  | next hstep hs' =>
    obtain ⟨hst', hm', hw'⟩ := step_push hstep.run
    rw [hst] at hst'
    exact k _ hs' hst' (fun j => (congrArg (fun m => m.byteAt j) hm').trans (hmem j))
      (hw'.trans hw) ((step_push_returnData hstep.run).trans hrd)

theorem runp_dup_rd {T : Frame.Run.Node} {ctx : CallContext} {s : Frame.State}
    {i : Fin 16} {f : SFunc} {st : List U256} {v : U256} {mem : Memory} {w0 : World}
    {rdOut : Bytes} {o : Outcome} {Q : Outcome → Prop}
    (hs : SFunc.RunP (StepIn T) cert.prog ctx s (.next (.plain (.dup i)) f) o)
    (hst : s.stack = st) (hv : st[i.val]? = some v) (hmem : s.memory.ByteEq mem) (hw : s.world = w0)
    (hrd : s.machine.returnData = rdOut)
    (k : ∀ s', SFunc.RunP (StepIn T) cert.prog ctx s' f o → s'.stack = v :: st →
      s'.memory.ByteEq mem → s'.world = w0 → s'.machine.returnData = rdOut → Q o) :
    Q o := by
  cases hs with
  | next hstep hs' =>
    obtain ⟨hst', hm', hw'⟩ := step_dup (hst ▸ hv) hstep.run
    rw [hst] at hst'
    have hsh : PlainOp.family (.dup i) = .shuffle _ := rfl
    exact k _ hs' hst' (fun j => (congrArg (fun m => m.byteAt j) hm').trans (hmem j))
      (hw'.trans hw) ((step_shuffle_returnData hsh hstep.run).trans hrd)

theorem runp_swap_rd {T : Frame.Run.Node} {ctx : CallContext} {s : Frame.State}
    {i : Fin 16} {f : SFunc} {x y : U256} {xs : List U256} {mem : Memory} {w0 : World}
    {rdOut : Bytes} {o : Outcome} {Q : Outcome → Prop}
    (hs : SFunc.RunP (StepIn T) cert.prog ctx s (.next (.plain (.swap i)) f) o)
    (hst : s.stack = x :: xs) (hy : xs[i.val]? = some y) (hmem : s.memory.ByteEq mem)
    (hw : s.world = w0) (hrd : s.machine.returnData = rdOut)
    (k : ∀ s', SFunc.RunP (StepIn T) cert.prog ctx s' f o → s'.stack = y :: xs.set i.val x →
      s'.memory.ByteEq mem → s'.world = w0 → s'.machine.returnData = rdOut → Q o) :
    Q o := by
  cases hs with
  | next hstep hs' =>
    obtain ⟨hst', hm', hw'⟩ := step_swap hst hy hstep.run
    have hsh : PlainOp.family (.swap i) = .shuffle _ := rfl
    exact k _ hs' hst' (fun j => (congrArg (fun m => m.byteAt j) hm').trans (hmem j))
      (hw'.trans hw) ((step_shuffle_returnData hsh hstep.run).trans hrd)

theorem runp_pop_rd {T : Frame.Run.Node} {ctx : CallContext} {s : Frame.State}
    {f : SFunc} {x : U256} {rest : List U256} {mem : Memory} {w0 : World} {rdOut : Bytes}
    {o : Outcome} {Q : Outcome → Prop}
    (hs : SFunc.RunP (StepIn T) cert.prog ctx s (.next (.plain .pop) f) o)
    (hst : s.stack = x :: rest) (hmem : s.memory.ByteEq mem) (hw : s.world = w0)
    (hrd : s.machine.returnData = rdOut)
    (k : ∀ s', SFunc.RunP (StepIn T) cert.prog ctx s' f o → s'.stack = rest →
      s'.memory.ByteEq mem → s'.world = w0 → s'.machine.returnData = rdOut → Q o) :
    Q o := by
  cases hs with
  | next hstep hs' =>
    obtain ⟨hst', hm', hw'⟩ := step_pop hst hstep.run
    have hwd : PlainOp.family .pop = .word _ := rfl
    exact k _ hs' hst' (fun j => (congrArg (fun m => m.byteAt j) hm').trans (hmem j))
      (hw'.trans hw) ((step_word_returnData hwd hstep.run).trans hrd)

theorem runp_unary_rd {T : Frame.Run.Node} {ctx : CallContext} {s : Frame.State}
    {op : PlainOp} {fn : U256 → U256} {cost : Nat}
    (hf : PlainOp.family op = .word (.unary fn cost))
    {f : SFunc} {x : U256} {rest : List U256} {mem : Memory} {w0 : World} {rdOut : Bytes}
    {o : Outcome} {Q : Outcome → Prop}
    (hs : SFunc.RunP (StepIn T) cert.prog ctx s (.next (.plain op) f) o)
    (hst : s.stack = x :: rest) (hmem : s.memory.ByteEq mem) (hw : s.world = w0)
    (hrd : s.machine.returnData = rdOut)
    (k : ∀ s', SFunc.RunP (StepIn T) cert.prog ctx s' f o → s'.stack = fn x :: rest →
      s'.memory.ByteEq mem → s'.world = w0 → s'.machine.returnData = rdOut → Q o) :
    Q o := by
  cases hs with
  | next hstep hs' =>
    obtain ⟨hst', hm', hw'⟩ := step_unary hf hst hstep.run
    exact k _ hs' hst' (fun j => (congrArg (fun m => m.byteAt j) hm').trans (hmem j))
      (hw'.trans hw) ((step_word_returnData hf hstep.run).trans hrd)

theorem runp_binary_rd {T : Frame.Run.Node} {ctx : CallContext} {s : Frame.State}
    {op : PlainOp} {fn : U256 → U256 → U256} {cost : Nat}
    (hf : PlainOp.family op = .word (.binary fn cost))
    {f : SFunc} {x y : U256} {rest : List U256} {mem : Memory} {w0 : World} {rdOut : Bytes}
    {o : Outcome} {Q : Outcome → Prop}
    (hs : SFunc.RunP (StepIn T) cert.prog ctx s (.next (.plain op) f) o)
    (hst : s.stack = x :: y :: rest) (hmem : s.memory.ByteEq mem) (hw : s.world = w0)
    (hrd : s.machine.returnData = rdOut)
    (k : ∀ s', SFunc.RunP (StepIn T) cert.prog ctx s' f o → s'.stack = fn x y :: rest →
      s'.memory.ByteEq mem → s'.world = w0 → s'.machine.returnData = rdOut → Q o) :
    Q o := by
  cases hs with
  | next hstep hs' =>
    obtain ⟨hst', hm', hw'⟩ := step_binary hf hst hstep.run
    exact k _ hs' hst' (fun j => (congrArg (fun m => m.byteAt j) hm').trans (hmem j))
      (hw'.trans hw) ((step_word_returnData hf hstep.run).trans hrd)

theorem runp_returndatasize_rd {T : Frame.Run.Node} {ctx : CallContext} {s : Frame.State}
    {f : SFunc} {st : List U256} {mem : Memory} {w0 : World} {rdOut : Bytes}
    {o : Outcome} {Q : Outcome → Prop}
    (hs : SFunc.RunP (StepIn T) cert.prog ctx s (.next (.plain .returndatasize) f) o)
    (hst : s.stack = st) (hmem : s.memory.ByteEq mem) (hw : s.world = w0)
    (hrd : s.machine.returnData = rdOut)
    (k : ∀ s', SFunc.RunP (StepIn T) cert.prog ctx s' f o →
      s'.stack = rdOut.length.toU256 :: st →
      s'.memory.ByteEq mem → s'.world = w0 → s'.machine.returnData = rdOut → Q o) :
    Q o := by
  cases hs with
  | next hstep hs' =>
    obtain ⟨hst', hm', hw'⟩ := step_returndatasize hstep.run
    rw [hst, hrd] at hst'
    have hwd : PlainOp.family .returndatasize = .word _ := rfl
    exact k _ hs' hst' (fun j => (congrArg (fun m => m.byteAt j) hm').trans (hmem j))
      (hw'.trans hw) ((step_word_returnData hwd hstep.run).trans hrd)

syntax "step_runp_rd" : tactic

open Lean in
macro_rules
  | `(tactic| step_runp_rd) => do
    let hs := mkIdent `hs
    let hst := mkIdent `hst
    let hm := mkIdent `hm
    let hw := mkIdent `hw
    let hrd := mkIdent `hrd
    let s := mkIdent `s
    `(tactic|
      first
      | (apply runp_dest_rd $hs $hst $hm $hw $hrd; intro $s $hs $hst $hm $hw $hrd)
      | (apply runp_push_rd $hs $hst $hm $hw $hrd; intro $s $hs $hst $hm $hw $hrd)
      | (apply runp_dup_rd $hs $hst rfl $hm $hw $hrd; intro $s $hs $hst $hm $hw $hrd)
      | (apply runp_swap_rd $hs $hst rfl $hm $hw $hrd; intro $s $hs $hst $hm $hw $hrd)
      | (apply runp_pop_rd $hs $hst $hm $hw $hrd; intro $s $hs $hst $hm $hw $hrd)
      | (apply runp_unary_rd rfl $hs $hst $hm $hw $hrd; intro $s $hs $hst $hm $hw $hrd)
      | (apply runp_binary_rd rfl $hs $hst $hm $hw $hrd; intro $s $hs $hst $hm $hw $hrd)
      | (apply runp_returndatasize_rd $hs $hst $hm $hw $hrd; intro $s $hs $hst $hm $hw $hrd))

macro "step_runp_rd_all" : tactic => `(tactic| repeat step_runp_rd)

/-! ### Part C: Internal callee specifications -/

/-- `c126`: decodes 20-byte address from calldata offset `0x04` (reverts on dirty top bits). -/
theorem c126_spec {T : Frame.Run.Node} {ctx : CallContext} {s : Frame.State}
    {retAddr : U256} {rest : List U256} {mem : Memory} {w0 : World} {o : Outcome}
    (hs : SFunc.RunP (StepIn T) cert.prog ctx s t_2d3f_c126 o)
    (hst : s.stack = retAddr :: rest) (hm : s.memory.ByteEq mem) (hw : s.world = w0) :
    ReturnsPred (fun s' =>
      let tokWord := Bytes.toU256 (ctx.calldata.sliceD 0x04 32 0)
      tokWord = tokWord &&& mask160 ∧
        s'.stack = tokWord :: rest ∧ s'.memory.ByteEq mem ∧ s'.world = w0) o := by
  dsimp only [t_2d3f_c126] at hs
  step_runp_all
  have hw4 : Bytes.toU256 [0x04] = (0x04 : U256) := by decide
  have h4 : (0x04 : U256).toNat = 0x04 := by decide
  have hmask : Bytes.toU256 [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
      0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff] = mask160 := rfl
  apply runp_branch hs hst hm hw
  · intro s hwz hs hst hm hw
    dsimp only [t_2d61_c126] at hs
    apply runp_ret hs hst hm hw
    intro sf hstf hmf hwf
    rw [hmask, hw4, h4] at hwz
    rw [hw4, h4] at hstf
    exact ⟨u256_sub_eq_zero_iff_eq.mp hwz, hstf, hmf, hwf⟩
  · intro s _ hs hst hm hw
    dsimp only [t_0330_c126] at hs
    step_runp_all
    exact runp_last_revert_ret hs

/-- `c127`: decodes 20-byte address from calldata offset `0x24` (reverts on dirty top bits). -/
theorem c127_spec {T : Frame.Run.Node} {ctx : CallContext} {s : Frame.State}
    {retAddr : U256} {rest : List U256} {mem : Memory} {w0 : World} {o : Outcome}
    (hs : SFunc.RunP (StepIn T) cert.prog ctx s t_2d62_c127 o)
    (hst : s.stack = retAddr :: rest) (hm : s.memory.ByteEq mem) (hw : s.world = w0) :
    ReturnsPred (fun s' =>
      let toWord := Bytes.toU256 (ctx.calldata.sliceD 0x24 32 0)
      toWord = toWord &&& mask160 ∧
        s'.stack = toWord :: rest ∧ s'.memory.ByteEq mem ∧ s'.world = w0) o := by
  dsimp only [t_2d62_c127] at hs
  step_runp_all
  have hw24 : Bytes.toU256 [0x24] = (0x24 : U256) := by decide
  have h24 : (0x24 : U256).toNat = 0x24 := by decide
  have hmask : Bytes.toU256 [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
      0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff] = mask160 := rfl
  apply runp_branch hs hst hm hw
  · intro s hwz hs hst hm hw
    dsimp only [t_2d84_c127] at hs
    apply runp_ret hs hst hm hw
    intro sf hstf hmf hwf
    rw [hmask, hw24, h24] at hwz
    rw [hw24, h24] at hstf
    exact ⟨u256_sub_eq_zero_iff_eq.mp hwz, hstf, hmf, hwf⟩
  · intro s _ hs hst hm hw
    dsimp only [t_0330_c127] at hs
    step_runp_all
    exact runp_last_revert_ret hs

/-- `c128` (`SafeCast.toInt128`): checks `x < 2^127` and returns `U256.signextend 15 x`. -/
theorem c128_spec {T : Frame.Run.Node} {ctx : CallContext} {s : Frame.State}
    {x retAddr : U256} {rest : List U256} {mem : Memory} {w0 : World} {o : Outcome}
    (hs : SFunc.RunP (StepIn T) cert.prog ctx s t_30aa_c128 o)
    (hst : s.stack = x :: retAddr :: rest) (hm : s.memory.ByteEq mem) (hw : s.world = w0) :
    ReturnsPred (fun s' =>
      x.toNat < 2 ^ 127 ∧
        s'.stack = U256.signextend 15 x :: rest ∧
        s'.memory.ByteEq mem ∧ s'.world = w0) o := by
  dsimp only [t_30aa_c128] at hs
  step_runp_all
  have h2_127 : Bytes.toU256 [0x80, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
      0x00, 0x00, 0x00, 0x00, 0x00] = Nat.toU256 (2 ^ 127) := by decide
  apply runp_branch hs hst hm hw
  · intro s hwz hs hst hm hw
    have hlt : x.toNat < 2 ^ 127 := by
      rw [U256.eqCheck_eq_zero_iff, U256.ltCheck_ne_zero_iff] at hwz
      rw [h2_127, U256.lt_iff_toNat_lt_toNat, U256.toNat_toU256_of_lt (by norm_num only)] at hwz
      exact hwz
    dsimp only [t_30c3_c128] at hs
    step_runp_all
    apply runp_ret hs hst hm hw
    intro sf hstf hmf hwf
    have h0f : Bytes.toU256 [0x0f] = (15 : U256) := by decide
    rw [h0f] at hstf
    exact ⟨hlt, hstf, hmf, hwf⟩
  · intro s _ hs hst hm hw
    dsimp only [t_30c8_c128] at hs
    step_runp_all
    exact runp_last_revert_ret hs

/-- `c123`: checked subtraction `a - b`, reverting on underflow (`b > a`). -/
theorem c123_spec {T : Frame.Run.Node} {ctx : CallContext} {s : Frame.State}
    {a b retAddr : U256} {rest : List U256} {mem : Memory} {w0 : World} {o : Outcome}
    (hs : SFunc.RunP (StepIn T) cert.prog ctx s t_2fed_c123 o)
    (hst : s.stack = a :: b :: retAddr :: rest) (hm : s.memory.ByteEq mem) (hw : s.world = w0) :
    ReturnsPred (fun s' =>
      b.toNat ≤ a.toNat ∧
        s'.stack = (a - b) :: rest ∧ s'.memory.ByteEq mem ∧ s'.world = w0) o := by
  dsimp only [t_2fed_c123] at hs
  step_runp_all
  apply runp_branch hs hst hm hw
  · intro s hwz hs hst hm hw
    have hle : b.toNat ≤ a.toNat := by
      rw [U256.gtCheck_eq_zero_iff, U256.lt_iff_toNat_lt_toNat, U256.toNat_sub, Nat.lowBits] at hwz
      have ha := @U256.toNat_lt a
      have hb := @U256.toNat_lt b
      by_contra hlt
      have hgt : a.toNat < b.toNat := Nat.lt_of_not_le hlt
      have hmod : (2 ^ 256 + a.toNat - b.toNat) % 2 ^ 256 = 2 ^ 256 + a.toNat - b.toNat :=
        Nat.mod_eq_of_lt (by omega)
      rw [hmod] at hwz
      omega
    dsimp only [t_2ff9_c123] at hs
    apply runp_ret hs hst hm hw
    intro sf hstf hmf hwf
    exact ⟨hle, hstf, hmf, hwf⟩
  · intro s _ hs hst hm hw
    dsimp only [t_1d94_c123] at hs
    step_runp_all
    exact runp_last_revert_ret hs

/-- `c173`: checked `int256` addition `(a + b)`, preserving `memory` and `world`. -/
theorem c173_checked_add_spec {T : Frame.Run.Node} {ctx : CallContext} {s : Frame.State}
    {a b retAddr : U256} {rest : List U256} {mem : Memory} {w0 : World} {o : Outcome}
    (hs : SFunc.RunP (StepIn T) cert.prog ctx s t_3b29_c173 o)
    (hst : s.stack = a :: b :: retAddr :: rest) (hm : s.memory.ByteEq mem) (hw : s.world = w0) :
    ReturnsPred (fun s' =>
      s'.stack = (a + b) :: rest ∧ s'.memory.ByteEq mem ∧ s'.world = w0) o := by
  dsimp only [t_3b29_c173] at hs
  step_runp_all
  apply runp_branch hs hst hm hw
  · intro s _ hs hst hm hw
    dsimp only [t_3b43_c173] at hs
    apply runp_ret hs hst hm hw
    intro sf hstf hmf hwf
    norm_stack_runp hstf
    exact ⟨hstf, hmf, hwf⟩
  · intro s _ hs hst hm hw
    dsimp only [t_1d94_c173] at hs
    step_runp_all
    exact runp_last_revert_ret hs

/-- `c138` (`allocDynamic`): preserves `world` and advances `mem[0x40]` past `ptr + sz`, with
zero `MSTORE` writes outside `[0x40, 0x60)`. -/
theorem c138_world_spec {T : Frame.Run.Node} {ctx : CallContext} {s : Frame.State}
    {ptr sz retAddr : U256} {rest : List U256} {mem : Memory} {w0 : World} {o : Outcome}
    (hs : SFunc.RunP (StepIn T) cert.prog ctx s t_2e2e_c138 o)
    (hst : s.stack = ptr :: sz :: retAddr :: rest) (hm : s.memory.ByteEq mem) (hw : s.world = w0) :
    ReturnsPred (fun s' =>
      s'.stack = rest ∧
        (∀ j, (j < 0x40 ∨ 0x60 ≤ j) → s'.memory.byteAt j = mem.byteAt j) ∧
        s'.world = w0) o := by
  dsimp only [t_2e2e_c138] at hs
  step_runp_all
  apply runp_branch hs hst hm hw
  · intro s _ hs hst hm hw
    dsimp only [t_2e6b_c138] at hs
    step_runp_all
    apply runp_ret hs hst hm hw
    intro sf hstf hmf hwf
    refine ⟨hstf, fun j hj => ?_, hwf⟩
    rw [hmf j]
    have h40 : (Bytes.toU256 [0x40]).toNat = 0x40 := by decide
    rw [h40]
    rcases hj with hj | hj
    · exact Memory.byteAt_write_of_lt hj
    · exact Memory.byteAt_write_of_ge (by change 0x40 + 32 ≤ j; omega)
  · intro s _ hs hst hm hw
    dsimp only [t_1eb1_c138] at hs
    step_runp_all
    exact runp_last_revert_ret hs

/-- `c53`: ABI-decodes a single `uint256` from memory at `basePtr`, preserving `world` and all
bytes of `mem` outside `[0x40, 0x60)`. -/
theorem c53_decode_uint256_spec {T : Frame.Run.Node} {ctx : CallContext} {s : Frame.State}
    {ptr len basePtr retAddr : U256} {rest : List U256} {mem : Memory} {w0 : World} {o : Outcome}
    (hs : SFunc.RunP (StepIn T) cert.prog ctx s t_3b08_c53 o)
    (hst : s.stack = ptr :: len :: basePtr :: retAddr :: rest) (hm : s.memory.ByteEq mem)
    (hw : s.world = w0) (hbase : 0x60 ≤ basePtr.toNat) :
    ReturnsPred (fun s' =>
      s'.stack = mem.wordAt basePtr.toNat :: rest ∧
        (∀ j, (j < 0x40 ∨ 0x60 ≤ j) → s'.memory.byteAt j = mem.byteAt j) ∧
        s'.world = w0) o := by
  dsimp only [t_3b08_c53] at hs
  step_runp_all
  norm_stack_runp hst
  have hcert138 : cert.prog[138]? = some t_2e2e_c138 := rfl
  apply runp_callNext_ret hs hst hm hw
  · intro s₁ g o_k hg hst₁ hm₁ hw₁ hs₁
    rw [hcert138] at hg
    obtain ⟨rfl⟩ := Option.some.inj hg
    exact c138_world_spec hs₁ hst₁ hm₁ hw₁
  · intro s₁ s₂ _ _ _ ⟨hst, hm_agree, hw⟩ hs
    have hm : s₂.memory.ByteEq s₂.memory := Memory.ByteEq.refl _
    dsimp only [t_3b15_c53] at hs
    step_runp_all
    apply runp_branch hs hst hm hw
    · intro s _ hs hst hm hw
      dsimp only [t_3b1e_c53] at hs
      step_runp_all
      apply runp_ret hs hst hm hw
      intro sf hstf hmf hwf
      have hword : s₂.memory.wordAt basePtr.toNat = mem.wordAt basePtr.toNat := by
        apply Memory.wordAt_eq_of_agreeOn
        intro j hj1 _
        exact hm_agree j (.inr (by omega))
      rw [hword] at hstf
      refine ⟨hstf, fun j hj => ?_, hwf⟩
      exact (hmf j).trans (hm_agree j hj)
    · intro s _ hs _ _ _
      exact runp_revertOnly_ret rfl hs

/-- Helper showing `c149`'s memory layout (`selector 0x70a08231` + `ctx.recipient`) produces exact
ERC-20 `balanceOf(ctx.recipient)` calldata (`selector = selBalanceOf`, `arg0 = recipient`). -/
private theorem balanceOf_calldata_decode (m : Memory) (fmp : Nat) (recip : Address) :
    let selWord : U256 := Bytes.toU256
      [0x70, 0xa0, 0x82, 0x31, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
       0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
       0x00, 0x00]
    let m1 := m.write fmp selWord.toBytes
    let m2 := m1.write (fmp + 4) recip.toU256.toBytes
    let cd := (m2.read fmp 0x24).1
    cd.length = 0x24 ∧
      Blanc.Chain.calldataSelector cd = Blanc.Chain.selBalanceOf ∧
      Blanc.Chain.calldataWord cd 0 = recip.toU256.toNat := by
  intro selWord m1 m2 cd
  have hlen_cd : cd.length = 0x24 := m2.read_length fmp 0x24
  have h0_4 : (m2.read fmp 4).1 = [0x70, 0xa0, 0x82, 0x31] := by
    have hdisj : m2.AgreeOn fmp (fmp + 4) m1 :=
      Memory.agreeOn_write_of_disjoint m1 (fmp + 4) fmp (fmp + 4) recip.toU256.toBytes (.inr (by omega))
    rw [Memory.read_eq_of_agreeOn hdisj]
    have h4 : (m1.read fmp 4).1 = selWord.toBytes.take 4 := by
      have hm1 : (m1.read fmp 32).1 = selWord.toBytes := by
        have hlen32 : selWord.toBytes.length = 32 := rfl
        rw [← hlen32]; exact Memory.read_write_exact m fmp selWord.toBytes
      have h32 : (32 : Nat) = 4 + 28 := rfl
      rw [h32, Memory.read_append] at hm1
      have htake := congrArg (List.take 4) hm1
      rw [List.take_append_of_le_length (by rw [Memory.read_length]),
        List.take_of_length_le (by rw [Memory.read_length])] at htake
      exact htake
    rw [h4]
    decide +kernel
  have h4_36 : (m2.read (fmp + 4) 32).1 = recip.toU256.toBytes := by
    have hlen32 : recip.toU256.toBytes.length = 32 := by
      simp only [U256.toBytes, List.length_append, U128.length_toBytes]
    rw [← hlen32]
    exact Memory.read_write_exact m1 (fmp + 4) recip.toU256.toBytes
  have hcd_eq : cd = [0x70, 0xa0, 0x82, 0x31] ++ recip.toU256.toBytes := by
    change (m2.read fmp (4 + 32)).1 = _
    rw [Memory.read_append, h0_4, h4_36]
  have hsel : Blanc.Chain.calldataSelector cd = Blanc.Chain.selBalanceOf := by
    unfold Blanc.Chain.calldataSelector Blanc.Chain.selBalanceOf
    rw [hcd_eq]
    have hsel_num :
        (Bytes.toU256 ((([0x70, 0xa0, 0x82, 0x31] ++ recip.toU256.toBytes) ++
          List.replicate 4 0).take 4)).toNat = 0x70a08231 := by
      rw [List.append_assoc, List.take_append_of_le_length (by decide)]
      decide
    rw [hsel_num]
    decide +kernel
  have harg0 : Blanc.Chain.calldataWord cd 0 = recip.toU256.toNat := by
    unfold Blanc.Chain.calldataWord
    rw [hcd_eq]
    have hlen32 : recip.toU256.toBytes.length = 32 := by
      simp only [U256.toBytes, List.length_append, U128.length_toBytes]
    have hdrop4 : ([0x70, 0xa0, 0x82, 0x31] ++ recip.toU256.toBytes).drop 4 =
        recip.toU256.toBytes := by
      rw [List.drop_append_of_le_length (by decide)]
      exact List.nil_append _
    rw [Nat.mul_zero, Nat.add_zero, hdrop4,
      List.take_append_of_le_length (show 32 ≤ recip.toU256.toBytes.length from hlen32.ge),
      List.take_of_length_le (show recip.toU256.toBytes.length ≤ 32 from hlen32.le),
      U256.toU256_toBytes]
  exact ⟨hlen_cd, hsel, harg0⟩

private theorem u256_add_sub_cancel_left (y x : U256) : (y + x) - y = x := by
  apply U256.toNat_inj
  rw [U256.toNat_sub, U256.toNat_add, Nat.lowBits, Nat.lowBits]
  have hx := @U256.toNat_lt x
  have hy := @U256.toNat_lt y
  by_cases hlt : y.toNat + x.toNat < 2 ^ 256
  · rw [Nat.mod_eq_of_lt hlt,
      show 2 ^ 256 + (y.toNat + x.toNat) - y.toNat = 2 ^ 256 + x.toNat by omega,
      Nat.add_mod_left, Nat.mod_eq_of_lt hx]
  · have hmod : (y.toNat + x.toNat) % 2 ^ 256 = y.toNat + x.toNat - 2 ^ 256 := by
      rw [Nat.mod_eq_sub_mod (by omega)]
      exact Nat.mod_eq_of_lt (by omega)
    rw [hmod,
      show 2 ^ 256 + (y.toNat + x.toNat - 2 ^ 256) - y.toNat = x.toNat by omega,
      Nat.mod_eq_of_lt hx]

private theorem sltCheck_32_of_lt (k : Fin 32) :
    (k.val.toU256).sltCheck (Bytes.toU256 [0x20]) ≠ 0 := by
  revert k
  decide

/-- `c149` (`balanceOfSelf`) for an ERC-20 `tok` (`tokWord &&& mask160 ≠ 0`):
- spawns a `STATICCALL` child `c ∈ Frame.Run.calls T.run` with `isStatic = true`,
  `recipient = tokWord.toAddress`, calldata decoding to `selBalanceOf` on `ctx.recipient`,
  `enteredWorld = w0`, and `c.result = .ok (.success out ...)`;
- decodes `bal` (`decodedWord? c.result = some bal.toNat`);
- using explicit `AllStaticWorldPreserved T`, proves `StaticWorldPreserved c s'.world` and
  preserves all persistent storage & transient storage relative to `w0`. -/
theorem c149_balanceOfSelf_spec {T : Frame.Run.Node} {ctx : CallContext} {s : Frame.State}
    {tokWord retAddr : U256} {rest : List U256} {mem : Memory} {w0 : World} {o : Outcome}
    (htok : tokWord &&& mask160 ≠ 0)
    (hn : ctx.block.rules.stateGas = none)
    (hall : AllStaticWorldPreserved T)
    (hfmp : 0x60 ≤ (mem.wordAt 0x40).toNat ∧ (mem.wordAt 0x40).toNat + 0x24 < 2 ^ 256)
    (hs : SFunc.RunP (StepIn T) cert.prog ctx s t_3a92_c149 o)
    (hst : s.stack = tokWord :: retAddr :: rest) (hm : s.memory.ByteEq mem) (hw : s.world = w0) :
    ReturnsPred (fun s' =>
      ∃ c ∈ Frame.Run.calls T.run,
        c.site.node.start.context = ctx ∧
        c.child.message.kind = .call ∧
        c.child.message.context.isStatic = true ∧
        c.child.message.context.recipient = tokWord.toAddress ∧
        Blanc.Chain.calldataSelector c.child.message.context.calldata = Blanc.Chain.selBalanceOf ∧
        Blanc.Chain.calldataWord c.child.message.context.calldata 0 = ctx.recipient.toU256.toNat ∧
        c.child.enteredWorld = w0 ∧
        ∃ bal : U256,
          Blanc.Chain.decodedWord? c.result = some bal.toNat ∧
          StaticWorldPreserved c s'.world ∧
          s'.stack = bal :: rest ∧
          (∀ a k, (s'.world.state.get a).storage.get k = (w0.state.get a).storage.get k) ∧
          s'.world.transientStorage = w0.transientStorage ∧
          (∀ j, j < 0x40 → s'.memory.byteAt j = mem.byteAt j)) o := by
  dsimp only [t_3a92_c149] at hs
  step_runp_all
  have hmask : Bytes.toU256 [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
      0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff] = mask160 := rfl
  have hand_eq : ∀ a b : U256, a.and b = a &&& b := fun _ _ => rfl
  rw [hmask, hand_eq, u256_and_comm] at hst
  apply runp_branch hs hst hm hw
  · intro _ hwz _ _ _ _
    exact absurd hwz htok
  · intro s _ hs hst hm hw
    dsimp only [t_3ab2_c149] at hs
    step_runp_all
    apply runp_gas hs hst hm hw
    intro s_g g hs hst hm_pre hw
    rename_i s_pre
    norm_stack_runp hst
    apply runp_staticcall hs hst hm_pre hn
    · intro s hs hst hw_fail
      have hm : s.memory.ByteEq s.memory := Memory.ByteEq.refl _
      have hw : s.world = w0 := hw_fail.trans hw
      step_runp_all
      have h0eq : (0 : U256).eqCheck 0 = 1 := by decide
      rw [h0eq] at hst
      apply runp_branch hs hst hm hw
      · intro _ h10 _ _ _ _
        exact absurd h10 U256.one_ne_zero
      · intro s _ hs _ _ _
        exact runp_revertOnly_ret rfl hs
    · intro s_sc c out gasLeft sg w' sub trail hs hc hctx hk hist hrec hcd hew
        hres hst hw_sc hrd hmem_sc
      have hst_static : StaticWorldPreserved c w' := hall c hc hist out gasLeft sg w' sub trail hres
      have hm : s_sc.memory.ByteEq s_sc.memory := Memory.ByteEq.refl _
      rw [hw] at hew
      have hw : s_sc.world = w' := hw_sc
      step_runp_rd_all
      have h1eq : (1 : U256).eqCheck 0 = 0 := by decide
      rw [h1eq] at hst
      apply runp_branch_rd hs hst hm hw hrd
      · intro s _ hs hst hm hw hrd
        dsimp only [t_3af1_c149] at hs
        step_runp_rd_all
        apply runp_branch_rd hs hst hm hw hrd
        · intro _ h10 _ _ _ _ _
          exact absurd h10 U256.one_ne_zero
        · intro s _ hs hst hm hw hrd
          dsimp only [t_3afa_c149] at hs
          step_runp_rd_all
          apply runp_branch_rd hs hst hm hw hrd
          · intro s hgt hs hst hm hw _
            have h20 : Bytes.toU256 [0x20] = (0x20 : U256) := by decide
            have h32len : 32 ≤ out.length := by
              rw [h20, U256.gtCheck_eq_zero_iff, U256.lt_iff_toNat_lt_toNat,
                show (0x20 : U256).toNat = 32 by decide, U256.toNat_toU256, Nat.lowBits] at hgt
              exact le_trans (by omega) (Nat.mod_le out.length (2 ^ 256))
            have hfmp_read : (mem.wordAt (Bytes.toU256 [0x40]).toNat).toNat ≥ 0x60 := by
              have h40 : (Bytes.toU256 [0x40]).toNat = 0x40 := by decide
              rw [h40]; exact hfmp.1
            have hret_pred := c53_decode_uint256_spec hs hst hm hw hfmp_read
            cases o with
            | halted e =>
              cases e with
              | finished _ _ => exact False.elim hret_pred
              | reverted _ _ => trivial
              | halted _ _ => trivial
            | returned sf =>
              obtain ⟨hstf, hmf, hwf⟩ := hret_pred
              have h40 : (Bytes.toU256 [0x40]).toNat = 0x40 := by decide
              set fmp := mem.wordAt 0x40
              have hfmp_eq : mem.wordAt (Bytes.toU256 [0x40]).toNat = fmp := by rw [h40]
              have h20_n : (Bytes.toU256 [0x20]).toNat = 32 := by decide
              have h4 : Bytes.toU256 [0x04] = Nat.toU256 4 := by decide
              have h24_n : (Bytes.toU256 [0x24]).toNat = 0x24 := by decide
              have hcd_dec := balanceOf_calldata_decode mem fmp.toNat ctx.recipient
              rw [hfmp_eq, h24_n, h4, U256.toNat_add_toU256_of_lt (x := fmp) (n := 4) (by omega)] at hcd
              have hm_eq_fmp : s_sc.memory.wordAt fmp.toNat = Bytes.toU256 (out.take 32) := by
                rw [hmem_sc, hfmp_eq, h20_n]
                exact Memory.wordAt_write_take32 _ fmp.toNat out h32len
              have hmem_pre : ∀ j, j < 0x40 → s_sc.memory.byteAt j = mem.byteAt j := by
                intro j hj
                rw [hmem_sc, hfmp_eq]
                have hno_oi : j < fmp.toNat := by omega
                rw [Memory.byteAt_write_of_lt hno_oi, Memory.byteAt_extends, hm_pre j]
                have hj2 : j < (mem.wordAt (Bytes.toU256 [0x40]).toNat + Bytes.toU256 [0x04]).toNat := by
                  rw [hfmp_eq, h4, U256.toNat_add_toU256_of_lt (x := fmp) (n := 4) (by omega)]
                  omega
                have hno_m1 : j < (mem.wordAt (Bytes.toU256 [0x40]).toNat).toNat := by
                  rw [hfmp_eq]; exact hno_oi
                exact (Memory.byteAt_write_of_lt hj2).trans (Memory.byteAt_write_of_lt hno_m1)
              have hdw : Blanc.Chain.decodedWord? c.result = some (Bytes.toU256 (out.take 32)).toNat := by
                rw [hres]
                unfold Blanc.Chain.decodedWord? Blanc.Chain.replyWord
                simp only [h32len, ↓reduceIte, Nat.mul_zero, List.drop_zero]
                rw [List.take_append_of_le_length h32len]
              rw [hfmp_eq, hm_eq_fmp] at hstf
              dsimp only [ReturnsPred]
              rw [hwf]
              refine ⟨c, hc, hctx, hk, hist, ?_, ?_, ?_, hew, Bytes.toU256 (out.take 32),
                hdw, hst_static, hstf,
                fun a k => (hst_static.1 a k).trans (congrArg (fun w => (w.state.get a).storage.get k) hew),
                hst_static.2.trans (congrArg World.transientStorage hew),
                fun j hj => ?_⟩
              · rw [hrec, mask160_and_toAddress]
              · rw [hcd]; exact hcd_dec.2.1
              · rw [hcd]; exact hcd_dec.2.2
              · exact (hmf j (.inl hj)).trans (hmem_pre j hj)
          · intro s hgt hs hst hm hw hrd
            dsimp only [t_3b21_c149] at hs
            step_runp_rd_all
            apply runp_jump hs hst hm hw
            intro s g hg hs hst hm hw
            have hcert53 : cert.prog[53]? = some t_3b08_c53 := rfl
            rw [hcert53] at hg
            obtain ⟨rfl⟩ := Option.some.inj hg
            dsimp only [t_3b08_c53] at hs
            step_runp_all
            norm_stack_runp hst
            apply runp_callNext_ret hs hst hm hw
            · intro s₁ g o_k hg hst₁ hm₁ hw₁ hs₁
              have hcert138 : cert.prog[138]? = some t_2e2e_c138 := rfl
              rw [hcert138] at hg
              obtain ⟨rfl⟩ := Option.some.inj hg
              exact c138_world_spec hs₁ hst₁ hm₁ hw₁
            · intro s₁ s₂ _ _ _ ⟨hst, _, hw⟩ hs
              have hm : s₂.memory.ByteEq s₂.memory := Memory.ByteEq.refl _
              dsimp only [t_3b15_c53] at hs
              step_runp_all
              apply runp_branch hs hst hm hw
              · intro _ hwz _ _ _ _
                have hlt32 : out.length.toU256.toNat < 32 := by
                  have h20 : Bytes.toU256 [0x20] = (0x20 : U256) := by decide
                  rw [h20, U256.gtCheck_ne_zero_iff, U256.lt_iff_toNat_lt_toNat,
                    show (0x20 : U256).toNat = 32 by decide] at hgt
                  exact hgt
                have hsub : ((mem.wordAt (Bytes.toU256 [0x40]).toNat + out.length.toU256) -
                    mem.wordAt (Bytes.toU256 [0x40]).toNat) = out.length.toU256 :=
                  u256_add_sub_cancel_left _ _
                rw [hsub] at hwz
                have hslt := sltCheck_32_of_lt ⟨out.length.toU256.toNat, hlt32⟩
                rw [toU256_toNat] at hslt
                exact absurd hwz hslt
              · intro s _ hs _ _ _
                exact runp_revertOnly_ret rfl hs
      · intro _ hne _ _ _ _ _
        exact absurd rfl hne

/-! ### Part C3: Remaining callees (`c193`, `c129`, `c45`, `c131`, `c130`) -/

private theorem deltaSlot_keccak (m : Memory) (target tok : U256) :
    (((m.write 0 (target &&& mask160).toBytes).write 0x20 (tok &&& mask160).toBytes).read 0 0x40).1.keccak =
      deltaSlotU256 target tok := by
  set m1 := m.write 0 (target &&& mask160).toBytes
  set m2 := m1.write 0x20 (tok &&& mask160).toBytes
  have hlen_t : (target &&& mask160).toBytes.length = 32 := by
    simp only [U256.toBytes, List.length_append, U128.length_toBytes]
  have hlen_k : (tok &&& mask160).toBytes.length = 32 := by
    simp only [U256.toBytes, List.length_append, U128.length_toBytes]
  have hdisj : m2.AgreeOn 0 32 m1 :=
    Memory.agreeOn_write_of_disjoint m1 32 0 32 (tok &&& mask160).toBytes (.inr (by omega))
  have h0 : (m2.read 0 32).1 = (target &&& mask160).toBytes := by
    rw [Memory.read_eq_of_agreeOn hdisj, ← hlen_t]
    exact Memory.read_write_exact m 0 (target &&& mask160).toBytes
  have h1 : (m2.read 32 32).1 = (tok &&& mask160).toBytes := by
    rw [← hlen_k]
    exact Memory.read_write_exact m1 32 (tok &&& mask160).toBytes
  have h64 : (m2.read 0 0x40).1 = (target &&& mask160).toBytes ++ (tok &&& mask160).toBytes := by
    change (m2.read 0 (32 + 32)).1 = _
    rw [Memory.read_append, h0, h1]
  rw [h64]
  rfl

private theorem countSlotU256_ne_syncedCurrency : countSlotU256 ≠ syncedCurrencySlotU256 := by decide
private theorem countSlotU256_ne_syncedReserve : countSlotU256 ≠ syncedReserveSlotU256 := by decide

private theorem u256_add_zero (x : U256) : x + 0 = x := by
  apply U256.toNat_inj
  rw [U256.toNat_add, U256.toNat_zero, Nat.add_zero, Nat.lowBits, Nat.mod_eq_of_lt (U256.toNat_lt x)]

private theorem u256_and_zero (x : U256) : x.and 0 = 0 := by
  rcases x with ⟨⟨_, _⟩, ⟨_, _⟩⟩
  exact Prod.ext (Prod.ext UInt64.and_zero UInt64.and_zero)
    (Prod.ext UInt64.and_zero UInt64.and_zero)

/-- `c193`: updates `tstore[slot] := cur + delta` and adjusts `countSlot` when crossing zero,
preserving `world.state`, other addresses' transient storage, and all `k ∉ {slot, countSlot}`. -/
theorem c193_accountDelta_body_spec {T : Frame.Run.Node} {ctx : CallContext} {s : Frame.State}
    {slot delta retAddr : U256} {rest : List U256} {mem : Memory} {w0 : World} {o : Outcome}
    (hslot_cnt : slot ≠ countSlotU256)
    (hs : SFunc.RunP (StepIn T) cert.prog ctx s t_3126_c193 o)
    (hst : s.stack = slot :: delta :: retAddr :: rest) (hm : s.memory.ByteEq mem) (hw : s.world = w0) :
    ReturnsPred (fun s' =>
      s'.stack = rest ∧
        s'.memory.ByteEq mem ∧
        s'.world.state = w0.state ∧
        (∀ a, a ≠ ctx.recipient → s'.world.transientStorage.getD a .empty = w0.transientStorage.getD a .empty) ∧
        (s'.world.transientStorage.getD ctx.recipient .empty).get slot =
          (w0.transientStorage.getD ctx.recipient .empty).get slot + delta ∧
        ∀ k, k ≠ slot → k ≠ countSlotU256 →
          (s'.world.transientStorage.getD ctx.recipient .empty).get k =
            (w0.transientStorage.getD ctx.recipient .empty).get k) o := by
  dsimp only [t_3126_c193] at hs
  step_runp_all
  norm_stack_runp hst
  have hcert173 : cert.prog[173]? = some t_3b29_c173 := rfl
  apply runp_callNext_ret hs hst hm hw
  · intro s₁ g o_k hg hst₁ hm₁ hw₁ hs₁
    rw [hcert173] at hg
    obtain ⟨rfl⟩ := Option.some.inj hg
    exact c173_checked_add_spec hs₁ hst₁ hm₁ hw₁
  · intro s₁ s₂ _ _ _ ⟨hst, hm, hw⟩ hs
    dsimp only [t_3132_c193] at hs
    step_runp_all
    norm_stack_runp hst
    apply runp_tstore hs hst hm
    intro s hs hst hm hwst_t hself_t hotherk_t hothera_t
    rw [hw] at hwst_t hotherk_t hothera_t
    have hw : s.world = s.world := rfl
    step_runp_all
    apply runp_branch hs hst hm hw
    · intro s _ hs hst hm hw
      dsimp only [t_313a_c193] at hs
      step_runp_all
      have hw1 := hw
      apply runp_tstore hs hst hm
      intro s hs hst hm hwst_c _ hotherk_c hothera_c
      have hw : s.world = s.world := rfl
      dsimp only [t_31a1_c193] at hs
      step_runp_all
      apply runp_ret hs hst hm hw
      intro sf hstf hmf hwf
      refine ⟨hstf, hmf, ?_, fun a ha => ?_, ?_, fun k hk1 hk2 => ?_⟩
      · rw [hwf, hwst_c, hw1, hwst_t]
      · rw [hwf, hothera_c a ha, hw1, hothera_t a ha]
      · rw [hwf, hotherk_c slot hslot_cnt, hw1, hself_t]
      · rw [hwf, hotherk_c k hk2, hw1, hotherk_t k hk1]
    · intro s _ hs hst hm hw
      dsimp only [t_31a3_c193] at hs
      step_runp_all
      apply runp_branch hs hst hm hw
      · intro s _ hs hst hm hw
        dsimp only [t_31a9_c193] at hs
        apply runp_ret hs hst hm hw
        intro sf hstf hmf hwf
        refine ⟨hstf, hmf, ?_, fun a ha => ?_, ?_, fun k hk1 _ => ?_⟩
        · rw [hwf, hwst_t]
        · rw [hwf, hothera_t a ha]
        · rw [hwf, hself_t]
        · rw [hwf, hotherk_t k hk1]
      · intro s _ hs hst hm hw
        dsimp only [t_31aa_c193] at hs
        step_runp_all
        have hw1 := hw
        apply runp_tstore hs hst hm
        intro s hs hst hm hwst_c _ hotherk_c hothera_c
        have hw : s.world = s.world := rfl
        apply runp_ret hs hst hm hw
        intro sf hstf hmf hwf
        refine ⟨hstf, hmf, ?_, fun a ha => ?_, ?_, fun k hk1 hk2 => ?_⟩
        · rw [hwf, hwst_c, hw1, hwst_t]
        · rw [hwf, hothera_c a ha, hw1, hothera_t a ha]
        · rw [hwf, hotherk_c slot hslot_cnt, hw1, hself_t]
        · rw [hwf, hotherk_c k hk2, hw1, hotherk_t k hk1]

/-- `c129` (`_accountDelta`): updates `tstore[deltaSlot(target, tok)] += signextend 15 delta`,
preserving persistent storage, bytes `j ≥ 0x40` of `mem`, other addresses' transient storage,
and keys `k ∉ {deltaSlot(target, tok), countSlotU256}`. -/
theorem c129_accountDelta_spec {T : Frame.Run.Node} {ctx : CallContext} {s : Frame.State}
    {tok delta target retAddr : U256} {rest : List U256} {mem : Memory} {w0 : World} {o : Outcome}
    (hslot_cnt : deltaSlotU256 target tok ≠ countSlotU256)
    (hs : SFunc.RunP (StepIn T) cert.prog ctx s t_30f0_c129 o)
    (hst : s.stack = tok :: delta :: target :: retAddr :: rest) (hm : s.memory.ByteEq mem) (hw : s.world = w0) :
    ReturnsPred (fun s' =>
      s'.stack = rest ∧
        (∀ j, 0x40 ≤ j → s'.memory.byteAt j = mem.byteAt j) ∧
        s'.world.state = w0.state ∧
        (∀ a, a ≠ ctx.recipient → s'.world.transientStorage.getD a .empty = w0.transientStorage.getD a .empty) ∧
        (s'.world.transientStorage.getD ctx.recipient .empty).get (deltaSlotU256 target tok) =
          (w0.transientStorage.getD ctx.recipient .empty).get (deltaSlotU256 target tok) +
            (Bytes.toU256 [0x0f]).signextend delta ∧
        ∀ k, k ≠ deltaSlotU256 target tok → k ≠ countSlotU256 →
          (s'.world.transientStorage.getD ctx.recipient .empty).get k =
            (w0.transientStorage.getD ctx.recipient .empty).get k) o := by
  dsimp only [t_30f0_c129] at hs
  step_runp_all
  norm_stack_runp hst
  apply runp_branch hs hst hm hw
  · intro s _ hs hst hm hw
    dsimp only [t_30fd_c129] at hs
    step_runp_all
    norm_stack_runp hst
    have h0 : (Bytes.toU256 []).toNat = 0 := by decide
    have h20 : (Bytes.toU256 [0x20]).toNat = 0x20 := by decide
    have h40 : (Bytes.toU256 [0x40]).toNat = 0x40 := by decide
    have hmask : Bytes.toU256 [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
        0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff] = mask160 := rfl
    have hand_eq : ∀ a b : U256, a.and b = a &&& b := fun _ _ => rfl
    rw [h0, h20, h40, hmask, hand_eq target mask160, hand_eq tok mask160, deltaSlot_keccak] at hst
    apply runp_jump hs hst hm hw
    intro s g hg hs hst hm hw
    have hcert193 : cert.prog[193]? = some t_3126_c193 := rfl
    rw [hcert193] at hg
    obtain ⟨rfl⟩ := Option.some.inj hg
    have h193 := c193_accountDelta_body_spec hslot_cnt hs hst hm hw
    cases o with
    | halted e =>
      cases e with
      | finished _ _ => exact False.elim h193
      | reverted _ _ => trivial
      | halted _ _ => trivial
    | returned sf =>
      obtain ⟨hstf, hmf, hwst, hothera, hself, hotherk⟩ := h193
      refine ⟨hstf, fun j hj => ?_, hwst, hothera, hself, hotherk⟩
      rw [hmf j]
      have hj2 : 0x20 + 32 ≤ j := by omega
      have hj1 : 0 + 32 ≤ j := by omega
      exact (Memory.byteAt_write_of_ge hj2).trans (Memory.byteAt_write_of_ge hj1)
  · intro s hwz hs hst hm hw
    have hse0 : (Bytes.toU256 [0x0f]).signextend delta = 0 := by
      rw [U256.eqCheck_ne_zero_iff] at hwz
      exact hwz
    dsimp only [t_31f3_c129] at hs
    step_runp_all
    apply runp_ret hs hst hm hw
    intro sf hstf hmf hwf
    rw [hwf, hse0]
    refine ⟨hstf, fun j _ => hmf j, rfl, fun _ _ => rfl, ?_, fun _ _ _ => rfl⟩
    rw [u256_add_zero]

private theorem u8_highBit_false_of_lt {b : UInt8} (hb : b.toNat < 128) :
    b.highBit = false := by
  have hand_le : b.toNat &&& 128 ≤ b.toNat := Nat.and_le_left
  have hlt : b.toNat &&& 128 < 128 := lt_of_le_of_lt hand_le hb
  have hzero : b.toNat &&& 128 = 0 := by
    rw [show (b.toNat &&& 128) = (b.toNat &&& 128) % 2 ^ 7 from (Nat.mod_eq_of_lt hlt).symm,
      ← Nat.and_two_pow_sub_one_eq_mod _ 7, Nat.and_assoc,
      show (128 &&& (2 ^ 7 - 1) : Nat) = 0 by decide, Nat.and_zero]
  have h80 : (b &&& 0x80) = 0 := by
    rw [← UInt8.toNat_inj, UInt8.toNat_and]
    exact hzero
  rw [UInt8.highBit, h80]
  rfl

private theorem u64_and_mask64_self (a : UInt64) :
    (0xffffffffffffffff : UInt64) &&& a = a := by
  rw [UInt64.and_comm, ← UInt64.toNat_inj, UInt64.toNat_and,
    show (0xffffffffffffffff : UInt64).toNat = 2 ^ 64 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_eq_of_lt a.toBitVec.isLt

private theorem signextend_15_of_lt {x : U256} (hx : x.toNat < 2 ^ 127) :
    (Bytes.toU256 [0x0f]).signextend x = x := by
  have h15lt : Bytes.toU256 [0x0f] < (31 : U256) := by decide
  unfold U256.signextend
  simp only [h15lt, ↓reduceDIte]
  rcases x with ⟨⟨hi1, hi0⟩, ⟨lo1, lo0⟩⟩
  have hx1_nat : U128.toNat ⟨hi1, hi0⟩ = 0 := by
    have h128 : U256.toNat ⟨⟨hi1, hi0⟩, ⟨lo1, lo0⟩⟩ >>> 128 = 0 :=
      Nat.shiftRight_eq_zero _ _ (by omega)
    dsimp only [U256.toNat] at h128
    rw [Nat.shiftRight_or_distrib, Nat.shiftLeft_shiftRight,
      Nat.shiftRight_eq_zero _ _ (@U128.toNat_lt ⟨lo1, lo0⟩), Nat.or_zero] at h128
    exact h128
  have hhi1 : hi1 = 0 := by
    have h64 : U128.toNat ⟨hi1, hi0⟩ >>> 64 = 0 := by
      rw [hx1_nat]; rfl
    dsimp only [U128.toNat] at h64
    rw [Nat.shiftRight_or_distrib, Nat.shiftLeft_shiftRight,
      Nat.shiftRight_eq_zero _ _ (UInt64.toNat_lt hi0), Nat.or_zero] at h64
    exact UInt64.toNat_inj.mp h64
  have hhi0 : hi0 = 0 := by
    rw [hhi1] at hx1_nat
    dsimp only [U128.toNat] at hx1_nat
    rw [show (0 : UInt64).toNat = 0 from rfl, show (0 : Nat) <<< 64 = 0 from rfl, Nat.zero_or] at hx1_nat
    exact UInt64.toNat_inj.mp hx1_nat
  subst hhi1 hhi0
  have hx2_nat : U128.toNat ⟨lo1, lo0⟩ < 2 ^ 127 := by
    dsimp only [U256.toNat] at hx
    rw [show U128.toNat ⟨0, 0⟩ = 0 from rfl,
      show (0 : Nat) <<< 128 = 0 from rfl, Nat.zero_or] at hx
    exact hx
  have hlo1 : lo1.toNat < 2 ^ 63 := by
    have h64 : U128.toNat ⟨lo1, lo0⟩ >>> 64 < 2 ^ 63 := by
      rw [Nat.shiftRight_eq_div_pow]
      omega
    dsimp only [U128.toNat] at h64
    rw [Nat.shiftRight_or_distrib, Nat.shiftLeft_shiftRight,
      Nat.shiftRight_eq_zero _ _ (UInt64.toNat_lt lo0), Nat.or_zero] at h64
    exact h64
  have hidx : 32 - ((Bytes.toU256 [0x0f]).toNat + 1) = 16 := by decide
  simp only [hidx]
  have hz_lt :
      ((Bytes.pack (U256.toBytes ⟨⟨0, 0⟩, ⟨lo1, lo0⟩⟩) 32)[16]'(by
          rw [Bytes.pack, List.length_takeRightD]; omega)).toNat < 128 := by
    change ((((lo1 >>> 32).toUInt32 >>> 16).toUInt16 >>> 8).toUInt8).toNat < 128
    rw [UInt16.toNat_toUInt8, UInt16.toNat_shiftRight,
      show (8 : UInt16).toNat % 16 = 8 from rfl,
      UInt32.toNat_toUInt16, UInt32.toNat_shiftRight,
      show (16 : UInt32).toNat % 32 = 16 from rfl,
      UInt64.toNat_toUInt32, UInt64.toNat_shiftRight,
      show (32 : UInt64).toNat % 64 = 32 from rfl]
    simp only [Nat.shiftRight_eq_div_pow]
    omega
  simp only [u8_highBit_false_of_lt hz_lt]
  dsimp only [cond]
  rw [show (U256.max >>> (256 - 8 * ((Bytes.toU256 [0x0f]).toNat + 1))) =
      Nat.toU256 (2 ^ 128 - 1) by decide]
  exact Prod.ext rfl (Prod.ext (u64_and_mask64_self lo1) (u64_and_mask64_self lo0))

/-- `c45`: casts `rawAmt` (`< 2^127`) to `int128` via `c128` and calls `c129` to post
`delta(target, tok) += rawAmt`, returning `rawAmt :: rest`. -/
theorem c45_spec {T : Frame.Run.Node} {ctx : CallContext} {s : Frame.State}
    {tok target ret45 d4 rawAmt : U256} {rest : List U256} {mem : Memory} {w0 : World} {o : Outcome}
    (hslot_cnt : deltaSlotU256 target tok ≠ countSlotU256)
    (hs : SFunc.RunP (StepIn T) cert.prog ctx s t_3473_c45 o)
    (hst : s.stack = tok :: target :: ret45 :: d4 :: rawAmt :: rest)
    (hm : s.memory.ByteEq mem) (hw : s.world = w0) :
    ReturnsPred (fun s' =>
      rawAmt.toNat < 2 ^ 127 ∧
        s'.stack = rawAmt :: rest ∧
        (∀ j, 0x40 ≤ j → s'.memory.byteAt j = mem.byteAt j) ∧
        s'.world.state = w0.state ∧
        (∀ a, a ≠ ctx.recipient → s'.world.transientStorage.getD a .empty = w0.transientStorage.getD a .empty) ∧
        (s'.world.transientStorage.getD ctx.recipient .empty).get (deltaSlotU256 target tok) =
          (w0.transientStorage.getD ctx.recipient .empty).get (deltaSlotU256 target tok) + rawAmt ∧
        ∀ k, k ≠ deltaSlotU256 target tok → k ≠ countSlotU256 →
          (s'.world.transientStorage.getD ctx.recipient .empty).get k =
            (w0.transientStorage.getD ctx.recipient .empty).get k) o := by
  dsimp only [t_3473_c45] at hs
  step_runp_all
  have hcert128 : cert.prog[128]? = some t_30aa_c128 := rfl
  apply runp_callNext_ret hs hst hm hw
  · intro s₁ g o_k hg hst₁ hm₁ hw₁ hs₁
    rw [hcert128] at hg
    obtain ⟨rfl⟩ := Option.some.inj hg
    exact c128_spec hs₁ hst₁ hm₁ hw₁
  · intro s₁ s₂ _ _ _ ⟨hlt127, hst, hm, hw⟩ hs
    dsimp only [t_347c_c45] at hs
    step_runp_all
    norm_stack_runp hst
    have hcert129 : cert.prog[129]? = some t_30f0_c129 := rfl
    apply runp_callNext_ret hs hst hm hw
    · intro s₃ g o_k hg hst₃ hm₃ hw₃ hs₃
      rw [hcert129] at hg
      obtain ⟨rfl⟩ := Option.some.inj hg
      exact c129_accountDelta_spec hslot_cnt hs₃ hst₃ hm₃ hw₃
    · intro s₃ s₄ _ _ _ ⟨hst, hm_ge, hwst, hothera, hself, hotherk⟩ hs
      have hm : s₄.memory.ByteEq s₄.memory := Memory.ByteEq.refl _
      have hw : s₄.world = s₄.world := rfl
      dsimp only [t_31a1_c45] at hs
      step_runp_all
      apply runp_ret hs hst hm hw
      intro sf hstf hmf hwf
      have hse_raw : U256.signextend 15 rawAmt = rawAmt := by
        have h0f : Bytes.toU256 [0x0f] = 15 := by decide
        rw [← h0f]; exact signextend_15_of_lt hlt127
      have hse_dbl : (Bytes.toU256 [0x0f]).signextend (U256.signextend 15 rawAmt) = rawAmt := by
        rw [hse_raw]; exact signextend_15_of_lt hlt127
      rw [hse_dbl] at hself
      rw [hwf]
      refine ⟨hlt127, hstf, fun j hj => (hmf j).trans (hm_ge j hj), hwst, hothera, hself, hotherk⟩

/-- `c131` (`_settle`, ERC-20 synced currency branch `tok &&& mask160 ≠ 0`):
calls `c149` (`balanceOf(manager)` `STATICCALL` -> `bal`), subtracts `res := syncedReserve` via `c123`,
clears `syncedCurrencySlot := 0`, and posts `delta(caller, tok) += paid` via `c45`. -/
theorem c131_settle_erc20_spec {T : Frame.Run.Node} {ctx : CallContext} {s : Frame.State}
    {target ret131 : U256} {rest : List U256} {mem : Memory} {w0 : World} {o : Outcome}
    (hctx_mgr : ctx.recipient = manager)
    (hn : ctx.block.rules.stateGas = none)
    (hall : AllStaticWorldPreserved T)
    (hfmp : 0x60 ≤ (mem.wordAt 0x40).toNat ∧ (mem.wordAt 0x40).toNat + 0x24 < 2 ^ 256)
    (htok : ((w0.transientStorage.getD manager .empty).get syncedCurrencySlotU256) &&& mask160 ≠ 0)
    (hslot_cnt :
      deltaSlotU256 target ((w0.transientStorage.getD manager .empty).get syncedCurrencySlotU256) ≠
        countSlotU256)
    (hslot_sc :
      deltaSlotU256 target ((w0.transientStorage.getD manager .empty).get syncedCurrencySlotU256) ≠
        syncedCurrencySlotU256)
    (hs : SFunc.RunP (StepIn T) cert.prog ctx s t_342d_c131 o)
    (hst : s.stack = target :: ret131 :: rest) (hm : s.memory.ByteEq mem) (hw : s.world = w0) :
    ReturnsPred (fun s' =>
      let tok := (w0.transientStorage.getD manager .empty).get syncedCurrencySlotU256
      let res := (w0.transientStorage.getD manager .empty).get syncedReserveSlotU256
      ctx.value = 0 ∧
        ∃ c ∈ Frame.Run.calls T.run,
          c.site.node.start.context = ctx ∧
          c.child.message.kind = .call ∧
          c.child.message.context.isStatic = true ∧
          c.child.message.context.recipient = tok.toAddress ∧
          Blanc.Chain.calldataSelector c.child.message.context.calldata = Blanc.Chain.selBalanceOf ∧
          Blanc.Chain.calldataWord c.child.message.context.calldata 0 = manager.toU256.toNat ∧
          c.child.enteredWorld = w0 ∧
          ∃ bal paid : U256,
            Blanc.Chain.decodedWord? c.result = some bal.toNat ∧
            res.toNat ≤ bal.toNat ∧
            paid = bal - res ∧
            paid.toNat < 2 ^ 127 ∧
            s'.stack = paid :: rest ∧
            (∀ a k, (s'.world.state.get a).storage.get k = (w0.state.get a).storage.get k) ∧
            (s'.world.transientStorage.getD manager .empty).get syncedCurrencySlotU256 = 0 ∧
            (s'.world.transientStorage.getD manager .empty).get (deltaSlotU256 target tok) =
              (w0.transientStorage.getD manager .empty).get (deltaSlotU256 target tok) + paid) o := by
  dsimp only [t_342d_c131] at hs
  step_runp_all
  norm_stack_runp hst
  have hsc_slot : Bytes.toU256 [0x27, 0xe0, 0x98, 0xc5, 0x05, 0xd4, 0x4e, 0xc3, 0x57, 0x40, 0x04,
      0xbc, 0xa0, 0x52, 0xaa, 0xbf, 0x76, 0xbd, 0x35, 0x00, 0x4c, 0x18, 0x20, 0x99, 0xd8, 0xc5,
      0x75, 0xfb, 0x23, 0x85, 0x93, 0xb9] = syncedCurrencySlotU256 := rfl
  have hsr_slot : Bytes.toU256 [0x1e, 0x07, 0x45, 0xa7, 0xdb, 0x16, 0x23, 0x98, 0x1f, 0x0b, 0x2a,
      0x5d, 0x42, 0x32, 0x36, 0x4c, 0x00, 0x78, 0x72, 0x66, 0xeb, 0x75, 0xad, 0x54, 0x6f, 0x19,
      0x0e, 0x6c, 0xeb, 0xe9, 0xbd, 0x95] = syncedReserveSlotU256 := rfl
  have hmask : Bytes.toU256 [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
      0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff] = mask160 := rfl
  have hand_eq : ∀ a b : U256, a.and b = a &&& b := fun _ _ => rfl
  rw [hctx_mgr, hsc_slot, hmask, hand_eq, u256_and_comm] at hst
  apply runp_branch hs hst hm hw
  · intro _ hwz _ _ _ _
    exact absurd hwz (by rw [u256_and_comm]; exact htok)
  · intro s _ hs hst hm hw
    dsimp only [t_3482_c131] at hs
    step_runp_all
    apply runp_branch hs hst hm hw
    · intro s hval hs hst hm hw
      dsimp only [t_3488_c131] at hs
      step_runp_all
      norm_stack_runp hst
      rw [hctx_mgr, hsr_slot] at hst
      have hcert149 : cert.prog[149]? = some t_3a92_c149 := rfl
      apply runp_callNext_ret hs hst hm hw
      · intro s₁ g o_k hg hst₁ hm₁ hw₁ hs₁
        rw [hcert149] at hg
        obtain ⟨rfl⟩ := Option.some.inj hg
        exact c149_balanceOfSelf_spec htok hn hall hfmp hs₁ hst₁ hm₁ hw₁
      · intro s₁ s₂ _ _ _ ⟨c, hc, hctx, hk, hist, hrec, hcd, harg0, hew, bal, hdw, _,
            hst, hstor, hts, _⟩ hs
        have hm : s₂.memory.ByteEq s₂.memory := Memory.ByteEq.refl _
        have hw : s₂.world = s₂.world := rfl
        dsimp only [t_34b9_c131] at hs
        step_runp_all
        have hcert123 : cert.prog[123]? = some t_2fed_c123 := rfl
        apply runp_callNext_ret hs hst hm hw
        · intro s₃ g o_k hg hst₃ hm₃ hw₃ hs₃
          rw [hcert123] at hg
          obtain ⟨rfl⟩ := Option.some.inj hg
          exact c123_spec hs₃ hst₃ hm₃ hw₃
        · intro s₃ s₄ _ _ _ ⟨hle, hst, hm, hw₄⟩ hs
          have hw : s₄.world = s₄.world := rfl
          dsimp only [t_34be_c131] at hs
          step_runp_all
          norm_stack_runp hst
          apply runp_tstore hs hst hm
          intro s hs hst hm hwst_clr hself_clr hotherk_clr hothera_clr
          rw [hw, hw₄] at hwst_clr hotherk_clr hothera_clr
          rw [hctx_mgr] at hself_clr hotherk_clr hothera_clr
          rw [hsc_slot] at hself_clr hotherk_clr
          have hw : s.world = s.world := rfl
          step_runp_all
          apply runp_jump hs hst hm hw
          intro s g hg hs hst hm hw_j
          have hcert45 : cert.prog[45]? = some t_3473_c45 := rfl
          rw [hcert45] at hg
          obtain ⟨rfl⟩ := Option.some.inj hg
          have h45 := c45_spec hslot_cnt hs hst hm hw_j
          cases o with
          | halted e =>
            cases e with
            | finished _ _ => exact False.elim h45
            | reverted _ _ => trivial
            | halted _ _ => trivial
          | returned sf =>
            obtain ⟨hlt127, hstf, _, hwst45, _, hself45, hotherk45⟩ := h45
            refine ⟨hval, c, hc, hctx, hk, hist, hrec, hcd, ?_, hew, bal, _, hdw, hle, rfl,
              hlt127, hstf, fun a k => ?_, ?_, ?_⟩
            · rw [← hctx_mgr]; exact harg0
            · have heq := congrArg (fun st => (st.get a).storage.get k) hwst45
              rw [hwst_clr] at heq
              exact heq.trans (hstor a k)
            · rw [hctx_mgr] at hotherk45
              exact (hotherk45 syncedCurrencySlotU256 hslot_sc.symm
                countSlotU256_ne_syncedCurrency.symm).trans hself_clr
            · rw [hctx_mgr] at hself45
              rw [hself45, hotherk_clr _ hslot_sc, hts]
    · intro s _ hs _ _ _
      exact runp_revertOnly_ret rfl hs

/-- Helper showing `c130`'s ERC-20 `CALL` memory layout (`0xa9059cbb`, `to &&& mask160`, `amount`)
produces exact `transfer(to, amount)` calldata (`selector = selTransfer`, `arg0 = to.toAddress`,
`arg1 = amount`). -/
private theorem transfer_calldata_decode (m : Memory) (fmp : Nat) (toWord amount : U256) :
    let selWord : U256 := Bytes.toU256
      [0xa9, 0x05, 0x9c, 0xbb, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
       0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
       0x00, 0x00]
    let m1 := m.write fmp selWord.toBytes
    let m2 := m1.write (fmp + 4) (toWord &&& mask160).toBytes
    let m3 := m2.write (fmp + 0x24) amount.toBytes
    let cd := (m3.read fmp 0x44).1
    cd.length = 0x44 ∧
      Blanc.Chain.calldataSelector cd = Blanc.Chain.selTransfer ∧
      Blanc.Chain.calldataWord cd 0 = toWord.toAddress.toU256.toNat ∧
      Blanc.Chain.calldataWord cd 1 = amount.toNat := by
  intro selWord m1 m2 m3 cd
  have hlen_cd : cd.length = 0x44 := m3.read_length fmp 0x44
  have hlen32_to : (toWord &&& mask160).toBytes.length = 32 := by
    simp only [U256.toBytes, List.length_append, U128.length_toBytes]
  have hlen32_am : amount.toBytes.length = 32 := by
    simp only [U256.toBytes, List.length_append, U128.length_toBytes]
  have hdisj_0_4 : m3.AgreeOn fmp (fmp + 4) m1 := by
    intro j hj1 hj2
    have hdisj3 : m3.AgreeOn fmp (fmp + 4) m2 :=
      Memory.agreeOn_write_of_disjoint m2 (fmp + 0x24) fmp (fmp + 4) amount.toBytes (.inr (by omega))
    have hdisj2 : m2.AgreeOn fmp (fmp + 4) m1 :=
      Memory.agreeOn_write_of_disjoint m1 (fmp + 4) fmp (fmp + 4) (toWord &&& mask160).toBytes
        (.inr (by omega))
    exact (hdisj3 j hj1 hj2).trans (hdisj2 j hj1 hj2)
  have h0_4 : (m3.read fmp 4).1 = [0xa9, 0x05, 0x9c, 0xbb] := by
    rw [Memory.read_eq_of_agreeOn hdisj_0_4]
    have h4 : (m1.read fmp 4).1 = selWord.toBytes.take 4 := by
      have hm1 : (m1.read fmp 32).1 = selWord.toBytes := by
        have hlen32 : selWord.toBytes.length = 32 := rfl
        rw [← hlen32]; exact Memory.read_write_exact m fmp selWord.toBytes
      have h32 : (32 : Nat) = 4 + 28 := rfl
      rw [h32, Memory.read_append] at hm1
      have htake := congrArg (List.take 4) hm1
      rw [List.take_append_of_le_length (by rw [Memory.read_length]),
        List.take_of_length_le (by rw [Memory.read_length])] at htake
      exact htake
    rw [h4]
    decide +kernel
  have h4_36 : (m3.read (fmp + 4) 32).1 = (toWord &&& mask160).toBytes := by
    have hdisj : m3.AgreeOn (fmp + 4) (fmp + 4 + 32) m2 :=
      Memory.agreeOn_write_of_disjoint m2 (fmp + 0x24) (fmp + 4) (fmp + 4 + 32) amount.toBytes
        (.inr (by omega))
    rw [Memory.read_eq_of_agreeOn hdisj, ← hlen32_to]
    exact Memory.read_write_exact m1 (fmp + 4) (toWord &&& mask160).toBytes
  have h36_68 : (m3.read (fmp + 0x24) 32).1 = amount.toBytes := by
    rw [← hlen32_am]
    exact Memory.read_write_exact m2 (fmp + 0x24) amount.toBytes
  have hcd_eq : cd = [0xa9, 0x05, 0x9c, 0xbb] ++ (toWord &&& mask160).toBytes ++ amount.toBytes := by
    change (m3.read fmp (4 + 64)).1 = _
    rw [Memory.read_append, h0_4]
    change [0xa9, 0x05, 0x9c, 0xbb] ++ (m3.read (fmp + 4) (32 + 32)).1 = _
    rw [Memory.read_append, h4_36, show fmp + 4 + 32 = fmp + 0x24 from by omega, h36_68,
      List.append_assoc]
  have hsel : Blanc.Chain.calldataSelector cd = Blanc.Chain.selTransfer := by
    unfold Blanc.Chain.calldataSelector Blanc.Chain.selTransfer
    rw [hcd_eq]
    have hsel_num :
        (Bytes.toU256 (((([0xa9, 0x05, 0x9c, 0xbb] ++ (toWord &&& mask160).toBytes) ++
          amount.toBytes) ++ List.replicate 4 0).take 4)).toNat = 0xa9059cbb := by
      rw [List.append_assoc, List.append_assoc, List.take_append_of_le_length (by decide)]
      decide
    rw [hsel_num]
    decide +kernel
  have harg0 : Blanc.Chain.calldataWord cd 0 = toWord.toAddress.toU256.toNat := by
    unfold Blanc.Chain.calldataWord
    rw [hcd_eq, List.append_assoc]
    have hdrop4 : ([0xa9, 0x05, 0x9c, 0xbb] ++ ((toWord &&& mask160).toBytes ++ amount.toBytes)).drop 4 =
        (toWord &&& mask160).toBytes ++ amount.toBytes := by
      rw [List.drop_append_of_le_length (by decide)]
      exact List.nil_append _
    rw [Nat.mul_zero, Nat.add_zero, hdrop4, List.append_assoc,
      List.take_append_of_le_length (show 32 ≤ (toWord &&& mask160).toBytes.length from hlen32_to.ge),
      List.take_of_length_le (show (toWord &&& mask160).toBytes.length ≤ 32 from hlen32_to.le),
      U256.toU256_toBytes, mask160_and_toAddress_toU256]
  have harg1 : Blanc.Chain.calldataWord cd 1 = amount.toNat := by
    unfold Blanc.Chain.calldataWord
    rw [hcd_eq, List.append_assoc]
    have hdrop36 :
        ([0xa9, 0x05, 0x9c, 0xbb] ++ ((toWord &&& mask160).toBytes ++ amount.toBytes)).drop 36 =
          amount.toBytes := by
      have h36 : (36 : Nat) = ([0xa9, 0x05, 0x9c, 0xbb] ++ (toWord &&& mask160).toBytes).length := by
        rw [List.length_append, hlen32_to]; decide
      rw [← List.append_assoc, h36, List.drop_left]
    rw [show 4 + 32 * 1 = 36 by decide, hdrop36,
      List.take_append_of_le_length (show 32 ≤ amount.toBytes.length from hlen32_am.ge),
      List.take_of_length_le (show amount.toBytes.length ≤ 32 from hlen32_am.le),
      U256.toU256_toBytes]
  exact ⟨hlen_cd, hsel, harg0, harg1⟩

/-- `c130` (`Currency.transfer`, ERC-20 branch `tokWord &&& mask160 ≠ 0`):
spawns an ERC-20 `CALL` (`transfer(toWord.toAddress, amount)`, value `0`) entered at `w0`,
requires `flag = 1` and `out.length.toU256 = 0 ∨ (32 ≤ out.length ∧ Bytes.toU256 (out.take 32) = 1)`
(otherwise reverting), returns `rest` with `s'.world = w'` and memory `[0x40, 0x60)` preserved. -/
theorem c130_transfer_erc20_spec {T : Frame.Run.Node} {ctx : CallContext} {s : Frame.State}
    {tokWord toWord amount retAddr : U256} {rest : List U256} {mem : Memory} {w0 : World} {o : Outcome}
    (htok : tokWord &&& mask160 ≠ 0)
    (hn : ctx.block.rules.stateGas = none)
    (hfmp : 0x60 ≤ (mem.wordAt 0x40).toNat ∧ (mem.wordAt 0x40).toNat + 0x44 < 2 ^ 256)
    (hs : SFunc.RunP (StepIn T) cert.prog ctx s t_31f8_c130 o)
    (hst : s.stack = tokWord :: toWord :: amount :: retAddr :: rest)
    (hm : s.memory.ByteEq mem) (hw : s.world = w0) :
    ReturnsPred (fun s' =>
      ∃ c ∈ Frame.Run.calls T.run,
        c.site.node.start.context = ctx ∧
        c.child.message.kind = .call ∧
        c.child.message.context.isStatic = ctx.isStatic ∧
        c.child.message.context.caller = ctx.recipient ∧
        c.child.message.context.recipient = tokWord.toAddress ∧
        c.child.message.context.value = 0 ∧
        Blanc.Chain.calldataSelector c.child.message.context.calldata = Blanc.Chain.selTransfer ∧
        Blanc.Chain.calldataWord c.child.message.context.calldata 0 = toWord.toAddress.toU256.toNat ∧
        Blanc.Chain.calldataWord c.child.message.context.calldata 1 = amount.toNat ∧
        c.child.enteredWorld = w0 ∧
        ∃ out gasLeft sg w' sub trail,
          c.result = .ok (.success out gasLeft sg w' sub trail) ∧
          (out.length.toU256 = 0 ∨ (32 ≤ out.length ∧ Bytes.toU256 (out.take 32) = 1)) ∧
          s'.world = w' ∧
          s'.stack = rest ∧
          (∀ j, 0x40 ≤ j → j < 0x60 → s'.memory.byteAt j = mem.byteAt j)) o := by
  dsimp only [t_31f8_c130] at hs
  step_runp_all
  norm_stack_runp hst
  have hmask : Bytes.toU256 [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
      0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff] = mask160 := rfl
  have hand_eq : ∀ a b : U256, a.and b = a &&& b := fun _ _ => rfl
  rw [hmask, hand_eq, u256_and_comm] at hst
  apply runp_branch hs hst hm hw
  · intro _ hwz _ _ _ _
    exact absurd hwz (by rw [u256_and_comm]; exact htok)
  · intro s _ hs hst hm hw
    dsimp only [t_32ea_c130] at hs
    step_runp_all
    norm_stack_runp hst
    apply runp_gas hs hst hm hw
    intro s_g g hs hst hm_pre hw
    apply runp_call hs hst hm_pre hn
    · intro s hs hst hw_fail
      have hm : s.memory.ByteEq s.memory := Memory.ByteEq.refl _
      have hw : s.world = w0 := hw_fail.trans hw
      step_runp_all
      apply runp_branch hs hst hm hw
      · intro _ h10 _ _ _ _
        have hand : ∀ b : U256, b.and 0 = 0 := u256_and_zero
        simp only [hand] at h10
        have h01 : (0 : U256).eqCheck 0 = 1 := by decide
        rw [h01] at h10
        exact absurd h10 U256.one_ne_zero
      · intro s _ hs _ _ _
        exact runp_revertOnly_ret rfl hs
    · intro s_c c out gasLeft sg w' sub trail hs hc hctx hk hist hcal hrec hval hcd hew
        hres hst hw_sc hrd hmem_c
      have hm : s_c.memory.ByteEq s_c.memory := Memory.ByteEq.refl _
      rw [hw] at hew
      have hw : s_c.world = w' := hw_sc
      step_runp_rd_all
      step_runp_all
      apply runp_branch hs hst hm hw
      · intro s hzero hs hst hm hw
        dsimp only [t_3361_c130] at hs
        step_runp_all
        apply runp_ret hs hst hm hw
        intro sf hstf hmf hwf
        have h0_n : (Bytes.toU256 []).toNat = 0 := rfl
        have h40 : (Bytes.toU256 [0x40]).toNat = 0x40 := by decide
        set fmp := mem.wordAt 0x40
        have hfmp_eq : mem.wordAt (Bytes.toU256 [0x40]).toNat = fmp := by rw [h40]
        have h20 : Bytes.toU256 [0x20] = Nat.toU256 0x20 := by decide
        have h20_n : (Bytes.toU256 [0x20]).toNat = 32 := by decide
        have h4 : Bytes.toU256 [0x04] = Nat.toU256 4 := by decide
        have h24 : Bytes.toU256 [0x24] = Nat.toU256 0x24 := by decide
        have h40_w : Bytes.toU256 [0x40] = Nat.toU256 0x40 := by decide
        have h44_n : (Bytes.toU256 [0x44]).toNat = 0x44 := by decide
        have hcd_dec := transfer_calldata_decode mem fmp.toNat toWord amount
        rw [hfmp_eq, h44_n, h4, h24,
          U256.toNat_add_toU256_of_lt (x := fmp) (n := 4) (by omega),
          U256.toNat_add_toU256_of_lt (x := fmp) (n := 0x24) (by omega)] at hcd
        have hmem_c_lt : ∀ j, 0x40 ≤ j → j < 0x60 → s_c.memory.byteAt j = mem.byteAt j := by
          intro j hj_lo hj_hi
          rw [hmem_c, hfmp_eq, h0_n]
          have htake_le : 0 + (out.take (Bytes.toU256 [0x20]).toNat).length ≤ j := by
            rw [h20_n, List.length_take]; omega
          have hno_oi : j < fmp.toNat := by omega
          rw [Memory.byteAt_write_of_ge htake_le, Memory.byteAt_extends, hm_pre j]
          have hj3 : j < (mem.wordAt (Bytes.toU256 [0x40]).toNat + Bytes.toU256 [0x24]).toNat := by
            rw [hfmp_eq, h24, U256.toNat_add_toU256_of_lt (x := fmp) (n := 0x24) (by omega)]
            omega
          have hj2 : j < (mem.wordAt (Bytes.toU256 [0x40]).toNat + Bytes.toU256 [0x04]).toNat := by
            rw [hfmp_eq, h4, U256.toNat_add_toU256_of_lt (x := fmp) (n := 4) (by omega)]
            omega
          have hno_m1 : j < (mem.wordAt (Bytes.toU256 [0x40]).toNat).toNat := by
            rw [hfmp_eq]; exact hno_oi
          exact (Memory.byteAt_write_of_lt hj3).trans
            ((Memory.byteAt_write_of_lt hj2).trans (Memory.byteAt_write_of_lt hno_m1))
        have hout_ok :
            out.length.toU256 = 0 ∨ (32 ≤ out.length ∧ Bytes.toU256 (out.take 32) = 1) := by
          by_cases hlen0 : out.length.toU256 = 0
          · exact Or.inl hlen0
          · have hne0 :
                (((((s_c.memory.wordAt (Bytes.toU256 []).toNat).eqCheck 1).and
                  (out.length.toU256.gtCheck (Bytes.toU256 [0x1f]))).or
                  (out.length.toU256.eqCheck 0)).and 1) ≠ 0 :=
              U256.eqCheck_eq_zero_iff.mp hzero
            have heq0 : out.length.toU256.eqCheck 0 = 0 :=
              U256.eqCheck_eq_zero_iff.mpr hlen0
            rw [heq0] at hne0
            have h0_or_0 : (0 : U256).or 0 = 0 := by decide
            have h0_and_1 : (0 : U256).and 1 = 0 := by decide
            have hand0 : ∀ x : U256, x.and 0 = 0 := u256_and_zero
            have h0and : ∀ y : U256, (0 : U256).and y = 0 := fun y => by
              rw [hand_eq, u256_and_comm]; exact u256_and_zero y
            have hgt_ne : out.length.toU256.gtCheck (Bytes.toU256 [0x1f]) ≠ 0 := by
              intro hgt0
              rw [hgt0, hand0, h0_or_0, h0_and_1] at hne0
              exact hne0 rfl
            have h1f : Bytes.toU256 [0x1f] = Nat.toU256 31 := by decide
            rw [h1f, U256.gtCheck_ne_zero_iff, U256.lt_iff_toNat_lt_toNat,
              U256.toNat_toU256_of_lt (by norm_num only), U256.toNat_toU256, Nat.lowBits] at hgt_ne
            have h32len : 32 ≤ out.length :=
              le_trans (by omega) (Nat.mod_le out.length (2 ^ 256))
            have heq1_ne : (s_c.memory.wordAt (Bytes.toU256 []).toNat).eqCheck 1 ≠ 0 := by
              intro heq1
              rw [heq1, h0and, h0_or_0, h0_and_1] at hne0
              exact hne0 rfl
            have hw0_1 : s_c.memory.wordAt 0 = 1 := by
              rw [← h0_n]
              exact U256.eqCheck_ne_zero_iff.mp heq1_ne
            have htake1 : Bytes.toU256 (out.take 32) = 1 := by
              rw [← hw0_1, hmem_c, h0_n, h20_n]
              exact (Memory.wordAt_write_take32 _ 0 out h32len).symm
            exact Or.inr ⟨h32len, htake1⟩
        refine ⟨c, hc, hctx, hk, hist, hcal, ?_, ?_, ?_, ?_, ?_, hew, out, gasLeft, sg, w', sub,
          trail, hres, hout_ok, hwf, hstf, fun j hj_lo hj_hi => ?_⟩
        · exact hrec
        · exact hval
        · rw [hcd]; exact hcd_dec.2.1
        · rw [hcd]; exact hcd_dec.2.2.1
        · rw [hcd]; exact hcd_dec.2.2.2
        · rw [hmf j]
          have hj_0 : j < (mem.wordAt (Bytes.toU256 [0x40]).toNat).toNat := by
            rw [hfmp_eq]; omega
          have hj_20 : j < (mem.wordAt (Bytes.toU256 [0x40]).toNat + Bytes.toU256 [0x20]).toNat := by
            rw [hfmp_eq, h20, U256.toNat_add_toU256_of_lt (x := fmp) (n := 0x20) (by omega)]
            omega
          have hj_40 : j < (mem.wordAt (Bytes.toU256 [0x40]).toNat + Bytes.toU256 [0x40]).toNat := by
            rw [hfmp_eq, h40_w, U256.toNat_add_toU256_of_lt (x := fmp) (n := 0x40) (by omega)]
            omega
          exact (Memory.byteAt_write_of_lt hj_40).trans
            ((Memory.byteAt_write_of_lt hj_20).trans
              ((Memory.byteAt_write_of_lt hj_0).trans (hmem_c_lt j hj_lo hj_hi)))
      · intro s _ hs _ _ _
        exact runp_revertOnly_ret rfl hs

/-! ### Part D: Top-level `c0` dispatch, `sync`/`settle`/`take` specs, and I1/I2 rules -/

/-- Canonical initial memory after `c0`'s prologue `mstore(0x40, 0xa0)`. -/
def c0InitMem : Memory :=
  Memory.empty.write 0x40 (Bytes.toU256 [0xa0]).toBytes

theorem c0InitMem_fmp :
    0x60 ≤ (c0InitMem.wordAt 0x40).toNat ∧ (c0InitMem.wordAt 0x40).toNat + 0x44 < 2 ^ 256 := by
  have hw40 : c0InitMem.wordAt 0x40 = Bytes.toU256 [0xa0] :=
    Memory.wordAt_write_self Memory.empty 0x40 (Bytes.toU256 [0xa0])
  rw [hw40]
  have ha0 : (Bytes.toU256 [0xa0]).toNat = 0xa0 := by decide
  rw [ha0]
  omega

private theorem add_neg4_eq_sub {n : Nat} (h4 : 4 ≤ n) (hlt : n < 2 ^ 128) :
    Nat.toU256 n +
      Bytes.toU256 [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
        0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
        0xff, 0xff, 0xff, 0xff, 0xff, 0xfc] =
      Nat.toU256 (n - 4) := by
  have hneg4 :
      (Bytes.toU256 [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
        0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
        0xff, 0xff, 0xff, 0xff, 0xff, 0xfc]).toNat = 2 ^ 256 - 4 := by
    decide
  apply U256.toNat_inj
  rw [U256.toNat_add, hneg4, U256.toNat_toU256_of_lt (by omega),
    U256.toNat_toU256_of_lt (by omega), Nat.lowBits]
  rw [show n + (2 ^ 256 - 4) = (n - 4) + 2 ^ 256 by omega, Nat.add_mod_right]
  exact Nat.mod_eq_of_lt (by omega)

private theorem toU256_highBit_false_of_lt128 {m : Nat} (hm : m < 2 ^ 128) :
    (Nat.toU256 m).highBit = false := by
  have h128 : m >>> 128 = 0 := Nat.shiftRight_eq_zero _ _ hm
  have hfst : (Nat.toU256 m).1 = (0 : U128) := by
    simp only [Nat.toU256, h128]
    rfl
  unfold U256.highBit U128.highBit
  rw [hfst]
  rfl

private theorem toU256_and_signedMask_of_lt128 {m : Nat} (hm : m < 2 ^ 128) :
    (Nat.toU256 m) &&& (U256.max >>> 1) = Nat.toU256 m := by
  have h128 : m >>> 128 = 0 := Nat.shiftRight_eq_zero _ _ hm
  have hfst : (Nat.toU256 m).1 = (0 : U128) := by
    simp only [Nat.toU256, h128]
    rfl
  have hm3 : (U256.max >>> 1).2.1 = (0xffffffffffffffff : UInt64) := by decide
  have hm4 : (U256.max >>> 1).2.2 = (0xffffffffffffffff : UInt64) := by decide
  rcases h2 : (Nat.toU256 m).2 with ⟨lo1, lo0⟩
  have hpair : Nat.toU256 m = ⟨⟨(0 : UInt64), (0 : UInt64)⟩, ⟨lo1, lo0⟩⟩ :=
    Prod.ext hfst h2
  rw [hpair]
  exact Prod.ext
    (Prod.ext UInt64.zero_and UInt64.zero_and)
    (Prod.ext (by change lo1 &&& (U256.max >>> 1).2.1 = lo1; rw [hm3, UInt64.and_comm]; exact u64_and_mask64_self lo1)
              (by change lo0 &&& (U256.max >>> 1).2.2 = lo0; rw [hm4, UInt64.and_comm]; exact u64_and_mask64_self lo0))

private theorem sltCheck_toU256_eq_zero_of_le {m : Nat} {k : U256}
    (hm : m < 2 ^ 128) (hk_hi : k.highBit = false)
    (hk_mask : k &&& (U256.max >>> 1) = k) (hle : k.toNat ≤ m) :
    (Nat.toU256 m).sltCheck k = 0 := by
  have hm_hi := toU256_highBit_false_of_lt128 hm
  have hm_mask := toU256_and_signedMask_of_lt128 hm
  have hnot : ¬ U256.SignedLt (Nat.toU256 m) k := by
    intro hlt
    unfold U256.SignedLt at hlt
    dsimp only at hlt
    rw [hm_hi, hk_hi, hm_mask, hk_mask] at hlt
    rcases hlt with h | ⟨_, h⟩
    · cases h
    · rw [U256.lt_iff_toNat_lt_toNat, U256.toNat_toU256_of_lt (by omega)] at h
      omega
  unfold U256.sltCheck
  simp only [hnot, ↓reduceIte]

private theorem runp_dispatch_miss {T : Frame.Run.Node} {ctx : CallContext} {s : Frame.State}
    {selBytes : Bytes} {hsb : selBytes.length ≤ 32} {dest : Bytes} {hdb : dest.length ≤ 32}
    {nextF : SFunc} {kIdx : Nat} {sel : U256} {mem : Memory} {w0 : World} {o : Outcome}
    {Q : Outcome → Prop}
    (hne : sel ≠ Bytes.toU256 selBytes)
    (hs : SFunc.RunP (StepIn T) cert.prog ctx s
      (.next (.plain (.dup 0)) (.next (.push selBytes hsb) (.next (.plain .eq)
        (.next (.push dest hdb) (.branchTo nextF kIdx))))) o)
    (hst : s.stack = [sel]) (hm : s.memory.ByteEq mem) (hw : s.world = w0)
    (k : ∀ s', SFunc.RunP (StepIn T) cert.prog ctx s' nextF o →
      s'.stack = [sel] → s'.memory.ByteEq mem → s'.world = w0 → Q o) :
    Q o := by
  step_runp_all
  have heq0 : (Bytes.toU256 selBytes).eqCheck sel = 0 :=
    U256.eqCheck_eq_zero_iff.mpr hne.symm
  rw [heq0] at hst
  apply runp_branchTo hs hst hm hw
  · intro s _ hs hst hm hw
    exact k s hs hst hm hw
  · intro _ _ hnz _ _ _ _ _
    exact absurd rfl hnz

private theorem runp_dispatch_hit {T : Frame.Run.Node} {ctx : CallContext} {s : Frame.State}
    {selBytes : Bytes} {hsb : selBytes.length ≤ 32} {dest : Bytes} {hdb : dest.length ≤ 32}
    {nextF : SFunc} {kIdx : Nat} {sel : U256} {mem : Memory} {w0 : World} {o : Outcome}
    {Q : Outcome → Prop}
    (heq : sel = Bytes.toU256 selBytes)
    (hs : SFunc.RunP (StepIn T) cert.prog ctx s
      (.next (.plain (.dup 0)) (.next (.push selBytes hsb) (.next (.plain .eq)
        (.next (.push dest hdb) (.branchTo nextF kIdx))))) o)
    (hst : s.stack = [sel]) (hm : s.memory.ByteEq mem) (hw : s.world = w0)
    (k : ∀ s' g, cert.prog[kIdx]? = some g → SFunc.RunP (StepIn T) cert.prog ctx s' g o →
      s'.stack = [sel] → s'.memory.ByteEq mem → s'.world = w0 → Q o) :
    Q o := by
  step_runp_all
  rw [← heq] at hst
  apply runp_branchTo hs hst hm hw
  · intro _ hz _ _ _ _
    exact absurd (U256.eqCheck_eq_zero_iff.mp hz) (fun h => h rfl)
  · intro s g _ hg hs hst hm hw
    exact k s g hg hs hst hm hw

private def c0_dispatch_head : SFunc :=
  (.next (.plain (.dup 0)) (.next (.push [0x01, 0xff, 0xc9, 0xa7] (by decide))
    (.next (.plain .eq) (.next (.push [0x2c, 0x16] (by decide)) (.branchTo t_002f_c0 207)))))

private theorem c0_to_selector {T : Frame.Run.Node} {ctx : CallContext} {s : Frame.State}
    {w0 : World} {o : Outcome} {Q : Outcome → Prop}
    (hcd_len : 4 ≤ ctx.calldata.length ∧ ctx.calldata.length < 2 ^ 128)
    (hsel_ne :
      (Bytes.toU256 (ctx.calldata.sliceD 0 32 0) >>> (Bytes.toU256 [0xe0]).toNat) ≠
        Bytes.toU256 [0xfd, 0xd5, 0x8e])
    (hs : SFunc.RunP (StepIn T) cert.prog ctx s t_0000_c0 o)
    (hst : s.stack = []) (hm : s.memory.ByteEq Memory.empty) (hw : s.world = w0)
    (k : ∀ s',
      SFunc.RunP (StepIn T) cert.prog ctx s' c0_dispatch_head o →
      s'.stack = [Bytes.toU256 (ctx.calldata.sliceD 0 32 0) >>> (Bytes.toU256 [0xe0]).toNat] →
      s'.memory.ByteEq c0InitMem → s'.world = w0 → Q o) :
    Q o := by
  dsimp only [t_0000_c0] at hs
  step_runp_all
  have hlt0 : ctx.calldata.length.toU256.ltCheck (Bytes.toU256 [0x04]) = 0 := by
    have h4 : Bytes.toU256 [0x04] = Nat.toU256 4 := by decide
    rw [h4, U256.ltCheck_eq_zero_iff, U256.lt_iff_toNat_lt_toNat,
      U256.toNat_toU256_of_lt (by omega), U256.toNat_toU256_of_lt (by norm_num only)]
    omega
  rw [hlt0] at hst
  apply runp_branch hs hst hm hw
  · intro _ hz _ _ _ _
    exact absurd hz (by decide)
  · intro s _ hs hst hm hw
    dsimp only [t_0012_c0] at hs
    step_runp_all
    norm_stack_runp hst
    have h0_n : (Bytes.toU256 []).toNat = 0 := rfl
    rw [h0_n] at hst
    apply runp_branch hs hst hm hw
    · intro s _ hs hst hm hw
      dsimp only [t_0023_c0] at hs
      apply runp_pop hs hst hm hw
      intro s hs hst hm hw
      have h40_n : (Bytes.toU256 [0x40]).toNat = 0x40 := by decide
      have hm0 : s.memory.ByteEq c0InitMem := by
        intro j
        rw [hm j, h40_n]
        rfl
      exact k s hs hst hm0 hw
    · intro _ hne _ _ _ _
      exact absurd (U256.eqCheck_ne_zero_iff.mp hne) hsel_ne.symm

private theorem c0_dispatch_take {T : Frame.Run.Node} {ctx : CallContext} {s : Frame.State}
    {w0 : World} {o : Outcome} {Q : Outcome → Prop}
    (hcd_len : 4 ≤ ctx.calldata.length ∧ ctx.calldata.length < 2 ^ 128)
    (hsel :
      (Bytes.toU256 (ctx.calldata.sliceD 0 32 0) >>> (Bytes.toU256 [0xe0]).toNat) =
        Bytes.toU256 [0x0b, 0x0d, 0x9c, 0x09])
    (hs : SFunc.RunP (StepIn T) cert.prog ctx s t_0000_c0 o)
    (hst : s.stack = []) (hm : s.memory.ByteEq Memory.empty) (hw : s.world = w0)
    (k : ∀ s',
      SFunc.RunP (StepIn T) cert.prog ctx s' t_2ae0_c209 o →
      s'.stack = [Bytes.toU256 [0x0b, 0x0d, 0x9c, 0x09]] →
      s'.memory.ByteEq c0InitMem → s'.world = w0 → Q o) :
    Q o := by
  have hsel_ne :
      (Bytes.toU256 (ctx.calldata.sliceD 0 32 0) >>> (Bytes.toU256 [0xe0]).toNat) ≠
        Bytes.toU256 [0xfd, 0xd5, 0x8e] := by
    rw [hsel]; decide
  apply c0_to_selector hcd_len hsel_ne hs hst hm hw
  intro s hs hst hm hw
  rw [hsel] at hst
  dsimp only [c0_dispatch_head] at hs
  apply runp_dispatch_miss (by decide) hs hst hm hw; intro s hs hst hm hw
  dsimp only [t_002f_c0] at hs
  apply runp_dispatch_miss (by decide) hs hst hm hw; intro s hs hst hm hw
  dsimp only [t_003a_c0] at hs
  apply runp_dispatch_hit rfl hs hst hm hw
  intro s g hg hs hst hm hw
  have hcert : cert.prog[209]? = some t_2ae0_c209 := rfl
  rw [hcert] at hg
  obtain ⟨rfl⟩ := Option.some.inj hg
  exact k s hs hst hm hw

private theorem c0_dispatch_settle {T : Frame.Run.Node} {ctx : CallContext} {s : Frame.State}
    {w0 : World} {o : Outcome} {Q : Outcome → Prop}
    (hcd_len : 4 ≤ ctx.calldata.length ∧ ctx.calldata.length < 2 ^ 128)
    (hsel :
      (Bytes.toU256 (ctx.calldata.sliceD 0 32 0) >>> (Bytes.toU256 [0xe0]).toNat) =
        Bytes.toU256 [0x11, 0xda, 0x60, 0xb4])
    (hs : SFunc.RunP (StepIn T) cert.prog ctx s t_0000_c0 o)
    (hst : s.stack = []) (hm : s.memory.ByteEq Memory.empty) (hw : s.world = w0)
    (k : ∀ s',
      SFunc.RunP (StepIn T) cert.prog ctx s' t_2a85_c210 o →
      s'.stack = [Bytes.toU256 [0x11, 0xda, 0x60, 0xb4]] →
      s'.memory.ByteEq c0InitMem → s'.world = w0 → Q o) :
    Q o := by
  have hsel_ne :
      (Bytes.toU256 (ctx.calldata.sliceD 0 32 0) >>> (Bytes.toU256 [0xe0]).toNat) ≠
        Bytes.toU256 [0xfd, 0xd5, 0x8e] := by
    rw [hsel]; decide
  apply c0_to_selector hcd_len hsel_ne hs hst hm hw
  intro s hs hst hm hw
  rw [hsel] at hst
  dsimp only [c0_dispatch_head] at hs
  apply runp_dispatch_miss (by decide) hs hst hm hw; intro s hs hst hm hw
  dsimp only [t_002f_c0] at hs
  apply runp_dispatch_miss (by decide) hs hst hm hw; intro s hs hst hm hw
  dsimp only [t_003a_c0] at hs
  apply runp_dispatch_miss (by decide) hs hst hm hw; intro s hs hst hm hw
  dsimp only [t_0045_c0] at hs
  apply runp_dispatch_hit rfl hs hst hm hw
  intro s g hg hs hst hm hw
  have hcert : cert.prog[210]? = some t_2a85_c210 := rfl
  rw [hcert] at hg
  obtain ⟨rfl⟩ := Option.some.inj hg
  exact k s hs hst hm hw

private theorem c0_dispatch_sync {T : Frame.Run.Node} {ctx : CallContext} {s : Frame.State}
    {w0 : World} {o : Outcome} {Q : Outcome → Prop}
    (hcd_len : 4 ≤ ctx.calldata.length ∧ ctx.calldata.length < 2 ^ 128)
    (hsel :
      (Bytes.toU256 (ctx.calldata.sliceD 0 32 0) >>> (Bytes.toU256 [0xe0]).toNat) =
        Bytes.toU256 [0xa5, 0x84, 0x11, 0x94])
    (hs : SFunc.RunP (StepIn T) cert.prog ctx s t_0000_c0 o)
    (hst : s.stack = []) (hm : s.memory.ByteEq Memory.empty) (hw : s.world = w0)
    (k : ∀ s',
      SFunc.RunP (StepIn T) cert.prog ctx s' t_0a66_c230 o →
      s'.stack = [Bytes.toU256 [0xa5, 0x84, 0x11, 0x94]] →
      s'.memory.ByteEq c0InitMem → s'.world = w0 → Q o) :
    Q o := by
  have hsel_ne :
      (Bytes.toU256 (ctx.calldata.sliceD 0 32 0) >>> (Bytes.toU256 [0xe0]).toNat) ≠
        Bytes.toU256 [0xfd, 0xd5, 0x8e] := by
    rw [hsel]; decide
  apply c0_to_selector hcd_len hsel_ne hs hst hm hw
  intro s hs hst hm hw
  rw [hsel] at hst
  dsimp only [c0_dispatch_head] at hs
  apply runp_dispatch_miss (by decide) hs hst hm hw; intro s hs hst hm hw
  dsimp only [t_002f_c0] at hs
  apply runp_dispatch_miss (by decide) hs hst hm hw; intro s hs hst hm hw
  dsimp only [t_003a_c0] at hs
  apply runp_dispatch_miss (by decide) hs hst hm hw; intro s hs hst hm hw
  dsimp only [t_0045_c0] at hs
  apply runp_dispatch_miss (by decide) hs hst hm hw; intro s hs hst hm hw
  dsimp only [t_0050_c0] at hs
  apply runp_dispatch_miss (by decide) hs hst hm hw; intro s hs hst hm hw
  dsimp only [t_005b_c0] at hs
  apply runp_dispatch_miss (by decide) hs hst hm hw; intro s hs hst hm hw
  dsimp only [t_0066_c0] at hs
  apply runp_dispatch_miss (by decide) hs hst hm hw; intro s hs hst hm hw
  dsimp only [t_0071_c0] at hs
  apply runp_dispatch_miss (by decide) hs hst hm hw; intro s hs hst hm hw
  dsimp only [t_007c_c0] at hs
  apply runp_dispatch_miss (by decide) hs hst hm hw; intro s hs hst hm hw
  dsimp only [t_0087_c0] at hs
  apply runp_dispatch_miss (by decide) hs hst hm hw; intro s hs hst hm hw
  dsimp only [t_0092_c0] at hs
  apply runp_dispatch_miss (by decide) hs hst hm hw; intro s hs hst hm hw
  dsimp only [t_009d_c0] at hs
  apply runp_dispatch_miss (by decide) hs hst hm hw; intro s hs hst hm hw
  dsimp only [t_00a8_c0] at hs
  apply runp_dispatch_miss (by decide) hs hst hm hw; intro s hs hst hm hw
  dsimp only [t_00b3_c0] at hs
  apply runp_dispatch_miss (by decide) hs hst hm hw; intro s hs hst hm hw
  dsimp only [t_00be_c0] at hs
  apply runp_dispatch_miss (by decide) hs hst hm hw; intro s hs hst hm hw
  dsimp only [t_00c9_c0] at hs
  apply runp_dispatch_miss (by decide) hs hst hm hw; intro s hs hst hm hw
  dsimp only [t_00d4_c0] at hs
  apply runp_dispatch_miss (by decide) hs hst hm hw; intro s hs hst hm hw
  dsimp only [t_00df_c0] at hs
  apply runp_dispatch_miss (by decide) hs hst hm hw; intro s hs hst hm hw
  dsimp only [t_00ea_c0] at hs
  apply runp_dispatch_miss (by decide) hs hst hm hw; intro s hs hst hm hw
  dsimp only [t_00f5_c0] at hs
  apply runp_dispatch_miss (by decide) hs hst hm hw; intro s hs hst hm hw
  dsimp only [t_0100_c0] at hs
  apply runp_dispatch_miss (by decide) hs hst hm hw; intro s hs hst hm hw
  dsimp only [t_010b_c0] at hs
  apply runp_dispatch_miss (by decide) hs hst hm hw; intro s hs hst hm hw
  dsimp only [t_0116_c0] at hs
  apply runp_dispatch_miss (by decide) hs hst hm hw; intro s hs hst hm hw
  dsimp only [t_0121_c0] at hs
  apply runp_dispatch_hit rfl hs hst hm hw
  intro s g hg hs hst hm hw
  have hcert : cert.prog[230]? = some t_0a66_c230 := rfl
  rw [hcert] at hg
  obtain ⟨rfl⟩ := Option.some.inj hg
  exact k s hs hst hm hw

/-- **Top-level `sync(tokWord)` ERC-20 bytecode specification** (from entry `t_0000_c0`):
for selector `0xa5841194` and non-native `tokWord := sliceD 0x04 32 0`, spawns a `STATICCALL`
`balanceOf(manager)` to `tokWord.toAddress` entered at `w0`, sets
`tstore[syncedCurrencySlot] := tokWord` and `tstore[syncedReserveSlot] := bal`, and halts with
`STOP` preserving persistent storage and memory. -/
theorem sync_erc20_bytecode_spec {T : Frame.Run.Node} {ctx : CallContext} {s : Frame.State}
    {w0 : World} {o : Outcome}
    (hctx_mgr : ctx.recipient = manager)
    (hn : ctx.block.rules.stateGas = none)
    (hall : AllStaticWorldPreserved T)
    (hcd_len : 0x24 ≤ ctx.calldata.length ∧ ctx.calldata.length < 2 ^ 128)
    (hsel :
      (Bytes.toU256 (ctx.calldata.sliceD 0 32 0) >>> (Bytes.toU256 [0xe0]).toNat) =
        Bytes.toU256 [0xa5, 0x84, 0x11, 0x94])
    (htok : Bytes.toU256 (ctx.calldata.sliceD 0x04 32 0) &&& mask160 ≠ 0)
    (hs : SFunc.RunP (StepIn T) cert.prog ctx s t_0000_c0 o)
    (hst : s.stack = []) (hm : s.memory.ByteEq Memory.empty) (hw : s.world = w0) :
    FinishedPred (fun out sf =>
      let tokWord := Bytes.toU256 (ctx.calldata.sliceD 0x04 32 0)
      out = [] ∧
        tokWord = tokWord &&& mask160 ∧
        ∃ c ∈ Frame.Run.calls T.run,
          c.site.node.start.context = ctx ∧
          c.child.message.kind = .call ∧
          c.child.message.context.isStatic = true ∧
          c.child.message.context.recipient = tokWord.toAddress ∧
          Blanc.Chain.calldataSelector c.child.message.context.calldata = Blanc.Chain.selBalanceOf ∧
          Blanc.Chain.calldataWord c.child.message.context.calldata 0 = manager.toU256.toNat ∧
          c.child.enteredWorld = w0 ∧
          ∃ bal : U256,
            Blanc.Chain.decodedWord? c.result = some bal.toNat ∧
            (∀ a k, (sf.world.state.get a).storage.get k = (w0.state.get a).storage.get k) ∧
            V4.syncedCurrency sf.world = tokWord.toAddress ∧
            V4.syncedReserve sf.world = bal.toNat) o := by
  apply c0_dispatch_sync ⟨by omega, hcd_len.2⟩ hsel hs hst hm hw
  intro s hs hst hm hw
  dsimp only [t_0a66_c230] at hs
  step_runp_all
  apply runp_branch hs hst hm hw
  · intro s _ hs hst hm hw
    dsimp only [t_0a6c_c230] at hs
    step_runp_all
    rw [add_neg4_eq_sub (by omega) hcd_len.2] at hst
    have hslt0 :
        (Nat.toU256 (ctx.calldata.length - 4)).sltCheck (Bytes.toU256 [0x20]) = 0 := by
      apply sltCheck_toU256_eq_zero_of_le (by omega) (by decide) (by decide)
      rw [show (Bytes.toU256 [0x20]).toNat = 0x20 by decide]
      omega
    rw [hslt0] at hst
    apply runp_branch hs hst hm hw
    · intro s _ hs hst hm hw
      dsimp only [t_0a96_c230] at hs
      step_runp_all
      have hcert126 : cert.prog[126]? = some t_2d3f_c126 := rfl
      apply runp_callNext_fin hs hst hm hw
      · intro s₁ g o_k hg hst₁ hm₁ hw₁ hs₁
        rw [hcert126] at hg
        obtain ⟨rfl⟩ := Option.some.inj hg
        exact c126_spec hs₁ hst₁ hm₁ hw₁
      · intro s₁ s₂ _ _ _ ⟨htok_mask, hst, hm, hw₂⟩ hs
        set tokWord := Bytes.toU256 (ctx.calldata.sliceD 0x04 32 0)
        have hm : s₂.memory.ByteEq c0InitMem := fun j => (hm j)
        have hw : s₂.world = w0 := hw₂
        dsimp only [t_0a9d_c230] at hs
        step_runp_all
        have hmask : Bytes.toU256 [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
            0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff] = mask160 := rfl
        have hand_eq : ∀ a b : U256, a.and b = a &&& b := fun _ _ => rfl
        rw [hmask, hand_eq, u256_and_comm] at hst
        apply runp_branch hs hst hm hw
        · intro _ hwz _ _ _ _
          exact absurd hwz (by rw [u256_and_comm]; exact htok)
        · intro s _ hs hst hm hw
          dsimp only [t_0ae1_c230] at hs
          step_runp_all
          have hcert149 : cert.prog[149]? = some t_3a92_c149 := rfl
          apply runp_callNext_fin hs hst hm hw
          · intro s₃ g o_k hg hst₃ hm₃ hw₃ hs₃
            rw [hcert149] at hg
            obtain ⟨rfl⟩ := Option.some.inj hg
            exact c149_balanceOfSelf_spec htok hn hall
              ⟨c0InitMem_fmp.1, Nat.lt_trans (by omega) c0InitMem_fmp.2⟩ hs₃ hst₃ hm₃ hw₃
          · intro s₃ s₄ _ _ _ ⟨c, hc, hctx, hk, hist, hrec, hcd, harg0, hew, bal, hdw, _,
                hst, hstor, _, _⟩ hs
            dsimp only [t_0aea_c230] at hs
            have hm : s₄.memory.ByteEq s₄.memory := Memory.ByteEq.refl _
            have hw : s₄.world = s₄.world := rfl
            step_runp_all
            have hw1_pre := hw
            apply runp_tstore hs hst hm
            intro s hs hst hm hwst₁ hself₁ hotherk₁ hothera₁
            have hw : s.world = s.world := rfl
            step_runp_all
            have hw2_pre := hw
            apply runp_tstore hs hst hm
            intro s hs hst hm hwst₂ hself₂ hotherk₂ hothera₂
            apply runp_last_stop _ hs
            have hsc_slot : Bytes.toU256 [0x27, 0xe0, 0x98, 0xc5, 0x05, 0xd4, 0x4e, 0xc3, 0x57,
                0x40, 0x04, 0xbc, 0xa0, 0x52, 0xaa, 0xbf, 0x76, 0xbd, 0x35, 0x00, 0x4c, 0x18,
                0x20, 0x99, 0xd8, 0xc5, 0x75, 0xfb, 0x23, 0x85, 0x93, 0xb9] =
                syncedCurrencySlotU256 := rfl
            have hsr_slot : Bytes.toU256 [0x1e, 0x07, 0x45, 0xa7, 0xdb, 0x16, 0x23, 0x98, 0x1f,
                0x0b, 0x2a, 0x5d, 0x42, 0x32, 0x36, 0x4c, 0x00, 0x78, 0x72, 0x66, 0xeb, 0x75,
                0xad, 0x54, 0x6f, 0x19, 0x0e, 0x6c, 0xeb, 0xe9, 0xbd, 0x95] =
                syncedReserveSlotU256 := rfl
            have hcur : V4.syncedCurrency s.world = tokWord.toAddress := by
              rw [v4_syncedCurrency_eq_tload, ← hctx_mgr]
              rw [hsc_slot] at hself₁
              have hne : syncedCurrencySlotU256 ≠ syncedReserveSlotU256 :=
                transient_slots_pairwise_ne.1
              rw [hsr_slot] at hotherk₂
              rw [hotherk₂ syncedCurrencySlotU256 hne, hw2_pre, hself₁,
                u256_and_comm, mask160_and_toAddress]
            have hres : V4.syncedReserve s.world = bal.toNat := by
              rw [v4_syncedReserve_eq_tload, ← hctx_mgr]
              rw [hsr_slot] at hself₂
              rw [hself₂]
            refine ⟨rfl, htok_mask, c, hc, hctx, hk, hist, hrec, hcd, ?_, hew, bal, hdw,
              fun a k => ?_, hcur, hres⟩
            · rw [← hctx_mgr]; exact harg0
            · exact (congrArg (fun st => (st.get a).storage.get k)
                (hwst₂.trans ((congrArg World.state hw2_pre).trans
                  (hwst₁.trans (congrArg World.state hw1_pre))))).trans (hstor a k)
    · intro s _ hs _ _ _
      exact runp_revertOnly_fin rfl hs
  · intro s _ hs _ _ _
    exact runp_revertOnly_fin rfl hs

/-- Composes `sync_erc20_bytecode_spec` with `AccountingRule.sync_preserves_inv`:
on any stopping (`finished`) ERC-20 `sync`, under the token premise's balance-query truthfulness
for the spawned `balanceOf(manager)` `STATICCALL`, **I1** & **I2** hold at `sf.world`. -/
theorem sync_erc20_preserves_inv {T : Frame.Run.Node} {ctx : CallContext} {s : Frame.State}
    {w0 : World} {out : Bytes} {sf : Frame.State}
    {R : Token.Reader (Bytes.toU256 (ctx.calldata.sliceD 0x04 32 0)).toAddress}
    {L : SliceLedger}
    (hinv : L.Inv (Bytes.toU256 (ctx.calldata.sliceD 0x04 32 0)).toAddress R w0)
    (hctx_mgr : ctx.recipient = manager)
    (hn : ctx.block.rules.stateGas = none)
    (hall : AllStaticWorldPreserved T)
    (hcd_len : 0x24 ≤ ctx.calldata.length ∧ ctx.calldata.length < 2 ^ 128)
    (hsel :
      (Bytes.toU256 (ctx.calldata.sliceD 0 32 0) >>> (Bytes.toU256 [0xe0]).toNat) =
        Bytes.toU256 [0xa5, 0x84, 0x11, 0x94])
    (htok : Bytes.toU256 (ctx.calldata.sliceD 0x04 32 0) &&& mask160 ≠ 0)
    (hs : SFunc.RunP (StepIn T) cert.prog ctx s t_0000_c0 (.halted (.finished out sf)))
    (hst : s.stack = []) (hm : s.memory.ByteEq Memory.empty) (hw : s.world = w0)
    (hquery : ∀ c ∈ Frame.Run.calls T.run,
      c.child.message.context.isStatic = true →
      c.child.message.context.recipient =
        (Bytes.toU256 (ctx.calldata.sliceD 0x04 32 0)).toAddress →
      Blanc.Chain.calldataSelector c.child.message.context.calldata = Blanc.Chain.selBalanceOf →
      Blanc.Chain.calldataWord c.child.message.context.calldata 0 = manager.toU256.toNat →
      c.child.enteredWorld = w0 →
      ∀ bal : U256, Blanc.Chain.decodedWord? c.result = some bal.toNat →
        bal.toNat = R.bal w0 manager) :
    L.Inv (Bytes.toU256 (ctx.calldata.sliceD 0x04 32 0)).toAddress R sf.world := by
  have hspec :=
    sync_erc20_bytecode_spec hctx_mgr hn hall hcd_len hsel htok hs hst hm hw
  rcases hspec with ⟨_, _, c, hc, _, _, hist, hrec, hsel_cd, harg0, hew, bal, hdw, hstor,
    hcur, hres⟩
  have hbal_sf : R.bal sf.world manager = R.bal w0 manager :=
    tokenReader_bal_eq_of_storage_eq R hstor
  have hbal_eq : bal.toNat = R.bal w0 manager :=
    hquery c hc hist hrec hsel_cd harg0 hew bal hdw
  exact sync_preserves_inv hinv hbal_sf hcur (hres.trans hbal_eq)

/-- **Top-level `settle()` ERC-20 bytecode specification** (from entry `t_0000_c0`):
for selector `0x11da60b4` with manager unlocked and ERC-20 `tok` synced, calls `c131`
(`balanceOf(manager)` `STATICCALL` -> `bal`, `paid = bal - syncedReserve`, clears `syncedCurrency`,
adds `paid` to `delta(caller, tok)`), and returns `paid.toBytes`. -/
theorem settle_erc20_bytecode_spec {T : Frame.Run.Node} {ctx : CallContext} {s : Frame.State}
    {w0 : World} {o : Outcome}
    (hctx_mgr : ctx.recipient = manager)
    (hn : ctx.block.rules.stateGas = none)
    (hall : AllStaticWorldPreserved T)
    (hcd_len : 4 ≤ ctx.calldata.length ∧ ctx.calldata.length < 2 ^ 128)
    (hsel :
      (Bytes.toU256 (ctx.calldata.sliceD 0 32 0) >>> (Bytes.toU256 [0xe0]).toNat) =
        Bytes.toU256 [0x11, 0xda, 0x60, 0xb4])
    (hunl : V4.Unlocked w0)
    (htok : ((w0.transientStorage.getD manager .empty).get syncedCurrencySlotU256) &&& mask160 ≠ 0)
    (hslot_cnt :
      deltaSlotU256 ctx.caller.toU256
          ((w0.transientStorage.getD manager .empty).get syncedCurrencySlotU256) ≠
        countSlotU256)
    (hslot_sc :
      deltaSlotU256 ctx.caller.toU256
          ((w0.transientStorage.getD manager .empty).get syncedCurrencySlotU256) ≠
        syncedCurrencySlotU256)
    (hs : SFunc.RunP (StepIn T) cert.prog ctx s t_0000_c0 o)
    (hst : s.stack = []) (hm : s.memory.ByteEq Memory.empty) (hw : s.world = w0) :
    FinishedPred (fun out sf =>
      let tok := (w0.transientStorage.getD manager .empty).get syncedCurrencySlotU256
      let res := (w0.transientStorage.getD manager .empty).get syncedReserveSlotU256
      ctx.value = 0 ∧
        ∃ c ∈ Frame.Run.calls T.run,
          c.site.node.start.context = ctx ∧
          c.child.message.kind = .call ∧
          c.child.message.context.isStatic = true ∧
          c.child.message.context.recipient = tok.toAddress ∧
          Blanc.Chain.calldataSelector c.child.message.context.calldata = Blanc.Chain.selBalanceOf ∧
          Blanc.Chain.calldataWord c.child.message.context.calldata 0 = manager.toU256.toNat ∧
          c.child.enteredWorld = w0 ∧
          ∃ bal paid : U256,
            Blanc.Chain.decodedWord? c.result = some bal.toNat ∧
            res.toNat ≤ bal.toNat ∧
            paid = bal - res ∧
            paid.toNat < 2 ^ 127 ∧
            out = paid.toBytes ∧
            (∀ a k, (sf.world.state.get a).storage.get k = (w0.state.get a).storage.get k) ∧
            (sf.world.transientStorage.getD manager .empty).get syncedCurrencySlotU256 = 0 ∧
            (sf.world.transientStorage.getD manager .empty).get (deltaSlotU256 ctx.caller.toU256 tok) =
              (w0.transientStorage.getD manager .empty).get (deltaSlotU256 ctx.caller.toU256 tok) + paid) o := by
  apply c0_dispatch_settle hcd_len hsel hs hst hm hw
  intro s hs hst hm hw
  dsimp only [t_2a85_c210] at hs
  step_runp_all
  rw [add_neg4_eq_sub hcd_len.1 hcd_len.2] at hst
  have hslt0 :
      (Nat.toU256 (ctx.calldata.length - 4)).sltCheck (Bytes.toU256 []) = 0 := by
    apply sltCheck_toU256_eq_zero_of_le (by omega) (by decide) (by decide)
    rw [show (Bytes.toU256 []).toNat = 0 by decide]
    omega
  rw [hslt0] at hst
  apply runp_branch hs hst hm hw
  · intro s _ hs hst hm hw
    dsimp only [t_2aaf_c210] at hs
    step_runp_all
    have huslot : Bytes.toU256 [0xc0, 0x90, 0xfc, 0x46, 0x83, 0x62, 0x4c, 0xfc, 0x38, 0x84, 0xe9,
        0xd8, 0xde, 0x5e, 0xca, 0x13, 0x2f, 0x2d, 0x0e, 0xc0, 0x62, 0xaf, 0xf7, 0x5d, 0x43, 0xc0,
        0x46, 0x5d, 0x5c, 0xee, 0xab, 0x23] = unlockedSlotU256 := rfl
    rw [hctx_mgr, huslot] at hst
    apply runp_branch hs hst hm hw
    · intro s _ hs hst hm hw
      dsimp only [t_2ad6_c210] at hs
      step_runp_all
      have hcert131 : cert.prog[131]? = some t_342d_c131 := rfl
      apply runp_callNext_fin hs hst hm hw
      · intro s₁ g o_k hg hst₁ hm₁ hw₁ hs₁
        rw [hcert131] at hg
        obtain ⟨rfl⟩ := Option.some.inj hg
        exact c131_settle_erc20_spec hctx_mgr hn hall
          ⟨c0InitMem_fmp.1, Nat.lt_trans (by omega) c0InitMem_fmp.2⟩ htok hslot_cnt hslot_sc
          hs₁ hst₁ hm₁ hw₁
      · intro s₁ s₂ _ _ _ ⟨hval, c, hc, hctx, hk, hist, hrec, hcd, harg0, hew, bal, paid, hdw,
            hle, hpaid, hlt127, hst, hstor, hclr, hdelta⟩ hs
        dsimp only [t_07a2_c210] at hs
        have hm : s₂.memory.ByteEq s₂.memory := Memory.ByteEq.refl _
        have hw : s₂.world = s₂.world := rfl
        step_runp_all
        apply runp_last_return_fin _ hs hst hm hw
        intro sf hwf
        have h40_n : (Bytes.toU256 [0x40]).toNat = 0x40 := by decide
        have h20_n : (Bytes.toU256 [0x20]).toNat = 0x20 := by decide
        have hlen_paid : paid.toBytes.length = 0x20 := by
          simp only [U256.toBytes, List.length_append, U128.length_toBytes]
        have hout_eq :
            ((s₂.memory.write (s₂.memory.wordAt (Bytes.toU256 [0x40]).toNat).toNat
              paid.toBytes).read
              (s₂.memory.wordAt (Bytes.toU256 [0x40]).toNat).toNat
              (Bytes.toU256 [0x20]).toNat).1 = paid.toBytes := by
          rw [h40_n, h20_n, ← hlen_paid]
          exact Memory.read_write_exact s₂.memory (s₂.memory.wordAt 0x40).toNat paid.toBytes
        exact ⟨hval, c, hc, hctx, hk, hist, hrec, hcd, harg0, hew, bal, paid, hdw, hle, hpaid,
          hlt127, hout_eq, fun a k => by rw [hwf]; exact hstor a k,
          by rw [hwf]; exact hclr, by rw [hwf]; exact hdelta⟩
    · intro _ hnz _ _ _ _
      exact absurd (U256.eqCheck_ne_zero_iff.mp hnz) ((v4_unlocked_eq_tload w0).mp hunl)
  · intro s _ hs _ _ _
    exact runp_revertOnly_fin rfl hs

/-- Composes `settle_erc20_bytecode_spec` with `AccountingRule.settle_preserves_inv`:
on any stopping (`finished`) ERC-20 `settle()`, adding `R.bal w0 manager - syncedReserve w0` to `D`
and clearing `syncedCurrency` preserves **I1** & **I2** with arbitrary active transfer allowances
(`allow`). -/
theorem settle_erc20_preserves_inv {T : Frame.Run.Node} {ctx : CallContext} {s : Frame.State}
    {w0 : World} {out : Bytes} {sf : Frame.State}
    {R : Token.Reader ((w0.transientStorage.getD manager .empty).get syncedCurrencySlotU256).toAddress}
    {L : SliceLedger}
    (hinv : L.Inv
      ((w0.transientStorage.getD manager .empty).get syncedCurrencySlotU256).toAddress R w0)
    (hctx_mgr : ctx.recipient = manager)
    (hn : ctx.block.rules.stateGas = none)
    (hall : AllStaticWorldPreserved T)
    (hcd_len : 4 ≤ ctx.calldata.length ∧ ctx.calldata.length < 2 ^ 128)
    (hsel :
      (Bytes.toU256 (ctx.calldata.sliceD 0 32 0) >>> (Bytes.toU256 [0xe0]).toNat) =
        Bytes.toU256 [0x11, 0xda, 0x60, 0xb4])
    (hunl : V4.Unlocked w0)
    (htok : ((w0.transientStorage.getD manager .empty).get syncedCurrencySlotU256) &&& mask160 ≠ 0)
    (hslot_cnt :
      deltaSlotU256 ctx.caller.toU256
          ((w0.transientStorage.getD manager .empty).get syncedCurrencySlotU256) ≠
        countSlotU256)
    (hslot_sc :
      deltaSlotU256 ctx.caller.toU256
          ((w0.transientStorage.getD manager .empty).get syncedCurrencySlotU256) ≠
        syncedCurrencySlotU256)
    (hs : SFunc.RunP (StepIn T) cert.prog ctx s t_0000_c0 (.halted (.finished out sf)))
    (hst : s.stack = []) (hm : s.memory.ByteEq Memory.empty) (hw : s.world = w0)
    (hquery : ∀ c ∈ Frame.Run.calls T.run,
      c.child.message.context.isStatic = true →
      c.child.message.context.recipient =
        ((w0.transientStorage.getD manager .empty).get syncedCurrencySlotU256).toAddress →
      Blanc.Chain.calldataSelector c.child.message.context.calldata = Blanc.Chain.selBalanceOf →
      Blanc.Chain.calldataWord c.child.message.context.calldata 0 = manager.toU256.toNat →
      c.child.enteredWorld = w0 →
      ∀ bal : U256, Blanc.Chain.decodedWord? c.result = some bal.toNat →
        bal.toNat = R.bal w0 manager) :
    { L with D := L.D + ((R.bal w0 manager : Int) - (V4.syncedReserve w0 : Int)) }.Inv
      ((w0.transientStorage.getD manager .empty).get syncedCurrencySlotU256).toAddress R sf.world := by
  have hspec :=
    settle_erc20_bytecode_spec hctx_mgr hn hall hcd_len hsel hunl htok hslot_cnt hslot_sc
      hs hst hm hw
  rcases hspec with ⟨_, c, hc, _, _, hist, hrec, hsel_cd, harg0, hew, bal, _, hdw, hle, _, _,
    _, hstor, hclr, _⟩
  have hsync : V4.syncedCurrency w0 =
      ((w0.transientStorage.getD manager .empty).get syncedCurrencySlotU256).toAddress :=
    v4_syncedCurrency_eq_tload w0
  have hbal_eq : bal.toNat = R.bal w0 manager := hquery c hc hist hrec hsel_cd harg0 hew bal hdw
  have hres_le : V4.syncedReserve w0 ≤ R.bal w0 manager := by
    rw [v4_syncedReserve_eq_tload, ← hbal_eq]; exact hle
  have hbal_sf : R.bal sf.world manager = R.bal w0 manager :=
    tokenReader_bal_eq_of_storage_eq R hstor
  have hclr_ne : V4.syncedCurrency sf.world ≠
      ((w0.transientStorage.getD manager .empty).get syncedCurrencySlotU256).toAddress := by
    intro heq
    have hu := congrArg Address.toU256 heq
    rw [v4_syncedCurrency_eq_tload, hclr,
      show (0 : U256).toAddress.toU256 = 0 by decide,
      ← mask160_and_toAddress_toU256] at hu
    exact htok hu.symm
  exact settle_preserves_inv hinv hsync hres_le hbal_sf hclr_ne

/-- **Top-level `take(tokWord, toWord, amount)` ERC-20 bytecode specification** (from entry
`t_0000_c0`):
for selector `0x0b0d9c09` with manager unlocked and non-native `tokWord`, checks `amount < 2^127`,
posts `-amount` via `c129`, spawns `c130`'s ERC-20 `CALL` (`transfer(toWord.toAddress, amount)`,
value `0`) at intermediate world `w_mid` (whose persistent state and `syncedCurrency`/`syncedReserve`
transient slots match `w0`), and terminates cleanly with `STOP` at the child's resulting world
`sf.world = w'`. -/
theorem take_erc20_bytecode_spec {T : Frame.Run.Node} {ctx : CallContext} {s : Frame.State}
    {w0 : World} {o : Outcome}
    (hctx_mgr : ctx.recipient = manager)
    (hn : ctx.block.rules.stateGas = none)
    (hcd_len : 0x64 ≤ ctx.calldata.length ∧ ctx.calldata.length < 2 ^ 128)
    (hsel :
      (Bytes.toU256 (ctx.calldata.sliceD 0 32 0) >>> (Bytes.toU256 [0xe0]).toNat) =
        Bytes.toU256 [0x0b, 0x0d, 0x9c, 0x09])
    (hunl : V4.Unlocked w0)
    (htok : Bytes.toU256 (ctx.calldata.sliceD 0x04 32 0) &&& mask160 ≠ 0)
    (hslot_cnt :
      deltaSlotU256 ctx.caller.toU256 (Bytes.toU256 (ctx.calldata.sliceD 0x04 32 0)) ≠
        countSlotU256)
    (hslot_sc :
      deltaSlotU256 ctx.caller.toU256 (Bytes.toU256 (ctx.calldata.sliceD 0x04 32 0)) ≠
        syncedCurrencySlotU256)
    (hslot_sr :
      deltaSlotU256 ctx.caller.toU256 (Bytes.toU256 (ctx.calldata.sliceD 0x04 32 0)) ≠
        syncedReserveSlotU256)
    (hs : SFunc.RunP (StepIn T) cert.prog ctx s t_0000_c0 o)
    (hst : s.stack = []) (hm : s.memory.ByteEq Memory.empty) (hw : s.world = w0) :
    FinishedPred (fun out sf =>
      let tokWord := Bytes.toU256 (ctx.calldata.sliceD 0x04 32 0)
      let toWord := Bytes.toU256 (ctx.calldata.sliceD 0x24 32 0)
      let amount := Bytes.toU256 (ctx.calldata.sliceD 0x44 32 0)
      out = [] ∧
        ctx.value = 0 ∧
        amount.toNat < 2 ^ 127 ∧
        ∃ c ∈ Frame.Run.calls T.run,
          c.site.node.start.context = ctx ∧
          c.child.message.kind = .call ∧
          c.child.message.context.isStatic = ctx.isStatic ∧
          c.child.message.context.caller = manager ∧
          c.child.message.context.recipient = tokWord.toAddress ∧
          c.child.message.context.value = 0 ∧
          Blanc.Chain.calldataSelector c.child.message.context.calldata = Blanc.Chain.selTransfer ∧
          Blanc.Chain.calldataWord c.child.message.context.calldata 0 = toWord.toAddress.toU256.toNat ∧
          Blanc.Chain.calldataWord c.child.message.context.calldata 1 = amount.toNat ∧
          c.child.enteredWorld.state = w0.state ∧
          V4.syncedCurrency c.child.enteredWorld = V4.syncedCurrency w0 ∧
          V4.syncedReserve c.child.enteredWorld = V4.syncedReserve w0 ∧
          ∃ out_c gasLeft sg w' sub trail,
            c.result = .ok (.success out_c gasLeft sg w' sub trail) ∧
            (out_c.length.toU256 = 0 ∨ (32 ≤ out_c.length ∧ Bytes.toU256 (out_c.take 32) = 1)) ∧
            sf.world = w') o := by
  apply c0_dispatch_take ⟨by omega, hcd_len.2⟩ hsel hs hst hm hw
  intro s hs hst hm hw
  dsimp only [t_2ae0_c209] at hs
  step_runp_all
  apply runp_branch hs hst hm hw
  · intro s hval hs hst hm hw
    dsimp only [t_2ae6_c209] at hs
    step_runp_all
    rw [add_neg4_eq_sub (by omega) hcd_len.2] at hst
    have hslt0 :
        (Nat.toU256 (ctx.calldata.length - 4)).sltCheck (Bytes.toU256 [0x60]) = 0 := by
      apply sltCheck_toU256_eq_zero_of_le (by omega) (by decide) (by decide)
      rw [show (Bytes.toU256 [0x60]).toNat = 0x60 by decide]
      omega
    rw [hslt0] at hst
    apply runp_branch hs hst hm hw
    · intro s _ hs hst hm hw
      dsimp only [t_2b10_c209] at hs
      step_runp_all
      have hcert126 : cert.prog[126]? = some t_2d3f_c126 := rfl
      apply runp_callNext_fin hs hst hm hw
      · intro s₁ g o_k hg hst₁ hm₁ hw₁ hs₁
        rw [hcert126] at hg
        obtain ⟨rfl⟩ := Option.some.inj hg
        exact c126_spec hs₁ hst₁ hm₁ hw₁
      · intro s₁ s₂ _ _ _ ⟨_, hst, hm, hw₂⟩ hs
        set tokWord := Bytes.toU256 (ctx.calldata.sliceD 0x04 32 0)
        dsimp only [t_2b17_c209] at hs
        have hm : s₂.memory.ByteEq c0InitMem := fun j => hm j
        have hw : s₂.world = w0 := hw₂
        step_runp_all
        have hcert127 : cert.prog[127]? = some t_2d62_c127 := rfl
        apply runp_callNext_fin hs hst hm hw
        · intro s₃ g o_k hg hst₃ hm₃ hw₃ hs₃
          rw [hcert127] at hg
          obtain ⟨rfl⟩ := Option.some.inj hg
          exact c127_spec hs₃ hst₃ hm₃ hw₃
        · intro s₃ s₄ _ _ _ ⟨_, hst, hm, hw₄⟩ hs
          set toWord := Bytes.toU256 (ctx.calldata.sliceD 0x24 32 0)
          have hw : s₄.world = w0 := hw₄
          dsimp only [t_2b1f_c209] at hs
          step_runp_all
          have huslot : Bytes.toU256 [0xc0, 0x90, 0xfc, 0x46, 0x83, 0x62, 0x4c, 0xfc, 0x38, 0x84,
              0xe9, 0xd8, 0xde, 0x5e, 0xca, 0x13, 0x2f, 0x2d, 0x0e, 0xc0, 0x62, 0xaf, 0xf7, 0x5d,
              0x43, 0xc0, 0x46, 0x5d, 0x5c, 0xee, 0xab, 0x23] = unlockedSlotU256 := rfl
          have h44_n : (Bytes.toU256 [0x44]).toNat = 0x44 := by decide
          rw [hctx_mgr, huslot, h44_n] at hst
          set amount := Bytes.toU256 (ctx.calldata.sliceD 0x44 32 0)
          apply runp_branch hs hst hm hw
          · intro s _ hs hst hm hw
            dsimp only [t_2b4b_c209] at hs
            step_runp_all
            norm_stack_runp hst
            have hcert128 : cert.prog[128]? = some t_30aa_c128 := rfl
            apply runp_callNext_fin hs hst hm hw
            · intro s₅ g o_k hg hst₅ hm₅ hw₅ hs₅
              rw [hcert128] at hg
              obtain ⟨rfl⟩ := Option.some.inj hg
              exact c128_spec hs₅ hst₅ hm₅ hw₅
            · intro s₅ s₆ _ _ _ ⟨hlt127, hst, hm, hw₆⟩ hs
              dsimp only [t_2b5a_c209] at hs
              have hw : s₆.world = w0 := hw₆
              step_runp_all
              have hcert129 : cert.prog[129]? = some t_30f0_c129 := rfl
              apply runp_callNext_fin hs hst hm hw
              · intro s₇ g o_k hg hst₇ hm₇ hw₇ hs₇
                rw [hcert129] at hg
                obtain ⟨rfl⟩ := Option.some.inj hg
                exact c129_accountDelta_spec hslot_cnt hs₇ hst₇ hm₇ hw₇
              · intro s₇ s₈ _ _ _ ⟨hst, hm₈, hwst_mid, _, _, hotherk_mid⟩ hs
                dsimp only [t_2b67_c209] at hs
                have hm : s₈.memory.ByteEq s₈.memory := Memory.ByteEq.refl _
                have hw : s₈.world = s₈.world := rfl
                have hfmp₈ : 0x60 ≤ (s₈.memory.wordAt 0x40).toNat ∧
                    (s₈.memory.wordAt 0x40).toNat + 0x44 < 2 ^ 256 := by
                  have hw40 : s₈.memory.wordAt 0x40 = c0InitMem.wordAt 0x40 :=
                    congrArg Bytes.toU256 (Memory.read_eq_of_agreeOn (fun j hj1 _ => hm₈ j hj1))
                  rw [hw40]
                  exact c0InitMem_fmp
                step_runp_all
                have hcert130 : cert.prog[130]? = some t_31f8_c130 := rfl
                apply runp_callNext_fin hs hst hm hw
                · intro s₉ g o_k hg hst₉ hm₉ hw₉ hs₉
                  rw [hcert130] at hg
                  obtain ⟨rfl⟩ := Option.some.inj hg
                  exact c130_transfer_erc20_spec htok hn hfmp₈ hs₉ hst₉ hm₉ hw₉
                · intro s₉ s₁₀ _ _ _ ⟨c, hc, hctx, hk, hist, hcal, hrec, hcval, hcd_sel,
                      hcd_arg0, hcd_arg1, hew, out_c, gasLeft, sg, w', sub, trail, hres, hout_ok,
                      hw_sc, _, _⟩ hs
                  dsimp only [t_0e2f_c209] at hs
                  have hst : s₁₀.stack = s₁₀.stack := rfl
                  have hw : s₁₀.world = w' := hw_sc
                  have hm : s₁₀.memory.ByteEq s₁₀.memory := Memory.ByteEq.refl _
                  step_runp_all
                  apply runp_last_stop _ hs
                  have hcur_mid : V4.syncedCurrency c.child.enteredWorld = V4.syncedCurrency w0 := by
                    rw [hew, v4_syncedCurrency_eq_tload, v4_syncedCurrency_eq_tload, ← hctx_mgr,
                      hotherk_mid syncedCurrencySlotU256 hslot_sc.symm
                        countSlotU256_ne_syncedCurrency.symm]
                  have hres_mid : V4.syncedReserve c.child.enteredWorld = V4.syncedReserve w0 := by
                    rw [hew, v4_syncedReserve_eq_tload, v4_syncedReserve_eq_tload, ← hctx_mgr,
                      hotherk_mid syncedReserveSlotU256 hslot_sr.symm
                        countSlotU256_ne_syncedReserve.symm]
                  refine ⟨rfl, hval, hlt127, c, hc, hctx, hk, hist, ?_, hrec, hcval, hcd_sel,
                    hcd_arg0, hcd_arg1, ?_, hcur_mid, hres_mid, out_c, gasLeft, sg, w', sub,
                    trail, hres, hout_ok, hw⟩
                  · rw [← hctx_mgr]; exact hcal
                  · rw [hew]; exact hwst_mid
          · intro _ hnz _ _ _ _
            exact absurd (U256.eqCheck_ne_zero_iff.mp hnz) ((v4_unlocked_eq_tload w0).mp hunl)
    · intro s _ hs _ _ _
      exact runp_revertOnly_fin rfl hs
  · intro s _ hs _ _ _
    exact runp_revertOnly_fin rfl hs

/-- **Appendix J1 `take` composition**: across an ERC-20 `take(tokWord, toWord, amount)`,
1. At the `CALL` site (`w0 → w_mid = c.child.enteredWorld`), posting `-amount.toNat` to `D` and
   opening `(path, amount.toNat)` in `allow` preserves **I1** & **I2** (`L_open.Inv`).
2. Across the `transfer` child `CALL` (`c.result = .ok (.success ...)`, `w_mid → sf.world`) under
   any `ChildAccountingRule`, **I1** & **I2** are preserved (`L_after.Inv`, `L_after.U = L.U`).
3. Dropping the closed allowance `(path, rem)` on return preserves `{ L_after with allow := tl }.Inv`
   at `sf.world`. -/
theorem take_erc20_j1_composition {T : Frame.Run.Node} {ctx : CallContext} {s : Frame.State}
    {w0 : World} {out : Bytes} {sf : Frame.State}
    {R : Token.Reader (Bytes.toU256 (ctx.calldata.sliceD 0x04 32 0)).toAddress}
    {L : SliceLedger}
    (hinv : L.Inv (Bytes.toU256 (ctx.calldata.sliceD 0x04 32 0)).toAddress R w0)
    (hctx_mgr : ctx.recipient = manager)
    (hn : ctx.block.rules.stateGas = none)
    (hcd_len : 0x64 ≤ ctx.calldata.length ∧ ctx.calldata.length < 2 ^ 128)
    (hsel :
      (Bytes.toU256 (ctx.calldata.sliceD 0 32 0) >>> (Bytes.toU256 [0xe0]).toNat) =
        Bytes.toU256 [0x0b, 0x0d, 0x9c, 0x09])
    (hunl : V4.Unlocked w0)
    (htok : Bytes.toU256 (ctx.calldata.sliceD 0x04 32 0) &&& mask160 ≠ 0)
    (hslot_cnt :
      deltaSlotU256 ctx.caller.toU256 (Bytes.toU256 (ctx.calldata.sliceD 0x04 32 0)) ≠
        countSlotU256)
    (hslot_sc :
      deltaSlotU256 ctx.caller.toU256 (Bytes.toU256 (ctx.calldata.sliceD 0x04 32 0)) ≠
        syncedCurrencySlotU256)
    (hslot_sr :
      deltaSlotU256 ctx.caller.toU256 (Bytes.toU256 (ctx.calldata.sliceD 0x04 32 0)) ≠
        syncedReserveSlotU256)
    (hs : SFunc.RunP (StepIn T) cert.prog ctx s t_0000_c0 (.halted (.finished out sf)))
    (hst : s.stack = []) (hm : s.memory.ByteEq Memory.empty) (hw : s.world = w0)
    (path : List Nat) {L_after : SliceLedger}
    (hchild : ∀ c ∈ Frame.Run.calls T.run,
      c.child.message.kind = .call →
      c.child.message.context.caller = manager →
      c.child.message.context.recipient =
        (Bytes.toU256 (ctx.calldata.sliceD 0x04 32 0)).toAddress →
      Blanc.Chain.calldataSelector c.child.message.context.calldata = Blanc.Chain.selTransfer →
      ChildAccountingRule
        (Bytes.toU256 (ctx.calldata.sliceD 0x04 32 0)).toAddress R c.child.enteredWorld
        { L with
          D := L.D - ((Bytes.toU256 (ctx.calldata.sliceD 0x44 32 0)).toNat : Int)
          allow := (path, (Bytes.toU256 (ctx.calldata.sliceD 0x44 32 0)).toNat) :: L.allow }
        c.result sf.world L_after)
    {rem : Nat} {tl : List (List Nat × Nat)}
    (hallow_after : L_after.allow = (path, rem) :: tl) :
    let tokAddr := (Bytes.toU256 (ctx.calldata.sliceD 0x04 32 0)).toAddress
    let amountNat := (Bytes.toU256 (ctx.calldata.sliceD 0x44 32 0)).toNat
    let L_open := { L with D := L.D - (amountNat : Int), allow := (path, amountNat) :: L.allow }
    (∃ c ∈ Frame.Run.calls T.run, L_open.Inv tokAddr R c.child.enteredWorld) ∧
      L_after.Inv tokAddr R sf.world ∧
      L_after.U = L.U ∧
      { L_after with allow := tl }.Inv tokAddr R sf.world := by
  have hspec :=
    take_erc20_bytecode_spec hctx_mgr hn hcd_len hsel hunl htok hslot_cnt hslot_sc hslot_sr
      hs hst hm hw
  rcases hspec with ⟨_, _, _, c, hc, _, hk, _, hcal, hrec, _, hsel_cd, _, _, hw_st, hcur_mid,
    hres_mid, out_c, gasLeft, sg, w', sub, trail, hres, _, hwf⟩
  have hbal_mid : R.bal c.child.enteredWorld manager = R.bal w0 manager :=
    tokenReader_bal_eq_of_storage_eq R fun a k => by rw [hw_st]
  have hsync_mid : V4.syncedCurrency c.child.enteredWorld =
      (Bytes.toU256 (ctx.calldata.sliceD 0x04 32 0)).toAddress →
      V4.syncedCurrency w0 = (Bytes.toU256 (ctx.calldata.sliceD 0x04 32 0)).toAddress ∧
        V4.syncedReserve c.child.enteredWorld = V4.syncedReserve w0 := by
    intro hc_eq
    exact ⟨hcur_mid.symm.trans hc_eq, hres_mid⟩
  have hinv_open :=
    take_call_preserves_inv hinv path
      (Bytes.toU256 (ctx.calldata.sliceD 0x44 32 0)).toNat hbal_mid hsync_mid
  have hrule := hchild c hc hk hcal hrec hsel_cd
  have hres_sf : c.result = .ok (.success out_c gasLeft sg sf.world sub trail) := by
    rw [hwf]; exact hres
  obtain ⟨hinv_after, hU_after⟩ :=
    child_boundary_preserves_inv ⟨.success out_c gasLeft sg sf.world sub trail, hres_sf⟩ hrule
      hinv_open
  have hinv_ret := transfer_return_preserves_inv hallow_after hinv_after
  exact ⟨⟨c, hc, hinv_open⟩, hinv_after, hU_after, hinv_ret⟩

/-- `PoolManager.lift` entry corollary for ERC-20 `sync`: directly lifts a stopping `Frame.Run`
starting at entry pc `0` of deployed PoolManager `code` to **I1** & **I2** preservation. -/
theorem frame_sync_erc20_preserves_inv {r : Frame.Running} {out : Bytes} {sf : Frame.State}
    (t : Frame.Run r (.exit (.ok (.finished out sf))))
    (hcode : r.context.code = code) (hpc : r.pc = 0)
    {R : Token.Reader (Bytes.toU256 (r.context.calldata.sliceD 0x04 32 0)).toAddress}
    {L : SliceLedger}
    (hinv : L.Inv (Bytes.toU256 (r.context.calldata.sliceD 0x04 32 0)).toAddress R r.state.world)
    (hctx_mgr : r.context.recipient = manager)
    (hn : r.context.block.rules.stateGas = none)
    (hall : AllStaticWorldPreserved ⟨r, .ok (.finished out sf), t⟩)
    (hcd_len : 0x24 ≤ r.context.calldata.length ∧ r.context.calldata.length < 2 ^ 128)
    (hsel :
      (Bytes.toU256 (r.context.calldata.sliceD 0 32 0) >>> (Bytes.toU256 [0xe0]).toNat) =
        Bytes.toU256 [0xa5, 0x84, 0x11, 0x94])
    (htok : Bytes.toU256 (r.context.calldata.sliceD 0x04 32 0) &&& mask160 ≠ 0)
    (hst : r.state.stack = []) (hm : r.state.memory.ByteEq Memory.empty)
    (hquery : ∀ c ∈ Frame.Run.calls t,
      c.child.message.context.isStatic = true →
      c.child.message.context.recipient =
        (Bytes.toU256 (r.context.calldata.sliceD 0x04 32 0)).toAddress →
      Blanc.Chain.calldataSelector c.child.message.context.calldata = Blanc.Chain.selBalanceOf →
      Blanc.Chain.calldataWord c.child.message.context.calldata 0 = manager.toU256.toNat →
      c.child.enteredWorld = r.state.world →
      ∀ bal : U256, Blanc.Chain.decodedWord? c.result = some bal.toNat →
        bal.toNat = R.bal r.state.world manager) :
    L.Inv (Bytes.toU256 (r.context.calldata.sliceD 0x04 32 0)).toAddress R sf.world := by
  obtain ⟨f, hf, hrun⟩ := PoolManager.lift hcode hpc (by simp only [Stops]) t
  rw [show cert.prog[0]? = some t_0000_c0 from rfl] at hf
  obtain ⟨rfl⟩ := Option.some.inj hf
  exact sync_erc20_preserves_inv hinv hctx_mgr hn hall hcd_len hsel htok hrun hst hm rfl hquery

/-- `PoolManager.lift` entry corollary for ERC-20 `settle`: directly lifts a stopping `Frame.Run`
starting at entry pc `0` of deployed PoolManager `code` to **I1** & **I2** preservation. -/
theorem frame_settle_erc20_preserves_inv {r : Frame.Running} {out : Bytes} {sf : Frame.State}
    (t : Frame.Run r (.exit (.ok (.finished out sf))))
    (hcode : r.context.code = code) (hpc : r.pc = 0)
    {R : Token.Reader
      ((r.state.world.transientStorage.getD manager .empty).get syncedCurrencySlotU256).toAddress}
    {L : SliceLedger}
    (hinv : L.Inv
      ((r.state.world.transientStorage.getD manager .empty).get syncedCurrencySlotU256).toAddress
      R r.state.world)
    (hctx_mgr : r.context.recipient = manager)
    (hn : r.context.block.rules.stateGas = none)
    (hall : AllStaticWorldPreserved ⟨r, .ok (.finished out sf), t⟩)
    (hcd_len : 4 ≤ r.context.calldata.length ∧ r.context.calldata.length < 2 ^ 128)
    (hsel :
      (Bytes.toU256 (r.context.calldata.sliceD 0 32 0) >>> (Bytes.toU256 [0xe0]).toNat) =
        Bytes.toU256 [0x11, 0xda, 0x60, 0xb4])
    (hunl : V4.Unlocked r.state.world)
    (htok :
      ((r.state.world.transientStorage.getD manager .empty).get syncedCurrencySlotU256) &&&
        mask160 ≠ 0)
    (hslot_cnt :
      deltaSlotU256 r.context.caller.toU256
          ((r.state.world.transientStorage.getD manager .empty).get syncedCurrencySlotU256) ≠
        countSlotU256)
    (hslot_sc :
      deltaSlotU256 r.context.caller.toU256
          ((r.state.world.transientStorage.getD manager .empty).get syncedCurrencySlotU256) ≠
        syncedCurrencySlotU256)
    (hst : r.state.stack = []) (hm : r.state.memory.ByteEq Memory.empty)
    (hquery : ∀ c ∈ Frame.Run.calls t,
      c.child.message.context.isStatic = true →
      c.child.message.context.recipient =
        ((r.state.world.transientStorage.getD manager .empty).get syncedCurrencySlotU256).toAddress →
      Blanc.Chain.calldataSelector c.child.message.context.calldata = Blanc.Chain.selBalanceOf →
      Blanc.Chain.calldataWord c.child.message.context.calldata 0 = manager.toU256.toNat →
      c.child.enteredWorld = r.state.world →
      ∀ bal : U256, Blanc.Chain.decodedWord? c.result = some bal.toNat →
        bal.toNat = R.bal r.state.world manager) :
    { L with
      D := L.D + ((R.bal r.state.world manager : Int) - (V4.syncedReserve r.state.world : Int)) }.Inv
      ((r.state.world.transientStorage.getD manager .empty).get syncedCurrencySlotU256).toAddress
      R sf.world := by
  obtain ⟨f, hf, hrun⟩ := PoolManager.lift hcode hpc (by simp only [Stops]) t
  rw [show cert.prog[0]? = some t_0000_c0 from rfl] at hf
  obtain ⟨rfl⟩ := Option.some.inj hf
  exact settle_erc20_preserves_inv hinv hctx_mgr hn hall hcd_len hsel hunl htok hslot_cnt hslot_sc
    hrun hst hm rfl hquery

/-- `PoolManager.lift` entry corollary for ERC-20 `take`: directly lifts a stopping `Frame.Run`
starting at entry pc `0` of deployed PoolManager `code` to the Appendix J1 open/child/return
**I1** & **I2** composition. -/
theorem frame_take_erc20_j1_composition {r : Frame.Running} {out : Bytes} {sf : Frame.State}
    (t : Frame.Run r (.exit (.ok (.finished out sf))))
    (hcode : r.context.code = code) (hpc : r.pc = 0)
    {R : Token.Reader (Bytes.toU256 (r.context.calldata.sliceD 0x04 32 0)).toAddress}
    {L : SliceLedger}
    (hinv : L.Inv (Bytes.toU256 (r.context.calldata.sliceD 0x04 32 0)).toAddress R r.state.world)
    (hctx_mgr : r.context.recipient = manager)
    (hn : r.context.block.rules.stateGas = none)
    (hcd_len : 0x64 ≤ r.context.calldata.length ∧ r.context.calldata.length < 2 ^ 128)
    (hsel :
      (Bytes.toU256 (r.context.calldata.sliceD 0 32 0) >>> (Bytes.toU256 [0xe0]).toNat) =
        Bytes.toU256 [0x0b, 0x0d, 0x9c, 0x09])
    (hunl : V4.Unlocked r.state.world)
    (htok : Bytes.toU256 (r.context.calldata.sliceD 0x04 32 0) &&& mask160 ≠ 0)
    (hslot_cnt :
      deltaSlotU256 r.context.caller.toU256 (Bytes.toU256 (r.context.calldata.sliceD 0x04 32 0)) ≠
        countSlotU256)
    (hslot_sc :
      deltaSlotU256 r.context.caller.toU256 (Bytes.toU256 (r.context.calldata.sliceD 0x04 32 0)) ≠
        syncedCurrencySlotU256)
    (hslot_sr :
      deltaSlotU256 r.context.caller.toU256 (Bytes.toU256 (r.context.calldata.sliceD 0x04 32 0)) ≠
        syncedReserveSlotU256)
    (hst : r.state.stack = []) (hm : r.state.memory.ByteEq Memory.empty)
    (path : List Nat) {L_after : SliceLedger}
    (hchild : ∀ c ∈ Frame.Run.calls t,
      c.child.message.kind = .call →
      c.child.message.context.caller = manager →
      c.child.message.context.recipient =
        (Bytes.toU256 (r.context.calldata.sliceD 0x04 32 0)).toAddress →
      Blanc.Chain.calldataSelector c.child.message.context.calldata = Blanc.Chain.selTransfer →
      ChildAccountingRule
        (Bytes.toU256 (r.context.calldata.sliceD 0x04 32 0)).toAddress R c.child.enteredWorld
        { L with
          D := L.D - ((Bytes.toU256 (r.context.calldata.sliceD 0x44 32 0)).toNat : Int)
          allow := (path, (Bytes.toU256 (r.context.calldata.sliceD 0x44 32 0)).toNat) :: L.allow }
        c.result sf.world L_after)
    {rem : Nat} {tl : List (List Nat × Nat)}
    (hallow_after : L_after.allow = (path, rem) :: tl) :
    let tokAddr := (Bytes.toU256 (r.context.calldata.sliceD 0x04 32 0)).toAddress
    let amountNat := (Bytes.toU256 (r.context.calldata.sliceD 0x44 32 0)).toNat
    let L_open := { L with D := L.D - (amountNat : Int), allow := (path, amountNat) :: L.allow }
    (∃ c ∈ Frame.Run.calls t, L_open.Inv tokAddr R c.child.enteredWorld) ∧
      L_after.Inv tokAddr R sf.world ∧
      L_after.U = L.U ∧
      { L_after with allow := tl }.Inv tokAddr R sf.world := by
  obtain ⟨f, hf, hrun⟩ := PoolManager.lift hcode hpc (by simp only [Stops]) t
  rw [show cert.prog[0]? = some t_0000_c0 from rfl] at hf
  obtain ⟨rfl⟩ := Option.some.inj hf
  exact take_erc20_j1_composition hinv hctx_mgr hn hcd_len hsel hunl htok hslot_cnt hslot_sc
    hslot_sr hrun hst hm rfl path hchild hallow_after

end Blanc.Lift.UniswapV4.PoolManager
