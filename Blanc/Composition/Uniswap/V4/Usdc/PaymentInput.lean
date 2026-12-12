import Blanc.Chain.AddrWords
import Blanc.Chain.TransferSelector
import Blanc.Lift.WordBits
import Blanc.Lift.CalldataSelectorWord
import Blanc.Lift.Usdc.Impl.GasRequest
import Blanc.Lift.Usdc.Proxy.GasFrame
import Blanc.Composition.Uniswap.V4.Headline.TokenTheorems

/-! # From a manager payment to the two USDC bytecode requests -/

namespace Blanc.V4.Usdc.Payment

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.Lift Blanc.V4.Headline
open Blanc.Lift.Usdc.Proxy.Payment
open Blanc.Lift.Usdc.Impl.Payment (balanceWord balanceKey)

variable {ctx : CallContext} {W : World} {r : Address} {x : U256}

/-- Both dispatchers and both arguments read the bytes named in the manager's request. -/
theorem packet (cd : ctx.calldata = (wordOf selTransfer).drop 28 ++ addrWord r ++ x.toBytes) :
    ctx.calldata.length = 68 ∧ Blanc.Lift.Usdc.Proxy.Payment.selector ctx = 0xa9059cbb ∧
    Bytes.toU256 (ctx.calldata.sliceD 0 32 0) >>> 224 = 0xa9059cbb ∧
    (Bytes.toU256 (ctx.calldata.sliceD 4 32 0)).toAddress = r ∧
    Bytes.toU256 (ctx.calldata.sliceD 36 32 0) = x := by
  have four : ((wordOf selTransfer).drop 28).length = 4 := by decide +kernel
  have size : ((wordOf selTransfer).drop 28 ++ addrWord r).length = 36 := by
    rw [List.length_append, four, addrWord_length]
  have sel : calldataSelector ctx.calldata = 0xa9059cbb := by
    rw [cd, List.append_assoc, calldataSelector_transfer]
    decide +kernel
  have top := calldataSelectorWord_shr sel (by decide)
  refine ⟨?_, ?_, top, ?_, ?_⟩
  · rw [cd, List.length_append, size, U256.length_toBytes]
  · unfold Blanc.Lift.Usdc.Proxy.Payment.selector
    rw [WordBits.U256.and_comm]
    exact (selectorWord_shr_eq_div_and _).symm.trans top
  · rw [cd, List.append_assoc, List.sliceD, List.drop_left' four,
      List.takeD_eq_take 0 (by rw [List.length_append, addrWord_length]; omega),
      List.take_left' (addrWord_length r), toU256_addrWord, toAddress_toU256]
  · rw [cd, List.sliceD, List.drop_left' size, List.takeD_eq_take 0 (U256.length_toBytes x).ge,
      List.take_of_length_le (U256.length_toBytes x).le, U256.toU256_toBytes]

theorem key_eq (a : Address) : hashSlot (mapPre (addrWord a) 9) 0 = (balanceKey a).toNat := by
  unfold hashSlot keccakN
  rw [Nat.add_zero, Nat.mod_eq_of_lt (U256.toNat_lt _)]
  exact congrArg U256.toNat (congrArg Bytes.keccak
    (congrArg (addrWord a ++ ·) (show wordOf 9 = (9 : U256).toBytes from rfl)))

theorem word_eq (recipient : ctx.recipient = usdc) (W : World) (a : Address) :
    (balanceWord ctx W a).toNat = usdcWord W a := by
  have key : balanceKey a = (hashSlot (mapPre (addrWord a) 9) 0).toU256 := by
    rw [key_eq, toU256_toNat]
  unfold balanceWord Blanc.Lift.Usdc.Impl.Payment.word
  rw [recipient, key]
  rfl

theorem unpaused {v : U256} (off : v.toNat / 2 ^ 160 % 2 ^ 8 = 0) :
    (v / Nat.toU256 (2 ^ 160)) &&& 0xff = 0 := by
  apply U256.toNat_inj
  change (U256.and _ _).toNat = _
  rw [U256.toNat_and, U256.toNat_div (by decide), show (255 : U256).toNat = 2 ^ 8 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]
  exact off

/-- The total supply bound leaves room for the credit, even when both balances
are individually as large as allowed by the reading. -/
theorem implementation (recp : ctx.recipient = usdc) (caller : ctx.caller = manager)
    (cd : ctx.calldata = (wordOf selTransfer).drop 28 ++ addrWord r ++ x.toBytes)
    (zero : ctx.value = 0) (mutable : ctx.isStatic = false) (fork : WalkRules ctx.block.fork)
    (code : ctx.code = Blanc.Lift.Usdc.Impl.code) (openToken : UsdcOpen W r)
    (bounds : usdcWord W manager < 2 ^ 127 ∧ usdcWord W r < 2 ^ 127)
    (funds : x.toNat ≤ usdcToken.balance W manager) (receiver : r ≠ 0)
    (separate : hashSlot (mapPre (addrWord manager) 9) 0 ≠ hashSlot (mapPre (addrWord r) 9) 0) :
    Blanc.Lift.Usdc.Impl.Payment.Request ctx W r x := by
  obtain ⟨size, _, sel, target, amount⟩ := packet cd
  refine ⟨code, fork, size, sel, target, amount, zero, mutable, ?_, ?_, ?_, ?_, ?_, ?_, receiver⟩
  · unfold Blanc.Lift.Usdc.Impl.Payment.word
    rw [recp]
    exact unpaused openToken.1
  · rw [word_eq recp, caller]
    exact openToken.2.1
  · rw [word_eq recp, caller]
    exact funds.trans (Nat.mod_le _ _)
  · rw [word_eq recp]
    have le : x.toNat ≤ usdcWord W manager := funds.trans (Nat.mod_le _ _)
    omega
  · rw [caller]
    intro same
    apply separate
    rw [key_eq, key_eq, same]
  · rw [caller]
    decide +kernel

theorem implementation_address (recp : ctx.recipient = usdc) (wired : UsdcWired W) :
    (impl ctx W).toAddress = usdcImpl := by
  have eq : impl ctx W = usdcImpl.toU256 := by
    apply U256.toNat_inj
    unfold impl
    rw [recp]
    exact wired.1
  rw [eq, toAddress_toU256]

theorem ordinary : ∀ f ∈ managerForks, ¬ f.ruleSet.isPrecompile usdcImpl := by decide +kernel

theorem direct : getDelegatedCodeAddress Blanc.Lift.Usdc.Impl.code = none := by
  have h : ¬ isValidDelegation Blanc.Lift.Usdc.Impl.code :=
    fun valid => (by decide +kernel : Blanc.Lift.Usdc.Impl.code.size ≠ eoaDelegatedCodeLength) valid.1
  rw [getDelegatedCodeAddress, ite_eq_right h]

theorem proxy (recp : ctx.recipient = usdc) (caller : ctx.caller = manager)
    (cd : ctx.calldata = (wordOf selTransfer).drop 28 ++ addrWord r ++ x.toBytes)
    (fork : WalkRules ctx.block.fork) (recent : ctx.block.fork ∈ managerForks)
    (code : ctx.code = Blanc.Lift.Usdc.Proxy.code) (wired : UsdcWired W)
    (runtime : (W.state.get usdcImpl).code = Blanc.Lift.Usdc.Impl.code)
    (depth : 1 ≤ ctx.depthLeft) : Request ctx W := by
  obtain ⟨size, sel, _⟩ := packet cd
  have addr := implementation_address recp wired
  refine ⟨code, fork, size, sel, ?_, ?_, ?_, by omega⟩
  · have adminWord : admin ctx W = usdcAdmin.toU256 := by
      apply U256.toNat_inj
      unfold admin
      rw [recp]
      exact wired.2
    rw [caller, adminWord]
    decide +kernel
  · rw [addr, runtime]
    exact direct
  · rw [addr]
    exact ordinary _ recent

theorem funded {gas : Nat} (recp : ctx.recipient = usdc)
    (price : usdcTransferGasFresh ≤ gas ∨ (usdcTransferGasHeld ≤ gas ∧ usdcWord W r ≠ 0)) :
    let budget := Blanc.Lift.Usdc.Impl.Payment.budget ctx W r
    budget ≤ except64th (gas - 7245) ∧ 7245 + budget + 44 ≤ gas := by
  unfold Blanc.Lift.Usdc.Impl.Payment.budget
  dsimp only
  split
  · rename_i empty
    have zero : usdcWord W r = 0 := by rw [← word_eq recp, empty]; rfl
    have fresh : 41604 ≤ gas := price.resolve_right fun h => h.2 zero
    exact ⟨le_trans (show 33823 ≤ except64th (41604 - 7245) by decide)
      (except64th_mono (by omega)), by omega⟩
  · have held : 24232 ≤ gas := price.elim (fun h => le_trans (by decide) h) And.left
    exact ⟨le_trans (show 16722 ≤ except64th (24232 - 7245) by decide)
      (except64th_mono (by omega)), by omega⟩

end Blanc.V4.Usdc.Payment
