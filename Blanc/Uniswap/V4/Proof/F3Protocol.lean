import Blanc.Lift.UniswapV4.PoolManager.CollectFeesSpine
import Blanc.Uniswap.V4.Proof.PostingChain
import Blanc.Uniswap.V4.Proof.SwapFrame

/-! # Carrying the protocol's claim across word wrap

The mathematical total increases by the full protocol share of a swap.
It falls by the amount actually collected, even when a zero argument
selects the entire stored word. Account postings leave the total alone.
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.UniswapV4.PoolManager Blanc.V4

/-- The balance in the unwrapped book projects to the deployed fee counter. -/
def ProtocolCounter (w : World) (c : Address) (total : Nat) : Prop :=
  protocolFeesAccrued w c = total % 2 ^ 256

/-- A swap keeps the exact counter projection, including wrap. -/
theorem ProtocolCounter.credit {T : List Bytes} (apart : PreApart (T ++ constantPres)) {key : PoolKey}
    {q : Blanc.CL.SwapParams} {W W1 W2 W3 : World} {ctx : CallContext} {currency amount : U256}
    (pool : poolPre key ∈ T) (frame : SwapCoreFrame T key q W W1)
    (credit : SwapProtocolCredit ctx currency amount W1 W2) (recipient : ctx.recipient = manager)
    (listed : feesPre currency.toAddress ∈ T) (tail : ∀ k, sload manager W3 k = sload manager W2 k)
    {total : Nat} (before : ProtocolCounter W currency.toAddress total) :
    ProtocolCounter W3 currency.toAddress (total + amount.toNat) := by
  unfold ProtocolCounter at before ⊢
  rw [swapUpdate_accrued_word apart pool frame credit recipient listed tail, before, Nat.mod_add_mod]

/-- The deployed collection code can take at most the low word. The part
of the book in excess of that word therefore survives the collection. -/
theorem ProtocolCounter.collect {F : Frame.Run.Node} (frame : ManagerFrame F)
    (data : CollectFeesSpineData F) (total : Nat) :
    let cur := (Bytes.toU256 (F.start.context.calldata.sliceD 0x24 32 0)).toAddress
    let raw := Bytes.toU256 (F.start.context.calldata.sliceD 0x44 32 0)
    let stored := protocolFeesAccrued (nodeWorldN F) cur
    let paid := if raw = 0 then stored else raw.toNat
    let after := nodeWorldN data.callNode
    ProtocolCounter (nodeWorldN F) cur total →
      paid ≤ total ∧ ProtocolCounter after cur (total - paid) ∧
        total - paid - protocolFeesAccrued after cur = total - stored := by
  intro cur raw stored paid after before
  have recp : F.start.context.recipient = manager := beq_iff_eq.mp frame.runsAs
  let word := (F.start.state.world.state.get F.start.context.recipient).storage.get
    (hashSlot (feesPre cur) 0).toU256
  have old : stored = word.toNat := by
    unfold stored protocolFeesAccrued sload nodeWorldN
    rw [← recp]
  have amt : paid = (if raw = 0 then word else raw).toNat := by
    unfold paid
    rw [old]
    split <;> rfl
  have le : paid ≤ stored := by rw [amt, old]; exact data.amtLe
  have moved : protocolFeesAccrued after cur = stored - paid := by
    rw [old, amt]
    unfold after protocolFeesAccrued sload nodeWorldN
    rw [← recp, data.callPersistent.1,
      U256.toNat_sub_eq_of_le _ _ (U256.le_iff_toNat_le_toNat.mpr data.amtLe)]
  have low : stored = total % 2 ^ 256 := before
  have bounded : stored ≤ total := low.trans_le (Nat.mod_le _ _)
  refine ⟨le.trans bounded, ?_, by rw [moved]; omega⟩
  unfold ProtocolCounter
  rw [moved]
  have restore : stored - paid + 2 ^ 256 * (total / 2 ^ 256) = total - paid := by
    have identity := Nat.mod_add_div total (2 ^ 256)
    omega
  rw [← restore, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt]
  have small := Nat.mod_lt total (by decide : 0 < 2 ^ 256)
  omega

/-- Postings after the swap move the signed deltas by their sum and
preserve the full protocol balance, in both the word and the book. -/
theorem Postings.protocol {T : List Bytes} (apart : PreApart (T ++ constantPres))
    {W W' : World} {G : Ghost} {L : List Posting} (posted : Postings W L W')
    (listed : PostingsListed T L) (related : RelOn T W G)
    {c : Address} {total : Nat} (before : ProtocolCounter W c total) :
    ProtocolCounter W' c total ∧ RelOn T W' G ∧
      bookWithProtocol T W' G c total = bookWithProtocol T W G c total + postedSum L c := by
  obtain ⟨related', change⟩ := Postings.book apart posted listed related
  have same : protocolFeesAccrued W' c = protocolFeesAccrued W c := posted.sload _
  refine ⟨same.trans before, related', ?_⟩
  unfold bookWithProtocol
  rw [change c, same]
  ring

end Blanc.V4.Proof
