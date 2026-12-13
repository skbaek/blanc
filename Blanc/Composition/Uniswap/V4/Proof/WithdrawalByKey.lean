import Blanc.Composition.Uniswap.V4.Headline.WithdrawalByKey
import Blanc.Composition.Uniswap.V4.Proof.WithdrawalPaysHeadline
import Blanc.Chain.Secp256k1.Signing

/-!
# Withdrawal from a matching key

The digest is fixed before the signature is obtained. The same three fields give the sender
in the payment theorem, and neither cost condition depends on those fields.
-/

namespace Blanc.V4.Headline

open Jaune Blanc.Chain Blanc.Chain.Secp256k1 Blanc.V4

/-- A matching key gives a signature for this particular withdrawal, including its landing
chain id and the owner's nonce at this point of the block. -/
theorem Lp.exists_signsFor {hist : History} (landing : BlockInProgress hist)
    (held : Holding) (ask : Ask) (choice : Lp.TxChoice) (key : IsEoa held.owner) :
    ∃ sig, Lp.SignsFor landing held ask choice sig := by
  let tx := Lp.withdrawalTx landing held ask choice ⟨0, [], []⟩
  obtain ⟨v, r, s, sender⟩ :=
    exists_eip1559_signature (tx := tx) landing.block.chainId
      (id := landing.block.chainId) (tip := choice.maxPriorityFee) (cap := choice.maxFee)
      (dest := some Posm.addr) (access := []) rfl key
  exact ⟨⟨v.toNat, sigBytes r, sigBytes s⟩, sender⟩

/-- A key matching the owner suffices for the signed request, its run and the payment
guarantee. The run is fixed before the rule books and the conditions on the attempt. -/
theorem v4_withdrawal_by_key : v4_withdrawal_by_key_headline Lp.walkFigure := by
  intro hist freshAt posmFreshAt readAt held ask landing choice read atEnd forks reading canSend
  obtain ⟨amount, fits, deadline, key, pay, gas⟩ := canSend
  obtain ⟨sig, signs⟩ := Lp.exists_signsFor landing held ask choice key
  exact ⟨sig, signs, v4_withdrawal_pays hist freshAt posmFreshAt readAt held ask landing choice
    sig read atEnd forks reading ⟨amount, fits, deadline, signs, pay, gas⟩⟩

end Blanc.V4.Headline
