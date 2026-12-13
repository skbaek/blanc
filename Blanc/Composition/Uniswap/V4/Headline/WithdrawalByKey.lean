import Blanc.Composition.Uniswap.V4.Headline.WithdrawalPays
import Blanc.Chain.Secp256k1.Recover

/-!
# Withdrawal from a matching key

At a block end a provider can compare the address of her public key with the owner she
reads. She chooses her request, fees and gas limit. Fix the block in progress where she
would send it. Its chain id and her account nonce now fix the signing digest. The intrinsic
cost ignores the signature (`Lp.withdrawalIntrinsic_eq`), so she can settle the cost and
gas conditions before signing. A matching key gives an accepted signature for
that digest. The payment claim concerns the run of that signed transaction.

`IsEoa` says a valid scalar maps to the address. It says nothing about who knows the scalar
or what code the account holds. Admission checks the latter separately. The proof witnesses
establish existence only. Never use their fixed nonces to sign a real transaction. There is
no promise of inclusion or claim that an observed signature is the witness.
The payment theorem for every accepted signature still applies to a signed transaction
supplied by the reader.
-/

namespace Blanc.V4.Headline

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4

/-- The provider can make the request with a matching key.

1. She picks an amount within the liquidity she read.
2. She picks a recipient that fits the request.
3. She sets a deadline that covers the block in which she sends it.
4. The owner's address matches a valid secp256k1 key, checked against the public key.
5. The block and her account allow the fees and gas she chose (`Lp.CanPay`).
6. The remaining execution gas covers the figure for the withdrawal (`Lp.CoversGasFor`).

The empty fields in the two cost calculations can be filled arbitrarily without changing
either calculation. No successful recovery is assumed. -/
def Lp.CanSendByKey (gasFigure : Lp.GasFigure) {hist : History} (landing : BlockInProgress hist)
    (held : Holding) (ask : Ask) (choice : Lp.TxChoice) : Prop :=
  ask.amount ≤ held.liquidity ∧ RecipientFits held ask ∧ NotPastIn ask.deadline landing.block ∧
    Secp256k1.IsEoa held.owner ∧ Lp.CanPay landing held ask choice ⟨0, [], []⟩ ∧
    Lp.CoversGasFor gasFigure landing held ask choice ⟨0, [], []⟩

/-- **What a provider with a matching key can withdraw.** For the position and request
she chose there is a signature that recovers her address. The signed transaction runs and,
under the same conditions as for a supplied signature, pays the principal at removal and
the fees on the whole position from the reading and subsequent credits.

1. Read the blocks' forks, restricting the landing to the manager's forks.
2. Read both fresh contracts and the position at the given block ends. A subscriber requires
   the manager to have been deployed no later than the position manager.
3. Check the key, request, fees and gas for this landing (`Lp.CanSendByKey`).
4. Obtain a signature and a run of this request. The remaining conditions concern this run.
5. The owner's side sends nothing about the position over the span, including inside the call.
6. Each currency behaves according to its rules, with the same ether and recipient conditions.
7. The principal meets the chosen minima when removal starts.
8. The hash and zero-address conditions over the span are virtually certain.
9. The withdrawal is made and pays what the reading and subsequent pool activity give. -/
def v4_withdrawal_by_key_headline (gasFigure : Lp.GasFigure) : Prop :=
  ∀ -- The history, the two freshness readings and the position reading.
    (hist : History) (freshAt posmFreshAt readAt : Nat)
    -- The position as read and the request the provider chooses.
    (held : Holding) (ask : Ask)
    -- The block up to the turn of this transaction, and the fees and gas the provider picks.
    (landing : BlockInProgress hist) (choice : Lp.TxChoice)
    -- The state at the end of the block where the position was read.
    (read : State),
    (∃ inHist : readAt < hist.runs.length, read = hist.runs[readAt].post.state) →
    UnderManagerForks hist →
    ReadForPayment hist freshAt posmFreshAt readAt held →
    Lp.CanSendByKey gasFigure landing held ask choice →
    -- The transaction and its run are fixed before choosing the currency rule books.
    ∃ sig, Lp.SignsFor landing held ask choice sig ∧
      ∃ execution, IsRun landing (Lp.withdrawalTx landing held ask choice sig) execution ∧
        ∀ books : RuleBooks,
          OwnersSideQuietThroughoutAt hist readAt landing execution read held.t →
          CurrenciesBehave books hist freshAt landing (ownCall execution) held ask payDepth
            (PlainRecipient hist readAt landing ask.recipient) →
          MinimaMet held ask (attempt execution) →
          SpanVirtuallyCertain hist posmFreshAt readAt landing execution held →
          Withdrawn books held ask landing (Lp.withdrawalTx landing held ask choice sig) execution ∧
            PaidFromReading held ask read
              (momentsThrough hist held.pool freshAt landing execution)
              (blockEndPlace hist held.pool freshAt readAt) (executionDid execution)

end Blanc.V4.Headline

#assert_surface_clean Blanc.V4.Headline.v4_withdrawal_by_key_headline
#assurance_surface Blanc.V4.Headline.v4_withdrawal_by_key_headline
