import Blanc.Composition.Uniswap.V4.Exec.AcceptanceSignature
import Blanc.Composition.Uniswap.V4.Proof.WithdrawalEntryGas

/-! # Intrinsic gas and calldata floor for position 484266's withdrawal -/

namespace Blanc.V4.Witness.Acceptance

open Jaune Blanc.Chain Blanc.V4 Blanc.V4.Headline
open WidenedRequest (held ask)

/-- The recorded withdrawal uses 859 calldata tokens. Each token costs four
gas for the intrinsic charge and ten for the calldata floor. -/
theorem intrinsic_tx115 (signature : signatureInputs = true) :
    Transaction.intrinsicGas (Fork.ruleSet .bpo2) tx held.owner = (24436, 29590) := by
  let token (n : Nat) (b : UInt8) := n + if b = 0 then 1 else 4
  let cost (n : Nat) (b : UInt8) := n + if b = 0 then 4 else 16
  -- Reduce the BPO2 rules with abstract calldata to keep the hex decoder out
  -- of the computation.
  have gas (d : Bytes) :
      Transaction.intrinsicGas (Fork.ruleSet .bpo2) { tx with data := d } held.owner =
        (21000 + d.foldl token 0 * 4, d.foldl token 0 * 10 + 21000) := by
    change (21000 + d.foldl cost 0, d.foldl token 0 * 10 + 21000) = _
    have scale := List.foldl_hom (fun n : Nat => n * 4) (g₁ := token) (g₂ := cost)
      (l := d) (init := 0) (by
        intro n b
        dsimp only [token, cost]
        split <;> omega)
    exact congrArg (fun c => (21000 + c, d.foldl token 0 * 10 + 21000)) scale
  have shape : requestOf held ask = Lp.withdrawalHeadUntil ask.deadline ++
      Lp.unlockDataWith held.t ask.amount ask.min0.val ask.min1.val
        held.pool.currency0 held.pool.currency1 ask.recipientWord := by
    change removalCallWith held.pool held.t ask = _
    unfold removalCallWith Lp.abiBytes Lp.withdrawalHeadUntil
    rw [Lp.unlockData_length, selModifyLiquidities_eq,
      show List.replicate ((32 - 576 % 32) % 32) (0 : UInt8) = [] from rfl, List.append_nil]
    simp only [List.append_assoc]
  let actions := wordOf 64 ++ wordOf 128 ++ Lp.abiBytes Lp.actions
  let decrease := Lp.abiBytes (Lp.decreaseParamsWith held.t ask.amount ask.min0.val ask.min1.val)
  let takePair := Lp.abiBytes (Lp.takePairParams held.pool.currency0 held.pool.currency1 ask.recipientWord)
  let offsets := wordOf 2 ++ wordOf 64 ++ wordOf (64 + decrease.length)
  have count : (requestOf held ask).foldl token 0 = 859 := by
    rewrite [shape]
    change (Lp.withdrawalHeadUntil ask.deadline ++
      (actions ++ (offsets ++ decrease ++ takePair))).foldl token 0 = 859
    have h₁ : (Lp.withdrawalHeadUntil ask.deadline).foldl token 0 = 133 := by decide +kernel
    have h₂ : actions.foldl token 133 = 276 := by decide +kernel
    have h₃ : offsets.foldl token 276 = 384 := by decide +kernel
    have h₄ : decrease.foldl token 384 = 665 := by decide +kernel
    have h₅ : takePair.foldl token 665 = 859 := by decide +kernel
    simp only [List.foldl_append, h₁, h₂, h₃, h₄, h₅]
  have priced (d : Bytes) (tokens : d.foldl token 0 = 859) :
      Transaction.intrinsicGas (Fork.ruleSet .bpo2) { tx with data := d } held.owner =
        (24436, 29590) := by
    rw [gas, tokens]
  simp only [signatureInputs, Bool.and_eq_true, decide_eq_true_eq] at signature
  have same (t : Transaction) (d : Bytes) (eq : d = t.data) :
      t = { t with data := d } := by
    subst d
    rfl
  exact (congrArg (fun t => Transaction.intrinsicGas (Fork.ruleSet .bpo2) t held.owner)
    (same tx _ signature.1)).trans (priced _ count)

end Blanc.V4.Witness.Acceptance
