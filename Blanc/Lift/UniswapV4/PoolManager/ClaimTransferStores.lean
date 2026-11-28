import Blanc.Lift.UniswapV4.PoolManager.ClaimTransferMath

/-! Storage observations used while walking the checked ERC-6909 transfer bodies. -/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift

/-- The persistent value of a word at the actual callee address. -/
def claimStored (ctx : CallContext) (w : World) (key : U256) : U256 :=
  (w.state.get ctx.recipient).storage.get key

/-- A single checked persistent write updates its target word and leaves every other word and
all transient storage unchanged. -/
structure ClaimStore (ctx : CallContext) (key value : U256) (w w' : World) : Prop where
  writes : claimStored ctx w' key = value
  other : ∀ k, k ≠ key → claimStored ctx w' k = claimStored ctx w k
  transient : w'.transientStorage = w.transientStorage

theorem claim_runp_sload {T : Frame.Run.Node} {ctx : CallContext} {s : Frame.State}
    {f : SFunc} {key : U256} {rest : List U256} {m : Memory} {w : World} {o : Outcome}
    {Q : Outcome → Prop} (hs : SFunc.RunP (StepIn T) cert.prog ctx s (.next (.plain .sload) f) o)
    (hst : s.stack = key :: rest) (hm : s.memory.ByteEq m) (hw : s.world = w)
    (k : ∀ st, SFunc.RunP (StepIn T) cert.prog ctx st f o →
      st.stack = claimStored ctx w key :: rest → st.memory.ByteEq m → st.world = w → Q o) :
    Q o := by
  cases hs with
  | next step hs =>
    obtain ⟨hₛ, hₘ, hᵥ⟩ := step_sload hst step.run
    exact k _ hs (by rwa [← hw]) (hₘ ▸ hm) (hᵥ.trans hw)

theorem claim_runp_sstore {T : Frame.Run.Node} {ctx : CallContext} {s : Frame.State}
    {f : SFunc} {key value : U256} {rest : List U256} {m : Memory} {w : World} {o : Outcome}
    {Q : Outcome → Prop} (hs : SFunc.RunP (StepIn T) cert.prog ctx s (.next (.plain .sstore) f) o)
    (hst : s.stack = key :: value :: rest) (hm : s.memory.ByteEq m) (hw : s.world = w)
    (k : ∀ st, SFunc.RunP (StepIn T) cert.prog ctx st f o →
      st.stack = rest → st.memory.ByteEq m → ClaimStore ctx key value w st.world → Q o) :
    Q o := by
  cases hs with
  | next step hs =>
    obtain ⟨hₛ, hₘ, ht, hk, hr, _, _⟩ := step_sstore_world hst step.run
    exact k _ hs hₛ (hₘ ▸ hm) ⟨hk, hw ▸ hr, ht.trans (congrArg World.transientStorage hw)⟩

/-- World effects of debiting a source and then crediting a destination by one exact amount. -/
structure ClaimMove (ctx : CallContext) (source target : U256) (w w' : World) : Prop where
  combined : (claimStored ctx w' source).toNat + (claimStored ctx w' target).toNat =
    (claimStored ctx w source).toNat + (claimStored ctx w target).toNat
  other : ∀ k, k ≠ source → k ≠ target → claimStored ctx w' k = claimStored ctx w k
  transient : w'.transientStorage = w.transientStorage

/-- The credit reads the intermediate store. Consequently the same-slot case restores the
original word, and the two-slot case preserves the exact combined natural balance. -/
theorem ClaimMove.of_stores {ctx : CallContext} {source target debit credit amount : U256}
    {w mid w' : World} (first : ClaimStore ctx source debit w mid)
    (second : ClaimStore ctx target credit mid w')
    (less : debit.toNat + amount.toNat = (claimStored ctx w source).toNat)
    (more : credit.toNat = (claimStored ctx mid target).toNat + amount.toNat) :
    ClaimMove ctx source target w w' := by
  refine ⟨?_, fun k hs ht => (second.other k ht).trans (first.other k hs),
    second.transient.trans first.transient⟩
  by_cases eq : source = target
  · subst target
    rw [second.writes, more, first.writes, less]
  · rw [second.writes, second.other _ eq, first.writes, more, first.other _ (Ne.symm eq)]
    omega

end Blanc.Lift.UniswapV4.PoolManager
