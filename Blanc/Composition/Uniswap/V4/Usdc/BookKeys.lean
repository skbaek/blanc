import Blanc.Composition.Uniswap.V4.Usdc.QuietFrames
import Blanc.Composition.Uniswap.V4.Usdc.Seed
import Blanc.Composition.Uniswap.V4.Usdc.ProxyWalk

/-! # The proxy spares all balance and manager allowance words

Only the proxy's own writes are covered here. Calls count separately
in the storage induction. Separation from both proxy slots follows from
the original seed preimages, which include both slot names. -/

namespace Blanc.V4.Usdc

open Jaune Blanc.Chain Blanc.V4.Headline Blanc.Lift

/-- The supply, each balance and each allowance from the manager. -/
inductive BookKey : U256 → Prop where
  | supply : BookKey (11 : Nat).toU256
  | balance (a : Address) : BookKey (hashSlot (mapPre (addrWord a) 9) 0).toU256
  | allowance (b : Address) : BookKey (hashSlot (usdcAllowancePre manager b) 0).toU256

private theorem distinct {q : Bytes} (unlisted : q ∉ usdcSeedPres)
    (separate : SlotsApart usdcPlainSlots (usdcSeedPres ++ [q])) {k : Nat}
    (small : k < 2 ^ 256) (member : k ∈ usdcSeedWords.map Prod.fst) :
    (hashSlot q 0).toU256 ≠ k.toU256 := by
  intro bad
  have same := congrArg U256.toNat bad
  rw [U256.toNat_toU256_of_lt (show hashSlot q 0 < 2 ^ 256 from Nat.mod_lt _ (by decide)),
    U256.toNat_toU256_of_lt small, hashSlot_zero] at same
  exact keccakN_not_seed unlisted separate (same.symm ▸ member)

theorem BookKey.outsideProxy (apart : UsdcListedApart usdcSeedPres) {k : U256} (h : BookKey k) :
    k ≠ usdcAdminSlot.toU256 ∧ k ≠ usdcImplSlot.toU256 := by
  have admin : usdcAdminSlot ∈ usdcSeedWords.map Prod.fst := by
    exact List.mem_map.mpr ⟨usdcSeedAdmin, by decide +kernel, by rw [usdcSeedAdmin_eq]⟩
  have impl : usdcImplSlot ∈ usdcSeedWords.map Prod.fst := by
    exact List.mem_map.mpr ⟨usdcSeedImpl, by decide +kernel, by rw [usdcSeedImpl_eq]⟩
  cases h with
  | supply => decide +kernel
  | balance a =>
    have away {k : Nat} := distinct (k := k) (balancePre_not_seed a) (apart.1 a)
    exact ⟨away (by decide) admin, away (by decide) impl⟩
  | allowance b =>
    have away {k : Nat} := distinct (k := k) (allowancePre_not_seed b) (apart.2 b)
    exact ⟨away (by decide) admin, away (by decide) impl⟩

theorem proxy_spares_books {F : Frame.Run.Node} (scope : UsdcForkScope F.start.context.block.fork)
    (code : F.start.context.code = Blanc.Lift.Usdc.Proxy.code) (entered : F.start.Entered)
    (apart : UsdcListedApart usdcSeedPres) : SparesKeys BookKey F where
  noStateGas := usdcScope_noStateGas scope
  noDelete := fun m hm => (ProxyWalk.proxy_frame code entered m hm).1
  spared := by
    intro m hm st read
    obtain ⟨_, k, rest, stack, which⟩ := (ProxyWalk.proxy_frame code entered m hm).2.2.1 st.1
    unfold SStoreKey at read
    rw [stack] at read
    change BookKey k at read
    have away := read.outsideProxy apart
    exact which.elim (fun h => away.1 h.1) (fun h => away.2 h.1)

end Blanc.V4.Usdc
