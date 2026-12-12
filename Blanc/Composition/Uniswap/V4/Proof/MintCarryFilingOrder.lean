import Blanc.Composition.Uniswap.V4.Proof.IntegrityHandlerRules
import Blanc.Composition.Uniswap.V4.Proof.MintCarryWalks

/-! # Filing order for pool keys in an action frame

The handler records a prefix from the first filing store to each of the four stores.
Translate it into the half-open interval on the frame's spine used by the mint carry.
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.V4 Blanc.V4.Headline Blanc.Lift

/-- Each write to the watched key has an unfiled starting point. Until this write
the position manager spawns nothing and stores only to words of that key. -/
theorem filingOrder {F : Frame.Run.Node}
    (entry : entrySelector F = selModifyLiquiditiesWithoutUnlock ∨ entrySelector F = selCallbackEntry)
    (frame : PosmFrame F) (static : AllStaticProtectedKept F) (sized : FrameSized F)
    (t : U256) : FilingOrder F t := by
  intro _ ref a apart i x j atX bound st
  have clauses := (requestAhead entry frame static sized x st.1).1 st.2.1 ref t a apart
  rcases clauses with burn | mint
  · exact (burn.filed j bound st).elim
  obtain ⟨g, pid, keyEq, zero, ⟨left, eq⟩, p, path, safe⟩ := mint.filed j bound st
  have len : left.length + p.length = i := by
    have lt := (List.getElem?_eq_some_iff.mp atX).1
    have he := congrArg List.length eq
    rw [← path, List.length_append, List.length_append, spine_drop_length F.run atX] at he
    omega
  have atG : (Frame.Run.spine F.run)[left.length]? = some g := by
    rw [← eq, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
    exact spine_zero g.run
  have inside : ∀ m, left.length ≤ m → m < i → ∀ y, (Frame.Run.spine F.run)[m]? = some y → y ∈ p := by
    intro m lo hi y atY
    rw [← eq, List.getElem?_append_right lo, ← path, List.getElem?_append_left (by omega)] at atY
    exact List.mem_of_getElem? atY
  refine ⟨left.length, g, by omega, atG, zero,
    fun m lo hi y atY => (safe y (inside m lo hi y atY)).1, ?_⟩
  intro m lo hi y atY store
  obtain ⟨k, hk, key⟩ := (safe y (inside m lo hi y atY)).2 store
  refine ⟨k, hk, List.mem_of_getElem? atY, store, ?_⟩
  unfold filedSlot
  rw [keyEq, key, keccakTwoWords_add_toNat _ _ (by omega)]

end Blanc.V4.Proof
