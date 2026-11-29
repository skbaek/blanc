import Blanc.Uniswap.V4.Proof.SolvencyInterface
import Blanc.Uniswap.V4.Proof.FeeAccrualFacts
import Blanc.Lift.UniswapV4.PoolManager.SwapKeyHashed

/-!
# Reading an earlier segment start through `PriorStartsRelated`

A segment that walks its frame again from the entry, such as `swap`'s last segment, needs the
pool's stored words at an earlier segment start of the frame to be sane. `PriorStartsRelated` hands
it a ghost related to the world there over a list that holds the spine's earlier hashes, with the
price relation; when the frame's key is hashed before that start and its pool was initialised at the
frame's entry, `RelOn`'s initialised branch makes the stored view sane (`viewSane_of_relOn`).
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.V4

/-- **The pool's stored words are sane at an earlier segment start.** If the frame's key is listed by
every list holding the spine's hashes before `n₀`, and its pool's stored price is nonzero at the
frame's entry, the pool's stored view at `n₀` is sane. -/
theorem PriorStartsRelated.viewSane {F n n₀ : Frame.Run.Node} {prev₀ : Option Frame.Run.Node}
    (h : PriorStartsRelated F n) (start : SegStartDone F prev₀ n₀) (before : n ∈ Frame.Run.spine n₀.run)
    (hashed : ∀ S₀, PriorFrameHashes F n₀ S₀ → frameKey F ∈ poolKeysOf S₀)
    (entry : sqrtPrice F.start.state.world (frameKey F) ≠ 0) :
    ViewSane (poolView (nodeWorldN n₀) (frameKey F)) := by
  obtain ⟨S₀, G₀, prior, keep, rel, -⟩ := h prev₀ n₀ start before
  have listed := hashed S₀ prior
  obtain ⟨hk, hp⟩ := mem_poolKeysOf_iff.mp listed
  exact viewSane_of_relOn hk hp rel (by rw [poolView_sqrtPrice]; exact keep.price listed entry)

/-- **The pool's stored words are sane at an earlier segment start with a nonzero price.** If the
frame's key is hashed on the spine before the later segment start `n` and its pool's stored price at
`n₀` is nonzero, the pool's stored view at `n₀` is sane. Unlike `PriorStartsRelated.viewSane`, the
key need not be hashed before `n₀`: at the frame's entry the nonzero price itself lists the key. -/
theorem PriorStartsRelated.viewSane_of_price {F n n₀ : Frame.Run.Node} {prev₀ : Option Frame.Run.Node}
    (h : PriorStartsRelated F n) (start : SegStartDone F prev₀ n₀) (before : n ∈ Frame.Run.spine n₀.run)
    (hashedN : ∀ T, PriorFrameHashes F n T → frameKey F ∈ poolKeysOf T)
    (price : sqrtPrice (nodeWorldN n₀) (frameKey F) ≠ 0) :
    ViewSane (poolView (nodeWorldN n₀) (frameKey F)) := by
  obtain ⟨S₀, G₀, -, -, rel, listedOf⟩ := h prev₀ n₀ start before
  obtain ⟨hk, hp⟩ := mem_poolKeysOf_iff.mp (listedOf hashedN price)
  exact viewSane_of_relOn hk hp rel (by rw [poolView_sqrtPrice]; exact price)

/-- The hashes of the spine from the frame's entry through a call `c` are hashed before the node `c`
resumes at. -/
theorem segPreN_prior {F c u : Frame.Run.Node} (hc : c ∈ Frame.Run.spine F.run) (hcu : c.parentNext = some u) :
    ∀ S, PriorFrameHashes F u S → ∀ x ∈ segPreN F c, x ∈ S := by
  intro S prior x hx
  obtain ⟨Q, hQ⟩ := Blanc.Lift.Keys.spine_split_of_mem hc
  rw [Blanc.Lift.spine_of_parentNext_some hcu] at hQ
  have hP : Frame.Run.spine F.run = (Q ++ [c]) ++ Frame.Run.spine u.run := by
    rw [hQ, List.append_assoc, List.singleton_append]
  refine prior _ hP x ?_
  have hnodes : segNodes F c = Q ++ [c] := by
    unfold segNodes
    rw [Blanc.Lift.spine_of_parentNext_some hcu, hP, List.length_append, List.length_cons,
      List.length_append, List.length_singleton]
    rw [show Q.length + 1 + (Frame.Run.spine u.run).length - ((Frame.Run.spine u.run).length + 1) + 1 =
      (Q ++ [c]).length by rw [List.length_append, List.length_singleton]; omega]
    exact List.take_left
  unfold segPreN at hx
  rwa [hnodes] at hx

/-- **The pool's stored words are sane at the update node** of a frame whose before-callback `c`
ran code, when the frame's key's id and base preimages are hashed from the entry through `c` and
its pool was initialised at the frame's entry: the update node is the segment start resumed from
`c`. -/
theorem PriorStartsRelated.at_update {F n c u : Frame.Run.Node} {sel : Nat}
    (h : PriorStartsRelated F n) (hc : beforeCall F sel = some c) (ran : IsRanCall c = true)
    (hu : updateNode F sel = some u) (before : n ∈ Frame.Run.spine u.run)
    (hk : (frameKey F).idPre ∈ segPreN F c) (hp : poolPre (frameKey F) ∈ segPreN F c)
    (entry : sqrtPrice F.start.state.world (frameKey F) ≠ 0) :
    ViewSane (poolView (nodeWorldN u) (frameKey F)) := by
  have hcu : c.parentNext = some u := by
    unfold updateNode at hu
    rw [hc] at hu
    exact hu
  have hmem := Blanc.Lift.UniswapV4.PoolManager.beforeCall_mem hc
  refine h.viewSane (Or.inr (Or.inl ⟨c, rfl, hmem, ran, hcu⟩)) before (fun S₀ prior => ?_) entry
  exact mem_poolKeysOf_iff.mpr ⟨segPreN_prior hmem hcu S₀ prior _ hk, segPreN_prior hmem hcu S₀ prior _ hp⟩

end Blanc.V4.Proof
