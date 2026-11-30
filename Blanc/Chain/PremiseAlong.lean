import Blanc.Chain.TokenPremise
import Blanc.Chain.HashPremise

/-!
# The token and hash premises along a list of points

`Token.HonestOn` and `SlotsApart` speak of a stretch of a history, from a place `p` to a place
`q`. A statement about one execution that starts at a place and goes on into a call that is not
yet part of any history (a withdrawal's run, a transaction's run) needs the same premises over a
list of points: the history's points up to the place, followed by the points of the run. This
module states them over any list of points, from an index on to its end
(`Token.HonestAlong`, `spanPreAlong`, `SlotsApartAlong`), and shows that on the history's own
points up to `q` they are exactly the stretch forms (`Token.honestOn_iff_honestAlong`,
`slotsApart_iff_slotsApartAlong`).

Moved from the Uniswap v4 withdrawal draft (goal `blanc-uniswap-line-v1`, F5), where they were
`Lp.HonestAlong`, `Lp.spanPreAlong` and `Lp.SlotsApartAlong`. They are kept out of
`TokenPremise.lean` and `HashPremise.lean` so that those two modules, which several hundred modules
import, are not rebuilt for an addition.
-/

namespace Blanc.Chain

open Jaune

/-! ### The token premise -/

/-- **The token premise for holder `m` along a list of points**, from index `p` to its end: the
premise of `Token.HonestOn`, at every point after `p`. -/
def Token.HonestAlong (m : Address) (c : Token) (pts : List Point) (p : Nat) : Prop :=
  ∀ (j : Nat) (h : j < pts.length), p < j →
    HonestArrival m c p (scanBefore m c.addr (fun w => c.balance w m) p pts j) pts[j]

/-- The scan before position `j` reads only the points before `j`. -/
theorem scanBefore_take {m tok : Address} {bal : World → Nat} {start : Nat} {pts : List Point}
    {n j : Nat} (h : j ≤ n) :
    scanBefore m tok bal start (pts.take n) j = scanBefore m tok bal start pts j := by
  unfold scanBefore
  rw [List.take_take, Nat.min_eq_left h]

/-- **Agreement with F4's form**: on the history's points up to `q`, the token premise along them
from `p` is the token premise from `p` to `q`. -/
theorem Token.honestOn_iff_honestAlong {m : Address} {c : Token} {hist : History} {p q : hist.Place} :
    Token.HonestOn m c hist p q ↔ Token.HonestAlong m c (hist.points.take (q.val + 1)) p.val := by
  have hlen : (hist.points.take (q.val + 1)).length = q.val + 1 := by
    rw [List.length_take]
    exact Nat.min_eq_left q.isLt
  constructor
  · intro H j hj hpj
    have hjq : j ≤ q.val := by omega
    have hH := H ⟨j, by omega⟩ hpj hjq
    rw [scanBefore_take (by omega), List.getElem_take]
    exact hH
  · intro H j hpj hjq
    have hH := H j.val (by rw [hlen]; exact Nat.lt_succ_of_le hjq) hpj
    rw [scanBefore_take (Nat.le_succ_of_le hjq), List.getElem_take] at hH
    exact hH

/-! ### The hash premise -/

/-- The preimages the frames running as `m` hash at the points from index `p` on. -/
def spanPreAlong (m : Address) (pts : List Point) (p : Nat) : List Bytes :=
  ((pts.zipIdx).filter fun (_, j) => p ≤ j).filterMap fun (pt, _) =>
    match pt.visit with
    | some v => if RunsAs m v.node.start.context = true then hashedAt? v else none
    | none => none

/-- **The hash premise for the contract at `m` along a list of points**, from index `p` on: the
premise of `SlotsApart`, over `spanPreAlong`. -/
def SlotsApartAlong (m : Address) (consts : List Bytes) (fixed : Nat) (pts : List Point) (p : Nat)
    (listed : List Bytes) : Prop :=
  let P := spanPreAlong m pts p ++ listed ++ consts
  (∀ x ∈ P, ∀ y ∈ P, ∀ i ∈ slotOffsets, ∀ j ∈ slotOffsets, hashSlot x i = hashSlot y j → x = y ∧ i = j) ∧
    ∀ x ∈ P, ∀ i ∈ slotOffsets, ∀ n < fixed, hashSlot x i ≠ n

/-- On the history's points up to `q`, the preimages hashed from `p` on are those of `spanPre`
from `p` to `q`. -/
theorem mem_spanPreAlong_take {m : Address} {hist : History} {p q : hist.Place} {x : Bytes} :
    x ∈ spanPreAlong m (hist.points.take (q.val + 1)) p.val ↔ x ∈ spanPre m hist p q := by
  unfold spanPreAlong spanPre
  simp only [List.mem_filterMap, List.mem_filter, List.mem_zipIdx_iff_getElem?, List.getElem?_take,
    Prod.exists, decide_eq_true_eq]
  constructor
  · rintro ⟨pt, j, ⟨hj, hp⟩, hx⟩
    split at hj
    · exact ⟨pt, j, ⟨hj, hp, by omega⟩, hx⟩
    · cases hj
  · rintro ⟨pt, j, ⟨hj, hp, hjq⟩, hx⟩
    have hlt : j < q.val + 1 := by omega
    refine ⟨pt, j, ⟨?_, hp⟩, hx⟩
    split
    · exact hj
    · contradiction

/-- **Agreement with F4's form**: on the history's points up to `q`, the hash premise along them
from `p` is the hash premise from `p` to `q`. -/
theorem slotsApart_iff_slotsApartAlong {m : Address} {consts : List Bytes} {fixed : Nat}
    {hist : History} {p q : hist.Place} {listed : List Bytes} :
    SlotsApart m consts fixed hist p q listed ↔
      SlotsApartAlong m consts fixed (hist.points.take (q.val + 1)) p.val listed := by
  have hP : ∀ x, x ∈ spanPre m hist p q ++ listed ++ consts ↔
      x ∈ spanPreAlong m (hist.points.take (q.val + 1)) p.val ++ listed ++ consts := by
    intro x
    simp only [List.mem_append, mem_spanPreAlong_take]
  unfold SlotsApart SlotsApartAlong
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun x hx y hy i hi j hj he => h1 x ((hP x).2 hx) y ((hP y).2 hy) i hi j hj he,
      fun x hx i hi n hn => h2 x ((hP x).2 hx) i hi n hn⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun x hx y hy i hi j hj he => h1 x ((hP x).1 hx) y ((hP y).1 hy) i hi j hj he,
      fun x hx i hi n hn => h2 x ((hP x).1 hx) i hi n hn⟩

end Blanc.Chain
