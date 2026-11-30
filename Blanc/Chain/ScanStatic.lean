import Blanc.Chain.TokenPremise

/-!
# A static invocation open on the token scan keeps all storage (statement)

Contract-neutral. While an entry whose child is static is open on the token scan's stack, a
transition that is not an undoing keeps every account's persistent storage: the frames inside the
invocation are static (`closed_of_static`), the only value move into a static child is a
self-transfer at a protected recipient (`static_value_self`, `history_static_ok`), the spawning
step keeps storage, and a successful static child's world keeps its entered storage
(`history_static_storage`, `Blanc/Chain/StaticSubtree.lean`); its failure is an undoing. The
statement ranges over every history; its proof is owed.
-/

namespace Blanc.Chain

open Jaune

/-- **A static invocation keeps all storage.** -/
def ScanStaticKeepsStatement : Prop :=
  ∀ (m tok : Address) (bal : World → Nat) (start : Nat) (hist : History) (j : hist.Place)
    (pt : Point) (e : Open), hist.points[j.val + 1]? = some pt → pt.restored = false →
    e ∈ (scanAt m tok bal start hist.points j.val).stack → e.sp.child.message.context.isStatic = true →
    ∀ a, (pt.world.state.get a).storage = ((hist.pt j).world.state.get a).storage

end Blanc.Chain
