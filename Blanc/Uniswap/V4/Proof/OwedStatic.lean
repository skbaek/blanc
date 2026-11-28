import Blanc.Uniswap.V4.Proof.Interface
import Blanc.Chain.StaticCallFacts
import Blanc.Chain.StaticSubtree
import Blanc.Chain.TokenPremise

/-!
# Owed (Jaune J2): a static call keeps what a token's reader reads

Goal `blanc-uniswap-line-v1`, episode mac-uni-owed-a-20261128. History part D lists
`StaticBalanceKeptStatement` among its owed facts (`OwedFacts`,
`Blanc/Uniswap/V4/Proof/SolvencyStatements.lean` on `claude/blanc-uniswap-line-v1-hist` at
`ee508763`). That module is not on this branch, so its statement is copied here verbatim, in the
namespace `Blanc.V4.Proof.Owed` (so the two do not clash when the branches meet; the bodies are
identical, so either name proves the other by `id`).

**Verdicts.**

* `allStaticProtectedKept` (proved, unconditionally): every frame satisfies the interface's
  antecedent `AllStaticProtectedKept`. This discharges the third conjunct of part E's owed
  `ManagerFramesStatement` and the `AllStaticProtectedKept` antecedent wherever it appears.
* `StaticBalanceKeptStatement` as written: **proved** for histories (`Owed.static_balance_kept`,
  episode mac-uni-owed-b-20261128), from the history invariant and the static-subtree walk of
  `Blanc/Chain/StaticSubtree.lean` (`history_static_storage`). The rest of this item records why
  it needed them (episode mac-uni-owed-a): it asks every account in `c.reads`,
  protected or not, to keep its storage. Jaune's balance writers erase an account that becomes
  empty (EIP-161), storage included, and inside a static subtree one balance write remains: a
  `CALLCODE` with value, a self-transfer at its frame's recipient. If that recipient is
  unprotected (nonce 0, no code) and the value is its whole balance, the debit erases it and
  its storage (part A's finding 2). The statement is believed true of histories, since such a
  frame is not reachable (a frame that runs an instruction runs at an account with code or a
  delegation designator, at a creation's nonce-1 address, or at its caller's recipient), but
  that is a **history-wide invariant** ("every static visit whose frame runs code has a protected
  recipient", `history_static_ok`) together with a static-subtree walk (the only value-moving
  spawn into a static child is a `CALLCODE` from its frame's recipient to itself,
  `static_value_self`).
* `StaticBalanceKeptProtectedStatement` (proved): the corrected form, for the accounts in
  `c.reads` that are protected in the child's entered world. Every account holding contract
  code is protected, so a token whose balances live in contract storage (its own, or a proxy's)
  is covered whenever its reads hold code at the call.
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.V4

/-- **The interface's static-call antecedent holds of every frame** (from J2's proved form,
`static_run_keeps`, carried across each call's entry and settlement). -/
theorem allStaticProtectedKept (F : Frame.Run.Node) : AllStaticProtectedKept F := by
  intro c hc hst out gas sg w' sub trail hres
  exact call_static_keeps hc hst hres

namespace Owed

/-- **Part D's owed fact, verbatim** (`Blanc.V4.Proof.StaticBalanceKeptStatement` on the history
branch): a static child that succeeds, inside a history, returns a world in which every account the
token reads has the storage of the child's entered world. Proved below (`static_balance_kept`). -/
def StaticBalanceKeptStatement : Prop :=
  ∀ (hist : History) (c : Token) (j : hist.Place) (v : Frame.Run.Visit) (sp : Spawn),
    (hist.pt j).visit = some v → spawnOf v = some sp → sp.child.message.context.isStatic = true →
    ∀ out gas sg w' sub trail, sp.result = .ok (.success out gas sg w' sub trail) →
      ∀ a ∈ c.reads, ∀ k, (w'.state.get a).storage.get k = (sp.child.enteredWorld.state.get a).storage.get k

/-- **The corrected form**: as `StaticBalanceKeptStatement`, for the read accounts protected
(nonzero nonce or nonempty code) in the child's entered world. -/
def StaticBalanceKeptProtectedStatement : Prop :=
  ∀ (hist : History) (c : Token) (j : hist.Place) (v : Frame.Run.Visit) (sp : Spawn),
    (hist.pt j).visit = some v → spawnOf v = some sp → sp.child.message.context.isStatic = true →
    ∀ out gas sg w' sub trail, sp.result = .ok (.success out gas sg w' sub trail) →
      ∀ a ∈ c.reads, sp.child.enteredWorld.state.Protected a →
        ∀ k, (w'.state.get a).storage.get k = (sp.child.enteredWorld.state.get a).storage.get k

/-- **The corrected form holds** (of any visit's spawn; the history is not used). -/
theorem static_balance_kept_protected : StaticBalanceKeptProtectedStatement := by
  intro _ _ _ v sp _ hsp hst out gas sg w' sub trail hres a _ hp k
  rw [((spawnOf_static_keeps hsp hst hres).2 a hp).1]

/-- **The statement as written, from the reads being protected**: when every account a token reads
is protected at the call, the corrected form gives part D's statement. -/
theorem static_balance_kept_of_protected
    (hprot : ∀ (hist : History) (c : Token) (j : hist.Place) (v : Frame.Run.Visit) (sp : Spawn),
      (hist.pt j).visit = some v → spawnOf v = some sp → ∀ a ∈ c.reads, sp.child.enteredWorld.state.Protected a) :
    StaticBalanceKeptStatement := by
  intro hist c j v sp hv hsp hst out gas sg w' sub trail hres a ha k
  exact static_balance_kept_protected hist c j v sp hv hsp hst out gas sg w' sub trail hres a ha
    (hprot hist c j v sp hv hsp a ha) k

/-- **Part D's owed fact, proved for histories** (J2's strong form, `history_static_storage`). -/
theorem static_balance_kept : StaticBalanceKeptStatement := by
  intro hist _ j v sp hv hsp hst out gas sg w' sub trail hres a _ k
  rw [(history_static_storage hist j v sp hv hsp hst out gas sg w' sub trail hres).2 a]

end Owed

end Blanc.V4.Proof
