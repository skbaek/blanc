import Blanc.Uniswap.V4.Proof.SolvencyUndo
import Blanc.Chain.RecipientsFacts
import Blanc.Chain.AddrWords

/-!
# Owed (creator, address words): the undo step's creator premise, and the settlement's word reads

Goal `blanc-uniswap-line-v1`, unit G1 (episode mac-uni-gen-g1-20261128).

**The creator premise.** `CreatorCoded accts` (`Proof/SolvencyUndo.lean`) asks that a creator among
`accts`, at a kept call site, **hold code**. For any creator that is false
(`CreatorCodedAllStatement`, stated, not proved): a contract whose constructor deploys another
contract (a factory's constructor running `CREATE`) creates from an account that holds no code yet —
its code is deposited only when its own initcode returns — and whose nonce is 1 (its creation's
set-up). What holds for every creator in a history is the weaker *protected* form
(`CreatorProtectedStatement`: code or a nonzero nonce), from the history invariant
`Blanc.Chain.HistorySpawnerProtectedStatement`. And what `CreatorCoded` is used for holds with no
premise at all: `UndoAccountsAllStatement` is `undo_accounts`' conclusion for **every** account
(H7 with the creation guard, `Blanc.Chain.UndoWorldAllStatement`), so `stepUndoChild_*` can drop
`hcc`.

**The address words** (for the transient-drop transport at the first settlement sub-step): the
two-word preimage `addrWord a ++ addrWord c` reads back `a` and `c` through `wordAt` and `wordAddr`
(`Blanc/Chain/AddrWords.lean` states them on `wordAt`'s unfolding; here through `wordAt` itself).
Part E's helpers in `Proof/OwedEncoding.lean` cannot be imported here: that module's line
(`Proof/FeeAccrual.lean`) and the solvency line (`Proof/SolvencyInterface.lean`) both declare
`ManagerEntryNotCallStatement`, so no module imports both; the shared `AddrWords` serves both lines.
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.V4

/-! ## Statements -/

/-- **Creators among `accts` are protected**: at a kept call site whose spawn is a creation by one
of `accts`, that account holds code or a nonzero nonce. -/
def CreatorProtected (accts : Address → Prop) : Prop :=
  ∀ (hist : History) (j : hist.Place) (v : Frame.Run.Visit) (sp : Spawn), (hist.pt j).kept = true →
    (hist.pt j).visit = some v → spawnOf v = some sp → sp.child.message.kind = .create →
    accts v.node.start.context.recipient →
    (hist.world j).state.Protected v.node.start.context.recipient

/-- **Every creator in a history is protected.** -/
def CreatorProtectedStatement : Prop := CreatorProtected fun _ => True

/-- `CreatorCoded` for every creator. **False** (a factory constructor; see the module note); stated
for the record, not proved. -/
def CreatorCodedAllStatement : Prop := CreatorCoded fun _ => True

/-- **The accounts an undoing keeps, all of them**: `undo_accounts`' conclusion for every account,
with no creator premise. -/
def UndoAccountsAllStatement : Prop :=
  ∀ (hist : History) (a b : hist.Place) (w : Frame.Run.Visit) (f : Frame) (cr : Frame.Running)
    (raw : Except Fault Frame.Exit) (pc : Nat) (st : Frame.State), (hist.pt a).visit = some w →
    w.node.head = .callRan f cr raw pc st → Frame.settlementCommits f raw = false →
    (hist.pt a).kept = true → hist.world a = w.node.start.state.world → hist.world b = st.world →
    (hist.world b).transientStorage = (hist.world a).transientStorage ∧
      ∀ x, ((hist.world b).state.get x).storage = ((hist.world a).state.get x).storage ∧
        ((hist.world b).state.get x).balance = ((hist.world a).state.get x).balance

/-- **An address word reads back**, through `wordAt` and `wordAddr`. -/
def WordAtAddrWordStatement : Prop := ∀ a : Address, wordAddr (wordAt (addrWord a) 0) = a

/-- **The first word of a string that starts with an address word**, through `wordAt`. -/
def WordAtAddrWord0Statement : Prop :=
  ∀ (a : Address) (rest : Bytes), wordAddr (wordAt (addrWord a ++ rest) 0) = a

/-- **The second word of two address words**, through `wordAt` (the settlement's synced
currency). -/
def WordAtAddrWord1Statement : Prop :=
  ∀ a c : Address, wordAddr (wordAt (addrWord a ++ addrWord c) 1) = c

end Blanc.V4.Proof

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.V4

/-! ## Proofs: the address words -/

theorem wordAt_addrWord : WordAtAddrWordStatement := fun a => by
  have h := wordAddr_word0 a []
  rw [List.append_nil] at h
  exact h

theorem wordAt_addrWord0 : WordAtAddrWord0Statement := fun a rest => wordAddr_word0 a rest

theorem wordAt_addrWord1 : WordAtAddrWord1Statement := fun a c => wordAddr_word1 a c

end Blanc.V4.Proof

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.V4

/-! ## Proofs: the accounts an undoing keeps -/

/-- **`undo_accounts` for every account**, with no creator premise (H7 with the guard). -/
theorem undo_accounts_all : UndoAccountsAllStatement := by
  intro hist a b w f cr raw pc st _ hhead hcom _ hwa hwb
  obtain ⟨h1, h2⟩ := undo_world_all w.node f cr raw pc st hhead hcom
  rw [hwa, hwb]
  exact ⟨h1, h2⟩

end Blanc.V4.Proof

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.V4

/-! ## Proofs: every creator in a history is protected -/

theorem creator_protected : CreatorProtectedStatement := by
  intro hist j v sp _ hv hsp _ _
  exact history_spawner_protected hist j v sp hv hsp

end Blanc.V4.Proof
