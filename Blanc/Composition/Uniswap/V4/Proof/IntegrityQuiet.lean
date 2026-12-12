import Blanc.Composition.Uniswap.V4.Proof.IntegrityInterface

/-!
# Quiet entries of the position manager: no lock write, no liquidity action

Goal `blanc-uniswap-line-v1`, WP5 (request isolation), part (b). Every entry of the position
manager but the two request shells (`modifyLiquidities`, `modifyLiquiditiesWithoutUnlock`) and
`unlockCallback` writes no transient word on its own spine and sends the manager neither
`modifyLiquidity` nor `unlock`. Each row of the frame rules proves this for its entries
(`*_quiet`) from the same site facts its frame rules use; `IsolationQuietRows` assembles them.

* `NoTStore F`: no step of the frame's own spine is a `TSTORE`.
* `SendsNoLiquidityAction F`: no call of the frame's own spine sends the manager `modifyLiquidity`
  or `unlock`.
* `PosmQuietOn S`: both, for every frame of the position manager whose entry selector satisfies
  `S`, whatever its exit.
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.V4 Blanc.V4.Headline

/-- **No step of the frame's own spine writes a transient word.** -/
def NoTStore (F : Frame.Run.Node) : Prop :=
  ∀ w ∈ Frame.Run.spine F.run, w.start.context.code.getOp w.start.pc ≠ some (.next (.plain .tstore))

/-- **No call of the frame's own spine sends the manager `modifyLiquidity` or `unlock`.** -/
def SendsNoLiquidityAction (F : Frame.Run.Node) : Prop :=
  ∀ c s, c ∈ Frame.Run.spine F.run → nodeSpawn c = some s →
    s.child.message.context.recipient = manager →
      calldataSelector s.child.message.context.calldata ≠ selModifyLiquidity ∧
      calldataSelector s.child.message.context.calldata ≠ selUnlockSent

/-- **A quiet frame of the position manager**: if `F` is a frame of the position manager, it
writes no transient word and sends no liquidity action. -/
def QuietAt (F : Frame.Run.Node) : Prop := PosmFrame F → NoTStore F ∧ SendsNoLiquidityAction F

/-- **The entries whose selector satisfies `S` are quiet**, in every frame whatever its exit. -/
def PosmQuietOn (S : Nat → Prop) : Prop := ∀ F : Frame.Run.Node, S (entrySelector F) → QuietAt F

/-- **No store of the frame's own spine is to `nextTokenId`** (`Posm.nextTokenIdSlot`, slot 8). -/
def SparesNextId (F : Frame.Run.Node) : Prop := ∀ w, ¬ StoreTo F w Posm.nextTokenIdSlot

/-- **The entries whose selector satisfies `S` store nothing to `nextTokenId`**, in every frame of
the position manager whatever its exit, under the hash premise for the frame's own preimages. -/
def PosmSparesNextIdOn (S : Nat → Prop) : Prop :=
  ∀ F : Frame.Run.Node, S (entrySelector F) → PosmFrame F → PosmPreApart (ownHashes F) →
    SparesNextId F

/-- A frame with no `SSTORE` on its spine stores nothing to `nextTokenId`. -/
theorem sparesNextId_of_noSStore {F : Frame.Run.Node}
    (none : ∀ w ∈ Frame.Run.spine F.run,
      w.start.context.code.getOp w.start.pc ≠ some (.next (.plain .sstore))) : SparesNextId F :=
  fun w store => none w store.1 store.2.1.1

/-- **No store of the frame's own spine moves position `t`'s record above its flag byte or the
key filed under `ref`'s id prefix**: a store to `t`'s record word leaves the bits above the low byte
(the subscriber flag) as in the word in place, and no store reaches the three words of the key
filed under the id prefix `ref`'s record holds. -/
def SparesRecord (F : Frame.Run.Node) (ref : World) (t : U256) : Prop :=
  (∀ w, StoreTo F w (tokenSlot t Posm.infoBase) →
    storedWord w / 2 ^ 8 = sload Posm.addr (nodeWorldN w) (tokenSlot t Posm.infoBase) / 2 ^ 8) ∧
  ∀ w, ∀ j < 3, ¬ StoreTo F w (filedSlot ref t j)

/-- **The entries whose selector satisfies `S` spare position `t`'s record** (`SparesRecord`), in
every frame of the position manager whatever its exit, under the hash premise for the frame's own
preimages and the words of `t` as `ref` names them. -/
def PosmSparesRecordOn (S : Nat → Prop) : Prop :=
  ∀ F : Frame.Run.Node, S (entrySelector F) → PosmFrame F → ∀ (ref : World) (t : U256) (a : Address),
    PosmPreApart (ownHashes F ++ watchedPre ref t a) → SparesRecord F ref t

/-- A frame with no `SSTORE` on its spine spares every record. -/
theorem sparesRecord_of_noSStore {F : Frame.Run.Node}
    (none : ∀ w ∈ Frame.Run.spine F.run,
      w.start.context.code.getOp w.start.pc ≠ some (.next (.plain .sstore))) (ref : World)
    (t : U256) : SparesRecord F ref t :=
  ⟨fun w store => (none w store.1 store.2.1.1).elim, fun w _ _ store => none w store.1 store.2.1.1⟩

/-- The hash premise of a list gives it of its first part. -/
theorem PosmPreApart.left_part {P Q : List Bytes} (apart : PosmPreApart (P ++ Q)) : PosmPreApart P :=
  ⟨fun x hx y hy => apart.1 x (List.mem_append_left _ hx) y (List.mem_append_left _ hy),
    fun x hx => apart.2 x (List.mem_append_left _ hx)⟩

/-- A frame with no message instruction on its spine sends nothing. -/
theorem sendsNoLiquidityAction_of_noSpawn {F : Frame.Run.Node}
    (noSpawn : ∀ x ∈ Frame.Run.spine F.run, ∀ s, nodeSpawn x ≠ some s) : SendsNoLiquidityAction F :=
  fun c s hc spawn _ => (noSpawn c hc s spawn).elim

/-- A frame whose calls never reach the manager sends no liquidity action. -/
theorem sendsNoLiquidityAction_of_offManager {F : Frame.Run.Node}
    (off : ∀ c s, c ∈ Frame.Run.spine F.run → nodeSpawn c = some s →
      s.child.message.context.recipient ≠ manager) : SendsNoLiquidityAction F :=
  fun c s hc spawn toManager => (off c s hc spawn toManager).elim

end Blanc.V4.Proof
