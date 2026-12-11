import Blanc.Uniswap.V4.Proof.MintCarryWalks
import Blanc.Uniswap.V4.Proof.MintCarryReduction

/-!
# Route Y: the mint invariant over an action frame

Goal `blanc-uniswap-line-v1`, brief `v4-mac-mintcarry10-20261212` (master decision (a), route Y).
Inside a kept request shell the action frame (the callback frame, or the frame of
`modifyLiquiditiesWithoutUnlock`) is carried by direct induction over its spine with

  `J i := MintInv (world at i) ∨ InWindow A t p i`,

where `InWindow A t p i` says the first state-changing call at or after index `i` is the burn's
call to the manager naming `p` (`BurnCallAt`). The window opens at the burn's record clear
(`BurnStoreOrder`), carries over every step before its call (`InWindow.succ`,
`InWindow.of_noSpawn`), and closes where the call returns (`InWindow.close`): the call removes all
of `p`'s liquidity (`BurnRemovesAll`), so the invariant holds there for want of liquidity.
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Headline

/-- **The burn window at index `i`** of frame `A`'s spine: the first state-changing call at or
after `i` is the burn's call naming `p` (`BurnCallAt`), with only static calls before it. -/
def InWindow (A : Frame.Run.Node) (t : U256) (p : Pos) (i : Nat) : Prop :=
  ∃ k, i ≤ k ∧ StaticFromTo A i k ∧ BurnCallAt A t p k

/-- **The window carries over a step that changes no state by a call**: a step at index `i` that
makes no call, or a static one, is not the window's call, so the window is open after it. -/
theorem InWindow.succ {A : Frame.Run.Node} {t : U256} {p : Pos} {i : Nat} {x : Frame.Run.Node}
    (h : InWindow A t p i) (at_ : (Frame.Run.spine A.run)[i]? = some x)
    (quiet : ∀ s, nodeSpawn x = some s → s.child.message.context.isStatic = true) :
    InWindow A t p (i + 1) := by
  obtain ⟨k, le, static, y, s, atK, spawn, atEntry, nonStatic, rest⟩ := h
  have ne : i ≠ k := by
    rintro rfl
    obtain rfl := Option.some.inj (at_.symm.trans atK)
    rw [quiet s spawn] at nonStatic
    exact Bool.noConfusion nonStatic
  exact ⟨k, by omega, fun m lo hi => static m (by omega) hi, y, s, atK, spawn, atEntry, nonStatic, rest⟩

/-- **The window carries over a stretch with no call**: open at `i'`, with no call at the indices
`i'` to `i`, it is open after `i`. -/
theorem InWindow.of_noSpawn {A : Frame.Run.Node} {t : U256} {p : Pos} {i' i : Nat}
    (h : InWindow A t p i') (le : i' ≤ i) (none : NoSpawnFromTo A i' (i + 1)) :
    InWindow A t p (i + 1) := by
  obtain ⟨k, lek, static, y, s, atK, spawn, rest⟩ := h
  have gt : i < k := by
    refine Nat.lt_of_not_le fun hk => ?_
    have e := (none k lek (by omega) y atK).symm.trans spawn
    exact nomatch e
  exact ⟨k, gt, fun m lo hi => static m (by omega) hi, y, s, atK, spawn, rest⟩

/-- **A call of a frame of the position manager is sent by the position manager**, when it goes to
the manager (a `DELEGATECALL` keeps the frame's own account as recipient, which is not the
manager). -/
theorem posm_spawn_caller {F x : Frame.Run.Node} {s : Spawn}
    (frame : PosmFrame F) (hx : x ∈ Frame.Run.spine F.run) (spawn : nodeSpawn x = some s)
    (target : s.child.message.context.recipient = manager) :
    s.child.message.context.caller = Posm.addr := by
  have ctx := spine_context F.run x hx
  have recipient : F.start.context.recipient = Posm.addr := beq_iff_eq.mp frame.runsAs
  obtain ⟨_, _, step⟩ := Blanc.Lift.nodeSpawn_step spawn
  obtain ⟨_, _, route⟩ := step_spawn_callerRoute step (by rw [ctx]; exact frame.noStateGas)
  rcases route with caller | ⟨_, _, delegate⟩
  · exact caller.trans ((congrArg CallContext.recipient ctx).trans recipient)
  · exact (CarryFrm.manager_ne_posm (target.symm.trans
      (delegate.trans ((congrArg CallContext.recipient ctx).trans recipient)))).elim

/-- **The burn's call removes all of `p`'s liquidity**, in the consumer form of an action frame
`A`: every kept call listed in what `A` did, sent by the position manager to the manager's
`modifyLiquidity` with salt `t` while `t` is unowned, leaves the position it names empty.
`BurnRemovesAll` gives it for an action frame inside a kept request shell. -/
def BurnRemovesIn (A : Frame.Run.Node) (t : U256) : Prop :=
  ∀ (m : Call) (mInside : List Item) (mAfter : World), Item.call m mInside mAfter ∈ everywhere (did A.run) →
    succeeded m.result = true → m.message.context.recipient = manager →
    m.message.context.caller = Posm.addr →
    calldataSelector m.message.context.calldata = selModifyLiquidity →
    calldataWord m.message.context.calldata 8 = t.toNat → Lp.owner m.start t = 0 →
      positionLiquidity mAfter (positionNamed m) = 0

/-- **At a call that ran code, the window either carries over the call or closes there**: a static
call is not the window's call, so the window is open after it; the window's call removes all of
`p`'s liquidity (`BurnRemovesIn`), so where it returns the invariant holds for want of
liquidity. -/
theorem InWindow.ran {hist : History} {A : Frame.Run.Node} {t : U256} {p : Pos} {i : Nat}
    (h : InWindow A t p i) (frame : PosmFrame A) (c : RanAt A i)
    (posmCoded : ((nodeWorldN c.node).state.get Posm.addr).code.size ≠ 0)
    (removes : BurnRemovesIn A t) :
    InWindow A t p (i + 1) ∨ MintInv hist t p c.state.world := by
  obtain ⟨k, le, static, y, s, atK, spawn, atEntry, nonStatic, recipient, sel, salt, names, kept,
    unowned⟩ := h
  rcases Nat.lt_or_eq_of_le le with lt | rfl
  · exact .inl ⟨k, lt, fun m lo hi => static m (by omega) hi, y, s, atK, spawn, atEntry, nonStatic,
      recipient, sel, salt, names, kept, unowned⟩
  · right
    obtain rfl := Option.some.inj (c.onSpine.symm.trans atK)
    obtain rfl := Option.some.inj (c.nodeSpawn.symm.trans spawn)
    have caller := posm_spawn_caller frame c.node_mem c.nodeSpawn recipient
    have ownerStart : Lp.owner c.made.start t = 0 := by
      have words := (callRan_entry_words (n := c.node) rfl posmCoded).1
      change wordAddr (sload Posm.addr c.cr.state.world _) = 0
      rw [words]
      exact unowned
    have empty := removes c.made _ c.state.world c.item_mem kept recipient caller sel salt ownerStart
    rw [names c.made rfl] at empty
    intro nonzero
    exact absurd empty nonzero

/-- **A call that finished at entry is not the window's call** (that call runs the manager's code),
so the window is open after it. -/
theorem InWindow.done {A : Frame.Run.Node} {t : U256} {p : Pos} {i : Nat} (h : InWindow A t p i)
    (c : DoneAt A i) : InWindow A t p (i + 1) := by
  obtain ⟨k, le, static, y, s, atK, spawn, atEntry, rest⟩ := h
  have ne : i ≠ k := by
    rintro rfl
    obtain rfl := Option.some.inj (c.onSpine.symm.trans atK)
    obtain rfl := Option.some.inj spawn
    exact Bool.noConfusion atEntry
  exact ⟨k, by omega, fun m lo hi => static m (by omega) hi, y, s, atK, spawn, atEntry, rest⟩

/-- **The frame's last instruction is not in a window**: it makes no call, and no node follows it. -/
theorem InWindow.not_halt {A : Frame.Run.Node} {t : U256} {p : Pos} {i : Nat} (h : InWindow A t p i)
    (c : HaltAt A i) : False := by
  obtain ⟨k, le, -, y, s, atK, spawn, -⟩ := h
  have len := spine_drop_length A.run c.onSpine
  rw [Blanc.Lift.spine_of_parentNext_none (nd := ⟨c.r, c.out, .halt c.stepped⟩) rfl,
    List.length_singleton] at len
  rcases Nat.lt_or_eq_of_le le with lt | rfl
  · have := (List.getElem?_eq_some_iff.mp atK).1
    omega
  · obtain rfl := Option.some.inj (c.onSpine.symm.trans atK)
    exact nomatch (show (none : Option Spawn) = some s from spawn)

/-- **The route-Y invariant up to index `i`** of frame `A`'s spine: at every node up to `i`, the
mint invariant holds or the burn window is open. -/
def ActUpTo (hist : History) (t : U256) (p : Pos) (A : Frame.Run.Node) (i : Nat) : Prop :=
  ∀ j ≤ i, ∀ n, (Frame.Run.spine A.run)[j]? = some n → MintInv hist t p n.start.state.world ∨ InWindow A t p j

/-- **Route Y's induction over one frame's spine**: entered where the invariant holds, with each
kind of node carrying the route-Y invariant to the next, the invariant holds at the frame's
finished exit. The window's steps are `InWindow.succ`, `InWindow.done`, `InWindow.ran`, and
`InWindow.not_halt`; the plain steps (stores), the calls outside a window, and the halt are the
hypotheses. -/
theorem actionCarry {hist : History} {t : U256} {p : Pos} {A : Frame.Run.Node}
    (start : MintInv hist t p A.start.state.world)
    (next : ∀ {i} (c : NextAt A i), ActUpTo hist t p A i →
      MintInv hist t p c.state.world ∨ InWindow A t p (i + 1))
    (done : ∀ {i} (c : DoneAt A i), ActUpTo hist t p A i →
      MintInv hist t p c.state.world ∨ InWindow A t p (i + 1))
    (ran : ∀ {i} (c : RanAt A i), ActUpTo hist t p A i →
      MintInv hist t p c.state.world ∨ InWindow A t p (i + 1))
    (halt : ∀ {i} (c : HaltAt A i), ActUpTo hist t p A i →
      ∀ e, c.out = .ok e → Frame.rawFinished c.out = true → MintInv hist t p e.state.world) :
    ∀ e, A.exit = .ok e → Frame.rawFinished A.exit = true → MintInv hist t p e.state.world := by
  have gives : ∀ i n, (Frame.Run.spine A.run)[i]? = some n → ActUpTo hist t p A i →
      ∀ m, n.parentNext = some m → MintInv hist t p m.start.state.world ∨ InWindow A t p (i + 1) := by
    intro i n at_ upTo m h
    rcases n with ⟨r, out, run⟩
    cases run with
    | halt stepped | callDoneEnd stepped entered returned | callRanEnd stepped entered child returned =>
      simp only [Frame.Run.Node.parentNext, reduceCtorEq] at h
    | next stepped rest =>
      simp only [Frame.Run.Node.parentNext, Option.some.injEq] at h
      subst h
      exact next ⟨r, _, _, out, stepped, rest, at_⟩ upTo
    | callDone stepped entered returned rest =>
      simp only [Frame.Run.Node.parentNext, Option.some.injEq] at h
      subst h
      exact done ⟨r, _, _, _, _, _, out, stepped, entered, returned, rest, at_⟩ upTo
    | callRan stepped entered child returned rest =>
      simp only [Frame.Run.Node.parentNext, Option.some.injEq] at h
      subst h
      exact ran ⟨r, _, _, _, _, _, _, out, stepped, entered, child, returned, rest, at_⟩ upTo
  have upTo : ∀ i, ActUpTo hist t p A i := by
    intro i
    induction i with
    | zero =>
      intro j hj n at_
      rw [Nat.le_zero.mp hj] at at_ ⊢
      rcases A with ⟨r, out, run⟩
      rw [spine_zero run, Option.some.injEq] at at_
      rw [← at_]
      exact .inl start
    | succ i ih' =>
      intro j hj n at_
      rcases Nat.lt_or_eq_of_le hj with lt | rfl
      · exact ih' j (Nat.lt_succ_iff.mp lt) n at_
      · have before : i < (Frame.Run.spine A.run).length :=
          Nat.lt_of_succ_lt (List.getElem?_eq_some_iff.mp at_).1
        let w := (Frame.Run.spine A.run)[i]
        have atPrior : (Frame.Run.spine A.run)[i]? = some w := List.getElem?_eq_getElem before
        exact gives i w atPrior ih' n (spine_next A.run i w n atPrior at_)
  intro e exited finished
  rcases A with ⟨r, out, run⟩
  obtain ⟨i, r', stepped, at_⟩ := halt_of_finished run finished
  exact halt ⟨r', out, stepped, at_⟩ (upTo i) e exited finished

/-! ## The words over a stretch with no call -/

/-- **What route Y's steps use of the action frame**: a frame of the position manager, with code at
the position manager and at the manager where it starts. -/
structure ActFrame (A : Frame.Run.Node) : Prop where
  frame : PosmFrame A
  posmCoded : (A.start.state.world.state.get Posm.addr).code.size ≠ 0
  managerCoded : (A.start.state.world.state.get manager).code.size ≠ 0

/-- **One step with no call** keeps the manager's storage, and keeps each word of the position
manager unless it stores to it. -/
theorem ActFrame.step_words {A : Frame.Run.Node} (h : ActFrame A) {j : Nat} {x y : Frame.Run.Node}
    (hx : (Frame.Run.spine A.run)[j]? = some x) (hy : (Frame.Run.spine A.run)[j + 1]? = some y)
    (none : nodeSpawn x = none) :
    (∀ k, sload manager (nodeWorldN y) k = sload manager (nodeWorldN x) k) ∧
      ∀ k, k < 2 ^ 256 → sload Posm.addr (nodeWorldN y) k = sload Posm.addr (nodeWorldN x) k ∨ StoreTo A x k := by
  have next := spine_next A.run j x y hx hy
  rcases x with ⟨r, out, run⟩
  cases run with
  | halt | callDoneEnd | callRanEnd => simp only [Frame.Run.Node.parentNext, reduceCtorEq] at next
  | callDone stepped entered returned rest => exact nomatch none
  | callRan stepped entered child returned rest => exact nomatch none
  | next stepped rest =>
    simp only [Frame.Run.Node.parentNext, Option.some.injEq] at next
    subst next
    let c : NextAt A j := ⟨r, _, _, out, stepped, rest, hx⟩
    refine ⟨fun k => h.frame.next_manager h.managerCoded c k, fun k lt => ?_⟩
    rcases h.frame.next_word h.posmCoded c lt with same | ⟨st, -⟩
    · exact .inl same
    · exact .inr st

/-- **A stretch with no call** from index `i'` to index `j` keeps the manager's storage, and each
word of the position manager in `K` that no step of the stretch stores to. -/
theorem ActFrame.stretch {A : Frame.Run.Node} (h : ActFrame A) {i' j : Nat} {g y : Frame.Run.Node}
    (hg : (Frame.Run.spine A.run)[i']? = some g) (hy : (Frame.Run.spine A.run)[j]? = some y)
    (le : i' ≤ j) (none : NoSpawnFromTo A i' j) (K : Nat → Prop)
    (noStore : ∀ m, i' ≤ m → m < j → ∀ x, (Frame.Run.spine A.run)[m]? = some x →
      ∀ k, K k → ¬ StoreTo A x k) :
    (∀ k, sload manager (nodeWorldN y) k = sload manager (nodeWorldN g) k) ∧
      ∀ k, k < 2 ^ 256 → K k → sload Posm.addr (nodeWorldN y) k = sload Posm.addr (nodeWorldN g) k := by
  induction j, le using Nat.le_induction generalizing y with
  | base =>
    obtain rfl := Option.some.inj (hg.symm.trans hy)
    exact ⟨fun _ => rfl, fun _ _ _ => rfl⟩
  | succ j le ih =>
    have lenJ : j < (Frame.Run.spine A.run).length :=
      Nat.lt_of_succ_lt (List.getElem?_eq_some_iff.mp hy).1
    let x := (Frame.Run.spine A.run)[j]
    have hx : (Frame.Run.spine A.run)[j]? = some x := List.getElem?_eq_getElem lenJ
    obtain ⟨mIH, pIH⟩ := ih hx (fun m lo hi => none m lo (by omega))
      (fun m lo hi => noStore m lo (by omega))
    obtain ⟨mStep, pStep⟩ := h.step_words hx hy (none j le (by omega) x hx)
    refine ⟨fun k => (mStep k).trans (mIH k), fun k lt hk => ?_⟩
    rcases pStep k lt with same | st
    · exact same.trans (pIH k lt hk)
    · exact absurd st (noStore j le (by omega) x hx k hk)

/-! ## Slots kept apart in the store step -/

/-- An `SSTORE` node makes no call. -/
theorem nodeSpawn_none_of_sstore {x : Frame.Run.Node} (h : Blanc.Lift.IsSStoreNode x) :
    nodeSpawn x = none := by
  obtain ⟨-, pc, s', head⟩ := h
  rcases x with ⟨r, out, run⟩
  cases run <;> first | rfl | cases head

/-- A store is to one slot. -/
theorem StoreTo.slot_eq {A x : Frame.Run.Node} {k k' : Nat} (h : StoreTo A x k) (h' : StoreTo A x k') :
    k = k' :=
  h.2.2.symm.trans h'.2.2

/-- **The preimages route Y keeps apart**: what the position manager hashed in the history, and
the words of the reading's position. -/
def bigPre (hist : History) (read : World) (t : U256) : List Bytes :=
  posmHashed hist ++ hashedBy Posm.addr [] ++
    (Posm.listedPre read t (Lp.owner read t) ++ [asciiBytes "LockedBy"])

/-- **What route Y's store step uses**: the action frame, finished, with the two named orders of
its stores; the hash premise of the reading, the frame's hashes among the history's, and the
reading's id bits those of `p`'s pool id. -/
structure ActHyps (hist : History) (read : World) (t : U256) (p : Pos) (A : Frame.Run.Node) : Prop where
  act : ActFrame A
  finished : Frame.rawFinished A.exit = true
  order : BurnStoreOrder A t
  filing : FilingOrder A t
  apart : PosmSlotsApart hist read t (Lp.owner read t) []
  ownIn : ∀ x ∈ ownHashes A, x ∈ posmHashed hist
  idBits : bits (Posm.info read t) 56 200 = bits p.key.id 56 200

namespace ActHyps

variable {hist : History} {read : World} {t : U256} {p : Pos} {A : Frame.Run.Node}

/-- The hash premise for any list of the kept-apart preimages. -/
theorem pre (h : ActHyps hist read t p A) {Q : List Bytes} (sub : ∀ x ∈ Q, x ∈ bigPre hist read t) :
    PosmPreApart Q :=
  hashSlotsApart_of_spacing h.apart.1 h.apart.2 sub

theorem mem_hashed {x : Bytes} (hx : x ∈ posmHashed hist) : x ∈ bigPre hist read t :=
  List.mem_append_left _ (List.mem_append_left _ hx)

theorem mem_listed {x : Bytes} (hx : x ∈ Posm.listedPre read t (Lp.owner read t)) :
    x ∈ bigPre hist read t :=
  List.mem_append_right _ (List.mem_append_left _ hx)

/-- The frame's hashes and the reading's watched words are kept apart. -/
theorem preRead (h : ActHyps hist read t p A) :
    PosmPreApart (ownHashes A ++ watchedPre read t (Lp.owner read t)) := by
  refine h.pre fun x hx => ?_
  rcases List.mem_append.mp hx with own | watched
  · exact mem_hashed (h.ownIn x own)
  · exact List.mem_append_right _ watched

/-- Two kept-apart preimages that differ have no slot in common. -/
theorem slot_ne (h : ActHyps hist read t p A) {x y : Bytes} (hx : x ∈ bigPre hist read t)
    (hy : y ∈ bigPre hist read t) (ne : x ≠ y) {i j : Nat} (hi : i < 3) (hj : j < 3) :
    hashSlot x i ≠ hashSlot y j := fun e =>
  ne ((h.pre (Q := bigPre hist read t) fun _ m => m).1 x hx y hy i
    (List.mem_append_left _ (List.mem_range.mpr (by omega))) j
    (List.mem_append_left _ (List.mem_range.mpr (by omega))) e).1

/-- Two kept-apart preimages with a slot in common are the same. -/
theorem pre_eq_of_slot (h : ActHyps hist read t p A) {x y : Bytes} (hx : x ∈ bigPre hist read t)
    (hy : y ∈ bigPre hist read t) {i j : Nat} (hi : i < 3) (hj : j < 3) (e : hashSlot x i = hashSlot y j) :
    x = y :=
  Classical.byContradiction fun ne => h.slot_ne hx hy ne hi hj e

end ActHyps

/-- A token word's preimage is no pool key's (their bases differ). -/
theorem tokenPre_ne_poolKeyPre (w : World) (t : U256) {b : Nat} (hb : b.toU256 ≠ 10) :
    Posm.tokenPre t b ≠ Posm.poolKeyPre w t := fun e => by
  let ix := (bits (Posm.info w t) 56 200 * 2 ^ 56).toU256
  have preEq : Posm.poolKeyPre w t = pairPre ix 10 := rfl
  have tokEq : Posm.tokenPre t b = pairPre t b.toU256 := Posm.tokenPre_eq t b
  rw [preEq, tokEq] at e
  exact hb (pairPre_eq e).2

/-! ## The invariant's two cases over words -/

/-- **The invariant's first case** in world `w`. -/
def MintFirst (hist : History) (t : U256) (p : Pos) (w : World) : Prop :=
  Lp.owner w t ≠ 0 ∧ Lp.position w t = p ∧ Posm.poolKeyPre w t ∈ posmHashed hist ∧
    p.key.tickSpacing.val ≠ 0

/-- **The first case is kept** where the owner word, the record word, and the three words the
record files are kept. -/
theorem MintFirst.of_words {hist : History} {t : U256} {p : Pos} {w w' : World} (h : MintFirst hist t p w)
    (owner : sload Posm.addr w' (tokenSlot t Posm.ownerOfBase) = sload Posm.addr w (tokenSlot t Posm.ownerOfBase))
    (info : sload Posm.addr w' (tokenSlot t Posm.infoBase) = sload Posm.addr w (tokenSlot t Posm.infoBase))
    (filed : ∀ j < 3, sload Posm.addr w' (filedSlot w t j) = sload Posm.addr w (filedSlot w t j)) :
    MintFirst hist t p w' := by
  obtain ⟨ownerNe, position, hashedPre, spacing⟩ := h
  have infoEq : Posm.info w' t = Posm.info w t := by
    show sload Posm.addr w' (tokenSlot t Posm.infoBase) = sload Posm.addr w (tokenSlot t Posm.infoBase)
    exact info
  have posEq : Lp.position w' t = Lp.position w t :=
    Lp.position_eq_of_recordKept ⟨by rw [infoEq], filed⟩
  have preEq : Posm.poolKeyPre w' t = Posm.poolKeyPre w t := by
    unfold Posm.poolKeyPre
    rw [infoEq]
  refine ⟨?_, posEq.trans position, ?_, spacing⟩
  swap
  · rw [preEq]
    exact hashedPre
  show wordAddr (sload Posm.addr w' (tokenSlot t Posm.ownerOfBase)) ≠ 0
  rw [owner]
  exact ownerNe

/-- **The second case is kept** where the three words filed under the reading's id prefix, which
is `p`'s, are kept. -/
theorem FiledOther.of_words {read : World} {t : U256} {p : Pos} {w w' : World}
    (idBits : bits (Posm.info read t) 56 200 = bits p.key.id 56 200) (h : FiledOther p w)
    (filed : ∀ j < 3, sload Posm.addr w' (filedSlot read t j) = sload Posm.addr w (filedSlot read t j)) :
    FiledOther p w' := by
  have filedJ : filedUnder w' (bits p.key.id 56 200) = filedUnder w (bits p.key.id 56 200) := by
    apply filedUnder_eq_of_slots
    intro j lt
    have e := filed j lt
    unfold filedSlot Posm.poolKeyPre at e
    rw [idBits] at e
    exact e
  unfold FiledOther
  rw [filedJ]
  exact h

/-- **Where the filed tick spacing under the reading's prefix reads zero, the second case fails.** -/
theorem not_filedOther_of_unfiled {read : World} {t : U256} {p : Pos} {w : World}
    (idBits : bits (Posm.info read t) 56 200 = bits p.key.id 56 200) (unfiled : Unfiled read t w) :
    ¬ FiledOther p w :=
  fun other => spacingBits_ne_of_filedUnder idBits other.1 unfiled

/-- **Where the filed tick spacing under the record's prefix reads zero, the first case fails**
(`p`'s key, which the record files, has a nonzero tick spacing). -/
theorem not_mintFirst_of_unfiled {hist : History} {t : U256} {p : Pos} {w ref : World}
    (ids : bits (Posm.info ref t) 56 200 = bits (Posm.info w t) 56 200) (unfiled : Unfiled ref t w) :
    ¬ MintFirst hist t p w := by
  rintro ⟨-, position, -, spacing⟩
  have key : filedUnder w (bits (Posm.info w t) 56 200) = p.key := congrArg Pos.key position
  exact spacingBits_ne_of_filedUnder ids (by rw [key]; exact spacing) unfiled

/-- The invariant at a world, by its cases. -/
theorem MintInv.cases {hist : History} {t : U256} {p : Pos} {w : World} (inv : MintInv hist t p w) :
    positionLiquidity w p = 0 ∨ MintFirst hist t p w ∨ FiledOther p w := by
  by_cases z : positionLiquidity w p = 0
  · exact .inl z
  · exact .inr (inv z)

end Blanc.V4.Proof
