import Blanc.Composition.Uniswap.V4.Proof.MintCarryWalks
import Blanc.Composition.Uniswap.V4.Proof.MintCarryReduction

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
`A`: every kept call `A` makes to the manager's `modifyLiquidity`, sent by the position manager and
asking to remove exactly the liquidity of the position it names where it is made, leaves that
position empty, for a position with no slot collision. `BurnRemovesAll` gives it for an action
frame inside a kept request shell (`burnRemovesIn_of_all`). -/
def BurnRemovesIn (hist : History) (A : Frame.Run.Node) : Prop :=
  ∀ {i : Nat} (c : RanAt A i), succeeded c.made.result = true →
    c.f.message.context.recipient = manager → c.f.message.context.caller = Posm.addr →
    calldataSelector c.f.message.context.calldata = selModifyLiquidity →
    NoSlotCollision hist (positionNamed c.made).readPre.toFinset →
    Blanc.CL.wrapI 256 (calldataWord c.made.message.context.calldata 7) =
      -(positionLiquidity (nodeWorldN c.node) (positionNamed c.made) : Int) →
    positionLiquidity c.state.world (positionNamed c.made) = 0

/-- **`BurnRemovesIn` from `BurnRemovesAll`**, for an action frame of the scope of a block after
`start` whose calls are listed among what a kept request shell `R` did. -/
theorem burnRemovesIn_of_all {hist : History} {start : Nat} (all : BurnRemovesAll hist start)
    {blk : Block.Run hist.cfg} (member : blk ∈ hist.runs.drop (start + 1))
    (runs : PosmCodeRunsIn (blockDid blk)) (callsBack : ManagerCallsBackToUnlocker (blockDid blk))
    {R : Frame.Run.Node} (scopeR : ScopeFrame (blockDid blk) R)
    (recipientR : R.start.context.recipient = Posm.addr) (entryR : entrySelector R ∈ shellSelectors)
    (senderR : senderOf R ≠ 0) {A : Frame.Run.Node} (scope : ScopeFrame (blockDid blk) A)
    (under : ∀ x ∈ everywhere (did A.run), x ∈ everywhere (did R.run)) : BurnRemovesIn hist A := by
  intro i c kept recipient caller sel noCollision delta
  exact all blk member runs callsBack scopeR recipientR entryR senderR c scope (under _ c.item_mem) kept
    recipient caller sel (scope.facts.spineCode c.node_mem) noCollision delta

/-- **At a call that ran code, the window either carries over the call or closes there**: a static
call is not the window's call, so the window is open after it; the window's call removes all of
`p`'s liquidity (`BurnRemovesIn`), so where it returns the invariant holds for want of
liquidity. -/
theorem InWindow.ran {hist : History} {A : Frame.Run.Node} {t : U256} {p : Pos} {i : Nat}
    (h : InWindow A t p i) (frame : PosmFrame A) (c : RanAt A i) (removes : BurnRemovesIn hist A)
    (noCollision : NoSlotCollision hist p.readPre.toFinset) :
    InWindow A t p (i + 1) ∨ MintInv hist t p c.state.world := by
  obtain ⟨k, le, static, y, s, atK, spawn, atEntry, nonStatic, recipient, sel, salt, names, kept,
    delta⟩ := h
  rcases Nat.lt_or_eq_of_le le with lt | rfl
  · exact .inl ⟨k, lt, fun m lo hi => static m (by omega) hi, y, s, atK, spawn, atEntry, nonStatic,
      recipient, sel, salt, names, kept, delta⟩
  · right
    obtain rfl := Option.some.inj (c.onSpine.symm.trans atK)
    obtain rfl := Option.some.inj (c.nodeSpawn.symm.trans spawn)
    have caller := posm_spawn_caller frame c.node_mem c.nodeSpawn recipient
    have named : positionNamed c.made = p := names c.made rfl
    have empty := removes c kept recipient caller sel (by rw [named]; exact noCollision) (by
      rw [named]
      exact delta)
    rw [named] at empty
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

/-! ## Stretches ending at a plain step -/

/-- The node after a plain step is the next on the spine. -/
theorem _root_.Blanc.Chain.CallView.NextAt.succ {A : Frame.Run.Node} {i : Nat} (c : NextAt A i) :
    (Frame.Run.spine A.run)[i + 1]? = some ⟨⟨c.pc, c.r.context, c.state⟩, c.out, c.rest⟩ := by
  have drop := spine_drop A.run i _ c.onSpine
  have cons : Frame.Run.spine (Frame.Run.next c.stepped c.rest) =
      (⟨c.r, c.out, .next c.stepped c.rest⟩ : Frame.Run.Node) :: Frame.Run.spine c.rest := by
    simp only [Frame.Run.spine]
  change Frame.Run.spine (Frame.Run.next c.stepped c.rest) = _ at drop
  rw [cons] at drop
  have one := congrArg (fun l => l[1]?) drop
  simp only [List.getElem?_cons_succ, List.getElem?_drop] at one
  rw [← one, spine_zero c.rest]

/-- A plain step makes no call. -/
theorem _root_.Blanc.Chain.CallView.NextAt.noSpawn {A : Frame.Run.Node} {i : Nat} (c : NextAt A i) :
    nodeSpawn (⟨c.r, c.out, .next c.stepped c.rest⟩ : Frame.Run.Node) = none := rfl

/-- No call from `i'` up to a plain step at `i`, and at it. -/
theorem _root_.Blanc.Chain.CallView.NextAt.noSpawnTo {A : Frame.Run.Node} {i' i : Nat} (c : NextAt A i) (none : NoSpawnFromTo A i' i) :
    NoSpawnFromTo A i' (i + 1) := by
  intro m lo hi z hz
  rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with lt | rfl
  · exact none m lo lt z hz
  · obtain rfl := Option.some.inj (c.onSpine.symm.trans hz)
    rfl

/-- **A stretch with only stores `Slot` admits, ending at a plain step**: the manager's storage,
and each word in `K` that neither the stretch's stores nor the step store to, are as at its
start. -/
theorem ActFrame.stretchTo {A : Frame.Run.Node} (h : ActFrame A) {i' i : Nat} {g : Frame.Run.Node}
    (hg : (Frame.Run.spine A.run)[i']? = some g) (le : i' ≤ i) {Slot : Frame.Run.Node → Prop}
    (only : OnlyStoresFromTo A Slot i' i) (c : NextAt A i) (K : Nat → Prop)
    (avoid : ∀ z k, Slot z → K k → ¬ StoreTo A z k)
    (last : ∀ k, K k → ¬ StoreTo A ⟨c.r, c.out, .next c.stepped c.rest⟩ k) :
    (∀ k, sload manager c.state.world k = sload manager (nodeWorldN g) k) ∧
      ∀ k, k < 2 ^ 256 → K k → sload Posm.addr c.state.world k = sload Posm.addr (nodeWorldN g) k := by
  refine h.stretch hg c.succ (by omega) (c.noSpawnTo only.1) K ?_
  intro m lo hi z hz k hk st
  rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with lt | rfl
  · exact avoid z k (only.2 m lo lt z hz st.2.1) hk st
  · obtain rfl := Option.some.inj (c.onSpine.symm.trans hz)
    exact last k hk st

/-- A stretch of stores `Slot` admits after one more store node at its front. -/
theorem OnlyStoresFromTo.cons {A : Frame.Run.Node} {Slot : Frame.Run.Node → Prop} {i₁ i : Nat}
    {x₁ : Frame.Run.Node} (h₁ : (Frame.Run.spine A.run)[i₁]? = some x₁) (st : Blanc.Lift.IsSStoreNode x₁)
    (here : Slot x₁) (only : OnlyStoresFromTo A Slot (i₁ + 1) i) : OnlyStoresFromTo A Slot i₁ i := by
  refine ⟨fun m lo hi z hz => ?_, fun m lo hi z hz zs => ?_⟩
  · rcases Nat.lt_or_eq_of_le lo with lt | rfl
    · exact only.1 m lt hi z hz
    · obtain rfl := Option.some.inj (h₁.symm.trans hz)
      exact nodeSpawn_none_of_sstore st
  · rcases Nat.lt_or_eq_of_le lo with lt | rfl
    · exact only.2 m lt hi z hz zs
    · obtain rfl := Option.some.inj (h₁.symm.trans hz)
      exact here

/-- A stretch admits more stores. -/
theorem OnlyStoresFromTo.mono {A : Frame.Run.Node} {Slot Slot' : Frame.Run.Node → Prop} {i' i : Nat}
    (h : OnlyStoresFromTo A Slot i' i) (sub : ∀ z, Slot z → Slot' z) : OnlyStoresFromTo A Slot' i' i :=
  ⟨h.1, fun m lo hi z hz st => sub z (h.2 m lo hi z hz st)⟩

/-! ## The store step -/

theorem hashSlot_lt' (pre : Bytes) (j : Nat) : hashSlot pre j < 2 ^ 256 := Nat.mod_lt _ (by decide)

namespace ActHyps

variable {hist : History} {read : World} {t : U256} {p : Pos} {A : Frame.Run.Node}

theorem mem_owner : Posm.tokenPre t Posm.ownerOfBase ∈ bigPre hist read t :=
  mem_listed (by simp only [Posm.listedPre, Posm.tokenPreimages, List.mem_cons, true_or])

theorem mem_info : Posm.tokenPre t Posm.infoBase ∈ bigPre hist read t :=
  mem_listed (by simp only [Posm.listedPre, Posm.tokenPreimages, List.mem_cons, true_or, or_true])

theorem mem_read : Posm.poolKeyPre read t ∈ bigPre hist read t :=
  mem_listed (by simp only [Posm.listedPre, Posm.tokenPreimages, List.mem_cons, List.not_mem_nil, or_true, true_or])

/-- A store to a token word of base `b` (not `10`) is no store to a filed word. -/
theorem tok_not_filed (h : ActHyps hist read t p A) {b : Nat} (hb : Posm.tokenPre t b ∈ bigPre hist read t)
    (hbne : b.toU256 ≠ 10) {w : World} (hw : Posm.poolKeyPre w t ∈ bigPre hist read t) {z : Frame.Run.Node}
    {j : Nat} (jl : j < 3) (st : StoreTo A z (tokenSlot t b)) : ¬ StoreTo A z (filedSlot w t j) := fun st' =>
  h.slot_ne hb hw (tokenPre_ne_poolKeyPre w t hbne) (i := 0) (by decide) jl (st.slot_eq st')

/-- A store to a filed word of one key's slot is no store to a filed word of a different key's. -/
theorem filed_not_filed (h : ActHyps hist read t p A) {w w' : World} (hw : Posm.poolKeyPre w t ∈ bigPre hist read t)
    (hw' : Posm.poolKeyPre w' t ∈ bigPre hist read t) (ne : Posm.poolKeyPre w t ≠ Posm.poolKeyPre w' t)
    {z : Frame.Run.Node} {j j' : Nat} (jl : j < 3) (jl' : j' < 3) (st : StoreTo A z (filedSlot w t j)) :
    ¬ StoreTo A z (filedSlot w' t j') := fun st' =>
  h.slot_ne hw hw' ne jl jl' (st.slot_eq st')

/-- A store to a filed word is no store to a token word of base `b` (not `10`). -/
theorem filed_not_tok (h : ActHyps hist read t p A) {b : Nat} (hb : Posm.tokenPre t b ∈ bigPre hist read t)
    (hbne : b.toU256 ≠ 10) {w : World} (hw : Posm.poolKeyPre w t ∈ bigPre hist read t) {z : Frame.Run.Node}
    {j : Nat} (jl : j < 3) (st : StoreTo A z (filedSlot w t j)) : ¬ StoreTo A z (tokenSlot t b) := fun st' =>
  h.tok_not_filed hb hbne hw jl st' st

/-- A balance store is no store to a word filed under the reading's prefix. -/
theorem balance_not_filed (h : ActHyps hist read t p A) {z : Frame.Run.Node} (bal : BalanceStore A z)
    {j : Nat} (jl : j < 3) : ¬ StoreTo A z (filedSlot read t j) := by
  obtain ⟨k, seen, key⟩ := bal
  intro st
  let ix := (bits (Posm.info read t) 56 200 * 2 ^ 56).toU256
  have preEq : Posm.poolKeyPre read t = pairPre ix 10 := rfl
  have mem : pairPre ix 10 ∈ watchedPre read t (Lp.owner read t) := by
    rw [← preEq]
    simp only [watchedPre, Posm.listedPre, Posm.tokenPreimages, List.mem_append, List.mem_cons, true_or, or_true]
  have offset : j ∈ slotOffsets := List.mem_append_left _ (List.mem_range.mpr (by omega))
  unfold filedSlot at st
  rw [preEq] at st
  exact absurd (alignWrite h.preRead offset seen key mem st).2 (by decide)

theorem mem_approved : Posm.tokenPre t Posm.approvedBase ∈ bigPre hist read t :=
  mem_listed (by simp only [Posm.listedPre, Posm.tokenPreimages, List.mem_cons, true_or, or_true])

/-- **An approval word is not a filed word**: a store to `t`'s approval word is no store to a word
filed under the reading's prefix. -/
theorem approved_not_filed (h : ActHyps hist read t p A) {z : Frame.Run.Node}
    (st : StoreTo A z (tokenSlot t Posm.approvedBase)) {j : Nat} (jl : j < 3) :
    ¬ StoreTo A z (filedSlot read t j) :=
  h.tok_not_filed mem_approved (by decide) mem_read jl st

theorem owner_ne10 : (Posm.ownerOfBase).toU256 ≠ 10 := by decide
theorem info_ne10 : (Posm.infoBase).toU256 ≠ 10 := by decide

end ActHyps

namespace ActHyps

variable {hist : History} {read : World} {t : U256} {p : Pos} {A : Frame.Run.Node}

/-- **The hash premise for the reference world of a record whose filed key's preimage the
position manager hashed** (`recordRef`): its watched words are the reading's, but the filed
key's. -/
theorem preRef (h : ActHyps hist read t p A) {w : World}
    (hashedW : Posm.poolKeyPre w t ∈ posmHashed hist) :
    PosmPreApart (ownHashes A ++ watchedPre (recordRef read w t) t (Lp.owner read t)) := by
  have ownerRef : Lp.owner (recordRef read w t) t = Lp.owner read t := recordRef_owner h.preRead
  refine h.pre fun y hy => ?_
  rcases List.mem_append.mp hy with own | watched
  · exact mem_hashed (h.ownIn y own)
  by_cases e : y = Posm.poolKeyPre (recordRef read w t) t
  · rw [e, poolKeyPre_recordRef]
    exact mem_hashed hashedW
  refine List.mem_append_right _ ?_
  unfold watchedPre Posm.listedPre Posm.tokenPreimages at watched
  unfold Posm.listedPre Posm.tokenPreimages
  rw [ownerRef] at watched
  simp only [List.cons_append, List.mem_cons] at watched ⊢
  rcases watched with h | h | h | h | h | h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (.inl h)))
  · exact .inr (.inr (.inr (.inr (.inl h))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl h)))))
  · exact absurd h e
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr h))))))

/-- **The store step of route Y**: a plain step of the action frame carries `J`. A step that stores
to neither the owner nor the record word of `t` keeps the invariant's case, unless it files a key
over the words the case reads, which the filing's check refutes (`FilingOrder`); a store to the
owner or record word is the mint's, after which the second case is kept from its check, or the
burn's, which opens the window or lies in it (`BurnStoreOrder`). -/
theorem next (h : ActHyps hist read t p A) {i : Nat} (c : NextAt A i) (upTo : ActUpTo hist t p A i) :
    MintInv hist t p c.state.world ∨ InWindow A t p (i + 1) := by
  let x : Frame.Run.Node := ⟨c.r, c.out, .next c.stepped c.rest⟩
  have hx : (Frame.Run.spine A.run)[i]? = some x := c.onSpine
  obtain ⟨mgrStep, posmStep⟩ := h.act.step_words hx c.succ c.noSpawn
  have keep : ∀ k, k < 2 ^ 256 → ¬ StoreTo A x k →
      sload Posm.addr c.state.world k = sload Posm.addr c.r.state.world k :=
    fun k lt no => (posmStep k lt).resolve_right no
  have liqOf : ∀ {g : Frame.Run.Node}, (∀ k, sload manager c.state.world k = sload manager (nodeWorldN g) k) →
      positionLiquidity c.state.world p = positionLiquidity (nodeWorldN g) p := by
    intro g m
    unfold positionLiquidity
    rw [m]
  rcases upTo i (Nat.le_refl i) x hx with inv | win
  swap
  · exact .inr (win.succ hx fun s sp => nomatch (c.noSpawn.symm.trans sp))
  have liq : positionLiquidity c.state.world p = positionLiquidity c.r.state.world p := liqOf (g := x) mgrStep
  by_cases z : positionLiquidity c.r.state.world p = 0
  · exact .inl fun nz => absurd (liq.trans z) nz
  have nzY : positionLiquidity c.state.world p ≠ 0 := fun e => z (liq.symm.trans e)
  have firstY : MintFirst hist t p c.state.world → MintInv hist t p c.state.world := fun f _ => .inl f
  have otherY : FiledOther p c.state.world → MintInv hist t p c.state.world := fun o _ => .inr o
  by_cases ownInfo : StoreTo A x (tokenSlot t Posm.ownerOfBase) ∨ StoreTo A x (tokenSlot t Posm.infoBase)
  · have notPK : ∀ j < 3, ¬ StoreTo A x (filedSlot read t j) := by
      intro j jl st
      rcases ownInfo with o | o
      · exact h.tok_not_filed mem_owner owner_ne10 mem_read jl o st
      · exact h.tok_not_filed mem_info info_ne10 mem_read jl o st
    rcases h.order h.finished read (Lp.owner read t) h.preRead i x hx ownInfo with ⟨i', g, le', hg, unm, only⟩ | rc |
      ⟨-, i₁, x₁, lt₁, h₁, rc₁, only₁⟩
    · -- the mint's store: the second case, from the mint's check
      rcases upTo i' le' g hg with invG | winG
      · obtain ⟨mgr, words⟩ := h.act.stretchTo hg le' only c (fun k => ∃ j < 3, k = filedSlot read t j)
          (by
            rintro z k (bal | o) ⟨j, jl, rfl⟩
            · exact h.balance_not_filed bal jl
            · exact h.tok_not_filed mem_owner owner_ne10 mem_read jl o)
          (by rintro k ⟨j, jl, rfl⟩; exact notPK j jl)
        have liqG := liqOf mgr
        rcases invG (fun e => nzY (liqG.trans e)) with fG | oG
        · exact absurd unm fG.1
        · exact .inl (otherY (oG.of_words h.idBits fun j jl => words _ (hashSlot_lt' _ _) ⟨j, jl, rfl⟩))
      · exact .inr (winG.of_noSpawn le' (c.noSpawnTo only.1))
    · -- the burn's record clear: the window opens
      rcases inv z with fX | oX
      · rcases rc.2 with z0 | ⟨k, lt, static, call⟩
        · refine absurd ?_ z
          have pX : Lp.position (nodeWorldN x) t = p := fX.2.1
          unfold Lp.liquidity at z0
          rw [pX] at z0
          exact z0
        · have pX : Lp.position (nodeWorldN x) t = p := fX.2.1
          rw [pX] at call
          exact .inr ⟨k, lt, fun m lo hi => static m (by omega) hi, call⟩
      · exact .inl (otherY (oX.of_words h.idBits fun j jl => keep _ (hashSlot_lt' _ _) (notPK j jl)))
    · -- the burn's owner clear: inside the window its record clear opened
      have st₁ : Blanc.Lift.IsSStoreNode x₁ := rc₁.1.2.1
      have only' : OnlyStoresFromTo A (fun z => (BalanceStore A z ∨ StoreTo A z (tokenSlot t Posm.approvedBase)) ∨
          StoreTo A z (tokenSlot t Posm.infoBase)) i₁ i :=
        OnlyStoresFromTo.cons h₁ st₁ (.inr rc₁.1) (only₁.mono fun _ b => .inl b)
      rcases upTo i₁ (by omega) x₁ h₁ with inv₁ | win₁
      · obtain ⟨mgr, words⟩ := h.act.stretchTo h₁ (by omega) only' c (fun k => ∃ j < 3, k = filedSlot read t j)
          (by
            rintro z k ((bal | ap) | o) ⟨j, jl, rfl⟩
            · exact h.balance_not_filed bal jl
            · exact h.approved_not_filed ap jl
            · exact h.tok_not_filed mem_info info_ne10 mem_read jl o)
          (by rintro k ⟨j, jl, rfl⟩; exact notPK j jl)
        have liq₁ := liqOf mgr
        rcases inv₁ (fun e => nzY (liq₁.trans e)) with f₁ | o₁
        · rcases rc₁.2 with z0 | ⟨k, lt, static, call⟩
          · refine absurd ?_ nzY
            rw [liq₁]
            have p₁ : Lp.position (nodeWorldN x₁) t = p := f₁.2.1
            unfold Lp.liquidity at z0
            rw [p₁] at z0
            exact z0
          · have p₁ : Lp.position (nodeWorldN x₁) t = p := f₁.2.1
            rw [p₁] at call
            exact .inr ((show InWindow A t p i₁ from ⟨k, by omega, static, call⟩).of_noSpawn (by omega)
              (c.noSpawnTo only'.1))
        · exact .inl (otherY (o₁.of_words h.idBits fun j jl => words _ (hashSlot_lt' _ _) ⟨j, jl, rfl⟩))
      · exact .inr (win₁.of_noSpawn (by omega) (c.noSpawnTo only'.1))
  · -- a store to neither the owner nor the record word (or no store)
    have ownerKeep := keep _ (hashSlot_lt' _ _) fun st => ownInfo (.inl st)
    have infoKeep := keep _ (hashSlot_lt' _ _) fun st => ownInfo (.inr st)
    have lastTok : ∀ k, (k = tokenSlot t Posm.ownerOfBase ∨ k = tokenSlot t Posm.infoBase) → ¬ StoreTo A x k := by
      rintro k (rfl | rfl) st
      · exact ownInfo (.inl st)
      · exact ownInfo (.inr st)
    rcases inv z with fX | oX
    · by_cases sR : ∃ j < 3, StoreTo A x (filedSlot c.r.state.world t j)
      · obtain ⟨j, jl, stj⟩ := sR
        have hashedX : Posm.poolKeyPre c.r.state.world t ∈ bigPre hist read t := mem_hashed fX.2.2.1
        have refPre : Posm.poolKeyPre (recordRef read c.r.state.world t) t = Posm.poolKeyPre c.r.state.world t :=
          poolKeyPre_recordRef _ _ _
        have refSlot : ∀ j, filedSlot (recordRef read c.r.state.world t) t j = filedSlot c.r.state.world t j := by
          intro j
          unfold filedSlot
          rw [refPre]
        obtain ⟨i', g, le', hg, unf, only⟩ := h.filing h.finished (recordRef read c.r.state.world t)
          (Lp.owner read t) (h.preRef fX.2.2.1) i x j hx jl (by rw [refSlot]; exact stj)
        rcases upTo i' le' g hg with invG | winG
        · obtain ⟨mgr, words⟩ := h.act.stretchTo hg le' only c
            (fun k => k = tokenSlot t Posm.ownerOfBase ∨ k = tokenSlot t Posm.infoBase)
            (by
              rintro z k ⟨j', jl', st'⟩ (rfl | rfl)
              · rw [refSlot] at st'
                exact h.filed_not_tok mem_owner owner_ne10 hashedX jl' st'
              · rw [refSlot] at st'
                exact h.filed_not_tok mem_info info_ne10 hashedX jl' st')
            lastTok
          have liqG := liqOf mgr
          have infoG : Posm.info (nodeWorldN g) t = Posm.info c.r.state.world t := by
            show sload Posm.addr (nodeWorldN g) (tokenSlot t Posm.infoBase) =
              sload Posm.addr c.r.state.world (tokenSlot t Posm.infoBase)
            exact (words _ (hashSlot_lt' _ _) (.inr rfl)).symm.trans infoKeep
          rcases invG (fun e => nzY (liqG.trans e)) with fG | oG
          · refine absurd fG (not_mintFirst_of_unfiled (ref := recordRef read c.r.state.world t) ?_ unf)
            rw [recordRef_info]
            exact congrArg (fun v => bits v 56 200) infoG.symm
          · by_cases preEq : Posm.poolKeyPre c.r.state.world t = Posm.poolKeyPre read t
            · refine absurd oG (not_filedOther_of_unfiled h.idBits ?_)
              have sp : spacingBits (nodeWorldN g) (recordRef read c.r.state.world t) t =
                  spacingBits (nodeWorldN g) read t := by
                unfold spacingBits filedSlot
                rw [refPre, preEq]
              show spacingBits (nodeWorldN g) read t = 0
              rw [← sp]
              exact unf
            · obtain ⟨-, wordsP⟩ := h.act.stretchTo hg le' only c (fun k => ∃ j < 3, k = filedSlot read t j)
                (by
                  rintro z k ⟨j', jl', st'⟩ ⟨j'', jl'', rfl⟩
                  rw [refSlot] at st'
                  exact h.filed_not_filed hashedX mem_read preEq jl' jl'' st')
                (by
                  rintro k ⟨j'', jl'', rfl⟩
                  exact h.filed_not_filed hashedX mem_read preEq jl jl'' stj)
              exact .inl (otherY (oG.of_words h.idBits fun j jl => wordsP _ (hashSlot_lt' _ _) ⟨j, jl, rfl⟩))
        · exact .inr (winG.of_noSpawn le' (c.noSpawnTo only.1))
      · exact .inl (firstY (MintFirst.of_words fX ownerKeep infoKeep fun j jl =>
          keep _ (hashSlot_lt' _ _) fun st => sR ⟨j, jl, st⟩))
    · by_cases sP : ∃ j < 3, StoreTo A x (filedSlot read t j)
      · obtain ⟨j, jl, stj⟩ := sP
        obtain ⟨i', g, le', hg, unf, only⟩ := h.filing h.finished read (Lp.owner read t) h.preRead i x j hx jl stj
        rcases upTo i' le' g hg with invG | winG
        · obtain ⟨mgr, -⟩ := h.act.stretchTo hg le' only c (fun _ => False) (fun _ _ _ f => f.elim)
            (fun _ f => f.elim)
          have liqG := liqOf mgr
          rcases invG (fun e => nzY (liqG.trans e)) with fG | oG
          · by_cases preEq : Posm.poolKeyPre (nodeWorldN g) t = Posm.poolKeyPre read t
            · refine absurd fG (not_mintFirst_of_unfiled (ref := nodeWorldN g) rfl ?_)
              have sp : spacingBits (nodeWorldN g) (nodeWorldN g) t = spacingBits (nodeWorldN g) read t := by
                unfold spacingBits filedSlot
                rw [preEq]
              show spacingBits (nodeWorldN g) (nodeWorldN g) t = 0
              rw [sp]
              exact unf
            · have hashedG : Posm.poolKeyPre (nodeWorldN g) t ∈ bigPre hist read t := mem_hashed fG.2.2.1
              obtain ⟨-, words⟩ := h.act.stretchTo hg le' only c
                (fun k => k = tokenSlot t Posm.ownerOfBase ∨ k = tokenSlot t Posm.infoBase ∨
                  ∃ j < 3, k = filedSlot (nodeWorldN g) t j)
                (by
                  rintro z k ⟨j', jl', st'⟩ (rfl | rfl | ⟨j'', jl'', rfl⟩)
                  · exact h.filed_not_tok mem_owner owner_ne10 mem_read jl' st'
                  · exact h.filed_not_tok mem_info info_ne10 mem_read jl' st'
                  · exact h.filed_not_filed mem_read hashedG (Ne.symm preEq) jl' jl'' st')
                (by
                  rintro k (rfl | rfl | ⟨j'', jl'', rfl⟩)
                  · exact lastTok _ (.inl rfl)
                  · exact lastTok _ (.inr rfl)
                  · exact h.filed_not_filed mem_read hashedG (Ne.symm preEq) jl jl'' stj)
              exact .inl (firstY (MintFirst.of_words fG (words _ (hashSlot_lt' _ _) (.inl rfl))
                (words _ (hashSlot_lt' _ _) (.inr (.inl rfl)))
                fun j jl => words _ (hashSlot_lt' _ _) (.inr (.inr ⟨j, jl, rfl⟩))))
          · exact absurd oG (not_filedOther_of_unfiled h.idBits unf)
        · exact .inr (winG.of_noSpawn le' (c.noSpawnTo only.1))
      · exact .inl (otherY (oX.of_words h.idBits fun j jl => keep _ (hashSlot_lt' _ _) fun st => sP ⟨j, jl, st⟩))

end ActHyps

/-! ## The other steps of route Y -/

/-- **A call that finished at entry carries `J`**: it is not the window's call, and it keeps the
two contracts' storage. -/
theorem actDone {hist : History} {t : U256} {p : Pos} {L : List Item} {A : Frame.Run.Node}
    (scope : ScopeFrame L A) {i : Nat} (c : DoneAt A i) (upTo : ActUpTo hist t p A i) :
    MintInv hist t p c.state.world ∨ InWindow A t p (i + 1) := by
  let node : Frame.Run.Node := ⟨c.r, c.out, .callDone c.stepped c.entered c.returned c.rest⟩
  have member : node ∈ Frame.Run.spine A.run := List.mem_of_getElem? c.onSpine
  rcases upTo i (Nat.le_refl i) node c.onSpine with inv | win
  · obtain ⟨-, kept⟩ := c.kept
    have kp := kept Posm.addr (.inr (scope.posmCoded member))
    have km := kept manager (.inr (scope.managerCoded member))
    exact .inl (mintInv_respect hist t p _ _ (.of_storage kp.storage km.storage) inv)
  · exact .inr (win.done c)

/-- **The action frame's last instruction keeps the invariant** where it finishes: the window is
closed there (`InWindow.not_halt`), and the position manager's code has no `SELFDESTRUCT`, so a
finished exit keeps the world's state. -/
theorem actHalt {hist : History} {t : U256} {p : Pos} {L : List Item} {A : Frame.Run.Node}
    (scope : ScopeFrame L A) (recipient : A.start.context.recipient = Posm.addr) {i : Nat}
    (c : HaltAt A i) (upTo : ActUpTo hist t p A i) :
    ∀ e, c.out = .ok e → Frame.rawFinished c.out = true → MintInv hist t p e.state.world := by
  intro e out finished
  let node : Frame.Run.Node := ⟨c.r, c.out, .halt c.stepped⟩
  have member : node ∈ Frame.Run.spine A.run := List.mem_of_getElem? c.onSpine
  have inv : MintInv hist t p c.r.state.world :=
    (upTo i (Nat.le_refl i) node c.onSpine).resolve_right fun win => win.not_halt c
  have frame := scope.posmFrame recipient
  rcases e with ⟨o, s⟩ | ⟨o, s⟩ | ⟨o, s⟩
  · have stepped : step c.r = .ok (.exit (.finished o s)) := by
      have h0 := c.stepped
      rw [out] at h0
      exact h0
    have state : s.world.state = c.r.state.world.state :=
      (finished_step_state (frame.not_selfdestruct member) stepped).1
    refine mintInv_respect hist t p _ _ (SameBooks.of_storage ?_ ?_) inv <;>
      exact congrArg (fun st : State => (st.get _).storage) state
  · rw [out] at finished
    cases finished
  · rw [out] at finished
    cases finished

/-! ## The call step of route Y -/

/-- **Frames below a list of items**: every item the frame did is in `U`. Route Y's carries range
over the frames below an action frame, where no kept call runs a request shell. -/
def Under (U : List Item) (F : Frame.Run.Node) : Prop :=
  ∀ x ∈ everywhere (did F.run), x ∈ U

/-- **A call of an action frame is sent by the position manager**: an action frame is not entered
with `multicall`, so it makes no `DELEGATECALL`. -/
theorem actChild_caller {L : List Item} {A : Frame.Run.Node} (scope : ScopeFrame L A)
    (recipient : A.start.context.recipient = Posm.addr)
    (entry : entrySelector A = selModifyLiquiditiesWithoutUnlock ∨ entrySelector A = selCallbackEntry)
    {i : Nat} (c : RanAt A i) : c.f.message.context.caller = Posm.addr := by
  have member := c.node_mem
  have ctxP : c.r.context = A.start.context := spine_context A.run c.node member
  obtain ⟨op, hop, route⟩ := step_spawn_callerRoute c.stepped (by rw [ctxP]; exact scope.facts.noStateGas)
  rw [ctxP] at route
  rcases route with callerEq | ⟨hd, -, -⟩
  · exact callerEq.trans recipient
  · subst hd
    have multi := (Blanc.Lift.UniswapV4.PositionManager.DelegateSite.delegatecall_entrySelector
      (scope.posmFrame recipient).code scope.facts.entered.pc scope.facts.entered.stack member hop).2
    have multi' : entrySelector A = selector "multicall(bytes[])" := multi
    rcases entry with e | e <;> rw [e] at multi' <;> exact absurd multi' (by decide +kernel)

/-- **An action frame sends no `unlock`** (`posmUnlockEntry`: only `modifyLiquidities` does). -/
theorem actChild_notUnlock {L : List Item} {A : Frame.Run.Node} (scope : ScopeFrame L A)
    (recipient : A.start.context.recipient = Posm.addr)
    (entry : entrySelector A = selModifyLiquiditiesWithoutUnlock ∨ entrySelector A = selCallbackEntry)
    {i : Nat} (c : RanAt A i) (toManager : c.f.message.context.recipient = manager) :
    calldataSelector c.f.message.context.calldata ≠ selUnlockSent := by
  intro sel
  have e := posmUnlockEntry A (scope.posmFrame recipient) (allStaticProtectedKept A)
    scope.facts.frameSized_core c.node _ c.node_mem c.nodeSpawn toManager sel
  rcases entry with e' | e' <;> rw [e'] at e <;> exact absurd e (by decide +kernel)

/-- **The call step of route Y** (C): outside the window, a call of the action frame carries the
invariant. A call that does not commit keeps the words. A kept `modifyLiquidity` call to the
manager crosses by `liqCross`. Any other kept call runs a frame the mint carry examines
(`MintFrm`): it is sent by the position manager, so it is neither a callback the manager sends nor
`multicall` the manager sends, and it is no `unlock` (`actChild_notUnlock`); it runs no request
shell (`noShell`). In the window, `InWindow.ran`. -/
theorem actRan {hist : History} {t : U256} {p : Pos} {L : List Item} {A : Frame.Run.Node}
    (scope : ScopeFrame L A) (recipient : A.start.context.recipient = Posm.addr)
    (entry : entrySelector A = selModifyLiquiditiesWithoutUnlock ∨ entrySelector A = selCallbackEntry)
    (runs : PosmCodeRunsIn L)
    (carry : SpineCarry (fun F => MintFrm L F ∧ Under (everywhere (did A.run)) F) MintJumped
      (MintInv hist t p) (MintSeen hist t p))
    (removes : BurnRemovesIn hist A) (noCollision : NoSlotCollision hist p.readPre.toFinset)
    (noShell : ∀ made inside after, Item.call made inside after ∈ everywhere (did A.run) →
      succeeded made.result = true → ¬ ShellCall made.message.context)
    (liqCross : ∀ {i : Nat} (c : RanAt A i), ActUpTo hist t p A i → ¬ InWindow A t p i →
      succeeded c.made.result = true → c.f.message.context.recipient = manager →
      calldataSelector c.f.message.context.calldata = selModifyLiquidity →
      MintInv hist t p c.state.world)
    {i : Nat} (c : RanAt A i) (upTo : ActUpTo hist t p A i) :
    MintInv hist t p c.state.world ∨ InWindow A t p (i + 1) := by
  by_cases win : InWindow A t p i
  · exact (win.ran (scope.posmFrame recipient) c removes noCollision).symm
  have inv : MintInv hist t p c.r.state.world :=
    (upTo i (Nat.le_refl i) c.node c.onSpine).resolve_right win
  refine .inl ?_
  cases kept : succeeded c.made.result
  · exact c.rollback_of_words (mintInv_readsWords hist t p) kept inv
  by_cases liq : c.f.message.context.recipient = manager ∧
      calldataSelector c.f.message.context.calldata = selModifyLiquidity
  · exact liqCross c upTo win kept liq.1 liq.2
  have caller := actChild_caller scope recipient entry c
  have ctxChild : c.cr.context = c.f.message.context := Frame.enter_run_context c.entered
  have senderC : senderOf c.childNode = c.f.message.context.caller := by
    change c.cr.context.caller = _
    rw [ctxChild]
  have recipientC : c.childNode.start.context.recipient = c.f.message.context.recipient := by
    change c.cr.context.recipient = _
    rw [ctxChild]
  have selC : entrySelector c.childNode = calldataSelector c.f.message.context.calldata := by
    change calldataSelector c.cr.context.calldata = _
    rw [ctxChild]
  have notMgr : senderOf c.childNode ≠ manager := by
    rw [senderC, caller]
    exact fun e => CarryFrm.manager_ne_posm e.symm
  have frm : MintFrm L c.childNode :=
    ⟨scope.child runs c kept,
      Frame.finished_of_settlementCommits ((succeeded_bind_settle c.f c.raw).symm.trans kept),
      by change ¬ ShellCall c.cr.context; rw [ctxChild]; exact noShell _ _ _ c.item_mem kept,
      fun _ s => absurd s notMgr, fun _ _ s => absurd s notMgr,
      fun mgr _ => by
        rw [recipientC] at mgr
        rw [selC]
        exact ⟨fun sel => liq ⟨mgr, sel⟩, actChild_notUnlock scope recipient entry c mgr⟩⟩
  have start : MintInv hist t p c.cr.state.world :=
    mintInv_respect hist t p _ _
      ⟨(callRan_entry_words (n := c.node) rfl (scope.posmCoded c.node_mem)).1,
        (callRan_entry_words (n := c.node) rfl (scope.managerCoded c.node_mem)).1⟩ inv
  obtain ⟨-, exits, -⟩ := carry.frame c.childNode ⟨frm, fun x hx => c.child_mem kept x hx⟩ start
  obtain ⟨e, rawEq, keptP⟩ := c.returned_kept (scope.posmCoded c.node_mem) kept
  obtain ⟨e', rawEq', keptM⟩ := c.returned_kept (scope.managerCoded c.node_mem) kept
  rw [rawEq] at rawEq'
  cases rawEq'
  have fin : Frame.rawFinished c.childNode.exit = true := frm.finished
  exact mintInv_respect hist t p _ _ (.of_storage keptP.storage keptM.storage) (exits e rawEq fin)

/-- **Route Y over one action frame** (the assembly of `actionCarry`): entered where the invariant
holds, an action frame of the scope carries it to its finished exit. The store step is
`ActHyps.next`, the calls `actDone` and `actRan`, the halt `actHalt`. The open input is `liqCross`,
the crossing of a kept `modifyLiquidity` call outside the window. -/
theorem actionMint {hist : History} {read : World} {t : U256} {p : Pos} {L : List Item}
    {A : Frame.Run.Node} (h : ActHyps hist read t p A) (scope : ScopeFrame L A)
    (recipient : A.start.context.recipient = Posm.addr)
    (entry : entrySelector A = selModifyLiquiditiesWithoutUnlock ∨ entrySelector A = selCallbackEntry)
    (runs : PosmCodeRunsIn L)
    (carry : SpineCarry (fun F => MintFrm L F ∧ Under (everywhere (did A.run)) F) MintJumped
      (MintInv hist t p) (MintSeen hist t p))
    (removes : BurnRemovesIn hist A) (noCollision : NoSlotCollision hist p.readPre.toFinset)
    (noShell : ∀ made inside after, Item.call made inside after ∈ everywhere (did A.run) →
      succeeded made.result = true → ¬ ShellCall made.message.context)
    (liqCross : ∀ {i : Nat} (c : RanAt A i), ActUpTo hist t p A i → ¬ InWindow A t p i →
      succeeded c.made.result = true → c.f.message.context.recipient = manager →
      calldataSelector c.f.message.context.calldata = selModifyLiquidity →
      MintInv hist t p c.state.world)
    (start : MintInv hist t p A.start.state.world) :
    ∀ e, A.exit = .ok e → MintInv hist t p e.state.world := fun e exited =>
  actionCarry start (fun c upTo => h.next c upTo) (fun c upTo => actDone scope c upTo)
    (fun c upTo => actRan scope recipient entry runs carry removes noCollision noShell liqCross c upTo)
    (fun c upTo => actHalt scope recipient c upTo) e exited h.finished

end Blanc.V4.Proof
