import Blanc.Chain.DelegateSpine
import Blanc.Chain.PlaceRange
import Blanc.Composition.Uniswap.V4.Proof.IntegrityBlockCarry
import Blanc.Composition.Uniswap.V4.Proof.IntegrityDelegates
import Blanc.Composition.Uniswap.V4.Proof.IntegrityFrameRules
import Blanc.Uniswap.V4.Proof.OwedStatic

/-! # Which account an operator grant names

The owner and operator are fixed by the reading. A grant may predate the mint
or a transfer of the position. For permits the criterion is acceptance by the
deployed position manager, including its contract-signature path.
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Headline

/-- The owner directly sets the operator bit or the position manager accepts
a permit for that owner, that operator and a set flag. -/
def OperatorGrant (owner operator : Address) (made : Call) : Prop :=
  let ctx := made.message.context
  let cd := ctx.calldata
  Lp.RunsPosm ctx ∧ succeeded made.result = true ∧
    ((ctx.caller = owner ∧ SetsOperator cd ∧ wordAddr (calldataWord cd 0) = operator) ∨
      (calldataSelector cd = selPermitForAll ∧ wordAddr (calldataWord cd 0) = owner ∧
        wordAddr (calldataWord cd 1) = operator ∧ calldataWord cd 2 ≠ 0))

/-- Every store setting a watched operator bit in a successful call identifies
the grant. Both levels of the mapping must agree with the call. -/
theorem operatorGrant_of_store {F w : Frame.Run.Node} {ref : World} {t : U256}
    {a : Address} {made : Call} (frame : PosmFrame F) (sized : FrameSized F)
    (apart : PosmPreApart (ownHashes F ++ watchedPre ref t a))
    (store : StoreTo F w (operatorSlot (Lp.owner ref t) a))
    (set : bits (storedWord w) 0 8 ≠ 0)
    (same : made.message.context = F.start.context) (ok : succeeded made.result = true) :
    OperatorGrant (Lp.owner ref t) a made := by
  have rules := (posmFrameRules F frame (allStaticProtectedKept F) sized).2 ref t a apart
  unfold OperatorGrant
  dsimp only
  rw [same]
  refine ⟨⟨beq_iff_eq.mp frame.runsAs, frame.code⟩, ok, ?_⟩
  rcases rules.operator w store with ⟨sel, sender, target⟩ | ⟨sel, owner, target, -, flag, -⟩
  · have member : entrySelector F ∈ rowB2a := by
      rw [sel]
      exact List.mem_cons_of_mem _ List.mem_cons_self
    exact Or.inl ⟨sender, ⟨sel, fun zero => set ((approval_entries_name member frame apart).2 w store zero)⟩,
      target⟩
  · exact Or.inr ⟨sel, owner, target, flag.resolve_right set⟩

/-! ## Carrying a clear operator bit through a recorded execution

Only committed children of successful roots can leave a grant behind.
The visit and code checks also cover attempts that later roll back.
-/

namespace OperatorHistory

open Blanc.Chain.PlaceCarry
open Blanc.Lift (SStoreKey)

/-- No successful call in the list grants this operator its authority. -/
def NoGrant (h a : Address) (items : List Item) : Prop :=
  ∀ made inside after, Item.call made inside after ∈ items → ¬ OperatorGrant h a made

def Clear (h a : Address) (words : U256 → U256) : Prop :=
  bits (words (operatorSlot h a).toU256).toNat 0 8 = 0

theorem deployed : MemberCodes [Posm.addr] (fun _ => Posm.code) :=
  ⟨fun _ _ => Posm.code_size_ne, fun _ _ => Posm.code_not_designator⟩

variable {hist : History} {block : Block.Run hist.cfg} {root : TopLevel.Execution}

/-- The position manager delegates only to its own code and cannot destroy itself. -/
private theorem guarded (code : CodesAtRoot [Posm.addr] (fun _ => Posm.code) root)
    (entered : root.running.Entered) :
    MemberGuarded [Posm.addr] (fun _ => Posm.code) root.run.visits := by
  apply memberGuarded_of_operands deployed code entered
  rintro u seen _ fresh recipient ⟨_, _, runs⟩ x hx
  have eq := List.mem_singleton.mp recipient
  have gas : u.node.start.context.block.rules.stateGas = none := by
    rw [Frame.Run.visits_block root.run seen]
    exact (code _ recipient).noStateGas
  have frame : PosmFrame u.node := ⟨beq_iff_eq.mpr eq, runs, fresh, gas⟩
  refine ⟨frame.not_selfdestruct hx, ?_, ?_⟩
  · intro op
    rcases (posmDelegatesToSelf _ frame _ hx .callcode op).1 with h | h | h <;> cases h
  · intro op
    exact ⟨_, recipient, (posmDelegatesToSelf _ frame _ hx .delegatecall op).2 rfl⟩

private structure Tracked (root : TopLevel.Execution) (L : List Item) (F : Frame.Run.Node) : Prop where
  visit : VisitIn (rootNode root) F
  listed : Listed L F
  own : ∃ made inside after, Item.call made inside after ∈ everywhere L ∧
    made.message.context = F.start.context ∧ succeeded made.result = true

private theorem inputs (forks : UnderManagerForks hist) (recorded : block ∈ hist.runs)
    (inBlock : root ∈ block.body.executions)
    (code : CodesAtRoot [Posm.addr] (fun _ => Posm.code) root)
    (safe : MemberGuarded [Posm.addr] (fun _ => Posm.code) root.run.visits)
    {F : Frame.Run.Node} (visited : VisitIn (rootNode root) F)
    (recipient : F.start.context.recipient = Posm.addr) : PosmFrame F ∧ FrameSized F := by
  obtain ⟨v, hv, start, rfl⟩ := visited
  have member : v.node ∈ root.run.frames :=
    List.mem_map.mpr ⟨v, List.mem_filter.mpr ⟨hv, start⟩, rfl⟩
  obtain ⟨entered, gas, len, replies⟩ := hist.root_frame_inputs
    (fun b hb => (managerForks_rules (forks b hb)).1) recorded inBlock member
  refine ⟨⟨beq_iff_eq.mpr recipient, ?_, entered, gas⟩, len.trans (by decide), replies⟩
  obtain ⟨ev, hev, hv⟩ := List.mem_filterMap.mp hv
  cases ev with
  | exit => cases hv
  | visit w =>
    simp only [Frame.Run.Event.visit?, Option.some.injEq] at hv
    subst w
    obtain ⟨_, _, exec⟩ := frame_visit_member_code deployed root.run
      (code _ (List.mem_singleton_self _)).noStateGas
      (fun c hc => (code c hc).entry) (fun hr => ⟨_, hr, (code _ hr).executes rfl⟩)
      [] true true [] 0 safe hev (List.mem_singleton.mpr recipient)
    exact exec

variable {ref : World} {t : U256} {a : Address}

private theorem rules (forks : UnderManagerForks hist) (recorded : block ∈ hist.runs)
    (inBlock : root ∈ block.body.executions)
    (code : CodesAtRoot [Posm.addr] (fun _ => Posm.code) root)
    (safe : MemberGuarded [Posm.addr] (fun _ => Posm.code) root.run.visits)
    (apart : PosmSlotsApart hist ref t a [])
    (absent : NoGrant (Lp.owner ref t) a (everywhere (blockDid block))) :
    PlaceRules Posm.addr (Clear (Lp.owner ref t) a) (Tracked root (blockDid block)) where
  sstore := by
    intro F i c frm upTo recipient isStore
    have member : nextNode c ∈ Frame.Run.spine F.run := List.mem_of_getElem? c.onSpine
    unfold Clear
    by_cases eq : (operatorSlot (Lp.owner ref t) a).toU256 = SStoreKey (nextNode c)
    · rw [eq, Function.update_self]
      obtain ⟨frame, sized⟩ := inputs forks recorded inBlock code safe frm.visit
        ((congrArg CallContext.recipient (spine_context F.run _ member)).symm.trans recipient)
      have store : StoreTo F (nextNode c) (operatorSlot (Lp.owner ref t) a) :=
        ⟨member, isStore, by
          rw [← eq, U256.toNat_toU256_of_lt (show operatorSlot (Lp.owner ref t) a < 2 ^ 256
            from Nat.mod_lt _ (by decide))]⟩
      obtain ⟨made, inside, after, seen, ctx, ok⟩ := frm.own
      by_contra set
      exact absent made inside after seen (operatorGrant_of_store frame sized
        (posmApart_of_block recorded _ frm.listed frame _ apart) store set ctx ok)
    · rw [Function.update_of_ne eq]
      exact upTo i (Nat.le_refl i) (nextNode c) c.onSpine
  noDestruct := by
    intro F i c frm _ recipient
    let node : Frame.Run.Node := ⟨c.r, c.out, .halt c.stepped⟩
    have member : node ∈ Frame.Run.spine F.run := List.mem_of_getElem? c.onSpine
    have frame := (inputs forks recorded inBlock code safe frm.visit
      ((congrArg CallContext.recipient (spine_context F.run _ member)).symm.trans recipient)).1
    exact frame.not_selfdestruct member
  descend := by
    intro F i c frm _ _ kept
    exact ⟨visitIn_child frm.visit c.node_mem rfl, c.listed_child frm.listed kept,
      c.made, _, _, frm.listed _ c.item_mem, (Frame.enter_run_context c.entered).symm, kept⟩

/-- At settlement a failed root returns the checkpoint. In a successful root
the store rule excludes grants at every depth. -/
theorem rootStep (forks : UnderManagerForks hist) (recorded : block ∈ hist.runs)
    (apart : PosmSlotsApart hist ref t a [])
    (absent : NoGrant (Lp.owner ref t) a (everywhere (blockDid block)))
    (inBlock : root ∈ block.body.executions) :
    RootStep [Posm.addr] (fun _ => Posm.code) Posm.addr (WordsHold (Clear (Lp.owner ref t) a)) root := by
  intro code initial
  have entry := (hist.executions_run_entered root (List.mem_flatMap_of_mem recorded inBlock)).2
  have safe := guarded code entry
  refine ⟨safe, ?_⟩
  by_cases kept : succeeded root.settled = true
  · have frm : Tracked root (blockDid block) (rootNode root) :=
      ⟨visitIn_self _, everywhere_of_keptRoot inBlock kept, _, _, _, root_mem_blockDid inBlock kept,
        (Frame.enterWith_run root.entered).2.1.symm, kept⟩
    exact (place_carry_root (rules forks recorded inBlock code safe apart absent) Posm.code_size_ne
      root (code _ (List.mem_singleton_self _)) frm initial).1
  · have failed : Frame.settlementCommits root.frame root.outcome = false := by
      rw [← succeeded_bind_settle]
      exact Bool.eq_false_iff.mpr kept
    rw [settledWorld_of_not_commits failed]
    exact initial

/-! ## Where an owner's operator came from

Fix the owner at the reading. At a fresh deployment all the operator bits
are clear. A later set bit requires a successful direct grant from that
owner or an accepted permit naming the same owner and operator.
-/

variable {j r : Nat}

private theorem initial {s : State} (fresh : FreshPosm s)
    (apart : PosmSlotsApart hist ref t a []) :
    WordsHold (Clear (Lp.owner ref t) a) (s.get Posm.addr).storage := by
  have watched : Posm.operatorPre (Lp.owner ref t) a ∈ watchedPre ref t a := by
    simp only [watchedPre, Posm.listedPre, Posm.tokenPreimages, List.mem_append, List.mem_cons, true_or, or_true]
  have outside : ∀ n < Posm.plainSlots, operatorSlot (Lp.owner ref t) a ≠ n :=
    (hashSlotsApart_of_spacing apart.1 apart.2
      (fun x (hx : x ∈ watchedPre ref t a) => List.mem_append_right _ hx)).2 _ watched 0 (by decide)
  let key := operatorSlot (Lp.owner ref t) a
  have word : key.toU256.toNat = key := U256.toNat_toU256_of_lt (Nat.mod_lt _ (by decide))
  have empty := fresh.2 key.toU256
  rw [word] at empty
  rcases empty with h | h | h | h
  · exact (outside Posm.nameSlot (by decide) h).elim
  · exact (outside Posm.symbolSlot (by decide) h).elim
  · exact (outside Posm.nextTokenIdSlot (by decide) h).elim
  · change bits ((s.getStorage Posm.addr).get key.toU256).toNat 0 8 = 0
    rw [h]
    rfl

/-- With no grant, each block from the fresh reading through the last
observed one preserves the cleared bit. -/
theorem remainsClear (forks : UnderManagerForks hist) (fresh : PosmFreshAtBlockEnd hist j)
    (apart : PosmSlotsApart hist ref t a [])
    (absent : NoGrant (Lp.owner ref t) a (didAfter hist j r))
    (i : Nat) (inside : i < hist.runs.length) (lower : j ≤ i) (upper : i ≤ r) :
    CodesHeld [Posm.addr] (fun _ => Posm.code) hist.runs[i].post.state ∧
      WordsHold (Clear (Lp.owner ref t) a) (hist.runs[i].post.state.get Posm.addr).storage := by
  induction i, lower using Nat.le_induction with
  | base =>
    obtain ⟨_, seed⟩ := fresh
    refine ⟨?_, initial seed apart⟩
    intro b hb
    rw [List.mem_singleton.mp hb]
    exact seed.1
  | succ i ge ih =>
    have prev := ih (Nat.lt_of_succ_lt inside) (by omega)
    rw [consecutive_block_boundary hist.isHistory i inside] at prev
    have recorded : hist.runs[i+1] ∈ hist.runs := List.getElem_mem _
    have no : NoGrant (Lp.owner ref t) a (everywhere (blockDid hist.runs[i+1])) :=
      fun made insideCall after seen =>
        absent made insideCall after (mem_didAfter_of_block inside (by omega) upper seen)
    have step := block_carry_of deployed (List.mem_singleton_self _) hist.runs[i+1]
      (managerForks_rules (forks _ recorded)).1 prev.1
      (fun _ inBlock => rootStep forks recorded apart no inBlock) prev.2
    exact ⟨step.1, step.2.1⟩

end OperatorHistory

/-- Every operator at the block-end reading has a grant for this exact
owner and account strictly after the fresh block and through the reading.
No assumption about ownership in intervening blocks is needed. -/
theorem operator_granted_since_deployment {hist : History} {j r : Nat}
    (inside : r < hist.runs.length) (earlier : j ≤ r)
    (forks : UnderManagerForks hist) (fresh : PosmFreshAtBlockEnd hist j)
    (t : U256) (a : Address) :
    let ref := stateWorld hist.runs[r].post.state
    PosmSlotsApart hist ref t a [] → Lp.IsOperator ref (Lp.owner ref t) a →
      ∃ made inner after, Item.call made inner after ∈ didAfter hist j r ∧
        OperatorGrant (Lp.owner ref t) a made := by
  intro ref apart isOp
  by_contra missing
  exact isOp (OperatorHistory.remainsClear forks fresh apart
    (fun made inner after seen grant => missing ⟨made, inner, after, seen, grant⟩)
    r inside earlier (Nat.le_refl r)).2

end Blanc.V4.Proof
