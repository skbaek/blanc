import Blanc.Chain.CallFreeKeeps
import Blanc.Lift.CallKeepSite
import Blanc.Composition.Uniswap.V4.Headline.Withdrawal
import Blanc.Composition.Uniswap.V4.Proof.WithdrawalCallList

/-! # Reading the ordered takes from the withdrawal callback's actual call list -/

namespace Blanc.V4.Headline

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.Lift Blanc.Lift.UniswapV4
open PositionManager.GasCallback
open PositionManager.GasToCall (managerWord lockKey)
open PoolManager.GasUnlock (TakeTransferCall takePostedWorld)

open Classical

/-- The headline's take selection on the committed part of a frame's raw trace. -/
noncomputable def committedTakes (items : List Item) : List CallMade :=
  (callsAmong (ownCalls (keeping (fun _ => False) items))).filter
    fun c => decide (ByPosmToManager selTake c.call)

/-- Select the position manager's calls to the manager with a given selector, after keeping
only the effects of successful calls and pruning traversal below outside recipients. -/
noncomputable def committedBy (selector : Nat) (items : List Item) : List CallMade :=
  (callsAmong (ownCalls (keeping (fun _ => False) items))).filter
    fun c => decide (ByPosmToManager selector c.call)

private theorem committed_nil (selector : Nat) : committedBy selector [] = [] := by
  rw [committedBy, keeping, ownCalls]
  rfl

private theorem committed_step (selector : Nat) (r : Frame.Running) (rest : List Item) :
    committedBy selector (.step r :: rest) = committedBy selector rest := by
  rw [committedBy, keeping, ownCalls]
  rfl

private theorem committed_call (selector : Nat) (made : Call) (inside : List Item) (after : World)
    (rest : List Item) :
    let body := if succeeded made.result then keeping (fun _ => False) inside else []
    committedBy selector (.call made inside after :: rest) =
      (if ByPosmToManager selector made then [⟨made, body, after⟩] else []) ++
      ((if Lp.Ours made.message.context ∧ succeeded made.result = true then committedBy selector inside else []) ++
        committedBy selector rest) := by
  classical
  intro body
  by_cases own : Lp.Ours made.message.context <;> by_cases ok : succeeded made.result = true <;>
    by_cases role : ByPosmToManager selector made <;>
    simp only [committedBy, keeping, ok, own, ownCalls, body, callsAmong,
      List.filterMap_cons, List.filterMap_append, List.filter_append,
      List.filter_cons, role, decide_true, decide_false, Bool.false_eq_true,
      and_true, and_false, ↓reduceIte, List.nil_append, List.cons_append]

private theorem split_call (selector : Nat) (made : Call) (inside : List Item) (after : World)
    (rest : List Item) :
    committedBy selector (.call made inside after :: rest) =
      committedBy selector [.call made inside after] ++ committedBy selector rest := by
  rw [committed_call, committed_call, committed_nil, List.append_nil, List.append_assoc]

/-- Dropping instruction records at the current depth does not affect the selected calls. -/
theorem committedBy_calls (selector : Nat) (items : List Item) :
    committedBy selector (calls items) = committedBy selector items := by
  induction items with
  | nil => rfl
  | cons item rest ih =>
    cases item with
    | step r => rw [calls, committed_step, ih]
    | call made inside after =>
      rw [calls, split_call selector made inside after (calls rest), split_call selector made inside after rest, ih]

private theorem committed_quiet {selector : Nat} {items : List Item} (quiet : CallsAre (calls items) []) :
    committedBy selector items = [] := by
  induction items with
  | nil => exact committed_nil _
  | cons item rest ih =>
    cases item with
    | step r => rw [committed_step]; exact ih quiet
    | call => exact quiet.elim

private abbrev Role := Call → List Item → Prop

/-- The selected calls retain their actual call and commit the successful take's interior.
The role itself is checked on the raw interior, which the response rules use. -/
def CommittedTakeMatches (items : List Item) (role : Call → List Item → Prop) (kept : CallMade) : Prop :=
  ∃ raw, Item.call kept.call raw kept.after ∈ items ∧ role kept.call raw ∧ kept.inside = keeping (fun _ => False) raw

private def RowSelection (select : List Item → List CallMade) (keep : Bool) (role : Role) : Prop :=
  ∀ made inside after, role made inside →
    select [.call made inside after] =
      if keep then [⟨made, keeping (fun _ => False) inside, after⟩] else []

private theorem read_selected_rows (select : List Item → List CallMade)
    (empty : select [] = []) (split : ∀ made inside after rest,
      select (.call made inside after :: rest) =
        select [.call made inside after] ++ select rest)
    {items all : List Item} {rows : List (Bool × Role)}
    (scope : ∀ c xs w, Item.call c xs w ∈ items → Item.call c xs w ∈ all) (read : ∀ row ∈ rows, RowSelection select row.1 row.2)
    (actual : CallsAre items (rows.map Prod.snd)) :
    List.Forall₂ (CommittedTakeMatches all) ((rows.filter Prod.fst).map Prod.snd)
      (select items) := by
  induction items generalizing rows with
  | nil =>
    cases rows with
    | nil => rw [empty]; exact .nil
    | cons => exact actual.elim
  | cons item rest ih =>
    cases item with
    | step => cases rows <;> exact actual.elim
    | call made inside after =>
      cases rows with
      | nil => exact actual.elim
      | cons row tail =>
        obtain ⟨keep, role⟩ := row
        obtain ⟨first, following⟩ := actual
        have head := read (keep, role) List.mem_cons_self made inside after first
        have suffix := ih (fun c xs w hi => scope c xs w (List.mem_cons_of_mem _ hi))
          (fun r hr => read r (List.mem_cons_of_mem _ hr)) following
        rw [split, head]
        cases keep with
        | false => exact suffix
        | true => exact .cons ⟨inside, scope _ _ _ List.mem_cons_self, first, rfl⟩ suffix


private abbrev ReadsAs (selector : Nat) := RowSelection (committedBy selector)

private theorem read_rows {selector : Nat} {items all : List Item} {rows : List (Bool × Role)}
    (scope : ∀ i ∈ items, i ∈ all) (read : ∀ row ∈ rows, ReadsAs selector row.1 row.2)
    (actual : CallsAre (calls items) (rows.map Prod.snd)) :
    List.Forall₂ (CommittedTakeMatches all) ((rows.filter Prod.fst).map Prod.snd)
      (committedBy selector items) := by
  rw [← committedBy_calls selector items]
  exact read_selected_rows _ (committed_nil selector) (split_call selector)
    (fun _ _ _ h => scope _ ((CallView.call_mem_calls _).mp h)) read actual

private theorem skip_leaf {selector : Nat} {role : Role}
    (skip : ∀ made inside, role made inside → ¬ ByPosmToManager selector made)
    (leaf : ∀ made inside, role made inside → CallsAre (calls inside) []) : ReadsAs selector false role := by
  classical
  intro made inside after observed
  rw [committed_call, ite_eq_right (skip _ _ observed), committed_quiet (leaf _ _ observed), committed_nil]
  simp only [ite_self, List.nil_append, Bool.false_eq_true, ↓reduceIte]

private theorem selector_four (a b c d : UInt8) (rest : Bytes) :
    calldataSelector ([a,b,c,d] ++ rest) = (Bytes.toU256 [a,b,c,d]).toNat :=
  calldataSelector_append_four (by rfl)

/-- The successful interiors of the owner's immediate take calls, in order. The
callback rows identify the manager and exclude any other call with this selector. -/
noncomputable def ownerTakes (items : List Item) : List CallMade :=
  (callsAmong (keeping (fun _ => False) items)).filter
    fun c => decide (calldataSelector c.call.message.context.calldata = selTake)

private theorem ownerTakes_split (made : Call) (inside : List Item) (after : World)
    (rest : List Item) :
    ownerTakes (.call made inside after :: rest) =
      ownerTakes [.call made inside after] ++ ownerTakes rest := by
  simp only [ownerTakes, keeping, callsAmong, List.filterMap_cons, List.filterMap_nil,
    List.filter_cons, List.filter_nil]
  split <;> rfl

private theorem owner_skip {role : Role}
    (skip : ∀ made inside, role made inside → calldataSelector made.message.context.calldata ≠ selTake) :
    RowSelection ownerTakes false role := by
  intro made inside after observed
  simp only [ownerTakes, keeping, callsAmong, List.filterMap_cons, List.filterMap_nil,
    List.filter_cons, List.filter_nil, skip _ _ observed, decide_false, Bool.false_eq_true, ↓reduceIte]

private def fundedRows (ctx : CallContext) (cur selected amount : U256) (w : World) (g d : Nat) :
    List (Bool × Role) :=
  (false, ExttloadLeaf ctx cur) ::
    (takeCalls ctx cur selected amount w (some (g,d))).map (fun role => (true, role))

private theorem read_funded_arm {ctx : CallContext} {cur selected amount : U256} {w : World} {g d : Nat} :
    ∀ row ∈ fundedRows ctx cur selected amount w g d, RowSelection ownerTakes row.1 row.2 := by
  intro row present
  rcases List.mem_cons.mp present with rfl | tail
  · apply owner_skip
    intro made inside seen
    change ExttloadLeaf _ _ made inside at seen
    rw [seen.1.2.2.2, selector_four]
    exact (by decide +kernel : (0xf135baaa : Nat) ≠ selTake)
  · by_cases zero : amount = 0
    · rw [takeCalls, ite_eq_left zero, List.map_nil] at tail
      exact (List.not_mem_nil tail).elim
    rw [takeCalls, ite_eq_right zero] at tail
    obtain rfl := List.mem_singleton.mp tail
    intro made inside after observed
    obtain ⟨⟨_, _, _, _, _, _, packet, ⟨_, ok, _⟩, _⟩, _⟩ := observed
    have selector : calldataSelector made.message.context.calldata = selTake := by
      simp only [packet, PoolManager.GasUnlock.takePacket, List.append_assoc, selector_four]
      exact (by decide +kernel : (0x0b0d9c09 : Nat) = selTake)
    simp only [ownerTakes, keeping, callsAmong, List.filterMap_cons, List.filterMap_nil,
      List.filter_cons, List.filter_nil, ok, selector, decide_true, ↓reduceIte]

/-- The funded callback's two queries and optional takes determine exactly the
immediate committed takes, including the floors granted to their payments. -/
theorem ownerTakes_of_removalRows {items : List Item} {ctx : CallContext}
    {cur0 cur1 selected high low : U256} {after middle : World} {remove : Role}
    {g0 d0 g1 d1 : Nat}
    (skip : ∀ made inside, remove made inside → calldataSelector made.message.context.calldata ≠ selTake)
    (seen : CallsAre items (remove :: takePairObservedCalls .leaf ctx cur0 cur1 selected high low
      after middle (some (g0,d0)) (some (g1,d1)))) :
    List.Forall₂ (CommittedTakeMatches items)
      (takeCalls ctx cur0 selected high after (some (g0,d0)) ++
       takeCalls ctx cur1 selected low middle (some (g1,d1))) (ownerTakes items) := by
  let rows := (false, remove) :: (fundedRows ctx cur0 selected high after g0 d0 ++
    fundedRows ctx cur1 selected low middle g1 d1)
  have read : ∀ row ∈ rows, RowSelection ownerTakes row.1 row.2 := by
    intro row present
    rcases List.mem_cons.mp present with rfl | rest
    · exact owner_skip skip
    rcases List.mem_append.mp rest with left | right
    · exact read_funded_arm row left
    · exact read_funded_arm row right
  have actual : CallsAre items (rows.map Prod.snd) := by
    by_cases hi : high = 0 <;> by_cases lo : low = 0 <;>
      simpa only [rows, fundedRows, takePairObservedCalls, QueryObservation.leaf, takeCalls, hi, lo,
        ↓reduceIte, List.cons_append, List.nil_append, List.map_cons, List.map_nil] using seen
  have result := read_selected_rows ownerTakes (by rw [ownerTakes, keeping]; rfl) ownerTakes_split
    (all := items) (fun _ _ _ h => h) read actual
  by_cases hi : high = 0 <;> by_cases lo : low = 0 <;>
    simpa only [rows, fundedRows, takeCalls, hi, lo, ↓reduceIte, List.cons_append, List.nil_append,
      List.filter_cons, List.filter_nil, List.map_cons, List.map_nil, Bool.false_eq_true] using result

private theorem query_skipped {selector : Nat} (different : (0xf135baaa : Nat) ≠ selector)
    (ctx : CallContext) (cur : U256) : ReadsAs selector false (ExttloadLeaf ctx cur) := by
  apply skip_leaf _ (fun _ _ h => h.2)
  intro made inside seen role
  have sel := role.2.2
  rw [seen.1.2.2.2, selector_four] at sel
  exact different sel

private theorem transfer_skipped {selector : Nat} {ctx : CallContext} {cur selected amt : U256}
    {posted : World} (managerCtx : ctx.recipient = manager)
    (outside : ∀ made inside, TakeTransferCall ctx cur selected amt posted made inside →
      ¬ Lp.Ours made.message.context) : ReadsAs selector false (TakeTransferCall ctx cur selected amt posted) := by
  classical
  intro made inside after seen
  have skip : ¬ ByPosmToManager selector made := by
    rintro ⟨⟨source, sender, posm⟩, _⟩
    have eq := Option.some.inj (sender.symm.trans seen.2.1)
    exact (by decide +kernel : Posm.addr ≠ manager) (posm.1.symm.trans (eq ▸ managerCtx))
  rw [committed_call, ite_eq_right skip, ite_eq_right (fun h => outside _ _ seen h.1), committed_nil]
  rfl

private theorem take_reads {selector : Nat} {keep : Bool} {ctx : CallContext}
    {cur selected amount : U256} {w : World} (posm : selTake = selector → Lp.RunsPosm ctx)
    (includeTake : selTake = selector ↔ keep = true)
    (outside : ∀ cr : CallContext, cr.recipient = (if cur.toAddress = 0 then selected.toAddress else cur.toAddress) →
      ¬ Lp.Ours cr) : ReadsAs selector keep (TakeCall ctx cur selected amount w) := by
  classical
  intro made inside after seen
  obtain ⟨sender, _, _, _, managerAt, _, packet, ⟨_, ok, _, _⟩, payment⟩ := seen
  have mgr := managerAt.trans managerWord_toAddress
  have packetSelector : calldataSelector made.message.context.calldata = selTake := by
    simp only [packet, PoolManager.GasUnlock.takePacket, List.append_assoc, selector_four]
    exact (by decide +kernel : (0x0b0d9c09 : Nat) = selTake)
  have role : ByPosmToManager selector made ↔ keep = true :=
    ⟨fun selectedRole => includeTake.mp (packetSelector.symm.trans selectedRole.2.2),
      fun yes => ⟨⟨ctx, sender, posm (includeTake.mpr yes)⟩, mgr, packetSelector.trans (includeTake.mpr yes)⟩⟩
  let transfer := TakeTransferCall made.message.context cur.toAddress.toU256 selected.toAddress.toU256
    amount (takePostedWorld w managerWord.toAddress (currencyDeltaKey ctx cur))
  have reads : ReadsAs selector false transfer := by
    apply transfer_skipped mgr
    intro c xs h
    apply outside
    have branch := h.2.2.2.2
    by_cases isEth : cur.toAddress = 0
    · rw [ite_eq_left isEth]
      rw [isEth, ite_eq_left (by decide +kernel : (0 : Address).toU256 = (0 : U256))] at branch
      exact branch.1.trans (toAddress_toU256 _)
    · rw [ite_eq_right isEth]
      have word : cur.toAddress.toU256 ≠ (0 : U256) := fun eq => isEth (Address.toU256_inj eq)
      rw [ite_eq_right word] at branch
      exact branch.1.trans (toAddress_toU256 _)
  have none := read_rows (selector := selector) (rows := [(false, transfer)]) (items := inside)
    (fun i hi => hi : ∀ i ∈ inside, i ∈ inside)
    (fun row hr => by cases List.mem_singleton.mp hr; exact reads) payment
  have empty : committedBy selector inside = [] := List.forall₂_nil_left_iff.mp none
  rw [committed_call, propext role, ok, empty, committed_nil]
  simp only [ite_self, ↓reduceIte, List.append_nil]

private def armRows (keepTake : Bool) (ctx : CallContext) (cur selected amount : U256) (w : World) :
    List (Bool × Role) :=
  (false, ExttloadLeaf ctx cur) :: (if amount = 0 then [] else [(keepTake, TakeCall ctx cur selected amount w)])

private theorem read_arm {selector : Nat} {keepTake : Bool} {ctx : CallContext}
    {cur selected amount : U256} {w : World} (posm : selTake = selector → Lp.RunsPosm ctx)
    (skipQuery : (0xf135baaa : Nat) ≠ selector) (includeTake : selTake = selector ↔ keepTake = true)
    (outside : ∀ cr : CallContext, cr.recipient = (if cur.toAddress = 0 then selected.toAddress else cur.toAddress) →
      ¬ Lp.Ours cr) :
    ∀ row ∈ armRows keepTake ctx cur selected amount w, ReadsAs selector row.1 row.2 := by
  intro row present
  rcases List.mem_cons.mp present with rfl | tail
  · exact query_skipped skipQuery ctx cur
  · by_cases zero : amount = 0
    · rw [ite_eq_left zero] at tail
      exact (List.not_mem_nil tail).elim
    · rw [ite_eq_right zero] at tail
      exact List.mem_singleton.mp tail ▸ take_reads posm includeTake outside

private theorem armRows_roles (keep : Bool) (ctx : CallContext) (cur0 cur1 selected high low : U256)
    (after middle : World) :
    (armRows keep ctx cur0 selected high after ++ armRows keep ctx cur1 selected low middle).map Prod.snd =
      takePairObservedCalls .leaf ctx cur0 cur1 selected high low after middle := by
  by_cases hi : high = 0 <;> by_cases lo : low = 0 <;>
    simp only [armRows, takePairObservedCalls, QueryObservation.leaf, takeCalls, hi, lo, ↓reduceIte,
      List.cons_append, List.nil_append, List.map_cons, List.map_nil]

/-- From the removal, the two lookup rows and the conditional takes, select the actual
 take messages and their committed interiors. A lookup or removal contains no calls.
 The take's own transfer is outside, so its nested behavior is unrestricted. -/
theorem committedTakes_of_removalRows {items : List Item} {ctx : CallContext}
    {cur0 cur1 selected high low : U256} {after middle : World} {remove : Call → List Item → Prop}
    (posm : Lp.RunsPosm ctx)
    (removalSelector : ∀ made inside, remove made inside → ¬ ByPosmToManager selTake made)
    (removalLeaf : ∀ made inside, remove made inside → CallsAre (calls inside) [])
    (outside0 : ∀ cr : CallContext, cr.recipient = (if cur0.toAddress = 0 then selected.toAddress else cur0.toAddress) →
      ¬ Lp.Ours cr)
    (outside1 : ∀ cr : CallContext, cr.recipient = (if cur1.toAddress = 0 then selected.toAddress else cur1.toAddress) →
      ¬ Lp.Ours cr)
    (seen : CallsAre (calls items) (remove :: takePairObservedCalls .leaf ctx cur0 cur1 selected high low after middle)) :
    List.Forall₂ (CommittedTakeMatches items) (takeCalls ctx cur0 selected high after ++ takeCalls ctx cur1 selected low middle)
      (committedTakes items) := by
  let rows := (false, remove) :: (armRows true ctx cur0 selected high after ++ armRows true ctx cur1 selected low middle)
  have read : ∀ row ∈ rows, ReadsAs selTake row.1 row.2 := by
    intro row present
    rcases List.mem_cons.mp present with rfl | tail
    · exact skip_leaf removalSelector removalLeaf
    · have skipQuery : (0xf135baaa : Nat) ≠ selTake := by decide +kernel
      rcases List.mem_append.mp tail with first | second
      · exact read_arm (fun _ => posm) skipQuery (iff_of_true rfl rfl) outside0 row first
      · exact read_arm (fun _ => posm) skipQuery (iff_of_true rfl rfl) outside1 row second
  have actual : CallsAre (calls items) (rows.map Prod.snd) := by
    simpa only [rows, List.map_cons, armRows_roles] using seen
  have result := read_rows (fun i hi => hi : ∀ i ∈ items, i ∈ items) read actual
  change List.Forall₂ _ _ (committedBy selTake items)
  by_cases hi : high = 0 <;> by_cases lo : low = 0 <;>
    simpa only [rows, armRows, takeCalls, hi, lo, ↓reduceIte, List.cons_append, List.nil_append,
      List.filter_cons, List.filter_nil, List.map_cons, List.map_nil, Bool.false_eq_true] using result

private theorem keeps_callFree {items : List Item} (quiet : CallsAre (calls items) []) :
    keeping (fun _ => False) items = items := by
  induction items with
  | nil => rw [keeping]
  | cons item tail ih =>
    cases item with
    | step => rw [keeping, ih quiet]
    | call => exact quiet.elim

private theorem noRole_of_skipped {selector : Nat} {role : Role} (skip : ReadsAs selector false role)
    {made : Call} {inside : List Item} {after : World} (obs : role made inside)
    (selected : ByPosmToManager selector made) : False := by
  have absent := skip made inside after obs
  rw [committed_call, ite_eq_left selected, List.cons_append] at absent
  simp only [Bool.false_eq_true, ↓reduceIte, List.cons_ne_nil] at absent

/-- A reached modification in the callback's raw call list is the only committed modification.
The removal's call-free body is kept verbatim. Each take visits its outside transfer and does
not traverse the transfer's interior, which may re-enter either protocol contract. -/
theorem committedRemoval_of_rows {items : List Item} {ctx : CallContext}
    {cur0 cur1 selected high low : U256} {after middle : World} {remove : Call → List Item → Prop}
    {removal : CallMade}
    (removalLeaf : ∀ made inside, remove made inside → CallsAre (calls inside) [])
    (removalSucceeded : ∀ made inside, remove made inside → succeeded made.result = true)
    (outside0 : ∀ cr : CallContext, cr.recipient = (if cur0.toAddress = 0 then selected.toAddress else cur0.toAddress) →
      ¬ Lp.Ours cr)
    (outside1 : ∀ cr : CallContext, cr.recipient = (if cur1.toAddress = 0 then selected.toAddress else cur1.toAddress) →
      ¬ Lp.Ours cr)
    (seen : CallsAre (calls items) (remove :: takePairObservedCalls .leaf ctx cur0 cur1 selected high low after middle))
    (present : Item.call removal.call removal.inside removal.after ∈ calls items)
    (role : ByPosmToManager selModifyLiquidity removal.call) :
    committedBy selModifyLiquidity items = [removal] := by
  let rows := armRows false ctx cur0 selected high after ++ armRows false ctx cur1 selected low middle
  have read : ∀ row ∈ rows, ReadsAs selModifyLiquidity row.1 row.2 := by
    intro row member
    have skipQuery : (0xf135baaa : Nat) ≠ selModifyLiquidity := by decide +kernel
    have different : selTake ≠ selModifyLiquidity := by decide +kernel
    have skipTake : selTake = selModifyLiquidity ↔ (false : Bool) = true :=
      iff_of_false different (by decide)
    rcases List.mem_append.mp member with first | second
    · exact read_arm (fun eq => (different eq).elim) skipQuery skipTake outside0 row first
    · exact read_arm (fun eq => (different eq).elim) skipQuery skipTake outside1 row second
  have discarded : ∀ row ∈ rows, row.1 = false := by
    rintro ⟨keep, row⟩ mem
    simp only [rows, armRows, List.cons_append, List.mem_cons, List.mem_append] at mem
    rcases mem with head | first | head | second
    · exact congrArg Prod.fst head
    · by_cases hi : high = 0
      · rw [ite_eq_left hi] at first; exact (List.not_mem_nil first).elim
      · rw [ite_eq_right hi, List.mem_singleton] at first
        exact congrArg Prod.fst first
    · exact congrArg Prod.fst head
    · by_cases lo : low = 0
      · rw [ite_eq_left lo] at second; exact (List.not_mem_nil second).elim
      · rw [ite_eq_right lo, List.mem_singleton] at second
        exact congrArg Prod.fst second
  rw [← committedBy_calls selModifyLiquidity items]
  have typed : CallsAre (calls items) (remove :: rows.map Prod.snd) := by
    simpa only [rows, armRows_roles] using seen
  generalize shape : calls items = active at typed present ⊢
  cases active with
  | nil => exact typed.elim
  | cons first tail =>
    cases first with
    | step => exact typed.elim
    | call made inside resumed =>
      obtain ⟨first, remaining⟩ := typed
      rcases List.mem_cons.mp present with same | later
      · cases removal with
        | mk mc mi ma =>
          cases same
          have filtered : rows.filter Prod.fst = [] := by
            apply List.filter_eq_nil_iff.mpr
            intro row mem
            rw [discarded row mem]
            decide
          have callsOnly : calls tail = tail := by
            have fixed : ∀ {xs : List Item} {rs : List Role}, CallsAre xs rs → calls xs = xs := by
              intro xs rs h
              induction xs generalizing rs with
              | nil => rfl
              | cons it xs ih =>
                cases rs with
                | nil => cases it <;> exact h.elim
                | cons R rs =>
                  cases it with
                  | step => exact h.elim
                  | call => rw [calls, ih h.2]
            exact fixed remaining
          have none := read_rows (all := tail) (fun _ h => h) read
            (by rw [callsOnly]; exact remaining)
          rw [filtered, List.map_nil] at none
          have empty := List.forall₂_nil_left_iff.mp none
          rw [committed_call, ite_eq_left role, removalSucceeded _ _ first, keeps_callFree (removalLeaf _ _ first),
            committed_quiet (removalLeaf _ _ first), empty]
          simp only [ite_self, ↓reduceIte, List.append_nil]
      · obtain ⟨R, inRows, observed⟩ := CallsAre.row_of_mem remaining later
        obtain ⟨row, mem, rfl⟩ := List.mem_map.mp inRows
        have skip := read row mem
        rw [discarded row mem] at skip
        exact (noRole_of_skipped skip (after := removal.after) observed role).elim

private theorem first_record {items : List Item} {role : Role} {tail : List Role}
    (seen : CallsAre items (role :: tail)) :
    ∃ c : CallMade, Item.call c.call c.inside c.after ∈ items ∧ role c.call c.inside := by
  cases items with
  | nil => exact seen.elim
  | cons item rest =>
    cases item with
    | step => exact seen.elim
    | call made inside after => exact ⟨⟨made, inside, after⟩, List.mem_cons_self, seen.1⟩

/-- A destination distinct from both protocol addresses is outside their own calls. -/
theorem outside_at {a : Address} (managerApart : a ≠ manager) (posmApart : a ≠ Posm.addr)
    {cr : CallContext} (atAddress : cr.recipient = a) : ¬ Lp.Ours cr := by
  rintro (m | p)
  · exact managerApart (atAddress.symm.trans m.1)
  · exact posmApart (atAddress.symm.trans p.1)

/-- **The take pays `recipient` for the request's recipient word `rword`.** `recipient` is neither
contract nor `1` or `2`; and `rword` names it plainly, or is `1` (`ActionConstants.MSG_SENDER`,
which the position manager's `_mapRecipient` reads as `msgSender()`, the address in its lock
word) while `locker recipient` says the lock holds `recipient` where the take reads it. -/
def Lp.RecipientResolves (locker : Address → Prop) (rword recipient : Address) : Prop :=
  Lp.Admits recipient ∧ (rword = recipient ∨ rword = 1 ∧ locker recipient)

/-- A plain word resolves to itself, whatever the lock holds. -/
theorem Lp.RecipientResolves.plain {locker : Address → Prop} {r : Address} (admitted : Lp.Admits r) :
    Lp.RecipientResolves locker r r :=
  ⟨admitted, .inl rfl⟩

/-- A resolution under one reading of the lock holds under any weaker one. -/
theorem Lp.RecipientResolves.mono {locker locker' : Address → Prop} {rword recipient : Address}
    (paid : Lp.RecipientResolves locker rword recipient) (weaker : locker recipient → locker' recipient) :
    Lp.RecipientResolves locker' rword recipient :=
  ⟨paid.1, paid.2.imp id fun named => ⟨named.1, weaker named.2⟩⟩

/-- **The position manager's lock holds `r` in `w`**, and the position manager is protected there
(it has a nonce or code). -/
def Lp.HoldsLock (r : Address) (w : World) : Prop :=
  (w.transientStorage.getD Posm.addr .empty).get lockKey = r.toU256 ∧ w.state.Protected Posm.addr

/-- **The lock holds `r` where each of the position manager's `modifyLiquidity` calls in `items`
starts.** -/
def Lp.LockedForRemovals (items : List Item) (r : Address) : Prop :=
  ∀ c : CallMade, Item.call c.call c.inside c.after ∈ items →
    ByPosmToManager selModifyLiquidity c.call → Lp.HoldsLock r c.call.start

/-- A list whose calls at its own level are exactly none has no call item. -/
theorem CallView.NoCallItems.of_callsAre_nil {items : List Item}
    (quiet : CallView.CallsAre (CallView.calls items) []) : CallView.NoCallItems items := by
  intro made inside after seen
  induction items with
  | nil => exact List.not_mem_nil seen
  | cons item rest ih =>
    cases item with
    | step before =>
      exact ih quiet (by
        rcases List.mem_cons.mp seen with same | later
        · cases same
        · exact later)
    | call m i a => exact quiet.elim

/-- **A call-free removal keeps the position manager's account**: the removal's call item is the
child's, with its code run; its message is the child's and goes to the manager; its calls at its
own level are exactly none; it succeeds in `after`; and the position manager is protected where
its code starts. Then the position manager's storage, transient storage, code and nonce read at
`after` as where the removal starts (`callFree_frame_keeps_account`). -/
theorem Lp.posmKept_of_callFreeRemoval {made : Call} {inside : List Item} {child : Frame}
    {output : Bytes} {gas : Nat} {meter : StateGasMeter} {after : World} {sub : Substate} {trail : Trail}
    (item : CallItemOf child made inside) (ran : made.ranCode = true)
    (message : made.message = child.message)
    (toManager : made.message.context.recipient = manager)
    (quiet : CallView.CallsAre (CallView.calls inside) [])
    (prot : made.start.state.Protected Posm.addr)
    (success : made.result = .ok (.success output gas meter after sub trail)) :
    AccountKept Posm.addr made.start after := by
  rcases item with ⟨notRan, _⟩ | ⟨_, cr, raw, c, entered, start, result, contents⟩
  · rw [ran] at notRan; cases notRan
  · have noCalls : CallView.NoCallItems (tried c) := by
      rw [← contents]; exact CallView.NoCallItems.of_callsAre_nil quiet
    have notPosm : child.message.context.recipient ≠ Posm.addr := by
      rw [← message, toManager]; decide +kernel
    rw [start] at prot ⊢
    exact callFree_frame_keeps_account entered c noCalls notPosm prot (result.symm.trans success)

/-- The removal call a callback's rows begin with is the position manager's `modifyLiquidity`. -/
theorem withdrawalCallback_headRole {running : Frame.Running} {e : Frame.Run.End}
    (run : Frame.Run running e) (posm : Lp.RunsPosm running.context) {removal : CallMade}
    {C : CallContext} {W : World} {s : Frame.State} {v : Vals} {L acc : Nat}
    (atCall : Item.call removal.call removal.inside removal.after ∈ calls (tried run))
    (message : removal.call.message = (modifyChild C W s v L acc).message) :
    ByPosmToManager selModifyLiquidity removal.call := by
  refine ⟨⟨running.context, caller_of_mem_calls_tried run atCall, posm⟩, ?_, ?_⟩
  · rw [message]
    exact managerWord_toAddress
  · rw [message]
    change calldataSelector (modifyCalldata _) = selModifyLiquidity
    simp only [modifyCalldata, List.append_assoc, selector_four]
    decide +kernel

/-- The deployed callback packet decodes to its two currencies. -/
theorem withdrawalCallback_currencyWords {min0 min1 : Nat} {C : CallContext} {W : World} {t : U256}
    {x : Nat} {rword c0 token : Address} (packet : C.calldata =
      Lp.callbackCalldataWith t x min0 min1 (Lp.currency W t 0) (Lp.currency W t 1) rword)
    (currency0 : Lp.currency W t 0 = c0) (currency : Lp.currency W t 1 = token) :
    PoolManager.GasModify.cw C 0x224 = c0.toU256 ∧ PoolManager.GasModify.cw C 0x244 = token.toU256 := by
  refine ⟨?_, ?_⟩
  · change Bytes.toU256 (C.calldata.sliceD (U256.toNat 0x224) 32 0) = _
    rw [packet, Lp.callback_wordWith t x min0 min1 _ _ rword 0x224 17 (Lp.currency W t 0).toU256 (by decide +kernel) rfl,
      currency0]
  · change Bytes.toU256 (C.calldata.sliceD (U256.toNat 0x244) 32 0) = _
    rw [packet, Lp.callback_wordWith t x min0 min1 _ _ rword 0x244 18 (Lp.currency W t 1).toU256 (by decide +kernel) rfl, currency]

/-- The take's resolver maps the deployed callback packet's recipient word to the recipient the
take pays: the word itself if it names an admitted recipient plainly, or, for the sender's alias
`1`, the address in the position manager's lock word where the take reads it. -/
theorem withdrawalCallback_takeRecipient {min0 min1 : Nat} {C : CallContext} {after : World}
    {t : U256} {x : Nat} {c0 c1 rword recipient : Address}
    (packet : C.calldata = Lp.callbackCalldataWith t x min0 min1 c0 c1 rword)
    (paid : Lp.RecipientResolves
      (fun r => (after.transientStorage.getD C.recipient .empty).get lockKey = r.toU256) rword recipient) :
    takePairRecipient C after (PoolManager.GasModify.cw C 0x264) = recipient.toU256 := by
  have raw : PoolManager.GasModify.cw C 0x264 = rword.toU256 := by
    change Bytes.toU256 (C.calldata.sliceD (U256.toNat 0x264) 32 0) = _
    rw [packet]
    exact Lp.callback_wordWith t x min0 min1 _ _ rword 0x264 19 _ (by decide +kernel) rfl
  rw [raw]
  unfold takePairRecipient
  obtain ⟨admitted, plain | ⟨one, lock⟩⟩ := paid
  · subst plain
    change (if rword.toU256.and addrMask = 1 then _ else if rword.toU256.and addrMask = 2 then _ else _) = _
    have one : rword.toU256 ≠ 1 := fun eq => admitted.2.2.1 (Address.toU256_inj eq)
    have two : rword.toU256 ≠ 2 := fun eq => admitted.2.2.2 (Address.toU256_inj eq)
    rw [and_mask160_addr, ite_eq_right one, ite_eq_right two]
  · subst one
    change (if (1 : Address).toU256.and addrMask = 1 then _ else _) = _
    rw [ite_eq_left (show (1 : Address).toU256.and addrMask = 1 by decide +kernel)]
    exact lock

/-- The deployed callback packet decodes to its two currencies and the recipient the take pays
(`withdrawalCallback_takeRecipient`). -/
theorem withdrawalCallback_paymentWords {min0 min1 : Nat} {C : CallContext} {W after : World} {t : U256} {x : Nat}
    {rword recipient token : Address} (packet : C.calldata =
      Lp.callbackCalldataWith t x min0 min1 (Lp.currency W t 0) (Lp.currency W t 1) rword)
    (paid : Lp.RecipientResolves
      (fun r => (after.transientStorage.getD C.recipient .empty).get lockKey = r.toU256) rword recipient)
    (native : Lp.currency W t 0 = 0) (currency : Lp.currency W t 1 = token) :
    PoolManager.GasModify.cw C 0x224 = 0 ∧ PoolManager.GasModify.cw C 0x244 = token.toU256 ∧
      takePairRecipient C after (PoolManager.GasModify.cw C 0x264) = recipient.toU256 :=
  ⟨(withdrawalCallback_currencyWords packet native currency).1.trans (by decide +kernel),
    (withdrawalCallback_currencyWords packet native currency).2,
    withdrawalCallback_takeRecipient packet paid⟩

/-- **The recipient a callback's takes pay**, read from its rows: the take's resolver maps the
request's word to `recipient`. For the sender's alias, the lock word the take reads is where the
removal returned; the removal makes no call and runs at the manager, so the position manager's lock
word there is the one where the removal started, which holds `recipient`. -/
theorem withdrawalCallback_rowsRecipient {min0 min1 : Nat} {running : Frame.Running} {e : Frame.Run.End}
    (run : Frame.Run running e) {W : World} {a rword recipient : Address} {t : U256} {x : Nat}
    {site : Frame.Running} {access : Nat} {after middle : World} {delta fees : U256}
    {firstFloors secondFloors : Option (Nat × Nat)}
    (posm : Lp.RunsPosm running.context)
    (rows : Lp.WithdrawalCallbackRows W a t x min0 min1 rword site access after middle delta fees
      (calls (tried run)) firstFloors secondFloors)
    (paid : Lp.RecipientResolves (Lp.LockedForRemovals (calls (tried run))) rword recipient) :
    takePairRecipient site.context after (PoolManager.GasModify.cw site.context 0x264) =
      recipient.toU256 := by
  obtain ⟨packet, seen⟩ := rows
  obtain ⟨removal, atCall, actual⟩ := first_record seen
  have ctx : site.context = running.context :=
    Option.some.inj (actual.1.1.symm.trans (caller_of_mem_calls_tried run atCall))
  have role := withdrawalCallback_headRole run posm atCall actual.1.2.1
  have atLock : Lp.RecipientResolves
      (fun r => (after.transientStorage.getD site.context.recipient .empty).get lockKey = r.toU256)
      rword recipient := by
    refine paid.mono fun locked => ?_
    obtain ⟨held, prot⟩ := locked removal atCall role
    obtain ⟨gas, meter, sub, trail, result⟩ := actual.2.2.2
    have kept := Lp.posmKept_of_callFreeRemoval actual.1.2.2 actual.2.1 actual.1.2.1 role.2.1
      actual.2.2.1 prot result
    rw [ctx, posm.1, kept.transient]
    exact held
  exact withdrawalCallback_takeRecipient packet atLock

/-- Read the committed ETH/token takes directly from the running position manager's withdrawal
callback. The removal call and its two-word reply are the ones in that same trace. Execution
determines the sender and the order, including either or both zero-credit skips. The takes pay
the recipient the request's word resolves to (`paid`). Currency 0 is ether or a token apart from
both contracts (`apart0`). -/
theorem withdrawalCallback_removalAndTakesWith {min0 min1 : Nat} {firstOK middleOK : World → Prop}
    {running : Frame.Running} {e : Frame.Run.End} (run : Frame.Run running e)
    {W : World} {a rword recipient c0 token : Address} {t : U256} {x : Nat}
    (posm : Lp.RunsPosm running.context)
    (paid : Lp.RecipientResolves (Lp.LockedForRemovals (calls (tried run))) rword recipient)
    (currency0 : Lp.currency W t 0 = c0) (currency : Lp.currency W t 1 = token)
    (apart0 : c0 ≠ 0 → c0 ≠ manager ∧ c0 ≠ Posm.addr)
    (erc20 : token ≠ 0) (apart : token ≠ manager ∧ token ≠ Posm.addr)
    (recorded : Lp.WithdrawalCallbackCallsWith firstOK middleOK W a t x min0 min1 rword (calls (tried run))) :
    ∃ (removal : CallMade) (after middle : World) (delta fees : U256),
      firstOK after ∧ middleOK middle ∧ Item.call removal.call removal.inside removal.after ∈ calls (tried run) ∧
      removal.call.caller = some running.context ∧
      ByPosmToManager selModifyLiquidity removal.call ∧
      (∃ gas meter sub trail, removal.call.result =
        .ok (.success (delta.toBytes ++ fees.toBytes) gas meter after sub trail)) ∧
      List.Forall₂ (CommittedTakeMatches (tried run))
        (takeCalls running.context c0.toU256 recipient.toU256 (delta.arithmeticShiftRight 128) after ++
          takeCalls running.context token.toU256 recipient.toU256 (U256.signextend 0xf delta) middle)
        (committedTakes (tried run)) := by
  obtain ⟨site, access, after, middle, delta, fees, firstChecked, checked, rows⟩ := recorded
  have chosenWord := withdrawalCallback_rowsRecipient run posm rows paid
  obtain ⟨packet, seen⟩ := rows
  obtain ⟨removal, atCall, actual⟩ := first_record seen
  have caller := caller_of_mem_calls_tried run atCall
  have ctx : site.context = running.context := Option.some.inj (actual.1.1.symm.trans caller)
  let C := site.context
  let w0 := PoolManager.GasModify.cw C 0x224
  let w1 := PoolManager.GasModify.cw C 0x244
  let chosen := takePairRecipient C after (PoolManager.GasModify.cw C 0x264)
  obtain ⟨word0, word1⟩ := withdrawalCallback_currencyWords packet currency0 currency
  change w0 = c0.toU256 at word0
  change w1 = token.toU256 at word1
  change chosen = recipient.toU256 at chosenWord
  have taken := committedTakes_of_removalRows (ctx := C) (cur0 := w0) (cur1 := w1) (selected := chosen)
    (by change Lp.RunsPosm site.context; rw [ctx]; exact posm) (fun made inside row take => by
      have selector := take.2.2
      rw [row.1.2.1] at selector
      change calldataSelector (modifyCalldata _) = selTake at selector
      simp only [modifyCalldata, List.append_assoc, selector_four] at selector
      exact (by decide +kernel : (0x5a6bcfda : Nat) ≠ selTake) selector)
    (fun _ _ row => row.2.2.1)
    (fun cr dest => by
      rw [word0, toAddress_toU256] at dest
      by_cases ether : c0 = 0
      · rw [ite_eq_left ether, chosenWord, toAddress_toU256] at dest
        exact outside_at paid.1.1 paid.1.2.1 dest
      · rw [ite_eq_right ether] at dest
        exact outside_at (apart0 ether).1 (apart0 ether).2 dest)
    (fun cr dest => by
      rw [word1, toAddress_toU256, ite_eq_right erc20] at dest
      exact outside_at apart.1 apart.2 dest) seen
  rw [word0, word1, chosenWord, show C = running.context from ctx] at taken
  exact ⟨removal, after, middle, delta, fees, firstChecked, checked, atCall, caller,
    withdrawalCallback_headRole run posm atCall actual.1.2.1, actual.2.2.2, taken⟩

/-- The removal and ordered takes of a callback recorded without a checkpoint condition. -/
theorem withdrawalCallback_removalAndTakes {min0 min1 : Nat} {running : Frame.Running} {e : Frame.Run.End} (run : Frame.Run running e)
    {W : World} {a rword recipient token : Address} {t : U256} {x : Nat}
    (posm : Lp.RunsPosm running.context)
    (paid : Lp.RecipientResolves (Lp.LockedForRemovals (calls (tried run))) rword recipient)
    (native : Lp.currency W t 0 = 0) (currency : Lp.currency W t 1 = token)
    (erc20 : token ≠ 0) (apart : token ≠ manager ∧ token ≠ Posm.addr)
    (recorded : Lp.WithdrawalCallbackCalls W a t x min0 min1 rword (calls (tried run))) :
    ∃ (removal : CallMade) (after middle : World) (delta fees : U256),
      Item.call removal.call removal.inside removal.after ∈ calls (tried run) ∧
      removal.call.caller = some running.context ∧
      ByPosmToManager selModifyLiquidity removal.call ∧
      (∃ gas meter sub trail, removal.call.result =
        .ok (.success (delta.toBytes ++ fees.toBytes) gas meter after sub trail)) ∧
      List.Forall₂ (CommittedTakeMatches (tried run))
        (takeCalls running.context 0 recipient.toU256 (delta.arithmeticShiftRight 128) after ++
          takeCalls running.context token.toU256 recipient.toU256 (U256.signextend 0xf delta) middle)
        (committedTakes (tried run)) := by
  obtain ⟨removal, after, middle, delta, fees, _, _, evidence⟩ :=
    withdrawalCallback_removalAndTakesWith run posm paid native currency (fun h => (h rfl).elim) erc20 apart
      (Lp.WithdrawalCallbackCalls.withTrue recorded)
  rw [show (0 : Address).toU256 = 0 by decide +kernel] at evidence
  exact ⟨removal, after, middle, delta, fees, evidence⟩

/-- The ordered takes and the actual removal result, forgetting its selector. -/
theorem withdrawalCallback_committedTakes {min0 min1 : Nat} {running : Frame.Running} {e : Frame.Run.End} (run : Frame.Run running e)
    {W : World} {a rword recipient token : Address} {t : U256} {x : Nat}
    (posm : Lp.RunsPosm running.context)
    (paid : Lp.RecipientResolves (Lp.LockedForRemovals (calls (tried run))) rword recipient)
    (native : Lp.currency W t 0 = 0) (currency : Lp.currency W t 1 = token)
    (erc20 : token ≠ 0) (apart : token ≠ manager ∧ token ≠ Posm.addr)
    (recorded : Lp.WithdrawalCallbackCalls W a t x min0 min1 rword (calls (tried run))) :
    ∃ (removal : CallMade) (after middle : World) (delta fees : U256),
      Item.call removal.call removal.inside removal.after ∈ calls (tried run) ∧
      removal.call.caller = some running.context ∧
      (∃ gas meter sub trail, removal.call.result =
        .ok (.success (delta.toBytes ++ fees.toBytes) gas meter after sub trail)) ∧
      List.Forall₂ (CommittedTakeMatches (tried run))
        (takeCalls running.context 0 recipient.toU256 (delta.arithmeticShiftRight 128) after ++
          takeCalls running.context token.toU256 recipient.toU256 (U256.signextend 0xf delta) middle)
        (committedTakes (tried run)) := by
  obtain ⟨removal, after, middle, delta, fees, atCall, caller, _, result, taken⟩ :=
    withdrawalCallback_removalAndTakes run posm paid native currency erc20 apart recorded
  exact ⟨removal, after, middle, delta, fees, atCall, caller, result, taken⟩

end Blanc.V4.Headline
