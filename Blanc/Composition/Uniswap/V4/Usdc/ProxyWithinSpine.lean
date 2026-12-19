import Blanc.Composition.Uniswap.V4.Usdc.ProxySuccess
import Blanc.Composition.Uniswap.V4.Usdc.ProxyWithinCount
import Blanc.Composition.Uniswap.V4.Usdc.ProxyWithinDelegate
import Blanc.Uniswap.V4.Proof.SolvencyTokenProof

/-! # Spending the transfer budget along the proxy spine -/

namespace Blanc.V4.Usdc.ProxyWithin

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.Lift Blanc.V4.Headline
open Blanc.Lift.BinaryDispatch ProxyWalk ProxySuccess Trace

private theorem delegateOp {x : Frame.Run.Node} {F : Frame.Run.Node}
    (guard : Guard F.start.context F.start.state.world x) (nonadmin : NotAdmin F)
    {op : MessageOp} (spawn : x.start.getOp = some (.next (.message op))) :
    x.start.getOp = some (.next (.message .delegatecall)) := by
  rcases guard.2.1 op spawn with call | delegate
  · rw [call] at spawn
    exact (nonadmin (guard.2.2.2.1 spawn).1).elim
  · rw [delegate] at spawn
    exact spawn

private theorem withinSpine {F : Frame.Run.Node} {data : Bytes} {out : Frame.State}
    {amount : Nat} (frm : Routed F) (proxy : F.start.context.code = PlacePoints.proxyCode)
    (who : F.start.context.recipient = usdc) (nonadmin : NotAdmin F)
    (finished : F.exit = .ok (.finished data out))
    (cross : ∀ i (c : RanAt F i), c.r.getOp = some (.next (.message .delegatecall)) →
      ∃ left last, within manager usdc managerBalance amount c.made.start
        (if succeeded c.made.result then did c.child else []) = some (left, last) ∧
        (fallTo managerBalance left last c.state.world).isSome)
    (n : Frame.Run.Node) (inside : n ∈ Frame.Run.spine F.run)
    (before : World) (budget : Nat) (prior : managerBalance before = managerBalance n.start.state.world)
    (count : (Frame.Run.spine n.run).countP isDelegate ≤ 1)
    (available : (Frame.Run.spine n.run).countP isDelegate = 0 ∨ budget = amount) :
    ∃ left last, within manager usdc managerBalance budget before (did n.run) = some (left, last) ∧
      managerBalance last = managerBalance out.world := by
  generalize lenEq : (Frame.Run.spine n.run).length = size
  induction size using Nat.strong_induction_on generalizing n before budget with
  | ind size ih =>
    have enter := fall_unchanged prior budget
    have guard := proxy_frame proxy frm.fresh n inside
    have noStore : n.start.getOp ≠ some (.next (.plain .sstore)) :=
      fun op => nonadmin (guard.2.2.1 op).1
    have code : (n.start.state.world.state.get usdc).code.size ≠ 0 := by
      change (n.start.state.world.state.getCode usdc).size ≠ 0
      rw [(frm.codes.spine inside).proxy]
      exact ProxyCarry.code_size_ne
    have atExit := (spine_exit_eq (F := F) inside).trans finished
    have tailSubset {nx : Frame.Run.Node} (next : n.parentNext = some nx) :
        nx ∈ Frame.Run.spine F.run := by
      apply (spine_suffix_of_mem inside).subset
      rw [spine_of_parentNext_some next]
      exact List.mem_cons_of_mem _ (spine_self_mem nx)
    have tailCount {nx : Frame.Run.Node} (next : n.parentNext = some nx) :
        (Frame.Run.spine nx.run).countP isDelegate ≤ (Frame.Run.spine n.run).countP isDelegate := by
      rw [spine_of_parentNext_some next, List.countP_cons]
      split <;> omega
    have follow {nx : Frame.Run.Node} (next : n.parentNext = some nx) (w : World) (fuel : Nat)
        (same : managerBalance w = managerBalance nx.start.state.world)
        (fits : (Frame.Run.spine nx.run).countP isDelegate = 0 ∨ fuel = amount) :
        ∃ left last, within manager usdc managerBalance fuel w (did nx.run) = some (left, last) ∧
          managerBalance last = managerBalance out.world := by
      have shorter : (Frame.Run.spine nx.run).length < size := by
        rw [← lenEq, spine_of_parentNext_some next, List.length_cons]
        exact Nat.lt_succ_self _
      exact ih _ shorter nx (tailSubset next) w fuel same ((tailCount next).trans count) fits rfl
    have remaining {nx : Frame.Run.Node} (next : n.parentNext = some nx) :
        (Frame.Run.spine nx.run).countP isDelegate = 0 ∨ budget = amount :=
      available.imp_left fun zero => by
        have bound := tailCount next
        rw [zero] at bound
        exact Nat.eq_zero_of_le_zero bound
    rcases n with ⟨r, raw, run⟩
    cases run with
    | halt step =>
      change raw = _ at atExit
      subst raw
      refine ⟨budget, r.state.world, ?_, ?_⟩
      · rw [did, within, enter]
        change within manager usdc managerBalance budget r.state.world [] = _
        rw [within]
      exact congrArg (fun s : State => managerBalance (stateWorld s))
        (finished_step_state guard.1 step).1.symm
    | @next r pc state raw step rest =>
      let nx : Frame.Run.Node := ⟨_, raw, rest⟩
      have next : (Frame.Run.Node.mk r raw (.next step rest)).parentNext = some nx := rfl
      have same : managerBalance nx.start.state.world = managerBalance r.state.world :=
        balance_of_slot (congrArg U256.toNat (next_sload_eq (.inl code) step
          (fun store _ => (noStore store).elim)))
      obtain ⟨left, last, walked, endBalance⟩ := follow next r.state.world budget same.symm (remaining next)
      refine ⟨left, last, ?_, endBalance⟩
      rw [did, within, enter]
      exact walked
    | @callDone r f pending pc res state raw step entered returned rest =>
      let site : Frame.Run.Node := ⟨r, raw, .callDone step entered returned rest⟩
      let nx : Frame.Run.Node := ⟨_, raw, rest⟩
      have next : site.parentNext = some nx := rfl
      let made : Call := ⟨some r.context, f.message, false, f.enteredWorld, res⟩
      have other : transferBy? manager usdc made = none := transferBy?_none_of (.inr rfl)
      have entry := balance_of_slot (callDone_entry_words (n := site) rfl (a := usdc) (v1BalanceSlot manager))
      have resumed := balance_of_slot ((parentNext_done_keeps (n := site) rfl next
        (protected_of_code code)).sload_eq (v1BalanceSlot manager))
      have start : fallTo managerBalance budget r.state.world made.start = some budget :=
        fall_unchanged entry.symm budget
      have finish : fallTo managerBalance budget made.start state.world = some budget :=
        fall_unchanged (entry.trans resumed.symm) budget
      obtain ⟨left, last, walked, endBalance⟩ := follow next state.world budget rfl (remaining next)
      refine ⟨left, last, ?_, endBalance⟩
      rw [did, within, enter]
      change within manager usdc managerBalance budget r.state.world (.call made [] state.world :: did rest) = _
      simp only [within, start, other, bind, Option.bind, finish]
      exact walked
    | @callRan r f pending pc cr childExit state _ step entered child returned rest =>
      let site : Frame.Run.Node := ⟨r, raw, .callRan step entered child returned rest⟩
      let nx : Frame.Run.Node := ⟨_, raw, rest⟩
      have next : site.parentNext = some nx := rfl
      obtain ⟨i, index⟩ := List.mem_iff_getElem?.mp inside
      let c : RanAt F i := ⟨r, f, pending, pc, cr, childExit, state, raw, step, entered, child,
        returned, rest, index⟩
      obtain ⟨op, opcode, _⟩ := spawn_opcode step
      have delegate : c.r.getOp = some (.next (.message .delegatecall)) :=
        delegateOp guard nonadmin opcode
      have counted : (Frame.Run.spine site.run).countP isDelegate =
          (Frame.Run.spine nx.run).countP isDelegate + 1 := by
        rw [spine_of_parentNext_some next, List.countP_cons, isDelegate_eq.mpr delegate]
        rfl
      have unused : budget = amount := available.resolve_left (by rw [counted]; omega)
      have noMore : (Frame.Run.spine nx.run).countP isDelegate = 0 := by
        change (Frame.Run.spine site.run).countP isDelegate ≤ 1 at count
        rw [counted] at count
        omega
      have other : transferBy? manager usdc c.made = none := by
        apply transferBy?_none_of
        left
        intro ctx eq
        change some r.context = some ctx at eq
        cases Option.some.inj eq
        change (r.context.recipient == manager) = false
        have context : r.context = F.start.context := spine_context F.run c.node c.node_mem
        rw [context, who]
        exact beq_false_of_ne (by decide +kernel)
      obtain ⟨inner, last, walked, finish⟩ := cross i c delegate
      rw [← unused] at walked
      obtain ⟨fuel, fuelEq⟩ := Option.isSome_iff_exists.mp finish
      have entry := balance_of_slot ((callRan_entry_words (n := c.node) rfl code).1 (v1BalanceSlot manager))
      have start : fallTo managerBalance budget r.state.world c.made.start = some budget :=
        fall_unchanged entry.symm budget
      obtain ⟨left, last', tail, endBalance⟩ := follow next state.world fuel rfl (.inl noMore)
      refine ⟨left, last', ?_, endBalance⟩
      rw [did, within, enter]
      change within manager usdc managerBalance budget r.state.world
        (.call c.made (if succeeded c.made.result then did c.child else []) state.world :: did rest) = _
      change fallTo managerBalance inner last state.world = some fuel at fuelEq
      simp only [within, start, other, walked, bind, Option.bind, fuelEq]
      exact tail
    | callDoneEnd _ _ returned | callRanEnd _ _ _ returned =>
      change raw = _ at atExit
      have fin : Frame.rawFinished raw = true := by rw [atExit]; rfl
      rw [resumeCaller_error_rawFinished returned] at fin
      cases fin

/-- A finished proxy transfer spends only its transfer amount on the retained trace. -/
theorem proxyWithin {F : Frame.Run.Node} {made : Call} {hist : History}
    {items : List Item} {r : Address} {data : Bytes} {out : Frame.State}
    (frm : Routed F) (proxy : F.start.context.code = PlacePoints.proxyCode)
    (who : F.start.context.recipient = usdc) (nonadmin : NotAdmin F)
    (wired : UsdcWired F.start.state.world)
    (input : Input F made) (sender : sentBy made = manager)
    (selector : word made.message.context.calldata = 0xa9059cbb)
    (track : Tracks hist items F) (apart : UsdcSlotsApart hist items r)
    (finished : F.exit = .ok (.finished data out)) :
    ∃ left last, within manager usdc managerBalance (calldataWord made.message.context.calldata 1)
      F.start.state.world (did F.run) = some (left, last) ∧
      managerBalance last = managerBalance out.world :=
  withinSpine frm proxy who nonadmin finished
    (fun _ c op => delegateWithin c frm proxy who wired input sender selector op track apart)
    F (spine_self_mem F) F.start.state.world _ rfl
    (delegateCount proxy frm.fresh (by rw [finished]; rfl)) (.inr rfl)

end Blanc.V4.Usdc.ProxyWithin
