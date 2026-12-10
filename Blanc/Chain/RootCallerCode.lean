import Blanc.Chain.CodeHistoryConstructor
import Blanc.Chain.CodeHistoryFrame
import Blanc.Chain.EtherHistoryBalance
import Blanc.Chain.SpineBridgeFacts
import Blanc.Chain.CodeHistoryTopCut
import Blanc.Chain.CodeHistoryPlaces

/-!
# An account with a nonzero nonce keeps its code at every point of a frame run

Contract-neutral (goal `blanc-uniswap-line-v1`, unit F6, the top-level caller obligation).
`frame_nonce_keeps_code` keeps the code, even empty, of an account whose nonce is nonzero at a
frame's entry, to every exit of the frame. Here the same holds at every event point of the run
(every visit and every return boundary), from the same private steps of
`Blanc/Chain/CodeHistoryConstructor.lean` (opened, not copied). A transaction's sender has a
nonzero nonce from its fee preparation on, so its code, empty or a delegation designator at
admission, is what it is at every point of the transaction's root.
-/

namespace Blanc.Chain

open Jaune

open private step_preserves_code resume_code code_after_run code_after_done spawn_from_nonce
  enterWith_world from Blanc.Chain.CodeHistoryConstructor

/-- **Every event point of a frame run keeps the code of an account with a nonzero nonce** at the
run's entry, empty code included (no forks with state gas). -/
theorem frame_events_nonce_code {r : Frame.Running} {out : Except Fault Frame.Exit}
    (t : Frame.Run r (.exit out)) {a : Address} {code : ByteArray}
    (legacy : r.context.block.rules.stateGas = none)
    (hn : (r.state.world.state.get a).nonce ≠ 0) (hc : r.state.world.state.getCode a = code)
    (path : List Nat) (kept start : Bool) (enc : List CallContext) (counter : Nat) :
    ∀ ev ∈ Frame.Run.eventsFrom t path kept start enc counter,
      ∀ b c outer, (eventPoint b c outer ev).1.world.state.getCode a = code := by
  have hout := frame_nonce_keeps_code t legacy hn hc
  cases t with
  | halt hs =>
    intro ev hm b c outer
    rw [Frame.Run.eventsFrom] at hm
    rcases List.mem_singleton.mp hm with rfl
    exact hc
  | next hs rest =>
    have hrest := frame_events_nonce_code rest legacy ((step_protects _ _ hs a).1 hn)
      ((step_preserves_code (a := a) hs : _ = _).trans hc) path kept false enc counter
    intro ev hm b c outer
    rw [Frame.Run.eventsFrom] at hm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact hc
    · exact hrest ev hm b c outer
  | callDone hs he hres rest =>
    have hresult := code_after_done legacy hn hc hs he
    obtain ⟨res, hr, hw⟩ := resumeCaller_ok_world hres
    rw [hr] at hresult
    have hcc := resume_code (f := _) ((step_preserves_code (a := a) hs : _ = _).trans hc) hresult
    have hprotected := (resumed_protects hs (.inl he) hres a).1 hn
    have hrest := frame_events_nonce_code rest legacy hprotected (hw ▸ hcc) path kept false enc
      (counter + 1)
    intro ev hm b c outer
    rw [Frame.Run.eventsFrom] at hm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact hc
    · exact hrest ev hm b c outer
  | @callRan _ f p pc cr raw s _ hs he child hres rest =>
    have hlegacy : cr.context.block.rules.stateGas = none :=
      (step_spawn_enter_context hs he).1 ▸ legacy
    obtain ⟨hprot, hdep⟩ := spawn_from_nonce legacy hn hs
    have hck : f.checkpoint.world.state.getCode a = r.state.world.state.getCode a :=
      step_preserves_code (a := a) hs
    have hccode : cr.state.world.state.getCode a = code :=
      ((enter_keeps a f hprot hdep).1 cr he).code.trans (hck.trans hc)
    have hcp := step_protects r (.spawn f p pc) hs
    have hcn : (cr.state.world.state.get a).nonce ≠ 0 :=
      ((enter_protects f hcp.2).1 cr he).1 a |>.1 ((hcp.1 a).1 hn)
    have hchildren := frame_events_nonce_code child hlegacy hcn hccode (path ++ [counter])
      (kept && Frame.settlementCommits f raw) true (r.context :: enc) 0
    have hresult := code_after_run legacy hn hc hs he
      (fun e he' hnc hcc => frame_nonce_keeps_code child hlegacy hnc hcc e he')
    obtain ⟨res, hr, hw⟩ := resumeCaller_ok_world hres
    rw [hr] at hresult
    have hnext : s.world.state.getCode a = code :=
      hw ▸ resume_code (f := f) ((step_preserves_code (a := a) hs : _ = _).trans hc) hresult
    have hprotected := (resumed_protects hs (.inr ⟨cr, raw, ⟨child⟩, he, rfl⟩) hres a).1 hn
    have hrest := frame_events_nonce_code rest legacy hprotected hnext path kept false enc
      (counter + 1)
    intro ev hm b c outer
    rw [Frame.Run.eventsFrom] at hm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact hc
    · rcases List.mem_append.mp hm with hm | hm
      · exact hchildren ev hm b c outer
      · rcases List.mem_cons.mp hm with rfl | hm
        · exact hnext
        · exact hrest ev hm b c outer
  | callDoneEnd hs he hres =>
    intro ev hm b c outer
    rw [Frame.Run.eventsFrom] at hm
    rcases List.mem_singleton.mp hm with rfl
    exact hc
  | @callRanEnd _ f _ _ cr raw _ hs he child hres =>
    have hlegacy : cr.context.block.rules.stateGas = none :=
      (step_spawn_enter_context hs he).1 ▸ legacy
    obtain ⟨hprot, hdep⟩ := spawn_from_nonce legacy hn hs
    have hck : f.checkpoint.world.state.getCode a = r.state.world.state.getCode a :=
      step_preserves_code (a := a) hs
    have hccode : cr.state.world.state.getCode a = code :=
      ((enter_keeps a f hprot hdep).1 cr he).code.trans (hck.trans hc)
    have hcp := step_protects r (.spawn f _ _) hs
    have hcn : (cr.state.world.state.get a).nonce ≠ 0 :=
      ((enter_protects f hcp.2).1 cr he).1 a |>.1 ((hcp.1 a).1 hn)
    have hchildren := frame_events_nonce_code child hlegacy hcn hccode (path ++ [counter])
      false true (r.context :: enc) 0
    intro ev hm b c outer
    rw [Frame.Run.eventsFrom] at hm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact hc
    · rcases List.mem_append.mp hm with hm | hm
      · exact hchildren ev hm b c outer
      · rcases List.mem_singleton.mp hm with rfl
        change ((exitWorld? out).getD r.state.world).state.getCode a = code
        cases h : out with
        | error => exact hc
        | ok e => cases e <;> exact hout _ h
termination_by sizeOf t

/-! ## The sender's nonce from admission to the root's entry -/

theorem validateTransaction_nonce {rules : ForkRules} {tx : Jaune.Transaction} {sender : Address}
    {r : Nat × Nat} (h : validateTransaction rules tx sender = .ok r) : tx.nonce ≠ UInt64.max := by
  intro hm
  unfold validateTransaction at h
  split at h <;> (try split at h) <;> simp only [hm, bind, Except.bind, ite_true] at h <;>
    (repeat' split at h) <;> simp_all only [reduceCtorEq]

/-- The actual admitted fee payer's nonce is below `UInt64.max`. -/
theorem transaction_admitted_sender_nonce {block : BlockContext} {s : State} {bout : BlockOutput}
    {tx : Jaune.Transaction} {index : Nat} {admitted : Transaction.Admitted}
    (h : Transaction.admit block s bout tx index = .ok admitted) :
    (s.get admitted.sender).nonce ≠ UInt64.max := by
  unfold Transaction.admit at h
  obtain ⟨_, _, h⟩ := Except.bind_eq_ok h
  obtain ⟨_, _, h⟩ := Except.bind_eq_ok h
  obtain ⟨⟨_, _⟩, hv, h⟩ := Except.bind_eq_ok h
  have hmax := validateTransaction_nonce (Except.mapError_eq_ok_iff.mp hv)
  dsimp only at h
  obtain ⟨⟨sender, _, _, _⟩, hc, h⟩ := Except.bind_eq_ok h
  dsimp only at h
  cases h
  unfold checkTransaction at hc
  obtain ⟨_, _, hc⟩ := Except.bind_eq_ok hc
  obtain ⟨_, _, hc⟩ := Except.bind_eq_ok hc
  obtain ⟨snd, _, hc⟩ := Except.bind_eq_ok hc
  dsimp only at hc
  obtain ⟨⟨_, _⟩, _, hc⟩ := Except.bind_eq_ok hc
  dsimp only at hc
  obtain ⟨⟨_, _⟩, _, hc⟩ := Except.bind_eq_ok hc
  dsimp only at hc
  obtain ⟨_, _, hc⟩ := Except.bind_eq_ok hc
  obtain ⟨_, _, hc⟩ := Except.bind_eq_ok hc
  obtain ⟨⟨⟩, hsend, hc⟩ := Except.bind_eq_ok hc
  cases hc
  have ha := Except.mapError_eq_ok_iff.mp hsend
  unfold checkTransactionSenderAccountFor at ha
  obtain ⟨_, ha, _⟩ := Except.bind_eq_ok ha
  unfold checkTransactionSenderAccount at ha
  split at ha
  · cases ha
  split at ha
  · cases ha
  rename_i hgt hlt
  simp only [gt_iff_lt, UInt64.lt_iff_toNat_lt] at hgt hlt
  show (s.get sender).nonce ≠ UInt64.max
  intro he
  apply hmax
  apply UInt64.toNat_inj.mp
  rw [← he]
  omega

/-- Fee preparation leaves the admitted sender a nonzero nonce. -/
theorem transaction_prepare_sender_nonce {block : BlockContext} {s : State}
    {admitted : Transaction.Admitted} {tx : Jaune.Transaction} {prepared : Transaction.Prepared}
    (h : Transaction.prepare block s admitted tx = .ok prepared)
    (hn : (s.get admitted.sender).nonce ≠ UInt64.max) :
    (prepared.input.checkpoint.world.state.get admitted.sender).nonce ≠ 0 := by
  unfold Transaction.prepare at h
  obtain ⟨paid, hpaid, h⟩ := Except.bind_eq_ok h
  have hsubtract : ∃ fee, (s.incrementNonce admitted.sender).subtractBalance admitted.sender fee = some paid := by
    unfold Option.toExcept at hpaid
    split at hpaid
    · cases hpaid
    · cases hpaid
      exact ⟨_, by assumption⟩
  obtain ⟨_, hfee⟩ := hsubtract
  cases h
  change (paid.get admitted.sender).nonce ≠ 0
  have hi := State.incrementNonce_get_self hn
  have hz : ((s.incrementNonce admitted.sender).get admitted.sender).nonce ≠ 0 := by
    rw [hi]; exact UInt64.add_one_ne_zero hn
  rw [(State.of_subtractBalance hfee).2, (State.setBalance_get_protected (Or.inl hz) _ _).2.2]
  exact hz

/-! ## An account that holds at most a delegation designator -/

/-- **Account `a` holds at most a designator**: a nonzero nonce, and code no longer than an
EIP-7702 delegation designator (23 bytes). A transaction's sender is such an account from its fee
preparation to the end of its root. -/
def AtMostDesignator (a : Address) (s : State) : Prop :=
  (s.get a).nonce ≠ 0 ∧ (s.getCode a).size ≤ 23

theorem AtMostDesignator.of_kept {a : Address} {w w' : World} (h : AccountKept a w w')
    (hd : AtMostDesignator a w.state) : AtMostDesignator a w'.state := by
  refine ⟨by rw [h.nonce]; exact hd.1, ?_⟩
  change (w'.state.get a).code.size ≤ 23
  rw [h.code]
  exact hd.2

theorem writeDelegation_designator {a : Address} {s : Frame.State} {authority target : Address}
    (hd : AtMostDesignator a s.world.state) (hn : (s.world.state.get authority).nonce ≠ UInt64.max) :
    AtMostDesignator a (s.writeDelegation authority target).world.state := by
  by_cases ha : authority = a
  · subst ha
    unfold Frame.State.writeDelegation
    let cd : ByteArray :=
      if target = 0 then .empty else (eoaDelegationMarker ++ target.toBytes).toByteArray
    have hcd : cd.size ≤ 23 := by
      change (if target = 0 then ByteArray.empty
        else (eoaDelegationMarker ++ target.toBytes).toByteArray).size ≤ 23
      split
      · exact Nat.zero_le _
      · show (eoaDelegationMarker ++ target.toBytes).length ≤ 23
        rw [List.length_append]
        exact Nat.le_refl _
    have h1 : (s.world.state.setCode authority cd).get authority =
        { s.world.state.get authority with code := cd } :=
      State.get_writeAccount_erase_nonce _ _ _ hd.1
    have hn' : ((s.world.state.setCode authority cd).get authority).nonce ≠ UInt64.max := by
      rw [h1]; exact hn
    have h2 := State.incrementNonce_get_self hn'
    refine ⟨?_, ?_⟩
    · show (((s.world.state.setCode authority cd).incrementNonce authority).get authority).nonce ≠ 0
      rw [h2]
      exact UInt64.add_one_ne_zero hn'
    · show (((s.world.state.setCode authority cd).incrementNonce authority).get authority).code.size ≤ 23
      rw [h2, h1]
      exact hcd
  · exact AtMostDesignator.of_kept (writeDelegation_kept ha) hd

theorem authorizationStep_designator {a : Address} {auth : Authorization}
    {input input' : TopLevel.Input} {refund refund' : U256}
    (hd : AtMostDesignator a input.checkpoint.world.state)
    (h : TopLevel.authorizationStep auth input refund = .ok (input', refund')) :
    AtMostDesignator a input'.checkpoint.world.state := by
  unfold TopLevel.authorizationStep at h
  dsimp only at h
  split_ifs at h with h1 h2
  · rw [← (Prod.mk.inj (Except.ok.inj h)).1]; exact hd
  · rw [← (Prod.mk.inj (Except.ok.inj h)).1]; exact hd
  · split at h
    · rw [← (Prod.mk.inj (Except.ok.inj h)).1]; exact hd
    · cases h
    · rename_i authority _
      split_ifs at h with h3 h4
      all_goals rw [← (Prod.mk.inj (Except.ok.inj h)).1]
      · exact hd
      rotate_right
      · exact hd
      all_goals
        have hn : ((input.checkpoint.addAccessedAddress authority).world.state.get authority).nonce ≠
            UInt64.max := by
          have he : ((input.checkpoint.addAccessedAddress authority).world.state.get authority).nonce =
              auth.nonce := Classical.byContradiction fun hne => h4 (bne_iff_ne.mpr hne)
          rw [he]; exact h2
        exact writeDelegation_designator (s := input.checkpoint.addAccessedAddress authority) hd hn

theorem authorizationLoop_designator {a : Address} {auths : List Authorization}
    {input input' : TopLevel.Input} {refund refund' : U256}
    (hd : AtMostDesignator a input.checkpoint.world.state)
    (h : TopLevel.authorizationLoop auths input refund = .ok (input', refund')) :
    AtMostDesignator a input'.checkpoint.world.state := by
  induction auths generalizing input refund with
  | nil => cases h; exact hd
  | cons auth rest ih =>
    unfold TopLevel.authorizationLoop at h
    obtain ⟨⟨mid, rmid⟩, hstep, hrest⟩ := Except.bind_eq_ok h
    exact ih (authorizationStep_designator hd hstep) hrest

theorem applyAuthorizations_designator {input input' : TopLevel.Input} {refund : Nat}
    (h : TopLevel.applyAuthorizations input = .ok (input', refund)) :
    input'.message.context.caller = input.message.context.caller ∧
      ∀ a, AtMostDesignator a input.checkpoint.world.state →
        AtMostDesignator a input'.checkpoint.world.state := by
  unfold TopLevel.applyAuthorizations at h
  split at h
  · cases h; exact ⟨rfl, fun _ hd => hd⟩
  · obtain ⟨⟨mid, rmid⟩, hloop, hrest⟩ := Except.bind_eq_ok h
    have hm := authorizationLoop_message hloop
    dsimp only at hrest
    split at hrest
    · cases hrest
    · cases hrest
      refine ⟨?_, fun _ hd => (authorizationLoop_designator hd hloop :)⟩
      show mid.message.context.caller = _
      rw [hm]

/-- **Top-level preparation** (no state gas) keeps the message's caller, and an account holding
at most a designator. -/
theorem topLevel_prepare_designator {input : TopLevel.Input} {m : Message}
    {cp : Frame.State} {refund : Nat} (hn : input.message.context.block.rules.stateGas = none)
    (hp : TopLevel.prepare input = .ok (.frame m cp refund)) :
    m.context.caller = input.message.context.caller ∧
      ∀ a, AtMostDesignator a input.checkpoint.world.state → AtMostDesignator a cp.world.state := by
  simp only [TopLevel.prepare, hn, TopLevel.prepareWithoutStateGas] at hp
  split at hp
  · split at hp
    · cases hp
    · cases hp
      exact ⟨rfl, fun _ hd => hd⟩
  · obtain ⟨⟨i2, r2⟩, happ, hrest⟩ := Except.bind_eq_ok hp
    cases hrest
    obtain ⟨hc2, hd2⟩ := applyAuthorizations_designator happ
    unfold TopLevel.resolveCodeDelegation
    dsimp only
    split
    · exact ⟨hc2, hd2⟩
    · exact ⟨hc2, hd2⟩

/-- **A root's entry** keeps an account with a nonzero nonce holding at most a designator, from
its prepared checkpoint to its running start. -/
theorem root_entry_designator {a : Address} {input : TopLevel.Input} {run : TopLevel.Result}
    {root : TopLevel.Execution} (accepted : TopLevel.run input = .ok run) (hr : run.execution? = some root)
    (hd : AtMostDesignator a root.frame.checkpoint.world.state) :
    AtMostDesignator a root.running.state.world.state := by
  obtain ⟨⟨refund, hp⟩, he⟩ := topLevel_root_prepared accepted hr
  have ht := enterWith_world he
  have hent : AccountKept a root.frame.checkpoint.world root.frame.enteredWorld := by
    cases hk : root.frame.message.kind with
    | call =>
      unfold Frame.enteredWorld
      rw [hk]
      exact AccountKept.refl a _
    | create =>
      have hclear := top_create_fresh input root.frame.message root.frame.checkpoint refund hp hk
      unfold accountHasCodeOrNonce at hclear
      rw [Bool.or_eq_false_iff] at hclear
      have hn₀ : ¬ (0 : UInt64) <
          root.frame.checkpoint.world.state.getNonce root.frame.message.context.recipient :=
        of_decide_eq_false hclear.1
      have hne : root.frame.message.context.recipient ≠ a := by
        intro heq
        apply hn₀
        rw [heq, UInt64.lt_iff_toNat_lt]
        have h1 := hd.1
        change root.frame.checkpoint.world.state.getNonce a ≠ 0 at h1
        have h2 : (root.frame.checkpoint.world.state.getNonce a).toNat ≠ 0 := fun h0 =>
          h1 (UInt64.toNat_inj.mp h0)
        change 0 < (root.frame.checkpoint.world.state.getNonce a).toNat
        omega
      unfold Frame.enteredWorld
      rw [hk]
      exact createSetUp_kept hne
  have hd' := AtMostDesignator.of_kept hent hd
  exact AtMostDesignator.of_kept (transfer_kept (Or.inl hd'.1) ht) hd'

/-! ## The root frame of a root's points -/

theorem eventPoint_openFrames (b : Nat) (c : Bool) (o : List (List Address)) (ev : Frame.Run.Event) :
    (eventPoint b c o ev).1.openFrames = match ev with
      | .visit v => v.node.start.context :: v.enclosing
      | .exit w => w.node.start.context :: w.enclosing := by
  cases ev with
  | visit v => rfl
  | exit w =>
    unfold eventPoint
    dsimp only
    split <;> rfl

/-- The outermost frame open at an event point of a run is the outermost of the run's entry frame
and the frames enclosing it. -/
theorem eventsFrom_openFrames_last {r : Frame.Running} {out : Except Fault Frame.Exit}
    (t : Frame.Run r (.exit out)) (path : List Nat) (kept start : Bool) (enc : List CallContext)
    (counter : Nat) :
    ∀ ev ∈ Frame.Run.eventsFrom t path kept start enc counter, ∀ b c o,
      (eventPoint b c o ev).1.openFrames.getLast? = (r.context :: enc).getLast? := by
  cases t with
  | halt hs =>
    intro ev hm b c o
    rw [Frame.Run.eventsFrom] at hm
    rcases List.mem_singleton.mp hm with rfl
    rfl
  | next hs rest =>
    intro ev hm b c o
    rw [Frame.Run.eventsFrom] at hm
    rcases List.mem_cons.mp hm with rfl | hm
    · rfl
    · exact eventsFrom_openFrames_last rest path kept false enc counter ev hm b c o
  | callDone hs he hres rest =>
    intro ev hm b c o
    rw [Frame.Run.eventsFrom] at hm
    rcases List.mem_cons.mp hm with rfl | hm
    · rfl
    · exact eventsFrom_openFrames_last rest path kept false enc (counter + 1) ev hm b c o
  | @callRan _ f _ _ cr raw _ _ hs he child hres rest =>
    intro ev hm b c o
    rw [Frame.Run.eventsFrom] at hm
    rcases List.mem_cons.mp hm with rfl | hm
    · rfl
    · rcases List.mem_append.mp hm with hm | hm
      · rw [eventsFrom_openFrames_last child _ _ true (r.context :: enc) 0 ev hm b c o,
          List.getLast?_cons_cons]
      · rcases List.mem_cons.mp hm with rfl | hm
        · rw [eventPoint_openFrames]
        · exact eventsFrom_openFrames_last rest path kept false enc (counter + 1) ev hm b c o
  | callDoneEnd hs he hres =>
    intro ev hm b c o
    rw [Frame.Run.eventsFrom] at hm
    rcases List.mem_singleton.mp hm with rfl
    rfl
  | @callRanEnd _ f _ _ cr raw _ hs he child hres =>
    intro ev hm b c o
    rw [Frame.Run.eventsFrom] at hm
    rcases List.mem_cons.mp hm with rfl | hm
    · rfl
    · rcases List.mem_append.mp hm with hm | hm
      · rw [eventsFrom_openFrames_last child _ _ true (r.context :: enc) 0 ev hm b c o,
          List.getLast?_cons_cons]
      · rcases List.mem_singleton.mp hm with rfl
        rw [eventPoint_openFrames]
termination_by sizeOf t

/-- At a root's points, the outermost open frame is the root's own; every such point is one of
its events. -/
theorem rootPoints_last {b : Nat} {root : TopLevel.Execution} {j : Nat} {pt : Point} {ctx : CallContext}
    (hj : (rootPoints b root)[j]? = some pt) (hl : pt.openFrames.getLast? = some ctx) :
    ctx = root.running.context ∧
      j < (eventPoints b (Frame.settlementCommits root.frame root.outcome) [] root.run.events).length := by
  unfold rootPoints at hj
  dsimp only at hj
  by_cases hlt : j < (eventPoints b (Frame.settlementCommits root.frame root.outcome) []
      (Frame.Run.events root.run)).length
  · rw [List.getElem?_append_left hlt] at hj
    obtain ⟨o', e, he, rfl⟩ := eventPoints_getElem _ _ _ _ _ _ hj
    have h := eventsFrom_openFrames_last root.run [] true true [] 0 e (List.mem_of_getElem? he) b
      (Frame.settlementCommits root.frame root.outcome) o'
    rw [hl] at h
    exact ⟨(Option.some.inj h), hlt⟩
  · rw [List.getElem?_append_right (by omega)] at hj
    have hm := List.mem_of_getElem? hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl <;> cases hl

/-- Every event point of a root (no state gas) keeps an account that holds at most a designator at
the root's start within that bound. -/
theorem rootEvents_designator {b : Nat} {root : TopLevel.Execution} {a : Address}
    (legacy : root.running.context.block.rules.stateGas = none)
    (hd : AtMostDesignator a root.running.state.world.state) {c : Bool} {i : Nat} {pt : Point}
    (hi : (eventPoints b c [] root.run.events)[i]? = some pt) : (pt.world.state.getCode a).size ≤ 23 := by
  obtain ⟨o', e, he, rfl⟩ := eventPoints_getElem _ _ _ _ _ _ hi
  rw [frame_events_nonce_code root.run legacy hd.1 rfl [] true true [] 0 e (List.mem_of_getElem? he) b c o']
  exact hd.2

/-- **At a top-level run's points** (no state gas): the outermost frame open at a point has the
input's caller, and an account holding at most a designator at the input's checkpoint holds at most
a designator at every point up to that one. -/
theorem topPoints_rootCaller {input : TopLevel.Input} {run : TopLevel.Result} (b : Nat)
    (hn : input.message.context.block.rules.stateGas = none) (htop : TopLevel.run input = .ok run)
    {j : Nat} {pt : Point} {ctx : CallContext} (hj : (topPoints b run)[j]? = some pt)
    (hl : pt.openFrames.getLast? = some ctx) :
    ctx.caller = input.message.context.caller ∧
      ∀ a, AtMostDesignator a input.checkpoint.world.state → ∀ i pi, i ≤ j →
        (topPoints b run)[i]? = some pi → (pi.world.state.getCode a).size ≤ 23 := by
  cases run with
  | refused => rw [topPoints, List.getElem?_nil] at hj; cases hj
  | frame f refund top =>
    cases hroot : f.topLevelExecution? with
    | none =>
      have hm := List.mem_of_getElem? hj
      simp only [topPoints, hroot, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl <;> cases hl
    | some r =>
      have hr : (TopLevel.Result.frame f refund top).execution? = some r := hroot
      have hrf : r.frame = f := by
        obtain ⟨_, _, rfl⟩ := Frame.topLevelExecution?_eq_some hroot
        rfl
      have hpts : topPoints b (.frame f refund top) =
          { world := f.checkpoint.world, block := b } :: rootPoints b r := by
        simp only [topPoints, hroot]
      rw [hpts] at hj
      obtain ⟨⟨refund', hp⟩, _⟩ := topLevel_root_prepared htop hr
      obtain ⟨hctx, hlegacy⟩ := topLevel_root_context hn htop hr
      cases j with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
        subst hj
        cases hl
      | succ j =>
        rw [List.getElem?_cons_succ] at hj
        obtain ⟨rfl, hlt⟩ := rootPoints_last hj hl
        obtain ⟨hcaller, hdes⟩ := topLevel_prepare_designator hn hp
        refine ⟨by rw [hctx]; exact hcaller, fun a hd i pi hij hi => ?_⟩
        have hcp := hdes a hd
        rw [hpts] at hi
        cases i with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
          subst hi
          rw [← hrf]
          exact hcp.2
        | succ i =>
          rw [List.getElem?_cons_succ] at hi
          unfold rootPoints at hi
          dsimp only at hi
          rw [List.getElem?_append_left (by omega)] at hi
          exact rootEvents_designator hlegacy (root_entry_designator htop hr hcp) hi

/-! ## No root frame has caller `a`, along a trace -/

/-- **No root caller `a` along a trace, wherever `a` holds `code`**: at any two places `i ≤ j` of
the trace such that `a` holds `code` at every place between them, the outermost frame open at `j`
does not have `a` as its caller. -/
def RootCallerTrace (a : Address) (code : ByteArray) (pts : List Point) : Prop :=
  ∀ (i j : Nat) (pi pj : Point) (ctx : CallContext), i ≤ j → pts[i]? = some pi → pts[j]? = some pj →
    (∀ (m : Nat) (pm : Point), i ≤ m → m ≤ j → pts[m]? = some pm → pm.world.state.getCode a = code) →
    pj.openFrames.getLast? = some ctx → ctx.caller ≠ a

namespace RootCallerTrace

variable {a : Address} {code : ByteArray}

theorem of_closed {pts : List Point} (h : ∀ pt ∈ pts, pt.openFrames = []) :
    RootCallerTrace a code pts := by
  unfold RootCallerTrace
  intro _ j _ pj ctx _ _ hj _ hl
  rw [h pj (List.mem_of_getElem? hj)] at hl
  cases hl

theorem append {l r : List Point} (hl : RootCallerTrace a code l) (hr : RootCallerTrace a code r) :
    RootCallerTrace a code (l ++ r) := by
  unfold RootCallerTrace
  intro i j pi pj ctx hij hi hj hint hlast
  have shift : ∀ m, (l ++ r)[m + l.length]? = r[m]? := fun m => by
    rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel]
  by_cases hjl : j < l.length
  · rw [List.getElem?_append_left (by omega)] at hi
    rw [List.getElem?_append_left hjl] at hj
    exact hl i j pi pj ctx hij hi hj (fun m pm h1 h2 hm => hint m pm h1 h2
      (by rw [List.getElem?_append_left (by omega)]; exact hm)) hlast
  · rw [List.getElem?_append_right (by omega)] at hj
    by_cases hil : l.length ≤ i
    · rw [List.getElem?_append_right hil] at hi
      refine hr (i - l.length) (j - l.length) pi pj ctx (by omega) hi hj (fun m pm h1 h2 hm => ?_) hlast
      exact hint (m + l.length) pm (by omega) (by omega) (by rw [shift]; exact hm)
    · have hrl : j - l.length < r.length := by
        have := (List.getElem?_eq_some_iff.mp hj).1
        exact this
      have h0 : r[0]? = some r[0] := List.getElem?_eq_getElem (by omega)
      refine hr 0 (j - l.length) r[0] pj ctx (Nat.zero_le _) h0 hj (fun m pm _ h2 hm => ?_) hlast
      exact hint (m + l.length) pm (by omega) (by omega) (by rw [shift]; exact hm)

theorem flatMap {α : Type} (f : α → List Point) :
    ∀ (l : List α), (∀ x ∈ l, RootCallerTrace a code (f x)) → RootCallerTrace a code (l.flatMap f)
  | [], _ => by rw [List.flatMap_nil]; exact of_closed fun _ hp => nomatch hp
  | x :: l, h => by
    rw [List.flatMap_cons]
    exact append (h x (List.mem_cons_self ..)) (flatMap f l fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem cons_closed {pt : Point} {pts : List Point} (hp : pt.openFrames = [])
    (h : RootCallerTrace a code pts) : RootCallerTrace a code (pt :: pts) := by
  rw [← List.singleton_append]
  exact append (of_closed fun x hx => by rcases List.mem_singleton.mp hx with rfl; exact hp) h

end RootCallerTrace

private theorem code_small_ne {code c : ByteArray} (hsize : 23 < code.size) (h : c.size ≤ 23) :
    c ≠ code := by
  intro he
  rw [he] at h
  omega

/-- **A transaction** (no state gas) sends no root frame from an account holding code longer than
a designator at any of its points up to that frame's. -/
theorem tx_rootCallerTrace {a : Address} {code : ByteArray} (hsize : 23 < code.size) (b : Nat)
    {block : BlockContext} {q : State} {bout : BlockOutput} {tx : Jaune.Transaction} {index : Nat}
    {run : Transaction.Result} {bo : BlockOutput} (hn : block.rules.stateGas = none)
    (h : Transaction.run block q bout tx index = .ok (run, bo)) :
    RootCallerTrace a code (txPoints b run) := by
  have hex := h
  unfold Transaction.run at hex
  obtain ⟨admitted, had, hex⟩ := Except.bind_eq_ok hex
  obtain ⟨prepared, hp, hex⟩ := Except.bind_eq_ok hex
  obtain ⟨msg, hm, hex⟩ := Except.bind_eq_ok hex
  unfold Transaction.settle at hex
  obtain ⟨_, _, hex⟩ := Except.bind_eq_ok hex
  have he : run.entry = prepared.input := by cases hex; rfl
  have htop : TopLevel.run run.entry = .ok run.messageResult := by
    cases hex
    exact Except.mapError_eq_ok_iff.mp hm
  obtain ⟨horig, hblock, _, _⟩ := transaction_prepare_start hp
  obtain ⟨hcaller, _, hcode, _⟩ := transaction_prepare_etherCuts hp
  have hq : (q.getCode admitted.sender).size ≤ 23 := by
    rcases transaction_admitted_sender_code had with hempty | hdelegate
    · rw [beq_iff_eq.mp hempty]; exact Nat.zero_le _
    · rw [hdelegate.1]; exact Nat.le_refl _
  have hdes : AtMostDesignator admitted.sender run.entry.checkpoint.world.state := by
    rw [he]
    exact ⟨transaction_prepare_sender_nonce hp (transaction_admitted_sender_nonce had),
      by rw [hcode]; exact hq⟩
  have hn' : run.entry.message.context.block.rules.stateGas = none := by rw [he, hblock]; exact hn
  rw [txPoints_eq_settlement, ← List.cons_append, ← List.cons_append]
  unfold RootCallerTrace
  intro i j pi pj ctx hij hi hj hint hlast
  have hjl : j < 2 + (topPoints b run.messageResult).length := by
    by_contra hge
    rw [List.getElem?_append_right (by simp only [List.length_cons]; omega)] at hj
    have hmem := List.mem_of_getElem? hj
    have hclosed : pj.openFrames = [] := by
      unfold txSettlementPoints txDeletionPoints txSweepPoints settlementPoint at hmem
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hmem
      rcases hmem with ((rfl | rfl) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩ <;> rfl
    rw [hclosed] at hlast
    cases hlast
  rw [List.getElem?_append_left (by simp only [List.length_cons]; omega)] at hi hj
  obtain ⟨j, rfl⟩ : ∃ j', j = j' + 2 := by
    rcases j with _ | _ | j
    · simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
      subst hj; cases hlast
    · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hj
      subst hj; cases hlast
    · exact ⟨j, rfl⟩
  simp only [List.getElem?_cons_succ] at hj
  obtain ⟨hc, hall⟩ := topPoints_rootCaller b hn' htop hj hlast
  rw [hc, he, hcaller]
  intro hsa
  rw [hsa] at hdes hq
  apply code_small_ne hsize (c := pi.world.state.getCode a) _
    (hint i pi (Nat.le_refl _) hij (by rw [List.getElem?_append_left (by simp only [List.length_cons]; omega)]; exact hi))
  rcases i with _ | _ | i
  · simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
    subst hi
    rw [he, horig]
    exact hq
  · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hi
    subst hi
    exact hdes.2
  · simp only [List.getElem?_cons_succ] at hi
    exact hall a hdes i pi (by omega) hi

/-- **A system or request call** (no state gas) has the system address as its root caller. -/
theorem sys_rootCallerTrace {a : Address} {code : ByteArray} (hsys : systemAddress ≠ a) (b : Nat)
    {block : BlockContext} {q : State} {target : Address} {codeIn : ByteArray} {data : Bytes}
    {sr : SystemCall.Result} (hn : block.rules.stateGas = none)
    (h : SystemCall.run block q target codeIn data = .ok sr) :
    RootCallerTrace a code (sysPoints b sr) := by
  have hex := h
  unfold SystemCall.run at hex
  obtain ⟨msg, hm, hex⟩ := Except.bind_eq_ok hex
  obtain ⟨_, _, hex⟩ := Except.bind_eq_ok hex
  have he : sr.input = TopLevel.systemInput block q target codeIn data := by cases hex; rfl
  have htop : TopLevel.run sr.input = .ok sr.messageResult := by cases hex; exact hm
  have hn' : sr.input.message.context.block.rules.stateGas = none := by rw [he]; exact hn
  unfold sysPoints
  refine RootCallerTrace.cons_closed rfl ?_
  unfold RootCallerTrace
  intro _ j _ pj ctx _ _ hj _ hl
  rw [(topPoints_rootCaller b hn' htop hj hl).1, he]
  exact hsys

private theorem withdrawals_closed (b : Nat) (q : State) (ws : List Withdrawal) :
    ∀ pt ∈ (ws.scanl withdrawalStep q).tail.map (fun s => ({ world := stateWorld s, block := b } : Point)),
      pt.openFrames = [] := by
  intro pt hp
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp
  rfl

/-- **One recorded body operation** (no state gas). -/
theorem stepRun_rootCallerTrace {a : Address} {code : ByteArray} (hsize : 23 < code.size)
    (hsys : systemAddress ≠ a) {block : BlockContext} (b : Nat) {q next : Jaune.Body.InterimResult}
    {op : BodyOperation} {rec : Body.OperationResult} (hn : block.rules.stateGas = none)
    (h : Body.stepRecorded block q op = .ok (rec, next)) :
    next.state = opAfter q.state rec ∧ RootCallerTrace a code (opPoints b q.state rec) := by
  cases op with
  | transaction tx i =>
    simp only [Body.stepRecorded, Body.stepWith] at h
    obtain ⟨⟨run, bout⟩, hrun, h⟩ := Except.bind_eq_ok h
    cases h
    exact ⟨rfl, tx_rootCallerTrace hsize b hn hrun⟩
  | systemCall addr data i =>
    simp only [Body.stepRecorded, Body.stepWith] at h
    obtain ⟨bytes, _, h⟩ := Except.bind_eq_ok h
    obtain ⟨run, hr, h⟩ := Except.bind_eq_ok h
    cases h
    exact ⟨rfl, sys_rootCallerTrace hsys b hn (Except.mapError_eq_ok_iff.mp hr)⟩
  | requestCall kind addr i =>
    simp only [Body.stepRecorded, Body.stepWith] at h
    obtain ⟨run, hr, h⟩ := Except.bind_eq_ok h
    cases h
    exact ⟨rfl, sys_rootCallerTrace hsys b hn (requestCall_native hr)⟩
  | withdrawals ws i =>
    simp only [Body.stepRecorded, Body.stepWith] at h
    cases h
    exact ⟨rfl, RootCallerTrace.of_closed (withdrawals_closed b q.state ws)⟩
  | rewards cb reward credits =>
    simp only [Body.stepRecorded, Body.stepWith] at h
    cases h
    exact ⟨rfl, RootCallerTrace.of_closed fun pt hp => by
      rcases List.mem_singleton.mp hp with rfl; rfl⟩
  | depositRequests =>
    simp only [Body.stepRecorded, Body.stepWith] at h
    obtain ⟨_, _, h⟩ := Except.bind_eq_ok h
    cases h
    exact ⟨rfl, RootCallerTrace.of_closed fun _ hp => nomatch hp⟩
  | buildAccessList =>
    simp only [Body.stepRecorded, Body.stepWith] at h
    cases h
    exact ⟨rfl, RootCallerTrace.of_closed fun _ hp => nomatch hp⟩
  | checkAccessListLimit =>
    simp only [Body.stepRecorded, Body.stepWith] at h
    obtain ⟨_, _, h⟩ := Except.bind_eq_ok h
    cases h
    exact ⟨rfl, RootCallerTrace.of_closed fun _ hp => nomatch hp⟩

theorem body_rootCallerTrace {a : Address} {code : ByteArray} (hsize : 23 < code.size)
    (hsys : systemAddress ≠ a) {block : BlockContext} (b : Nat) {q final : Jaune.Body.InterimResult}
    {ops : List BodyOperation} {records : List Body.OperationResult}
    (hn : block.rules.stateGas = none) (h : Body.runRecorded block q ops = .ok ⟨records, final⟩) :
    RootCallerTrace a code (opsPoints b q.state records) := by
  induction ops generalizing q records with
  | nil =>
    cases h
    exact RootCallerTrace.of_closed fun _ hp => nomatch hp
  | cons op ops ih =>
    unfold Body.runRecorded at h
    obtain ⟨⟨rec, next⟩, hstep, h⟩ := Except.bind_eq_ok h
    obtain ⟨⟨tail, endPrefix⟩, hbody, h⟩ := Except.bind_eq_ok h
    cases h
    obtain ⟨hnxt, hp⟩ := stepRun_rootCallerTrace hsize hsys b hn hstep
    have ht := ih hbody
    rw [hnxt] at ht
    exact hp.append ht

theorem blockRun_rootCallerTrace {a : Address} {code : ByteArray} (hsize : 23 < code.size)
    (hsys : systemAddress ≠ a) {cfg : ChainConfig} (r : Block.Run cfg) (b : Nat) (hf : r.fork.ruleSet.stateGas = none) :
    RootCallerTrace a code
      (opsPoints b r.parent.state r.body.operationResults ++ [tipPoint (b + 1) r.post.state]) := by
  have hb := r.run_eq
  unfold Block.runBodyRecorded at hb
  obtain ⟨_, _, hb⟩ := Except.bind_eq_ok hb
  obtain ⟨⟨records, final⟩, hbody, hb⟩ := Except.bind_eq_ok hb
  have hr := (Except.ok.inj hb).symm
  have hn : (initBlockContext r.fork r.parent r.block.header).rules.stateGas = none := hf
  have htrace := body_rootCallerTrace (a := a) (code := code) hsize hsys b hn hbody
  change RootCallerTrace a code (opsPoints b r.parent.state records) at htrace
  rw [hr]
  exact htrace.append (RootCallerTrace.of_closed fun pt hp => by
    rcases List.mem_singleton.mp hp with rfl; rfl)

theorem history_rootCallerTrace {a : Address} {code : ByteArray} (hsize : 23 < code.size)
    (hsys : systemAddress ≠ a) (hist : History) (hcov : hist.ForksSatisfy (fun f => f.ruleSet.stateGas = none)) :
    RootCallerTrace a code hist.points := by
  unfold History.points
  refine RootCallerTrace.cons_closed rfl ?_
  exact RootCallerTrace.flatMap _ _ fun x hx =>
    blockRun_rootCallerTrace hsize hsys x.1 x.2 (hcov x.1 (List.fst_mem_of_mem_zipIdx hx))

/-- **No root frame has a rooted contract as its caller.** In a history without state gas, from a place where
the contract at `a` is rooted with a steady runtime longer than a delegation designator, no
outermost open frame of a later place has `a` as its caller: a transaction's sender holds at most a
designator throughout the transaction's root, a system call's caller is the system address. -/
theorem rooted_no_root_caller {a : Address} {code : ByteArray} [SteadyCode code]
    {store : Nat → Nat → Prop} (hsize : 23 < code.size) (hsys : systemAddress ≠ a) (hist : History)
    (hcov : hist.ForksSatisfy (fun f => f.ruleSet.stateGas = none)) (p : hist.Place) (hr : Rooted a code store hist p) :
    ∀ k pt ctx, p.val ≤ k → hist.points[k]? = some pt → pt.openFrames.getLast? = some ctx →
      ctx.caller ≠ a := by
  intro k pt ctx hpk hk hl
  have hp : hist.points[p.val]? = some (hist.pt p) := List.getElem?_eq_getElem p.isLt
  refine history_rootCallerTrace hsize hsys hist hcov p.val k (hist.pt p) pt ctx hpk hp hk ?_ hl
  intro m pm hm _ hpm
  have hlt : m < hist.points.length := (List.getElem?_eq_some_iff.mp hpm).1
  have he : hist.pt ⟨m, hlt⟩ = pm :=
    Option.some.inj ((List.getElem?_eq_getElem hlt).symm.trans hpm)
  rw [← he]
  exact (code_at_or_after_root hist hcov p ⟨m, hlt⟩ hr hm).1

end Blanc.Chain
