import Blanc.Lift.CallDataTrackReport

/-! # Call reports on every prefix of a lifted frame

The checker carries the packet description through each tree. A function entry and the
continuation after an internal call start from the empty description. A verdict covers spawned
`CALL`s, including a last `CALL` whose parent continuation failed.
-/

namespace Blanc.Lift.CallDataTrack

open Jaune Blanc.Lift.FreePtr

/-- What a node may report for a spawned `CALL`. -/
def Observes (ok : Option Report → Bool) (nd : Frame.Run.Node) : Prop :=
  nd.start.getOp = some (.next (.message .call)) →
  ∀ child p, MessageOp.step nd.start.context nd.start.state .call = .spawn child p →
    ∃ note, ok note = true ∧ (∀ r, note = some r → r.Matches nd.start child.message.context)

def checkHead (ok : Option Report → Bool) (p : Packet) : Option Op → Bool
  | some (.next (.message .call)) => ok p.report
  | _ => true

/-- The finite check of a tree. Entries are checked independently from `Packet.init`. -/
def checkTree (ok : Option Report → Bool) (p : Packet) : SFunc → Bool
  | .next n f => checkHead ok p (some (.next n)) && checkTree ok (p.step n) f
  | .pcAt _ f => checkTree ok (p.step (.plain .pc)) f
  | .dest f => checkTree ok p f
  | .branch f g => checkTree ok (p.pop 2) f && checkTree ok (p.pop 2) g
  | .branchTo f _ => checkTree ok (p.pop 2) f
  | .callNext _ f => checkTree ok Packet.init f
  | .jump _ | .ret | .last _ | .undefined => true

def check (ok : Option Report → Bool) (c : Cert) : Bool :=
  c.prog.all (checkTree ok Packet.init)

private theorem check_entry {ok : Option Report → Bool} {c : Cert} {i : Nat} {f : SFunc}
    (hc : check ok c = true) (hg : c.prog[i]? = some f) : checkTree ok Packet.init f = true :=
  List.all_eq_true.mp hc f (List.mem_of_getElem? hg)

private theorem check_head {ok : Option Report → Bool} {p : Packet} {f : SFunc}
    (h : checkTree ok p f = true) : checkHead ok p f.headOp = true := by
  cases f with
  | next n g => exact (Bool.and_eq_true_iff.mp h).1
  | _ => rfl

private theorem noCall {ok : Option Report → Bool} {nd : Frame.Run.Node} {op : Option Op}
    (hop : nd.start.getOp = op) (hne : op ≠ some (.next (.message .call))) : Observes ok nd :=
  fun h => (hne (hop.symm.trans h)).elim

private theorem ofHead {ok : Option Report → Bool} {p : Packet} {nd : Frame.Run.Node} {op : Option Op}
    (hop : nd.start.getOp = op) (h : checkHead ok p op = true)
    (hm : p.Matches nd.start.context.recipient nd.start.state)
    (hn : nd.start.context.block.rules.stateGas = none) : Observes ok nd := by
  intro hcall child pending hs
  rw [← hop, hcall] at h
  exact ⟨p.report, h, fun r hr => Packet.report_sound hm hr hn hs⟩

/-- The two facts needed at a node, taken from the free-pointer spine theorem and the frame's
fixed fork. -/
private def Ready (x : Frame.Run.Node) : Prop :=
  FpNodeObs x ∧ x.start.context.block.rules.stateGas = none

private theorem tree_sound {ok : Option Report → Bool} {c : Cert}
    (hc : check ok c = true) {nd : Frame.Run.Node} {f : SFunc} {endN : Option Frame.Run.Node}
    (hs : SFunc.RunPrefix c nd f endN) {p : Packet} (ht : checkTree ok p f = true)
    (hm : p.Matches nd.start.context.recipient nd.start.state) (hfp : SpineAll Ready nd)
    (hend : ∀ mid, endN = some mid → SpineAll Ready mid → SpineAll (Observes ok) mid) :
    SpineAll (Observes ok) nd := by
  induction hs generalizing p with
  | zero _ hop hpn pb _ ih =>
    have ht' := (Bool.and_eq_true_iff.mp ht).1
    refine SpineAll.cons hpn (noCall hop (by intro he; cases he)) (ih ht' ?_ (hfp.tail hpn) hend)
    rw [(parentNext_context hpn).1]
    exact hm.popBurn pb
  | succ _ _ _ hop hpn pb _ ih =>
    have ht' := (Bool.and_eq_true_iff.mp ht).2
    refine SpineAll.cons hpn (noCall hop (by intro he; cases he)) (ih ht' ?_ (hfp.tail hpn) hend)
    rw [(parentNext_context hpn).1]
    exact hm.popBurn pb
  | toZero _ hop hpn pb _ ih =>
    refine SpineAll.cons hpn (noCall hop (by intro he; cases he)) (ih ht ?_ (hfp.tail hpn) hend)
    rw [(parentNext_context hpn).1]
    exact hm.popBurn pb
  | toSucc _ _ _ hg hop hpn _ _ ih =>
    exact SpineAll.cons hpn (noCall hop (by intro he; cases he))
      (ih (check_entry hc hg) (Packet.Matches.init _ _) (hfp.tail hpn) hend)
  | last hop _ hpn _ => exact SpineAll.last hpn (noCall hop (by intro he; cases he))
  | @next nd nx n f endN hop hr hpn _ _ ih =>
    obtain ⟨hh, ht'⟩ := Bool.and_eq_true_iff.mp ht
    have hgood : n = .plain .mload → nd.start.state.stack.head? = some 64 →
        FpGood (nd.start.state.memory.wordAt 64) := by
      intro heq
      rw [heq] at hop
      exact hfp.head.1 hop
    refine SpineAll.cons hpn (ofHead hop hh hm hfp.head.2)
      (ih ht' ?_ (hfp.tail hpn) hend)
    rw [(parentNext_context hpn).1]
    exact hm.step hgood hr
  | dest hop hpn hb _ ih =>
    refine SpineAll.cons hpn (noCall hop (by intro he; cases he)) (ih ht ?_ (hfp.tail hpn) hend)
    rw [(parentNext_context hpn).1]
    exact hm.burn hb
  | jump _ hg hop hpn _ _ ih =>
    exact SpineAll.cons hpn (noCall hop (by intro he; cases he))
      (ih (check_entry hc hg) (Packet.Matches.init _ _) (hfp.tail hpn) hend)
  | ret _ hop hpn _ =>
    exact SpineAll.cons hpn (noCall hop (by intro he; cases he)) (hend _ rfl (hfp.tail hpn))
  | callHalt _ hg hop hpn _ _ ih =>
    exact SpineAll.cons hpn (noCall hop (by intro he; cases he))
      (ih (check_entry hc hg) (Packet.Matches.init _ _) (hfp.tail hpn) (fun _ h => by cases h))
  | callRet _ _ hg hop hpn _ _ _ _ ih hh =>
    refine SpineAll.cons hpn (noCall hop (by intro he; cases he))
      (ih (check_entry hc hg) (Packet.Matches.init _ _) (hfp.tail hpn) ?_)
    intro mid he hmid
    cases he
    exact hh ht (Packet.Matches.init _ _) hmid hend
  | pcAt hop hr hpn _ _ _ ih =>
    refine SpineAll.cons hpn (noCall hop (by intro he; cases he)) (ih ht ?_ (hfp.tail hpn) hend)
    rw [(parentNext_context hpn).1]
    exact hm.step (by intro he; cases he) hr
  | cut hop hpn => exact SpineAll.last hpn (ofHead hop (check_head ht) hm hfp.head.2)

/-- Every spawned `CALL` in the original frame has a report accepted by the finite checker. -/
theorem sound {ok : Option Report → Bool} {c : Cert} {F : Frame.Run.Node}
    (hc : check ok c = true) (run : SProg.RunPrefix c F)
    (hfp : SpineAll FpNodeObs F) (hn : F.start.context.block.rules.stateGas = none) :
    SpineAll (Observes ok) F := by
  obtain ⟨_, hf, hs⟩ := run
  have ready : SpineAll Ready F := fun x hx =>
    ⟨hfp x hx, by rw [spine_context_of_mem hx]; exact hn⟩
  exact tree_sound hc hs (check_entry hc hf) (Packet.Matches.init _ _) ready (fun _ h => by cases h)

/-- View a recorded call as the spawning operation consumed by `Observes`. -/
theorem Observes.of_mem {ok : Option Report → Bool} {F : Frame.Run.Node} {c : Frame.Run.Call}
    (hm : Observes ok c.site.node) (hc : c ∈ Frame.Run.calls F.run)
    (hop : c.site.node.start.getOp = some (.next (.message .call))) :
    ∃ note, ok note = true ∧ (∀ r, note = some r → r.Matches c.site.node.start c.child.message.context) := by
  obtain ⟨pending, pc, hsp⟩ := Frame.Run.calls_step_spawn hc
  rw [step_of_next hop] at hsp
  dsimp only [NextOp.step] at hsp
  cases he : MessageOp.step c.site.node.start.context c.site.node.start.state .call with
  | done ex =>
    rw [he] at hsp
    cases ex with
    | error e => cases e; cases hsp
    | ok post => cases hsp
  | spawn child p =>
    rw [he] at hsp
    cases hsp
    exact hm hop _ _ he

end Blanc.Lift.CallDataTrack
