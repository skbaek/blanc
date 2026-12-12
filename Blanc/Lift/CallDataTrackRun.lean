import Blanc.Lift.CallDataTrackReport

/-! # Call reports on every prefix of a lifted frame

The checker carries the packet description through each tree. Every incoming edge must
establish the destination's annotation. The continuation after an internal call starts
from the empty description. A verdict covers spawned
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

/-- Optional facts at joins and about storage. The functions supply plain data; the checker
tests the join annotations, and the consumer proves the storage readings for its own run. -/
structure Config where
  entry : Nat → Packet := fun _ => .init
  storage : StorageSpec := fun _ => none

/-- Check one tree under its entry description. -/
def checkTree (ok : Option Report → Bool) (cfg : Config) (p : Packet) : SFunc → Bool
  | .next n f => checkHead ok p (some (.next n)) && checkTree ok cfg (p.step cfg.storage n) f
  | .pcAt _ f => checkTree ok cfg (p.step cfg.storage (.plain .pc)) f
  | .dest f => checkTree ok cfg p f
  | .branch f g => checkTree ok cfg (p.pop 2) f && checkTree ok cfg (p.pop 2) g
  | .branchTo f k => checkTree ok cfg (p.pop 2) f && (p.pop 2).le (cfg.entry k)
  | .callNext k f => (p.pop 1).le (cfg.entry k) && checkTree ok cfg Packet.init f
  | .jump k => (p.pop 1).le (cfg.entry k)
  | .ret | .last _ | .undefined => true

def check (ok : Option Report → Bool) (c : Cert) (cfg : Config := {}) : Bool :=
  Packet.init.le (cfg.entry 0) &&
    (List.range c.prog.length).all fun i =>
      c.prog[i]?.elim false (checkTree ok cfg (cfg.entry i))

private theorem check_entry {ok : Option Report → Bool} {c : Cert} {cfg : Config} {i : Nat}
    {f : SFunc} (hc : check ok c cfg = true) (hg : c.prog[i]? = some f) :
    checkTree ok cfg (cfg.entry i) f = true := by
  have hi := List.getElem?_eq_some_iff.mp hg |>.1
  have ht := (Bool.and_eq_true_iff.mp hc).2
  have pass := List.all_eq_true.mp ht i (List.mem_range.mpr hi)
  simpa only [hg, Option.elim_some] using pass

private theorem check_head {ok : Option Report → Bool} {p : Packet} {f : SFunc}
    {cfg : Config} (h : checkTree ok cfg p f = true) : checkHead ok p f.headOp = true := by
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

/-- The semantically checked facts needed at a node. -/
private def Ready (cfg : Config) (x : Frame.Run.Node) : Prop :=
  FpNodeObs x ∧ NodeOk x ∧ cfg.storage.Holds (storageAt x.start.context.recipient x.start.state)

private theorem tree_sound {ok : Option Report → Bool} {c : Cert} {cfg : Config}
    (hc : check ok c cfg = true) {nd : Frame.Run.Node} {f : SFunc} {endN : Option Frame.Run.Node}
    (hs : SFunc.RunPrefix c nd f endN) {p : Packet} (ht : checkTree ok cfg p f = true)
    (hm : p.Matches nd.start.context.recipient nd.start.state) (hfp : SpineAll (Ready cfg) nd)
    (hend : ∀ mid, endN = some mid → SpineAll (Ready cfg) mid → SpineAll (Observes ok) mid) :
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
    refine SpineAll.cons hpn (noCall hop (by intro he; cases he))
      (ih (Bool.and_eq_true_iff.mp ht).1 ?_ (hfp.tail hpn) hend)
    rw [(parentNext_context hpn).1]
    exact hm.popBurn pb
  | toSucc _ _ _ hg hop hpn pb _ ih =>
    refine SpineAll.cons hpn (noCall hop (by intro he; cases he))
      (ih (check_entry hc hg) ?_ (hfp.tail hpn) hend)
    rw [(parentNext_context hpn).1]
    exact (hm.popBurn pb).weaken (Bool.and_eq_true_iff.mp ht).2
  | last hop _ hpn _ => exact SpineAll.last hpn (noCall hop (by intro he; cases he))
  | @next nd nx n f endN hop hr hpn _ _ ih =>
    obtain ⟨hh, ht'⟩ := Bool.and_eq_true_iff.mp ht
    have hgood : n = .plain .mload → nd.start.state.stack.head? = some 64 →
        FpGood (nd.start.state.memory.wordAt 64) := by
      intro heq
      rw [heq] at hop
      exact hfp.head.1 hop
    refine SpineAll.cons hpn (ofHead hop hh hm hfp.head.2.1.1)
      (ih ht' ?_ (hfp.tail hpn) hend)
    rw [(parentNext_context hpn).1]
    exact hm.step hgood (hfp.tail hpn).head.2.1.2 hfp.head.2.2 hr
  | dest hop hpn hb _ ih =>
    refine SpineAll.cons hpn (noCall hop (by intro he; cases he)) (ih ht ?_ (hfp.tail hpn) hend)
    rw [(parentNext_context hpn).1]
    exact hm.burn hb
  | jump _ hg hop hpn pb _ ih =>
    refine SpineAll.cons hpn (noCall hop (by intro he; cases he))
      (ih (check_entry hc hg) ?_ (hfp.tail hpn) hend)
    rw [(parentNext_context hpn).1]
    exact (hm.popBurn pb).weaken ht
  | ret _ hop hpn _ =>
    exact SpineAll.cons hpn (noCall hop (by intro he; cases he)) (hend _ rfl (hfp.tail hpn))
  | callHalt _ hg hop hpn pb _ ih =>
    refine SpineAll.cons hpn (noCall hop (by intro he; cases he))
      (ih (check_entry hc hg) ?_ (hfp.tail hpn) (fun _ h => by cases h))
    rw [(parentNext_context hpn).1]
    exact (hm.popBurn pb).weaken (Bool.and_eq_true_iff.mp ht).1
  | callRet _ _ hg hop hpn pb _ _ _ ih hh =>
    obtain ⟨hentry, hrest⟩ := Bool.and_eq_true_iff.mp ht
    refine SpineAll.cons hpn (noCall hop (by intro he; cases he))
      (ih (check_entry hc hg) ?_ (hfp.tail hpn) ?_)
    · rw [(parentNext_context hpn).1]
      exact (hm.popBurn pb).weaken hentry
    · intro mid he hmid
      cases he
      exact hh hrest (Packet.Matches.init _ _) hmid hend
  | pcAt hop hr hpn _ _ _ ih =>
    refine SpineAll.cons hpn (noCall hop (by intro he; cases he)) (ih ht ?_ (hfp.tail hpn) hend)
    rw [(parentNext_context hpn).1]
    exact hm.step (by intro he; cases he) (hfp.tail hpn).head.2.1.2 hfp.head.2.2 hr
  | cut hop hpn => exact SpineAll.last hpn (ofHead hop (check_head ht) hm hfp.head.2.1.1)

/-- Every spawned `CALL` in the original frame has a report accepted by the finite checker. -/
theorem sound {ok : Option Report → Bool} {c : Cert} {cfg : Config} {F : Frame.Run.Node}
    (hc : check ok c cfg = true) (run : SProg.RunPrefix c F)
    (hfp : SpineAll FpNodeObs F) (hok : SpineAll NodeOk F)
    (hwords : SpineAll (fun x => cfg.storage.Holds (storageAt x.start.context.recipient x.start.state)) F) :
    SpineAll (Observes ok) F := by
  obtain ⟨_, hf, hs⟩ := run
  have ready : SpineAll (Ready cfg) F := fun x hx => ⟨hfp x hx, hok x hx, hwords x hx⟩
  have hstart := (Packet.Matches.init F.start.context.recipient F.start.state).weaken
    (Bool.and_eq_true_iff.mp hc).1
  exact tree_sound hc hs (check_entry hc hf) hstart ready (fun _ h => by cases h)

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
