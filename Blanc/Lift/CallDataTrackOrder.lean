import Blanc.Lift.CallDataTrackRun
import Blanc.Lift.CallDataTrackPrior

/-! # A checked successful call before SELFDESTRUCT

The order check composes with the packet checker on the same certificate. It follows a guard
from a chosen packet to the taken branch and records that a matching successful child was seen.
At a join the marker can be retained only when every incoming edge supplies it. The soundness
proof gives strict indices on the original frame's spine, including when SELFDESTRUCT is a cut.
-/

namespace Blanc.Lift.CallDataTrack

open Jaune Blanc.Chain Blanc.Lift.FreePtr

def StatusGuard.afterTaken (g : StatusGuard) (seen : Bool) : Bool :=
  seen || decide (g = .condition)

def admitEntry (entrySeen : Nat → Bool) (k : Nat) (seen : Bool) : Bool :=
  !entrySeen k || seen

def orderTree (cfg : Config) (wanted : Report → Bool) (entrySeen : Nat → Bool) (p : Packet)
    (g : StatusGuard) (seen : Bool) : SFunc → Bool
  | .next n f => orderTree cfg wanted entrySeen (p.step cfg.storage n) (g.step wanted p n) seen f
  | .pcAt _ f => orderTree cfg wanted entrySeen (p.step cfg.storage (.plain .pc)) .idle seen f
  | .dest f => orderTree cfg wanted entrySeen p .idle seen f
  | .branch f k => orderTree cfg wanted entrySeen (p.pop 2) .idle seen f &&
    orderTree cfg wanted entrySeen (p.pop 2) .idle (g.afterTaken seen) k
  | .branchTo f k => orderTree cfg wanted entrySeen (p.pop 2) .idle seen f &&
    admitEntry entrySeen k (g.afterTaken seen)
  | .callNext k f => admitEntry entrySeen k seen &&
    orderTree cfg wanted entrySeen Packet.init .idle seen f
  | .jump k => admitEntry entrySeen k seen
  | .last .selfdestruct => seen
  | .last _ | .ret | .undefined => true

def orderCheck (cfg : Config) (wanted : Report → Bool) (entrySeen : Nat → Bool) (c : Cert) : Bool :=
  !entrySeen 0 && (List.range c.prog.length).all fun i =>
    c.prog[i]?.elim false (orderTree cfg wanted entrySeen (cfg.entry i) .idle (entrySeen i))

private theorem order_entry {cfg : Config} {wanted : Report → Bool} {entrySeen : Nat → Bool}
    {c : Cert} {i : Nat} {f : SFunc} (hc : orderCheck cfg wanted entrySeen c = true)
    (hf : c.prog[i]? = some f) :
    orderTree cfg wanted entrySeen (cfg.entry i) .idle (entrySeen i) f = true := by
  have hi := List.getElem?_eq_some_iff.mp hf |>.1
  have ht := (Bool.and_eq_true_iff.mp hc).2
  have pass := List.all_eq_true.mp ht i (List.mem_range.mpr hi)
  simpa only [hf, Option.elim_some] using pass

private theorem order_head {cfg : Config} {wanted : Report → Bool} {entrySeen : Nat → Bool}
    {p : Packet} {g : StatusGuard} {seen : Bool} {f : SFunc}
    (h : orderTree cfg wanted entrySeen p g seen f = true)
    (he : f.headOp = some (.halt .selfdestruct)) : seen = true := by
  cases f <;> simp only [SFunc.headOp, Option.some.injEq, Op.halt.injEq, reduceCtorEq] at he
  subst he
  exact h

/-- Every SELFDESTRUCT at this node follows a selected successful call at a lower spine index. -/
def AfterCall (P : Frame.Run.Node → Frame → Prop) (F x : Frame.Run.Node) : Prop :=
  x.start.getOp = some (.halt .selfdestruct) → ∃ k, AtIndex F k x ∧ Prior P F k

private theorem after_of_other {P : Frame.Run.Node → Frame → Prop} {F x : Frame.Run.Node}
    {op : Option Op} (hop : x.start.getOp = op) (hne : op ≠ some (.halt .selfdestruct)) :
    AfterCall P F x := fun he => (hne (hop.symm.trans he)).elim

private theorem prior_entry {entrySeen : Nat → Bool} {k j : Nat} {seen : Bool}
    {F : Frame.Run.Node} {P : Frame.Run.Node → Frame → Prop}
    (he : admitEntry entrySeen j seen = true) (hp : seen = true → Prior P F k) :
    entrySeen j = true → Prior P F k := by
  intro h
  unfold admitEntry at he
  rw [h, Bool.not_true, Bool.false_or] at he
  exact hp he

private theorem prior_taken {F x y : Frame.Run.Node} {P : Frame.Run.Node → Frame → Prop}
    {k : Nat} {g : StatusGuard} {seen : Bool} {d w : U256}
    (hs : seen = true → Prior P F k)
    (hg : g.Holds (Prior P F k) x.start.state)
    (pb : PopBurn [d, w] x.start.state y.start.state) (hw : w ≠ 0) :
    g.afterTaken seen = true → Prior P F k := by
  intro he
  rcases Bool.or_eq_true_iff.mp he with h | h
  · exact hs h
  · exact StatusGuard.taken hg pb hw (of_decide_eq_true h)

private theorem order_sound_tree {cfg : Config} {wanted : Report → Bool} {entrySeen : Nat → Bool}
    {P : Frame.Run.Node → Frame → Prop} {c : Cert} {F : Frame.Run.Node}
    (hcert : orderCheck cfg wanted entrySeen c = true) {ok : Option Report → Bool}
    (hpackets : check ok c cfg = true) (hfp : SpineAll FpNodeObs F) (hok : SpineAll NodeOk F)
    (hwords : SpineAll (fun x => cfg.storage.Holds (storageAt x.start.context.recipient x.start.state)) F)
    (policy : ∀ r (x : Frame.Run.Node) (child : Frame),
      wanted r = true → r.Matches x.start child.message.context → P x child)
    {x : Frame.Run.Node} {f : SFunc} {endN : Option Frame.Run.Node} (run : SFunc.RunPrefix c x f endN)
    {k : Nat} {p : Packet} {g : StatusGuard} {seen : Bool} (hx : AtIndex F k x)
    (hpacket : checkTree ok cfg p f = true) (ht : orderTree cfg wanted entrySeen p g seen f = true)
    (hm : p.Matches x.start.context.recipient x.start.state)
    (hg : g.Holds (Prior P F k) x.start.state) (hseen : seen = true → Prior P F k)
    (finish : ∀ mid j, endN = some mid → k ≤ j → AtIndex F j mid → SpineAll (AfterCall P F) mid) :
    SpineAll (AfterCall P F) x := by
  induction run generalizing k p g seen with
  | zero _ hop hpn pb _ ih =>
    refine SpineAll.cons hpn (after_of_other hop (by intro h; cases h))
      (ih (hx.next hpn) (Bool.and_eq_true_iff.mp hpacket).1 (Bool.and_eq_true_iff.mp ht).1
        ?_ trivial (fun he => (hseen he).mono (Nat.le_succ _)) ?_)
    · rw [(parentNext_context hpn).1]; exact hm.popBurn pb
    · exact fun mid j he hj => finish mid j he (by omega)
  | succ _ _ hw hop hpn pb _ ih =>
    refine SpineAll.cons hpn (after_of_other hop (by intro h; cases h))
      (ih (hx.next hpn) (Bool.and_eq_true_iff.mp hpacket).2 (Bool.and_eq_true_iff.mp ht).2
        ?_ trivial (fun he => (prior_taken hseen hg pb hw he).mono (Nat.le_succ _)) ?_)
    · rw [(parentNext_context hpn).1]; exact hm.popBurn pb
    · exact fun mid j he hj => finish mid j he (by omega)
  | toZero _ hop hpn pb _ ih =>
    refine SpineAll.cons hpn (after_of_other hop (by intro h; cases h))
      (ih (hx.next hpn) (Bool.and_eq_true_iff.mp hpacket).1 (Bool.and_eq_true_iff.mp ht).1
        ?_ trivial (fun he => (hseen he).mono (Nat.le_succ _)) ?_)
    · rw [(parentNext_context hpn).1]; exact hm.popBurn pb
    · exact fun mid j he hj => finish mid j he (by omega)
  | toSucc _ _ hw hf hop hpn pb _ ih =>
    refine SpineAll.cons hpn (after_of_other hop (by intro h; cases h))
      (ih (hx.next hpn) (check_entry hpackets hf) (order_entry hcert hf) ?_ trivial ?_ ?_)
    · rw [(parentNext_context hpn).1]
      exact (hm.popBurn pb).weaken (Bool.and_eq_true_iff.mp hpacket).2
    · exact fun he =>
        (prior_entry (Bool.and_eq_true_iff.mp ht).2 (prior_taken hseen hg pb hw) he).mono (Nat.le_succ _)
    · exact fun mid j he hj => finish mid j he (by omega)
  | last hop _ hpn _ =>
    refine SpineAll.last hpn ?_
    intro he
    cases Op.halt.inj (Option.some.inj (hop.symm.trans he))
    exact ⟨k, hx, hseen ht⟩
  | @next nd nx n f endN hop hr hpn _ _ ih =>
    have hx' := hx.next hpn
    have hgood : n = .plain .mload → nd.start.state.stack.head? = some 64 →
        FpGood (nd.start.state.memory.wordAt 64) := by
      intro he
      rw [he] at hop
      exact hfp _ hx.mem hop
    refine SpineAll.cons hpn (after_of_other hop (by intro he; cases he))
      (ih hx' (Bool.and_eq_true_iff.mp hpacket).2 ht ?_ ?_
        (fun he => (hseen he).mono (Nat.le_succ _)) ?_)
    · rw [(parentNext_context hpn).1]
      exact hm.step hgood (hok _ hx'.mem).2 (hwords _ hx.mem) hr
    · exact StatusGuard.step_sound hx hpn hop (hok _ hx.mem).1 hr hm hg policy
    · exact fun mid j he hj => finish mid j he (by omega)
  | dest hop hpn hb _ ih =>
    refine SpineAll.cons hpn (after_of_other hop (by intro h; cases h))
      (ih (hx.next hpn) hpacket ht ?_ trivial (fun he => (hseen he).mono (Nat.le_succ _)) ?_)
    · rw [(parentNext_context hpn).1]; exact hm.burn hb
    · exact fun mid j he hj => finish mid j he (by omega)
  | jump _ hf hop hpn pb _ ih =>
    refine SpineAll.cons hpn (after_of_other hop (by intro h; cases h))
      (ih (hx.next hpn) (check_entry hpackets hf) (order_entry hcert hf) ?_ trivial
        (fun he => (prior_entry ht hseen he).mono (Nat.le_succ _)) ?_)
    · rw [(parentNext_context hpn).1]; exact (hm.popBurn pb).weaken hpacket
    · exact fun mid j he hj => finish mid j he (by omega)
  | ret _ hop hpn _ =>
    exact SpineAll.cons hpn (after_of_other hop (by intro h; cases h))
      (finish _ (k + 1) rfl (Nat.le_succ _) (hx.next hpn))
  | callHalt _ hf hop hpn pb _ ih =>
    refine SpineAll.cons hpn (after_of_other hop (by intro h; cases h))
      (ih (hx.next hpn) (check_entry hpackets hf) (order_entry hcert hf) ?_ trivial ?_
        (fun _ _ he => by cases he))
    · rw [(parentNext_context hpn).1]
      exact (hm.popBurn pb).weaken (Bool.and_eq_true_iff.mp hpacket).1
    · exact fun he => (prior_entry (Bool.and_eq_true_iff.mp ht).1 hseen he).mono (Nat.le_succ _)
  | callRet _ _ hf hop hpn pb _ _ _ ih1 ih2 =>
    refine SpineAll.cons hpn (after_of_other hop (by intro h; cases h))
      (ih1 (hx.next hpn) (check_entry hpackets hf) (order_entry hcert hf) ?_ trivial ?_ ?_)
    · rw [(parentNext_context hpn).1]
      exact (hm.popBurn pb).weaken (Bool.and_eq_true_iff.mp hpacket).1
    · exact fun he => (prior_entry (Bool.and_eq_true_iff.mp ht).1 hseen he).mono (Nat.le_succ _)
    · intro mid j he hj hmid
      cases he
      exact ih2 hmid (Bool.and_eq_true_iff.mp hpacket).2 (Bool.and_eq_true_iff.mp ht).2
        (Packet.Matches.init _ _) trivial (fun he => (hseen he).mono (by omega))
        (fun z u he hu => finish z u he (by omega))
  | pcAt hop hr hpn _ _ _ ih =>
    have hx' := hx.next hpn
    refine SpineAll.cons hpn (after_of_other hop (by intro he; cases he))
      (ih hx' hpacket ht ?_ trivial (fun he => (hseen he).mono (Nat.le_succ _)) ?_)
    · rw [(parentNext_context hpn).1]
      exact hm.step (by intro he; cases he) (hok _ hx'.mem).2 (hwords _ hx.mem) hr
    · exact fun mid j he hj => finish mid j he (by omega)
  | cut hop hpn =>
    exact SpineAll.last hpn fun he => ⟨k, hx, hseen (order_head ht (hop.symm.trans he))⟩

/-- The checked dominance theorem, under precisely the packet verifier's semantic premises. -/
theorem order_sound {cfg : Config} {wanted : Report → Bool} {entrySeen : Nat → Bool}
    {P : Frame.Run.Node → Frame → Prop} {c : Cert} {F : Frame.Run.Node}
    (hc : orderCheck cfg wanted entrySeen c = true) {ok : Option Report → Bool}
    (hpackets : check ok c cfg = true) (hfp : SpineAll FpNodeObs F) (hok : SpineAll NodeOk F)
    (hwords : SpineAll (fun x => cfg.storage.Holds (storageAt x.start.context.recipient x.start.state)) F)
    (policy : ∀ r (x : Frame.Run.Node) (child : Frame),
      wanted r = true → r.Matches x.start child.message.context → P x child)
    (run : SProg.RunPrefix c F) :
    SpineAll (AfterCall P F) F := by
  obtain ⟨_, hf, hs⟩ := run
  have hin := (Packet.Matches.init F.start.context.recipient F.start.state).weaken
    (Bool.and_eq_true_iff.mp hpackets).1
  have hzero : entrySeen 0 = false := by
    have he := (Bool.and_eq_true_iff.mp hc).1
    cases hh : entrySeen 0
    · rfl
    · rw [hh] at he; cases he
  exact order_sound_tree hc hpackets hfp hok hwords policy hs (spine_getElem_zero F)
    (check_entry hpackets hf) (order_entry hc hf) hin trivial
    (fun he => by rw [hzero] at he; cases he) (fun _ _ he => by cases he)

end Blanc.Lift.CallDataTrack
