import Blanc.Lift.AddressMask
import Blanc.Lift.CalldataSelectorWord
import Blanc.Lift.CallDataTrackRun
import Blanc.Composition.Uniswap.V4.Usdc.ProxyWindows

/-! # The USDC upgrader's reports for proxy calls

The proxy sees either a selector outside its administration interface, `upgradeTo` with
slot 2, or `changeAdmin` with slot 3. For `changeAdmin` the recipient also comes from the
upgrader's slot 1. The finite check accounts for short input by testing every truncation that
the proxy could zero-pad.
-/

namespace Blanc.V4.Usdc.UpgraderConduct

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.CallDataTrack Blanc.Lift.FreePtr
  Blanc.V4.Usdc.ProxyWalk

def Report.selectors (r : Report) : List Nat :=
  match r.size with
  | some sz => [calldataSelector (r.header.take sz.toNat)]
  | none => (List.range 5).map fun n => calldataSelector (r.header.take n)

private theorem Report.sel_mem {r : Report} {s : Frame.Running} {ctx : CallContext}
    (h : r.Matches s ctx) : calldataSelector ctx.calldata ∈ Report.selectors r := by
  have hsel : calldataSelector ctx.calldata = calldataSelector (r.header.take ctx.calldata.length) := by
    rw [← calldataSelector_take_four ctx.calldata, h.1]
  unfold Report.selectors
  split
  · rename_i sz hsz
    rw [h.2.1 _ hsz] at hsel
    exact List.mem_singleton.mpr hsel
  · apply List.mem_map.mpr
    let n := min 4 ctx.calldata.length
    refine ⟨n, List.mem_range.mpr (by dsimp only [n]; omega), ?_⟩
    rw [← calldataSelector_take_four (r.header.take ctx.calldata.length), List.take_take] at hsel
    exact hsel.symm

/-- Accept a selector and check the argument and recipient provenance of the admin calls. -/
def acceptsSelector (r : Report) (n : Nat) : Bool :=
  decide (n < 2 ^ 32) &&
    if n = 0x3659cfe6 then
      decide (r.argumentSlot = some 2) && (r.size.any fun sz => decide (36 ≤ sz.toNat))
    else if n = 0x8f283970 then
      decide (r.argumentSlot = some 3) && decide (r.recipientSlot = some 1) &&
        (r.size.any fun sz => decide (36 ≤ sz.toNat))
    else n != 0x4f1ef286

def accepts : Option Report → Bool
  | some r => (Report.selectors r).all (acceptsSelector r)
  | none => false

/-- The packet read at a spawning node, with the recipient for a handback included. -/
def CallConductAt (s : Frame.Running) (ctx : CallContext) : Prop :=
  let S := storageAt s.context.recipient s.state
  (selW ctx = selUpgradeTo ∧ argW ctx = S.get 2 &&& mask160) ∨
    (selW ctx = selChangeAdmin ∧ argW ctx = S.get 3 &&& mask160 ∧
      ctx.recipient = (S.get 1 &&& mask160).toAddress) ∨
    (selW ctx ≠ selUpgradeTo ∧ selW ctx ≠ selUpgradeToAndCall ∧ selW ctx ≠ selChangeAdmin)

private theorem arg_of_matches {r : Report} {s : Frame.Running} {ctx : CallContext} {k : U256}
    (h : r.Matches s ctx) (hk : r.argumentSlot = some k)
    (hsize : (r.size.any fun sz => decide (36 ≤ sz.toNat)) = true) :
    argW ctx = (storageAt s.context.recipient s.state).get k &&& mask160 := by
  cases hs : r.size with
  | none => rw [hs] at hsize; cases hsize
  | some sz =>
    have hh : 36 ≤ sz.toNat := by
      simpa only [hs, Option.any_some, decide_eq_true_eq] using hsize
    have hlen : 32 ≤ (ctx.calldata.drop 4).length := by
      rw [List.length_drop, h.2.1 sz hs]
      omega
    have harg := h.2.2.1 k hk
    change Bytes.toU256 ((ctx.calldata.drop 4).take 32) =
      (storageAt s.context.recipient s.state).get k &&& mask160 at harg
    unfold argW List.sliceD
    rw [List.takeD_eq_take _ hlen, harg]
    apply U256.toNat_inj
    change (U256.and (U256.and _ mask160) mask160).toNat = (U256.and _ mask160).toNat
    simp only [U256.toNat_and, Nat.and_assoc, Nat.and_self]

/-- Read the proxy's selector word from the call tracer's selector. -/
theorem selector_eq {ctx : CallContext} {n : Nat}
    (hn : n < 2 ^ 32) (h : calldataSelector ctx.calldata = n) : selW ctx = n.toU256 := by
  have hs := calldataSelectorWord_shr h hn
  unfold selW
  rw [← selectorWord_shr_eq_div_and]
  exact hs

theorem accepts_sound {note : Option Report} {s : Frame.Running} {ctx : CallContext}
    (hc : accepts note = true) (hm : ∀ r, note = some r → r.Matches s ctx) :
    CallConductAt s ctx := by
  cases note with
  | none => cases hc
  | some r =>
    let n := calldataSelector ctx.calldata
    have tested := List.all_eq_true.mp hc n (Report.sel_mem (hm r rfl))
    unfold acceptsSelector at tested
    obtain ⟨hwidth, htest⟩ := Bool.and_eq_true_iff.mp tested
    have hn : n < 2 ^ 32 := of_decide_eq_true hwidth
    have hs : selW ctx = n.toU256 := selector_eq hn rfl
    by_cases hu : n = 0x3659cfe6
    · rw [ite_eq_left hu, Bool.and_eq_true, decide_eq_true_eq] at htest
      have hsel : selW ctx = selUpgradeTo := hs.trans (congrArg Nat.toU256 hu)
      have harg := arg_of_matches (hm r rfl) htest.1 htest.2
      exact .inl ⟨hsel, harg⟩
    · rw [ite_eq_right hu] at htest
      by_cases ha : n = 0x8f283970
      · rw [ite_eq_left ha] at htest
        simp only [Bool.and_eq_true, decide_eq_true_eq] at htest
        have hsel : selW ctx = selChangeAdmin := hs.trans (congrArg Nat.toU256 ha)
        have harg := arg_of_matches (hm r rfl) htest.1.1 htest.2
        have hrec := (hm r rfl).2.2.2 _ htest.1.2
        exact .inr (.inl ⟨hsel, harg, hrec⟩)
      · rw [ite_eq_right ha] at htest
        have hc' : n ≠ 0x4f1ef286 := bne_iff_ne.mp htest
        refine .inr (.inr ⟨?_, ?_, ?_⟩)
        all_goals
          rw [hs]
          intro he
          have he' := congrArg U256.toNat he
          rw [U256.toNat_toU256_of_lt (by omega)] at he'
          first | exact hu he' | exact ha he' | exact hc' he'

/-- The packet is a single `changeAdmin` selector, with its original proxy and admin words. -/
def wantedHandback (r : Report) : Bool :=
  decide (Report.selectors r = [0x8f283970]) &&
    decide (r.argumentSlot = some 3) && decide (r.recipientSlot = some 1) &&
    (r.size.any fun sz => decide (36 ≤ sz.toNat))

/-- A call from the upgrader to its stored proxy that names the stored new administrator. -/
def HandbackAt (x : Frame.Run.Node) (child : Frame) : Prop :=
  let store := storageAt x.start.context.recipient x.start.state
  child.message.context.recipient.toU256 = store.get 1 &&& mask160 ∧
    selW child.message.context = selChangeAdmin ∧
    argW child.message.context = store.get 3 &&& mask160

theorem wantedHandback_sound (r : Report) (x : Frame.Run.Node) (child : Frame)
    (h : wantedHandback r = true) (hm : r.Matches x.start child.message.context) :
    HandbackAt x child := by
  simp only [wantedHandback, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hsel, harg⟩, hrec⟩, hsz⟩ := h
  have he := Report.sel_mem hm
  rw [hsel, List.mem_singleton] at he
  refine ⟨?_, selector_eq (by decide) he, arg_of_matches hm harg hsz⟩
  have ht := hm.2.2.2 _ hrec
  rw [ht]
  change (((storageAt x.start.context.recipient x.start.state).get 1 &&&
    Nat.toU256 (2 ^ 160 - 1)).toAddress).toU256 =
      (storageAt x.start.context.recipient x.start.state).get 1 &&& Nat.toU256 (2 ^ 160 - 1)
  rw [mask160_eq_toAddress_toU256, toAddress_toU256]

/-- Connect the checked report to any recorded CALL on the upgrader's own frame. -/
theorem callConduct_of_check {C : ByteArray} {c : Cert} {cfg : Config} (hc : Cert.check C c = true)
    (ht : check accepts c cfg = true) {F : Frame.Run.Node} (hcode : F.start.context.code = C)
    (hpc : F.start.pc = 0) (hfp : SpineAll FpNodeObs F) (hok : SpineAll NodeOk F)
    (hs : SpineAll (fun x => cfg.storage.Holds (storageAt x.start.context.recipient x.start.state)) F)
    {event : Frame.Run.Call} (he : event ∈ Frame.Run.calls F.run)
    (hsite : event.site.node ∈ Frame.Run.spine F.run)
    (hop : event.site.node.start.getOp = some (.next (.message .call))) :
    CallConductAt event.site.node.start event.child.message.context := by
  obtain ⟨note, accepted, observed⟩ :=
    Observes.of_mem (sound ht (lift_prefix_node hc hcode hpc) hfp hok hs event.site.node hsite) he hop
  exact accepts_sound accepted observed

end Blanc.V4.Usdc.UpgraderConduct
