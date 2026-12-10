import Blanc.Lift.UniswapV4.PositionManager.ApprovalSites
import Blanc.Lift.UniswapV4.PoolManager.DispatchPrefix
import Blanc.Lift.SpineStoreWalk
import Blanc.Lift.WordBits

/-! # Walking the deployed approval entries to an actual persistent store

The walk is over a prefix run (`SFunc.RunPrefix`), so it covers every frame, whatever its exit. -/

namespace Blanc.Lift.UniswapV4.PositionManager.ApprovalWalk

open Jaune Blanc.Lift Blanc.Chain
open ApprovalSites
open PoolManager (SelectorRoute findSelector)

private def storeFree : List Bool :=
  (List.range cert.prog.length).map fun i => [1, 27, 112, 155, 202].contains i

theorem storeFree_checked : entriesNoSStore cert.prog storeFree = true := by decide +kernel

private def decoderOnly : List Bool := (List.range cert.prog.length).map (· == 155)

private theorem decoder_mem : entriesNoMemWriteOnRet cert.prog decoderOnly = true := by decide +kernel
private theorem decoder_world : entriesNoWorldWrite cert.prog decoderOnly = true := by decide +kernel

/-- The address validator discards its copied argument on return and leaves the prior caller
stack, memory and world intact. If it rejects, the path to the store ends. -/
theorem BeforeStore.addressCheck {F w nd : Frame.Run.Node} {P : Prop} {f : SFunc}
    {endN : Option Frame.Run.Node} {ctx : CallContext} {mem : Memory} {W : World}
    {arg ret dest : U256} {rest : List U256} (run : SFunc.RunPrefix cert nd (.callNext 155 f) endN)
    (hc : nd.start.context = ctx) (hst : nd.start.state.stack = dest :: arg :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = W)
    (k : ∀ mid, SFunc.RunPrefix cert mid f endN → mid.start.context = ctx →
      mid.start.state.stack = rest → mid.start.state.memory.ByteEq mem → mid.start.state.world = W →
      BeforeStore F w P mid endN) : BeforeStore F w P nd endN := by
  cases run with
  | cut hop hpn => exact SpineCut.cut (R := BeforeStore F w P) hop rfl (by intro h; cases h) hpn
  | callHalt d hg hop next burn subrun =>
    cases Option.some.inj (hg.symm.trans (show cert.prog[155]? = some t_0295_c155 from rfl))
    exact SpineStep.step (R := BeforeStore F w P) hop rfl (by intro h; cases h) next
      (BeforeStore.close storeFree_checked subrun (by decide +kernel) (fun _ h => by cases h))
  | @callRet _ nx mid _ e _ _ _ d he hg hop next burn subrun hstack cont =>
    have subrun := subrun.toSpine
    have st := burn.stack_eq
    rw [hst, List.singleton_append] at st
    have enterStack := (List.cons.inj st).2.symm
    cases Option.some.inj (he.symm.trans (show cert.entries[155]? = some ⟨0x295, [.unk, .ret], 0⟩ from rfl))
    obtain ⟨out, empty, stack⟩ := hstack
    rw [List.length_eq_zero_iff] at empty
    subst out
    have midStack : mid.start.state.stack = rest := by rw [stack, enterStack]; rfl
    have midMem := (subrun.noMemWriteOnRet_of_entry decoder_mem (by decide +kernel) hg).trans
      (byteEq_of_eq burn.memory_eq hm)
    have midWorld := (subrun.world_eq_of_entry decoder_world (by decide +kernel) hg).trans (burn.world_eq.trans hw)
    have midCtx := subrun.end_context.1.trans ((parentNext_context next).1.trans hc)
    apply SpineStep.step (R := BeforeStore F w P) hop rfl (by intro h; cases h) next
    intro loc later stored
    refine subrun.noSStore_of_entry (P := fun x => x = w → P) storeFree_checked
      (by decide +kernel) hg ?_ w later stored rfl
    intro endNode h x hx store equal
    cases Option.some.inj h
    subst x
    have suffix := subrun.returnAt (o := ⟨some F⟩)
      (fun root hr => by cases Option.some.inj hr; exact loc) F rfl
    exact k _ cont midCtx midStack midMem midWorld suffix hx store

/-- A certified closed subrun with no persistent store cannot contain a target. -/
theorem noStore {nd : Frame.Run.Node} {f : SFunc} (run : SFunc.RunPrefix cert nd f none)
    (quiet : f.noSStore storeFree = true) : SpineSStoreP nd (fun _ => False) :=
  run.noSStore_of_tree storeFree_checked quiet (fun _ h => by cases h)

theorem stackAddressMask (x : U256) :
    ((Bytes.toU256 [1] <<< (Bytes.toU256 [0xa0]).toNat) - Bytes.toU256 [1]).and x =
      x.toAddress.toU256 := by
  rw [show ((Bytes.toU256 [1] <<< (Bytes.toU256 [0xa0]).toNat) - Bytes.toU256 [1]) =
      PoolManager.mask160 from by decide]
  change PoolManager.mask160 &&& x = x.toAddress.toU256
  rw [WordBits.U256.and_comm]
  exact PoolManager.mask160_and_toAddress_toU256 x

theorem callerMask (a : Address) :
    a.toU256.and ((Bytes.toU256 [1] <<< (Bytes.toU256 [0xa0]).toNat) - Bytes.toU256 [1]) =
      a.toU256 := by
  have eq := stackAddressMask a.toU256
  change ((Bytes.toU256 [1] <<< (Bytes.toU256 [0xa0]).toNat) - Bytes.toU256 [1]) &&& a.toU256 = _ at eq
  rw [WordBits.U256.and_comm, toAddress_toU256] at eq
  exact eq

private def wrapper : ApprovalEntry → Nat
  | .approve => 336
  | .setApprovalForAll => 360
  | .revokeNonce => 333

def body : ApprovalEntry → SFunc
  | .approve => t_0277_c336
  | .setApprovalForAll => t_01ff_c360
  | .revokeNonce => t_0286_c333

private theorem routeExists (e : ApprovalEntry) :
    Nonempty (SelectorRoute e.selector t_0032_c0 (wrapper e)) := by
  have found : (findSelector e.selector 29 t_0032_c0).map Subtype.val = some (wrapper e) := by
    cases e <;> decide +kernel
  cases routeEq : findSelector e.selector 29 t_0032_c0 with
  | none => rw [routeEq] at found; cases found
  | some route =>
    have eq : route.val = (wrapper e) := by rw [routeEq, Option.map_some, Option.some.injEq] at found; exact found
    exact ⟨eq ▸ route.property⟩

private theorem wrapperChecked (e : ApprovalEntry) : cert.prog[(wrapper e)]? = some (body e) := by
  cases e <;> rfl

private theorem ne_first (e : ApprovalEntry) : e.selector ≠ Bytes.toU256 [0x2a, 0x3e, 0x3a] := by
  cases e <;> decide

/-- Follow the actual dispatcher to the selected wrapper. A short input follows the checked
store-free arm, including `receive`. -/
theorem dispatch (e : ApprovalEntry) {F w nd : Frame.Run.Node} {P : Prop} {ctx : CallContext} {mem : Memory}
    {W : World} (selector : Bytes.toU256 (ctx.calldata.sliceD 0 32 0) >>>
      (Bytes.toU256 [0xe0]).toNat = e.selector)
    (hs : SFunc.RunPrefix cert nd t_0000_c0 none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = []) (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = W)
    (body : ∀ nx, SFunc.RunPrefix cert nx (body e) none → nx.start.context = ctx →
      nx.start.state.stack = [e.selector] →
      nx.start.state.memory.ByteEq (mem.write 64 (Bytes.toU256 [0x80]).toBytes) →
      nx.start.state.world = W → BeforeStore F w P nx none) : BeforeStore F w P nd none := by
  obtain ⟨route⟩ := routeExists e
  dsimp only [t_0000_c0] at hs
  repeat step_spine_input
  apply cpsPre_branch hs hc hst hm hw
  · intro nx _ short _ _ _ _
    exact BeforeStore.close storeFree_checked short (by decide +kernel) (fun _ h => by cases h)
  · intro nx _ hs hc hst hm hw
    dsimp only [t_0022_c0] at hs
    repeat step_spine_input
    rw [show (Bytes.toU256 []).toNat = 0 from rfl, selector] at hst
    apply cpsPre_branch hs hc hst hm hw
    · intro nx _ hs hc stack hm hw
      exact route.enterPrefix (wrapperChecked e) hs hc stack hm hw body
    · intro _ nonzero _ _ _ _ _
      exact (ne_first e (U256.eqCheck_ne_zero_iff.mp nonzero).symm).elim

end Blanc.Lift.UniswapV4.PositionManager.ApprovalWalk
