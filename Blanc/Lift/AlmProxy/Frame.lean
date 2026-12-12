import Blanc.Lift.AlmProxy.BundleReply

/-!
# `ALMProxy.doCall`, the frame

The whole frame of `doCall(target, data)` on ALMProxy's runtime (`DoCallReq`), for a caller holding
`CONTROLLER` (`roleBits`) and a request of `33` bytes or more:

* `doCall_spawns`: the frame runs without a call to its `CALL` at `0x598`, the world unchanged,
  and the `CALL` opens `almChild`: a call to the target from the proxy, moving no value, on the
  request (`almChild_calldata`), with all but one 64th of the gas left after the access cost.
* `doCall_finishes`: if that child runs and settles successfully with a supported reply and the
  frame keeps `postCall` after it, the frame finishes in the child's world.
-/

namespace Blanc.Lift.AlmProxy.Walk

open Jaune Blanc.Lift

variable {ctx : CallContext} {W : World} {L : Nat}

/-- **The child `doCall`'s `CALL` opens**: the target's code run from the proxy (the frame's
recipient) on the request at the free-memory pointer of `memD`, moving no value, with `grant` gas;
the caller's checkpoint (`callStack` under the `CALL`'s operands) has paid `grant` and the access
`acc`. -/
def almChild (ctx : CallContext) (W : World) (s : Frame.State) (L grant acc : Nat) : Frame :=
  ⟨callMessage ctx grant 0 ctx.recipient (tgtW ctx).toAddress (tgtW ctx).toAddress true false
      (Array.sliceD (memD ctx.calldata L ctx.caller).data (fmpW L).toNat L.toU256.toNat 0)
      (W.state.get (tgtW ctx).toAddress).code false,
    callCheckpoint s (tgtW ctx).toAddress (callStack ctx L) (grant + acc)
      [((fmpW L).toNat, L.toU256.toNat), ((fmpW L).toNat, (0 : U256).toNat)]⟩

/-- Where the child's reply goes: an empty window at the free-memory pointer. -/
def almPending (L : Nat) : Pending := ⟨.call (fmpW L).toNat (0 : U256).toNat, false⟩

theorem almChild_calldata (s : Frame.State) (grant acc : Nat) (hL : L < 2 ^ 32) :
    (almChild ctx W s L grant acc).message.context.calldata =
      ctx.calldata.sliceD (U256.toNat 0x64) L.toU256.toNat 0 :=
  memD_input ctx.calldata ctx.caller hL

theorem almChild_gas (s : Frame.State) (grant acc : Nat) :
    (almChild ctx W s L grant acc).message.gas = grant := rfl

theorem inside_call (hL : L < 2 ^ 32) (hn : 2 ≤ rounds L) :
    memorySizeAfterAccesses (memD ctx.calldata L ctx.caller).size
      [((fmpW L).toNat, L.toU256.toNat), ((fmpW L).toNat, (0 : U256).toNat)] =
        (memD ctx.calldata L ctx.caller).size := by
  have hLn : L.toU256.toNat = L := toNat_lit (by omega)
  have h32 : L ≤ 32 * rounds L := by unfold rounds; omega
  simp only [memorySizeAfterAccesses]
  rw [hLn, show (0 : U256).toNat = 0 by decide, memD_size _ _ hL hn, msa_in halD (by
    rw [fmp_toNat hL]; omega)]
  unfold memorySizeAfterAccess
  rw [ite_eq_left rfl]

/-- **`doCall` to its `CALL`**: from pc `0`, a run without a call reaches pc `0x598` with the world
`W` it was entered with, the start figure `G'` between `G` and `G + 2000`, and the `CALL` opening
`almChild` with all but one 64th of what is left after `preCall L` and the access `acc ≤ 2600`. -/
theorem doCall_spawns {s : Frame.State} {G : Nat} (R : DoCallReq ctx L) (hn : 2 ≤ rounds L)
    (hrole : roleBits W ctx ≠ 0) (h0 : Sh W s [] Memory.empty G 0)
    (hg : preCall L + 2600 ≤ G) (hG : G + 2000 < 2 ^ 256)
    (hnd : getDelegatedCodeAddress (W.state.get (tgtW ctx).toAddress).code = none)
    (depth : ctx.depthLeft ≠ 0) :
    Reach ⟨0, ctx, s⟩ fun q => q.pc = 0x598 ∧ q.context = ctx ∧ ∃ G' acc, G ≤ G' ∧
      G' ≤ G + 2000 ∧ acc ≤ 2600 ∧
      Sh W q.state ((G' - preCall L).toU256 :: tgtW ctx :: 0 :: fmpW L :: L.toU256 :: fmpW L :: 0 ::
        callStack ctx L) (memD ctx.calldata L ctx.caller) G' (preCall L) ∧
      step q = .ok (.spawn (almChild ctx W q.state L (except64th (G' - preCall L - acc)) acc)
        (almPending L) 0x599) := by
  refine toCall R hn hrole h0 (by omega) fun s' G' hG1 hG2 h => Reach.here ⟨rfl, rfl, ?_⟩
  obtain ⟨acc, bounded, spawned⟩ := Sh.call_step (pc := 0x598) h R.code
    (nextAt_trie (by decide +kernel)) R.fork hnd depth
    (by rw [inside_call R.len hn, Nat.sub_self]) (by omega) (by omega)
  exact ⟨G', acc, hG1, hG2, bounded, h, spawned⟩

/-- An empty reply requires code at the target. A bundled request gets six words back
and bypasses the code-size check. -/
def SupportedReply (L : Nat) (ctx : CallContext) (Wr : World) (output : Bytes) : Prop :=
  (output = [] ∧ codeW Wr ctx ≠ 0) ∨ (L = 964 ∧ output.length = 192)

/-- A successful child with either supported reply resumes `doCall` to its end. -/
theorem doCall_resumes {s : Frame.State} {G' grant acc : Nat} {g : Nat} {meter : StateGasMeter}
    {Wr : World} {sub : Substate} {trail : Trail} (R : DoCallReq ctx L) (hn : 2 ≤ rounds L)
    (h : Sh W s ((G' - preCall L).toU256 :: tgtW ctx :: 0 :: fmpW L :: L.toU256 :: fmpW L :: 0 ::
      callStack ctx L) (memD ctx.calldata L ctx.caller) G' (preCall L))
    {output : Bytes} (accepted : SupportedReply L ctx Wr output)
    (left : postCall ≤ G' - preCall L - (grant + acc) + g) :
    ∃ resumed, resumeCaller ctx.block.rules (almChild ctx W s L grant acc) (almPending L)
      (.ok (.success output g meter Wr sub trail)) = .ok resumed ∧
      Reach ⟨0x599, ctx, resumed⟩ fun q => q.pc = 0xe0 ∧ q.context = ctx ∧ ∃ bytes out,
        Nonempty (Frame.Run q (.exit (.ok (.finished bytes out)))) ∧ out.world = Wr := by
  obtain ⟨resumed, restarted, after, reply⟩ :=
    resumeCallSuccessNoCopy (child := almChild ctx W s L grant acc) (W := Wr)
      (offset := (fmpW L).toNat) (output := output) (returnedGas := g) (meter := meter)
      (sub := sub) (trail := trail) (S := callStack ctx L) R.fork rfl
      (by simp only [callStack, List.length_cons, List.length_nil]; omega)
  have savedMemory : (almChild ctx W s L grant acc).checkpoint.memory =
      memD ctx.calldata L ctx.caller := by
    change s.machine.memory.extends _ = _
    rw [h.memory]
    exact Memory.extends_inside (inside_call R.len hn)
  have savedGas : (almChild ctx W s L grant acc).checkpoint.gasLeft =
      G' - preCall L - (grant + acc) := by
    change s.machine.gasLeft - (grant + acc) = _
    rw [h.gas]
  rw [savedMemory, savedGas] at after
  refine ⟨resumed, restarted, ?_⟩
  rcases accepted with ⟨rfl, hcode⟩ | ⟨rfl, hlen⟩
  · exact (afterCall R hn reply hcode after (by omega)).mono fun q ⟨pc, c, out, run, w, _⟩ =>
      ⟨pc, c, doCallReply, out, run, w⟩
  · exact (afterBundle R reply hlen after (by omega)).mono fun q ⟨pc, c, bytes, out, run, w, _⟩ =>
      ⟨pc, c, bytes, out, run, w⟩

/-- **`doCall`, the frame**: from pc `0` the frame reaches its `CALL` (`doCall_spawns`); if the
child it opens runs and settles successfully with a supported reply in world `Wr`,
leaving the frame `postCall`, the frame finishes in `Wr`. -/
theorem doCall_finishes {s : Frame.State} {G : Nat} (R : DoCallReq ctx L) (hn : 2 ≤ rounds L)
    (hrole : roleBits W ctx ≠ 0) (h0 : Sh W s [] Memory.empty G 0)
    (hg : preCall L + 2600 ≤ G) (hG : G + 2000 < 2 ^ 256)
    (hnd : getDelegatedCodeAddress (W.state.get (tgtW ctx).toAddress).code = none)
    (depth : ctx.depthLeft ≠ 0) :
    ∃ q, Nonempty (CallFreePrefix ⟨0, ctx, s⟩ q) ∧ q.pc = 0x598 ∧ q.context = ctx ∧
      q.state.world = W ∧ ∃ G' acc, G ≤ G' ∧ G' ≤ G + 2000 ∧ acc ≤ 2600 ∧
      step q = .ok (.spawn (almChild ctx W q.state L (except64th (G' - preCall L - acc)) acc)
        (almPending L) 0x599) ∧
      ∀ (running : Frame.Running) (raw : Frame.Exit) (g : Nat) (meter : StateGasMeter) (Wr : World)
        (sub : Substate) (trail : Trail) (output : Bytes),
        enter (almChild ctx W q.state L (except64th (G' - preCall L - acc)) acc) = .run running →
        Frame.Run running (.exit (.ok raw)) →
        settle (almChild ctx W q.state L (except64th (G' - preCall L - acc)) acc) raw =
          .ok (.success output g meter Wr sub trail) →
        SupportedReply L ctx Wr output →
        postCall ≤ G' - preCall L - (except64th (G' - preCall L - acc) + acc) + g →
        ∃ bytes out, Nonempty (Frame.Run ⟨0, ctx, s⟩ (.exit (.ok (.finished bytes out)))) ∧
          out.world = Wr := by
  obtain ⟨⟨pc, actual, st⟩, ⟨path⟩, atCall, sameContext, G', acc, hG1, hG2, bounded, h, spawned⟩ :=
    doCall_spawns R hn hrole h0 hg hG hnd depth
  change pc = 0x598 at atCall
  change actual = ctx at sameContext
  subst pc actual
  refine ⟨_, ⟨path⟩, rfl, rfl, h.world, G', acc, hG1, hG2, bounded, spawned, ?_⟩
  intro running raw g meter Wr sub trail output entered run settled accepted left
  obtain ⟨resumed, restarted, walk⟩ := doCall_resumes (meter := meter) (sub := sub)
    (trail := trail) R hn h accepted left
  obtain ⟨⟨pc, actual, st'⟩, ⟨path'⟩, atReturn, sameContext', bytes, out, ⟨tail⟩, world⟩ := walk
  change pc = 0xe0 at atReturn
  change actual = ctx at sameContext'
  subst pc actual
  obtain ⟨whole⟩ := followSettledCall spawned entered run settled restarted
    (Frame.Run.append path'.1 tail)
  exact ⟨bytes, out, ⟨Frame.Run.append path.1 whole⟩, world⟩

end Blanc.Lift.AlmProxy.Walk
