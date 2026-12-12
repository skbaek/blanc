import Blanc.Lift.GasDelegate
import Blanc.Lift.Usdc.Proxy.GasReturn

/-! # Gas and return value of the delegated USDC transfer -/

namespace Blanc.Lift.Usdc.Proxy.Payment

open Jaune Blanc.Lift

variable {ctx : CallContext} {W : World}

/-- Proxy-side facts needed at the start of the frame. -/
structure Request (ctx : CallContext) (W : World) : Prop where
  runtime : ctx.code = code
  fork : WalkRules ctx.block.fork
  size : ctx.calldata.length = 68
  sel : selector ctx = 0xa9059cbb
  different : mask &&& ctx.caller.toU256 ≠ mask &&& admin ctx W
  direct : getDelegatedCodeAddress (W.state.get (impl ctx W).toAddress).code = none
  ordinary : ¬ ctx.block.rules.isPrecompile (impl ctx W).toAddress
  depth : ctx.depthLeft ≠ 0

def saved (ctx : CallContext) (W : World) : List U256 :=
  [impl ctx W, 0x211, 0x75, 0xa9059cbb]

def delegate (ctx : CallContext) (W : World) (s : Frame.State) (grant access : Nat) : Frame :=
  let a := (impl ctx W).toAddress
  ⟨callMessage ctx grant ctx.value ctx.caller ctx.recipient a false false
      ctx.calldata (W.state.get a).code false,
    callCheckpoint s a (saved ctx W) (grant + access) [(0, 68), (0, 0)]⟩

theorem atDelegate {s : Frame.State} {G : Nat} (R : Request ctx W)
    (h : Sh W s [] Memory.empty G 0) (hg : 7245 ≤ G) (big : G + 4000 < 2 ^ 256) :
    Reach ⟨0, ctx, s⟩ fun q => q.pc = 0x690 ∧ q.context = ctx ∧
      ∃ G' access, G ≤ G' ∧ G' ≤ G + 4000 ∧ access ≤ 2600 ∧
        Sh W q.state (delegateStack ctx W G') (requestMem ctx) G' 4645 ∧
        step q = .ok (.spawn
          (delegate ctx W q.state (except64th (G' - 4645 - access)) access)
          ⟨.call 0 0, false⟩ 0x691) := by
  refine fallback R.runtime R.size R.sel h (by omega) fun _ h =>
    toGuard R.runtime R.fork h (by omega) fun _ G₁ lo hi h =>
    toLookup R.runtime R.different h (by omega) fun _ h =>
    readSlot R.runtime R.fork implSteps implKey_eq (by decide +kernel) (ret := 0x20c)
      (by decide) h (by omega) (by decide) fun _ G' lo' hi' h =>
    toGas R.runtime R.size h (by omega) fun s' h => Reach.here ?_
  unfold delegateStack at h
  obtain ⟨a, bound, spawned⟩ := Sh.delegatecall_step (pc := 0x690) h R.runtime
    (by decide +kernel) R.fork R.direct R.depth (by rw [requestMem_size]; decide) (by omega) (by omega)
  refine ⟨rfl, rfl, G', a, by omega, by omega, bound, h, ?_⟩
  have bytes : Array.sliceD (requestMem ctx).data (0 : U256).toNat (68 : U256).toNat 0 =
      ctx.calldata := requestMem_bytes R.size
  rw [bytes] at spawned
  exact spawned

/-- The proxy charges 44 gas after a successful one-word reply. -/
theorem resumeWord {s : Frame.State} {G grant access : Nat}
    {output : Bytes} {g : Nat} {meter : StateGasMeter} {Wr : World} {sub : Substate} {trail : Trail}
    (R : Request ctx W) (h : Sh W s (delegateStack ctx W G) (requestMem ctx) G 4645)
    (len : output.length = 32) (paid : 44 ≤ G - 4645 - (grant + access) + g) :
    ∃ resumed, resumeCaller ctx.block.rules (delegate ctx W s grant access)
      ⟨.call 0 0, false⟩ (.ok (.success output g meter Wr sub trail)) = .ok resumed ∧
      Reach ⟨0x691, ctx, resumed⟩ fun q => ∃ out,
        Nonempty (Frame.Run q (.exit (.ok (.finished output out)))) ∧ out.world = Wr ∧
        out.machine.gasLeft = G - 4645 - (grant + access) + g - 44 := by
  obtain ⟨resumed, restarted, after, reply⟩ :=
    resumeCallSuccessNoCopy (child := delegate ctx W s grant access) (W := Wr)
      (offset := 0) (output := output) (returnedGas := g) (meter := meter) (sub := sub)
      (trail := trail) (S := saved ctx W) R.fork rfl
      (by simp only [saved, List.length_cons, List.length_nil]; omega)
  have memory : (delegate ctx W s grant access).checkpoint.memory = requestMem ctx := by
    change s.machine.memory.extends [(0, 68), (0, 0)] = _
    rw [h.memory]
    exact extends_of_inside (by rw [requestMem_size]; decide)
  have gas : (delegate ctx W s grant access).checkpoint.gasLeft = G - 4645 - (grant + access) := by
    change s.machine.gasLeft - (grant + access) = _
    rw [h.gas]
  rw [memory, gas] at after
  exact ⟨resumed, restarted, proxyReturn R.runtime after (requestMem_size ctx)
    (by simp only [saved, List.length_cons, List.length_nil]; omega) reply len paid⟩

/-- The context delivered to the implementation, with the proxy's caller and storage. -/
def delegated (ctx : CallContext) (W : World) : CallContext :=
  { ctx with depthLeft := ctx.depthLeft - 1, code := (W.state.get (impl ctx W).toAddress).code }

/-- Supplying the implementation's successful transfer suffices. The 63/64 cap
limits the child, and we charge only what the child spends plus the proxy's own work. -/
theorem transfer {s : Frame.State} {G gas budget : Nat} {output : Bytes} {Q : World → Prop}
    (R : Request ctx W) (h : Sh W s [] Memory.empty G 0)
    (funded : gas ≤ G) (big : G + 4000 < 2 ^ 256)
    (grantFloor : budget ≤ except64th (gas - 7245))
    (price : 7245 + budget + 44 ≤ gas) (len : output.length = 32)
    (body : ∀ (t : Frame.State) (g : Nat), budget ≤ g → g ≤ G + 4000 →
      Sh W t [] Memory.empty g 0 →
      ∃ out, Nonempty (Frame.Run ⟨0, delegated ctx W, t⟩ (.exit (.ok (.finished output out)))) ∧
        Q out.world ∧ g ≤ out.machine.gasLeft + budget) :
    ∃ out, Nonempty (Frame.Run ⟨0, ctx, s⟩ (.exit (.ok (.finished output out)))) ∧
      Q out.world ∧ G ≤ out.machine.gasLeft + gas := by
  obtain ⟨⟨pc, c, st⟩, ⟨path⟩, atCall, same, G', a, lo, hi, cost, shape, spawn⟩ :=
    atDelegate R h (by omega) big
  change pc = 0x690 at atCall
  change c = ctx at same
  subst pc c
  let grant := except64th (G' - 4645 - a)
  let child := delegate ctx W st grant a
  have floor : budget ≤ grant := grantFloor.trans (except64th_mono (by omega))
  have cap : grant ≤ G' - 4645 - a := by unfold grant except64th; omega
  obtain ⟨⟨pc, c, t⟩, entered, zero, context, initial⟩ :=
    enter_delegate_fresh (f := child) (a := (impl ctx W).toAddress) rfl rfl rfl R.ordinary
  change pc = 0 at zero
  change c = delegated ctx W at context
  subst pc c
  change Sh st.world t [] Memory.empty grant 0 at initial
  change Sh W st _ _ _ _ at shape
  rw [shape.world] at initial
  obtain ⟨result, ⟨ran⟩, ok, spent⟩ := body t grant floor (by omega) initial
  have settled : ∃ sub trail, settle child (.finished output result) =
      .ok (.success output result.machine.gasLeft result.machine.stateGas result.world sub trail) := by
    rw [MessageExecution.settle_ok_call child output result rfl]
    exact ⟨_, _, rfl⟩
  obtain ⟨sub, trail, settled⟩ := settled
  obtain ⟨resumed, restarted, q, ⟨suffix⟩, out, ⟨done⟩, world, left⟩ :=
    resumeWord (grant := grant) (access := a) (Wr := result.world) (sub := sub) (trail := trail)
      (meter := result.machine.stateGas) (g := result.machine.gasLeft) R shape len (by omega)
  obtain ⟨whole⟩ := followSettledCall spawn entered ran settled restarted (Frame.Run.append suffix.1 done)
  exact ⟨out, ⟨Frame.Run.append path.1 whole⟩, world.symm ▸ ok, by omega⟩

end Blanc.Lift.Usdc.Proxy.Payment
