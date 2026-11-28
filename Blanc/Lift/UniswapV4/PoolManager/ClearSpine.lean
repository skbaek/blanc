import Blanc.Lift.UniswapV4.PoolManager.ClearBody
import Blanc.Lift.UniswapV4.PoolManager.ClearSpineTail

/-! The native clear spine hashes the caller's exact delta key before its successful halt. -/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift Blanc.Chain Blanc.V4

/-- The valid address encoded by the clear arm's first ABI argument. -/
def clearCurrency (ctx : CallContext) : Address := (clearTokenWord ctx).toAddress

/-- The read and the update use the same canonical delta slot. -/
theorem clearDeltaSlot_eq (ctx : CallContext) :
    clearDeltaSlot ctx = (hashSlot (deltaPre ctx.caller (clearCurrency ctx)) 0).toU256 := by
  unfold clearDeltaSlot deltaSlotU256 deltaPre clearCurrency addrWord hashSlot keccakN
  rw [mask160_and_toAddress_toU256, mask160_and_toAddress_toU256, toAddress_toU256,
    Nat.add_zero, Nat.mod_eq_of_lt (U256.toNat_lt _), toU256_toNat]

private def clearDecodeMask : List Bool := (List.range cert.prog.length).map (· == 126)

private theorem clearDecodeMask_ok : entriesQuietH cert.prog clearDecodeMask = true := by
  decide +kernel

private theorem clear_decode_rest {nd mid : Frame.Run.Node} {ctx : CallContext} {d : U256}
    {rest : List U256} {mem : Memory}
    (hs : SFunc.RunSpine cert nd t_2d3f_c126 (some mid)) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = d :: rest) (hm : nd.start.state.memory.ByteEq mem) :
    mid.start.state.stack = clearTokenWord ctx :: rest ∧ mid.start.state.memory.ByteEq mem := by
  have hloc : VisitOf nd nd := by rcases nd with ⟨r, out, run⟩; exact VisitOf.self run
  have run : SFunc.RunP (StepIn nd) cert.prog nd.start.context nd.start.state t_2d3f_c126
      (.returned mid.start.state) :=
    hs.toRunP (ex := .reverted [] nd.start.state) hloc (fun h => by cases h)
  rw [hc] at run
  obtain ⟨_, hst, hm, _⟩ := c126_spec run hst hm (w0 := nd.start.state.world) rfl
  exact ⟨hst, hm⟩

private theorem clear_currency_hash {nd : Frame.Run.Node} {ctx : CallContext} {rest : List U256}
    {mem : Memory} {H : List Bytes}
    (hs : SFunc.RunSpine cert nd t_0de6_c225 none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = clearTokenWord ctx :: rest) (hm : nd.start.state.memory.ByteEq mem) :
    SpineSegH (clearNodeOb (deltaPre ctx.caller (clearCurrency ctx))) (fun _ _ => False) H nd none := by
  dsimp only [t_0de6_c225] at hs
  step_clear_spine_all
  have h0 : (Bytes.toU256 []).toNat = 0 := by decide
  have h20 : (Bytes.toU256 [0x20]).toNat = 0x20 := by decide
  have h40 : (Bytes.toU256 [0x40]).toNat = 0x40 := by decide
  have hmask : Bytes.toU256 [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
      0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff] = mask160 := rfl
  apply cpsH_keccak256 hs hc hst hm
  intro nd hs hc hst hm
  refine ⟨[], fun _ => clear_spineHist_of_seen ?_ (clear_spine_ops clearHelper_closed hs
    (by decide +kernel) (fun _ h => by cases h)), fun _ h => by cases h⟩
  apply List.mem_append_right
  apply List.mem_singleton.mpr
  rw [h0, h20, h40, hmask, clear_delta_preimage]
  unfold deltaPre clearCurrency addrWord
  rw [← mask160_and_toAddress_toU256]
  rfl

/-- At the selected clear body, no visit calls out and every finishing visit has already
seen the canonical caller/currency delta preimage. -/
theorem c225_clear_spine {nd : Frame.Run.Node} {ctx : CallContext} {rest : List U256}
    {mem : Memory} {H : List Bytes}
    (hs : SFunc.RunSpine cert nd t_0d87_c225 none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = rest) (hm : nd.start.state.memory.ByteEq mem) :
    SpineSegH (clearNodeOb (deltaPre ctx.caller (clearCurrency ctx))) (fun _ _ => False) H nd none := by
  dsimp only [t_0d87_c225] at hs
  step_clear_spine_all
  apply cpsH_branch hs hc hst hm
  · intro nd _ hs hc hst hm
    dsimp only [t_0d8d_c225] at hs
    step_clear_spine_all
    apply cpsH_branch hs hc hst hm
    · intro nd _ hs hc hst hm
      dsimp only [t_0db7_c225] at hs
      step_clear_spine_all
      refine cpsH_callNext clearDecodeMask_ok (by decide +kernel) hs hc hst hm
        (Qk := fun _ mid => mid.start.state.stack = clearTokenWord ctx :: rest ∧
          mid.start.state.memory.ByteEq mem) ?_ ?_
      · intro nd g mid found hs hc hst hm
        have h126 : cert.prog[126]? = some t_2d3f_c126 := rfl
        rw [h126] at found
        obtain ⟨rfl⟩ := Option.some.inj found
        exact clear_decode_rest hs hc hst hm
      · intro _ nd _ _ _ _ _ _ hc ⟨hst, hm⟩ hs
        dsimp only [t_0dbe_c225] at hs
        step_clear_spine_all
        apply cpsH_tload hs hc hst hm
        intro nd _ hs hc hst hm
        step_clear_spine_all
        apply cpsH_branch hs hc hst hm
        · intro nd _ hs hc hst hm
          exact clear_currency_hash hs hc hst hm
        · intro nd _ hs hc hst hm
          dsimp only [t_04d7_c225] at hs
          step_clear_spine_all
          exact cpsH_last_revert hs
    · intro nd _ hs hc hst hm
      dsimp only [t_0330_c225] at hs
      step_clear_spine_all
      exact cpsH_last_revert hs
  · intro nd _ hs hc hst hm
    dsimp only [t_0330_c225] at hs
    step_clear_spine_all
    exact cpsH_last_revert hs

end Blanc.Lift.UniswapV4.PoolManager
