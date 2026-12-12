import Jaune.WordFacts
import Blanc.Lift.Usdc.Proxy.GasSlots

/-! # The proxy's non-admin transfer reaches DELEGATECALL -/

namespace Blanc.Lift.Usdc.Proxy.Payment

open Jaune Blanc.Lift

variable {ctx : CallContext} {P : Frame.Running → Prop} {W : World}

private def maskBytes : Bytes := [255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
  255, 255, 255, 255, 255, 255, 255, 255, 255, 255]

def mask : U256 := 0xffffffffffffffffffffffffffffffffffffffff

def admin (ctx : CallContext) (W : World) := (W.state.get ctx.recipient).storage.get adminKey
def impl (ctx : CallContext) (W : World) := (W.state.get ctx.recipient).storage.get implKey

/-- After the five selector misses the proxy reads its admin word. -/
theorem toGuard {s : Frame.State} {G : Nat} (hc : ctx.code = code) (hf : WalkRules ctx.block.fork)
    (h : Sh W s [0xa9059cbb] mem0 G 172) (hg : 2361 ≤ G)
    (k : ∀ s' G', G ≤ G' → G' ≤ G + 2000 →
       Sh W s' [admin ctx W, 0x201, 0x75, 0xa9059cbb] mem0 G' 2361 → Reach ⟨0x57e, ctx, s'⟩ P) :
    Reach ⟨0x6d, ctx, s⟩ P := by
  refine h.jumpdest hc (pc := 0x6d) (by decide +kernel) (by omega) _ rfl fun _ h => ?_
  refine h.push hc [0x0, 0x75] (by decide) (pc := 0x6e) (by decide +kernel) (by decide) (by omega)
    (by simp only [List.length_cons, List.length_nil]; omega) 0x0075 _ (by decide +kernel) rfl fun _ h => ?_
  refine h.push hc [0x1, 0xf9] (by decide) (pc := 0x71) (by decide +kernel) (by decide) (by omega)
    (by simp only [List.length_cons, List.length_nil]; omega) 0x01f9 _ (by decide +kernel) rfl fun _ h => ?_
  refine h.jump hc (pc := 0x74) (by decide +kernel) (by decide +kernel) (by omega) 0x1f9 _ (by decide) rfl fun _ h => ?_
  refine h.jumpdest hc (pc := 0x1f9) (by decide +kernel) (by omega) _ rfl fun _ h => ?_
  refine h.push hc [0x2, 0x1] (by decide) (pc := 0x1fa) (by decide +kernel) (by decide) (by omega)
    (by simp only [List.length_cons, List.length_nil]; omega) 0x0201 _ (by decide +kernel) rfl fun _ h => ?_
  refine h.push hc [0x5, 0x76] (by decide) (pc := 0x1fd) (by decide +kernel) (by decide) (by omega)
    (by simp only [List.length_cons, List.length_nil]; omega) 0x0576 _ (by decide +kernel) rfl fun _ h => ?_
  refine h.jump hc (pc := 0x200) (by decide +kernel) (by decide +kernel) (by omega) 0x576 _ (by decide) rfl fun _ h => ?_
  refine h.jumpdest hc (pc := 0x576) (by decide +kernel) (by omega) _ rfl fun _ h => ?_
  refine h.push hc [0x5, 0x7e] (by decide) (pc := 0x577) (by decide +kernel) (by decide) (by omega)
    (by simp only [List.length_cons, List.length_nil]; omega) 0x057e _ (by decide +kernel) rfl fun _ h => ?_
  refine h.push hc [0x6, 0xa8] (by decide) (pc := 0x57a) (by decide +kernel) (by decide) (by omega)
    (by simp only [List.length_cons, List.length_nil]; omega) 0x06a8 _ (by decide +kernel) rfl fun _ h => ?_
  refine h.jump hc (pc := 0x57d) (by decide +kernel) (by decide +kernel) (by omega) 0x6a8 _ (by decide) rfl fun _ h => ?_
  exact readSlot hc hf adminSteps adminKey_eq (by decide +kernel) (by decide) h hg (by decide) k

/-- The guard rejects the admin. A different caller reaches the implementation lookup. -/
theorem toLookup {s : Frame.State} {G : Nat} (hc : ctx.code = code)
    (other : mask &&& ctx.caller.toU256 ≠ mask &&& admin ctx W)
    (h : Sh W s [admin ctx W, 0x201, 0x75, 0xa9059cbb] mem0 G 2361) (hg : 2452 ≤ G)
    (k : ∀ s', Sh W s' [0x20c, 0x211, 0x75, 0xa9059cbb] mem0 G 2452 → Reach ⟨0x651, ctx, s'⟩ P) :
    Reach ⟨0x57e, ctx, s⟩ P := by
  refine h.jumpdest hc (pc := 0x57e) (by decide +kernel) (by omega) _ rfl fun _ h => ?_
  refine h.push hc maskBytes (by decide) (pc := 0x57f) (by decide +kernel) (by decide) (by omega)
    (by simp only [List.length_cons, List.length_nil]; omega) mask _ (by decide +kernel) rfl fun _ h => ?_
  refine h.bin hc (op := .and) rfl (pc := 0x594) (by decide +kernel) (by omega)
    (by simp only [List.length_cons, List.length_nil]; omega) _ rfl _ rfl fun _ h => ?_
  refine h.caller hc (pc := 0x595) (by decide +kernel) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) _ rfl fun _ h => ?_
  refine h.push hc maskBytes (by decide) (pc := 0x596) (by decide +kernel) (by decide) (by omega)
    (by simp only [List.length_cons, List.length_nil]; omega) mask _ (by decide +kernel) rfl fun _ h => ?_
  refine h.bin hc (op := .and) rfl (pc := 0x5ab) (by decide +kernel) (by omega)
    (by simp only [List.length_cons, List.length_nil]; omega) _ rfl _ rfl fun _ h => ?_
  refine h.bin hc (op := .eq) rfl (pc := 0x5ac) (by decide +kernel) (by omega)
    (by simp only [List.length_cons, List.length_nil]; omega) 0 (U256.eqCheck_eq_zero_iff.mpr other) _ rfl fun _ h => ?_
  refine h.un hc (op := .iszero) rfl (pc := 0x5ad) (by decide +kernel) (by omega)
    (by simp only [List.length_cons, List.length_nil]; omega) 1 (by decide) _ rfl fun _ h => ?_
  refine h.un hc (op := .iszero) rfl (pc := 0x5ae) (by decide +kernel) (by omega)
    (by simp only [List.length_cons, List.length_nil]; omega) 0 (by decide) _ rfl fun _ h => ?_
  refine h.un hc (op := .iszero) rfl (pc := 0x5af) (by decide +kernel) (by omega)
    (by simp only [List.length_cons, List.length_nil]; omega) 1 (by decide) _ rfl fun _ h => ?_
  refine h.push hc [0x6, 0x47] (by decide) (pc := 0x5b0) (by decide +kernel) (by decide) (by omega)
    (by simp only [List.length_cons, List.length_nil]; omega) 0x0647 _ (by decide +kernel) rfl fun _ h => ?_
  refine h.jumpi_taken hc (pc := 0x5b3) (by decide +kernel) (by decide) (by decide +kernel) (by omega) 0x647 _ (by decide) rfl fun _ h => ?_
  refine h.jumpdest hc (pc := 0x647) (by decide +kernel) (by omega) _ rfl fun _ h => ?_
  refine h.push hc [0x6, 0x4f] (by decide) (pc := 0x648) (by decide +kernel) (by decide) (by omega)
    (by simp only [List.length_cons, List.length_nil]; omega) 0x064f _ (by decide +kernel) rfl fun _ h => ?_
  refine h.push hc [0x7, 0x77] (by decide) (pc := 0x64b) (by decide +kernel) (by decide) (by omega)
    (by simp only [List.length_cons, List.length_nil]; omega) 0x0777 _ (by decide +kernel) rfl fun _ h => ?_
  refine h.jump hc (pc := 0x64e) (by decide +kernel) (by decide +kernel) (by omega) 0x777 _ (by decide) rfl fun _ h => ?_
  refine h.jumpdest hc (pc := 0x777) (by decide +kernel) (by omega) _ rfl fun _ h => ?_
  refine h.jump hc (pc := 0x778) (by decide +kernel) (by decide +kernel) (by omega) 0x64f _ (by decide) rfl fun _ h => ?_
  refine h.jumpdest hc (pc := 0x64f) (by decide +kernel) (by omega) _ rfl fun _ h => ?_
  refine h.jump hc (pc := 0x650) (by decide +kernel) (by decide +kernel) (by omega) 0x201 _ (by decide) rfl fun _ h => ?_
  refine h.jumpdest hc (pc := 0x201) (by decide +kernel) (by omega) _ rfl fun _ h => ?_
  refine h.push hc [0x2, 0x11] (by decide) (pc := 0x202) (by decide +kernel) (by decide) (by omega)
    (by simp only [List.length_cons, List.length_nil]; omega) 0x0211 _ (by decide +kernel) rfl fun _ h => ?_
  refine h.push hc [0x2, 0xc] (by decide) (pc := 0x205) (by decide +kernel) (by decide) (by omega)
    (by simp only [List.length_cons, List.length_nil]; omega) 0x020c _ (by decide +kernel) rfl fun _ h => ?_
  refine h.push hc [0x6, 0x51] (by decide) (pc := 0x208) (by decide +kernel) (by decide) (by omega)
    (by simp only [List.length_cons, List.length_nil]; omega) 0x0651 _ (by decide +kernel) rfl fun _ h => ?_
  refine h.jump hc (pc := 0x20b) (by decide +kernel) (by decide +kernel) (by omega) 0x651 _ (by decide) rfl fun _ h => ?_
  exact k _ h

/-- The 68-byte call data fits in the 96 bytes already paid for. -/
def requestMem (ctx : CallContext) : Memory := mem0.write 0 (ctx.calldata.sliceD 0 68 0)

def delegateStack (ctx : CallContext) (W : World) (G : Nat) : List U256 :=
  [(G - 4645).toU256, impl ctx W, 0, 68, 0, 0, impl ctx W, 0x211, 0x75, 0xa9059cbb]

theorem toGas {s : Frame.State} {G : Nat} (hc : ctx.code = code) (size : ctx.calldata.length = 68)
    (h : Sh W s [impl ctx W, 0x211, 0x75, 0xa9059cbb] mem0 G 4596) (hg : 4645 ≤ G)
    (k : ∀ s', Sh W s' (delegateStack ctx W G) (requestMem ctx) G 4645 → Reach ⟨0x690, ctx, s'⟩ P) :
    Reach ⟨0x20c, ctx, s⟩ P := by
  refine h.jumpdest hc (pc := 0x20c) (by decide +kernel) (by omega) _ rfl fun _ h => ?_
  refine h.push hc [0x6, 0x82] (by decide) (pc := 0x20d) (by decide +kernel) (by decide) (by omega)
    (by simp only [List.length_cons, List.length_nil]; omega) 0x0682 _ (by decide +kernel) rfl fun _ h => ?_
  refine h.jump hc (pc := 0x210) (by decide +kernel) (by decide +kernel) (by omega) 0x682 _ (by decide) rfl fun _ h => ?_
  refine h.jumpdest hc (pc := 0x682) (by decide +kernel) (by omega) _ rfl fun _ h => ?_
  refine h.calldatasize hc (pc := 0x683) (by decide +kernel) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) _ rfl fun _ h => ?_
  rw [size] at h
  refine h.push hc [0x0] (by decide) (pc := 0x684) (by decide +kernel) (by decide) (by omega)
    (by simp only [List.length_cons, List.length_nil]; omega) 0x00 _ (by decide +kernel) rfl fun _ h => ?_
  refine h.dup hc 0 (v := 0) rfl (pc := 0x686) (by decide +kernel) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) _ rfl fun _ h => ?_
  refine h.calldatacopy hc (pc := 0x687) (by decide +kernel) (k := 12) (by decide +kernel) (by omega) _ rfl fun _ h => ?_
  refine h.push hc [0x0] (by decide) (pc := 0x688) (by decide +kernel) (by decide) (by omega)
    (by simp only [List.length_cons, List.length_nil]; omega) 0x00 _ (by decide +kernel) rfl fun _ h => ?_
  refine h.dup hc 0 (v := 0) rfl (pc := 0x68a) (by decide +kernel) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) _ rfl fun _ h => ?_
  refine h.calldatasize hc (pc := 0x68b) (by decide +kernel) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) _ rfl fun _ h => ?_
  rw [size] at h
  refine h.push hc [0x0] (by decide) (pc := 0x68c) (by decide +kernel) (by decide) (by omega)
    (by simp only [List.length_cons, List.length_nil]; omega) 0x00 _ (by decide +kernel) rfl fun _ h => ?_
  refine h.dup hc 4 (v := impl ctx W) rfl (pc := 0x68e) (by decide +kernel) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) _ rfl fun _ h => ?_
  refine h.gasop hc (pc := 0x68f) (by decide +kernel) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) _ rfl fun _ h => ?_
  exact k _ h

end Blanc.Lift.Usdc.Proxy.Payment
