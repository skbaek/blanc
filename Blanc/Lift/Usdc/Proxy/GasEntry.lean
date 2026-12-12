import Blanc.Lift.GasDispatch
import Blanc.Lift.Usdc.Proxy.Cert

/-! # The USDC proxy routes a transfer through its fallback -/

namespace Blanc.Lift.Usdc.Proxy.Payment

open Jaune Blanc.Lift

variable {ctx : CallContext} {P : Frame.Running → Prop} {W : World}

/-- Selector computed by the pre-shift Solidity dispatcher. -/
def selector (ctx : CallContext) : U256 :=
  0xffffffff &&& (Bytes.toU256 (ctx.calldata.sliceD 0 32 0) / Nat.toU256 (2 ^ 224))

abbrev mem0 : Memory := Memory.empty.write (U256.toNat 0x40) (U256.toBytes 0x80)

private def misses : List (Bytes × Bytes) := [
  ([0x36, 0x59, 0xcf, 0xe6], [0x00, 0x77]),
  ([0x4f, 0x1e, 0xf2, 0x86], [0x00, 0xba]),
  ([0x5c, 0x60, 0xda, 0x1b], [0x01, 0x08]),
  ([0x8f, 0x28, 0x39, 0x70], [0x01, 0x5f]),
  ([0xf8, 0x51, 0xa4, 0x40], [0x01, 0xa2])]

private theorem misses_ok : GasDispatch.chainOk code 0xa9059cbb 0x36 misses = true := by
  decide +kernel

/-- A transfer has two ABI arguments. Its selector misses all five administrative methods. -/
theorem fallback {s : Frame.State} {G : Nat} (hc : ctx.code = code)
    (hsize : ctx.calldata.length = 68) (hsel : selector ctx = 0xa9059cbb)
    (h : Sh W s [] Memory.empty G 0) (hg : 172 ≤ G)
    (k : ∀ s', Sh W s' [0xa9059cbb] mem0 G 172 → Reach ⟨0x6d, ctx, s'⟩ P) :
    Reach ⟨0, ctx, s⟩ P := by
  refine h.push hc [0x80] (by decide) (pc := 0) (by decide +kernel) (by decide) (by omega) (by decide) 0x80 3 (by decide) rfl fun _ h => ?_
  refine h.push hc [0x40] (by decide) (pc := 2) (by decide +kernel) (by decide) (by omega) (by decide) 0x40 6 (by decide) rfl fun _ h => ?_
  refine h.mstore hc (pc := 4) (by decide +kernel) (k := 12) (by decide +kernel) (by omega) 18 rfl fun _ h => ?_
  refine h.push hc [4] (by decide) (pc := 5) (by decide +kernel) (by decide) (by omega) (by decide) 4 21 (by decide) rfl fun _ h => ?_
  refine h.calldatasize hc (pc := 7) (by decide +kernel) (by omega) (by decide) 23 rfl fun _ h => ?_
  rw [hsize] at h
  refine h.bin hc (op := .lt) rfl (pc := 8) (by decide +kernel) (by omega) (by decide) 0 (by decide) 26 rfl fun _ h => ?_
  refine h.push hc [0, 0x6d] (by decide) (pc := 9) (by decide +kernel) (by decide) (by omega) (by decide) 0x6d 29 (by decide) rfl fun _ h => ?_
  refine h.jumpi_fall hc (pc := 0xc) (by decide +kernel) (by omega) 39 rfl fun _ h => ?_
  refine h.push hc [0] (by decide) (pc := 0xd) (by decide +kernel) (by decide) (by omega) (by decide) 0 42 (by decide) rfl fun _ h => ?_
  refine h.calldataload hc (pc := 0xf) (by decide +kernel) (by omega) (by decide) 45 rfl fun _ h => ?_
  refine h.push hc [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    (by decide) (pc := 0x10) (by decide +kernel) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega)
    (Nat.toU256 (2 ^ 224)) 48 (by decide +kernel) rfl fun _ h => ?_
  refine h.swap hc 0 (S' := [Bytes.toU256 (ctx.calldata.sliceD 0 32 0), Nat.toU256 (2 ^ 224)])
    rfl (pc := 0x2e) (by decide +kernel) (by omega) 51 rfl fun _ h => ?_
  refine h.binLow hc (op := .div) rfl (pc := 0x2f) (by decide +kernel) (by omega) (by decide) _ rfl 56 rfl fun _ h => ?_
  refine h.push hc [255, 255, 255, 255] (by decide) (pc := 0x30) (by decide +kernel) (by decide) (by omega)
    (by simp only [List.length_cons, List.length_nil]; omega) 0xffffffff 59 (by decide) rfl fun _ h => ?_
  refine h.bin hc (op := .and) rfl (pc := 0x35) (by decide +kernel) (by omega) (by decide) 0xa9059cbb hsel 62 rfl fun s h => ?_
  exact GasDispatch.chain_miss hc (by decide) misses 0x36 62 s misses_ok h hg k

end Blanc.Lift.Usdc.Proxy.Payment
