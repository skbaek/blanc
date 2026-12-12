import Blanc.Lift.Usdc.Proxy.GasEntry

/-! # The proxy's two identical routines for reading the admin and implementation slots -/

namespace Blanc.Lift.Usdc.Proxy.Payment

open Jaune Blanc.Lift

variable {ctx : CallContext} {P : Frame.Running → Prop} {W : World}

/-- The routines differ only in the constant between the opening DUP and PUSH1. -/
private def slotSteps (pc : Nat) (bs : Bytes) : Bool :=
  if h : bs.length = 32 then
    jumpAt code pc .jumpdest &&
    nextAt code (pc+1) (.push [0] (by decide)) &&
    nextAt code (pc+3) (.plain (.dup 0)) &&
    nextAt code (pc+4) (.push bs (by omega)) &&
    nextAt code (pc+37) (.push [1] (by decide)) &&
    nextAt code (pc+39) (.plain .mul) &&
    nextAt code (pc+40) (.plain (.swap 0)) &&
    nextAt code (pc+41) (.plain .pop) &&
    nextAt code (pc+42) (.plain (.dup 0)) &&
    nextAt code (pc+43) (.plain .sload) &&
    nextAt code (pc+44) (.plain (.swap 1)) &&
    nextAt code (pc+45) (.plain .pop) &&
    nextAt code (pc+46) (.plain .pop) &&
    nextAt code (pc+47) (.plain (.swap 0)) &&
    jumpAt code (pc+48) .jump
  else false

theorem readSlot {pc c G ret : Nat} {bs : Bytes} {key d : U256} {S : List U256} {s : Frame.State}
    (hc : ctx.code = code) (hf : WalkRules ctx.block.fork) (steps : slotSteps pc bs = true)
    (keyEq : 1 * bs.toU256 = key) (dest : jumpdestOk code d.toNat = true) (hd : d.toNat = ret)
    (h : Sh W s (d :: S) mem0 G c) (hg : c + 2144 ≤ G) (room : S.length + 5 < 1024)
    (k : ∀ s' G', G ≤ G' → G' ≤ G + 2000 →
      Sh W s' ((W.state.get ctx.recipient).storage.get key :: S) mem0 G' (c+2144) →
      Reach ⟨ret, ctx, s'⟩ P) : Reach ⟨pc, ctx, s⟩ P := by
  unfold slotSteps at steps
  split at steps
  · rename_i size
    simp only [Bool.and_eq_true] at steps
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨a,b⟩,e⟩,f⟩,g⟩,i⟩,j⟩,l⟩,m⟩,n⟩,o⟩,p⟩,q⟩,r⟩,t⟩ := steps
    refine h.jumpdest hc a (by omega) (c+1) rfl fun _ h => ?_
    refine h.push hc [0] (by decide) b (by decide) (by omega) (by simp only [List.length_cons]; omega)
      0 (c+4) (by decide) rfl fun _ h => ?_
    refine h.dup hc 0 (v := 0) rfl e (by omega) (by simp only [List.length_cons]; omega) (c+7) rfl fun _ h => ?_
    refine h.push hc bs (by omega) f (by intro eq; rw [eq] at size; cases size)
      (by omega) (by simp only [List.length_cons]; omega) bs.toU256 (c+10) rfl rfl fun _ h => ?_
    rw [size]
    refine h.push hc [1] (by decide) g (by decide) (by omega) (by simp only [List.length_cons]; omega)
      1 (c+13) (by decide) rfl fun _ h => ?_
    refine h.binLow hc (op := .mul) rfl i (by omega) (by simp only [List.length_cons]; omega)
      key keyEq (c+18) rfl fun _ h => ?_
    refine h.swap hc 0 (S' := 0 :: key :: 0 :: d :: S) rfl j (by omega) (c+21) rfl fun _ h => ?_
    refine h.pop hc l (by omega) (c+23) rfl fun _ h => ?_
    refine h.dup hc 0 (v := key) rfl m (by omega) (by simp only [List.length_cons]; omega) (c+26) rfl fun _ h => ?_
    refine h.sload hc n hf (by omega) (by simp only [List.length_cons]; omega) (c+2126) rfl fun _ G' lo hi h => ?_
    let v := (W.state.get ctx.recipient).storage.get key
    refine h.swap hc 1 (S' := 0 :: key :: v :: d :: S) rfl o (by omega) (c+2129) rfl fun _ h => ?_
    refine h.pop hc p (by omega) (c+2131) rfl fun _ h => ?_
    refine h.pop hc q (by omega) (c+2133) rfl fun _ h => ?_
    refine h.swap hc 0 (S' := d :: v :: S) rfl r (by omega) (c+2136) rfl fun _ h => ?_
    exact h.jump hc t dest (by omega) ret (c+2144) hd rfl fun s' h => k s' G' lo hi h
  · cases steps

def adminKey : U256 := 0x10d6a54a4754c8869d6886b5f5d7fbfa5b4522237ea5c60d11bc4e7a1ff9390b

private def adminBytes : Bytes := [
  0x10, 0xd6, 0xa5, 0x4a, 0x47, 0x54, 0xc8, 0x86, 0x9d, 0x68, 0x86, 0xb5, 0xf5, 0xd7, 0xfb, 0xfa,
  0x5b, 0x45, 0x22, 0x23, 0x7e, 0xa5, 0xc6, 0x0d, 0x11, 0xbc, 0x4e, 0x7a, 0x1f, 0xf9, 0x39, 0x0b]

theorem adminSteps : slotSteps 0x6a8 adminBytes = true := by decide +kernel

theorem adminKey_eq : 1 * adminBytes.toU256 = adminKey := by decide +kernel

def implKey : U256 := 0x7050c9e0f4ca769c69bd3a8ef740bc37934f8e2c036e5a723fd8ee048ed3f8c3

private def implBytes : Bytes := [
  0x70, 0x50, 0xc9, 0xe0, 0xf4, 0xca, 0x76, 0x9c, 0x69, 0xbd, 0x3a, 0x8e, 0xf7, 0x40, 0xbc, 0x37,
  0x93, 0x4f, 0x8e, 0x2c, 0x03, 0x6e, 0x5a, 0x72, 0x3f, 0xd8, 0xee, 0x04, 0x8e, 0xd3, 0xf8, 0xc3]

theorem implSteps : slotSteps 0x651 implBytes = true := by decide +kernel

theorem implKey_eq : 1 * implBytes.toU256 = implKey := by decide +kernel

end Blanc.Lift.Usdc.Proxy.Payment
