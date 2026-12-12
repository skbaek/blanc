import Blanc.Lift.AlmProxy.Pack

/-!
# `ALMProxy.doCall`: from the forwarding `CALL` to `RETURN`

After a successful `CALL` (flag `1` under the stack the `CALL` left, `callStack`) with an empty
reply: `functionCallWithValue` takes the empty-reply branch (`RETURNDATASIZE` is `0`, the result
the empty `bytes` at `0x60`), `verifyCallResultFromTarget` checks that the target has code
(`EXTCODESIZE`, `codeW`), and `doCall` ABI-encodes the empty `bytes` result at the free-memory
pointer and returns its `0x40` bytes: the words `0x20` and `0`.

* `afterCall`: from pc `0x599` to the `RETURN`, `postCall` gas (`EXTCODESIZE` priced cold), the
  frame finishing with `doCallReply` and the world it resumed with.
-/

namespace Blanc.Lift

open Jaune

variable {code : ByteArray} {ctx : CallContext} {P : Frame.Running → Prop} {W : World}

/-- `SWAP`, keeping the return-data buffer. -/
theorem Sh.swapR {pc : Nat} {s : Frame.State} {S : List U256} {m : Memory} {G c : Nat}
    (h : Sh W s S m G c) (hc : ctx.code = code) (n : Fin 16) {S' : List U256}
    (hsw : Jaune.List.swap S n.val = some S')
    (hdec : nextAt code pc (.plain (.swap n)) = true) (hg : c + 3 ≤ G)
    (c' : Nat) (hc' : c + 3 = c')
    (k : ∀ s', Sh W s' S' m G c' → s'.machine.returnData = s.machine.returnData →
      Reach ⟨pc + 1, ctx, s'⟩ P) :
    Reach ⟨pc, ctx, s⟩ P :=
  Reach.next (Forward.step_swap (r := ⟨pc, ctx, s⟩) (dec_plain hc hdec)
      (by dsimp only; rw [h.stack]; exact hsw)
      (by dsimp only; rw [h.gas]; unfold Gas.veryLow; omega))
    (k _ ⟨rfl, h.memory, by dsimp only [wordPost]; rw [h.gas]; unfold Gas.veryLow; omega,
      by omega, h.world⟩ rfl)

/-- `POP`, keeping the return-data buffer. -/
theorem Sh.popR {pc : Nat} {s : Frame.State} {x : U256} {S : List U256} {m : Memory} {G c : Nat}
    (h : Sh W s (x :: S) m G c) (hc : ctx.code = code) (hdec : nextAt code pc (.plain .pop) = true)
    (hg : c + 2 ≤ G) (c' : Nat) (hc' : c + 2 = c')
    (k : ∀ s', Sh W s' S m G c' → s'.machine.returnData = s.machine.returnData →
      Reach ⟨pc + 1, ctx, s'⟩ P) :
    Reach ⟨pc, ctx, s⟩ P :=
  Reach.next (Forward.step_pop (r := ⟨pc, ctx, s⟩) (dec_plain hc hdec) h.stack
      (by dsimp only; rw [h.gas]; unfold Gas.base; omega))
    (k _ ⟨rfl, h.memory, by dsimp only [wordPost]; rw [h.gas]; unfold Gas.base; omega, by omega,
      h.world⟩ rfl)

end Blanc.Lift

namespace Blanc.Lift.AlmProxy.Walk

open Jaune Blanc.Lift

variable {ctx : CallContext} {P : Frame.Running → Prop} {W : World} {L : Nat}

/-- The target's code size, as `EXTCODESIZE` pushes it. -/
def codeW (W : World) (ctx : CallContext) : U256 :=
  (Jaune.State.get W.state (tgtW ctx).toAddress).code.size.toU256

theorem eqCheck_ne {x : U256} (h : x ≠ 0) : U256.eqCheck x 0 = 0 := U256.eqCheck_eq_zero_iff.mpr h

/-- A code size between `1` and `2^256 - 1` is a nonzero word. -/
theorem codeW_ne {n : Nat} (h0 : 0 < n) (h : n < 2 ^ 256) : n.toU256 ≠ 0 := fun e => by
  have := congrArg U256.toNat e
  rw [U256.toNat_toU256_of_lt h, show (0 : U256).toNat = 0 by decide] at this
  omega

/-- The free-memory pointer plus `0x20` and plus `0x40`. -/
def fmpW20 (L : Nat) : U256 := (0xc0 + 32 * rounds L).toU256
def fmpW40 (L : Nat) : U256 := (0xe0 + 32 * rounds L).toU256

theorem addF20 : fmpW L + 0x20 = fmpW20 L := by
  unfold fmpW fmpW20
  rw [show (0x20 : U256) = (0x20 : Nat).toU256 from rfl, Nat.toU256_add_toU256]
  congr 1
  omega

theorem addF40 : fmpW L + 0x40 = fmpW40 L := by
  unfold fmpW fmpW40
  rw [show (0x40 : U256) = (0x40 : Nat).toU256 from rfl, Nat.toU256_add_toU256]
  congr 1
  omega

theorem addF40b : (0x40 : U256) + fmpW L = fmpW40 L := by
  unfold fmpW fmpW40
  rw [show (0x40 : U256) = (0x40 : Nat).toU256 from rfl, Nat.toU256_add_toU256]
  congr 1
  omega

theorem add0F40 : (0 : U256) + fmpW40 L = fmpW40 L := by
  unfold fmpW40
  rw [show (0 : U256) = (0 : Nat).toU256 from rfl, Nat.toU256_add_toU256, Nat.zero_add]

theorem add0F : (0 : U256) + fmpW L = fmpW L := by
  unfold fmpW
  rw [show (0 : U256) = (0 : Nat).toU256 from rfl, Nat.toU256_add_toU256, Nat.zero_add]

theorem subF40 (hL : L < 2 ^ 32) : fmpW40 L - fmpW L = 0x40 := by
  have := rounds_le hL
  unfold fmpW fmpW40
  rw [Nat.toU256_sub_toU256 (by omega) (by omega), show (0x40 : U256) = (0x40 : Nat).toU256 from rfl]
  congr 1
  omega

theorem fmpW20_toNat (hL : L < 2 ^ 32) : (fmpW20 L).toNat = 0xc0 + 32 * rounds L := by
  have := rounds_le hL
  exact toNat_lit (by omega)

theorem fmpW40_toNat (hL : L < 2 ^ 32) : (fmpW40 L).toNat = 0xe0 + 32 * rounds L := by
  have := rounds_le hL
  exact toNat_lit (by omega)

theorem in60D : U256.toNat 0x60 + 32 ≤ 0xc0 + 64 * rounds L := by
  rw [show U256.toNat 0x60 = 96 by decide]
  omega

theorem inF (hL : L < 2 ^ 32) (hn : 2 ≤ rounds L) : (fmpW L).toNat + 32 ≤ 0xc0 + 64 * rounds L := by
  rw [fmp_toNat hL]
  omega

theorem inF20 (hL : L < 2 ^ 32) (hn : 2 ≤ rounds L) :
    (fmpW20 L).toNat + 32 ≤ 0xc0 + 64 * rounds L := by
  rw [fmpW20_toNat hL]
  omega

theorem inF40 (hL : L < 2 ^ 32) (hn : 2 ≤ rounds L) :
    (fmpW40 L).toNat + 32 ≤ 0xc0 + 64 * rounds L := by
  rw [fmpW40_toNat hL]
  omega

/-! ### The memory after the call -/

theorem memD_word60 (cd : Bytes) (a : Address) (hL : L < 2 ^ 32) :
    Bytes.toU256 (Array.sliceD (memD cd L a).data (U256.toNat 0x60) 32 0) = 0 := by
  change (memD cd L a).wordAt (U256.toNat 0x60) = 0
  rw [show U256.toNat 0x60 = 96 by decide,
    Memory.wordAt_eq_of_agreeOn ((memD_agree cd a hL).mono (Nat.zero_le _) (by omega)),
    Memory.wordAt_eq_of_agreeOn ((memC_agree cd a (96 + 32)).mono (by omega) (Nat.le_refl _)),
    Memory.wordAt_eq_of_agreeOn ((memB_agree cd hL).2.mono (Nat.le_refl _) (by omega))]
  decide +kernel

/-- The reply's head word written at the free-memory pointer. -/
def memE1 (cd : Bytes) (L : Nat) (a : Address) : Memory :=
  (memD cd L a).write (fmpW L).toNat (U256.toBytes 0x20)

/-- **The memory at the `RETURN`**: the reply's two words, and a zero word after them. -/
def memE (cd : Bytes) (L : Nat) (a : Address) : Memory :=
  (((memE1 cd L a).write (fmpW20 L).toNat (U256.toBytes 0x0)).write (fmpW40 L).toNat
    (U256.toBytes 0x0))

theorem memE1_word60 (cd : Bytes) (a : Address) (hL : L < 2 ^ 32) :
    Bytes.toU256 (Array.sliceD (memE1 cd L a).data (U256.toNat 0x60) 32 0) = 0 := by
  change (memE1 cd L a).wordAt (U256.toNat 0x60) = 0
  rw [memE1, Memory.wordAt_write_disjoint _ _ _ _ (Or.inr (by
    rw [fmp_toNat hL, show U256.toNat 0x60 = 96 by decide]
    omega))]
  exact memD_word60 cd a hL

theorem memE_word40 (cd : Bytes) (a : Address) (hL : L < 2 ^ 32) :
    Bytes.toU256 (Array.sliceD (memE cd L a).data (U256.toNat 0x40) 32 0) = fmpW L := by
  change (memE cd L a).wordAt (U256.toNat 0x40) = fmpW L
  have h40 : U256.toNat 0x40 = 64 := by decide
  rw [memE, Memory.wordAt_write_disjoint _ _ _ _ (Or.inr (by rw [fmpW40_toNat hL, h40]; omega)),
    Memory.wordAt_write_disjoint _ _ _ _ (Or.inr (by rw [fmpW20_toNat hL, h40]; omega)), memE1,
    Memory.wordAt_write_disjoint _ _ _ _ (Or.inr (by rw [fmp_toNat hL, h40]; omega))]
  exact memD_word40 cd a hL

/-- **The reply `doCall` returns**: the ABI encoding of the empty `bytes`, the words `0x20` and
`0`. -/
def doCallReply : Bytes := (0x20 : U256).toBytes ++ (0 : U256).toBytes

theorem memE_reply (cd : Bytes) (a : Address) (hL : L < 2 ^ 32) :
    ((memE cd L a).read (fmpW L).toNat (U256.toNat 0x40)).1 = doCallReply := by
  have hF := fmp_toNat hL
  have h20 := fmpW20_toNat hL
  have h40 := fmpW40_toNat hL
  have r1 : ((memE cd L a).read (fmpW L).toNat 32).1 = (0x20 : U256).toBytes := by
    rw [memE, Memory.read_eq_of_agreeOn (Memory.agreeOn_write_of_disjoint _ _ _ _ _
        (Or.inr (by rw [h40, hF]; omega))),
      Memory.read_eq_of_agreeOn (Memory.agreeOn_write_of_disjoint _ _ _ _ _
        (Or.inr (by rw [h20, hF]; omega))), memE1]
    have e := Memory.read_write_exact (memD cd L a) (fmpW L).toNat (U256.toBytes 0x20)
    rw [U256.length_toBytes] at e
    exact e
  have r2 : ((memE cd L a).read ((fmpW L).toNat + 32) 32).1 = (0 : U256).toBytes := by
    rw [memE, Memory.read_eq_of_agreeOn (Memory.agreeOn_write_of_disjoint _ _ _ _ _
        (Or.inr (by rw [h40, hF]; omega))), show (fmpW L).toNat + 32 = (fmpW20 L).toNat by omega]
    have e := Memory.read_write_exact (memE1 cd L a) (fmpW20 L).toNat (U256.toBytes 0x0)
    rw [U256.length_toBytes] at e
    exact e
  rw [show U256.toNat 0x40 = 32 + 32 by decide, Memory.read_append, r1, r2]
  rfl

/-! ### The walk -/

/-- The empty-reply branch, to `verifyCallResultFromTarget`'s `EXTCODESIZE` (pc `0x599` to `0x64e`,
`153` gas). -/
theorem afterCall1 {s : Frame.State} {G c : Nat} (R : DoCallReq ctx L) (hn : 2 ≤ rounds L)
    (hrd : s.machine.returnData = [])
    (h0 : Sh W s (1 :: callStack ctx L) (memD ctx.calldata L ctx.caller) G c) (hg : c + 153 ≤ G)
    (k : ∀ s', Sh W s' [tgtW ctx, 0x60, 0x60, 0x1, tgtW ctx, 0x5dd, 0x60, 0x1, 0x60, 0x0, 0x80, tgtW ctx, 0x4d1, 0x60,
      0x80, tgtW ctx, 0x2ff, roleW, 0x60, 0x80, tgtW ctx, 0x181, 0x3aada4d2] (memD ctx.calldata L ctx.caller) G (c + 153) →
      Reach ⟨0x64e, ctx, s'⟩ P) :
    Reach ⟨0x599, ctx, s⟩ P := by
  have hc := R.code
  have hop := forks_opcodes _ R.fork
  have z0 := memD_size ctx.calldata ctx.caller R.len hn
  have r0 : s.machine.returnData = s.machine.returnData := rfl
  unfold callStack at h0
  refine h0.swapR hc 2 (S' := [(tgtW ctx), (endW L), 0x0, 0x1, 0x0, 0x0, 0x60, 0x0, 0x80, (tgtW ctx), 0x4d1, 0x60, 0x80, (tgtW ctx), 0x2ff, (roleW), 0x60, 0x80, (tgtW ctx), 0x181, 0x3aada4d2]) rfl (nextAt_trie (pc := 0x599) (by decide +kernel)) (by omega) _ rfl fun s1 h1 e1 => ?_
  have r1 := e1.trans r0
  refine h1.popR hc (nextAt_trie (pc := 0x59a) (by decide +kernel)) (by omega) _ rfl fun s2 h2 e2 => ?_
  have r2 := e2.trans r1
  refine h2.popR hc (nextAt_trie (pc := 0x59b) (by decide +kernel)) (by omega) _ rfl fun s3 h3 e3 => ?_
  have r3 := e3.trans r2
  refine h3.popR hc (nextAt_trie (pc := 0x59c) (by decide +kernel)) (by omega) _ rfl fun s4 h4 e4 => ?_
  have r4 := e4.trans r3
  refine h4.returndatasize hc (nextAt_trie (pc := 0x59d) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) _ rfl fun s5 h5r _ => ?_
  have h5 := h5r.top_eq (b := 0) (by rw [r4, hrd]; rfl)
  refine h5.dup hc 0 (v := 0x0) rfl (nextAt_trie (pc := 0x59e) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) _ rfl fun s6 h6 => ?_
  refine h6.push hc [0x00] (by decide) (nextAt_trie (pc := 0x59f) (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x0 _ (by decide +kernel) rfl fun s7 h7 => ?_
  refine h7.dup hc 1 (v := 0x0) rfl (nextAt_trie (pc := 0x5a1) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) _ rfl fun s8 h8 => ?_
  refine h8.bin hc (op := .eq) rfl (nextAt_trie (pc := 0x5a2) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x1 (by decide +kernel) _ rfl fun s9 h9 => ?_
  refine h9.push hc [0x05, 0xc8] (by decide) (nextAt_trie (pc := 0x5a3) (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x5c8 _ (by decide +kernel) rfl fun s10 h10 => ?_
  refine h10.jumpi_taken hc (jumpAt_trie (pc := 0x5a6) (by decide +kernel)) (by decide) (by decide +kernel) (by omega) 0x5c8 _ (by decide +kernel) rfl fun s11 h11 => ?_
  refine h11.jumpdest hc (jumpAt_trie (pc := 0x5c8) (by decide +kernel)) (by omega) _ rfl fun s12 h12 => ?_
  refine h12.push hc [0x60] (by decide) (nextAt_trie (pc := 0x5c9) (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x60 _ (by decide +kernel) rfl fun s13 h13 => ?_
  refine h13.swap hc 1 (S' := [0x0, 0x0, 0x60, 0x1, 0x0, 0x0, 0x60, 0x0, 0x80, (tgtW ctx), 0x4d1, 0x60, 0x80, (tgtW ctx), 0x2ff, (roleW), 0x60, 0x80, (tgtW ctx), 0x181, 0x3aada4d2]) rfl (nextAt_trie (pc := 0x5cb) (by decide +kernel)) (by omega) _ rfl fun s14 h14 => ?_
  refine h14.pop hc (nextAt_trie (pc := 0x5cc) (by decide +kernel)) (by omega) _ rfl fun s15 h15 => ?_
  refine h15.jumpdest hc (jumpAt_trie (pc := 0x5cd) (by decide +kernel)) (by omega) _ rfl fun s16 h16 => ?_
  refine h16.pop hc (nextAt_trie (pc := 0x5ce) (by decide +kernel)) (by omega) _ rfl fun s17 h17 => ?_
  refine h17.swap hc 1 (S' := [0x0, 0x1, 0x60, 0x0, 0x60, 0x0, 0x80, (tgtW ctx), 0x4d1, 0x60, 0x80, (tgtW ctx), 0x2ff, (roleW), 0x60, 0x80, (tgtW ctx), 0x181, 0x3aada4d2]) rfl (nextAt_trie (pc := 0x5cf) (by decide +kernel)) (by omega) _ rfl fun s18 h18 => ?_
  refine h18.pop hc (nextAt_trie (pc := 0x5d0) (by decide +kernel)) (by omega) _ rfl fun s19 h19 => ?_
  refine h19.swap hc 1 (S' := [0x0, 0x60, 0x1, 0x60, 0x0, 0x80, (tgtW ctx), 0x4d1, 0x60, 0x80, (tgtW ctx), 0x2ff, (roleW), 0x60, 0x80, (tgtW ctx), 0x181, 0x3aada4d2]) rfl (nextAt_trie (pc := 0x5d1) (by decide +kernel)) (by omega) _ rfl fun s20 h20 => ?_
  refine h20.pop hc (nextAt_trie (pc := 0x5d2) (by decide +kernel)) (by omega) _ rfl fun s21 h21 => ?_
  refine h21.push hc [0x05, 0xdd] (by decide) (nextAt_trie (pc := 0x5d3) (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x5dd _ (by decide +kernel) rfl fun s22 h22 => ?_
  refine h22.dup hc 6 (v := (tgtW ctx)) rfl (nextAt_trie (pc := 0x5d6) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) _ rfl fun s23 h23 => ?_
  refine h23.dup hc 3 (v := 0x1) rfl (nextAt_trie (pc := 0x5d7) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) _ rfl fun s24 h24 => ?_
  refine h24.dup hc 3 (v := 0x60) rfl (nextAt_trie (pc := 0x5d8) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) _ rfl fun s25 h25 => ?_
  refine h25.push hc [0x06, 0x24] (by decide) (nextAt_trie (pc := 0x5d9) (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x624 _ (by decide +kernel) rfl fun s26 h26 => ?_
  refine h26.jump hc (jumpAt_trie (pc := 0x5dc) (by decide +kernel)) (by decide +kernel) (by omega) 0x624 _ (by decide +kernel) rfl fun s27 h27 => ?_
  refine h27.jumpdest hc (jumpAt_trie (pc := 0x624) (by decide +kernel)) (by omega) _ rfl fun s28 h28 => ?_
  refine h28.push hc [0x60] (by decide) (nextAt_trie (pc := 0x625) (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x60 _ (by decide +kernel) rfl fun s29 h29 => ?_
  refine h29.dup hc 2 (v := 0x1) rfl (nextAt_trie (pc := 0x627) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) _ rfl fun s30 h30 => ?_
  refine h30.push hc [0x06, 0x39] (by decide) (nextAt_trie (pc := 0x628) (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x639 _ (by decide +kernel) rfl fun s31 h31 => ?_
  refine h31.jumpi_taken hc (jumpAt_trie (pc := 0x62b) (by decide +kernel)) (by decide) (by decide +kernel) (by omega) 0x639 _ (by decide +kernel) rfl fun s32 h32 => ?_
  refine h32.jumpdest hc (jumpAt_trie (pc := 0x639) (by decide +kernel)) (by omega) _ rfl fun s33 h33 => ?_
  refine h33.dup hc 1 (v := 0x60) rfl (nextAt_trie (pc := 0x63a) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) _ rfl fun s34 h34 => ?_
  refine h34.mload hc (nextAt_trie (pc := 0x63b) (by decide +kernel)) (by rw [z0]; exact msa_in halD in60D) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x0 (memD_word60 _ _ R.len) _ rfl fun s35 h35 => ?_
  refine h35.un hc (op := .iszero) rfl (nextAt_trie (pc := 0x63c) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x1 (by decide +kernel) _ rfl fun s36 h36 => ?_
  refine h36.dup hc 0 (v := 0x1) rfl (nextAt_trie (pc := 0x63d) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) _ rfl fun s37 h37 => ?_
  refine h37.un hc (op := .iszero) rfl (nextAt_trie (pc := 0x63e) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x0 (by decide +kernel) _ rfl fun s38 h38 => ?_
  refine h38.push hc [0x06, 0x50] (by decide) (nextAt_trie (pc := 0x63f) (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x650 _ (by decide +kernel) rfl fun s39 h39 => ?_
  refine h39.jumpi_fall hc (jumpAt_trie (pc := 0x642) (by decide +kernel)) (by omega) _ rfl fun s40 h40 => ?_
  refine h40.pop hc (nextAt_trie (pc := 0x643) (by decide +kernel)) (by omega) _ rfl fun s41 h41 => ?_
  refine h41.push hc [0x01] (by decide) (nextAt_trie (pc := 0x644) (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x1 _ (by decide +kernel) rfl fun s42 h42 => ?_
  refine h42.push hc [0x01] (by decide) (nextAt_trie (pc := 0x646) (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x1 _ (by decide +kernel) rfl fun s43 h43 => ?_
  refine h43.push hc [0xa0] (by decide) (nextAt_trie (pc := 0x648) (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0xa0 _ (by decide +kernel) rfl fun s44 h44 => ?_
  refine h44.shl hc (nextAt_trie (pc := 0x64a) (by decide +kernel)) hop.2 (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x10000000000000000000000000000000000000000 (by decide +kernel) _ rfl fun s45 h45 => ?_
  refine h45.bin hc (op := .sub) rfl (nextAt_trie (pc := 0x64b) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0xffffffffffffffffffffffffffffffffffffffff (by decide +kernel) _ rfl fun s46 h46 => ?_
  refine h46.dup hc 4 (v := (tgtW ctx)) rfl (nextAt_trie (pc := 0x64c) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) _ rfl fun s47 h47 => ?_
  refine h47.bin hc (op := .and) rfl (nextAt_trie (pc := 0x64d) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) (tgtW ctx) (and_mask160_small R.target) _ rfl fun s48 h48 => ?_
  exact k s48 (h48.regas (by omega) (by omega))

/-- The target's code checked, and the empty result returned up to `doCall` (pc `0x64e` to `0x181`,
`2729` gas with `EXTCODESIZE` priced cold; the continuation's start figure absorbs a warm read). -/
theorem afterCall2 {s : Frame.State} {m : Memory} {G c : Nat} (R : DoCallReq ctx L)
    (hcode : codeW W ctx ≠ 0) (h0 : Sh W s [tgtW ctx, 0x60, 0x60, 0x1, tgtW ctx, 0x5dd, 0x60, 0x1, 0x60, 0x0, 0x80, tgtW ctx, 0x4d1, 0x60,
      0x80, tgtW ctx, 0x2ff, roleW, 0x60, 0x80, tgtW ctx, 0x181, 0x3aada4d2] m G c) (hg : c + 2729 ≤ G)
    (k : ∀ s' G'', G ≤ G'' → G'' ≤ G + 2500 → Sh W s' [0x60, 0x3aada4d2] m G'' (c + 2729) →
      Reach ⟨0x181, ctx, s'⟩ P) :
    Reach ⟨0x64e, ctx, s⟩ P := by
  have hc := R.code
  have hop := forks_opcodes _ R.fork
  refine h0.extcodesize hc (nextAt_trie (pc := 0x64e) (by decide +kernel)) R.fork (by omega) (by simp only [List.length_cons, List.length_nil]; omega) _ rfl fun s1 G'' hG3 hG4 h1 _ => ?_
  refine h1.un hc (op := .iszero) rfl (nextAt_trie (pc := 0x64f) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x0 (eqCheck_ne hcode) _ rfl fun s2 h2 => ?_
  refine h2.jumpdest hc (jumpAt_trie (pc := 0x650) (by decide +kernel)) (by omega) _ rfl fun s3 h3 => ?_
  refine h3.un hc (op := .iszero) rfl (nextAt_trie (pc := 0x651) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x1 (by decide +kernel) _ rfl fun s4 h4 => ?_
  refine h4.push hc [0x06, 0x79] (by decide) (nextAt_trie (pc := 0x652) (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x679 _ (by decide +kernel) rfl fun s5 h5 => ?_
  refine h5.jumpi_taken hc (jumpAt_trie (pc := 0x655) (by decide +kernel)) (by decide) (by decide +kernel) (by omega) 0x679 _ (by decide +kernel) rfl fun s6 h6 => ?_
  refine h6.jumpdest hc (jumpAt_trie (pc := 0x679) (by decide +kernel)) (by omega) _ rfl fun s7 h7 => ?_
  refine h7.pop hc (nextAt_trie (pc := 0x67a) (by decide +kernel)) (by omega) _ rfl fun s8 h8 => ?_
  refine h8.dup hc 0 (v := 0x60) rfl (nextAt_trie (pc := 0x67b) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) _ rfl fun s9 h9 => ?_
  refine h9.push hc [0x04, 0xd1] (by decide) (nextAt_trie (pc := 0x67c) (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x4d1 _ (by decide +kernel) rfl fun s10 h10 => ?_
  refine h10.jump hc (jumpAt_trie (pc := 0x67f) (by decide +kernel)) (by decide +kernel) (by omega) 0x4d1 _ (by decide +kernel) rfl fun s11 h11 => ?_
  refine h11.jumpdest hc (jumpAt_trie (pc := 0x4d1) (by decide +kernel)) (by omega) _ rfl fun s12 h12 => ?_
  refine h12.swap hc 3 (S' := [0x5dd, 0x60, 0x1, (tgtW ctx), 0x60, 0x60, 0x1, 0x60, 0x0, 0x80, (tgtW ctx), 0x4d1, 0x60, 0x80, (tgtW ctx), 0x2ff, (roleW), 0x60, 0x80, (tgtW ctx), 0x181, 0x3aada4d2]) rfl (nextAt_trie (pc := 0x4d2) (by decide +kernel)) (by omega) _ rfl fun s13 h13 => ?_
  refine h13.swap hc 2 (S' := [(tgtW ctx), 0x60, 0x1, 0x5dd, 0x60, 0x60, 0x1, 0x60, 0x0, 0x80, (tgtW ctx), 0x4d1, 0x60, 0x80, (tgtW ctx), 0x2ff, (roleW), 0x60, 0x80, (tgtW ctx), 0x181, 0x3aada4d2]) rfl (nextAt_trie (pc := 0x4d3) (by decide +kernel)) (by omega) _ rfl fun s14 h14 => ?_
  refine h14.pop hc (nextAt_trie (pc := 0x4d4) (by decide +kernel)) (by omega) _ rfl fun s15 h15 => ?_
  refine h15.pop hc (nextAt_trie (pc := 0x4d5) (by decide +kernel)) (by omega) _ rfl fun s16 h16 => ?_
  refine h16.pop hc (nextAt_trie (pc := 0x4d6) (by decide +kernel)) (by omega) _ rfl fun s17 h17 => ?_
  refine h17.jump hc (jumpAt_trie (pc := 0x4d7) (by decide +kernel)) (by decide +kernel) (by omega) 0x5dd _ (by decide +kernel) rfl fun s18 h18 => ?_
  refine h18.jumpdest hc (jumpAt_trie (pc := 0x5dd) (by decide +kernel)) (by omega) _ rfl fun s19 h19 => ?_
  refine h19.swap hc 6 (S' := [0x4d1, 0x60, 0x1, 0x60, 0x0, 0x80, (tgtW ctx), 0x60, 0x60, 0x80, (tgtW ctx), 0x2ff, (roleW), 0x60, 0x80, (tgtW ctx), 0x181, 0x3aada4d2]) rfl (nextAt_trie (pc := 0x5de) (by decide +kernel)) (by omega) _ rfl fun s20 h20 => ?_
  refine h20.swap hc 5 (S' := [(tgtW ctx), 0x60, 0x1, 0x60, 0x0, 0x80, 0x4d1, 0x60, 0x60, 0x80, (tgtW ctx), 0x2ff, (roleW), 0x60, 0x80, (tgtW ctx), 0x181, 0x3aada4d2]) rfl (nextAt_trie (pc := 0x5df) (by decide +kernel)) (by omega) _ rfl fun s21 h21 => ?_
  refine h21.pop hc (nextAt_trie (pc := 0x5e0) (by decide +kernel)) (by omega) _ rfl fun s22 h22 => ?_
  refine h22.pop hc (nextAt_trie (pc := 0x5e1) (by decide +kernel)) (by omega) _ rfl fun s23 h23 => ?_
  refine h23.pop hc (nextAt_trie (pc := 0x5e2) (by decide +kernel)) (by omega) _ rfl fun s24 h24 => ?_
  refine h24.pop hc (nextAt_trie (pc := 0x5e3) (by decide +kernel)) (by omega) _ rfl fun s25 h25 => ?_
  refine h25.pop hc (nextAt_trie (pc := 0x5e4) (by decide +kernel)) (by omega) _ rfl fun s26 h26 => ?_
  refine h26.pop hc (nextAt_trie (pc := 0x5e5) (by decide +kernel)) (by omega) _ rfl fun s27 h27 => ?_
  refine h27.jump hc (jumpAt_trie (pc := 0x5e6) (by decide +kernel)) (by decide +kernel) (by omega) 0x4d1 _ (by decide +kernel) rfl fun s28 h28 => ?_
  refine h28.jumpdest hc (jumpAt_trie (pc := 0x4d1) (by decide +kernel)) (by omega) _ rfl fun s29 h29 => ?_
  refine h29.swap hc 3 (S' := [0x2ff, 0x60, 0x80, (tgtW ctx), 0x60, (roleW), 0x60, 0x80, (tgtW ctx), 0x181, 0x3aada4d2]) rfl (nextAt_trie (pc := 0x4d2) (by decide +kernel)) (by omega) _ rfl fun s30 h30 => ?_
  refine h30.swap hc 2 (S' := [(tgtW ctx), 0x60, 0x80, 0x2ff, 0x60, (roleW), 0x60, 0x80, (tgtW ctx), 0x181, 0x3aada4d2]) rfl (nextAt_trie (pc := 0x4d3) (by decide +kernel)) (by omega) _ rfl fun s31 h31 => ?_
  refine h31.pop hc (nextAt_trie (pc := 0x4d4) (by decide +kernel)) (by omega) _ rfl fun s32 h32 => ?_
  refine h32.pop hc (nextAt_trie (pc := 0x4d5) (by decide +kernel)) (by omega) _ rfl fun s33 h33 => ?_
  refine h33.pop hc (nextAt_trie (pc := 0x4d6) (by decide +kernel)) (by omega) _ rfl fun s34 h34 => ?_
  refine h34.jump hc (jumpAt_trie (pc := 0x4d7) (by decide +kernel)) (by decide +kernel) (by omega) 0x2ff _ (by decide +kernel) rfl fun s35 h35 => ?_
  refine h35.jumpdest hc (jumpAt_trie (pc := 0x2ff) (by decide +kernel)) (by omega) _ rfl fun s36 h36 => ?_
  refine h36.swap hc 4 (S' := [0x181, (roleW), 0x60, 0x80, (tgtW ctx), 0x60, 0x3aada4d2]) rfl (nextAt_trie (pc := 0x300) (by decide +kernel)) (by omega) _ rfl fun s37 h37 => ?_
  refine h37.swap hc 3 (S' := [(tgtW ctx), (roleW), 0x60, 0x80, 0x181, 0x60, 0x3aada4d2]) rfl (nextAt_trie (pc := 0x301) (by decide +kernel)) (by omega) _ rfl fun s38 h38 => ?_
  refine h38.pop hc (nextAt_trie (pc := 0x302) (by decide +kernel)) (by omega) _ rfl fun s39 h39 => ?_
  refine h39.pop hc (nextAt_trie (pc := 0x303) (by decide +kernel)) (by omega) _ rfl fun s40 h40 => ?_
  refine h40.pop hc (nextAt_trie (pc := 0x304) (by decide +kernel)) (by omega) _ rfl fun s41 h41 => ?_
  refine h41.pop hc (nextAt_trie (pc := 0x305) (by decide +kernel)) (by omega) _ rfl fun s42 h42 => ?_
  refine h42.jump hc (jumpAt_trie (pc := 0x306) (by decide +kernel)) (by decide +kernel) (by omega) 0x181 _ (by decide +kernel) rfl fun s43 h43 => ?_
  exact k s43 G'' hG3 hG4 (h43.regas (by omega) (by omega))

/-- `doCall`'s reply encoded at the free-memory pointer, to the `RETURN` (pc `0x181` to `0xe0`,
`222` gas). -/
theorem afterCall3 {s : Frame.State} {G c : Nat} (R : DoCallReq ctx L) (hn : 2 ≤ rounds L)
    (h0 : Sh W s [0x60, 0x3aada4d2] (memD ctx.calldata L ctx.caller) G c) (hg : c + 222 ≤ G)
    (k : ∀ s', Sh W s' [fmpW L, 0x40, 0x3aada4d2] (memE ctx.calldata L ctx.caller) G (c + 222) →
      Reach ⟨0xe0, ctx, s'⟩ P) :
    Reach ⟨0x181, ctx, s⟩ P := by
  have hc := R.code
  have hop := forks_opcodes _ R.fork
  have z0 := memD_size ctx.calldata ctx.caller R.len hn
  refine h0.jumpdest hc (jumpAt_trie (pc := 0x181) (by decide +kernel)) (by omega) _ rfl fun s1 h1 => ?_
  refine h1.push hc [0x40] (by decide) (nextAt_trie (pc := 0x182) (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x40 _ (by decide +kernel) rfl fun s2 h2 => ?_
  refine h2.mload hc (nextAt_trie (pc := 0x184) (by decide +kernel)) (by rw [z0]; exact msa_in halD in40D) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) (fmpW L) (memD_word40 _ _ R.len) _ rfl fun s3 h3 => ?_
  refine h3.push hc [0x00, 0xd8] (by decide) (nextAt_trie (pc := 0x185) (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0xd8 _ (by decide +kernel) rfl fun s4 h4 => ?_
  refine h4.swap hc 1 (S' := [0x60, (fmpW L), 0xd8, 0x3aada4d2]) rfl (nextAt_trie (pc := 0x188) (by decide +kernel)) (by omega) _ rfl fun s5 h5 => ?_
  refine h5.swap hc 0 (S' := [(fmpW L), 0x60, 0xd8, 0x3aada4d2]) rfl (nextAt_trie (pc := 0x189) (by decide +kernel)) (by omega) _ rfl fun s6 h6 => ?_
  refine h6.push hc [0x08, 0x49] (by decide) (nextAt_trie (pc := 0x18a) (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x849 _ (by decide +kernel) rfl fun s7 h7 => ?_
  refine h7.jump hc (jumpAt_trie (pc := 0x18d) (by decide +kernel)) (by decide +kernel) (by omega) 0x849 _ (by decide +kernel) rfl fun s8 h8 => ?_
  refine h8.jumpdest hc (jumpAt_trie (pc := 0x849) (by decide +kernel)) (by omega) _ rfl fun s9 h9 => ?_
  refine h9.push hc [0x20] (by decide) (nextAt_trie (pc := 0x84a) (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x20 _ (by decide +kernel) rfl fun s10 h10 => ?_
  refine h10.dup hc 1 (v := (fmpW L)) rfl (nextAt_trie (pc := 0x84c) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) _ rfl fun s11 h11 => ?_
  refine h11.mstoreIn hc (nextAt_trie (pc := 0x84d) (by decide +kernel)) z0 halD (inF R.len hn) (by omega) _ rfl fun s12 h12 z12 => ?_
  refine h12.push hc [0x00] (by decide) (nextAt_trie (pc := 0x84e) (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x0 _ (by decide +kernel) rfl fun s13 h13 => ?_
  refine h13.dup hc 2 (v := 0x60) rfl (nextAt_trie (pc := 0x850) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) _ rfl fun s14 h14 => ?_
  refine h14.mload hc (nextAt_trie (pc := 0x851) (by decide +kernel)) (by rw [z12]; exact msa_in halD in60D) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x0 (memE1_word60 _ _ R.len) _ rfl fun s15 h15 => ?_
  refine h15.dup hc 0 (v := 0x0) rfl (nextAt_trie (pc := 0x852) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) _ rfl fun s16 h16 => ?_
  refine h16.push hc [0x20] (by decide) (nextAt_trie (pc := 0x853) (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x20 _ (by decide +kernel) rfl fun s17 h17 => ?_
  refine h17.dup hc 4 (v := (fmpW L)) rfl (nextAt_trie (pc := 0x855) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) _ rfl fun s18 h18 => ?_
  refine h18.bin hc (op := .add) rfl (nextAt_trie (pc := 0x856) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) (fmpW20 L) addF20 _ rfl fun s19 h19 => ?_
  refine h19.mstoreIn hc (nextAt_trie (pc := 0x857) (by decide +kernel)) z12 halD (inF20 R.len hn) (by omega) _ rfl fun s20 h20 z20 => ?_
  refine h20.push hc [0x08, 0x68] (by decide) (nextAt_trie (pc := 0x858) (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x868 _ (by decide +kernel) rfl fun s21 h21 => ?_
  refine h21.dup hc 1 (v := 0x0) rfl (nextAt_trie (pc := 0x85b) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) _ rfl fun s22 h22 => ?_
  refine h22.push hc [0x40] (by decide) (nextAt_trie (pc := 0x85c) (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x40 _ (by decide +kernel) rfl fun s23 h23 => ?_
  refine h23.dup hc 5 (v := (fmpW L)) rfl (nextAt_trie (pc := 0x85e) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) _ rfl fun s24 h24 => ?_
  refine h24.bin hc (op := .add) rfl (nextAt_trie (pc := 0x85f) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) (fmpW40 L) addF40 _ rfl fun s25 h25 => ?_
  refine h25.push hc [0x20] (by decide) (nextAt_trie (pc := 0x860) (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x20 _ (by decide +kernel) rfl fun s26 h26 => ?_
  refine h26.dup hc 7 (v := 0x60) rfl (nextAt_trie (pc := 0x862) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) _ rfl fun s27 h27 => ?_
  refine h27.bin hc (op := .add) rfl (nextAt_trie (pc := 0x863) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x80 (by decide +kernel) _ rfl fun s28 h28 => ?_
  refine h28.push hc [0x08, 0x25] (by decide) (nextAt_trie (pc := 0x864) (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x825 _ (by decide +kernel) rfl fun s29 h29 => ?_
  refine h29.jump hc (jumpAt_trie (pc := 0x867) (by decide +kernel)) (by decide +kernel) (by omega) 0x825 _ (by decide +kernel) rfl fun s30 h30 => ?_
  refine h30.jumpdest hc (jumpAt_trie (pc := 0x825) (by decide +kernel)) (by omega) _ rfl fun s31 h31 => ?_
  refine h31.push hc [0x00] (by decide) (nextAt_trie (pc := 0x826) (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x0 _ (by decide +kernel) rfl fun s32 h32 => ?_
  refine h32.jumpdest hc (jumpAt_trie (pc := 0x828) (by decide +kernel)) (by omega) _ rfl fun s33 h33 => ?_
  refine h33.dup hc 3 (v := 0x0) rfl (nextAt_trie (pc := 0x829) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) _ rfl fun s34 h34 => ?_
  refine h34.dup hc 1 (v := 0x0) rfl (nextAt_trie (pc := 0x82a) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) _ rfl fun s35 h35 => ?_
  refine h35.bin hc (op := .lt) rfl (nextAt_trie (pc := 0x82b) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x0 (by decide +kernel) _ rfl fun s36 h36 => ?_
  refine h36.un hc (op := .iszero) rfl (nextAt_trie (pc := 0x82c) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x1 (by decide +kernel) _ rfl fun s37 h37 => ?_
  refine h37.push hc [0x08, 0x40] (by decide) (nextAt_trie (pc := 0x82d) (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x840 _ (by decide +kernel) rfl fun s38 h38 => ?_
  refine h38.jumpi_taken hc (jumpAt_trie (pc := 0x830) (by decide +kernel)) (by decide) (by decide +kernel) (by omega) 0x840 _ (by decide +kernel) rfl fun s39 h39 => ?_
  refine h39.jumpdest hc (jumpAt_trie (pc := 0x840) (by decide +kernel)) (by omega) _ rfl fun s40 h40 => ?_
  refine h40.pop hc (nextAt_trie (pc := 0x841) (by decide +kernel)) (by omega) _ rfl fun s41 h41 => ?_
  refine h41.pop hc (nextAt_trie (pc := 0x842) (by decide +kernel)) (by omega) _ rfl fun s42 h42 => ?_
  refine h42.push hc [0x00] (by decide) (nextAt_trie (pc := 0x843) (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x0 _ (by decide +kernel) rfl fun s43 h43 => ?_
  refine h43.swap hc 1 (S' := [0x0, (fmpW40 L), 0x0, 0x868, 0x0, 0x0, (fmpW L), 0x60, 0xd8, 0x3aada4d2]) rfl (nextAt_trie (pc := 0x845) (by decide +kernel)) (by omega) _ rfl fun s44 h44 => ?_
  refine h44.bin hc (op := .add) rfl (nextAt_trie (pc := 0x846) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) (fmpW40 L) add0F40 _ rfl fun s45 h45 => ?_
  refine h45.mstoreIn hc (nextAt_trie (pc := 0x847) (by decide +kernel)) z20 halD (inF40 R.len hn) (by omega) _ rfl fun s46 h46 z46 => ?_
  refine h46.jump hc (jumpAt_trie (pc := 0x848) (by decide +kernel)) (by decide +kernel) (by omega) 0x868 _ (by decide +kernel) rfl fun s47 h47 => ?_
  refine h47.jumpdest hc (jumpAt_trie (pc := 0x868) (by decide +kernel)) (by omega) _ rfl fun s48 h48 => ?_
  refine h48.push hc [0x1f] (by decide) (nextAt_trie (pc := 0x869) (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x1f _ (by decide +kernel) rfl fun s49 h49 => ?_
  refine h49.bin hc (op := .add) rfl (nextAt_trie (pc := 0x86b) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x1f (by decide +kernel) _ rfl fun s50 h50 => ?_
  refine h50.push hc [0x1f] (by decide) (nextAt_trie (pc := 0x86c) (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x1f _ (by decide +kernel) rfl fun s51 h51 => ?_
  refine h51.un hc (op := .not) rfl (nextAt_trie (pc := 0x86e) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0 (by decide +kernel) _ rfl fun s52 h52 => ?_
  refine h52.bin hc (op := .and) rfl (nextAt_trie (pc := 0x86f) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x0 (by decide +kernel) _ rfl fun s53 h53 => ?_
  refine h53.swap hc 1 (S' := [(fmpW L), 0x0, 0x0, 0x60, 0xd8, 0x3aada4d2]) rfl (nextAt_trie (pc := 0x870) (by decide +kernel)) (by omega) _ rfl fun s54 h54 => ?_
  refine h54.swap hc 0 (S' := [0x0, (fmpW L), 0x0, 0x60, 0xd8, 0x3aada4d2]) rfl (nextAt_trie (pc := 0x871) (by decide +kernel)) (by omega) _ rfl fun s55 h55 => ?_
  refine h55.swap hc 1 (S' := [0x0, (fmpW L), 0x0, 0x60, 0xd8, 0x3aada4d2]) rfl (nextAt_trie (pc := 0x872) (by decide +kernel)) (by omega) _ rfl fun s56 h56 => ?_
  refine h56.bin hc (op := .add) rfl (nextAt_trie (pc := 0x873) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) (fmpW L) add0F _ rfl fun s57 h57 => ?_
  refine h57.push hc [0x40] (by decide) (nextAt_trie (pc := 0x874) (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x40 _ (by decide +kernel) rfl fun s58 h58 => ?_
  refine h58.bin hc (op := .add) rfl (nextAt_trie (pc := 0x876) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) (fmpW40 L) addF40b _ rfl fun s59 h59 => ?_
  refine h59.swap hc 2 (S' := [0xd8, 0x0, 0x60, (fmpW40 L), 0x3aada4d2]) rfl (nextAt_trie (pc := 0x877) (by decide +kernel)) (by omega) _ rfl fun s60 h60 => ?_
  refine h60.swap hc 1 (S' := [0x60, 0x0, 0xd8, (fmpW40 L), 0x3aada4d2]) rfl (nextAt_trie (pc := 0x878) (by decide +kernel)) (by omega) _ rfl fun s61 h61 => ?_
  refine h61.pop hc (nextAt_trie (pc := 0x879) (by decide +kernel)) (by omega) _ rfl fun s62 h62 => ?_
  refine h62.pop hc (nextAt_trie (pc := 0x87a) (by decide +kernel)) (by omega) _ rfl fun s63 h63 => ?_
  refine h63.jump hc (jumpAt_trie (pc := 0x87b) (by decide +kernel)) (by decide +kernel) (by omega) 0xd8 _ (by decide +kernel) rfl fun s64 h64 => ?_
  refine h64.jumpdest hc (jumpAt_trie (pc := 0xd8) (by decide +kernel)) (by omega) _ rfl fun s65 h65 => ?_
  refine h65.push hc [0x40] (by decide) (nextAt_trie (pc := 0xd9) (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x40 _ (by decide +kernel) rfl fun s66 h66 => ?_
  refine h66.mload hc (nextAt_trie (pc := 0xdb) (by decide +kernel)) (by rw [z46]; exact msa_in halD in40D) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) (fmpW L) (memE_word40 _ _ R.len) _ rfl fun s67 h67 => ?_
  refine h67.dup hc 0 (v := (fmpW L)) rfl (nextAt_trie (pc := 0xdc) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) _ rfl fun s68 h68 => ?_
  refine h68.swap hc 1 (S' := [(fmpW40 L), (fmpW L), (fmpW L), 0x3aada4d2]) rfl (nextAt_trie (pc := 0xdd) (by decide +kernel)) (by omega) _ rfl fun s69 h69 => ?_
  refine h69.bin hc (op := .sub) rfl (nextAt_trie (pc := 0xde) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x40 (subF40 R.len) _ rfl fun s70 h70 => ?_
  refine h70.swap hc 0 (S' := [(fmpW L), 0x40, 0x3aada4d2]) rfl (nextAt_trie (pc := 0xdf) (by decide +kernel)) (by omega) _ rfl fun s71 h71 => ?_
  exact k s71 (h71.regas (by omega) (by omega))

/-- **The gas `doCall` spends after its `CALL`**, `EXTCODESIZE` priced cold. -/
def postCall : Nat := 3104

theorem memE_size (cd : Bytes) (a : Address) (hL : L < 2 ^ 32) (hn : 2 ≤ rounds L) :
    (memE cd L a).size = 0xc0 + 64 * rounds L := by
  have w : ∀ (m : Memory) (i : U256) (y : U256), m.size = 0xc0 + 64 * rounds L →
      i.toNat + 32 ≤ 0xc0 + 64 * rounds L →
      (m.write i.toNat y.toBytes).size = 0xc0 + 64 * rounds L := fun m i y hm hi =>
    size_write_of_inside hm halD _ _ (by rw [U256.length_toBytes]; exact msa_in halD hi)
  exact w _ _ _ (w _ _ _ (w _ _ _ (memD_size cd a hL hn) (inF hL hn)) (inF20 hL hn)) (inF40 hL hn)

/-- **After the `CALL`** (pc `0x599` to the end of the frame): with the `CALL`'s success flag on
the stack it left, an empty reply, and a target with code, the frame runs without another call to
the `RETURN` at `0xe0` and finishes with `doCallReply`, in the world it resumed with, with at least
the gas it resumed with less `postCall`. -/
theorem afterCall {s : Frame.State} {G c : Nat} (R : DoCallReq ctx L) (hn : 2 ≤ rounds L)
    (hrd : s.machine.returnData = []) (hcode : codeW W ctx ≠ 0)
    (h0 : Sh W s (1 :: callStack ctx L) (memD ctx.calldata L ctx.caller) G c)
    (hg : c + postCall ≤ G) :
    Reach ⟨0x599, ctx, s⟩ fun q => q.pc = 0xe0 ∧ q.context = ctx ∧ ∃ out,
      Nonempty (Frame.Run q (.exit (.ok (.finished doCallReply out)))) ∧ out.world = W ∧
        G - (c + postCall) ≤ out.machine.gasLeft := by
  unfold postCall at hg ⊢
  refine afterCall1 R hn hrd h0 (by omega) fun s1 h1 => afterCall2 R hcode h1 (by omega)
    fun s2 G'' hG3 hG4 h2 => afterCall3 R hn h2 (by omega) fun s3 h3 => Reach.here ?_
  refine ⟨rfl, rfl, ?_⟩
  have decoded : HaltOp.At ctx.code 0xe0 .return_ := by
    rw [HaltOp.At, R.code, ← getOpT_eq codeTrie]
    rfl
  obtain ⟨out, tail, world, gas⟩ := Sh.returnBytes h3 decoded
    (by
      rw [memE_size _ _ R.len hn]
      exact msa_in halD (by rw [show U256.toNat 0x40 = 64 by decide, fmp_toNat R.len]; omega))
    (memE_reply _ _ R.len)
  exact ⟨out, tail, world, by omega⟩

end Blanc.Lift.AlmProxy.Walk
