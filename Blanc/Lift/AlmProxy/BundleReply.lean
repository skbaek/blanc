import Blanc.Lift.AlmProxy.Finish

/-!
# Returning a six-word reply through ALMProxy

For the bundled withdrawal the request has length 964 and the reply 192. The nonempty
branch copies the reply at the old free pointer plus one word, bypasses the code-size
test and re-encodes it at the new free pointer. All accesses fit the memory already
paid for by the request. No assumptions are made about the content of the six words.
-/

namespace Blanc.Lift.AlmProxy.Walk

open Jaune Blanc.Lift

variable {ctx : CallContext} {P : Frame.Running → Prop} {W : World} {rd : Bytes}

private def copied (ctx : CallContext) (rd : Bytes) : Memory :=
  ((((memD ctx.calldata 964 ctx.caller).write 0x40 (U256.toBytes 0x560)).write
    0x480 (U256.toBytes 0xc0)).write 0x4a0 (rd.sliceD 0 192 0))

private def header (ctx : CallContext) (rd : Bytes) : Memory :=
  ((copied ctx rd).write 0x560 (U256.toBytes 0x20)).write 0x580 (U256.toBytes 0xc0)

private def encoded (ctx : CallContext) (rd : Bytes) : Memory :=
  copyMem (header ctx rd) 0x4a0 0x5a0 (rounds 192)

private def packed (ctx : CallContext) (rd : Bytes) : Memory :=
  (encoded ctx rd).write 0x660 (U256.toBytes 0)

private theorem store_inside {m : Memory} (hm : m.size = 2176) (i : Nat) (v : U256)
    (hi : i + 32 ≤ 2176) : (m.write i v.toBytes).size = 2176 :=
  size_write_of_inside hm (by decide) _ _ (by rw [U256.length_toBytes]; exact msa_in (by decide) hi)

private theorem copied_size (ctx : CallContext) (rd : Bytes) : (copied ctx rd).size = 2176 :=
  size_write_of_inside (store_inside (store_inside (memD_size (L := 964) ctx.calldata ctx.caller
    (by decide) (by decide)) _ _ (by decide)) _ _ (by decide)) (by decide) _ _
    (by rw [sliceD_length]; decide)

private theorem header_size (ctx : CallContext) (rd : Bytes) : (header ctx rd).size = 2176 :=
  store_inside (store_inside (copied_size ctx rd) _ _ (by decide)) _ _ (by decide)

private theorem encoded_size (ctx : CallContext) (rd : Bytes) : (encoded ctx rd).size = 2176 := by
  rw [encoded, copyMem_size_eq _ _ _ (by rw [header_size]; decide) (by decide)
    (by rw [header_size]; decide), header_size]
  decide

private theorem copied_length (ctx : CallContext) (rd : Bytes) :
    (copied ctx rd).wordAt 0x480 = 0xc0 := by
  rw [copied, Memory.wordAt_write_disjoint _ _ _ _ (Or.inr (by decide)), wordAt_mstore]

private theorem copied_free (ctx : CallContext) (rd : Bytes) :
    (copied ctx rd).wordAt 0x40 = 0x560 := by
  rw [copied, Memory.wordAt_write_disjoint _ _ _ _ (Or.inr (by decide)),
    wordAt_mstore_ne _ _ _ _ (by decide), wordAt_mstore]

private theorem header_length (ctx : CallContext) (rd : Bytes) :
    ((copied ctx rd).write 0x560 (U256.toBytes 0x20)).wordAt 0x480 = 0xc0 := by
  rw [wordAt_mstore_ne _ _ _ _ (by decide), copied_length]

private theorem packed_free (ctx : CallContext) (rd : Bytes) :
    (packed ctx rd).wordAt 0x40 = 0x560 := by
  have agree := copyMem_agree_below (header ctx rd) 0x4a0 0x5a0 (rounds 192)
  rw [packed, wordAt_mstore_ne _ _ _ _ (by decide), encoded,
    Memory.wordAt_eq_of_agreeOn (agree.mono (Nat.zero_le _) (by decide)), header,
    wordAt_mstore_ne _ _ _ _ (by decide), wordAt_mstore_ne _ _ _ _ (by decide), copied_free]

private theorem copyReply {s : Frame.State} {G c : Nat} (R : DoCallReq ctx 964)
    (r0 : s.machine.returnData = rd) (hlen : rd.length = 192)
    (h0 : Sh W s (1 :: callStack ctx 964) (memD ctx.calldata 964 ctx.caller) G c) (hg : c + 119 ≤ G)
    (k : ∀ s', Sh W s' [0xc0, 0x480, 0x1, 0x0, 0x0, 0x60, 0x0, 0x80, (tgtW ctx), 0x4d1, 0x60, 0x80, (tgtW ctx), 0x2ff, (roleW), 0x60, 0x80, (tgtW ctx), 0x181, 0x3aada4d2] (copied ctx rd) G (c + 119) → Reach ⟨0x5c4, ctx, s'⟩ P) :
    Reach ⟨0x599, ctx, s⟩ P := by
  have hc := R.code
  have z0 : (memD ctx.calldata 964 ctx.caller).size = 2176 := memD_size _ _ R.len (by decide)
  unfold callStack at h0
  refine h0.swapR hc 2 (S' := [(tgtW ctx), (endW 964), 0x0, 0x1, 0x0, 0x0, 0x60, 0x0, 0x80, (tgtW ctx), 0x4d1, 0x60, 0x80, (tgtW ctx), 0x2ff, (roleW), 0x60, 0x80, (tgtW ctx), 0x181, 0x3aada4d2]) rfl (nextAt_trie (pc := 0x599) (by decide +kernel)) (by omega) _ rfl fun s1 h1 e1 => ?_
  have r1 := e1.trans r0
  refine h1.popR hc (nextAt_trie (pc := 0x59a) (by decide +kernel)) (by omega) _ rfl fun s2 h2 e2 => ?_
  have r2 := e2.trans r1
  refine h2.popR hc (nextAt_trie (pc := 0x59b) (by decide +kernel)) (by omega) _ rfl fun s3 h3 e3 => ?_
  have r3 := e3.trans r2
  refine h3.popR hc (nextAt_trie (pc := 0x59c) (by decide +kernel)) (by omega) _ rfl fun s4 h4 e4 => ?_
  have r4 := e4.trans r3
  refine h4.returndatasize hc (nextAt_trie (pc := 0x59d) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) _ rfl fun s5 h5r e5 => ?_
  have h5 := h5r.top_eq (b := 0xc0) (by rw [r4, hlen]; rfl)
  have r5 := e5.trans r4
  refine h5.dupR hc 0 (v := 0xc0) rfl (nextAt_trie (pc := 0x59e) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) _ rfl fun s6 h6 e6 => ?_
  have r6 := e6.trans r5
  refine h6.pushR hc [0x00] (by decide) (nextAt_trie (pc := 0x59f) (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x0 _ (by decide +kernel) rfl fun s7 h7 e7 => ?_
  have r7 := e7.trans r6
  refine h7.dupR hc 1 (v := 0xc0) rfl (nextAt_trie (pc := 0x5a1) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) _ rfl fun s8 h8 e8 => ?_
  have r8 := e8.trans r7
  refine h8.binR hc (op := .eq) rfl (nextAt_trie (pc := 0x5a2) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x0 (by decide +kernel) _ rfl fun s9 h9 e9 => ?_
  have r9 := e9.trans r8
  refine h9.pushR hc [0x05, 0xc8] (by decide) (nextAt_trie (pc := 0x5a3) (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x5c8 _ (by decide +kernel) rfl fun s10 h10 e10 => ?_
  have r10 := e10.trans r9
  refine h10.jumpi_fallR hc (jumpAt_trie (pc := 0x5a6) (by decide +kernel)) (by omega) _ rfl fun s11 h11 e11 => ?_
  have r11 := e11.trans r10
  refine h11.pushR hc [0x40] (by decide) (nextAt_trie (pc := 0x5a7) (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x40 _ (by decide +kernel) rfl fun s12 h12 e12 => ?_
  have r12 := e12.trans r11
  refine h12.mloadR hc (nextAt_trie (pc := 0x5a9) (by decide +kernel)) (by rw [z0]; decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x480 (memD_word40 _ _ R.len) _ rfl fun s13 h13 e13 => ?_
  have r13 := e13.trans r12
  refine h13.swapR hc 1 (S' := [0xc0, 0xc0, 0x480, 0x1, 0x0, 0x0, 0x60, 0x0, 0x80, (tgtW ctx), 0x4d1, 0x60, 0x80, (tgtW ctx), 0x2ff, (roleW), 0x60, 0x80, (tgtW ctx), 0x181, 0x3aada4d2]) rfl (nextAt_trie (pc := 0x5aa) (by decide +kernel)) (by omega) _ rfl fun s14 h14 e14 => ?_
  have r14 := e14.trans r13
  refine h14.popR hc (nextAt_trie (pc := 0x5ab) (by decide +kernel)) (by omega) _ rfl fun s15 h15 e15 => ?_
  have r15 := e15.trans r14
  refine h15.pushR hc [0x1f] (by decide) (nextAt_trie (pc := 0x5ac) (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x1f _ (by decide +kernel) rfl fun s16 h16 e16 => ?_
  have r16 := e16.trans r15
  refine h16.unR hc (op := .not) rfl (nextAt_trie (pc := 0x5ae) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0 (by decide +kernel) _ rfl fun s17 h17 e17 => ?_
  have r17 := e17.trans r16
  refine h17.pushR hc [0x3f] (by decide) (nextAt_trie (pc := 0x5af) (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x3f _ (by decide +kernel) rfl fun s18 h18 e18 => ?_
  have r18 := e18.trans r17
  refine h18.returndatasize hc (nextAt_trie (pc := 0x5b1) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) _ rfl fun s19 h19r e19 => ?_
  have h19 := h19r.top_eq (b := 0xc0) (by rw [r18, hlen]; rfl)
  have r19 := e19.trans r18
  refine h19.binR hc (op := .add) rfl (nextAt_trie (pc := 0x5b2) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0xff (by decide +kernel) _ rfl fun s20 h20 e20 => ?_
  have r20 := e20.trans r19
  refine h20.binR hc (op := .and) rfl (nextAt_trie (pc := 0x5b3) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0xe0 (by decide +kernel) _ rfl fun s21 h21 e21 => ?_
  have r21 := e21.trans r20
  refine h21.dupR hc 2 (v := 0x480) rfl (nextAt_trie (pc := 0x5b4) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) _ rfl fun s22 h22 e22 => ?_
  have r22 := e22.trans r21
  refine h22.binR hc (op := .add) rfl (nextAt_trie (pc := 0x5b5) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x560 (by decide +kernel) _ rfl fun s23 h23 e23 => ?_
  have r23 := e23.trans r22
  refine h23.pushR hc [0x40] (by decide) (nextAt_trie (pc := 0x5b6) (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x40 _ (by decide +kernel) rfl fun s24 h24 e24 => ?_
  have r24 := e24.trans r23
  refine h24.mstoreR hc (nextAt_trie (pc := 0x5b8) (by decide +kernel)) (k := 3) (by rw [z0]; decide) (by omega) _ rfl fun s25 h25 e25 => ?_
  have z25 := size_write_of_inside z0 (by decide) (U256.toNat 0x40) (U256.toBytes 0x560) (by rw [U256.length_toBytes]; decide)
  have r25 := e25.trans r24
  refine h25.returndatasize hc (nextAt_trie (pc := 0x5b9) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) _ rfl fun s26 h26r e26 => ?_
  have h26 := h26r.top_eq (b := 0xc0) (by rw [r25, hlen]; rfl)
  have r26 := e26.trans r25
  refine h26.dupR hc 2 (v := 0x480) rfl (nextAt_trie (pc := 0x5ba) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) _ rfl fun s27 h27 e27 => ?_
  have r27 := e27.trans r26
  refine h27.mstoreR hc (nextAt_trie (pc := 0x5bb) (by decide +kernel)) (k := 3) (by rw [z25]; decide) (by omega) _ rfl fun s28 h28 e28 => ?_
  have z28 := size_write_of_inside z25 (by decide) (U256.toNat 0x480) (U256.toBytes 0xc0) (by rw [U256.length_toBytes]; decide)
  have r28 := e28.trans r27
  refine h28.returndatasize hc (nextAt_trie (pc := 0x5bc) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) _ rfl fun s29 h29r e29 => ?_
  have h29 := h29r.top_eq (b := 0xc0) (by rw [r28, hlen]; rfl)
  have r29 := e29.trans r28
  refine h29.pushR hc [0x00] (by decide) (nextAt_trie (pc := 0x5bd) (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x0 _ (by decide +kernel) rfl fun s30 h30 e30 => ?_
  have r30 := e30.trans r29
  refine h30.pushR hc [0x20] (by decide) (nextAt_trie (pc := 0x5bf) (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x20 _ (by decide +kernel) rfl fun s31 h31 e31 => ?_
  have r31 := e31.trans r30
  refine h31.dupR hc 4 (v := 0x480) rfl (nextAt_trie (pc := 0x5c1) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) _ rfl fun s32 h32 e32 => ?_
  have r32 := e32.trans r31
  refine h32.binR hc (op := .add) rfl (nextAt_trie (pc := 0x5c2) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x4a0 (by decide +kernel) _ rfl fun s33 h33 e33 => ?_
  have r33 := e33.trans r32
  refine h33.returndatacopy (dec_plain hc (nextAt_trie (pc := 0x5c3) (by decide +kernel))) r33 (by rw [hlen]; decide) (charge := 21) (by rw [z28]; decide) (by omega) rfl fun s34 h34 => ?_
  exact k s34 (h34.regas (by omega) (by omega))

private theorem verifyReply {s : Frame.State} {G c : Nat} (R : DoCallReq ctx 964)
    (h0 : Sh W s [0xc0, 0x480, 0x1, 0x0, 0x0, 0x60, 0x0, 0x80, (tgtW ctx), 0x4d1, 0x60, 0x80, (tgtW ctx), 0x2ff, (roleW), 0x60, 0x80, (tgtW ctx), 0x181, 0x3aada4d2] (copied ctx rd) G c) (hg : c + 222 ≤ G)
    (k : ∀ s', Sh W s' [0x480, 0x3aada4d2] (copied ctx rd) G (c + 222) → Reach ⟨0x181, ctx, s'⟩ P) :
    Reach ⟨0x5c4, ctx, s⟩ P := by
  have hc := R.code
  have z0 := copied_size ctx rd
  refine h0.push hc [0x05, 0xcd] (by decide) (nextAt_trie (pc := 0x5c4) (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x5cd _ (by decide +kernel) rfl fun s1 h1 => ?_
  refine h1.jump hc (jumpAt_trie (pc := 0x5c7) (by decide +kernel)) (by decide +kernel) (by omega) 0x5cd _ (by decide +kernel) rfl fun s2 h2 => ?_
  refine h2.jumpdest hc (jumpAt_trie (pc := 0x5cd) (by decide +kernel)) (by omega) _ rfl fun s3 h3 => ?_
  refine h3.pop hc (nextAt_trie (pc := 0x5ce) (by decide +kernel)) (by omega) _ rfl fun s4 h4 => ?_
  refine h4.swap hc 1 (S' := [0x0, 0x1, 0x480, 0x0, 0x60, 0x0, 0x80, (tgtW ctx), 0x4d1, 0x60, 0x80, (tgtW ctx), 0x2ff, (roleW), 0x60, 0x80, (tgtW ctx), 0x181, 0x3aada4d2]) rfl (nextAt_trie (pc := 0x5cf) (by decide +kernel)) (by omega) _ rfl fun s5 h5 => ?_
  refine h5.pop hc (nextAt_trie (pc := 0x5d0) (by decide +kernel)) (by omega) _ rfl fun s6 h6 => ?_
  refine h6.swap hc 1 (S' := [0x0, 0x480, 0x1, 0x60, 0x0, 0x80, (tgtW ctx), 0x4d1, 0x60, 0x80, (tgtW ctx), 0x2ff, (roleW), 0x60, 0x80, (tgtW ctx), 0x181, 0x3aada4d2]) rfl (nextAt_trie (pc := 0x5d1) (by decide +kernel)) (by omega) _ rfl fun s7 h7 => ?_
  refine h7.pop hc (nextAt_trie (pc := 0x5d2) (by decide +kernel)) (by omega) _ rfl fun s8 h8 => ?_
  refine h8.push hc [0x05, 0xdd] (by decide) (nextAt_trie (pc := 0x5d3) (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x5dd _ (by decide +kernel) rfl fun s9 h9 => ?_
  refine h9.dup hc 6 (v := (tgtW ctx)) rfl (nextAt_trie (pc := 0x5d6) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) _ rfl fun s10 h10 => ?_
  refine h10.dup hc 3 (v := 0x1) rfl (nextAt_trie (pc := 0x5d7) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) _ rfl fun s11 h11 => ?_
  refine h11.dup hc 3 (v := 0x480) rfl (nextAt_trie (pc := 0x5d8) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) _ rfl fun s12 h12 => ?_
  refine h12.push hc [0x06, 0x24] (by decide) (nextAt_trie (pc := 0x5d9) (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x624 _ (by decide +kernel) rfl fun s13 h13 => ?_
  refine h13.jump hc (jumpAt_trie (pc := 0x5dc) (by decide +kernel)) (by decide +kernel) (by omega) 0x624 _ (by decide +kernel) rfl fun s14 h14 => ?_
  refine h14.jumpdest hc (jumpAt_trie (pc := 0x624) (by decide +kernel)) (by omega) _ rfl fun s15 h15 => ?_
  refine h15.push hc [0x60] (by decide) (nextAt_trie (pc := 0x625) (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x60 _ (by decide +kernel) rfl fun s16 h16 => ?_
  refine h16.dup hc 2 (v := 0x1) rfl (nextAt_trie (pc := 0x627) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) _ rfl fun s17 h17 => ?_
  refine h17.push hc [0x06, 0x39] (by decide) (nextAt_trie (pc := 0x628) (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x639 _ (by decide +kernel) rfl fun s18 h18 => ?_
  refine h18.jumpi_taken hc (jumpAt_trie (pc := 0x62b) (by decide +kernel)) (by decide) (by decide +kernel) (by omega) 0x639 _ (by decide +kernel) rfl fun s19 h19 => ?_
  refine h19.jumpdest hc (jumpAt_trie (pc := 0x639) (by decide +kernel)) (by omega) _ rfl fun s20 h20 => ?_
  refine h20.dup hc 1 (v := 0x480) rfl (nextAt_trie (pc := 0x63a) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) _ rfl fun s21 h21 => ?_
  refine h21.mload hc (nextAt_trie (pc := 0x63b) (by decide +kernel)) (by rw [z0]; decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0xc0 (copied_length ctx rd) _ rfl fun s22 h22 => ?_
  refine h22.un hc (op := .iszero) rfl (nextAt_trie (pc := 0x63c) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x0 (by decide +kernel) _ rfl fun s23 h23 => ?_
  refine h23.dup hc 0 (v := 0x0) rfl (nextAt_trie (pc := 0x63d) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) _ rfl fun s24 h24 => ?_
  refine h24.un hc (op := .iszero) rfl (nextAt_trie (pc := 0x63e) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x1 (by decide +kernel) _ rfl fun s25 h25 => ?_
  refine h25.push hc [0x06, 0x50] (by decide) (nextAt_trie (pc := 0x63f) (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x650 _ (by decide +kernel) rfl fun s26 h26 => ?_
  refine h26.jumpi_taken hc (jumpAt_trie (pc := 0x642) (by decide +kernel)) (by decide) (by decide +kernel) (by omega) 0x650 _ (by decide +kernel) rfl fun s27 h27 => ?_
  refine h27.jumpdest hc (jumpAt_trie (pc := 0x650) (by decide +kernel)) (by omega) _ rfl fun s28 h28 => ?_
  refine h28.un hc (op := .iszero) rfl (nextAt_trie (pc := 0x651) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x1 (by decide +kernel) _ rfl fun s29 h29 => ?_
  refine h29.push hc [0x06, 0x79] (by decide) (nextAt_trie (pc := 0x652) (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x679 _ (by decide +kernel) rfl fun s30 h30 => ?_
  refine h30.jumpi_taken hc (jumpAt_trie (pc := 0x655) (by decide +kernel)) (by decide) (by decide +kernel) (by omega) 0x679 _ (by decide +kernel) rfl fun s31 h31 => ?_
  refine h31.jumpdest hc (jumpAt_trie (pc := 0x679) (by decide +kernel)) (by omega) _ rfl fun s32 h32 => ?_
  refine h32.pop hc (nextAt_trie (pc := 0x67a) (by decide +kernel)) (by omega) _ rfl fun s33 h33 => ?_
  refine h33.dup hc 0 (v := 0x480) rfl (nextAt_trie (pc := 0x67b) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) _ rfl fun s34 h34 => ?_
  refine h34.push hc [0x04, 0xd1] (by decide) (nextAt_trie (pc := 0x67c) (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x4d1 _ (by decide +kernel) rfl fun s35 h35 => ?_
  refine h35.jump hc (jumpAt_trie (pc := 0x67f) (by decide +kernel)) (by decide +kernel) (by omega) 0x4d1 _ (by decide +kernel) rfl fun s36 h36 => ?_
  refine h36.jumpdest hc (jumpAt_trie (pc := 0x4d1) (by decide +kernel)) (by omega) _ rfl fun s37 h37 => ?_
  refine h37.swap hc 3 (S' := [0x5dd, 0x480, 0x1, (tgtW ctx), 0x480, 0x480, 0x1, 0x60, 0x0, 0x80, (tgtW ctx), 0x4d1, 0x60, 0x80, (tgtW ctx), 0x2ff, (roleW), 0x60, 0x80, (tgtW ctx), 0x181, 0x3aada4d2]) rfl (nextAt_trie (pc := 0x4d2) (by decide +kernel)) (by omega) _ rfl fun s38 h38 => ?_
  refine h38.swap hc 2 (S' := [(tgtW ctx), 0x480, 0x1, 0x5dd, 0x480, 0x480, 0x1, 0x60, 0x0, 0x80, (tgtW ctx), 0x4d1, 0x60, 0x80, (tgtW ctx), 0x2ff, (roleW), 0x60, 0x80, (tgtW ctx), 0x181, 0x3aada4d2]) rfl (nextAt_trie (pc := 0x4d3) (by decide +kernel)) (by omega) _ rfl fun s39 h39 => ?_
  refine h39.pop hc (nextAt_trie (pc := 0x4d4) (by decide +kernel)) (by omega) _ rfl fun s40 h40 => ?_
  refine h40.pop hc (nextAt_trie (pc := 0x4d5) (by decide +kernel)) (by omega) _ rfl fun s41 h41 => ?_
  refine h41.pop hc (nextAt_trie (pc := 0x4d6) (by decide +kernel)) (by omega) _ rfl fun s42 h42 => ?_
  refine h42.jump hc (jumpAt_trie (pc := 0x4d7) (by decide +kernel)) (by decide +kernel) (by omega) 0x5dd _ (by decide +kernel) rfl fun s43 h43 => ?_
  refine h43.jumpdest hc (jumpAt_trie (pc := 0x5dd) (by decide +kernel)) (by omega) _ rfl fun s44 h44 => ?_
  refine h44.swap hc 6 (S' := [0x4d1, 0x480, 0x1, 0x60, 0x0, 0x80, (tgtW ctx), 0x480, 0x60, 0x80, (tgtW ctx), 0x2ff, (roleW), 0x60, 0x80, (tgtW ctx), 0x181, 0x3aada4d2]) rfl (nextAt_trie (pc := 0x5de) (by decide +kernel)) (by omega) _ rfl fun s45 h45 => ?_
  refine h45.swap hc 5 (S' := [(tgtW ctx), 0x480, 0x1, 0x60, 0x0, 0x80, 0x4d1, 0x480, 0x60, 0x80, (tgtW ctx), 0x2ff, (roleW), 0x60, 0x80, (tgtW ctx), 0x181, 0x3aada4d2]) rfl (nextAt_trie (pc := 0x5df) (by decide +kernel)) (by omega) _ rfl fun s46 h46 => ?_
  refine h46.pop hc (nextAt_trie (pc := 0x5e0) (by decide +kernel)) (by omega) _ rfl fun s47 h47 => ?_
  refine h47.pop hc (nextAt_trie (pc := 0x5e1) (by decide +kernel)) (by omega) _ rfl fun s48 h48 => ?_
  refine h48.pop hc (nextAt_trie (pc := 0x5e2) (by decide +kernel)) (by omega) _ rfl fun s49 h49 => ?_
  refine h49.pop hc (nextAt_trie (pc := 0x5e3) (by decide +kernel)) (by omega) _ rfl fun s50 h50 => ?_
  refine h50.pop hc (nextAt_trie (pc := 0x5e4) (by decide +kernel)) (by omega) _ rfl fun s51 h51 => ?_
  refine h51.pop hc (nextAt_trie (pc := 0x5e5) (by decide +kernel)) (by omega) _ rfl fun s52 h52 => ?_
  refine h52.jump hc (jumpAt_trie (pc := 0x5e6) (by decide +kernel)) (by decide +kernel) (by omega) 0x4d1 _ (by decide +kernel) rfl fun s53 h53 => ?_
  refine h53.jumpdest hc (jumpAt_trie (pc := 0x4d1) (by decide +kernel)) (by omega) _ rfl fun s54 h54 => ?_
  refine h54.swap hc 3 (S' := [0x2ff, 0x60, 0x80, (tgtW ctx), 0x480, (roleW), 0x60, 0x80, (tgtW ctx), 0x181, 0x3aada4d2]) rfl (nextAt_trie (pc := 0x4d2) (by decide +kernel)) (by omega) _ rfl fun s55 h55 => ?_
  refine h55.swap hc 2 (S' := [(tgtW ctx), 0x60, 0x80, 0x2ff, 0x480, (roleW), 0x60, 0x80, (tgtW ctx), 0x181, 0x3aada4d2]) rfl (nextAt_trie (pc := 0x4d3) (by decide +kernel)) (by omega) _ rfl fun s56 h56 => ?_
  refine h56.pop hc (nextAt_trie (pc := 0x4d4) (by decide +kernel)) (by omega) _ rfl fun s57 h57 => ?_
  refine h57.pop hc (nextAt_trie (pc := 0x4d5) (by decide +kernel)) (by omega) _ rfl fun s58 h58 => ?_
  refine h58.pop hc (nextAt_trie (pc := 0x4d6) (by decide +kernel)) (by omega) _ rfl fun s59 h59 => ?_
  refine h59.jump hc (jumpAt_trie (pc := 0x4d7) (by decide +kernel)) (by decide +kernel) (by omega) 0x2ff _ (by decide +kernel) rfl fun s60 h60 => ?_
  refine h60.jumpdest hc (jumpAt_trie (pc := 0x2ff) (by decide +kernel)) (by omega) _ rfl fun s61 h61 => ?_
  refine h61.swap hc 4 (S' := [0x181, (roleW), 0x60, 0x80, (tgtW ctx), 0x480, 0x3aada4d2]) rfl (nextAt_trie (pc := 0x300) (by decide +kernel)) (by omega) _ rfl fun s62 h62 => ?_
  refine h62.swap hc 3 (S' := [(tgtW ctx), (roleW), 0x60, 0x80, 0x181, 0x480, 0x3aada4d2]) rfl (nextAt_trie (pc := 0x301) (by decide +kernel)) (by omega) _ rfl fun s63 h63 => ?_
  refine h63.pop hc (nextAt_trie (pc := 0x302) (by decide +kernel)) (by omega) _ rfl fun s64 h64 => ?_
  refine h64.pop hc (nextAt_trie (pc := 0x303) (by decide +kernel)) (by omega) _ rfl fun s65 h65 => ?_
  refine h65.pop hc (nextAt_trie (pc := 0x304) (by decide +kernel)) (by omega) _ rfl fun s66 h66 => ?_
  refine h66.pop hc (nextAt_trie (pc := 0x305) (by decide +kernel)) (by omega) _ rfl fun s67 h67 => ?_
  refine h67.jump hc (jumpAt_trie (pc := 0x306) (by decide +kernel)) (by decide +kernel) (by omega) 0x181 _ (by decide +kernel) rfl fun s68 h68 => ?_
  exact k s68 (h68.regas (by omega) (by omega))

private theorem beginEncoding {s : Frame.State} {G c : Nat} (R : DoCallReq ctx 964)
    (h0 : Sh W s [0x480, 0x3aada4d2] (copied ctx rd) G c) (hg : c + 100 ≤ G)
    (k : ∀ s', Sh W s' [0x0, 0x4a0, 0x5a0, 0xc0, 0x868, 0xc0, 0x0, 0x560, 0x480, 0xd8, 0x3aada4d2] (header ctx rd) G (c + 100) → Reach ⟨0x828, ctx, s'⟩ P) :
    Reach ⟨0x181, ctx, s⟩ P := by
  have hc := R.code
  have z0 := copied_size ctx rd
  refine h0.jumpdest hc (jumpAt_trie (pc := 0x181) (by decide +kernel)) (by omega) _ rfl fun s1 h1 => ?_
  refine h1.push hc [0x40] (by decide) (nextAt_trie (pc := 0x182) (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x40 _ (by decide +kernel) rfl fun s2 h2 => ?_
  refine h2.mload hc (nextAt_trie (pc := 0x184) (by decide +kernel)) (by rw [z0]; decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x560 (copied_free ctx rd) _ rfl fun s3 h3 => ?_
  refine h3.push hc [0x00, 0xd8] (by decide) (nextAt_trie (pc := 0x185) (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0xd8 _ (by decide +kernel) rfl fun s4 h4 => ?_
  refine h4.swap hc 1 (S' := [0x480, 0x560, 0xd8, 0x3aada4d2]) rfl (nextAt_trie (pc := 0x188) (by decide +kernel)) (by omega) _ rfl fun s5 h5 => ?_
  refine h5.swap hc 0 (S' := [0x560, 0x480, 0xd8, 0x3aada4d2]) rfl (nextAt_trie (pc := 0x189) (by decide +kernel)) (by omega) _ rfl fun s6 h6 => ?_
  refine h6.push hc [0x08, 0x49] (by decide) (nextAt_trie (pc := 0x18a) (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x849 _ (by decide +kernel) rfl fun s7 h7 => ?_
  refine h7.jump hc (jumpAt_trie (pc := 0x18d) (by decide +kernel)) (by decide +kernel) (by omega) 0x849 _ (by decide +kernel) rfl fun s8 h8 => ?_
  refine h8.jumpdest hc (jumpAt_trie (pc := 0x849) (by decide +kernel)) (by omega) _ rfl fun s9 h9 => ?_
  refine h9.push hc [0x20] (by decide) (nextAt_trie (pc := 0x84a) (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x20 _ (by decide +kernel) rfl fun s10 h10 => ?_
  refine h10.dup hc 1 (v := 0x560) rfl (nextAt_trie (pc := 0x84c) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) _ rfl fun s11 h11 => ?_
  refine h11.mstoreIn hc (nextAt_trie (pc := 0x84d) (by decide +kernel)) z0 (by decide) (by decide) (by omega) _ rfl fun s12 h12 z12 => ?_
  refine h12.push hc [0x00] (by decide) (nextAt_trie (pc := 0x84e) (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x0 _ (by decide +kernel) rfl fun s13 h13 => ?_
  refine h13.dup hc 2 (v := 0x480) rfl (nextAt_trie (pc := 0x850) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) _ rfl fun s14 h14 => ?_
  refine h14.mload hc (nextAt_trie (pc := 0x851) (by decide +kernel)) (by rw [z12]; decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0xc0 (header_length ctx rd) _ rfl fun s15 h15 => ?_
  refine h15.dup hc 0 (v := 0xc0) rfl (nextAt_trie (pc := 0x852) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) _ rfl fun s16 h16 => ?_
  refine h16.push hc [0x20] (by decide) (nextAt_trie (pc := 0x853) (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x20 _ (by decide +kernel) rfl fun s17 h17 => ?_
  refine h17.dup hc 4 (v := 0x560) rfl (nextAt_trie (pc := 0x855) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) _ rfl fun s18 h18 => ?_
  refine h18.bin hc (op := .add) rfl (nextAt_trie (pc := 0x856) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x580 (by decide +kernel) _ rfl fun s19 h19 => ?_
  refine h19.mstoreIn hc (nextAt_trie (pc := 0x857) (by decide +kernel)) z12 (by decide) (by decide) (by omega) _ rfl fun s20 h20 z20 => ?_
  refine h20.push hc [0x08, 0x68] (by decide) (nextAt_trie (pc := 0x858) (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x868 _ (by decide +kernel) rfl fun s21 h21 => ?_
  refine h21.dup hc 1 (v := 0xc0) rfl (nextAt_trie (pc := 0x85b) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) _ rfl fun s22 h22 => ?_
  refine h22.push hc [0x40] (by decide) (nextAt_trie (pc := 0x85c) (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x40 _ (by decide +kernel) rfl fun s23 h23 => ?_
  refine h23.dup hc 5 (v := 0x560) rfl (nextAt_trie (pc := 0x85e) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) _ rfl fun s24 h24 => ?_
  refine h24.bin hc (op := .add) rfl (nextAt_trie (pc := 0x85f) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x5a0 (by decide +kernel) _ rfl fun s25 h25 => ?_
  refine h25.push hc [0x20] (by decide) (nextAt_trie (pc := 0x860) (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x20 _ (by decide +kernel) rfl fun s26 h26 => ?_
  refine h26.dup hc 7 (v := 0x480) rfl (nextAt_trie (pc := 0x862) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) _ rfl fun s27 h27 => ?_
  refine h27.bin hc (op := .add) rfl (nextAt_trie (pc := 0x863) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x4a0 (by decide +kernel) _ rfl fun s28 h28 => ?_
  refine h28.push hc [0x08, 0x25] (by decide) (nextAt_trie (pc := 0x864) (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x825 _ (by decide +kernel) rfl fun s29 h29 => ?_
  refine h29.jump hc (jumpAt_trie (pc := 0x867) (by decide +kernel)) (by decide +kernel) (by omega) 0x825 _ (by decide +kernel) rfl fun s30 h30 => ?_
  refine h30.jumpdest hc (jumpAt_trie (pc := 0x825) (by decide +kernel)) (by omega) _ rfl fun s31 h31 => ?_
  refine h31.push hc [0x00] (by decide) (nextAt_trie (pc := 0x826) (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x0 _ (by decide +kernel) rfl fun s32 h32 => ?_
  exact k s32 (h32.regas (by omega) (by omega))

private theorem finishEncoding {s : Frame.State} {G c : Nat} (R : DoCallReq ctx 964)
    (h0 : Sh W s [0xc0, 0x4a0, 0x5a0, 0xc0, 0x868, 0xc0, 0x0, 0x560, 0x480, 0xd8, 0x3aada4d2] (encoded ctx rd) G c) (hg : c + 96 ≤ G)
    (k : ∀ s', Sh W s' [0x560, 0x100, 0x3aada4d2] (packed ctx rd) G (c + 96) → Reach ⟨0xe0, ctx, s'⟩ P) :
    Reach ⟨0x840, ctx, s⟩ P := by
  have hc := R.code
  have z0 := encoded_size ctx rd
  refine h0.jumpdest hc (jumpAt_trie (pc := 0x840) (by decide +kernel)) (by omega) _ rfl fun s1 h1 => ?_
  refine h1.pop hc (nextAt_trie (pc := 0x841) (by decide +kernel)) (by omega) _ rfl fun s2 h2 => ?_
  refine h2.pop hc (nextAt_trie (pc := 0x842) (by decide +kernel)) (by omega) _ rfl fun s3 h3 => ?_
  refine h3.push hc [0x00] (by decide) (nextAt_trie (pc := 0x843) (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x0 _ (by decide +kernel) rfl fun s4 h4 => ?_
  refine h4.swap hc 1 (S' := [0xc0, 0x5a0, 0x0, 0x868, 0xc0, 0x0, 0x560, 0x480, 0xd8, 0x3aada4d2]) rfl (nextAt_trie (pc := 0x845) (by decide +kernel)) (by omega) _ rfl fun s5 h5 => ?_
  refine h5.bin hc (op := .add) rfl (nextAt_trie (pc := 0x846) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x660 (by decide +kernel) _ rfl fun s6 h6 => ?_
  refine h6.mstoreIn hc (nextAt_trie (pc := 0x847) (by decide +kernel)) z0 (by decide) (by decide) (by omega) _ rfl fun s7 h7 z7 => ?_
  refine h7.jump hc (jumpAt_trie (pc := 0x848) (by decide +kernel)) (by decide +kernel) (by omega) 0x868 _ (by decide +kernel) rfl fun s8 h8 => ?_
  refine h8.jumpdest hc (jumpAt_trie (pc := 0x868) (by decide +kernel)) (by omega) _ rfl fun s9 h9 => ?_
  refine h9.push hc [0x1f] (by decide) (nextAt_trie (pc := 0x869) (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x1f _ (by decide +kernel) rfl fun s10 h10 => ?_
  refine h10.bin hc (op := .add) rfl (nextAt_trie (pc := 0x86b) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0xdf (by decide +kernel) _ rfl fun s11 h11 => ?_
  refine h11.push hc [0x1f] (by decide) (nextAt_trie (pc := 0x86c) (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x1f _ (by decide +kernel) rfl fun s12 h12 => ?_
  refine h12.un hc (op := .not) rfl (nextAt_trie (pc := 0x86e) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0 (by decide +kernel) _ rfl fun s13 h13 => ?_
  refine h13.bin hc (op := .and) rfl (nextAt_trie (pc := 0x86f) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0xc0 (by decide +kernel) _ rfl fun s14 h14 => ?_
  refine h14.swap hc 1 (S' := [0x560, 0x0, 0xc0, 0x480, 0xd8, 0x3aada4d2]) rfl (nextAt_trie (pc := 0x870) (by decide +kernel)) (by omega) _ rfl fun s15 h15 => ?_
  refine h15.swap hc 0 (S' := [0x0, 0x560, 0xc0, 0x480, 0xd8, 0x3aada4d2]) rfl (nextAt_trie (pc := 0x871) (by decide +kernel)) (by omega) _ rfl fun s16 h16 => ?_
  refine h16.swap hc 1 (S' := [0xc0, 0x560, 0x0, 0x480, 0xd8, 0x3aada4d2]) rfl (nextAt_trie (pc := 0x872) (by decide +kernel)) (by omega) _ rfl fun s17 h17 => ?_
  refine h17.bin hc (op := .add) rfl (nextAt_trie (pc := 0x873) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x620 (by decide +kernel) _ rfl fun s18 h18 => ?_
  refine h18.push hc [0x40] (by decide) (nextAt_trie (pc := 0x874) (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x40 _ (by decide +kernel) rfl fun s19 h19 => ?_
  refine h19.bin hc (op := .add) rfl (nextAt_trie (pc := 0x876) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x660 (by decide +kernel) _ rfl fun s20 h20 => ?_
  refine h20.swap hc 2 (S' := [0xd8, 0x0, 0x480, 0x660, 0x3aada4d2]) rfl (nextAt_trie (pc := 0x877) (by decide +kernel)) (by omega) _ rfl fun s21 h21 => ?_
  refine h21.swap hc 1 (S' := [0x480, 0x0, 0xd8, 0x660, 0x3aada4d2]) rfl (nextAt_trie (pc := 0x878) (by decide +kernel)) (by omega) _ rfl fun s22 h22 => ?_
  refine h22.pop hc (nextAt_trie (pc := 0x879) (by decide +kernel)) (by omega) _ rfl fun s23 h23 => ?_
  refine h23.pop hc (nextAt_trie (pc := 0x87a) (by decide +kernel)) (by omega) _ rfl fun s24 h24 => ?_
  refine h24.jump hc (jumpAt_trie (pc := 0x87b) (by decide +kernel)) (by decide +kernel) (by omega) 0xd8 _ (by decide +kernel) rfl fun s25 h25 => ?_
  refine h25.jumpdest hc (jumpAt_trie (pc := 0xd8) (by decide +kernel)) (by omega) _ rfl fun s26 h26 => ?_
  refine h26.push hc [0x40] (by decide) (nextAt_trie (pc := 0xd9) (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x40 _ (by decide +kernel) rfl fun s27 h27 => ?_
  refine h27.mload hc (nextAt_trie (pc := 0xdb) (by decide +kernel)) (by rw [z7]; decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x560 (packed_free ctx rd) _ rfl fun s28 h28 => ?_
  refine h28.dup hc 0 (v := 0x560) rfl (nextAt_trie (pc := 0xdc) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) _ rfl fun s29 h29 => ?_
  refine h29.swap hc 1 (S' := [0x660, 0x560, 0x560, 0x3aada4d2]) rfl (nextAt_trie (pc := 0xdd) (by decide +kernel)) (by omega) _ rfl fun s30 h30 => ?_
  refine h30.bin hc (op := .sub) rfl (nextAt_trie (pc := 0xde) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x100 (by decide +kernel) _ rfl fun s31 h31 => ?_
  refine h31.swap hc 0 (S' := [0x560, 0x100, 0x3aada4d2]) rfl (nextAt_trie (pc := 0xdf) (by decide +kernel)) (by omega) _ rfl fun s32 h32 => ?_
  exact k s32 (h32.regas (by omega) (by omega))

/-- The nonempty branch for the bundled request reaches the return in the same world,
within the same gas allowance as the empty branch. -/
theorem afterBundle {s : Frame.State} {G c : Nat} (R : DoCallReq ctx 964)
    (reply : s.machine.returnData = rd) (hlen : rd.length = 192)
    (h0 : Sh W s (1 :: callStack ctx 964) (memD ctx.calldata 964 ctx.caller) G c)
    (hg : c + postCall ≤ G) :
    Reach ⟨0x599, ctx, s⟩ fun q => q.pc = 0xe0 ∧ q.context = ctx ∧ ∃ bytes out,
      Nonempty (Frame.Run q (.exit (.ok (.finished bytes out)))) ∧ out.world = W ∧
        G - (c + postCall) ≤ out.machine.gasLeft := by
  unfold postCall at hg ⊢
  have noExpansion : calculateMemoryGasCost (copyMem (header ctx rd) 0x4a0 0x5a0 (rounds 192)).size -
      calculateMemoryGasCost (header ctx rd).size = 0 := by
    change calculateMemoryGasCost (encoded ctx rd).size - _ = 0
    rw [encoded_size, header_size, Nat.sub_self]
  have six : rounds 192 = 6 := rfl
  refine copyReply R reply hlen h0 (by omega) fun _ h1 =>
    verifyReply R h1 (by omega) fun _ h2 => beginEncoding R h2 (by omega) fun _ h3 =>
    copy_loop R.code (header ctx rd) 0x4a0 0x5a0 192 (by decide) (by rw [header_size]; decide)
      (by rw [header_size]; decide) (by decide) (by decide) (by decide) h3
      (by rw [noExpansion, six]; omega) fun _ h4 => ?_
  rw [noExpansion] at h4
  refine finishEncoding R h4 (by omega) fun _ h5 => Reach.here ?_
  refine ⟨rfl, rfl, ?_⟩
  have decoded : HaltOp.At ctx.code 0xe0 .return_ := by
    rw [HaltOp.At, R.code, ← getOpT_eq codeTrie]
    rfl
  have size : (packed ctx rd).size = 2176 := store_inside (encoded_size ctx rd) _ _ (by decide)
  obtain ⟨out, tail, world, gas⟩ := Sh.returnBytes h5 decoded (by rw [size]; decide) rfl
  exact ⟨_, out, tail, world, by omega⟩

end Blanc.Lift.AlmProxy.Walk
