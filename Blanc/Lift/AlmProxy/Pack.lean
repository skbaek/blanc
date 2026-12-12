import Blanc.Lift.AlmProxy.Role

/-!
# `ALMProxy.doCall`: from the role check to the forwarding `CALL`

From `functionCall(target, data)` at pc `0x4c3` to the `CALL` at pc `0x598`:
`functionCallWithValue(target, data, 0)` checks `SELFBALANCE ≥ 0`, packs the request with
`abi.encodePacked(data)` (the word-copy loop, `copy_loop`, from `0xa0` to the free-memory pointer
`fmpW L`, and a zero word after it), and pushes the `CALL`'s operands with `GAS` on top: the target,
no value, the input window `(fmpW L, L)` and an empty output window at `fmpW L`.

* `toCall`: from pc `0` to the `CALL`, `preCall L` gas (`SLOAD` priced cold), the world unchanged,
  the memory `memD`, for a request of `33` bytes or more (`2 ≤ rounds L`).
* `memD_input`: the input window of `memD` is the request, the call data's bytes from `0x64`.
-/

namespace Blanc.Lift

open Jaune

/-- Accesses inside a memory leave it as it is. -/
theorem Memory.extends_inside {m : Memory} {pairs : List (Nat × Nat)}
    (h : memorySizeAfterAccesses m.size pairs = m.size) : m.extends pairs = m := by
  cases m with
  | mk d n wf =>
    change Memory.mk d (memorySizeAfterAccesses n pairs) _ = Memory.mk d n wf
    congr

end Blanc.Lift

namespace Blanc.Lift.AlmProxy.Walk

open Jaune Blanc.Lift

variable {ctx : CallContext} {P : Frame.Running → Prop} {W : World} {L : Nat}

theorem ltCheck_zero (x : U256) : U256.ltCheck x 0 = 0 :=
  U256.ltCheck_eq_zero_iff.mpr (by
    rw [U256.lt_iff_toNat_lt_toNat, show (0 : U256).toNat = 0 by decide]
    exact Nat.not_lt_zero _)

theorem in40w : U256.toNat 0x40 + 32 ≤ 0xc0 + 32 * rounds L := by
  rw [show U256.toNat 0x40 = 64 by decide]
  omega

theorem in80w : U256.toNat 0x80 + 32 ≤ 0xc0 + 32 * rounds L := by
  rw [show U256.toNat 0x80 = 128 by decide]
  omega

/-! ### What the memory holds after the role check -/

theorem agree_low (m : Memory) (i : Nat) (bs : Bytes) (h : i + bs.length ≤ 64) (hi : Nat) :
    (m.write i bs).AgreeOn 64 hi m :=
  Memory.agreeOn_write_of_disjoint _ _ _ _ _ (Or.inl h)

/-- The role check wrote only the scratch words below `0x40`. -/
theorem memC_agree (cd : Bytes) (a : Address) (hi : Nat) :
    (memC cd L a).AgreeOn 64 hi (memB cd L) := by
  have w : ∀ (m : Memory) (i : Nat) (y : U256), i + 32 ≤ 64 →
      (m.write i y.toBytes).AgreeOn 64 hi m := fun m i y h =>
    agree_low m i _ (by rw [U256.length_toBytes]; exact h) hi
  have c1 : (memC1 cd L).AgreeOn 64 hi (memB cd L) :=
    (w _ _ _ (by decide)).trans (agree_low _ _ _ (by
      rw [ByteArray.length_sliceD]
      decide) hi)
  exact (w _ _ _ (by decide)).trans ((w _ _ _ (by decide)).trans ((w _ _ _ (by decide)).trans
    ((w _ _ _ (by decide)).trans c1)))

/-- The decode's later writes start at `0x80`. -/
theorem memB_agree1 (cd : Bytes) (hL : L < 2 ^ 32) : (memB cd L).AgreeOn 64 128 (memB1 L) :=
  (Memory.agreeOn_write_of_disjoint _ _ _ _ _ (Or.inr (by rw [toNat_lit (by omega)]; omega))).trans
    ((Memory.agreeOn_write_of_disjoint _ _ _ _ _ (Or.inr (by decide))).trans
      (Memory.agreeOn_write_of_disjoint _ _ _ _ _ (Or.inr (by decide))))

/-- The decode's later writes start at `0xa0`. -/
theorem memB_agree2 (cd : Bytes) (hL : L < 2 ^ 32) : (memB cd L).AgreeOn 128 160 (memB2 L) :=
  (Memory.agreeOn_write_of_disjoint _ _ _ _ _ (Or.inr (by rw [toNat_lit (by omega)]; omega))).trans
    (Memory.agreeOn_write_of_disjoint _ _ _ _ _ (Or.inr (by decide)))

theorem memC_word40 (cd : Bytes) (a : Address) (hL : L < 2 ^ 32) :
    Bytes.toU256 (Array.sliceD (memC cd L a).data (U256.toNat 0x40) 32 0) = fmpW L := by
  change (memC cd L a).wordAt (U256.toNat 0x40) = fmpW L
  rw [show U256.toNat 0x40 = 64 by decide, Memory.wordAt_eq_of_agreeOn (memC_agree cd a (64 + 32)),
    Memory.wordAt_eq_of_agreeOn ((memB_agree1 cd hL).mono (Nat.le_refl _) (by omega)), memB1, show U256.toNat 0x40 = 64 by decide]
  exact wordAt_mstore _ _ _

theorem memC_word80 (cd : Bytes) (a : Address) (hL : L < 2 ^ 32) :
    Bytes.toU256 (Array.sliceD (memC cd L a).data (U256.toNat 0x80) 32 0) = L.toU256 := by
  change (memC cd L a).wordAt (U256.toNat 0x80) = L.toU256
  rw [show U256.toNat 0x80 = 128 by decide,
    Memory.wordAt_eq_of_agreeOn ((memC_agree cd a (128 + 32)).mono (by omega) (Nat.le_refl _)),
    Memory.wordAt_eq_of_agreeOn (memB_agree2 cd hL), memB2, show U256.toNat 0x80 = 128 by decide]
  exact wordAt_mstore _ _ _

/-! ### The memory the packing leaves -/

theorem copyMem_size_eq (M : Memory) (src dst : Nat) (hal : 32 ∣ M.size) (hd : 32 ∣ dst)
    (hle : dst ≤ M.size) : ∀ k, (copyMem M src dst k).size = max M.size (dst + 32 * k)
  | 0 => by
    rw [Nat.mul_zero, Nat.add_zero, Nat.max_eq_left hle]
    rfl
  | k + 1 => by
    rw [copyMem_size_succ M src dst hal k, copyMem_size_eq M src dst hal hd hle k,
      msa_val _ _ _ (by omega)]
    obtain ⟨a, ha⟩ := hal
    obtain ⟨b, hb⟩ := hd
    rw [ha, hb] at *
    rw [Nat.max_def, Nat.max_def, Nat.max_def]
    split <;> split <;> split <;> omega

/-- The memory after the request is packed at the free-memory pointer. -/
def memD0 (cd : Bytes) (L : Nat) (a : Address) : Memory :=
  copyMem (memC cd L a) 0xa0 (0xa0 + 32 * rounds L) (rounds L)

/-- The end of the packed request. -/
def endW (L : Nat) : U256 := (0xa0 + 32 * rounds L + L).toU256

/-- **The memory at the `CALL`**: the packed request followed by a zero word. -/
def memD (cd : Bytes) (L : Nat) (a : Address) : Memory :=
  (memD0 cd L a).write (endW L).toNat (U256.toBytes 0x0)

theorem memD0_size (cd : Bytes) (a : Address) (hL : L < 2 ^ 32) (hn : 2 ≤ rounds L) :
    (memD0 cd L a).size = 0xa0 + 64 * rounds L := by
  rw [memD0, copyMem_size_eq _ _ _ (by rw [memC_size cd a hL]; exact hal)
    (Nat.dvd_add (by decide) (Nat.dvd_mul_right _ _)) (by rw [memC_size cd a hL]; omega),
    memC_size cd a hL, Nat.max_def]
  have := hn
  split <;> omega

theorem endW_toNat (hL : L < 2 ^ 32) : (endW L).toNat = 0xa0 + 32 * rounds L + L := by
  have := rounds_le hL
  exact toNat_lit (by omega)

theorem msa_d :
    memorySizeAfterAccess (0xa0 + 64 * rounds L) (0xa0 + 32 * rounds L + L) 32 =
      0xc0 + 64 * rounds L := by
  rw [msa_val _ _ _ (by omega), Nat.max_def]
  unfold rounds at *
  split <;> omega

theorem memD_size (cd : Bytes) (a : Address) (hL : L < 2 ^ 32) (hn : 2 ≤ rounds L) :
    (memD cd L a).size = 0xc0 + 64 * rounds L := by
  rw [memD, size_mstore (memD0_size cd a hL hn) (Nat.dvd_add (by decide) (Dvd.dvd.mul_right (by decide) _)),
    endW_toNat hL]
  exact msa_d

theorem mstoreD_cost (cd : Bytes) (a : Address) (hL : L < 2 ^ 32) (hn : 2 ≤ rounds L) :
    Gas.veryLow + (calculateMemoryGasCost (memorySizeAfterAccesses (memD0 cd L a).size
        [((endW L).toNat, 32)]) - calculateMemoryGasCost (memD0 cd L a).size) =
      3 + (calculateMemoryGasCost (0xc0 + 64 * rounds L) -
        calculateMemoryGasCost (0xa0 + 64 * rounds L)) := by
  simp only [memorySizeAfterAccesses]
  rw [memD0_size cd a hL hn, endW_toNat hL, msa_d]
  rfl

theorem halD : 32 ∣ 0xc0 + 64 * rounds L :=
  Nat.dvd_add (by decide) (Dvd.dvd.mul_right (by decide) _)

theorem msa_in_eq {m : Memory} {n i : Nat} (h : m.size = n) (hal : 32 ∣ n) (hi : i + 32 ≤ n) :
    memorySizeAfterAccess m.size i 32 = m.size := by
  rw [h]
  exact msa_in hal hi

theorem in40D : U256.toNat 0x40 + 32 ≤ 0xc0 + 64 * rounds L := by
  rw [show U256.toNat 0x40 = 64 by decide]
  omega

theorem addFL : L.toU256 + fmpW L = endW L := by
  unfold fmpW endW
  rw [Nat.toU256_add_toU256]
  congr 1
  omega

theorem subFL (hL : L < 2 ^ 32) : endW L - fmpW L = L.toU256 := by
  have := rounds_le hL
  unfold fmpW endW
  rw [Nat.toU256_sub_toU256 (by omega) (by omega)]
  congr 1
  omega

/-- The packing writes at and after the free-memory pointer, `0xa0` or more. -/
theorem memD_agree (cd : Bytes) (a : Address) (hL : L < 2 ^ 32) :
    (memD cd L a).AgreeOn 0 160 (memC cd L a) :=
  (Memory.agreeOn_write_of_disjoint _ _ _ _ _ (Or.inr (by rw [endW_toNat hL]; omega))).trans
    ((copyMem_agree_below _ _ _ _).mono (Nat.le_refl _) (by omega))

theorem memD_word40 (cd : Bytes) (a : Address) (hL : L < 2 ^ 32) :
    Bytes.toU256 (Array.sliceD (memD cd L a).data (U256.toNat 0x40) 32 0) = fmpW L := by
  change (memD cd L a).wordAt (U256.toNat 0x40) = fmpW L
  rw [Memory.wordAt_eq_of_agreeOn ((memD_agree cd a hL).mono (Nat.zero_le _)
    (by rw [show U256.toNat 0x40 = 64 by decide]; omega))]
  exact memC_word40 cd a hL

/-! ### The walk -/

/-- `functionCallWithValue`'s balance check and the operands of `abi.encodePacked(data)`, to the
copy loop's head (pc `0x4c3` to `0x828`, `161` gas). -/
theorem toPack {s : Frame.State} {G c : Nat} (R : DoCallReq ctx L)
    (h0 : Sh W s [0x80, tgtW ctx, 0x2ff, roleW, 0x60, 0x80, tgtW ctx, 0x181, 0x3aada4d2] (memC ctx.calldata L ctx.caller) G c) (hg : c + 161 ≤ G)
    (k : ∀ s', Sh W s' [0x0, 0xa0, fmpW L, L.toU256, 0x8e5, L.toU256, 0x0, fmpW L, 0x80, 0x58b, 0x0, tgtW ctx, 0x0, 0x0, 0x60, 0x0, 0x80, tgtW ctx, 0x4d1, 0x60, 0x80, tgtW ctx, 0x2ff, roleW, 0x60,
      0x80, tgtW ctx, 0x181, 0x3aada4d2] (memC ctx.calldata L ctx.caller) G (c + 161) →
      Reach ⟨0x828, ctx, s'⟩ P) :
    Reach ⟨0x4c3, ctx, s⟩ P := by
  have hc := R.code
  have hop := forks_opcodes _ R.fork
  have z0 := memC_size ctx.calldata ctx.caller R.len
  refine h0.jumpdest hc (jumpAt_trie (pc := 0x4c3) (by decide +kernel)) (by omega) _ rfl fun s1 h1 => ?_
  refine h1.push hc [0x60] (by decide) (nextAt_trie (pc := 0x4c4) (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x60 _ (by decide +kernel) rfl fun s2 h2 => ?_
  refine h2.push hc [0x04, 0xd1] (by decide) (nextAt_trie (pc := 0x4c6) (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x4d1 _ (by decide +kernel) rfl fun s3 h3 => ?_
  refine h3.dup hc 3 (v := (tgtW ctx)) rfl (nextAt_trie (pc := 0x4c9) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) _ rfl fun s4 h4 => ?_
  refine h4.dup hc 3 (v := 0x80) rfl (nextAt_trie (pc := 0x4ca) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) _ rfl fun s5 h5 => ?_
  refine h5.push hc [0x00] (by decide) (nextAt_trie (pc := 0x4cb) (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x0 _ (by decide +kernel) rfl fun s6 h6 => ?_
  refine h6.push hc [0x05, 0x45] (by decide) (nextAt_trie (pc := 0x4cd) (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x545 _ (by decide +kernel) rfl fun s7 h7 => ?_
  refine h7.jump hc (jumpAt_trie (pc := 0x4d0) (by decide +kernel)) (by decide +kernel) (by omega) 0x545 _ (by decide +kernel) rfl fun s8 h8 => ?_
  refine h8.jumpdest hc (jumpAt_trie (pc := 0x545) (by decide +kernel)) (by omega) _ rfl fun s9 h9 => ?_
  refine h9.push hc [0x60] (by decide) (nextAt_trie (pc := 0x546) (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x60 _ (by decide +kernel) rfl fun s10 h10 => ?_
  refine h10.dup hc 1 (v := 0x0) rfl (nextAt_trie (pc := 0x548) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) _ rfl fun s11 h11 => ?_
  refine h11.selfbalance hc (nextAt_trie (pc := 0x549) (by decide +kernel)) R.fork (by omega) (by simp only [List.length_cons, List.length_nil]; omega) _ rfl fun s12 h12 => ?_
  refine h12.bin hc (op := .lt) rfl (nextAt_trie (pc := 0x54a) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x0 (ltCheck_zero _) _ rfl fun s13 h13 => ?_
  refine h13.un hc (op := .iszero) rfl (nextAt_trie (pc := 0x54b) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x1 (by decide +kernel) _ rfl fun s14 h14 => ?_
  refine h14.push hc [0x05, 0x6f] (by decide) (nextAt_trie (pc := 0x54c) (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x56f _ (by decide +kernel) rfl fun s15 h15 => ?_
  refine h15.jumpi_taken hc (jumpAt_trie (pc := 0x54f) (by decide +kernel)) (by decide) (by decide +kernel) (by omega) 0x56f _ (by decide +kernel) rfl fun s16 h16 => ?_
  refine h16.jumpdest hc (jumpAt_trie (pc := 0x56f) (by decide +kernel)) (by omega) _ rfl fun s17 h17 => ?_
  refine h17.push hc [0x00] (by decide) (nextAt_trie (pc := 0x570) (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x0 _ (by decide +kernel) rfl fun s18 h18 => ?_
  refine h18.dup hc 0 (v := 0x0) rfl (nextAt_trie (pc := 0x572) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) _ rfl fun s19 h19 => ?_
  refine h19.dup hc 5 (v := (tgtW ctx)) rfl (nextAt_trie (pc := 0x573) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) _ rfl fun s20 h20 => ?_
  refine h20.push hc [0x01] (by decide) (nextAt_trie (pc := 0x574) (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x1 _ (by decide +kernel) rfl fun s21 h21 => ?_
  refine h21.push hc [0x01] (by decide) (nextAt_trie (pc := 0x576) (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x1 _ (by decide +kernel) rfl fun s22 h22 => ?_
  refine h22.push hc [0xa0] (by decide) (nextAt_trie (pc := 0x578) (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0xa0 _ (by decide +kernel) rfl fun s23 h23 => ?_
  refine h23.shl hc (nextAt_trie (pc := 0x57a) (by decide +kernel)) hop.2 (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x10000000000000000000000000000000000000000 (by decide +kernel) _ rfl fun s24 h24 => ?_
  refine h24.bin hc (op := .sub) rfl (nextAt_trie (pc := 0x57b) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0xffffffffffffffffffffffffffffffffffffffff (by decide +kernel) _ rfl fun s25 h25 => ?_
  refine h25.bin hc (op := .and) rfl (nextAt_trie (pc := 0x57c) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) (tgtW ctx) (and_mask160_small' R.target) _ rfl fun s26 h26 => ?_
  refine h26.dup hc 4 (v := 0x0) rfl (nextAt_trie (pc := 0x57d) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) _ rfl fun s27 h27 => ?_
  refine h27.dup hc 6 (v := 0x80) rfl (nextAt_trie (pc := 0x57e) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) _ rfl fun s28 h28 => ?_
  refine h28.push hc [0x40] (by decide) (nextAt_trie (pc := 0x57f) (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x40 _ (by decide +kernel) rfl fun s29 h29 => ?_
  refine h29.mload hc (nextAt_trie (pc := 0x581) (by decide +kernel)) (by rw [z0]; exact msa_in hal in40w) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) (fmpW L) (memC_word40 _ _ R.len) _ rfl fun s30 h30 => ?_
  refine h30.push hc [0x05, 0x8b] (by decide) (nextAt_trie (pc := 0x582) (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x58b _ (by decide +kernel) rfl fun s31 h31 => ?_
  refine h31.swap hc 1 (S' := [0x80, (fmpW L), 0x58b, 0x0, (tgtW ctx), 0x0, 0x0, 0x60, 0x0, 0x80, (tgtW ctx), 0x4d1, 0x60, 0x80, (tgtW ctx), 0x2ff, (roleW), 0x60, 0x80, (tgtW ctx), 0x181, 0x3aada4d2]) rfl (nextAt_trie (pc := 0x585) (by decide +kernel)) (by omega) _ rfl fun s32 h32 => ?_
  refine h32.swap hc 0 (S' := [(fmpW L), 0x80, 0x58b, 0x0, (tgtW ctx), 0x0, 0x0, 0x60, 0x0, 0x80, (tgtW ctx), 0x4d1, 0x60, 0x80, (tgtW ctx), 0x2ff, (roleW), 0x60, 0x80, (tgtW ctx), 0x181, 0x3aada4d2]) rfl (nextAt_trie (pc := 0x586) (by decide +kernel)) (by omega) _ rfl fun s33 h33 => ?_
  refine h33.push hc [0x08, 0xd3] (by decide) (nextAt_trie (pc := 0x587) (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x8d3 _ (by decide +kernel) rfl fun s34 h34 => ?_
  refine h34.jump hc (jumpAt_trie (pc := 0x58a) (by decide +kernel)) (by decide +kernel) (by omega) 0x8d3 _ (by decide +kernel) rfl fun s35 h35 => ?_
  refine h35.jumpdest hc (jumpAt_trie (pc := 0x8d3) (by decide +kernel)) (by omega) _ rfl fun s36 h36 => ?_
  refine h36.push hc [0x00] (by decide) (nextAt_trie (pc := 0x8d4) (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x0 _ (by decide +kernel) rfl fun s37 h37 => ?_
  refine h37.dup hc 2 (v := 0x80) rfl (nextAt_trie (pc := 0x8d6) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) _ rfl fun s38 h38 => ?_
  refine h38.mload hc (nextAt_trie (pc := 0x8d7) (by decide +kernel)) (by rw [z0]; exact msa_in hal in80w) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) (L.toU256) (memC_word80 _ _ R.len) _ rfl fun s39 h39 => ?_
  refine h39.push hc [0x08, 0xe5] (by decide) (nextAt_trie (pc := 0x8d8) (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x8e5 _ (by decide +kernel) rfl fun s40 h40 => ?_
  refine h40.dup hc 1 (v := (L.toU256)) rfl (nextAt_trie (pc := 0x8db) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) _ rfl fun s41 h41 => ?_
  refine h41.dup hc 4 (v := (fmpW L)) rfl (nextAt_trie (pc := 0x8dc) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) _ rfl fun s42 h42 => ?_
  refine h42.push hc [0x20] (by decide) (nextAt_trie (pc := 0x8dd) (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x20 _ (by decide +kernel) rfl fun s43 h43 => ?_
  refine h43.dup hc 7 (v := 0x80) rfl (nextAt_trie (pc := 0x8df) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) _ rfl fun s44 h44 => ?_
  refine h44.bin hc (op := .add) rfl (nextAt_trie (pc := 0x8e0) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0xa0 (by decide +kernel) _ rfl fun s45 h45 => ?_
  refine h45.push hc [0x08, 0x25] (by decide) (nextAt_trie (pc := 0x8e1) (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x825 _ (by decide +kernel) rfl fun s46 h46 => ?_
  refine h46.jump hc (jumpAt_trie (pc := 0x8e4) (by decide +kernel)) (by decide +kernel) (by omega) 0x825 _ (by decide +kernel) rfl fun s47 h47 => ?_
  refine h47.jumpdest hc (jumpAt_trie (pc := 0x825) (by decide +kernel)) (by omega) _ rfl fun s48 h48 => ?_
  refine h48.push hc [0x00] (by decide) (nextAt_trie (pc := 0x826) (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x0 _ (by decide +kernel) rfl fun s49 h49 => ?_
  exact k s49 (h49.regas (by omega) (by omega))

/-- The zero word after the packed request, and the `CALL`'s operands up to `GAS` (pc `0x840` to
`0x597`, `84` gas and the memory's extension by one word). -/
theorem toCallOps {s : Frame.State} {G c : Nat} (R : DoCallReq ctx L) (hn : 2 ≤ rounds L)
    (h0 : Sh W s [(32 * rounds L).toU256, 0xa0, fmpW L, L.toU256, 0x8e5, L.toU256, 0x0, fmpW L, 0x80, 0x58b,
      0x0, tgtW ctx, 0x0, 0x0, 0x60, 0x0, 0x80, tgtW ctx, 0x4d1, 0x60, 0x80, tgtW ctx, 0x2ff, roleW, 0x60,
      0x80, tgtW ctx, 0x181, 0x3aada4d2] (memD0 ctx.calldata L ctx.caller) G c)
    (hg : c + 84 + (calculateMemoryGasCost (0xc0 + 64 * rounds L) -
      calculateMemoryGasCost (0xa0 + 64 * rounds L)) ≤ G)
    (k : ∀ s', Sh W s' [tgtW ctx, 0x0, fmpW L, L.toU256, fmpW L, 0x0, endW L, 0x0, tgtW ctx, 0x0, 0x0, 0x60, 0x0, 0x80, tgtW ctx, 0x4d1, 0x60, 0x80, tgtW ctx, 0x2ff, roleW, 0x60,
      0x80, tgtW ctx, 0x181, 0x3aada4d2] (memD ctx.calldata L ctx.caller) G
      (c + 84 + (calculateMemoryGasCost (0xc0 + 64 * rounds L) -
        calculateMemoryGasCost (0xa0 + 64 * rounds L))) → Reach ⟨0x597, ctx, s'⟩ P) :
    Reach ⟨0x840, ctx, s⟩ P := by
  have hc := R.code
  have hop := forks_opcodes _ R.fork
  have z0 := memD0_size ctx.calldata ctx.caller R.len hn
  refine h0.jumpdest hc (jumpAt_trie (pc := 0x840) (by decide +kernel)) (by omega) _ rfl fun s1 h1 => ?_
  refine h1.pop hc (nextAt_trie (pc := 0x841) (by decide +kernel)) (by omega) _ rfl fun s2 h2 => ?_
  refine h2.pop hc (nextAt_trie (pc := 0x842) (by decide +kernel)) (by omega) _ rfl fun s3 h3 => ?_
  refine h3.push hc [0x00] (by decide) (nextAt_trie (pc := 0x843) (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x0 _ (by decide +kernel) rfl fun s4 h4 => ?_
  refine h4.swap hc 1 (S' := [(L.toU256), (fmpW L), 0x0, 0x8e5, (L.toU256), 0x0, (fmpW L), 0x80, 0x58b, 0x0, (tgtW ctx), 0x0, 0x0, 0x60, 0x0, 0x80, (tgtW ctx), 0x4d1, 0x60, 0x80, (tgtW ctx), 0x2ff, (roleW), 0x60, 0x80, (tgtW ctx), 0x181, 0x3aada4d2]) rfl (nextAt_trie (pc := 0x845) (by decide +kernel)) (by omega) _ rfl fun s5 h5 => ?_
  refine h5.bin hc (op := .add) rfl (nextAt_trie (pc := 0x846) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) (endW L) addFL _ rfl fun s6 h6 => ?_
  refine h6.mstore hc (nextAt_trie (pc := 0x847) (by decide +kernel)) (k := 3 + (calculateMemoryGasCost (0xc0 + 64 * rounds L) - calculateMemoryGasCost (0xa0 + 64 * rounds L))) (mstoreD_cost _ _ R.len hn) (by omega) _ rfl fun s7 h7 => ?_
  refine h7.jump hc (jumpAt_trie (pc := 0x848) (by decide +kernel)) (by decide +kernel) (by omega) 0x8e5 _ (by decide +kernel) rfl fun s8 h8 => ?_
  refine h8.jumpdest hc (jumpAt_trie (pc := 0x8e5) (by decide +kernel)) (by omega) _ rfl fun s9 h9 => ?_
  refine h9.swap hc 1 (S' := [(fmpW L), 0x0, (L.toU256), 0x80, 0x58b, 0x0, (tgtW ctx), 0x0, 0x0, 0x60, 0x0, 0x80, (tgtW ctx), 0x4d1, 0x60, 0x80, (tgtW ctx), 0x2ff, (roleW), 0x60, 0x80, (tgtW ctx), 0x181, 0x3aada4d2]) rfl (nextAt_trie (pc := 0x8e6) (by decide +kernel)) (by omega) _ rfl fun s10 h10 => ?_
  refine h10.swap hc 0 (S' := [0x0, (fmpW L), (L.toU256), 0x80, 0x58b, 0x0, (tgtW ctx), 0x0, 0x0, 0x60, 0x0, 0x80, (tgtW ctx), 0x4d1, 0x60, 0x80, (tgtW ctx), 0x2ff, (roleW), 0x60, 0x80, (tgtW ctx), 0x181, 0x3aada4d2]) rfl (nextAt_trie (pc := 0x8e7) (by decide +kernel)) (by omega) _ rfl fun s11 h11 => ?_
  refine h11.swap hc 1 (S' := [(L.toU256), (fmpW L), 0x0, 0x80, 0x58b, 0x0, (tgtW ctx), 0x0, 0x0, 0x60, 0x0, 0x80, (tgtW ctx), 0x4d1, 0x60, 0x80, (tgtW ctx), 0x2ff, (roleW), 0x60, 0x80, (tgtW ctx), 0x181, 0x3aada4d2]) rfl (nextAt_trie (pc := 0x8e8) (by decide +kernel)) (by omega) _ rfl fun s12 h12 => ?_
  refine h12.bin hc (op := .add) rfl (nextAt_trie (pc := 0x8e9) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) (endW L) addFL _ rfl fun s13 h13 => ?_
  refine h13.swap hc 2 (S' := [0x58b, 0x0, 0x80, (endW L), 0x0, (tgtW ctx), 0x0, 0x0, 0x60, 0x0, 0x80, (tgtW ctx), 0x4d1, 0x60, 0x80, (tgtW ctx), 0x2ff, (roleW), 0x60, 0x80, (tgtW ctx), 0x181, 0x3aada4d2]) rfl (nextAt_trie (pc := 0x8ea) (by decide +kernel)) (by omega) _ rfl fun s14 h14 => ?_
  refine h14.swap hc 1 (S' := [0x80, 0x0, 0x58b, (endW L), 0x0, (tgtW ctx), 0x0, 0x0, 0x60, 0x0, 0x80, (tgtW ctx), 0x4d1, 0x60, 0x80, (tgtW ctx), 0x2ff, (roleW), 0x60, 0x80, (tgtW ctx), 0x181, 0x3aada4d2]) rfl (nextAt_trie (pc := 0x8eb) (by decide +kernel)) (by omega) _ rfl fun s15 h15 => ?_
  refine h15.pop hc (nextAt_trie (pc := 0x8ec) (by decide +kernel)) (by omega) _ rfl fun s16 h16 => ?_
  refine h16.pop hc (nextAt_trie (pc := 0x8ed) (by decide +kernel)) (by omega) _ rfl fun s17 h17 => ?_
  refine h17.jump hc (jumpAt_trie (pc := 0x8ee) (by decide +kernel)) (by decide +kernel) (by omega) 0x58b _ (by decide +kernel) rfl fun s18 h18 => ?_
  refine h18.jumpdest hc (jumpAt_trie (pc := 0x58b) (by decide +kernel)) (by omega) _ rfl fun s19 h19 => ?_
  refine h19.push hc [0x00] (by decide) (nextAt_trie (pc := 0x58c) (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x0 _ (by decide +kernel) rfl fun s20 h20 => ?_
  refine h20.push hc [0x40] (by decide) (nextAt_trie (pc := 0x58e) (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x40 _ (by decide +kernel) rfl fun s21 h21 => ?_
  refine h21.mload hc (nextAt_trie (pc := 0x590) (by decide +kernel)) (msa_in_eq (memD_size _ _ R.len hn) halD in40D) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) (fmpW L) (memD_word40 _ _ R.len) _ rfl fun s22 h22 => ?_
  refine h22.dup hc 0 (v := (fmpW L)) rfl (nextAt_trie (pc := 0x591) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) _ rfl fun s23 h23 => ?_
  refine h23.dup hc 3 (v := (endW L)) rfl (nextAt_trie (pc := 0x592) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) _ rfl fun s24 h24 => ?_
  refine h24.bin hc (op := .sub) rfl (nextAt_trie (pc := 0x593) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) (L.toU256) (subFL R.len) _ rfl fun s25 h25 => ?_
  refine h25.dup hc 1 (v := (fmpW L)) rfl (nextAt_trie (pc := 0x594) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) _ rfl fun s26 h26 => ?_
  refine h26.dup hc 5 (v := 0x0) rfl (nextAt_trie (pc := 0x595) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) _ rfl fun s27 h27 => ?_
  refine h27.dup hc 7 (v := (tgtW ctx)) rfl (nextAt_trie (pc := 0x596) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) _ rfl fun s28 h28 => ?_
  exact k s28 (h28.regas (by omega) (by omega))

/-! ### The request at the `CALL` -/

theorem read_take (m : Memory) (i a b : Nat) : (m.read i (a + b)).1.take a = (m.read i a).1 := by
  rw [Memory.read_append, List.take_left' (Memory.read_length _ _ _)]

theorem read_take' (m : Memory) (i : Nat) {a n : Nat} (h : a ≤ n) :
    (m.read i n).1.take a = (m.read i a).1 := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le h
  exact read_take m i a b

/-- **The `CALL`'s input window is the request**: the `L` bytes at the free-memory pointer of
`memD` are the call data's `L` bytes from `0x64`. -/
theorem memD_input (cd : Bytes) (a : Address) (hL : L < 2 ^ 32) :
    Array.sliceD (memD cd L a).data (fmpW L).toNat L.toU256.toNat 0 =
      cd.sliceD (U256.toNat 0x64) L.toU256.toNat 0 := by
  have hLn : L.toU256.toNat = L := toNat_lit (by omega)
  have h32 : L ≤ 32 * rounds L := by unfold rounds; omega
  rw [← read_fst, fmp_toNat hL, hLn, memD]
  -- the zero word after the request
  rw [Memory.read_eq_of_agreeOn (m₂ := memD0 cd L a) (Memory.agreeOn_write_of_disjoint _ _ _ _ _
    (Or.inr (by rw [endW_toNat hL])))]
  -- the packing copied the decoded request
  have e := copyMem_read (memC cd L a) 0xa0 (0xa0 + 32 * rounds L) (rounds L)
  have e2 := congrArg (List.take L) e
  rw [read_take' _ _ h32, read_take' _ _ h32] at e2
  change ((memD0 cd L a).read _ L).1 = _ at e2
  rw [e2, Memory.read_eq_of_agreeOn ((memC_agree cd a (0xa0 + L)).mono (by omega) (by omega)), memB,
    Memory.read_eq_of_agreeOn (m₂ := memB3 cd L) (Memory.agreeOn_write_of_disjoint _ _ _ _ _
      (Or.inr (by rw [toNat_lit (by omega)]))), memB3]
  have e3 := Memory.read_write_exact (memB2 L) (U256.toNat 0xa0)
    (cd.sliceD (U256.toNat 0x64) L.toU256.toNat 0)
  rw [sliceD_length, hLn, show U256.toNat 0xa0 = 0xa0 by decide] at e3
  rw [show U256.toNat 0xa0 = 0xa0 by decide, hLn, e3]

/-! ### From pc `0` to the `CALL` -/

/-- **The gas `doCall` spends before its `CALL`**, the `SLOAD` of the role priced cold: `3485`
fixed, `70` a request word (`3` for `CALLDATACOPY`, `67` for the packing loop), and the memory's
growth from `0xa0` bytes to `0xc0 + 64 rounds L` (the decoded request, the packed copy and a word
after it). -/
def preCall (L : Nat) : Nat :=
  3485 + 70 * rounds L + (calculateMemoryGasCost (0xc0 + 64 * rounds L) - calculateMemoryGasCost 0xa0)

/-- The `CALL`'s operands and the stack under them. -/
def callStack (ctx : CallContext) (L : Nat) : List U256 :=
  [endW L, 0x0, tgtW ctx, 0x0, 0x0, 0x60, 0x0, 0x80, tgtW ctx, 0x4d1, 0x60, 0x80, tgtW ctx, 0x2ff,
    roleW, 0x60, 0x80, tgtW ctx, 0x181, 0x3aada4d2]

/-- **To the `CALL`** (pc `0` to `0x598`): a `doCall(target, data)` frame (`DoCallReq`) whose
caller holds `CONTROLLER` (`roleBits`) and whose request is longer than one word reaches the
`CALL` with `GAS` on top, the target, no value, the input window `(fmpW L, L)` and an empty output
window, over `memD`, having spent `preCall L` (the start figure `G'` absorbs a warm `SLOAD`), the
world unchanged. -/
theorem toCall {s : Frame.State} {G : Nat} (R : DoCallReq ctx L) (hn : 2 ≤ rounds L)
    (hrole : roleBits W ctx ≠ 0) (h0 : Sh W s [] Memory.empty G 0) (hg : preCall L ≤ G)
    (k : ∀ s' G', G ≤ G' → G' ≤ G + 2000 →
      Sh W s' ((G' - preCall L).toU256 :: tgtW ctx :: 0 :: fmpW L :: L.toU256 :: fmpW L :: 0 ::
        callStack ctx L) (memD ctx.calldata L ctx.caller) G' (preCall L) →
      Reach ⟨0x598, ctx, s'⟩ P) :
    Reach ⟨0, ctx, s⟩ P := by
  have hc := R.code
  have m1 : calculateMemoryGasCost 0xa0 ≤ calculateMemoryGasCost (0xc0 + 32 * rounds L) :=
    calculateMemoryGasCost_mono (by omega)
  have m2 : calculateMemoryGasCost (0xc0 + 32 * rounds L) ≤
      calculateMemoryGasCost (0xa0 + 64 * rounds L) := calculateMemoryGasCost_mono (by omega)
  have m3 : calculateMemoryGasCost (0xa0 + 64 * rounds L) ≤
      calculateMemoryGasCost (0xc0 + 64 * rounds L) := calculateMemoryGasCost_mono (by omega)
  have hC := memC_size ctx.calldata ctx.caller R.len
  have hD0 : (copyMem (memC ctx.calldata L ctx.caller) 0xa0 (0xa0 + 32 * rounds L)
      (rounds L)).size = 0xa0 + 64 * rounds L := memD0_size ctx.calldata ctx.caller R.len hn
  have hr := rounds_le R.len
  have hl := R.len
  have hp : preCall L = 3485 + 70 * rounds L + (calculateMemoryGasCost (0xc0 + 64 * rounds L) -
    calculateMemoryGasCost 0xa0) := rfl
  refine toDecode R h0 (by omega) fun s1 h1 => decode R h1 (by omega) fun s2 h2 =>
    roleCheck R hrole h2 (by omega) fun s3 G' hG1 hG2 h3 => toPack R h3 (by omega) fun s4 h4 => ?_
  refine copy_loop hc (memC ctx.calldata L ctx.caller) 0xa0 (0xa0 + 32 * rounds L) L (by omega)
    (by rw [hC]; omega) (by rw [hC]; exact hal) (by omega)
    (by simp only [List.length_cons, List.length_nil]; omega) (by omega) h4 (by rw [hD0, hC]; omega)
    fun s5 h5 => ?_
  rw [hD0, hC] at h5
  refine toCallOps R hn h5 (by omega) fun s6 h6 => ?_
  have h6' := h6.regas (G' := G') (c' := preCall L - 2) (by omega) (by omega)
  exact h6'.gasop hc (nextAt_trie (pc := 0x597) (by decide +kernel)) (by omega)
    (by simp only [List.length_cons, List.length_nil]; omega) _ (by omega)
    fun s7 h7 => k s7 G' hG1 hG2 h7

end Blanc.Lift.AlmProxy.Walk
