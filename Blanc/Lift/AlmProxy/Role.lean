import Blanc.Lift.AlmProxy.Decode
import Blanc.Chain.AddrWords

/-!
# `ALMProxy.doCall`: the `CONTROLLER` role check

From the body of `doCall` at pc `0x2d2` to `functionCall(target, data)` at pc `0x4c3`: the role
constant read by `CODECOPY` from code offset `0x8f0` (`roleW`, `keccak256("CONTROLLER")`), the
caller passed to `hasRole`, the two `KECCAK256`s of OpenZeppelin's `AccessControl` mapping
(`roleKey`), the `SLOAD` of the role word (`roleWord`, priced cold), its low byte (`roleBits`),
and the branch it takes when the byte is not zero; then the target masked to an address.

* `roleCheck`: `98 + 2280 + 77` gas, the memory below `0x40` rewritten (`memC`), and the world
  unchanged.
-/

namespace Blanc.Lift

open Jaune

variable {code : ByteArray} {ctx : CallContext} {P : Frame.Running → Prop} {W : World}

/-! ### Memory accesses inside word-aligned memory -/

theorem msa_in {sz i n : Nat} (hal : 32 ∣ sz) (h : i + n ≤ sz) :
    memorySizeAfterAccess sz i n = sz := by
  by_cases hn : n = 0
  · subst hn
    unfold memorySizeAfterAccess
    rw [ite_eq_left rfl]
  · rw [AlmProxy.Walk.msa_val _ _ _ hn, Nat.max_def]
    obtain ⟨a, rfl⟩ := hal
    split <;> omega

/-- `MSTORE` inside word-aligned memory of size `n`: three gas, and the size stays `n`. -/
theorem Sh.mstoreIn {pc : Nat} {s : Frame.State} {i y : U256} {S : List U256} {m : Memory}
    {G c n : Nat} (h : Sh W s (i :: y :: S) m G c) (hc : ctx.code = code)
    (hdec : nextAt code pc (.plain .mstore) = true) (hsz : m.size = n) (hal : 32 ∣ n)
    (hi : i.toNat + 32 ≤ n) (hg : c + 3 ≤ G) (c' : Nat) (hc' : c + 3 = c')
    (kont : ∀ s', Sh W s' S (m.write i.toNat y.toBytes) G c' →
      (m.write i.toNat y.toBytes).size = n → Reach ⟨pc + 1, ctx, s'⟩ P) :
    Reach ⟨pc, ctx, s⟩ P :=
  h.mstore hc hdec (k := 3) (by
      simp only [memorySizeAfterAccesses]
      rw [hsz, msa_in hal hi, Nat.sub_self]
      rfl) hg c' hc'
    fun s' h' => kont s' h' (size_write_of_inside hsz hal _ _ (by
      rw [U256.length_toBytes]
      exact msa_in hal hi))

/-- `CODECOPY` of one word inside word-aligned memory of size `n`: six gas, and the size stays
`n`. -/
theorem Sh.codecopyIn {pc : Nat} {s : Frame.State} {d o : U256} {S : List U256} {m : Memory}
    {G c n : Nat} (h : Sh W s (d :: o :: 0x20 :: S) m G c) (hc : ctx.code = code)
    (hdec : nextAt code pc (.plain .codecopy) = true) (hsz : m.size = n) (hal : 32 ∣ n)
    (hd : d.toNat + 32 ≤ n) (hg : c + 6 ≤ G) (c' : Nat) (hc' : c + 6 = c')
    (kont : ∀ s', Sh W s' S (m.write d.toNat (code.sliceD o.toNat (U256.toNat 0x20)
        (HaltOp.toUInt8 .stop))) G c' →
      (m.write d.toNat (code.sliceD o.toNat (U256.toNat 0x20) (HaltOp.toUInt8 .stop))).size = n →
      Reach ⟨pc + 1, ctx, s'⟩ P) :
    Reach ⟨pc, ctx, s⟩ P :=
  h.codecopy hc hdec (k := 6) (by
      simp only [memorySizeAfterAccesses]
      rw [show (0x20 : U256).toNat = 32 by decide, hsz, msa_in hal hd, Nat.sub_self]
      rfl) hg c' hc'
    fun s' h' => kont s' h' (size_write_of_inside hsz hal _ _ (by
      rw [ByteArray.length_sliceD, show (0x20 : U256).toNat = 32 by decide]
      exact msa_in hal hd))

/-- The hash of two words written at `0` and `0x20`. -/
theorem kecc_two (m : Memory) (a b : U256) :
    keccakBytes (Array.sliceD ((m.write (U256.toNat 0x0) a.toBytes).write (U256.toNat 0x20)
      b.toBytes).data (U256.toNat 0x0) (U256.toNat 0x40) 0) = keccakTwoWords a b := by
  rw [show U256.toNat 0x40 = 32 + 32 by decide, show U256.toNat 0x0 = 0 by decide]
  refine twoWords_window _ 0 a b ?_ ?_
  · rw [wordAt_mstore_ne _ _ _ _ (by decide), wordAt_mstore]
  · rw [show U256.toNat 0x20 = 0 + 32 by decide, wordAt_mstore]

end Blanc.Lift

namespace Blanc.Lift.AlmProxy.Walk

open Jaune Blanc.Lift

variable {ctx : CallContext} {P : Frame.Running → Prop} {W : World} {L : Nat}

/-! ### The role -/

/-- `keccak256("CONTROLLER")`, the constant at code offset `0x8f0`. -/
def roleW : U256 := 0x70546d1c92f8c2132ae23a23f5177aa8526356051c7510df99f50e012d221529

/-- The storage key of `hasRole(CONTROLLER, a)`: `_roles[CONTROLLER].hasRole[a]` in
`AccessControl`'s layout, the roles mapping at slot `0`. -/
def roleKey (a : Address) : U256 := keccakTwoWords a.toU256 (keccakTwoWords roleW 0)

/-- The caller's role word in the frame's account. -/
def roleWord (W : World) (ctx : CallContext) : U256 :=
  (Jaune.State.get W.state ctx.recipient).storage.get (roleKey ctx.caller)

/-- Its low byte, the `bool` `hasRole` returns. -/
def roleBits (W : World) (ctx : CallContext) : U256 := U256.and 0xff (roleWord W ctx)

theorem read_role (m : Memory) :
    Bytes.toU256 (Array.sliceD (m.write (U256.toNat 0x0) (code.sliceD (U256.toNat 0x8f0)
      (U256.toNat 0x20) (HaltOp.toUInt8 .stop))).data (U256.toNat 0x0) 32 0) = roleW := by
  have e := Memory.read_write_exact m (U256.toNat 0x0)
    (code.sliceD (U256.toNat 0x8f0) (U256.toNat 0x20) (HaltOp.toUInt8 .stop))
  rw [ByteArray.length_sliceD] at e
  rw [← read_fst, show (32 : Nat) = U256.toNat 0x20 from by decide, e]
  decide +kernel

/-! ### The memory -/

theorem hal : 32 ∣ 0xc0 + 32 * rounds L := Nat.dvd_add (by decide) (Nat.dvd_mul_right _ _)

theorem in0 : U256.toNat 0x0 + 32 ≤ 0xc0 + 32 * rounds L := by
  rw [show U256.toNat 0x0 = 0 by decide]
  omega

theorem in20 : U256.toNat 0x20 + 32 ≤ 0xc0 + 32 * rounds L := by
  rw [show U256.toNat 0x20 = 32 by decide]
  omega

theorem in40 : U256.toNat 0x0 + U256.toNat 0x40 ≤ 0xc0 + 32 * rounds L := by
  rw [show U256.toNat 0x0 = 0 by decide, show U256.toNat 0x40 = 64 by decide]
  omega

/-- The decoded memory agrees with the free-memory pointer's alone below `0x40` and on
`[0x60, 0x80)`. -/
theorem memB_agree (cd : Bytes) (hL : L < 2 ^ 32) :
    (memB cd L).AgreeOn 0 64 memA ∧ (memB cd L).AgreeOn 96 128 memA := by
  have h4 : ∀ lo hi, hi ≤ 160 + L → (memB cd L).AgreeOn lo hi (memB3 cd L) := fun lo hi h =>
    Memory.agreeOn_write_of_disjoint _ _ lo hi _ (Or.inr (by rw [toNat_lit (by omega)]; omega))
  have h3 : ∀ lo hi, hi ≤ 160 → (memB3 cd L).AgreeOn lo hi (memB2 L) := fun lo hi h =>
    Memory.agreeOn_write_of_disjoint _ _ lo hi _ (Or.inr (by
      rw [show U256.toNat 0xa0 = 160 by decide]
      omega))
  have h2 : ∀ lo hi, hi ≤ 128 → (memB2 L).AgreeOn lo hi (memB1 L) := fun lo hi h =>
    Memory.agreeOn_write_of_disjoint _ _ lo hi _ (Or.inr (by
      rw [show U256.toNat 0x80 = 128 by decide]
      omega))
  refine ⟨((h4 0 64 (by omega)).trans (h3 0 64 (by omega))).trans
      ((h2 0 64 (by omega)).trans (Memory.agreeOn_write_of_disjoint _ _ 0 64 _ (Or.inr (by
        rw [show U256.toNat 0x40 = 64 by decide])))), ?_⟩
  exact ((h4 96 128 (by omega)).trans (h3 96 128 (by omega))).trans
    ((h2 96 128 (by omega)).trans (Memory.agreeOn_write_of_disjoint _ _ 96 128 _ (Or.inl (by
      rw [U256.length_toBytes, show U256.toNat 0x40 = 64 by decide]))))

theorem memB_word0 (cd : Bytes) (hL : L < 2 ^ 32) :
    Bytes.toU256 (Array.sliceD (memB cd L).data (U256.toNat 0x0) 32 0) = 0 := by
  rw [← read_fst, show U256.toNat 0x0 = 0 by decide,
    Memory.read_eq_of_agreeOn ((memB_agree cd hL).1.mono (Nat.le_refl _) (by omega))]
  decide +kernel

/-- The memory after the role constant is read and the scratch word restored. -/
def memC1 (cd : Bytes) (L : Nat) : Memory :=
  ((memB cd L).write (U256.toNat 0x0) (code.sliceD (U256.toNat 0x8f0) (U256.toNat 0x20)
    (HaltOp.toUInt8 .stop))).write (U256.toNat 0x0) (U256.toBytes 0x0)

/-- **The memory after the role check**: the caller's word and the role's inner hash in the
scratch words `0` and `0x20`. -/
def memC (cd : Bytes) (L : Nat) (a : Address) : Memory :=
  ((((memC1 cd L).write (U256.toNat 0x0) roleW.toBytes).write (U256.toNat 0x20)
    (U256.toBytes 0x0)).write (U256.toNat 0x0) a.toU256.toBytes).write (U256.toNat 0x20)
      (keccakTwoWords roleW 0).toBytes

theorem memC1_size (cd : Bytes) (hL : L < 2 ^ 32) : (memC1 cd L).size = 0xc0 + 32 * rounds L :=
  size_write_of_inside (size_write_of_inside (memB_size cd hL) hal _ _ (by
      rw [ByteArray.length_sliceD, show (0x20 : U256).toNat = 32 by decide]
      exact msa_in hal in0)) hal _ _ (by
    rw [U256.length_toBytes]
    exact msa_in hal in0)

theorem memC_size (cd : Bytes) (a : Address) (hL : L < 2 ^ 32) :
    (memC cd L a).size = 0xc0 + 32 * rounds L := by
  have w0 : ∀ (m : Memory) (y : U256), m.size = 0xc0 + 32 * rounds L →
      (m.write (U256.toNat 0x0) y.toBytes).size = 0xc0 + 32 * rounds L := fun m y hm =>
    size_write_of_inside hm hal _ _ (by rw [U256.length_toBytes]; exact msa_in hal in0)
  have w20 : ∀ (m : Memory) (y : U256), m.size = 0xc0 + 32 * rounds L →
      (m.write (U256.toNat 0x20) y.toBytes).size = 0xc0 + 32 * rounds L := fun m y hm =>
    size_write_of_inside hm hal _ _ (by rw [U256.length_toBytes]; exact msa_in hal in20)
  exact w20 _ _ (w0 _ _ (w20 _ _ (w0 _ _ (memC1_size cd hL))))

/-! ### The walk -/

/-- The role constant read, the scratch word restored, and the caller passed to `hasRole`
(pc `0x2d2` to `0x334`, `98` gas). -/
theorem roleRead {s : Frame.State} {G c : Nat} (R : DoCallReq ctx L)
    (h0 : Sh W s [0x80, tgtW ctx, 0x181, 0x3aada4d2] (memB ctx.calldata L) G c) (hg : c + 98 ≤ G)
    (k : ∀ s', Sh W s' [ctx.caller.toU256, roleW, 0x5f1, ctx.caller.toU256, roleW, 0x3c3, roleW, 0x2ec, roleW, 0x60, 0x80,
      tgtW ctx, 0x181, 0x3aada4d2] (memC1 ctx.calldata L) G (c + 98) → Reach ⟨0x334, ctx, s'⟩ P) :
    Reach ⟨0x2d2, ctx, s⟩ P := by
  have hc := R.code
  have z0 := memB_size ctx.calldata R.len
  refine h0.jumpdest hc (jumpAt_trie (pc := 0x2d2) (by decide +kernel)) (by omega) _ rfl fun s1 h1 => ?_
  refine h1.push hc [0x60] (by decide) (nextAt_trie (pc := 0x2d3) (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x60 _ (by decide +kernel) rfl fun s2 h2 => ?_
  refine h2.push hc [0x00] (by decide) (nextAt_trie (pc := 0x2d5) (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x0 _ (by decide +kernel) rfl fun s3 h3 => ?_
  refine h3.dup hc 0 (v := 0x0) rfl (nextAt_trie (pc := 0x2d7) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) _ rfl fun s4 h4 => ?_
  refine h4.mload hc (nextAt_trie (pc := 0x2d8) (by decide +kernel)) (by rw [z0]; exact msa_in hal in0) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x0 (memB_word0 ctx.calldata R.len) _ rfl fun s5 h5 => ?_
  refine h5.push hc [0x20] (by decide) (nextAt_trie (pc := 0x2d9) (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x20 _ (by decide +kernel) rfl fun s6 h6 => ?_
  refine h6.push hc [0x08, 0xf0] (by decide) (nextAt_trie (pc := 0x2db) (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x8f0 _ (by decide +kernel) rfl fun s7 h7 => ?_
  refine h7.dup hc 3 (v := 0x0) rfl (nextAt_trie (pc := 0x2de) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) _ rfl fun s8 h8 => ?_
  refine h8.codecopyIn hc (nextAt_trie (pc := 0x2df) (by decide +kernel)) z0 hal in0 (by omega) _ rfl fun s9 h9 z9 => ?_
  refine h9.dup hc 1 (v := 0x0) rfl (nextAt_trie (pc := 0x2e0) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) _ rfl fun s10 h10 => ?_
  refine h10.mload hc (nextAt_trie (pc := 0x2e1) (by decide +kernel)) (by rw [z9]; exact msa_in hal in0) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) roleW (read_role _) _ rfl fun s11 h11 => ?_
  refine h11.swap hc 1 (S' := [0x0, 0x0, (roleW), 0x60, 0x80, (tgtW ctx), 0x181, 0x3aada4d2]) rfl (nextAt_trie (pc := 0x2e2) (by decide +kernel)) (by omega) _ rfl fun s12 h12 => ?_
  refine h12.mstoreIn hc (nextAt_trie (pc := 0x2e3) (by decide +kernel)) z9 hal in0 (by omega) _ rfl fun s13 h13 z13 => ?_
  refine h13.push hc [0x02, 0xec] (by decide) (nextAt_trie (pc := 0x2e4) (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x2ec _ (by decide +kernel) rfl fun s14 h14 => ?_
  refine h14.dup hc 1 (v := (roleW)) rfl (nextAt_trie (pc := 0x2e7) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) _ rfl fun s15 h15 => ?_
  refine h15.push hc [0x03, 0xb9] (by decide) (nextAt_trie (pc := 0x2e8) (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x3b9 _ (by decide +kernel) rfl fun s16 h16 => ?_
  refine h16.jump hc (jumpAt_trie (pc := 0x2eb) (by decide +kernel)) (by decide +kernel) (by omega) 0x3b9 _ (by decide +kernel) rfl fun s17 h17 => ?_
  refine h17.jumpdest hc (jumpAt_trie (pc := 0x3b9) (by decide +kernel)) (by omega) _ rfl fun s18 h18 => ?_
  refine h18.push hc [0x03, 0xc3] (by decide) (nextAt_trie (pc := 0x3ba) (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x3c3 _ (by decide +kernel) rfl fun s19 h19 => ?_
  refine h19.dup hc 1 (v := (roleW)) rfl (nextAt_trie (pc := 0x3bd) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) _ rfl fun s20 h20 => ?_
  refine h20.caller hc (nextAt_trie (pc := 0x3be) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) _ rfl fun s21 h21 => ?_
  refine h21.push hc [0x05, 0xe7] (by decide) (nextAt_trie (pc := 0x3bf) (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x5e7 _ (by decide +kernel) rfl fun s22 h22 => ?_
  refine h22.jump hc (jumpAt_trie (pc := 0x3c2) (by decide +kernel)) (by decide +kernel) (by omega) 0x5e7 _ (by decide +kernel) rfl fun s23 h23 => ?_
  refine h23.jumpdest hc (jumpAt_trie (pc := 0x5e7) (by decide +kernel)) (by omega) _ rfl fun s24 h24 => ?_
  refine h24.push hc [0x05, 0xf1] (by decide) (nextAt_trie (pc := 0x5e8) (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x5f1 _ (by decide +kernel) rfl fun s25 h25 => ?_
  refine h25.dup hc 2 (v := (roleW)) rfl (nextAt_trie (pc := 0x5eb) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) _ rfl fun s26 h26 => ?_
  refine h26.dup hc 2 (v := (ctx.caller.toU256)) rfl (nextAt_trie (pc := 0x5ec) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) _ rfl fun s27 h27 => ?_
  refine h27.push hc [0x03, 0x34] (by decide) (nextAt_trie (pc := 0x5ed) (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x334 _ (by decide +kernel) rfl fun s28 h28 => ?_
  refine h28.jump hc (jumpAt_trie (pc := 0x5f0) (by decide +kernel)) (by decide +kernel) (by omega) 0x334 _ (by decide +kernel) rfl fun s29 h29 => ?_
  exact k s29 (h29.regas (by omega) (by omega))

/-- `hasRole(CONTROLLER, caller)`: the two hashes and the role word read (pc `0x334` to `0x5f1`,
`2280` gas with the `SLOAD` priced cold; the continuation's start figure absorbs a warm read). -/
theorem roleRead2 {s : Frame.State} {G c : Nat} (R : DoCallReq ctx L)
    (h0 : Sh W s [ctx.caller.toU256, roleW, 0x5f1, ctx.caller.toU256, roleW, 0x3c3, roleW, 0x2ec, roleW, 0x60, 0x80,
      tgtW ctx, 0x181, 0x3aada4d2] (memC1 ctx.calldata L) G c) (hg : c + 2280 ≤ G)
    (k : ∀ s' G', G ≤ G' → G' ≤ G + 2000 →
      Sh W s' [roleBits W ctx, ctx.caller.toU256, roleW, 0x3c3, roleW, 0x2ec, roleW, 0x60, 0x80, tgtW ctx,
      0x181, 0x3aada4d2] (memC ctx.calldata L ctx.caller) G' (c + 2280) → Reach ⟨0x5f1, ctx, s'⟩ P) :
    Reach ⟨0x334, ctx, s⟩ P := by
  have hc := R.code
  have hop := forks_opcodes _ R.fork
  have z0 := memC1_size ctx.calldata R.len
  refine h0.jumpdest hc (jumpAt_trie (pc := 0x334) (by decide +kernel)) (by omega) _ rfl fun s1 h1 => ?_
  refine h1.push hc [0x00] (by decide) (nextAt_trie (pc := 0x335) (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x0 _ (by decide +kernel) rfl fun s2 h2 => ?_
  refine h2.swap hc 1 (S' := [(roleW), (ctx.caller.toU256), 0x0, 0x5f1, (ctx.caller.toU256), (roleW), 0x3c3, (roleW), 0x2ec, (roleW), 0x60, 0x80, (tgtW ctx), 0x181, 0x3aada4d2]) rfl (nextAt_trie (pc := 0x337) (by decide +kernel)) (by omega) _ rfl fun s3 h3 => ?_
  refine h3.dup hc 2 (v := 0x0) rfl (nextAt_trie (pc := 0x338) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) _ rfl fun s4 h4 => ?_
  refine h4.mstoreIn hc (nextAt_trie (pc := 0x339) (by decide +kernel)) z0 hal in0 (by omega) _ rfl fun s5 h5 z5 => ?_
  refine h5.push hc [0x20] (by decide) (nextAt_trie (pc := 0x33a) (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x20 _ (by decide +kernel) rfl fun s6 h6 => ?_
  refine h6.dup hc 2 (v := 0x0) rfl (nextAt_trie (pc := 0x33c) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) _ rfl fun s7 h7 => ?_
  refine h7.dup hc 1 (v := 0x20) rfl (nextAt_trie (pc := 0x33d) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) _ rfl fun s8 h8 => ?_
  refine h8.mstoreIn hc (nextAt_trie (pc := 0x33e) (by decide +kernel)) z5 hal in20 (by omega) _ rfl fun s9 h9 z9 => ?_
  refine h9.push hc [0x40] (by decide) (nextAt_trie (pc := 0x33f) (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x40 _ (by decide +kernel) rfl fun s10 h10 => ?_
  refine h10.dup hc 0 (v := 0x40) rfl (nextAt_trie (pc := 0x341) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) _ rfl fun s11 h11 => ?_
  refine h11.dup hc 4 (v := 0x0) rfl (nextAt_trie (pc := 0x342) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) _ rfl fun s12 h12 => ?_
  refine h12.keccak hc (nextAt_trie (pc := 0x343) (by decide +kernel)) (by rw [z9]; exact msa_in hal in40) (k := 42) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) (keccakTwoWords roleW 0) (kecc_two _ _ _) _ rfl fun s13 h13 => ?_
  refine h13.push hc [0x01] (by decide) (nextAt_trie (pc := 0x344) (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x1 _ (by decide +kernel) rfl fun s14 h14 => ?_
  refine h14.push hc [0x01] (by decide) (nextAt_trie (pc := 0x346) (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x1 _ (by decide +kernel) rfl fun s15 h15 => ?_
  refine h15.push hc [0xa0] (by decide) (nextAt_trie (pc := 0x348) (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0xa0 _ (by decide +kernel) rfl fun s16 h16 => ?_
  refine h16.shl hc (nextAt_trie (pc := 0x34a) (by decide +kernel)) hop.2 (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x10000000000000000000000000000000000000000 (by decide +kernel) _ rfl fun s17 h17 => ?_
  refine h17.bin hc (op := .sub) rfl (nextAt_trie (pc := 0x34b) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0xffffffffffffffffffffffffffffffffffffffff (by decide +kernel) _ rfl fun s18 h18 => ?_
  refine h18.swap hc 3 (S' := [(ctx.caller.toU256), (keccakTwoWords roleW 0), 0x40, 0x20, 0xffffffffffffffffffffffffffffffffffffffff, 0x0, 0x5f1, (ctx.caller.toU256), (roleW), 0x3c3, (roleW), 0x2ec, (roleW), 0x60, 0x80, (tgtW ctx), 0x181, 0x3aada4d2]) rfl (nextAt_trie (pc := 0x34c) (by decide +kernel)) (by omega) _ rfl fun s19 h19 => ?_
  refine h19.swap hc 0 (S' := [(keccakTwoWords roleW 0), (ctx.caller.toU256), 0x40, 0x20, 0xffffffffffffffffffffffffffffffffffffffff, 0x0, 0x5f1, (ctx.caller.toU256), (roleW), 0x3c3, (roleW), 0x2ec, (roleW), 0x60, 0x80, (tgtW ctx), 0x181, 0x3aada4d2]) rfl (nextAt_trie (pc := 0x34d) (by decide +kernel)) (by omega) _ rfl fun s20 h20 => ?_
  refine h20.swap hc 3 (S' := [0xffffffffffffffffffffffffffffffffffffffff, (ctx.caller.toU256), 0x40, 0x20, (keccakTwoWords roleW 0), 0x0, 0x5f1, (ctx.caller.toU256), (roleW), 0x3c3, (roleW), 0x2ec, (roleW), 0x60, 0x80, (tgtW ctx), 0x181, 0x3aada4d2]) rfl (nextAt_trie (pc := 0x34e) (by decide +kernel)) (by omega) _ rfl fun s21 h21 => ?_
  refine h21.bin hc (op := .and) rfl (nextAt_trie (pc := 0x34f) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) (ctx.caller.toU256) (and_mask160_small' (Blanc.Chain.Address.toU256_toNat_lt _)) _ rfl fun s22 h22 => ?_
  refine h22.dup hc 4 (v := 0x0) rfl (nextAt_trie (pc := 0x350) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) _ rfl fun s23 h23 => ?_
  refine h23.mstoreIn hc (nextAt_trie (pc := 0x351) (by decide +kernel)) z9 hal in0 (by omega) _ rfl fun s24 h24 z24 => ?_
  refine h24.swap hc 1 (S' := [(keccakTwoWords roleW 0), 0x20, 0x40, 0x0, 0x5f1, (ctx.caller.toU256), (roleW), 0x3c3, (roleW), 0x2ec, (roleW), 0x60, 0x80, (tgtW ctx), 0x181, 0x3aada4d2]) rfl (nextAt_trie (pc := 0x352) (by decide +kernel)) (by omega) _ rfl fun s25 h25 => ?_
  refine h25.swap hc 0 (S' := [0x20, (keccakTwoWords roleW 0), 0x40, 0x0, 0x5f1, (ctx.caller.toU256), (roleW), 0x3c3, (roleW), 0x2ec, (roleW), 0x60, 0x80, (tgtW ctx), 0x181, 0x3aada4d2]) rfl (nextAt_trie (pc := 0x353) (by decide +kernel)) (by omega) _ rfl fun s26 h26 => ?_
  refine h26.mstoreIn hc (nextAt_trie (pc := 0x354) (by decide +kernel)) z24 hal in20 (by omega) _ rfl fun s27 h27 z27 => ?_
  refine h27.swap hc 0 (S' := [0x0, 0x40, 0x5f1, (ctx.caller.toU256), (roleW), 0x3c3, (roleW), 0x2ec, (roleW), 0x60, 0x80, (tgtW ctx), 0x181, 0x3aada4d2]) rfl (nextAt_trie (pc := 0x355) (by decide +kernel)) (by omega) _ rfl fun s28 h28 => ?_
  refine h28.keccak hc (nextAt_trie (pc := 0x356) (by decide +kernel)) (by rw [z27]; exact msa_in hal in40) (k := 42) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) (roleKey ctx.caller) (kecc_two _ _ _) _ rfl fun s29 h29 => ?_
  refine h29.sload hc (nextAt_trie (pc := 0x357) (by decide +kernel)) R.fork (by omega) (by simp only [List.length_cons, List.length_nil]; omega) _ rfl fun s30 G' hG1 hG2 h30r => ?_
  have h30 := h30r.top_eq (b := roleWord W ctx) rfl
  refine h30.push hc [0xff] (by decide) (nextAt_trie (pc := 0x358) (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0xff _ (by decide +kernel) rfl fun s31 h31 => ?_
  refine h31.bin hc (op := .and) rfl (nextAt_trie (pc := 0x35a) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) (roleBits W ctx) rfl _ rfl fun s32 h32 => ?_
  refine h32.swap hc 0 (S' := [0x5f1, (roleBits W ctx), (ctx.caller.toU256), (roleW), 0x3c3, (roleW), 0x2ec, (roleW), 0x60, 0x80, (tgtW ctx), 0x181, 0x3aada4d2]) rfl (nextAt_trie (pc := 0x35b) (by decide +kernel)) (by omega) _ rfl fun s33 h33 => ?_
  refine h33.jump hc (jumpAt_trie (pc := 0x35c) (by decide +kernel)) (by decide +kernel) (by omega) 0x5f1 _ (by decide +kernel) rfl fun s34 h34 => ?_
  exact k s34 G' hG1 hG2 (h34.regas (by omega) (by omega))

/-- The branch a set role byte takes, and the target masked to an address (pc `0x5f1` to
`0x4c3`, `77` gas). -/
theorem roleAccept {s : Frame.State} {m : Memory} {G c : Nat} (R : DoCallReq ctx L)
    (hrole : roleBits W ctx ≠ 0)
    (h0 : Sh W s [roleBits W ctx, ctx.caller.toU256, roleW, 0x3c3, roleW, 0x2ec, roleW, 0x60, 0x80, tgtW ctx,
      0x181, 0x3aada4d2] m G c) (hg : c + 77 ≤ G)
    (k : ∀ s', Sh W s' [0x80, tgtW ctx, 0x2ff, roleW, 0x60, 0x80, tgtW ctx, 0x181, 0x3aada4d2] m G (c + 77) → Reach ⟨0x4c3, ctx, s'⟩ P) :
    Reach ⟨0x5f1, ctx, s⟩ P := by
  have hc := R.code
  have hop := forks_opcodes _ R.fork
  refine h0.jumpdest hc (jumpAt_trie (pc := 0x5f1) (by decide +kernel)) (by omega) _ rfl fun s1 h1 => ?_
  refine h1.push hc [0x06, 0x20] (by decide) (nextAt_trie (pc := 0x5f2) (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x620 _ (by decide +kernel) rfl fun s2 h2 => ?_
  refine h2.jumpi_taken hc (jumpAt_trie (pc := 0x5f5) (by decide +kernel)) hrole (by decide +kernel) (by omega) 0x620 _ (by decide +kernel) rfl fun s3 h3 => ?_
  refine h3.jumpdest hc (jumpAt_trie (pc := 0x620) (by decide +kernel)) (by omega) _ rfl fun s4 h4 => ?_
  refine h4.pop hc (nextAt_trie (pc := 0x621) (by decide +kernel)) (by omega) _ rfl fun s5 h5 => ?_
  refine h5.pop hc (nextAt_trie (pc := 0x622) (by decide +kernel)) (by omega) _ rfl fun s6 h6 => ?_
  refine h6.jump hc (jumpAt_trie (pc := 0x623) (by decide +kernel)) (by decide +kernel) (by omega) 0x3c3 _ (by decide +kernel) rfl fun s7 h7 => ?_
  refine h7.jumpdest hc (jumpAt_trie (pc := 0x3c3) (by decide +kernel)) (by omega) _ rfl fun s8 h8 => ?_
  refine h8.pop hc (nextAt_trie (pc := 0x3c4) (by decide +kernel)) (by omega) _ rfl fun s9 h9 => ?_
  refine h9.jump hc (jumpAt_trie (pc := 0x3c5) (by decide +kernel)) (by decide +kernel) (by omega) 0x2ec _ (by decide +kernel) rfl fun s10 h10 => ?_
  refine h10.jumpdest hc (jumpAt_trie (pc := 0x2ec) (by decide +kernel)) (by omega) _ rfl fun s11 h11 => ?_
  refine h11.push hc [0x02, 0xff] (by decide) (nextAt_trie (pc := 0x2ed) (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x2ff _ (by decide +kernel) rfl fun s12 h12 => ?_
  refine h12.push hc [0x01] (by decide) (nextAt_trie (pc := 0x2f0) (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x1 _ (by decide +kernel) rfl fun s13 h13 => ?_
  refine h13.push hc [0x01] (by decide) (nextAt_trie (pc := 0x2f2) (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x1 _ (by decide +kernel) rfl fun s14 h14 => ?_
  refine h14.push hc [0xa0] (by decide) (nextAt_trie (pc := 0x2f4) (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0xa0 _ (by decide +kernel) rfl fun s15 h15 => ?_
  refine h15.shl hc (nextAt_trie (pc := 0x2f6) (by decide +kernel)) hop.2 (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x10000000000000000000000000000000000000000 (by decide +kernel) _ rfl fun s16 h16 => ?_
  refine h16.bin hc (op := .sub) rfl (nextAt_trie (pc := 0x2f7) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0xffffffffffffffffffffffffffffffffffffffff (by decide +kernel) _ rfl fun s17 h17 => ?_
  refine h17.dup hc 5 (v := (tgtW ctx)) rfl (nextAt_trie (pc := 0x2f8) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) _ rfl fun s18 h18 => ?_
  refine h18.bin hc (op := .and) rfl (nextAt_trie (pc := 0x2f9) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) (tgtW ctx) (and_mask160_small R.target) _ rfl fun s19 h19 => ?_
  refine h19.dup hc 4 (v := 0x80) rfl (nextAt_trie (pc := 0x2fa) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) _ rfl fun s20 h20 => ?_
  refine h20.push hc [0x04, 0xc3] (by decide) (nextAt_trie (pc := 0x2fb) (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x4c3 _ (by decide +kernel) rfl fun s21 h21 => ?_
  refine h21.jump hc (jumpAt_trie (pc := 0x2fe) (by decide +kernel)) (by decide +kernel) (by omega) 0x4c3 _ (by decide +kernel) rfl fun s22 h22 => ?_
  exact k s22 (h22.regas (by omega) (by omega))

/-- **The role check** (pc `0x2d2` to `0x4c3`, `2455` gas): a caller whose role byte is set passes
`onlyRole(CONTROLLER)`, with the world unchanged. -/
theorem roleCheck {s : Frame.State} {G c : Nat} (R : DoCallReq ctx L)
    (hrole : roleBits W ctx ≠ 0)
    (h0 : Sh W s [0x80, tgtW ctx, 0x181, 0x3aada4d2] (memB ctx.calldata L) G c) (hg : c + 2455 ≤ G)
    (k : ∀ s' G', G ≤ G' → G' ≤ G + 2000 →
      Sh W s' [0x80, tgtW ctx, 0x2ff, roleW, 0x60, 0x80, tgtW ctx, 0x181, 0x3aada4d2] (memC ctx.calldata L ctx.caller) G' (c + 2455) → Reach ⟨0x4c3, ctx, s'⟩ P) :
    Reach ⟨0x2d2, ctx, s⟩ P :=
  roleRead R h0 (by omega) fun _ h1 => roleRead2 R h1 (by omega) fun _ G' hG1 hG2 h2 =>
    roleAccept R hrole h2 (by omega) fun s3 h3 => k s3 G' hG1 hG2 (h3.regas (by omega) (by omega))

end Blanc.Lift.AlmProxy.Walk
