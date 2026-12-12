import Blanc.Lift.GasWalkCopy
import Blanc.Lift.AlmProxy.CheckTrie
import Jaune.WordFacts

/-!
# `ALMProxy`'s word-copy loop, for any length

Solidity 0.8.21 (no `MCOPY`) copies memory to memory with one loop, at pc `0x825` of `ALMProxy`'s
runtime (`copy_memory_to_memory_with_cleanup`): `i := 0`, and while `i < len`,
`mstore(dst + i, mload(src + i))`, `i += 32`. `doCall` runs it twice, to pack the request into the
call's input (`abi.encodePacked(data)`, a request of any length) and to encode the empty reply
(length `0`).

* `copyMem M src dst k`: the memory after `k` rounds, each writing the word read at
  `src + 32 j` of the memory `M` the loop started from at `dst + 32 j`.
* `copyMem_read`: the `32 k` bytes from `dst` after `k` rounds are the `32 k` bytes of `M` from
  `src`.
* `copy_loop`: from the loop's head (pc `0x828`) with `i = 32 k`, after `k` rounds, to its exit
  (pc `0x840`) after all `⌈len / 32⌉` rounds, `67` gas a round and `26` for the exit test, plus
  the memory the rounds add, priced as one extension from where the walk entered the loop to where
  it leaves. One lemma for every length; nothing is unrolled.
-/

namespace Blanc.Lift.AlmProxy.Walk

open Jaune Blanc.Lift

theorem nextAt_trie {pc : Nat} {n : NextOp}
    (h : nextAtD (getOpT 12 codeTrie.bytes) pc n = true) : nextAt code pc n = true :=
  nextAt_of_agree (getOpT_eq codeTrie) h

theorem jumpAt_trie {pc : Nat} {j : JumpOp}
    (h : jumpAtD (getOpT 12 codeTrie.bytes) pc j = true) : jumpAt code pc j = true :=
  jumpAt_of_agree (getOpT_eq codeTrie) h

/-! ### Memory sizes -/

/-- A 32-byte access inside word-aligned memory leaves its size as it was. -/
theorem msa32_inside {sz i : Nat} (hal : 32 ∣ sz) (h : i + 32 ≤ sz) :
    memorySizeAfterAccess sz i 32 = sz := by
  obtain ⟨a, rfl⟩ := hal
  unfold memorySizeAfterAccess ceilDiv
  simp only [OfNat.ofNat_ne_zero, ↓reduceIte, Nat.max_def]
  split <;> split <;> split <;> omega

/-- The size after a 32-byte access is word-aligned. -/
theorem msa32_dvd (sz i : Nat) : 32 ∣ memorySizeAfterAccess sz i 32 := by
  unfold memorySizeAfterAccess
  simp only [OfNat.ofNat_ne_zero, ↓reduceIte]
  exact Nat.dvd_mul_right 32 _

/-! ### The memory after `k` rounds -/

/-- The memory after `k` rounds of the loop started on `M`. -/
def copyMem (M : Memory) (src dst : Nat) : Nat → Memory
  | 0 => M
  | k + 1 => (copyMem M src dst k).write (dst + 32 * k) (M.read (src + 32 * k) 32).1

theorem copyMem_size (M : Memory) (src dst : Nat) (hal : 32 ∣ M.size) :
    ∀ k, 32 ∣ (copyMem M src dst k).size ∧ M.size ≤ (copyMem M src dst k).size
  | 0 => ⟨hal, Nat.le_refl _⟩
  | k + 1 => by
    obtain ⟨ha, hge⟩ := copyMem_size M src dst hal k
    have hsz := MemoryEffect.write_size ha (dst + 32 * k) (M.read (src + 32 * k) 32).1
    rw [Memory.read_length] at hsz
    change 32 ∣ ((copyMem M src dst k).write _ _).size ∧ M.size ≤ ((copyMem M src dst k).write _ _).size
    rw [hsz]
    exact ⟨msa32_dvd _ _, hge.trans (memorySizeAfterAccess_ge _ _ _)⟩

theorem copyMem_size_succ (M : Memory) (src dst : Nat) (hal : 32 ∣ M.size) (k : Nat) :
    (copyMem M src dst (k + 1)).size =
      memorySizeAfterAccess (copyMem M src dst k).size (dst + 32 * k) 32 := by
  have hsz := MemoryEffect.write_size (copyMem_size M src dst hal k).1 (dst + 32 * k)
    (M.read (src + 32 * k) 32).1
  rw [Memory.read_length] at hsz
  exact hsz

theorem copyMem_size_mono (M : Memory) (src dst : Nat) (hal : 32 ∣ M.size) (k : Nat) :
    ∀ j, (copyMem M src dst k).size ≤ (copyMem M src dst (k + j)).size
  | 0 => Nat.le_refl _
  | j + 1 => by
    refine (copyMem_size_mono M src dst hal k j).trans ?_
    rw [show k + (j + 1) = (k + j) + 1 by omega, copyMem_size_succ M src dst hal]
    exact memorySizeAfterAccess_ge _ _ _

/-- The rounds write at or after `dst`. -/
theorem copyMem_agree_below (M : Memory) (src dst : Nat) :
    ∀ k, (copyMem M src dst k).AgreeOn 0 dst M
  | 0 => fun _ _ _ => rfl
  | k + 1 => (Memory.agreeOn_write_of_disjoint _ _ 0 dst _ (Or.inr (by omega))).trans
      (copyMem_agree_below M src dst k)

/-- The rounds after the `k`-th leave `[dst, dst + 32 k)` as the `k`-th left it. -/
theorem copyMem_agree_done (M : Memory) (src dst k : Nat) :
    ∀ j, (copyMem M src dst (k + j)).AgreeOn dst (dst + 32 * k) (copyMem M src dst k)
  | 0 => fun _ _ _ => rfl
  | j + 1 => by
    rw [show k + (j + 1) = (k + j) + 1 by omega]
    exact (Memory.agreeOn_write_of_disjoint _ _ dst (dst + 32 * k) _ (Or.inr (by omega))).trans
      (copyMem_agree_done M src dst k j)

/-- **What the rounds copied**: the `32 k` bytes from `dst` after `k` rounds are the `32 k` bytes
of `M` from `src`. -/
theorem copyMem_read (M : Memory) (src dst : Nat) :
    ∀ k, ((copyMem M src dst k).read dst (32 * k)).1 = (M.read src (32 * k)).1
  | 0 => by rw [Nat.mul_zero, Memory.read_eq_map, Memory.read_eq_map]; rfl
  | k + 1 => by
    rw [show 32 * (k + 1) = 32 * k + 32 by omega, Memory.read_append, Memory.read_append]
    have hdone : ((copyMem M src dst (k + 1)).read dst (32 * k)).1 =
        ((copyMem M src dst k).read dst (32 * k)).1 :=
      Memory.read_eq_of_agreeOn (copyMem_agree_done M src dst k 1)
    have hlast : ((copyMem M src dst (k + 1)).read (dst + 32 * k) 32).1 =
        (M.read (src + 32 * k) 32).1 := by
      have h := Memory.read_write_exact (copyMem M src dst k) (dst + 32 * k)
        (M.read (src + 32 * k) 32).1
      rw [Memory.read_length] at h
      exact h
    rw [hdone, hlast, copyMem_read M src dst k]

/-! ### The loop -/

variable {ctx : CallContext} {P : Frame.Running → Prop} {W : World}

/-- The number of rounds for `len` bytes. -/
def rounds (len : Nat) : Nat := (len + 31) / 32

/-- **One round** (pc `0x828` back to `0x828`, `67` gas and the extension of the word written):
the test `i < len` holds, the word at `src + i` is read and written at `dst + i`, and `i` grows
by `32`. -/
theorem copy_round {s : Frame.State} {S : List U256} {G c : Nat} (hc : ctx.code = code)
    (M : Memory) (src dst len : Nat) (hdisj : src + 32 * rounds len ≤ dst)
    (hin : src + 32 * rounds len ≤ M.size) (hal : 32 ∣ M.size)
    (hb : dst + 32 * rounds len + 32 < 2 ^ 256) (hr : S.length + 7 < 1024)
    (k : Nat) (hk : k < rounds len)
    (h : Sh W s ((32 * k).toU256 :: src.toU256 :: dst.toU256 :: len.toU256 :: S)
      (copyMem M src dst k) G c)
    (hlen : len < 2 ^ 256)
    (hg : c + 67 + (calculateMemoryGasCost (copyMem M src dst (k + 1)).size -
      calculateMemoryGasCost (copyMem M src dst k).size) ≤ G)
    (kont : ∀ s', Sh W s' ((32 * (k + 1)).toU256 :: src.toU256 :: dst.toU256 :: len.toU256 :: S)
      (copyMem M src dst (k + 1)) G (c + 67 + (calculateMemoryGasCost (copyMem M src dst (k + 1)).size -
        calculateMemoryGasCost (copyMem M src dst k).size)) → Reach ⟨0x828, ctx, s'⟩ P) :
    Reach ⟨0x828, ctx, s⟩ P := by
  unfold rounds at hdisj hin hb hk
  have hsz := copyMem_size M src dst hal k
  have hsucc := copyMem_size_succ M src dst hal k
  have hmono : calculateMemoryGasCost (copyMem M src dst k).size ≤
      calculateMemoryGasCost (copyMem M src dst (k + 1)).size :=
    calculateMemoryGasCost_mono (copyMem_size_mono M src dst hal k 1)
  have h32k : (32 * k).toU256.toNat = 32 * k := U256.toNat_toU256_of_lt (by omega)
  have hlt : U256.ltCheck (32 * k).toU256 len.toU256 ≠ 0 :=
    U256.ltCheck_ne_zero_of_toNat_lt (by rw [h32k, U256.toNat_toU256_of_lt hlen]; omega)
  have hcond : U256.eqCheck (U256.ltCheck (32 * k).toU256 len.toU256) 0 = 0 := by
    unfold U256.eqCheck
    simp only [hlt, ↓reduceIte]
  have hsrc : (32 * k).toU256 + src.toU256 = (src + 32 * k).toU256 := by
    rw [Nat.toU256_add_toU256, Nat.add_comm]
  have hdst : (32 * k).toU256 + dst.toU256 = (dst + 32 * k).toU256 := by
    rw [Nat.toU256_add_toU256, Nat.add_comm]
  have hstep : (0x20 : U256) + (32 * k).toU256 = (32 * (k + 1)).toU256 := by
    rw [show (0x20 : U256) = (32 : Nat).toU256 from rfl, Nat.toU256_add_toU256]
    congr 1
    omega
  have hsrcN : (src + 32 * k).toU256.toNat = src + 32 * k := U256.toNat_toU256_of_lt (by omega)
  have hdstN : (dst + 32 * k).toU256.toNat = dst + 32 * k := U256.toNat_toU256_of_lt (by omega)
  -- The word the round reads is `M`'s: the rounds so far wrote at or after `dst`.
  have hword : Bytes.toU256 (Array.sliceD (copyMem M src dst k).data (src + 32 * k) 32 0) =
      Bytes.toU256 (M.read (src + 32 * k) 32).1 := by
    rw [← read_fst, Memory.read_eq_of_agreeOn (fun j _ hj =>
      copyMem_agree_below M src dst k j (Nat.zero_le _) (by omega))]
  have hmem : (copyMem M src dst k).write (dst + 32 * k)
      (Bytes.toU256 (M.read (src + 32 * k) 32).1).toBytes = copyMem M src dst (k + 1) := by
    rw [Bytes.toBytes_toU256 _ (Memory.read_length _ _ _)]
    rfl
  refine h.jumpdest hc (jumpAt_trie (pc := 0x828) (by decide +kernel)) (by omega) _ rfl
    fun s1 h1 => ?_
  refine h1.dup hc 3 (v := len.toU256) rfl (nextAt_trie (pc := 0x829) (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) _ rfl fun s2 h2 => ?_
  refine h2.dup hc 1 (v := (32 * k).toU256) rfl (nextAt_trie (pc := 0x82a) (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) _ rfl fun s3 h3 => ?_
  refine h3.binary hc (op := .lt) rfl (nextAt_trie (pc := 0x82b) (by decide +kernel)) (by omega)
    (by simp only [List.length_cons]; omega) _ rfl fun s4 h4 => ?_
  refine h4.unary hc (op := .iszero) rfl (nextAt_trie (pc := 0x82c) (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) _ rfl fun s5 h5 => ?_
  refine (h5.top_eq hcond).push hc [0x08, 0x40] (by decide)
    (nextAt_trie (pc := 0x82d) (by decide +kernel)) (by decide) (by omega)
    (by simp only [List.length_cons]; omega) 0x840 _ (by decide) rfl fun s6 h6 => ?_
  refine h6.jumpi_fall hc (jumpAt_trie (pc := 0x830) (by decide +kernel)) (by omega) _ rfl
    fun s7 h7 => ?_
  refine h7.dup hc 1 (v := src.toU256) rfl (nextAt_trie (pc := 0x831) (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) _ rfl fun s8 h8 => ?_
  refine h8.dup hc 1 (v := (32 * k).toU256) rfl (nextAt_trie (pc := 0x832) (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) _ rfl fun s9 h9 => ?_
  refine h9.binary hc (op := .add) rfl (nextAt_trie (pc := 0x833) (by decide +kernel)) (by omega)
    (by simp only [List.length_cons]; omega) _ rfl fun s10 h10 => ?_
  rw [hsrc] at h10
  refine h10.mload hc (nextAt_trie (pc := 0x834) (by decide +kernel))
    (by rw [hsrcN]; exact msa32_inside hsz.1 (by omega)) (by omega)
    (by simp only [List.length_cons]; omega) (Bytes.toU256 (M.read (src + 32 * k) 32).1)
    (by rw [hsrcN]; exact hword) _ rfl
    fun s11 h11 => ?_
  refine h11.dup hc 3 (v := dst.toU256) rfl (nextAt_trie (pc := 0x835) (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) _ rfl fun s12 h12 => ?_
  refine h12.dup hc 2 (v := (32 * k).toU256) rfl (nextAt_trie (pc := 0x836) (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) _ rfl fun s13 h13 => ?_
  refine h13.binary hc (op := .add) rfl (nextAt_trie (pc := 0x837) (by decide +kernel)) (by omega)
    (by simp only [List.length_cons]; omega) _ rfl fun s14 h14 => ?_
  rw [hdst] at h14
  refine h14.mstore hc (nextAt_trie (pc := 0x838) (by decide +kernel))
    (k := 3 + (calculateMemoryGasCost (copyMem M src dst (k + 1)).size -
      calculateMemoryGasCost (copyMem M src dst k).size))
    (by
      rw [hdstN, hsucc]
      simp only [memorySizeAfterAccesses]
      rfl)
    (by omega) _ rfl fun s15 h15 => ?_
  rw [hdstN, hmem] at h15
  refine h15.push hc [0x20] (by decide) (nextAt_trie (pc := 0x839) (by decide +kernel))
    (by decide) (by omega) (by simp only [List.length_cons]; omega) 0x20 _ (by decide) rfl
    fun s16 h16 => ?_
  refine h16.binary hc (op := .add) rfl (nextAt_trie (pc := 0x83b) (by decide +kernel)) (by omega)
    (by simp only [List.length_cons]; omega) _ rfl fun s17 h17 => ?_
  rw [hstep] at h17
  refine h17.push hc [0x08, 0x28] (by decide) (nextAt_trie (pc := 0x83c) (by decide +kernel))
    (by decide) (by omega) (by simp only [List.length_cons]; omega) 0x828 _ (by decide) rfl
    fun s18 h18 => ?_
  refine h18.jump hc (jumpAt_trie (pc := 0x83f) (by decide +kernel)) (by decide +kernel)
    (by omega) 0x828 _ (by decide) rfl fun s19 h19 => ?_
  exact kont s19 (h19.regas (by omega) (by omega))

theorem jd840 : jumpdestOk code (0x840 : U256).toNat = true := by decide +kernel

/-- **The exit test** (pc `0x828` to `0x840`, `26` gas): after all the rounds `i < len` fails. -/
theorem copy_exit {s : Frame.State} {S : List U256} {m : Memory} {G c : Nat}
    (hc : ctx.code = code) (src dst len : Nat) (hr : S.length + 7 < 1024)
    (hlen : len < 2 ^ 256) (hb : 32 * rounds len < 2 ^ 256)
    (h : Sh W s ((32 * rounds len).toU256 :: src.toU256 :: dst.toU256 :: len.toU256 :: S) m G c)
    (hg : c + 26 ≤ G)
    (kont : ∀ s', Sh W s' ((32 * rounds len).toU256 :: src.toU256 :: dst.toU256 :: len.toU256 :: S)
      m G (c + 26) → Reach ⟨0x840, ctx, s'⟩ P) :
    Reach ⟨0x828, ctx, s⟩ P := by
  have hge : U256.ltCheck (32 * rounds len).toU256 len.toU256 = 0 :=
    U256.ltCheck_eq_zero_of_toNat_le (by
      rw [U256.toNat_toU256_of_lt hb, U256.toNat_toU256_of_lt hlen]
      unfold rounds
      omega)
  have hcond : U256.eqCheck (U256.ltCheck (32 * rounds len).toU256 len.toU256) 0 ≠ 0 := by
    rw [hge]
    decide
  refine h.jumpdest hc (jumpAt_trie (pc := 0x828) (by decide +kernel)) (by omega) _ rfl
    fun s1 h1 => ?_
  refine h1.dup hc 3 (v := len.toU256) rfl (nextAt_trie (pc := 0x829) (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) _ rfl fun s2 h2 => ?_
  refine h2.dup hc 1 (v := (32 * rounds len).toU256) rfl
    (nextAt_trie (pc := 0x82a) (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) _ rfl fun s3 h3 => ?_
  refine h3.binary hc (op := .lt) rfl (nextAt_trie (pc := 0x82b) (by decide +kernel)) (by omega)
    (by simp only [List.length_cons]; omega) _ rfl fun s4 h4 => ?_
  refine h4.unary hc (op := .iszero) rfl (nextAt_trie (pc := 0x82c) (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) _ rfl fun s5 h5 => ?_
  refine h5.push hc [0x08, 0x40] (by decide)
    (nextAt_trie (pc := 0x82d) (by decide +kernel)) (by decide) (by omega)
    (by simp only [List.length_cons]; omega) 0x840 _ (by decide) rfl fun s6 h6 => ?_
  refine h6.jumpi_taken hc (jumpAt_trie (pc := 0x830) (by decide +kernel)) hcond jd840
    (by omega) 0x840 _ (by decide) rfl fun s7 h7 => ?_
  exact kont s7 (h7.regas (by omega) (by omega))

/-- The rounds still to run from `k`, as a recursion on how many are left. -/
theorem copy_loop_from {S : List U256} {G : Nat} (hc : ctx.code = code)
    (M : Memory) (src dst len : Nat) (hdisj : src + 32 * rounds len ≤ dst)
    (hin : src + 32 * rounds len ≤ M.size) (hal : 32 ∣ M.size)
    (hb : dst + 32 * rounds len + 32 < 2 ^ 256) (hr : S.length + 7 < 1024)
    (hlen : len < 2 ^ 256) :
    ∀ (left k c : Nat) (s : Frame.State), k + left = rounds len →
      Sh W s ((32 * k).toU256 :: src.toU256 :: dst.toU256 :: len.toU256 :: S)
        (copyMem M src dst k) G c →
      c + 67 * left + 26 + (calculateMemoryGasCost (copyMem M src dst (rounds len)).size -
        calculateMemoryGasCost (copyMem M src dst k).size) ≤ G →
      (∀ s', Sh W s' ((32 * rounds len).toU256 :: src.toU256 :: dst.toU256 :: len.toU256 :: S)
        (copyMem M src dst (rounds len)) G (c + 67 * left + 26 +
          (calculateMemoryGasCost (copyMem M src dst (rounds len)).size -
            calculateMemoryGasCost (copyMem M src dst k).size)) → Reach ⟨0x840, ctx, s'⟩ P) →
      Reach ⟨0x828, ctx, s⟩ P
  | 0, k, c, s, hk, h, hg, kont => by
    rw [Nat.add_zero] at hk
    subst hk
    refine copy_exit hc src dst len hr hlen (by omega) h (by omega) fun s' h' => kont s' ?_
    rw [Nat.mul_zero, Nat.add_zero, Nat.sub_self, Nat.add_zero]
    exact h'
  | left + 1, k, c, s, hk, h, hg, kont => by
    have hmono : calculateMemoryGasCost (copyMem M src dst k).size ≤
        calculateMemoryGasCost (copyMem M src dst (k + 1)).size :=
      calculateMemoryGasCost_mono (copyMem_size_mono M src dst hal k 1)
    have hmono' : calculateMemoryGasCost (copyMem M src dst (k + 1)).size ≤
        calculateMemoryGasCost (copyMem M src dst (rounds len)).size :=
      calculateMemoryGasCost_mono (by
        have := copyMem_size_mono M src dst hal (k + 1) left
        rwa [show k + 1 + left = rounds len by omega] at this)
    refine copy_round hc M src dst len hdisj hin hal hb hr k (by omega) h hlen (by omega)
      fun s1 h1 => ?_
    refine copy_loop_from hc M src dst len hdisj hin hal hb hr hlen left (k + 1) _ s1 (by omega) h1
      (by omega) fun s' h' => kont s' (h'.regas (by omega) (by omega))

/-- **The loop, whole**: from its head with `i = 0` to its exit after `rounds len` rounds, the
memory `copyMem M src dst (rounds len)`, `67` gas a round, `26` for the exit test, and the
extension from `M`'s size to the final one. -/
theorem copy_loop {s : Frame.State} {S : List U256} {G c : Nat} (hc : ctx.code = code)
    (M : Memory) (src dst len : Nat) (hdisj : src + 32 * rounds len ≤ dst)
    (hin : src + 32 * rounds len ≤ M.size) (hal : 32 ∣ M.size)
    (hb : dst + 32 * rounds len + 32 < 2 ^ 256) (hr : S.length + 7 < 1024)
    (hlen : len < 2 ^ 256)
    (h : Sh W s ((0 : Nat).toU256 :: src.toU256 :: dst.toU256 :: len.toU256 :: S) M G c)
    (hg : c + 67 * rounds len + 26 + (calculateMemoryGasCost (copyMem M src dst (rounds len)).size -
        calculateMemoryGasCost M.size) ≤ G)
    (kont : ∀ s', Sh W s' ((32 * rounds len).toU256 :: src.toU256 :: dst.toU256 :: len.toU256 :: S)
      (copyMem M src dst (rounds len)) G (c + 67 * rounds len + 26 +
        (calculateMemoryGasCost (copyMem M src dst (rounds len)).size -
          calculateMemoryGasCost M.size)) → Reach ⟨0x840, ctx, s'⟩ P) :
    Reach ⟨0x828, ctx, s⟩ P :=
  copy_loop_from hc M src dst len hdisj hin hal hb hr hlen (rounds len) 0 c s (Nat.zero_add _)
    (by rw [Nat.mul_zero]; exact h) hg kont

end Blanc.Lift.AlmProxy.Walk
