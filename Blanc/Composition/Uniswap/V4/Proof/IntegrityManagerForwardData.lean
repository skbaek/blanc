import Blanc.Composition.Uniswap.V4.Proof.IntegrityManagerDecoder

/-! # The callback receives the original unlock data -/

namespace Blanc.Lift.UniswapV4.PoolManager.UnlockForward

open Jaune Blanc.Lift Blanc.Chain

/-! ## The forwarded call data -/

/-- `n` with its low five bits cleared. -/
theorem nat_and_align32 {n : Nat} (hn : n < 2 ^ 256) : n &&& (2 ^ 256 - 32) = n / 32 * 32 := by
  have hm : (2 : Nat) ^ 256 - 32 = (2 ^ 251 - 1) * 2 ^ 5 := by decide
  rw [hm, show n / 32 * 32 = n / 2 ^ 5 * 2 ^ 5 by rfl]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_mul_two_pow, Nat.testBit_mul_two_pow]
  by_cases hi : 5 ≤ i
  · rw [Nat.testBit_div_two_pow, Nat.sub_add_cancel hi, Nat.testBit_two_pow_sub_one]
    by_cases h256 : i < 256
    · rw [decide_eq_true (by omega : i - 5 < 251)]
      simp only [hi, decide_true, Bool.true_and, Bool.and_true]
    · rw [decide_eq_false (by omega : ¬ i - 5 < 251),
        Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hn (Nat.pow_le_pow_right (by decide) (by omega)))]
      simp only [Bool.and_false]
  · simp only [hi, decide_false, Bool.false_and, Bool.and_false]

/-- The rounded length the encoder pads to: the length plus its padding to a word. -/
theorem toNat_round32_eq {x : U256} (hx : x.toNat + 31 < 2 ^ 256) :
    ((x + Bytes.toU256 [0x1f]).and notMask31W).toNat = x.toNat + (32 - x.toNat % 32) % 32 := by
  rw [U256.toNat_and, show notMask31W.toNat = 2 ^ 256 - 32 by decide,
    show Bytes.toU256 [0x1f] = Nat.toU256 0x1f by decide, U256.toNat_add_toU256_of_lt (by omega),
    nat_and_align32 (by omega)]
  omega


/-- Reading back the encoder's packet: the selector's first four bytes, the offset word, the length
word, the data, and the first `p` bytes of the zero word after it. -/
theorem read_write_prefix (m : Memory) (a : Nat) (bs : Bytes) {n : Nat} (hn : n ≤ bs.length) :
    ((m.write a bs).read a n).1 = bs.take n :=
  Memory.read_write_take m a n bs hn

theorem forward_read (M : Memory) (f L : Nat) (sel w20 lw S z : Bytes) (h1 : sel.length = 32)
    (h2 : w20.length = 32) (h3 : lw.length = 32) (hS : S.length = L) (h5 : z.length = 32)
    {p : Nat} (hp : p ≤ 32) :
    ((((((M.write f sel).write (f + 4) w20).write (f + 36) lw).write (f + 68) S).write
      (f + 68 + L) z).read f (68 + L + p)).1 = sel.take 4 ++ w20 ++ lw ++ S ++ z.take p := by
  rw [show 68 + L + p = 4 + (32 + (32 + (L + p))) by omega, Memory.read_append,
    Memory.read_append, Memory.read_append, Memory.read_append,
    show f + 4 + 32 = f + 36 by omega, show f + 36 + 32 = f + 68 by omega]
  have e1 : ((((((M.write f sel).write (f + 4) w20).write (f + 36) lw).write (f + 68) S).write
      (f + 68 + L) z).read f 4).1 = sel.take 4 := by
    rw [Memory.read_eq_of_agreeOn (m₂ := M.write f sel), read_write_prefix _ _ _ (by omega)]
    exact (Memory.agreeOn_write_of_disjoint _ _ _ _ _ (.inr (by omega))).trans
      ((Memory.agreeOn_write_of_disjoint _ _ _ _ _ (.inr (by omega))).trans
        ((Memory.agreeOn_write_of_disjoint _ _ _ _ _ (.inr (by omega))).trans
          (Memory.agreeOn_write_of_disjoint _ _ _ _ _ (.inr (by omega)))))
  have e2 : ((((((M.write f sel).write (f + 4) w20).write (f + 36) lw).write (f + 68) S).write
      (f + 68 + L) z).read (f + 4) 32).1 = w20 := by
    rw [Memory.read_eq_of_agreeOn (m₂ := (M.write f sel).write (f + 4) w20), ← h2,
      Memory.read_write_exact]
    exact (Memory.agreeOn_write_of_disjoint _ _ _ _ _ (.inr (by omega))).trans
      ((Memory.agreeOn_write_of_disjoint _ _ _ _ _ (.inr (by omega))).trans
        (Memory.agreeOn_write_of_disjoint _ _ _ _ _ (.inr (by omega))))
  have e3 : ((((((M.write f sel).write (f + 4) w20).write (f + 36) lw).write (f + 68) S).write
      (f + 68 + L) z).read (f + 36) 32).1 = lw := by
    rw [Memory.read_eq_of_agreeOn (m₂ := ((M.write f sel).write (f + 4) w20).write (f + 36) lw),
      ← h3, Memory.read_write_exact]
    exact (Memory.agreeOn_write_of_disjoint _ _ _ _ _ (.inr (by omega))).trans
      (Memory.agreeOn_write_of_disjoint _ _ _ _ _ (.inr (by omega)))
  have e4 : ((((((M.write f sel).write (f + 4) w20).write (f + 36) lw).write (f + 68) S).write
      (f + 68 + L) z).read (f + 68) L).1 = S := by
    rw [Memory.read_eq_of_agreeOn
      (m₂ := (((M.write f sel).write (f + 4) w20).write (f + 36) lw).write (f + 68) S), ← hS,
      Memory.read_write_exact]
    exact Memory.agreeOn_write_of_disjoint _ _ _ _ _ (.inr (by omega))
  rw [e1, e2, e3, e4, read_write_prefix _ _ _ (by omega)]
  simp only [List.append_assoc]

/-- The call data `unlock` forwards, read from the call data it was entered with: the
`unlockCallback(bytes)` selector, the offset `0x20`, the data's length word, the data, and its zero
padding to a word. -/
def forwardedCalldata (cd : Bytes) : Bytes :=
  unlockSelW.toBytes.take 4 ++ (Bytes.toU256 [0x20]).toBytes ++ (unlockDataLength cd).toBytes ++
    cd.sliceD (unlockDataOffset cd + Bytes.toU256 [0x20]).toNat (unlockDataLength cd).toNat 0 ++
    List.replicate ((32 - (unlockDataLength cd).toNat % 32) % 32) 0

/-- **The `unlockCallback` site forwards `unlock`'s data**: in every run of a manager frame whose
visits' memory potentials are below `2 ^ 63`, the child of the `CALL` at `0x234b` is sent
`forwardedCalldata` of the frame's call data. -/
theorem managerFrame_unlock_forwarded {F x : Frame.Run.Node} {sp : Spawn}
    (hcode : F.start.context.code = Blanc.V4.managerCode) (hpc : F.start.pc = 0)
    (hpot : ∀ z ∈ Frame.Run.spine F.run, Machine.memoryPotential z.start.state.machine < 2 ^ 63)
    (hx : x ∈ Frame.Run.spine F.run) (hp : x.start.pc = 0x234b)
    (hn : x.start.context.block.rules.stateGas = none) (hsp : nodeSpawn x = some sp) :
    sp.child.message.context.calldata = forwardedCalldata F.start.context.calldata := by
  have hcode' : F.start.context.code = code := by rw [hcode, code_eq_managerCode]
  -- the call's tail, and the encoder's return
  obtain ⟨z, hz, hzp, hA⟩ := unlock_segA hcode hpc hx hp
  obtain ⟨y, hy, hyz, hyp, t, rest, hyst, ht⟩ := unlock_ret_pred hcode' hpc hz hzp
  obtain ⟨jr, jh, jp, js⟩ := parentNext_jumpOp
    (by rw [spine_context_of_mem hy, hcode, hyp]; exact getOp_managerCode_jump (j := .jump) (by decide +kernel))
    hyz
  obtain ⟨-, -, jpb⟩ := jump_run hyst jh
  have hzst : z.start.state.stack = rest := by
    have hstack := jpb.machine.stack
    change y.start.state.stack = [t] ++ jr.state.stack at hstack
    rw [js, hyst] at hstack
    exact (List.cons.inj hstack).2.symm
  have hzm : z.start.state.memory = y.start.state.memory := by
    rw [← js]; exact jpb.machine.memory.symm
  -- the encoder, and its caller
  obtain ⟨w, hw, hwp, hC⟩ := unlock_segC hcode hpc hy hyp
  obtain ⟨y', hy', hy'w, hsite, t', rest', hy'st, ht'⟩ := unlock_enc_pred hcode' hpc hw hwp
  obtain ⟨jr', jh', jp', js'⟩ := parentNext_jumpOp
    (by
      rw [spine_context_of_mem hy', hcode, ← code_eq_managerCode]
      exact encSites_jump _ (by simpa only [List.contains_iff_mem] using hsite))
    hy'w
  obtain ⟨-, -, jpb'⟩ := jump_run hy'st jh'
  have hwst : w.start.state.stack = rest' := by
    have hstack := jpb'.machine.stack
    change y'.start.state.stack = [t'] ++ jr'.state.stack at hstack
    rw [js', hy'st] at hstack
    exact (List.cons.inj hstack).2.symm
  have hwm : w.start.state.memory = y'.start.state.memory := by
    rw [← js']; exact jpb'.machine.memory.symm
  -- the census at the caller: the return address it passed
  obtain ⟨a, ρ, S, base, hq, hs, hm, -⟩ := unlockIn_nodes hcode' hpc y' hy'
  simp only [unlockIn, Bool.and_eq_true] at hq
  have hret := hq.1.2
  have hsite' : encSites.contains y'.start.pc = true := hsite
  simp only [encRetOk, hsite', Bool.not_true, Bool.false_or] at hret
  obtain ⟨v4, hv4, hret⟩ : ∃ v4, a[4]? = some v4 ∧
      (match v4 with
        | .const r => r.toNat ≠ 0x2345 ∨ y'.start.pc = 0x2344
        | .ret => decide (ρ.toNat = 0x2345) = false
        | .unk | .nonzero => False) := by
    rcases h4 : a[4]? with _ | v4
    · rw [h4] at hret; simp only [Bool.false_eq_true] at hret
    · rw [h4] at hret
      refine ⟨v4, rfl, ?_⟩
      cases v4 with
      | const r =>
        simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hret
        exact hret
      | ret => simpa only [Bool.not_eq_true'] using hret
      | unk | nonzero => simp only [Bool.false_eq_true] at hret
  obtain ⟨s4, hs4, hmv⟩ := frameMatches_getElem? hm hv4
  have hst4 : y'.start.state.stack[4]? = some s4 := by
    rw [hs, List.getElem?_append_left ((List.getElem?_eq_some_iff.mp hs4).1)]
    exact hs4
  rw [hy'st, ← hwst] at hst4
  obtain ⟨off, len, dst, ra, R, hwR⟩ : ∃ off len dst ra R,
      w.start.state.stack = off :: len :: dst :: ra :: R ∧ ra = s4 := by
    rcases hws : w.start.state.stack with _ | ⟨off, _ | ⟨len, _ | ⟨dst, _ | ⟨ra, R⟩⟩⟩⟩ <;>
      rw [hws] at hst4 <;> simp only [List.getElem?_cons_succ, List.getElem?_nil, reduceCtorEq,
        List.getElem?_cons_zero, Option.some.injEq] at hst4
    exact ⟨off, len, dst, ra, R, rfl, hst4⟩
  obtain ⟨hwst', rfl⟩ := hwR
  obtain ⟨hyst', hym, zc, hzc, hzcm⟩ := hC off len dst ra R hwst'
  rw [hyst] at hyst'
  obtain ⟨rfl, rfl⟩ := List.cons.inj hyst'
  -- the caller is `0x2344`
  have hy'p : y'.start.pc = 0x2344 := by
    cases v4 with
    | const r =>
      simp only [AVal.Matches] at hmv
      subst hmv
      exact hret.resolve_left (fun h => h ht)
    | ret =>
      simp only [AVal.Matches] at hmv
      subst hmv
      simp only [ht, decide_true, Bool.true_eq_false] at hret
    | unk | nonzero => exact hret.elim
  -- before the encoder: the data's offset and length, as decoded
  obtain ⟨fmp, M, R0, hy'st', hy'm, z0, hz0, hz0m⟩ := unlock_encoder_args hcode hpc hy' hy'p
  rw [hy'st] at hy'st'
  obtain ⟨-, hrest'⟩ := List.cons.inj hy'st'
  rw [← hwst, hwst'] at hrest'
  simp only [List.cons.injEq] at hrest'
  obtain ⟨hoff, hlenEq, rfl, -, rfl⟩ := hrest'
  obtain ⟨⟨g, hxst⟩, hxm⟩ := hA _ fmp fmp (Bytes.toU256 []) (fmp :: R0) (by rw [hzst])
  -- the bounds
  have hf63 : fmp.toNat + 32 < 2 ^ 63 := by
    have hsz := memory_size_write_ge M fmp.toNat (bs := unlockSelW.toBytes) (by decide)
    rw [← hz0m, U256.length_toBytes] at hsz
    have := memory_size_lt_of_potential (hpot _ hz0)
    have : z0.start.state.memory.size < 2 ^ 63 := this
    omega
  have hdst : (fmp + Bytes.toU256 [0x24]).toNat = fmp.toNat + 0x24 := by
    rw [show Bytes.toU256 [0x24] = Nat.toU256 0x24 by decide,
      U256.toNat_add_toU256_of_lt (by omega)]
  have hdst20 : (fmp + Bytes.toU256 [0x24] + Bytes.toU256 [0x20]).toNat = fmp.toNat + 0x44 := by
    rw [show Bytes.toU256 [0x20] = Nat.toU256 0x20 by decide,
      U256.toNat_add_toU256_of_lt (by omega), hdst]
  have hslice : (F.start.context.calldata.sliceD off.toNat len.toNat 0).length = len.toNat := by
    generalize len.toNat = n
    generalize off.toNat = i
    induction n generalizing i with
    | zero => rfl
    | succ n ih => rw [List.sliceD_succ, List.length_cons, ih]
  have hlen : len.toNat < 2 ^ 63 := by
    by_cases h0 : len.toNat = 0
    · omega
    · have hsz := memory_size_write_ge
        ((M.write fmp.toNat unlockSelW.toBytes).write (fmp + Bytes.toU256 [0x04]).toNat
          (Bytes.toU256 [0x20]).toBytes |>.write (fmp + Bytes.toU256 [0x24]).toNat len.toBytes)
        (fmp + Bytes.toU256 [0x24] + Bytes.toU256 [0x20]).toNat
        (bs := F.start.context.calldata.sliceD off.toNat len.toNat 0)
        (by
          intro he
          have hnil := congrArg List.length he
          rw [hslice] at hnil
          exact h0 hnil)
      rw [hwm, hy'm] at hzcm
      rw [← hzcm, hslice, hdst20] at hsz
      have hlt : zc.start.state.memory.size < 2 ^ 63 := memory_size_lt_of_potential (hpot _ hzc)
      omega
  let rounded := (len + Bytes.toU256 [0x1f]).and notMask31W
  let endPtr := rounded + (fmp + Bytes.toU256 [0x24]) + Bytes.toU256 [0x20]
  have hrounded : rounded.toNat ≤ len.toNat + 0x1f := by
    dsimp only [rounded]
    rw [U256.toNat_and, show Bytes.toU256 [0x1f] = Nat.toU256 0x1f by decide,
      U256.toNat_add_toU256_of_lt (by omega)]
    exact Nat.and_le_left
  have hsum : (rounded + (fmp + Bytes.toU256 [0x24])).toNat = rounded.toNat + fmp.toNat + 0x24 := by
    rw [toNat_add_of_lt (by rw [hdst]; omega), hdst, Nat.add_assoc]
  have hend : endPtr.toNat = rounded.toNat + fmp.toNat + 0x44 := by
    dsimp only [endPtr]
    rw [show Bytes.toU256 [0x20] = Nat.toU256 0x20 by decide,
      U256.toNat_add_toU256_of_lt (by rw [hsum]; omega), hsum]
  have hL : 4 ≤ (endPtr - fmp).toNat := by
    rw [U256.toNat_sub_eq_of_le _ _ (U256.le_iff_toNat_le_toNat.mpr (by omega))]
    omega
  have h4 : (fmp + Bytes.toU256 [0x04]).toNat = fmp.toNat + 4 := by
    rw [show Bytes.toU256 [0x04] = Nat.toU256 4 by decide,
      U256.toNat_add_toU256_of_lt (by omega)]
  have hclear : (fmp + Bytes.toU256 [0x24] + len + Bytes.toU256 [0x20]).toNat =
      fmp.toNat + 0x44 + len.toNat := by
    have hadd : (fmp + Bytes.toU256 [0x24] + len).toNat = fmp.toNat + 0x24 + len.toNat := by
      rw [toNat_add_of_lt (by rw [hdst]; omega), hdst]
    rw [show Bytes.toU256 [0x20] = Nat.toU256 0x20 by decide,
      U256.toNat_add_toU256_of_lt (by rw [hadd]; omega), hadd]
    omega
  have hop : x.start.context.code.getOp x.start.pc = some (.next (.message .call)) := by
    rw [spine_context_of_mem hx, hcode, hp]
    exact op_234b
  obtain ⟨gas, target, value, input, size, output, outSize, rest, hstack, -, -, -, -, -, -, hcd⟩ :=
    call_site_message hop hn hsp
  rw [hxst] at hstack
  simp only [List.cons.injEq] at hstack
  obtain ⟨-, -, -, rfl, rfl, -⟩ := hstack
  have hp32 : (32 - len.toNat % 32) % 32 ≤ 32 := by omega
  have hround : rounded.toNat = len.toNat + (32 - len.toNat % 32) % 32 :=
    toNat_round32_eq (by omega)
  have hsize : (endPtr - fmp).toNat = 68 + len.toNat + (32 - len.toNat % 32) % 32 := by
    rw [U256.toNat_sub_eq_of_le _ _ (U256.le_iff_toNat_le_toNat.mpr (by omega))]
    omega
  rw [hcd, hxm, hzm, hym, hwm, hy'm, hsize, h4, hdst, hdst20, hclear,
    show fmp.toNat + 0x24 = fmp.toNat + 36 by rfl, show fmp.toNat + 0x44 = fmp.toNat + 68 by rfl,
    forward_read _ _ _ _ _ _ _ _ (U256.length_toBytes _) (U256.length_toBytes _)
      (U256.length_toBytes _) hslice (U256.length_toBytes _) hp32,
    show (Bytes.toU256 []).toBytes = List.replicate 32 0 by decide, List.take_replicate,
    Nat.min_eq_left hp32, forwardedCalldata, ← hoff, ← hlenEq]

end Blanc.Lift.UniswapV4.PoolManager.UnlockForward
