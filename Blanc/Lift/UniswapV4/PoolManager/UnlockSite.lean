import Blanc.Lift.UniswapV4.PoolManager.UnlockWalk
import Blanc.Lift.UniswapV4.PoolManager.UnlockIn
import Jaune.WordBits

/-!
# The `unlockCallback` site (`0x234b`) is `Sent.unlockCallback`

Goal `blanc-uniswap-line-v1`, unit F6 (`RuleBook.CallFacts.classifies`), at frame level, for every
run of a manager frame (finished, reverted, halted or faulted), on a fork without state gas and
with the visits' memory potentials below `2 ^ 63`. The way back from the `CALL` at `0x234b`:

    0x234b ← (unlock_segA) 0x2345 ← (unlock_ret_pred) the encoder's return at 0x30a9
           ← (unlock_segC) the encoder's entry 0x306c ← (unlock_enc_pred) one of its six callers
           ← (unlock_segE) 0x22e4

The caller is `0x2344`: the encoder returned to `0x2345`, the address its caller passed below its
four arguments, which the census (`encRetOk`) allows only there. So the `CALL`'s stack is
`gas, caller(), 0, fmp, end - fmp`, and its input's first four bytes are the selector stored at
`fmp` before the encoder's writes, all at or above `fmp + 4`. No address wraps: the free pointer is
below `2 ^ 63` (the node after the selector's `MSTORE` covers it), and so is the copied length
(the node after the `CALLDATACOPY` covers it when it is nonzero).
-/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift Blanc.Chain

/-- A frame position read back: the word it matches. -/
theorem frameMatches_getElem? {ρ : U256} :
    ∀ {a : List AVal} {S : List U256} {i : Nat} {v : AVal}, FrameMatches ρ a S → a[i]? = some v →
      ∃ w, S[i]? = some w ∧ AVal.Matches ρ v w
  | [], _, _, _, _, h => by simp only [List.getElem?_nil, reduceCtorEq] at h
  | _ :: _, _ :: _, 0, _, .cons hv _, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    exact ⟨_, rfl, hv⟩
  | _ :: _, _ :: _, i + 1, _, .cons _ hm, h => by
    simp only [List.getElem?_cons_succ] at h ⊢
    exact frameMatches_getElem? hm h

/-- `unlockCallback(bytes)`'s selector, from its word's first four bytes. -/
theorem unlockSel_bytes :
    (Bytes.toU256 (unlockSelW.toBytes.take 4)).toNat = selector "unlockCallback(bytes)" := by
  decide +kernel

/-- A word written at `f`, then four writes at or above `f + 4`: a read from `f` of at least four
bytes starts with the word's first four bytes. -/
theorem read_head_of_writes (M : Memory) (f : Nat) (w : U256) {i1 i2 i3 i4 : Nat}
    (b1 b2 b3 b4 : Bytes) (h1 : f + 4 ≤ i1) (h2 : f + 4 ≤ i2) (h3 : f + 4 ≤ i3) (h4 : f + 4 ≤ i4)
    {L : Nat} (hL : 4 ≤ L) :
    (((((((M.write f w.toBytes).write i1 b1).write i2 b2).write i3 b3).write i4 b4).read f
      L).1.take 4) = w.toBytes.take 4 := by
  have hag : (((((M.write f w.toBytes).write i1 b1).write i2 b2).write i3 b3).write i4 b4).AgreeOn
      f (f + 4) (M.write f w.toBytes) := by
    intro j hj1 hj2
    refine (Memory.agreeOn_write_of_disjoint _ i4 f (f + 4) b4 (.inr h4) j hj1 hj2).trans ?_
    refine (Memory.agreeOn_write_of_disjoint _ i3 f (f + 4) b3 (.inr h3) j hj1 hj2).trans ?_
    refine (Memory.agreeOn_write_of_disjoint _ i2 f (f + 4) b2 (.inr h2) j hj1 hj2).trans ?_
    exact Memory.agreeOn_write_of_disjoint _ i1 f (f + 4) b1 (.inr h1) j hj1 hj2
  obtain ⟨L', rfl⟩ : ∃ L', L = 4 + L' := ⟨L - 4, by omega⟩
  rw [Memory.read_append, List.take_append_of_le_length (by rw [Memory.read_length]),
    List.take_of_length_le (by rw [Memory.read_length]), Memory.read_eq_of_agreeOn hag]
  have hm1 : ((M.write f w.toBytes).read f 32).1 = w.toBytes := by
    rw [← U256.length_toBytes w]; exact Memory.read_write_exact M f w.toBytes
  rw [show (32 : Nat) = 4 + 28 from rfl, Memory.read_append] at hm1
  have htake := congrArg (List.take 4) hm1
  rw [List.take_append_of_le_length (by rw [Memory.read_length]),
    List.take_of_length_le (by rw [Memory.read_length])] at htake
  exact htake

/-- The calldata's selector, from a read of at least four bytes. -/
theorem calldataSelector_of_take {cd : Bytes} (hl : 4 ≤ cd.length) :
    calldataSelector cd = (Bytes.toU256 (cd.take 4)).toNat := by
  unfold calldataSelector
  rw [List.take_append_of_le_length hl]

/-- A word sum without wrap. -/
theorem toNat_add_of_lt {x y : U256} (h : x.toNat + y.toNat < 2 ^ 256) :
    (x + y).toNat = x.toNat + y.toNat := by
  rw [U256.toNat_add, Nat.lowBits_eq_of_lt h]

/-- **The `unlockCallback` site's input**: in every run of a manager frame whose visits' memory
potentials are below `2 ^ 63`, the child of the `CALL` at `0x234b` is a call to the frame's caller,
with value `0`, whose calldata starts with `unlockCallback(bytes)`'s selector. -/
theorem managerFrame_unlock_input {F x : Frame.Run.Node} {sp : Spawn}
    (hcode : F.start.context.code = Blanc.V4.managerCode) (hpc : F.start.pc = 0)
    (hpot : ∀ z ∈ Frame.Run.spine F.run, Machine.memoryPotential z.start.state.machine < 2 ^ 63)
    (hx : x ∈ Frame.Run.spine F.run) (hp : x.start.pc = 0x234b)
    (hn : x.start.context.block.rules.stateGas = none) (hsp : nodeSpawn x = some sp) :
    sp.child.message.kind = .call ∧
      sp.child.message.target = some F.start.context.caller ∧
      sp.child.message.context.recipient = F.start.context.caller ∧
      sp.child.message.context.caller = x.start.context.recipient ∧
      sp.child.message.context.value = 0 ∧
      sp.child.message.context.isStatic = x.start.context.isStatic ∧
      calldataSelector sp.child.message.context.calldata = selector "unlockCallback(bytes)" := by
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
  -- before the encoder
  obtain ⟨A, B, C, fmp, R0, M, hy'st', hy'm, z0, hz0, hz0m⟩ := unlock_segE hcode hpc hy' hy'p
  rw [hy'st] at hy'st'
  obtain ⟨-, hrest'⟩ := List.cons.inj hy'st'
  rw [← hwst, hwst'] at hrest'
  simp only [List.cons.injEq] at hrest'
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hrest'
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
  obtain ⟨gas, target, value, input, size, output, outSize, rest, hstack, hk, htg, hrc, hcal, hval, hst, hcd⟩ :=
    call_site_message hop hn hsp
  rw [hxst] at hstack
  simp only [List.cons.injEq] at hstack
  obtain ⟨-, rfl, rfl, rfl, rfl, -⟩ := hstack
  refine ⟨hk, by rw [htg, toAddress_toU256], hrc.trans (toAddress_toU256 _), hcal,
    by rw [hval]; rfl, hst, ?_⟩
  have hcdlen : 4 ≤ sp.child.message.context.calldata.length := by
    rw [hcd, Memory.read_length]
    exact hL
  rw [calldataSelector_of_take hcdlen, hcd, hxm, hzm, hym, hwm, hy'm,
    read_head_of_writes _ _ _ _ _ _ _ (by rw [h4]) (by rw [hdst]; omega)
      (by rw [hdst20]; omega) (by rw [hclear]; omega) hL, unlockSel_bytes]

end Blanc.Lift.UniswapV4.PoolManager
