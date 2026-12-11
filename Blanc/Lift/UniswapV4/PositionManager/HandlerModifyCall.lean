import Blanc.Lift.UniswapV4.PositionManager.HandlerBurnNotify
import Blanc.Lift.UniswapV4.PositionManager.ModifyCallHead
import Blanc.Lift.UniswapV4.PositionManager.ReplyKit
import Blanc.Lift.UniswapV4.PositionManager.TailKit

/-! # The shared `_modifyLiquidity` helper of the increase and decrease handlers

Row B2f of goal `blanc-uniswap-line-v1`, family (C). The handlers `increaseLiquidity`,
`decreaseLiquidity` and `increaseLiquidityFromDeltas` share the helper at `0x56fc` (entry 295,
`_modifyLiquidity(info, poolKey, liquidityChange, tokenId, hookData)`): it allocates the four
parameter words `P` (`0x2409`), writes the tick bounds, the liquidity change and the salt (the
token id) there, writes the selector `0x5a6bcfda` at the free pointer `Q₀ = P + 0x80`, encodes the
call with the burn's encoder (`0x43f9`, entry 310), and calls the manager at `0x5762`. Then it
decodes the two returned deltas and, with a subscriber (`0x57a1`, the info word's low byte), calls
the subscriber's `notifyModifyLiquidity` (`0x5a00`, selector `0xd8865c27`, the `CALL` at `0x3361`
through `0x334b`), reverting on a failed call.

`modify295` walks the helper from its entry to its return for any obligations: it stores nothing;
its call to the manager carries the selector of `modifyLiquidity` and the token as word 8 (by the
burn's `Packet`/`Packet2` write chain), from the check's node with only static calls between; its
other call sends data whose first byte is `0xd8`. Its inputs are a valid free-memory pointer at its
entry and the hook data's length bound. `toInt294` and `neg150` pass the liquidity's range check
and negation, `validate296` the increase's maximum check (keeping memory).
-/

namespace Blanc.Lift.UniswapV4.PositionManager.HandlerModifyCall

open Jaune Blanc.Lift Blanc.Chain
open ApprovalWalk SubscribeWalk HandlerKit HandlerFmp HandlerBurn HandlerBurnCall HandlerBurnNotify ReplyKit TailKit

section

variable {F g : Frame.Run.Node} {S : Frame.Run.Node → Prop} {C : Frame.Run.Node → Spawn → Prop}
  {nd : Frame.Run.Node} {ek : Option Frame.Run.Node} {ctx : CallContext} {M : Memory} {W : World}

/-- `EAhead` passes a `CALL` proving `C` of its spawn. -/
instance : TailCall C (EAhead F g S C) where
  call hn run hc hst hm atNode k := EAhead.call hn run hc hst hm atNode k

/-- `Ahead` keeps the tail-walk primitives. -/
instance : TailWalk (Ahead F S C) where
  irr h := h
  closed hs h := by
    obtain ⟨⟨_, _, hq, hent, hf⟩, _⟩ := h
    exact hs.ahead_of_closed hq hent hf

/-- **Pass a `CALL` in `Ahead`**, proving `C` of its spawn (`EAhead.call` from the call's own node). -/
theorem Ahead.call {f : SFunc} {endN : Option Frame.Run.Node} {mem : Memory}
    {gas target value ii size oi os : U256} {rest : List U256} (hn : ctx.block.rules.stateGas = none)
    (run : SFunc.RunPrefix cert nd (.next (.message .call) f) endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = gas :: target :: value :: ii :: size :: oi :: os :: rest)
    (hm : nd.start.state.memory.ByteEq mem)
    (atNode : ∀ s, nodeSpawn nd = some s →
      s.child.message.context.calldata = (mem.read ii.toNat size.toNat).1 → C nd s)
    (k : ∀ nx (flag : U256) (bytes : Bytes), SFunc.RunPrefix cert nx f endN → nx.start.context = ctx →
      nx.start.state.stack = flag :: rest → bytes.length ≤ os.toNat →
      nx.start.state.memory.ByteEq (mem.write oi.toNat bytes) → Ahead F S C nx endN) :
    Ahead F S C nd endN := fun loc =>
  EAhead.call (g := nd) hn run hc hst hm atNode
    (fun nx flag bytes hs hc hst len hm => EAhead.drop (k nx flag bytes hs hc hst len hm))
    loc (spine_self_mem nd) loc

/-- `Ahead` passes a `CALL` proving `C` of its spawn. -/
instance : TailCall C (Ahead F S C) where
  call hn run hc hst hm atNode k := Ahead.call hn run hc hst hm atNode k

/-- The `int256` cast check at `0x507e`, from the check's node: it keeps memory. -/
theorem toInt294 {a ret : U256} {rest : List U256}
    (hs : SFunc.RunPrefix cert nd t_507e_c294 ek) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = a :: ret :: rest) (hm : nd.start.state.memory.ByteEq M)
    (hw : nd.start.state.world = W)
    (k : ∀ mid, ek = some mid → mid.start.context = ctx → mid.start.state.stack = a :: rest →
      mid.start.state.memory.ByteEq M → mid.start.state.world = W → SAhead F g S C mid none) :
    SAhead F g S C nd ek := by
  dsimp only [t_507e_c294] at hs
  step_spine_all
  refine cpsPre_branch (R := SAhead F g S C) hs hc hst hm hw ?_ ?_
  swap
  · intro nx _ hs _ _ _ _
    exact SAhead.closed quiet_checked closed_checked hs (by decide +kernel)
  intro nx _ hs hc hst hm hw
  dsimp only [t_5087_c294] at hs
  refine cpsPre_ret (R := SAhead F g S C) hs hc hst hm hw ?_
  intro mid same hc hst hm hw
  simp only [List.set] at hst
  exact k mid same hc hst hm hw

/-- The negation at `0x3e06`, from the check's node: it keeps memory and returns `0 - a` (two's
complement), reverting on `-2^255`. -/
theorem neg150 {a ret : U256} {rest : List U256}
    (hs : SFunc.RunPrefix cert nd t_3e06_c150 ek) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = a :: ret :: rest) (hm : nd.start.state.memory.ByteEq M)
    (hw : nd.start.state.world = W)
    (k : ∀ mid, ek = some mid → mid.start.context = ctx →
      mid.start.state.stack = (Bytes.toU256 [] - a) :: rest →
      mid.start.state.memory.ByteEq M → mid.start.state.world = W → SAhead F g S C mid none) :
    SAhead F g S C nd ek := by
  dsimp only [t_3e06_c150] at hs
  step_spine_all
  refine cpsPre_branch (R := SAhead F g S C) hs hc hst hm hw ?_ ?_
  swap
  · intro nx _ hs hc hst hm hw
    dsimp only [t_2bd1_c150] at hs
    step_spine_all
    refine cpsPre_jump (show cert.prog[220]? = some t_2b92_c220 from rfl) hs hc hst hm hw ?_
    intro nx hs hc hst hm hw
    dsimp only [t_2b92_c220] at hs
    step_spine_all
    exact SAhead.drop (Ahead.last hs)
  intro nx _ hs hc hst hm hw
  dsimp only [t_3e2e_c150] at hs
  step_spine_all
  refine cpsPre_ret (R := SAhead F g S C) hs hc hst hm hw ?_
  intro mid same hc hst hm hw
  simp only [List.set] at hst
  exact k mid same hc hst hm hw

end

/-! ### The subscriber's notification (`0x5a00`) and the helper's end (`0x57a1`) -/

section

variable {F g : Frame.Run.Node} {S : Frame.Run.Node → Prop} {C : Frame.Run.Node → Spawn → Prop}
  {nd : Frame.Run.Node} {ek : Option Frame.Run.Node} {M : Memory} {W : World}

/-- **The notification at `0x5a00`**, with calls allowed since the check's node: it reads the
token's subscriber word (no store) and calls it with data whose first byte is `0xd8`
(`notifyModifyLiquidity`), reverting on a failed call; it returns with a valid free-memory
pointer. -/
theorem notify149 {G : Frame.Run.Node → Spawn → Prop}
    {R : Frame.Run.Node → Option Frame.Run.Node → Prop} [TailWalk R] [TailCall G R]
    (rules : F.start.context.block.rules.stateGas = none)
    (hNotify : ∀ x s, nodeSpawn x = some s → s.child.message.context.calldata.headD 0 = 0xd8 →
      G x s)
    {tok b c ret : U256} {rest : List U256} (fmp : FmpOk M)
    (hs : SFunc.RunPrefix cert nd t_5a00_c149 ek) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = tok :: b :: c :: ret :: rest) (hm : nd.start.state.memory.ByteEq M)
    (hw : nd.start.state.world = W)
    (k : ∀ mid (M' : Memory), ek = some mid → mid.start.context = F.start.context →
      mid.start.state.stack = rest → mid.start.state.memory.ByteEq M' → FmpOk M' →
      R mid none) :
    R nd ek := by
  dsimp only [t_5a00_c149] at hs
  step_spine_all
  simp only [List.set] at hst
  simp only [show (Bytes.toU256 []).toNat = 0 from rfl, show (Bytes.toU256 [32]).toNat = 32 from rfl,
    show (Bytes.toU256 [64]).toNat = 0x40 from rfl] at hst hm
  have f1 := fmp.scratch tok (Bytes.toU256 [7])
  generalize (M.write 0 tok.toBytes).write 32 (Bytes.toU256 [7]).toBytes = M1 at hm f1 hst
  obtain ⟨lo, hi⟩ := f1
  generalize M1.wordAt 0x40 = Q at hst hm lo hi
  have e : ∀ c : U256, c.toNat < 2 ^ 128 → (Q + c).toNat = Q.toNat + c.toNat :=
    fun c hc' => toNat_add_lt128 (by omega) hc'
  obtain ⟨M2, hm, sel, len⟩ : ∃ M2, nx.start.state.memory.ByteEq M2 ∧
      M2.byteAt (Q.toNat + 32) = 0xd8 ∧ M2.wordAt Q.toNat = Bytes.toU256 [100] := by
    refine ⟨_, hm, ?_, Memory.wordAt_write_self _ _ _⟩
    rw [Memory.byteAt_write_of_ge (by simp only [U256.length_toBytes]; omega)]
    repeat rw [Memory.byteAt_write_of_lt (by rw [e _ (by decide)]; simp only [c36, c68, c100]; omega)]
    rw [Memory.byteAt_write_in (by rw [e _ (by decide), c32]) (by rw [e _ (by decide), c32, U256.length_toBytes]; omega),
      e _ (by decide), c32, Nat.sub_self]
    decide
  clear * - rules hNotify hs hc hst hm hw k lo hi sel len
  refine cpsPre_enterCall (fun _ _ _ h => TailWalk.irr h) (show cert.prog[118]? = some t_06ae_c118 from rfl) hs hc hst hm hw ?_
  intro nx ek' hs hc hst hm hw cont
  refine allocE hs hc hst hm hw ?_
  intro mid n same hc hst hm hw above bound
  have hs := cont mid same
  obtain ⟨M3, hm, sel, len, f2⟩ : ∃ M3, mid.start.state.memory.ByteEq M3 ∧
      M3.byteAt (Q.toNat + 32) = 0xd8 ∧ M3.wordAt Q.toNat = Bytes.toU256 [100] ∧ FmpOk M3 := by
    refine ⟨_, hm, ?_, ?_, FmpOk.set (by omega) bound⟩
    · rw [Memory.byteAt_write_of_ge (by simp only [U256.length_toBytes]; omega), sel]
    · rw [Memory.wordAt_write_disjoint _ _ _ _ (Or.inl (by simp only [U256.length_toBytes]; omega)), len]
  clear * - rules hNotify hs hc hst hm hw k lo hi sel len f2
  refine TailWalk.irr (e := ek) ?_
  dsimp only [t_5a64_c149] at hs
  step_spine_all
  refine cpsPre_enterCall (fun _ _ _ h => TailWalk.irr h) (show cert.prog[170]? = some t_334b_c170 from rfl) hs hc hst hm hw ?_
  intro nx ek' hs hc hst hm hw cont
  dsimp only [t_334b_c170] at hs
  step_spine_all
  apply cpsPre_extcodesize hs hc hst hm hw
  intro nx _ hs hc hst hm hw
  refine TailWalk.irr (e := ek') ?_
  step_spine_all
  refine cpsPre_branch (R := R) hs hc hst hm hw ?_ ?_
  swap
  · intro nx _ hs _ _ _ _
    exact TailWalk.closed hs ⟨⟨_, _, quiet_checked, closed_checked, by decide +kernel⟩, by decide +kernel⟩
  intro nx _ hs hc hst hm hw
  clear * - rules hNotify hs hc hst hm hw k cont lo hi sel len f2
  dsimp only [t_3353_c170] at hs
  step_spine_all
  simp only [List.set] at hst
  rw [len] at hst
  apply cpsPre_gas hs hc hst hm hw
  intro nx _ hs hc hst hm hw
  refine TailWalk.irr (e := ek') ?_
  refine TailCall.call (G := G) (rules ▸ rfl) hs hc hst hm ?_ ?_
  · intro s sp data
    apply hNotify nx s sp
    rw [data, Memory.read_headD, ite_eq_right_of_eq_false _ _ (eq_false (by decide)),
      toNat_add_lt128 (by omega) (by decide), c32, sel]
  intro nx flag bytes hs hc hst blen hm
  have f3 : FmpOk (M3.write (Bytes.toU256 []).toNat bytes) := by
    rw [show (Bytes.toU256 []).toNat = 0 from rfl] at blen ⊢
    rw [FmpOk, Memory.wordAt_write_disjoint _ _ _ _ (Or.inl (by omega))]
    exact f2
  obtain ⟨M4, hm, f3⟩ : ∃ M4, nx.start.state.memory.ByteEq M4 ∧ FmpOk M4 := ⟨_, hm, f3⟩
  have hw : nx.start.state.world = nx.start.state.world := rfl
  clear * - hs hc hst hm hw k cont f3
  refine TailWalk.irr (e := ek') ?_
  step_spine_all
  refine cpsPre_ret (R := R) hs hc hst hm hw ?_
  intro mid same hc hst hm hw
  have hs := cont mid same
  refine TailWalk.irr (e := ek) ?_
  dsimp only [t_5a6a_c149] at hs
  step_spine_all
  refine cpsPre_branch (R := R) hs hc hst hm hw ?_ ?_
  · intro nx _ hs hc hst hm hw
    dsimp only [t_5a70_c149] at hs
    step_spine_all
    refine cpsPre_ret (R := R) hs hc hst hm hw ?_
    intro mid same hc hst hm _
    exact TailWalk.irr (k mid _ same hc hst hm f3)
  · intro nx _ hs _ _ _ _
    exact TailWalk.closed hs ⟨⟨_, _, quiet_checked, closed_checked, by decide +kernel⟩, by decide +kernel⟩

/-- **The tail at `0x57a1`, its two returned words**, the notification's obligation needed only
with a subscriber (the info word's low byte nonzero). -/
theorem tail70C {G : Frame.Run.Node → Spawn → Prop}
    {R : Frame.Run.Node → Option Frame.Run.Node → Prop} [TailWalk R] [TailCall G R]
    (rules : F.start.context.block.rules.stateGas = none)
    {a0 a1 a2 a3 a4 a5 info : U256}
    (hNotify : (Bytes.toU256 [255]).and info ≠ 0 → ∀ x s, nodeSpawn x = some s →
      s.child.message.context.calldata.headD 0 = 0xd8 → G x s) {rest : List U256} (fmp : FmpOk M)
    (hs : SFunc.RunPrefix cert nd t_57a1_c70 ek) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: info :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (k : ∀ mid (M' : Memory), ek = some mid → mid.start.context = F.start.context →
      mid.start.state.stack = a2 :: a5 :: rest → mid.start.state.memory.ByteEq M' → FmpOk M' →
      R mid none) :
    R nd ek := by
  dsimp only [t_57a1_c70] at hs
  step_spine_all
  refine cpsPre_branch (R := R) hs hc hst hm hw ?_ ?_
  · intro nx _ hs hc hst hm hw
    dsimp only [t_57ad_c70] at hs
    step_spine_all
    refine cpsPre_ret (R := R) hs hc hst hm hw ?_
    intro mid same hc hst hm _
    exact TailWalk.irr (k mid M same hc hst hm fmp)
  intro nx nz hs hc hst hm hw
  dsimp only [t_57b1_c70] at hs
  step_spine_all
  refine cpsPre_enterCall (fun _ _ _ h => TailWalk.irr h) (show cert.prog[149]? = some t_5a00_c149 from rfl) hs hc hst hm hw ?_
  intro nx ek' hs hc hst hm hw cont
  refine notify149 rules (hNotify nz) fmp hs hc hst hm hw ?_
  intro mid M' same hc hst hm f
  have hs := cont mid same
  have hw : mid.start.state.world = mid.start.state.world := rfl
  refine TailWalk.irr (e := ek) ?_
  dsimp only [t_02b5_c70] at hs
  step_spine_all
  refine cpsPre_ret (R := R) hs hc hst hm hw ?_
  intro mid same hc hst hm _
  exact TailWalk.irr (k mid _ same hc hst hm f)

/-- **The tail at `0x57a1`, its two returned words**: the third and the sixth of its stack. -/
theorem tail70R {G : Frame.Run.Node → Spawn → Prop}
    {R : Frame.Run.Node → Option Frame.Run.Node → Prop} [TailWalk R] [TailCall G R]
    (rules : F.start.context.block.rules.stateGas = none)
    (hNotify : ∀ x s, nodeSpawn x = some s → s.child.message.context.calldata.headD 0 = 0xd8 →
      G x s)
    {a0 a1 a2 a3 a4 a5 info : U256} {rest : List U256} (fmp : FmpOk M)
    (hs : SFunc.RunPrefix cert nd t_57a1_c70 ek) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: info :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (k : ∀ mid (M' : Memory), ek = some mid → mid.start.context = F.start.context →
      mid.start.state.stack = a2 :: a5 :: rest → mid.start.state.memory.ByteEq M' → FmpOk M' →
      R mid none) :
    R nd ek :=
  tail70C rules (fun _ => hNotify) fmp hs hc hst hm hw k

/-- **The helper's end at `0x57a1`**, with calls allowed since the check's node: with a subscriber
(the info word's low byte) it notifies it (`notify149`); then it returns its two words. -/
theorem tail70 (rules : F.start.context.block.rules.stateGas = none)
    (hNotify : ∀ x s, nodeSpawn x = some s → s.child.message.context.calldata.headD 0 = 0xd8 →
      C x s)
    {a0 a1 a2 a3 a4 a5 info : U256} {rest : List U256} (fmp : FmpOk M)
    (hs : SFunc.RunPrefix cert nd t_57a1_c70 ek) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: info :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (k : ∀ mid (v1 v2 : U256) (M' : Memory), ek = some mid → mid.start.context = F.start.context →
      mid.start.state.stack = v1 :: v2 :: rest → mid.start.state.memory.ByteEq M' → FmpOk M' →
      EAhead F g S C mid none) :
    EAhead F g S C nd ek :=
  tail70R rules hNotify fmp hs hc hst hm hw fun mid M' same hc hst hm f => k mid _ _ M' same hc hst hm f

end

/-! ### The helper -/

section

variable {F g : Frame.Run.Node} {S : Frame.Run.Node → Prop} {C : Frame.Run.Node → Spawn → Prop}
  {nd : Frame.Run.Node} {ek : Option Frame.Run.Node} {M : Memory} {W : World}

/-- **The liquidity change in the parameter words**: the word at `p + 0x40`. -/
structure LiqP (M : Memory) (p l : U256) : Prop where
  eq : M.wordAt (p.toNat + 64) = l

/-- A write at or above `p + 0x60` keeps `LiqP`. -/
theorem LiqP.write {M : Memory} {p l : U256} {j : Nat} {bs : Bytes} (h : LiqP M p l)
    (hj : p.toNat + 96 ≤ j) : LiqP (M.write j bs) p l :=
  ⟨by rw [Memory.wordAt_write_disjoint _ _ _ _ (Or.inr (by omega)), h.eq]⟩

/-- **The liquidity change in the call's data**: the call's eighth word (word `7`, at `q + 0xe4`). -/
structure LiqQ (M : Memory) (q l : U256) : Prop where
  eq : M.wordAt (q.toNat + 0xe4) = l

/-- The liquidity change's copy to `q + 0xe4` gives `LiqQ`. -/
theorem LiqQ.copy {M : Memory} {q l : U256} {j : Nat} (hj : j = q.toNat + 0xe4) :
    LiqQ (M.write j l.toBytes) q l := by
  subst hj
  exact ⟨Memory.wordAt_write_self _ _ _⟩

/-- A write at or above `q + 0x104` keeps `LiqQ`. -/
theorem LiqQ.write {M : Memory} {q l : U256} {j : Nat} {bs : Bytes} (h : LiqQ M q l)
    (hj : q.toNat + 0x104 ≤ j) : LiqQ (M.write j bs) q l :=
  ⟨by rw [Memory.wordAt_write_disjoint _ _ _ _ (Or.inr (by omega)), h.eq]⟩

/-- **What the call reads from `LiqQ`**: a read of at least `0x104` bytes at `q` carries `l` as its
word `7`. -/
theorem LiqQ.calldata {M : Memory} {q l : U256} {n : Nat} (h : LiqQ M q l) (hn : 0x104 ≤ n) :
    calldataWord (M.read q.toNat n).1 7 = l.toNat := by
  rw [calldataWord_of_read _ 7 (by omega), show q.toNat + (4 + 32 * 7) = q.toNat + 0xe4 from rfl, h.eq]

/-- **The tick range in the parameter words**: the words at `p` and `p + 0x20`. -/
structure TickP (M : Memory) (p t0 t1 : U256) : Prop where
  lo : M.wordAt p.toNat = t0
  hi : M.wordAt (p.toNat + 32) = t1

/-- A write at or above `p + 0x40` keeps `TickP`. -/
theorem TickP.write {M : Memory} {p t0 t1 : U256} {j : Nat} {bs : Bytes} (h : TickP M p t0 t1)
    (hj : p.toNat + 64 ≤ j) : TickP (M.write j bs) p t0 t1 :=
  ⟨by rw [Memory.wordAt_write_disjoint _ _ _ _ (Or.inr (by omega)), h.lo],
    by rw [Memory.wordAt_write_disjoint _ _ _ _ (Or.inr (by omega)), h.hi]⟩

/-- **The tick range in the call's data**: the call's words `5` and `6` (at `q + 0xa4`, `q + 0xc4`). -/
structure TickQ (M : Memory) (q t0 t1 : U256) : Prop where
  lo : M.wordAt (q.toNat + 0xa4) = t0
  hi : M.wordAt (q.toNat + 0xc4) = t1

/-- A write at or above `q + 0xe4` keeps `TickQ`. -/
theorem TickQ.write {M : Memory} {q t0 t1 : U256} {j : Nat} {bs : Bytes} (h : TickQ M q t0 t1)
    (hj : q.toNat + 0xe4 ≤ j) : TickQ (M.write j bs) q t0 t1 :=
  ⟨by rw [Memory.wordAt_write_disjoint _ _ _ _ (Or.inr (by omega)), h.lo],
    by rw [Memory.wordAt_write_disjoint _ _ _ _ (Or.inr (by omega)), h.hi]⟩

/-- **What the call reads from `TickQ`**: a read of at least `0xe4` bytes at `q` carries `t0` and
`t1` as its words `5` and `6`. -/
theorem TickQ.calldata {M : Memory} {q t0 t1 : U256} {n : Nat} (h : TickQ M q t0 t1) (hn : 0xe4 ≤ n) :
    calldataWord (M.read q.toNat n).1 5 = t0.toNat ∧ calldataWord (M.read q.toNat n).1 6 = t1.toNat := by
  rw [calldataWord_of_read _ 5 (by omega), calldataWord_of_read _ 6 (by omega),
    show q.toNat + (4 + 32 * 5) = q.toNat + 0xa4 from rfl, show q.toNat + (4 + 32 * 6) = q.toNat + 0xc4 from rfl,
    h.lo, h.hi]
  exact ⟨rfl, rfl⟩

/-- **The hook data's length in the call's data**: the call's word `10` (at `q + 0x144`). -/
structure LenQ (M : Memory) (q n : U256) : Prop where
  eq : M.wordAt (q.toNat + 0x144) = n

/-- The length's write to `q + 0x144` gives `LenQ`. -/
theorem LenQ.copy {M : Memory} {q n : U256} {j : Nat} (hj : j = q.toNat + 0x144) :
    LenQ (M.write j n.toBytes) q n := by
  subst hj
  exact ⟨Memory.wordAt_write_self _ _ _⟩

/-- A write at or above `q + 0x164` keeps `LenQ`. -/
theorem LenQ.write {M : Memory} {q n : U256} {j : Nat} {bs : Bytes} (h : LenQ M q n)
    (hj : q.toNat + 0x164 ≤ j) : LenQ (M.write j bs) q n :=
  ⟨by rw [Memory.wordAt_write_disjoint _ _ _ _ (Or.inr (by omega)), h.eq]⟩

/-- **What the call reads from `LenQ`**: a read of at least `0x164` bytes at `q` carries `n` as its
word `10`. -/
theorem LenQ.calldata {M : Memory} {q n : U256} {m : Nat} (h : LenQ M q n) (hm : 0x164 ≤ m) :
    calldataWord (M.read q.toNat m).1 10 = n.toNat := by
  rw [calldataWord_of_read _ 10 (by omega), show q.toNat + (4 + 32 * 10) = q.toNat + 0x144 from rfl, h.eq]

/-- **The hook data's bytes in the call's data**: the bytes `d` at `q + 0x164`. -/
structure DataQ (M : Memory) (q : U256) (d : Bytes) : Prop where
  eq : (M.read (q.toNat + 0x164) d.length).1 = d

/-- The bytes' copy to `q + 0x164` gives `DataQ`. -/
theorem DataQ.copy {M : Memory} {q : U256} {d : Bytes} {j : Nat} (hj : j = q.toNat + 0x164) :
    DataQ (M.write j d) q d := by
  subst hj
  exact ⟨Memory.read_write_exact _ _ _⟩

/-- A write at or above the bytes' end keeps `DataQ`. -/
theorem DataQ.write {M : Memory} {q : U256} {d : Bytes} {j : Nat} {bs : Bytes} (h : DataQ M q d)
    (hj : q.toNat + 0x164 + d.length ≤ j) : DataQ (M.write j bs) q d :=
  ⟨by rw [Memory.read_write_above _ _ hj, h.eq]⟩

/-- **What the call reads from `DataQ`**: a read at `q` reaching past the bytes carries them at its
byte `0x164`. -/
theorem DataQ.calldata {M : Memory} {q : U256} {d : Bytes} {m : Nat} (h : DataQ M q d)
    (hm : 0x164 + d.length ≤ m) : ((M.read q.toNat m).1.drop 0x164).take d.length = d := by
  have split : (M.read q.toNat m).1 = (M.read q.toNat 0x164).1 ++
      ((M.read (q.toNat + 0x164) d.length).1 ++
        (M.read (q.toNat + 0x164 + d.length) (m - (0x164 + d.length))).1) := by
    rw [← Memory.read_append, ← Memory.read_append, show 0x164 + (d.length + (m - (0x164 + d.length))) = m
      from by omega]
  rw [split, List.drop_left' (Memory.read_length _ _ _), h.eq, List.take_left]

/-! #### The call's data, every byte -/

/-- A word write elsewhere keeps a word. -/
theorem wordAt_write_ne (m : Memory) {i j : Nat} (v : U256) (h : i + 32 ≤ j ∨ j + 32 ≤ i) :
    (m.write j v.toBytes).wordAt i = m.wordAt i :=
  Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; omega)

/-- **Words laid at `a + 32 i` read back as their bytes.** -/
theorem read_words (M : Memory) : ∀ (ws : List U256) (a : Nat),
    (∀ i (h : i < ws.length), M.wordAt (a + 32 * i) = ws[i]) →
    (M.read a (32 * ws.length)).1 = (ws.map U256.toBytes).flatten
  | [], a, _ => List.eq_nil_of_length_eq_zero (Memory.read_length _ _ _)
  | w :: ws, a, h => by
    have h0 := h 0 (by simp only [List.length_cons]; omega)
    rw [Nat.mul_zero, Nat.add_zero] at h0
    rw [List.length_cons, Nat.mul_succ, Nat.add_comm (32 * _) 32, Memory.read_append,
      Memory.read_wordAt_bytes, h0, read_words M ws (a + 32) (fun i hi => by
        have hi' := h (i + 1) (by simp only [List.length_cons]; omega)
        rw [show a + 32 * (i + 1) = a + 32 + 32 * i by omega] at hi'
        exact hi'), List.map_cons, List.flatten_cons]
    rfl

/-- **The bytes of the manager's `modifyLiquidity` call**, as `_modifyLiquidity` encodes them: the
selector, the five pool-key words `key`, the ticks `t0`, `t1`, the liquidity change `l`, the salt
`s`, the hook data's offset `0x140`, its length, the hook data `d` and zero padding to a word. -/
def callBytes (key : List U256) (t0 t1 l s : U256) (d : Bytes) : Bytes :=
  selBytes ++ ((key ++ [t0, t1, l, s, Bytes.toU256 [1, 64]]).map U256.toBytes).flatten ++
    (Nat.toU256 d.length).toBytes ++ d ++ List.replicate ((32 - d.length % 32) % 32) 0

/-- A tick word of the call: `SIGNEXTEND 2` twice of the record word `I` shifted right by `sh`. -/
def tickWord (I : U256) (sh : Nat) : U256 :=
  (Bytes.toU256 [2]).signextend ((Bytes.toU256 [2]).signextend (I >>> sh))

/-- The address mask `2^160 - 1`, as the encoder at `0x43f9` computes it. -/
def mask160 : U256 := Bytes.toU256 [1] <<< (Bytes.toU256 [160]).toNat - Bytes.toU256 [1]

/-- **The pool-key words the encoder at `0x43f9` writes from the key in memory at `kp`**: the two
currencies and the hook masked to addresses, the fee to 24 bits, the tick spacing sign-extended. -/
def keyAt (M : Memory) (kp : U256) : List U256 :=
  [(M.wordAt kp.toNat).and mask160, (M.wordAt (kp.toNat + 32)).and mask160,
    (M.wordAt (kp.toNat + 64)).and (Bytes.toU256 [255, 255, 255]),
    (Bytes.toU256 [2]).signextend (M.wordAt (kp.toNat + 96)), (M.wordAt (kp.toNat + 128)).and mask160]

/-- **The pool key in memory at `kp` lies below the free pointer**, above the scratch words. -/
def KeyBelow (M : Memory) (kp : U256) : Prop :=
  0x60 ≤ kp.toNat ∧ kp.toNat + 0xa0 ≤ (M.wordAt 0x40).toNat

/-- **The pool-key words of the call, from the running account's storage `st`**: the encoder's words
(`keyAt`) of the key the position read at `0x2669` lays from the three storage words at the record
`info`'s key slot (`PosKeyMem`). -/
def keyWords (st : U256 → U256) (info : U256) : List U256 :=
  [((st (keySlot info)).and mask160).and mask160,
    ((st (keySlot info + Bytes.toU256 [1])).and mask160).and mask160,
    (((st (keySlot info + Bytes.toU256 [1])) >>> (Bytes.toU256 [160]).toNat).and
      (Bytes.toU256 [255, 255, 255])).and (Bytes.toU256 [255, 255, 255]),
    (Bytes.toU256 [2]).signextend ((Bytes.toU256 [2]).signextend ((Bytes.toU256 [2]).signextend
      ((st (keySlot info + Bytes.toU256 [1])) >>> (Bytes.toU256 [184]).toNat))),
    (mask160.and (mask160.and (st (keySlot info + Bytes.toU256 [2])))).and mask160]

/-- The encoder's words of the key the position read lays are `keyWords`. -/
theorem keyAt_posKeyMem {M : Memory} {x info : U256} {st : U256 → U256} (h : PosKeyMem M x st info) :
    keyAt M x = keyWords st info := by
  unfold keyAt keyWords
  rw [h.w0, h.w1, h.w2, h.w3, h.w4]
  rfl

/-- **The bytes of the increase's or decrease's call for token `t`, from the running account's
storage `st`**: `callBytes` over the key words filed under the token's record (`keyWords`), the
record's two ticks, the liquidity change `liq`, the token as salt and the hook data `d`. -/
def posmCall (st : U256 → U256) (t liq : U256) (d : Bytes) : Bytes :=
  callBytes (keyWords st (st (keccakTwoWords t (Bytes.toU256 [9]))))
    (tickWord (st (keccakTwoWords t (Bytes.toU256 [9]))) (Bytes.toU256 [8]).toNat)
    (tickWord (st (keccakTwoWords t (Bytes.toU256 [9]))) (Bytes.toU256 [32]).toNat) liq t d

/-- **The node of `F` where the position read at `0x2669` starts, for token `t`**: on `F`'s spine,
in `F`'s context, with `t` on top of the stack. The increase's and decrease's call reads its key and
ticks from the storage of this node's world (`posmCall`). -/
def PosmKeyAt (F y : Frame.Run.Node) (t : U256) : Prop :=
  y ∈ Frame.Run.spine F.run ∧ y.start.pc = 0x2669 ∧ y.start.context = F.start.context ∧
    y.start.state.stack.head? = some t

/-- A word write at or above `kp + 0xa0`, or in the words `0x40`–`0x5f`, keeps `keyAt`. -/
theorem keyAt_write {M : Memory} {kp : U256} {j : Nat} (v : U256) (hk : 0x60 ≤ kp.toNat)
    (hj : kp.toNat + 0xa0 ≤ j ∨ j + 32 ≤ 0x60) : keyAt (M.write j v.toBytes) kp = keyAt M kp := by
  unfold keyAt
  rw [wordAt_write_ne _ _ (by omega), wordAt_write_ne _ _ (by omega), wordAt_write_ne _ _ (by omega),
    wordAt_write_ne _ _ (by omega), wordAt_write_ne _ _ (by omega)]

/-- **The pool-key words in the call's data**: words `0`–`4` (at `q + 4`). -/
structure KeyQ (M : Memory) (q : U256) (key : List U256) : Prop where
  len : key.length = 5
  eq : ∀ i (h : i < key.length), M.wordAt (q.toNat + 4 + 32 * i) = key[i]

/-- A word write read back where it was written. -/
theorem wordAt_write_eq (m : Memory) {i j : Nat} (v : U256) (h : i = j) :
    (m.write j v.toBytes).wordAt i = v := by
  subst h
  exact Memory.wordAt_write_self _ _ _

/-- The `n` words of memory from `a`. -/
def wordsAt (M : Memory) (a n : Nat) : List U256 := (List.range n).map fun i => M.wordAt (a + 32 * i)

/-- The five words at `q + 4` are the key words of `KeyQ`. -/
theorem KeyQ.self (M : Memory) (q : U256) : KeyQ M q (wordsAt M (q.toNat + 4) 5) :=
  ⟨by simp only [wordsAt, List.length_map, List.length_range], fun i hi => by
    simp only [wordsAt, List.getElem_map, List.getElem_range]⟩

/-- `KeyQ` fixes the key words. -/
theorem KeyQ.eq_wordsAt {M : Memory} {q : U256} {key : List U256} (h : KeyQ M q key) :
    key = wordsAt M (q.toNat + 4) 5 := by
  apply List.ext_getElem (by simp only [h.len, wordsAt, List.length_map, List.length_range])
  intro i h1 _
  rw [← h.eq i h1]
  simp only [wordsAt, List.getElem_map, List.getElem_range]

/-- A write at or above `q + 0xa4` keeps `KeyQ`. -/
theorem KeyQ.write {M : Memory} {q : U256} {key : List U256} {j : Nat} {bs : Bytes} (h : KeyQ M q key)
    (hj : q.toNat + 0xa4 ≤ j) : KeyQ (M.write j bs) q key :=
  ⟨h.len, fun i hi => by
    rw [Memory.wordAt_write_disjoint _ _ _ _ (Or.inr (by have := h.len; omega)), h.eq]⟩

/-- **The hook data's offset in the call's data**: word `9` (at `q + 0x124`) is `0x140`. -/
structure OffQ (M : Memory) (q : U256) : Prop where
  eq : M.wordAt (q.toNat + 0x124) = Bytes.toU256 [1, 64]

/-- A write at or above `q + 0x144` keeps `OffQ`. -/
theorem OffQ.write {M : Memory} {q : U256} {j : Nat} {bs : Bytes} (h : OffQ M q)
    (hj : q.toNat + 0x144 ≤ j) : OffQ (M.write j bs) q :=
  ⟨by rw [Memory.wordAt_write_disjoint _ _ _ _ (Or.inr (by omega)), h.eq]⟩

/-- **The zero word after the hook data** (at `q + 0x164 + n`). -/
structure PadQ (M : Memory) (q : U256) (n : Nat) : Prop where
  eq : (M.read (q.toNat + 0x164 + n) 32).1 = List.replicate 32 0

/-- The zero word's write gives `PadQ`. -/
theorem PadQ.zero {M : Memory} {q : U256} {n j : Nat} (hj : j = q.toNat + 0x164 + n) :
    PadQ (M.write j (Bytes.toU256 []).toBytes) q n := by
  subst hj
  exact ⟨(Memory.read_write_exact M _ (Bytes.toU256 []).toBytes).trans (by decide)⟩

/-- **The call's data, every byte**: a read at `q` of `0x164` bytes and the hook data rounded up to a
word, over the selector, the key words, the ticks, the liquidity change, the salt, the offset, the
length `n`, the hook data and the zero word after it, is `callBytes`. -/
theorem read_callBytes {M : Memory} {q : U256} {key : List U256} {t0 t1 l s n : U256} {d : Bytes}
    (sel : (M.read q.toNat 4).1 = selBytes) (kq : KeyQ M q key) (tq : TickQ M q t0 t1)
    (lq : LiqQ M q l) (w8 : M.wordAt (q.toNat + 0x104) = s) (oq : OffQ M q) (ln : LenQ M q n)
    (dq : DataQ M q d) (dn : d.length = n.toNat) (pq : PadQ M q n.toNat) :
    (M.read q.toNat (0x164 + 32 * ((n.toNat + 31) / 32))).1 = callBytes key t0 t1 l s d := by
  obtain ⟨klen, kw⟩ := kq
  match key, klen, kw with
  | [k0, k1, k2, k3, k4], _, kw =>
  have hw : ∀ i (h : i < [k0, k1, k2, k3, k4, t0, t1, l, s, Bytes.toU256 [1, 64], n].length),
      M.wordAt (q.toNat + 4 + 32 * i) = [k0, k1, k2, k3, k4, t0, t1, l, s, Bytes.toU256 [1, 64], n][i] := by
    intro i hi
    match i, hi with
    | 0, _ => exact kw 0 (by simp only [List.length_cons, List.length_nil]; omega)
    | 1, _ => exact kw 1 (by simp only [List.length_cons, List.length_nil]; omega)
    | 2, _ => exact kw 2 (by simp only [List.length_cons, List.length_nil]; omega)
    | 3, _ => exact kw 3 (by simp only [List.length_cons, List.length_nil]; omega)
    | 4, _ => exact kw 4 (by simp only [List.length_cons, List.length_nil]; omega)
    | 5, _ => rw [show q.toNat + 4 + 32 * 5 = q.toNat + 0xa4 by omega]; exact tq.lo
    | 6, _ => rw [show q.toNat + 4 + 32 * 6 = q.toNat + 0xc4 by omega]; exact tq.hi
    | 7, _ => rw [show q.toNat + 4 + 32 * 7 = q.toNat + 0xe4 by omega]; exact lq.eq
    | 8, _ => rw [show q.toNat + 4 + 32 * 8 = q.toNat + 0x104 by omega]; exact w8
    | 9, _ => rw [show q.toNat + 4 + 32 * 9 = q.toNat + 0x124 by omega]; exact oq.eq
    | 10, _ => rw [show q.toNat + 4 + 32 * 10 = q.toNat + 0x144 by omega]; exact ln.eq
  have words := read_words M _ (q.toNat + 4) hw
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd] at words
  have hn : n = Nat.toU256 d.length := by rw [dn, toU256_toNat]
  have hp : (32 - d.length % 32) % 32 ≤ 32 := by omega
  have pad : (M.read (q.toNat + 0x164 + d.length) ((32 - d.length % 32) % 32)).1 =
      List.replicate ((32 - d.length % 32) % 32) 0 := by
    have split := Memory.read_append M (q.toNat + 0x164 + d.length) ((32 - d.length % 32) % 32)
      (32 - (32 - d.length % 32) % 32)
    rw [Nat.add_sub_cancel' hp, dn, pq.eq] at split
    rw [dn]
    have e := congrArg (List.take ((32 - n.toNat % 32) % 32)) split
    rw [List.take_left' (Memory.read_length _ _ _), List.take_replicate,
      Nat.min_eq_left (by omega)] at e
    exact e.symm
  rw [show 0x164 + 32 * ((n.toNat + 31) / 32) =
      4 + (32 * 11 + (d.length + (32 - d.length % 32) % 32)) by omega,
    Memory.read_append, Memory.read_append, Memory.read_append, sel, words,
    show q.toNat + 4 + 32 * 11 = q.toNat + 0x164 by omega, dq.eq, pad]
  unfold callBytes
  rw [hn]
  simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.cons_append,
    List.nil_append, List.append_nil, List.append_assoc]

/-- The reply-size check `64 > returndatasize` failed: the reply has at least 64 bytes. -/
theorem le_of_gtCheck_64 {n : Nat} (h : (Bytes.toU256 [64]).gtCheck (Nat.toU256 n) = 0) : 64 ≤ n := by
  have h' := U256.gtCheck_eq_zero_iff.mp h
  refine Nat.le_of_not_lt fun hlt => h' (U256.lt_of_toNat_lt_toNat ?_)
  rw [U256.toNat_toU256, Nat.lowBits_eq, Nat.mod_eq_of_lt (by omega),
    show (Bytes.toU256 [64]).toNat = 64 by decide]
  exact hlt

/-- The reply-size check `64 > returndatasize` held: the size word is below 64. -/
theorem lt_of_gtCheck_64 {n : Nat} (h : (Bytes.toU256 [64]).gtCheck (Nat.toU256 n) ≠ 0) :
    (Nat.toU256 n).toNat < 64 := by
  refine Nat.lt_of_not_le fun hle => h (U256.gtCheck_eq_zero_of_toNat_le ?_)
  rw [show (Bytes.toU256 [64]).toNat = 64 by decide]
  exact hle

/-- The reply's first word, copied to `Q` and left there by the free-pointer bump. -/
theorem reply_word0 (M : Memory) (Q n : U256) (out : Bytes) (hq : 0x80 ≤ Q.toNat) (long : 64 ≤ out.length) :
    ((M.write Q.toNat (out.take (Bytes.toU256 [64]).toNat)).write 64 n.toBytes).wordAt Q.toNat =
      Bytes.toU256 (out.take 32) := by
  rw [Memory.wordAt_write_disjoint _ _ _ _ (Or.inl (by rw [U256.length_toBytes]; omega)), Memory.wordAt,
    Memory.read_write_take _ _ _ _ (by
      rw [List.length_take, show (Bytes.toU256 [64]).toNat = 64 by decide]; omega), List.take_take]
  rfl

/-- The reply's second word, copied to `Q + 32` and left there by the free-pointer bump. -/
theorem reply_word1 (M : Memory) (Q n : U256) (out : Bytes) (hq : 0x80 ≤ Q.toNat) (hq' : Q.toNat < 2 ^ 64)
    (long : 64 ≤ out.length) :
    ((M.write Q.toNat (out.take (Bytes.toU256 [64]).toNat)).write 64 n.toBytes).wordAt
        (Q + Bytes.toU256 [32]).toNat = Bytes.toU256 ((out.drop 32).take 32) := by
  have h32 : (Q + Bytes.toU256 [32]).toNat = Q.toNat + 32 := by
    rw [toNat_add_lt128 (by omega) (by decide), show (Bytes.toU256 [32]).toNat = 32 by decide]
  have hl : (out.take (Bytes.toU256 [64]).toNat).length = 64 := by
    rw [List.length_take, show (Bytes.toU256 [64]).toNat = 64 by decide]; omega
  rw [h32, Memory.wordAt_write_disjoint _ _ _ _ (Or.inl (by rw [U256.length_toBytes]; omega)), Memory.wordAt]
  have := Memory.read_write_drop M Q.toNat 32 (out.take (Bytes.toU256 [64]).toNat) (by omega)
  rw [hl] at this
  rw [this, List.drop_take, show (Bytes.toU256 [64]).toNat = 64 by decide]

/-- A reply shorter than 64 bytes fails decoder `311`'s signed size check. -/
theorem short_reply_reverts {Q x : U256} (hq : Q.toNat < 2 ^ 64) (hx : x.toNat < 64) :
    (Q + x - Q).sltCheck (Bytes.toU256 [64]) ≠ 0 := by
  have hadd : (Q + x).toNat = Q.toNat + x.toNat := toNat_add_lt128 (by omega) (by omega)
  have hsub : (Q + x - Q).toNat = x.toNat := by
    rw [PoolManager.toNat_sub_of_le (by omega), hadd]; omega
  refine U256.sltCheck_ne_zero_iff.mpr ?_
  rw [U256.toInt, U256.toInt, hsub, ite_eq_left (show x.toNat < 2 ^ 255 by omega),
    ite_eq_left (show (Bytes.toU256 [64]).toNat < 2 ^ 255 by decide),
    show (Bytes.toU256 [64]).toNat = 64 by decide]
  omega

/-- **The manager's reply to the liquidity call**: the call node `x`, after the check's node `g` with
only static calls between, spawned the manager's `modifyLiquidity` (liquidity word `neg`, salt `tok`,
hook data `hoff`/`hlen`), whose child succeeded with a reply `out` of at least 64 bytes; `v2` is the
reply's first word (the caller's delta) and `v1` its second (the fees accrued). -/
def ModReply (F g : Frame.Run.Node) (neg tok hoff hlen v1 v2 : U256) : Prop :=
  ∃ x s, ∃ out : Bytes, ∃ gl meter w sub trail, StaticPrefix g x ∧ nodeSpawn x = some s ∧
    calldataSelector s.child.message.context.calldata = V4.selModifyLiquidity ∧
    calldataWord s.child.message.context.calldata 7 = neg.toNat ∧
    calldataWord s.child.message.context.calldata 8 = tok.toNat ∧
    calldataWord s.child.message.context.calldata 10 = hlen.toNat ∧
    (s.child.message.context.calldata.drop 0x164).take hlen.toNat =
      F.start.context.calldata.sliceD hoff.toNat hlen.toNat 0 ∧
    s.result = .ok (.success out gl meter w sub trail) ∧ 64 ≤ out.length ∧
    v2 = Bytes.toU256 (out.take 32) ∧ v1 = Bytes.toU256 ((out.drop 32).take 32)

/-- **`Ends` over a `CALL`, keeping its reply**: as `SAhead.callR`, for `Ends`. -/
theorem _root_.Blanc.Lift.Ends.callR {F : Frame.Run.Node} {Q : Prop} {c : Cert} {nd : Frame.Run.Node} {f : SFunc} {endN : Option Frame.Run.Node}
    {ctx : CallContext} {mem : Memory} {gas target value ii size oi os : U256} {rest : List U256}
    (hn : ctx.block.rules.stateGas = none)
    (run : SFunc.RunPrefix c nd (.next (.message .call) f) endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = gas :: target :: value :: ii :: size :: oi :: os :: rest)
    (hm : nd.start.state.memory.ByteEq mem)
    (k : ∀ nx (flag : U256) (bytes out : Bytes), SFunc.RunPrefix c nx f endN →
      nx.start.context = ctx → nx.start.state.stack = flag :: rest → bytes.length ≤ os.toNat →
      nx.start.state.memory.ByteEq (mem.write oi.toNat bytes) →
      (flag ≠ 0 → bytes = out.take os.toNat ∧ ∃ s gasLeft meter sub trail, nodeSpawn nd = some s ∧
        s.child.message.context.calldata = (mem.read ii.toNat size.toNat).1 ∧
        s.result = .ok (.success out gasLeft meter nx.start.state.world sub trail)) →
      WithReply out (Ends F Q) nx endN) :
    Ends F Q nd endN := by
  cases run with
  | cut hop hpn => exact Ends.last hpn (not_finish_of_op hop (fun _ h => by cases h))
  | next hop step hpn _ tail =>
    obtain ⟨ctxEq, flag, bytes, out, st, len, window, rd, facts⟩ :=
      ReplyKit.call_next hn hop hpn step hc hst hm
    exact Ends.cons hpn (k _ flag bytes out tail ctxEq st len window facts rd)

/-- **The two words of the manager's reply to `s`**: the call succeeded with output `out` of at
least two words, `v2` its first word (the caller's balance delta) and `v1` its second (the fees). -/
def ReplyOf (s : Spawn) (v1 v2 : U256) : Prop :=
  ∃ out gasLeft meter w sub trail, s.result = .ok (.success out gasLeft meter w sub trail) ∧
    64 ≤ out.length ∧ v2 = Bytes.toU256 (out.take 32) ∧ v1 = Bytes.toU256 ((out.drop 32).take 32)

/-- The manager's reply to `s` fixes its two words. -/
theorem ReplyOf.unique {s : Spawn} {v1 v2 v1' v2' : U256} (h : ReplyOf s v1 v2)
    (h' : ReplyOf s v1' v2') : v1' = v1 ∧ v2' = v2 := by
  obtain ⟨out, _, _, _, _, _, r, _, e2, e1⟩ := h
  obtain ⟨out', _, _, _, _, _, r', _, e2', e1'⟩ := h'
  have same := r.symm.trans r'
  simp only [Except.ok.injEq, Frame.Result.success.injEq] at same
  obtain ⟨rfl, -⟩ := same
  exact ⟨e1'.trans e1.symm, e2'.trans e2.symm⟩

/-- **`_modifyLiquidity` after the manager's call at `0x5762`, over any tail walk**: on a zero
flag it reverts; otherwise it reads the reply `out` (a reply shorter than two words reverts),
decodes its two words and goes through the tail at `0x57a1` (its notification a call meeting `G`),
returning the reply's second word `v1` and first word `v2` with a valid free-memory pointer. The
notification's obligation is needed only with a subscriber.
`P` is what the caller knows of a successful call's reply. -/
theorem post5762C {G : Frame.Run.Node → Spawn → Prop}
    {R : Frame.Run.Node → Option Frame.Run.Node → Prop} [TailWalk R] [TailCall G R]
    (rules : F.start.context.block.rules.stateGas = none)
    {P : Bytes → Prop} {flag neg tok ret Q0 info : U256} {rest : List U256} {M10 : Memory}
    {bytes out : Bytes}
    (hNotify : (Bytes.toU256 [255]).and info ≠ 0 → ∀ x s, nodeSpawn x = some s →
      s.child.message.context.calldata.headD 0 = 0xd8 → G x s)
    (hs : SFunc.RunPrefix cert nd (.next (.plain (.swap 0)) (.next (.plain (.dup 1))
      (.next (.plain .iszero) (.next (.push [0x13, 0xc9] (by decide))
        (.branch t_5799_c295 t_13c9_c295))))) ek)
    (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = flag :: neg :: tok :: ret :: Q0 :: info :: rest)
    (hm : nd.start.state.memory.ByteEq (M10.write Q0.toNat bytes)) (hw : nd.start.state.world = W)
    (f1 : FmpOk (M10.write Q0.toNat bytes)) (q80 : 0x80 ≤ Q0.toNat) (q64 : Q0.toNat < 2 ^ 64)
    (reply : flag ≠ 0 → bytes = out.take (Bytes.toU256 [64]).toNat ∧ P out)
    (k : ∀ mid (v1 v2 : U256) (M' : Memory), ek = some mid → mid.start.context = F.start.context →
      mid.start.state.stack = v1 :: v2 :: rest → mid.start.state.memory.ByteEq M' → FmpOk M' →
      P out → 64 ≤ out.length → v2 = Bytes.toU256 (out.take 32) →
      v1 = Bytes.toU256 ((out.drop 32).take 32) → R mid none) :
    WithReply out R nd ek := by
  have : SpineStep fun nx {ek} => WithReply out R nx ek := inferInstanceAs (SpineStep (WithReply out R))
  have : SpineCut fun nx {ek} => WithReply out R nx ek := inferInstanceAs (SpineCut (WithReply out R))
  step_spine_all
  refine cpsPre_branch (R := WithReply out R) hs hc hst hm hw ?_ ?_
  swap
  · intro nx _ hs hc hst hm hw
    dsimp only [t_13c9_c295] at hs
    step_spine_all
    refine cpsPre_jump (show cert.prog[313]? = some t_23fe_c313 from rfl) hs hc hst hm hw ?_
    intro nx hs _ _ _ _
    exact WithReply.drop (TailWalk.closed hs ⟨⟨_, _, quiet_checked, closed_checked, by decide +kernel⟩, by decide +kernel⟩)
  intro nx hz hs hc hst hm hw
  have hflag : flag ≠ 0 := fun h => by rw [h] at hz; exact absurd hz (by decide)
  obtain ⟨hb, pout⟩ := reply hflag
  clear reply
  dsimp only [t_5799_c295] at hs
  step_spine_all
  refine cpsPre_branch (R := WithReply out R) hs hc hst hm hw ?_ ?_
  · intro nx hz' hs hc hst hm hw
    exact absurd hz' hflag
  intro nx _ hs hc hst hm hw
  simp only [List.set] at hst
  dsimp only [t_57ba_c295] at hs
  step_spine_all
  refine cpsPre_returndatasize_reply hs hc hst hm hw ?_
  intro nx hs hc hst hm hw
  step_spine_all
  refine cpsPre_branch (R := WithReply out R) hs hc hst hm hw ?_ ?_
  · intro nx hz2 hs hc hst hm hw
    have long : 64 ≤ out.length := le_of_gtCheck_64 hz2
    refine WithReply.drop ?_
    simp only [List.set] at hst
    dsimp only [t_57cd_c295] at hs
    step_spine_all
    refine cpsPre_enterCall (fun _ _ _ h => TailWalk.irr h) (show cert.prog[118]? = some t_06ae_c118 from rfl) hs hc hst hm hw ?_
    intro nx ek' hs hc hst hm hw cont
    refine allocE hs hc hst hm hw ?_
    intro mid n same hc hst hm hw above bound
    have hs := cont mid same
    have f2 : FmpOk ((M10.write Q0.toNat bytes).write 0x40 n.toBytes) := FmpOk.set (by omega) bound
    refine TailWalk.irr (e := ek) ?_
    dsimp only [t_4393_c295] at hs
    step_spine_all
    refine cpsPre_enterCall (fun _ _ _ h => TailWalk.irr h) (show cert.prog[311]? = some t_43e3_c311 from rfl) hs hc hst hm hw ?_
    intro nx ek' hs hc hst hm hw cont
    refine decode311R hs hc hst hm hw ?_
    intro mid same hc hst hm hw _
    have hs := cont mid same
    refine TailWalk.irr (e := ek) ?_
    dsimp only [t_57d6_c295] at hs
    step_spine_all
    refine cpsPre_jump (show cert.prog[70]? = some t_57a1_c70 from rfl) hs hc hst hm hw ?_
    intro nx hs hc hst hm hw
    simp only [List.set] at hst
    refine tail70C rules hNotify f2 hs hc hst hm hw ?_
    intro mid M' same hc hst hm f
    refine TailWalk.irr (k mid _ _ M' same hc hst hm f pout long ?_ ?_)
    · rw [hb]; exact reply_word0 _ _ _ _ q80 long
    · rw [hb]; exact reply_word1 _ _ _ _ q80 q64 long
  intro nx hz2 hs hc hst hm hw
  have short := lt_of_gtCheck_64 hz2
  simp only [List.set] at hst
  dsimp only [t_43a7_c295] at hs
  step_spine_all
  refine cpsPre_returndatasize_reply hs hc hst hm hw ?_
  intro nx hs hc hst hm hw
  refine WithReply.drop ?_
  step_spine_all
  refine cpsPre_enterCall (fun _ _ _ h => TailWalk.irr h) (show cert.prog[312]? = some t_4389_c312 from rfl) hs hc hst hm hw ?_
  intro nx ek' hs hc hst hm hw cont
  dsimp only [t_4389_c312] at hs
  step_spine_all
  refine cpsPre_enterCall (fun _ _ _ h => TailWalk.irr h) (show cert.prog[118]? = some t_06ae_c118 from rfl) hs hc hst hm hw ?_
  intro nx ek'' hs hc hst hm hw cont'
  refine allocE hs hc hst hm hw ?_
  intro mid n same hc hst hm hw above bound
  have hs := cont' mid same
  refine TailWalk.irr (e := ek') ?_
  dsimp only [t_4393_c312] at hs
  step_spine_all
  refine cpsPre_jump (show cert.prog[311]? = some t_43e3_c311 from rfl) hs hc hst hm hw ?_
  intro nx hs hc hst hm hw
  refine decode311R hs hc hst hm hw ?_
  intro mid _ _ _ _ _ hz3
  exact absurd hz3 (short_reply_reverts q64 short)

/-- **`_modifyLiquidity` after the manager's call at `0x5762`, over any tail walk** (`post5762C`
with the notification's obligation unconditional). -/
theorem post5762 {G : Frame.Run.Node → Spawn → Prop}
    {R : Frame.Run.Node → Option Frame.Run.Node → Prop} [TailWalk R] [TailCall G R]
    (rules : F.start.context.block.rules.stateGas = none)
    (hNotify : ∀ x s, nodeSpawn x = some s → s.child.message.context.calldata.headD 0 = 0xd8 →
      G x s)
    {P : Bytes → Prop} {flag neg tok ret Q0 info : U256} {rest : List U256} {M10 : Memory}
    {bytes out : Bytes}
    (hs : SFunc.RunPrefix cert nd (.next (.plain (.swap 0)) (.next (.plain (.dup 1))
      (.next (.plain .iszero) (.next (.push [0x13, 0xc9] (by decide))
        (.branch t_5799_c295 t_13c9_c295))))) ek)
    (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = flag :: neg :: tok :: ret :: Q0 :: info :: rest)
    (hm : nd.start.state.memory.ByteEq (M10.write Q0.toNat bytes)) (hw : nd.start.state.world = W)
    (f1 : FmpOk (M10.write Q0.toNat bytes)) (q80 : 0x80 ≤ Q0.toNat) (q64 : Q0.toNat < 2 ^ 64)
    (reply : flag ≠ 0 → bytes = out.take (Bytes.toU256 [64]).toNat ∧ P out)
    (k : ∀ mid (v1 v2 : U256) (M' : Memory), ek = some mid → mid.start.context = F.start.context →
      mid.start.state.stack = v1 :: v2 :: rest → mid.start.state.memory.ByteEq M' → FmpOk M' →
      P out → 64 ≤ out.length → v2 = Bytes.toU256 (out.take 32) →
      v1 = Bytes.toU256 ((out.drop 32).take 32) → R mid none) :
    WithReply out R nd ek :=
  post5762C rules hs hc hst hm hw f1 q80 q64 reply k (hNotify := fun _ => hNotify)

/-- **`_modifyLiquidity` at `0x56fc`, with every byte of its call to the manager** (`modify295G`'s
walk): `hCall` also gets the call's data as `callBytes` over key words that, when the pool key in
memory at `kp` lies below the free pointer (`KeyBelow`), are the encoder's words of that key
(`keyAt`), the ticks of the record word `info`, the liquidity change `neg`, the salt `tok` and the
hook data; the notification's obligation is needed only with a subscriber (`info`'s low byte). -/
theorem modify295P (rules : F.start.context.block.rules.stateGas = none)
    {info kp neg tok hoff hlen ret : U256} {rest : List U256}
    (hCall : ∀ x s, Frame.Run.spine g.run <:+ Frame.Run.spine F.run → StaticPrefix g x →
      nodeSpawn x = some s → calldataSelector s.child.message.context.calldata = V4.selModifyLiquidity →
      calldataWord s.child.message.context.calldata 7 = neg.toNat →
      calldataWord s.child.message.context.calldata 8 = tok.toNat →
      calldataWord s.child.message.context.calldata 10 = hlen.toNat →
      (s.child.message.context.calldata.drop 0x164).take hlen.toNat =
        F.start.context.calldata.sliceD hoff.toNat hlen.toNat 0 →
      calldataWord s.child.message.context.calldata 5 = (tickWord info (Bytes.toU256 [8]).toNat).toNat →
      calldataWord s.child.message.context.calldata 6 = (tickWord info (Bytes.toU256 [32]).toNat).toNat →
      (∃ key, s.child.message.context.calldata = callBytes key (tickWord info (Bytes.toU256 [8]).toNat)
          (tickWord info (Bytes.toU256 [32]).toNat) neg tok (F.start.context.calldata.sliceD hoff.toNat hlen.toNat 0) ∧
        (KeyBelow M kp → key = keyAt M kp)) →
      (∀ Q, (∀ mid (v1 v2 : U256) (M' : Memory), ek = some mid → mid.start.context = F.start.context →
        mid.start.state.stack = v1 :: v2 :: rest → mid.start.state.memory.ByteEq M' → FmpOk M' →
        ReplyOf s v1 v2 → Ends F Q mid none) → Ends F Q x none) →
      (∀ (G : Frame.Run.Node → Spawn → Prop) (R : Frame.Run.Node → Option Frame.Run.Node → Prop)
        [TailWalk R] [TailCall G R],
        (∀ y t, nodeSpawn y = some t → t.child.message.context.calldata.headD 0 = 0xd8 → G y t) →
        (∀ mid (v1 v2 : U256) (M' : Memory), ek = some mid → mid.start.context = F.start.context →
          mid.start.state.stack = v1 :: v2 :: rest → mid.start.state.memory.ByteEq M' → FmpOk M' →
          ReplyOf s v1 v2 → R mid none) →
        ∀ nx, x.parentNext = some nx → R nx none) → C x s)
    (hNotify : (Bytes.toU256 [255]).and info ≠ 0 → ∀ x s, nodeSpawn x = some s → s.child.message.context.calldata.headD 0 = 0xd8 →
      C x s)
    (len : hlen.toNat < 2 ^ 64) (fmp : FmpOk M)
    (hs : SFunc.RunPrefix cert nd t_56fc_c295 ek) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = info :: kp :: neg :: tok :: hoff :: hlen :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (k : ∀ mid (v1 v2 : U256) (M' : Memory), ek = some mid → mid.start.context = F.start.context →
      mid.start.state.stack = v1 :: v2 :: rest → mid.start.state.memory.ByteEq M' → FmpOk M' →
      ModReply F g neg tok hoff hlen v1 v2 → EAhead F g S C mid none) :
    SAhead F g S C nd ek := by
  obtain ⟨lo, hi⟩ := fmp
  generalize hP : M.wordAt 0x40 = P at lo hi
  dsimp only [t_56fc_c295] at hs
  step_spine_all
  refine SAhead.enterCall (show cert.prog[309]? = some t_2409_c309 from rfl) hs hc hst hm hw ?_
  intro nx ek' _ _ hs hc hst hm hw cont
  dsimp only [t_2409_c309] at hs
  step_spine_all
  rw [show (Bytes.toU256 [64]).toNat = 0x40 from rfl, hP] at hst
  refine SAhead.enterCall (show cert.prog[118]? = some t_06ae_c118 from rfl) hs hc hst hm hw ?_
  intro nx ek'' _ _ hs hc hst hm hw cont'
  refine allocS hs hc hst hm hw ?_
  intro mid Q0 same hc hst hm hw above bound eq
  have hQ := alloc_four_words above eq
  have hs := cont' mid same
  clear cont' same eq above
  show SAhead F g S C mid ek'
  dsimp only [t_02b5_c309] at hs
  step_spine_all
  refine cpsPre_ret (R := SAhead F g S C) hs hc hst hm hw ?_
  intro mid same hc hst hm hw
  have hs := cont mid same
  obtain ⟨M1, hm, e40, e1⟩ : ∃ M1, mid.start.state.memory.ByteEq M1 ∧ M1.wordAt 0x40 = Q0 ∧
      (KeyBelow M kp → keyAt M1 kp = keyAt M kp) :=
    ⟨_, hm, Memory.wordAt_write_self _ _ _, fun kb => keyAt_write _ kb.1 (Or.inr (by decide))⟩
  clear * - rules hCall hNotify len hs hc hst hm hw k lo hi hQ bound e40 e1 hP
  show SAhead F g S C mid ek
  dsimp only [t_570d_c295] at hs
  step_spine_all
  simp only [List.set] at hst
  rw [show (Bytes.toU256 [64]).toNat = 0x40 from rfl] at hst hm
  fmp_simp at hst
  fmp_simp at hm
  rw [e40] at hst hm
  have h96 : (P + Bytes.toU256 [96]).toNat = P.toNat + 96 := (fmp_add_ge lo hi (by decide)).2
  have h64 : (P + Bytes.toU256 [64]).toNat = P.toNat + 64 := (fmp_add_ge lo hi (by decide)).2
  have h32 : (P + Bytes.toU256 [32]).toNat = P.toNat + 32 := (fmp_add_ge lo hi (by decide)).2
  obtain ⟨M4, hm, pk, lq, tp, e4⟩ : ∃ M4, nx.start.state.memory.ByteEq M4 ∧ Packet M4 Q0 P tok ∧
      LiqP M4 P neg ∧ TickP M4 P ((Bytes.toU256 [2]).signextend (info >>> (Bytes.toU256 [8]).toNat))
        ((Bytes.toU256 [2]).signextend (info >>> (Bytes.toU256 [32]).toNat)) ∧
      (KeyBelow M kp → keyAt M4 kp = keyAt M kp) := by
    refine ⟨_, hm, ⟨selWord_read _ _, ?_, ?_⟩, ?_, ?_, ?_⟩
    · rw [Memory.wordAt_write_disjoint _ _ _ _ (Or.inr (by omega)), h96, Memory.wordAt_write_self]
    · rw [wordAt40_write_base _ (by omega)]
      fmp_simp
      exact e40
    · constructor
      rw [Memory.wordAt_write_disjoint _ _ _ _ (Or.inr (by omega)),
        Memory.wordAt_write_disjoint _ _ _ _ (Or.inr (by omega)), h64, Memory.wordAt_write_self]
    · constructor
      · rw [Memory.wordAt_write_disjoint _ _ _ _ (Or.inr (by omega)),
          Memory.wordAt_write_disjoint _ _ _ _ (Or.inr (by omega)),
          Memory.wordAt_write_disjoint _ _ _ _ (Or.inr (by omega)),
          Memory.wordAt_write_disjoint _ _ _ _ (Or.inr (by omega)), Memory.wordAt_write_self]
      · rw [Memory.wordAt_write_disjoint _ _ _ _ (Or.inr (by omega)),
          Memory.wordAt_write_disjoint _ _ _ _ (Or.inr (by omega)),
          Memory.wordAt_write_disjoint _ _ _ _ (Or.inr (by omega)), h32, Memory.wordAt_write_self]
    · intro kb
      have kP : kp.toNat + 0xa0 ≤ P.toNat := hP ▸ kb.2
      rw [keyAt_write _ kb.1 ?_, keyAt_write _ kb.1 ?_, keyAt_write _ kb.1 ?_, keyAt_write _ kb.1 ?_,
        keyAt_write _ kb.1 ?_, e1 kb]
      all_goals (left; omega)
  clear * - rules hCall hNotify len hs hc hst hm hw k lo hi hQ bound pk lq tp e4 hP
  have h4 : (Q0 + Bytes.toU256 [4]).toNat = Q0.toNat + 4 := toNat_add_small (by
    rw [show (Bytes.toU256 [4]).toNat = 4 from rfl]; omega)
  generalize Q0 + Bytes.toU256 [4] = Q at hst h4
  refine SAhead.enterCall (show cert.prog[310]? = some t_43f9_c310 from rfl) hs hc hst hm hw ?_
  intro nx ek' _ _ hs hc hst hm hw cont
  dsimp only [t_43f9_c310] at hs
  step_spine_all
  obtain ⟨M5, hm, pk, lq, tp, kq5⟩ : ∃ M5, nx.start.state.memory.ByteEq M5 ∧ Packet M5 Q0 P tok ∧
      LiqP M5 P neg ∧ TickP M5 P ((Bytes.toU256 [2]).signextend (info >>> (Bytes.toU256 [8]).toNat))
        ((Bytes.toU256 [2]).signextend (info >>> (Bytes.toU256 [32]).toNat)) ∧
      (KeyBelow M kp → KeyQ M5 Q0 (keyAt M kp)) := ⟨_, hm, by
    repeat (first | refine Packet.write ?_ hQ lo ?_ | exact pk)
    all_goals first | omega | (rw [toNat_add_lt128 (by omega) (by decide)]; omega), by
    repeat (first | refine LiqP.write ?_ ?_ | exact lq)
    all_goals first | omega | (rw [toNat_add_lt128 (by omega) (by decide)]; omega), by
    repeat (first | refine TickP.write ?_ ?_ | exact tp)
    all_goals first | omega | (rw [toNat_add_lt128 (by omega) (by decide)]; omega), by
    intro kb
    have kP : kp.toNat + 0xa0 ≤ P.toNat := hP ▸ kb.2
    have k32 : (kp + Bytes.toU256 [32]).toNat = kp.toNat + 32 := by
      rw [toNat_add_lt128 (by omega) (by decide), c32]
    have k64 : (kp + Bytes.toU256 [64]).toNat = kp.toNat + 64 := by
      rw [toNat_add_lt128 (by omega) (by decide), c64]
    have k96 : (kp + Bytes.toU256 [96]).toNat = kp.toNat + 96 := by
      rw [toNat_add_lt128 (by omega) (by decide), c96]
    have k128 : (kp + Bytes.toU256 [128]).toNat = kp.toNat + 128 := by
      rw [toNat_add_lt128 (by omega) (by decide), c128]
    have q32 : (Q + Bytes.toU256 [32]).toNat = Q0.toNat + 4 + 32 := by idx_arith
    have q64 : (Q + Bytes.toU256 [64]).toNat = Q0.toNat + 4 + 64 := by idx_arith
    have q96 : (Q + Bytes.toU256 [96]).toNat = Q0.toNat + 4 + 96 := by idx_arith
    have q128 : (Q + Bytes.toU256 [128]).toNat = Q0.toNat + 4 + 128 := by idx_arith
    rw [← e4 kb]
    simp only [k32, k64, k96, k128, q32, q64, q96, q128, h4]
    refine ⟨rfl, fun i hi => ?_⟩
    match i, hi with
    | 0, _ => simp (disch := omega) only [wordAt_write_ne, wordAt_write_eq]; rfl
    | 1, _ => simp (disch := omega) only [wordAt_write_ne, wordAt_write_eq]; rfl
    | 2, _ => simp (disch := omega) only [wordAt_write_ne, wordAt_write_eq]; rfl
    | 3, _ => simp (disch := omega) only [wordAt_write_ne, wordAt_write_eq]; rfl
    | 4, _ => simp (disch := omega) only [wordAt_write_ne, wordAt_write_eq]; rfl⟩
  have kc : KeyBelow M kp → wordsAt M5 (Q0.toNat + 4) 5 = keyAt M kp := fun kb => (kq5 kb).eq_wordsAt.symm
  have kq := KeyQ.self M5 Q0
  simp only [List.set] at hst
  clear * - rules hCall hNotify len hs hc hst hm hw k lo hi hQ bound pk lq h4 cont tp kq kc
  refine SAhead.enterCall (show cert.prog[318]? = some t_444a_c318 from rfl) hs hc hst hm hw ?_
  intro nx ek'' _ _ hs hc hst hm hw cont'
  dsimp only [t_444a_c318] at hs
  iterate 26 step_spine
  have t1v : ∀ a, (M5.write (Q + Bytes.toU256 [160]).toNat a).wordAt (P + Bytes.toU256 [32]).toNat =
      ((Bytes.toU256 [2]).signextend (info >>> (Bytes.toU256 [32]).toNat)) := by
    intro a
    rw [toNat_add_lt128 (x := P) (by omega) (by decide)]
    exact (tp.write (by idx_arith)).hi
  rw [tp.lo] at hst hm
  rw [t1v] at hst hm
  clear t1v
  have liqv : ∀ a b, ((M5.write (Q + Bytes.toU256 [160]).toNat a).write (Q + Bytes.toU256 [192]).toNat
      b).wordAt (P + Bytes.toU256 [64]).toNat = neg := by
    intro a b
    rw [toNat_add_lt128 (x := P) (by omega) (by decide)]
    exact ((lq.write (by idx_arith)).write (by idx_arith)).eq
  rw [liqv] at hst
  clear liqv
  have q160 : (Q + Bytes.toU256 [160]).toNat = Q0.toNat + 0xa4 := by idx_arith
  have q192 : (Q + Bytes.toU256 [192]).toNat = Q0.toNat + 0xc4 := by idx_arith
  obtain ⟨M6, hm, pk, lq, tq, kq⟩ : ∃ M6, nx.start.state.memory.ByteEq M6 ∧ Packet M6 Q0 P tok ∧
      LiqP M6 P neg ∧ TickQ M6 Q0 (tickWord info (Bytes.toU256 [8]).toNat)
        (tickWord info (Bytes.toU256 [32]).toNat) ∧ KeyQ M6 Q0 (wordsAt M5 (Q0.toNat + 4) 5) := ⟨_, hm, by
    repeat (first | refine Packet.write ?_ hQ lo ?_ | exact pk)
    all_goals omega, by
    repeat (first | refine LiqP.write ?_ ?_ | exact lq)
    all_goals omega, by
    constructor
    · rw [Memory.wordAt_write_disjoint _ _ _ _ (Or.inr (by omega)), ← q160, Memory.wordAt_write_self]
      rfl
    · rw [← q192, Memory.wordAt_write_self]
      rfl, by
    repeat (first | refine KeyQ.write ?_ ?_ | exact kq)
    all_goals omega⟩
  clear * - rules hCall hNotify len hs hc hst hm hw k lo hi hQ bound pk lq h4 cont cont' tq kq kc
  have : SpineStep (fun nx ek'' => SAhead F g S C nx ek'') := inferInstanceAs (SpineStep (SAhead F g S C))
  have : SpineCut (fun nx ek'' => SAhead F g S C nx ek'') := inferInstanceAs (SpineCut (SAhead F g S C))
  step_spine_all
  have salt : ∀ bs, (M6.write (Q + Bytes.toU256 [224]).toNat bs).wordAt (P + Bytes.toU256 [96]).toNat = tok := by
    intro bs
    rw [toNat_add_lt128 (x := P) (by omega) (by decide)]
    exact (pk.write (j := (Q + Bytes.toU256 [224]).toNat) (bs := bs) hQ lo
      (by rw [toNat_add_lt128 (by omega) (by decide)]; omega)).2.1
  rw [salt] at hm
  obtain ⟨M7, hm, pk, lq, tq, kq, oq⟩ : ∃ M7, nx.start.state.memory.ByteEq M7 ∧ Packet2 M7 Q0 tok ∧
      LiqQ M7 Q0 neg ∧ TickQ M7 Q0 (tickWord info (Bytes.toU256 [8]).toNat)
        (tickWord info (Bytes.toU256 [32]).toNat) ∧ KeyQ M7 Q0 (wordsAt M5 (Q0.toNat + 4) 5) ∧
      OffQ M7 Q0 := ⟨_, hm, by
    refine Packet2.write (Packet.copy (pk.write hQ lo ?_) lo hQ ?_) (by omega) ?_
    all_goals first | omega | idx_arith, by
    refine LiqQ.write (LiqQ.write (LiqQ.copy ?_) ?_) ?_
    all_goals first | omega | idx_arith, by
    repeat (first | refine TickQ.write ?_ ?_ | exact tq)
    all_goals first | omega | idx_arith, by
    repeat (first | refine KeyQ.write ?_ ?_ | exact kq)
    all_goals first | omega | idx_arith, ⟨wordAt_write_eq _ _ (by idx_arith)⟩⟩
  simp only [List.set] at hst
  clear * - rules hCall hNotify len hs hc hst hm hw k lo hi hQ bound pk lq h4 cont cont' tq kq kc oq
  refine cpsPre_jump (show cert.prog[166]? = some t_23c0_c166 from rfl) hs hc hst hm hw ?_
  intro nx hs hc hst hm hw
  dsimp only [t_23c0_c166] at hs
  step_spine_all
  simp only [List.set] at hst
  have hH : (Q + Bytes.toU256 [1, 64]).toNat = Q0.toNat + 0x144 := by
    rw [toNat_add_lt128 (by omega) (by decide), c1_64]
    omega
  generalize Q + Bytes.toU256 [1, 64] = H at hst hm hH
  obtain ⟨M8, hm, pk, lq, ln, tq, kq, oq⟩ : ∃ M8, nx.start.state.memory.ByteEq M8 ∧ Packet2 M8 Q0 tok ∧
      LiqQ M8 Q0 neg ∧ LenQ M8 Q0 hlen ∧ TickQ M8 Q0 (tickWord info (Bytes.toU256 [8]).toNat)
        (tickWord info (Bytes.toU256 [32]).toNat) ∧ KeyQ M8 Q0 (wordsAt M5 (Q0.toNat + 4) 5) ∧
      OffQ M8 Q0 :=
    ⟨_, hm, pk.write (by omega) (by omega), lq.write (by omega), LenQ.copy hH, tq.write (by omega),
      kq.write (by omega), oq.write (by omega)⟩
  have hH32 : (H + Bytes.toU256 [32]).toNat = Q0.toNat + 0x164 := by
    rw [toNat_add_lt128 (by omega) (by decide), c32]
    omega
  refine cpsPre_calldatacopy (R := SAhead F g S C) hs hc hst hm hw ?_
  intro nx hs hc hst hm hw
  obtain ⟨M9, hm, pk, lq, ln, dq, tq, kq, oq⟩ : ∃ M9, nx.start.state.memory.ByteEq M9 ∧ Packet2 M9 Q0 tok ∧
      LiqQ M9 Q0 neg ∧ LenQ M9 Q0 hlen ∧
      DataQ M9 Q0 (F.start.context.calldata.sliceD hoff.toNat hlen.toNat 0) ∧
      TickQ M9 Q0 (tickWord info (Bytes.toU256 [8]).toNat) (tickWord info (Bytes.toU256 [32]).toNat) ∧
      KeyQ M9 Q0 (wordsAt M5 (Q0.toNat + 4) 5) ∧ OffQ M9 Q0 :=
    ⟨_, hm, pk.write (by omega) (by omega), lq.write (by omega), ln.write (by omega), DataQ.copy hH32,
      tq.write (by omega), kq.write (by omega), oq.write (by omega)⟩
  clear * - rules hCall hNotify len hs hc hst hm hw k lo hi hQ bound pk lq ln dq h4 cont cont' hH hH32 tq kq kc oq
  step_spine_all
  have hHx : (H + hlen).toNat = H.toNat + hlen.toNat := toNat_add_lt128 (by omega) (by omega)
  obtain ⟨M10, hm, pk, lq, ln, dq, tq, kq, oq, pq⟩ : ∃ M10, nx.start.state.memory.ByteEq M10 ∧
      Packet2 M10 Q0 tok ∧ LiqQ M10 Q0 neg ∧ LenQ M10 Q0 hlen ∧
      DataQ M10 Q0 (F.start.context.calldata.sliceD hoff.toNat hlen.toNat 0) ∧
      TickQ M10 Q0 (tickWord info (Bytes.toU256 [8]).toNat) (tickWord info (Bytes.toU256 [32]).toNat) ∧
      KeyQ M10 Q0 (wordsAt M5 (Q0.toNat + 4) 5) ∧ OffQ M10 Q0 ∧ PadQ M10 Q0 hlen.toNat :=
    ⟨_, hm, pk.write (by omega) (by rw [toNat_add_lt128 (by omega) (by decide), hHx, c32]; omega),
      lq.write (by rw [toNat_add_lt128 (by omega) (by decide), hHx, c32]; omega),
      ln.write (by rw [toNat_add_lt128 (by omega) (by decide), hHx, c32]; omega),
      dq.write (by rw [sliceD_length, toNat_add_lt128 (by omega) (by decide), hHx, c32]; omega),
      tq.write (by rw [toNat_add_lt128 (by omega) (by decide), hHx, c32]; omega),
      kq.write (by rw [toNat_add_lt128 (by omega) (by decide), hHx, c32]; omega),
      oq.write (by rw [toNat_add_lt128 (by omega) (by decide), hHx, c32]; omega),
      PadQ.zero (by rw [toNat_add_lt128 (by omega) (by decide), hHx, c32]; omega)⟩
  have hE : Q0.toNat + 0x124 ≤ ((hlen + Bytes.toU256 [31]).and (Bytes.toU256 [255, 255, 255, 255, 255, 255,
      255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
      255, 255, 255, 255, 224]) + H + Bytes.toU256 [32]).toNat ∧
      ((hlen + Bytes.toU256 [31]).and (Bytes.toU256 [255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
      255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
      224]) + H + Bytes.toU256 [32]).toNat < 2 ^ 128 ∧
      Q0.toNat + 0x164 + hlen.toNat ≤ ((hlen + Bytes.toU256 [31]).and (Bytes.toU256 [255, 255, 255, 255,
      255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
      255, 255, 255, 255, 255, 255, 255, 224]) + H + Bytes.toU256 [32]).toNat ∧
      ((hlen + Bytes.toU256 [31]).and (Bytes.toU256 [255, 255, 255, 255,
      255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
      255, 255, 255, 255, 255, 255, 255, 224]) + H + Bytes.toU256 [32]).toNat =
        Q0.toNat + 0x164 + 32 * ((hlen.toNat + 31) / 32) := by
    have h31 : (hlen + Bytes.toU256 [31]).toNat = hlen.toNat + 31 := by
      rw [toNat_add_lt128 (by omega) (by decide), c31]
    have hr := and_toNat_le (hlen + Bytes.toU256 [31]) (Bytes.toU256 [255, 255, 255, 255, 255, 255, 255,
      255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
      255, 255, 255, 255, 224])
    have hrlo : ((hlen + Bytes.toU256 [31]).and (Bytes.toU256 [255, 255, 255, 255, 255, 255, 255,
        255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
        255, 255, 255, 255, 224])).toNat = 32 * ((hlen.toNat + 31) / 32) := by
      rw [U256.toNat_and, h31]
      exact ModifyCallHead.and_mask32 _ (by omega)
    rw [h31] at hr
    generalize ((hlen + Bytes.toU256 [31]).and _) = r at hr hrlo ⊢
    have h2 : (r + H).toNat = r.toNat + H.toNat := toNat_add_lt128 (by omega) (by omega)
    rw [toNat_add_lt128 (by omega) (by decide), h2, c32]
    omega
  generalize ((hlen + Bytes.toU256 [31]).and _) + H + Bytes.toU256 [32] = E at hst hE
  simp only [List.set] at hst
  clear * - rules hCall hNotify hs hc hst hm hw k lo hi hQ bound pk lq ln dq cont cont' hE tq kq kc oq pq
  refine cpsPre_ret (R := SAhead F g S C) hs hc hst hm hw ?_
  intro mid same hc hst hm hw
  have hs := cont' mid same
  clear cont' same
  show SAhead F g S C mid ek'
  dsimp only [t_0339_c2] at hs
  step_spine_all
  refine cpsPre_ret (R := SAhead F g S C) hs hc hst hm hw ?_
  intro mid same hc hst hm hw
  have hs := cont mid same
  clear cont same
  show SAhead F g S C mid ek
  dsimp only [t_5762_c295] at hs
  step_spine_all
  clear * - rules hCall hNotify hs hc hst hm hw k lo hi hQ bound pk lq ln dq hE tq kq kc oq pq
  apply cpsPre_gas hs hc hst hm hw
  intro nx _ hs hc hst hm hw
  show SAhead F g S C nx ek
  have facts : ∀ cd : Bytes, cd = (M10.read Q0.toNat (E - Q0).toNat).1 →
      calldataSelector cd = V4.selModifyLiquidity ∧ calldataWord cd 7 = neg.toNat ∧
      calldataWord cd 8 = tok.toNat ∧ calldataWord cd 10 = hlen.toNat ∧
      (cd.drop 0x164).take hlen.toNat = F.start.context.calldata.sliceD hoff.toNat hlen.toNat 0 ∧
      calldataWord cd 5 = (tickWord info (Bytes.toU256 [8]).toNat).toNat ∧
      calldataWord cd 6 = (tickWord info (Bytes.toU256 [32]).toNat).toNat ∧
      (∃ key, cd = callBytes key (tickWord info (Bytes.toU256 [8]).toNat)
          (tickWord info (Bytes.toU256 [32]).toNat) neg tok (F.start.context.calldata.sliceD hoff.toNat hlen.toNat 0) ∧
        (KeyBelow M kp → key = keyAt M kp)) := by
    intro cd data
    have full : cd = callBytes (wordsAt M5 (Q0.toNat + 4) 5) (tickWord info (Bytes.toU256 [8]).toNat)
        (tickWord info (Bytes.toU256 [32]).toNat) neg tok (F.start.context.calldata.sliceD hoff.toNat hlen.toNat 0) := by
      rw [data, PoolManager.toNat_sub_of_le (by omega), hE.2.2.2]
      rw [show Q0.toNat + 0x164 + 32 * ((hlen.toNat + 31) / 32) - Q0.toNat =
        0x164 + 32 * ((hlen.toNat + 31) / 32) by omega]
      exact read_callBytes pk.1 kq tq lq pk.2.1 oq ln dq (sliceD_length _ _ _) pq
    have size : 0x124 ≤ (E - Q0).toNat := by rw [PoolManager.toNat_sub_of_le (by omega)]; omega
    obtain ⟨sel, word⟩ := pk.calldata size
    have liq := lq.calldata (le_trans (by decide) size)
    have hl := ln.calldata (n := hlen) (m := (E - Q0).toNat) (by
      rw [PoolManager.toNat_sub_of_le (by omega)]; omega)
    have hd := dq.calldata (m := (E - Q0).toNat) (by
      rw [sliceD_length, PoolManager.toNat_sub_of_le (by omega)]; omega)
    rw [sliceD_length] at hd
    obtain ⟨t5, t6⟩ := tq.calldata (n := (E - Q0).toNat) (le_trans (by decide) size)
    rw [← data] at sel word liq hl hd t5 t6
    exact ⟨sel, liq, word, hl, hd, t5, t6, _, full, kc⟩
  have f1 : ∀ bytes : Bytes, FmpOk (M10.write Q0.toNat bytes) := fun bytes => by
    rw [FmpOk, Memory.wordAt_fmp_write _ _ (by omega), pk.2.2]
    exact ⟨by omega, bound⟩
  have q80 : 0x80 ≤ Q0.toNat := by omega
  have q64 : Q0.toNat < 2 ^ 64 := by omega
  refine SAhead.callR (rules ▸ rfl) hs hc hst hm ?_ ?_
  · intro loc pre s sp data
    obtain ⟨sel, liq, word, hl, hd, t5, t6, full⟩ := facts _ data
    refine hCall nx s loc pre sp sel liq word hl hd t5 t6 full ?_ ?_
    · intro Q H
      refine Ends.irr (Ends.callR (endN := ek) (rules ▸ rfl) hs hc hst hm ?_)
      intro nx' flag bytes out hs hc hst _ hm reply
      have hw : nx'.start.state.world = nx'.start.state.world := rfl
      refine post5762 (G := fun _ _ => True) (P := fun out => ∃ s gasLeft meter sub trail,
        nodeSpawn nx = some s ∧ s.child.message.context.calldata = (M10.read Q0.toNat (E - Q0).toNat).1 ∧
        s.result = .ok (.success out gasLeft meter nx'.start.state.world sub trail))
        rules (fun _ _ _ _ => trivial) hs hc hst hm hw (f1 bytes) q80 q64 reply ?_
      intro mid v1 v2 M' same hc hst hm f ⟨s', gl, meter, sub, trail, spawn, _, result⟩ long e2 e1
      cases Option.some.inj (sp.symm.trans spawn)
      exact H mid v1 v2 M' same hc hst hm f ⟨out, gl, meter, _, sub, trail, result, long, e2, e1⟩
    · intro G R _ _ hN H nx' next'
      cases hs with
      | cut _ hpn => rw [hpn] at next'; cases next'
      | next hop step hpn _ tail =>
        rw [hpn] at next'
        cases Option.some.inj next'
        obtain ⟨ctxEq, flag, bytes, out, st, blen, window, rd, reply⟩ :=
          ReplyKit.call_next (rules ▸ rfl) hop hpn step hc hst hm
        have hw : nx'.start.state.world = nx'.start.state.world := rfl
        refine TailWalk.irr (post5762 (G := G) (P := fun out => ∃ s gasLeft meter sub trail,
          nodeSpawn nx = some s ∧ s.child.message.context.calldata = (M10.read Q0.toNat (E - Q0).toNat).1 ∧
          s.result = .ok (.success out gasLeft meter nx'.start.state.world sub trail))
          rules hN tail ctxEq st window hw (f1 bytes) q80 q64 reply ?_ rd)
        intro mid v1 v2 M' same hc hst hm f ⟨s', gl, meter, sub, trail, spawn, _, result⟩ long e2 e1
        cases Option.some.inj (sp.symm.trans spawn)
        exact H mid v1 v2 M' same hc hst hm f ⟨out, gl, meter, _, sub, trail, result, long, e2, e1⟩
  intro nx' flag bytes out hs hc hst _ hm reply
  have hw : nx'.start.state.world = nx'.start.state.world := rfl
  clear * - rules hNotify hs hc hst hm hw k f1 q80 q64 reply facts
  refine post5762C (P := fun out => ∃ s gasLeft meter sub trail, nodeSpawn nx = some s ∧
    s.child.message.context.calldata = (M10.read Q0.toNat (E - Q0).toNat).1 ∧ StaticPrefix g nx ∧
    s.result = .ok (.success out gasLeft meter nx'.start.state.world sub trail))
    rules hNotify hs hc hst hm hw (f1 bytes) q80 q64 reply ?_
  intro mid v1 v2 M' same hc hst hm f ⟨s, gl, meter, sub, trail, spawn, cdata, spre, result⟩ long e2 e1
  obtain ⟨sel, liq, word, hl, hd, -, -, -⟩ := facts _ cdata
  exact k mid v1 v2 M' same hc hst hm f
    ⟨_, s, out, gl, meter, _, sub, trail, spre, spawn, sel, liq, word, hl, hd, result, long, e2, e1⟩



/-- **`_modifyLiquidity` at `0x56fc`, from its entry to its return.** Its call to the manager
(`0x5762`) carries the selector of `modifyLiquidity`, the liquidity change `neg` as word 7 and the
token `tok` as word 8, from the check's node with only static calls between (`hCall`); its other call sends data whose first byte is `0xd8`
(`hNotify`); it stores nothing. It returns two words with a valid free-memory pointer, after the
check's node. Its inputs are a valid free-memory pointer at its entry (`fmp`) and the hook data's
length bound (`len`). At the manager's call `x`, `hCall` may also walk the rest of the frame in
`Ends`: whatever holds of the frame's finishing wherever the helper returns, with the call's reply
words `ReplyOf s v1 v2`, holds of it from `x`. It may also walk the rest of the frame from the
call's next node in any tail walk `R` that passes notifications' calls (`G`), from wherever the
helper returns with the call's reply words. -/
theorem modify295G (rules : F.start.context.block.rules.stateGas = none)
    {info pk neg tok hoff hlen ret : U256} {rest : List U256}
    (hCall : ∀ x s, Frame.Run.spine g.run <:+ Frame.Run.spine F.run → StaticPrefix g x →
      nodeSpawn x = some s → calldataSelector s.child.message.context.calldata = V4.selModifyLiquidity →
      calldataWord s.child.message.context.calldata 7 = neg.toNat →
      calldataWord s.child.message.context.calldata 8 = tok.toNat →
      calldataWord s.child.message.context.calldata 10 = hlen.toNat →
      (s.child.message.context.calldata.drop 0x164).take hlen.toNat =
        F.start.context.calldata.sliceD hoff.toNat hlen.toNat 0 →
      (∀ Q, (∀ mid (v1 v2 : U256) (M' : Memory), ek = some mid → mid.start.context = F.start.context →
        mid.start.state.stack = v1 :: v2 :: rest → mid.start.state.memory.ByteEq M' → FmpOk M' →
        ReplyOf s v1 v2 → Ends F Q mid none) → Ends F Q x none) →
      (∀ (G : Frame.Run.Node → Spawn → Prop) (R : Frame.Run.Node → Option Frame.Run.Node → Prop)
        [TailWalk R] [TailCall G R],
        (∀ y t, nodeSpawn y = some t → t.child.message.context.calldata.headD 0 = 0xd8 → G y t) →
        (∀ mid (v1 v2 : U256) (M' : Memory), ek = some mid → mid.start.context = F.start.context →
          mid.start.state.stack = v1 :: v2 :: rest → mid.start.state.memory.ByteEq M' → FmpOk M' →
          ReplyOf s v1 v2 → R mid none) →
        ∀ nx, x.parentNext = some nx → R nx none) → C x s)
    (hNotify : ∀ x s, nodeSpawn x = some s → s.child.message.context.calldata.headD 0 = 0xd8 →
      C x s)
    (len : hlen.toNat < 2 ^ 64) (fmp : FmpOk M)
    (hs : SFunc.RunPrefix cert nd t_56fc_c295 ek) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = info :: pk :: neg :: tok :: hoff :: hlen :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (k : ∀ mid (v1 v2 : U256) (M' : Memory), ek = some mid → mid.start.context = F.start.context →
      mid.start.state.stack = v1 :: v2 :: rest → mid.start.state.memory.ByteEq M' → FmpOk M' →
      ModReply F g neg tok hoff hlen v1 v2 → EAhead F g S C mid none) :
    SAhead F g S C nd ek :=
  modify295P rules (fun x s loc pre sp sel w7 w8 w10 hd _ _ _ T TG => hCall x s loc pre sp sel w7 w8 w10 hd T TG)
    (fun _ => hNotify) len fmp hs hc hst hm hw k

/-- **`_modifyLiquidity` at `0x56fc`, from its entry to its return** (`modify295G` without the
tail walk from the call's next node). -/
theorem modify295E (rules : F.start.context.block.rules.stateGas = none)
    {info pk neg tok hoff hlen ret : U256} {rest : List U256}
    (hCall : ∀ x s, Frame.Run.spine g.run <:+ Frame.Run.spine F.run → StaticPrefix g x →
      nodeSpawn x = some s → calldataSelector s.child.message.context.calldata = V4.selModifyLiquidity →
      calldataWord s.child.message.context.calldata 7 = neg.toNat →
      calldataWord s.child.message.context.calldata 8 = tok.toNat →
      calldataWord s.child.message.context.calldata 10 = hlen.toNat →
      (s.child.message.context.calldata.drop 0x164).take hlen.toNat =
        F.start.context.calldata.sliceD hoff.toNat hlen.toNat 0 →
      (∀ Q, (∀ mid (v1 v2 : U256) (M' : Memory), ek = some mid → mid.start.context = F.start.context →
        mid.start.state.stack = v1 :: v2 :: rest → mid.start.state.memory.ByteEq M' → FmpOk M' →
        ReplyOf s v1 v2 → Ends F Q mid none) → Ends F Q x none) → C x s)
    (hNotify : ∀ x s, nodeSpawn x = some s → s.child.message.context.calldata.headD 0 = 0xd8 →
      C x s)
    (len : hlen.toNat < 2 ^ 64) (fmp : FmpOk M)
    (hs : SFunc.RunPrefix cert nd t_56fc_c295 ek) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = info :: pk :: neg :: tok :: hoff :: hlen :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (k : ∀ mid (v1 v2 : U256) (M' : Memory), ek = some mid → mid.start.context = F.start.context →
      mid.start.state.stack = v1 :: v2 :: rest → mid.start.state.memory.ByteEq M' → FmpOk M' →
      ModReply F g neg tok hoff hlen v1 v2 → EAhead F g S C mid none) :
    SAhead F g S C nd ek :=
  modify295G rules (fun x s loc pre sp sel w7 w8 w10 hd T _ => hCall x s loc pre sp sel w7 w8 w10 hd T)
    hNotify len fmp hs hc hst hm hw k

/-- **`_modifyLiquidity` at `0x56fc`** (`modify295E` without the walk to the frame's end at the
manager's call). -/
theorem modify295R (rules : F.start.context.block.rules.stateGas = none)
    {info pk neg tok hoff hlen ret : U256} {rest : List U256}
    (hCall : ∀ x s, Frame.Run.spine g.run <:+ Frame.Run.spine F.run → StaticPrefix g x →
      nodeSpawn x = some s → calldataSelector s.child.message.context.calldata = V4.selModifyLiquidity →
      calldataWord s.child.message.context.calldata 7 = neg.toNat →
      calldataWord s.child.message.context.calldata 8 = tok.toNat →
      calldataWord s.child.message.context.calldata 10 = hlen.toNat →
      (s.child.message.context.calldata.drop 0x164).take hlen.toNat =
        F.start.context.calldata.sliceD hoff.toNat hlen.toNat 0 → C x s)
    (hNotify : ∀ x s, nodeSpawn x = some s → s.child.message.context.calldata.headD 0 = 0xd8 →
      C x s)
    (len : hlen.toNat < 2 ^ 64) (fmp : FmpOk M)
    (hs : SFunc.RunPrefix cert nd t_56fc_c295 ek) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = info :: pk :: neg :: tok :: hoff :: hlen :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (k : ∀ mid (v1 v2 : U256) (M' : Memory), ek = some mid → mid.start.context = F.start.context →
      mid.start.state.stack = v1 :: v2 :: rest → mid.start.state.memory.ByteEq M' → FmpOk M' →
      ModReply F g neg tok hoff hlen v1 v2 → EAhead F g S C mid none) :
    SAhead F g S C nd ek :=
  modify295E rules (fun x s loc pre sp sel w7 w8 w10 hd _ => hCall x s loc pre sp sel w7 w8 w10 hd)
    hNotify len fmp hs hc hst hm hw k

/-- **`_modifyLiquidity` at `0x56fc`, from its entry to its return.** Its call to the manager
(`0x5762`) carries the selector of `modifyLiquidity`, the liquidity change `neg` as word 7 and the
token `tok` as word 8, from the check's node with only static calls between (`hCall`); its other call sends data whose first byte is `0xd8`
(`hNotify`); it stores nothing. It returns two words with a valid free-memory pointer, after the
check's node. Its inputs are a valid free-memory pointer at its entry (`fmp`) and the hook data's
length bound (`len`). -/
theorem modify295L (rules : F.start.context.block.rules.stateGas = none)
    {info pk neg tok hoff hlen ret : U256} {rest : List U256}
    (hCall : ∀ x s, Frame.Run.spine g.run <:+ Frame.Run.spine F.run → StaticPrefix g x →
      nodeSpawn x = some s → calldataSelector s.child.message.context.calldata = V4.selModifyLiquidity →
      calldataWord s.child.message.context.calldata 7 = neg.toNat →
      calldataWord s.child.message.context.calldata 8 = tok.toNat →
      calldataWord s.child.message.context.calldata 10 = hlen.toNat →
      (s.child.message.context.calldata.drop 0x164).take hlen.toNat =
        F.start.context.calldata.sliceD hoff.toNat hlen.toNat 0 → C x s)
    (hNotify : ∀ x s, nodeSpawn x = some s → s.child.message.context.calldata.headD 0 = 0xd8 →
      C x s)
    (len : hlen.toNat < 2 ^ 64) (fmp : FmpOk M)
    (hs : SFunc.RunPrefix cert nd t_56fc_c295 ek) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = info :: pk :: neg :: tok :: hoff :: hlen :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (k : ∀ mid (v1 v2 : U256) (M' : Memory), ek = some mid → mid.start.context = F.start.context →
      mid.start.state.stack = v1 :: v2 :: rest → mid.start.state.memory.ByteEq M' → FmpOk M' →
      EAhead F g S C mid none) :
    SAhead F g S C nd ek :=
  modify295R rules hCall hNotify len fmp hs hc hst hm hw fun mid v1 v2 M' same hc hst hm f _ =>
    k mid v1 v2 M' same hc hst hm f

/-- **`_modifyLiquidity`** (`modify295L` without the liquidity word). -/
theorem modify295 (rules : F.start.context.block.rules.stateGas = none)
    {info pk neg tok hoff hlen ret : U256} {rest : List U256}
    (hCall : ∀ x s, Frame.Run.spine g.run <:+ Frame.Run.spine F.run → StaticPrefix g x →
      nodeSpawn x = some s → calldataSelector s.child.message.context.calldata = V4.selModifyLiquidity →
      calldataWord s.child.message.context.calldata 8 = tok.toNat → C x s)
    (hNotify : ∀ x s, nodeSpawn x = some s → s.child.message.context.calldata.headD 0 = 0xd8 →
      C x s)
    (len : hlen.toNat < 2 ^ 64) (fmp : FmpOk M)
    (hs : SFunc.RunPrefix cert nd t_56fc_c295 ek) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = info :: pk :: neg :: tok :: hoff :: hlen :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (k : ∀ mid (v1 v2 : U256) (M' : Memory), ek = some mid → mid.start.context = F.start.context →
      mid.start.state.stack = v1 :: v2 :: rest → mid.start.state.memory.ByteEq M' → FmpOk M' →
      EAhead F g S C mid none) :
    SAhead F g S C nd ek :=
  modify295L rules (fun x s loc pre sp sel _ word _ _ => hCall x s loc pre sp sel word) hNotify len fmp hs hc
    hst hm hw k

end

/-! ### The increase's maximum check (`0x57de`), after the call: memory kept -/

section

variable {F g : Frame.Run.Node} {S : Frame.Run.Node → Prop} {C : Frame.Run.Node → Spawn → Prop}
  {nd : Frame.Run.Node} {ek : Option Frame.Run.Node} {ctx : CallContext} {M : Memory} {W : World}

/-- The negation at `0x3e06`, with calls allowed since the check's node: it keeps memory. -/
theorem neg150E {R : Frame.Run.Node → Option Frame.Run.Node → Prop} [TailWalk R]
    {a ret : U256} {rest : List U256}
    (hs : SFunc.RunPrefix cert nd t_3e06_c150 ek) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = a :: ret :: rest) (hm : nd.start.state.memory.ByteEq M)
    (hw : nd.start.state.world = W)
    (k : ∀ mid (v : U256), ek = some mid → mid.start.context = ctx → mid.start.state.stack = v :: rest →
      mid.start.state.memory.ByteEq M → mid.start.state.world = W → R mid none) :
    R nd ek := by
  dsimp only [t_3e06_c150] at hs
  step_spine_all
  refine cpsPre_branch (R := R) hs hc hst hm hw ?_ ?_
  swap
  · intro nx _ hs hc hst hm hw
    dsimp only [t_2bd1_c150] at hs
    step_spine_all
    refine cpsPre_jump (show cert.prog[220]? = some t_2b92_c220 from rfl) hs hc hst hm hw ?_
    intro nx hs hc hst hm hw
    dsimp only [t_2b92_c220] at hs
    step_spine_all
    exact TailWalk.closed hs ⟨⟨_, _, quiet_checked, closed_checked, by decide +kernel⟩, by decide +kernel⟩
  intro nx _ hs hc hst hm hw
  dsimp only [t_3e2e_c150] at hs
  step_spine_all
  refine cpsPre_ret (R := R) hs hc hst hm hw ?_
  intro mid same hc hst hm hw
  exact TailWalk.irr (k mid _ same hc hst hm hw)

/-- The tail at `0x5803` (entry 72): it returns, or reverts. -/
theorem path72 {c0 x y ret : U256} {rest : List U256}
    (hs : SFunc.RunPrefix cert nd t_5803_c72 ek) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = c0 :: x :: y :: ret :: rest) (hm : nd.start.state.memory.ByteEq M)
    (hw : nd.start.state.world = W)
    (k : ∀ mid, ek = some mid → mid.start.context = ctx → mid.start.state.stack = rest →
      mid.start.state.memory.ByteEq M → mid.start.state.world = W → EAhead F g S C mid none) :
    EAhead F g S C nd ek := by
  dsimp only [t_5803_c72] at hs
  step_spine_all
  refine cpsPre_branch (R := EAhead F g S C) hs hc hst hm hw ?_ ?_
  · intro nx _ hs hc hst hm hw
    dsimp only [t_5808_c72] at hs
    step_spine_all
    refine cpsPre_ret (R := EAhead F g S C) hs hc hst hm hw ?_
    intro mid same hc hst hm hw
    exact k mid same hc hst hm hw
  · intro nx _ hs hc hst hm hw
    dsimp only [t_580b_c72] at hs
    step_spine_all
    refine EAhead.enterCall (show cert.prog[150]? = some t_3e06_c150 from rfl) hs hc hst hm hw ?_
    intro nx ek' hs hc hst hm hw cont
    refine neg150E hs hc hst hm hw ?_
    intro mid v same hc hst hm hw
    have hs := cont mid same
    show EAhead F g S C mid ek
    dsimp only [t_4222_c72] at hs
    step_spine_all
    refine EAhead.enterCall (show cert.prog[152]? = some t_581b_c152 from rfl) hs hc hst hm hw ?_
    intro nx ek' hs hc hst hm hw cont
    dsimp only [t_581b_c152] at hs
    step_spine_all
    refine cpsPre_ret (R := EAhead F g S C) hs hc hst hm hw ?_
    intro mid same hc hst hm hw
    have hs := cont mid same
    show EAhead F g S C mid ek
    dsimp only [t_1028_c72] at hs
    step_spine_all
    exact EAhead.drop (Ahead.last hs)

/-- The middle at `0x57f4` (entry 71): it goes on to `0x5803`, or reverts. -/
theorem path71 {c0 a1 a2 a3 a4 ret : U256} {rest : List U256}
    (hs : SFunc.RunPrefix cert nd t_57f4_c71 ek) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = c0 :: a1 :: a2 :: a3 :: a4 :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (k : ∀ mid, ek = some mid → mid.start.context = ctx → mid.start.state.stack = rest →
      mid.start.state.memory.ByteEq M → mid.start.state.world = W → EAhead F g S C mid none) :
    EAhead F g S C nd ek := by
  dsimp only [t_57f4_c71] at hs
  step_spine_all
  refine cpsPre_branch (R := EAhead F g S C) hs hc hst hm hw ?_ ?_
  · intro nx _ hs hc hst hm hw
    dsimp only [t_57f9_c71] at hs
    step_spine_all
    refine cpsPre_branch (R := EAhead F g S C) hs hc hst hm hw ?_ ?_
    · intro nx _ hs hc hst hm hw
      exact path72 hs hc hst hm hw k
    · intro nx _ hs hc hst hm hw
      dsimp only [t_585e_c71] at hs
      step_spine_all
      refine EAhead.enterCall (show cert.prog[150]? = some t_3e06_c150 from rfl) hs hc hst hm hw ?_
      intro nx ek' hs hc hst hm hw cont
      refine neg150E hs hc hst hm hw ?_
      intro mid v same hc hst hm hw
      have hs := cont mid same
      show EAhead F g S C mid ek
      dsimp only [t_587a_c71] at hs
      step_spine_all
      refine cpsPre_jump (show cert.prog[72]? = some t_5803_c72 from rfl) hs hc hst hm hw ?_
      intro nx hs hc hst hm hw
      exact path72 hs hc hst hm hw k
  · intro nx _ hs hc hst hm hw
    dsimp only [t_5895_c71] at hs
    step_spine_all
    refine EAhead.enterCall (show cert.prog[150]? = some t_3e06_c150 from rfl) hs hc hst hm hw ?_
    intro nx ek' hs hc hst hm hw cont
    refine neg150E hs hc hst hm hw ?_
    intro mid v same hc hst hm hw
    have hs := cont mid same
    show EAhead F g S C mid ek
    dsimp only [t_58b3_c71] at hs
    step_spine_all
    refine cpsPre_jump (show cert.prog[151]? = some t_1028_c151 from rfl) hs hc hst hm hw ?_
    intro nx hs hc hst hm hw
    dsimp only [t_1028_c151] at hs
    step_spine_all
    exact EAhead.drop (Ahead.last hs)

/-- **The increase's maximum check at `0x57de`**, with calls allowed since the check's node: it
returns with memory kept, or reverts; it stores nothing and spawns nothing. -/
theorem validate296 {a b c ret : U256} {rest : List U256}
    (hs : SFunc.RunPrefix cert nd t_57de_c296 ek) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = a :: b :: c :: ret :: rest) (hm : nd.start.state.memory.ByteEq M)
    (hw : nd.start.state.world = W)
    (k : ∀ mid, ek = some mid → mid.start.context = ctx → mid.start.state.stack = rest →
      mid.start.state.memory.ByteEq M → mid.start.state.world = W → EAhead F g S C mid none) :
    EAhead F g S C nd ek := by
  dsimp only [t_57de_c296] at hs
  step_spine_all
  refine cpsPre_branch (R := EAhead F g S C) hs hc hst hm hw ?_ ?_
  · intro nx _ hs hc hst hm hw
    simp only [List.set] at hst
    exact path71 hs hc hst hm hw k
  intro nx _ hs hc hst hm hw
  dsimp only [t_58f7_c296] at hs
  step_spine_all
  refine EAhead.enterCall (show cert.prog[150]? = some t_3e06_c150 from rfl) hs hc hst hm hw ?_
  intro nx ek' hs hc hst hm hw cont
  refine neg150E hs hc hst hm hw ?_
  intro mid v same hc hst hm hw
  have hs := cont mid same
  show EAhead F g S C mid ek
  dsimp only [t_5912_c296] at hs
  step_spine_all
  refine cpsPre_jump (show cert.prog[71]? = some t_57f4_c71 from rfl) hs hc hst hm hw ?_
  intro nx hs hc hst hm hw
  simp only [List.set] at hst
  exact path71 hs hc hst hm hw k

end

end Blanc.Lift.UniswapV4.PositionManager.HandlerModifyCall
