import Blanc.Composition.Lift.UniswapV4.PositionManager.HandlerBurnCall
import Blanc.Composition.Lift.UniswapV4.PositionManager.HandlerBurnSuccess

/-! # The burn reaches its manager call

Row B2f of goal `blanc-uniswap-line-v1`, brief `v4-mac-burnwalk-20261212` (part 15, step 4). From the
burn's boundary at `0x425f`, with liquidity (`liq ≠ 0`), a finished frame reaches the call at
`0x433d` (`burnCallSite`) with only static spawns between (`Reach`), and the spawn there, if any,
goes to the manager's `modifyLiquidity` with the token as its salt and the exact debit's data.

`HandlerBurnCall.burnLiquidityExact` walks the same stretch for `SAhead`; the helpers it enters
(`allocS`, `encode310`) are restated here over any tail-walk relation (`allocSR`, `encode310R`),
by the same proofs, so `Reach` can cross them.
-/

namespace Blanc.Lift.UniswapV4.PositionManager.HandlerModifyCall

open Jaune Blanc.Lift Blanc.Chain
open ApprovalWalk SubscribeWalk HandlerKit HandlerFmp HandlerBurn HandlerBurnCall TailKit

/-- **A finished frame reaches a node meeting `Q`** from `nd`, with only static spawns between. -/
def Reach (F : Frame.Run.Node) (Q : Frame.Run.Node → Prop) (nd : Frame.Run.Node)
    (_ : Option Frame.Run.Node) : Prop :=
  Frame.Run.spine nd.run <:+ Frame.Run.spine F.run → Frame.rawFinished F.exit = true →
    ∃ y, StaticPrefix nd y ∧ Q y

section

variable {F : Frame.Run.Node} {Q : Frame.Run.Node → Prop}

instance : SpineStep (Reach F Q) where
  step {nd nx op _} hop quiet _ next k := by
    intro loc fin
    have edge := StaticPrefix.step next (nodeSpawn_none_of_op (op := op) hop (by
      intro m h; subst h; cases quiet))
    obtain ⟨y, pre, q⟩ := k (edge.suffix.trans loc) fin
    exact ⟨y, edge.trans pre, q⟩

instance : SpineCut (Reach F Q) where
  cut hop quiet free last := fun loc fin =>
    SpineCut.cut (R := Ends F (∃ y, StaticPrefix _ y ∧ Q y)) hop quiet free last loc fin

instance : TailWalk (Reach F Q) where
  irr h := h
  closed hs h := fun loc fin =>
    (TailWalk.closed (R := Ends F (∃ y, StaticPrefix _ y ∧ Q y)) hs h) loc fin

/-- A node meeting `Q` reaches itself. -/
theorem Reach.done {nd : Frame.Run.Node} {e : Option Frame.Run.Node} (q : Q nd) : Reach F Q nd e :=
  fun _ _ => ⟨nd, .refl nd, q⟩

end

/-- **The allocator at `0x06ae`** (`allocS`), over any tail-walk relation. -/
theorem allocSR {R : Frame.Run.Node → Option Frame.Run.Node → Prop} [tw : TailWalk R] {nd : Frame.Run.Node} {ek : Option Frame.Run.Node} {ctx : CallContext} {M : Memory}
    {W : World} {x y ret : U256} {rest : List U256}
    (hs : SFunc.RunPrefix cert nd t_06ae_c118 ek) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = x :: y :: ret :: rest) (hm : nd.start.state.memory.ByteEq M)
    (hw : nd.start.state.world = W)
    (k : ∀ mid (n : U256), ek = some mid → mid.start.context = ctx → mid.start.state.stack = rest →
      mid.start.state.memory.ByteEq (M.write 0x40 n.toBytes) → mid.start.state.world = W →
      x.toNat ≤ n.toNat → n.toNat < 2 ^ 64 → n = x + (y + Bytes.toU256 [31]).and roundMask →
      R mid none) : R nd ek := by
  dsimp only [t_06ae_c118] at hs
  step_spine_all
  simp only [List.set] at hst
  refine cpsPre_branchTo (R := R) hs hc hst hm hw ?_ ?_
  · intro nx fits hs hc hst hm hw
    clear * - tw k fits hs hc hst hm hw
    obtain ⟨high, wraps⟩ := PoolManager.u256_or_eq_zero_iff.mp fits
    have bound := PoolManager.toNat_lt_64_of_gtCheck_max64_eq_zero high
    have above := PoolManager.toNat_le_of_ltCheck_eq_zero wraps
    dsimp only [t_06eb_c118] at hs
    show R nx ek
    step_spine_all
    refine cpsPre_ret (R := R) hs hc hst hm hw ?_
    intro mid same hc hst hm hw
    exact TailWalk.irr (k mid _ same hc hst hm hw above bound rfl)
  · intro nx g _ found hs _ _ _ _
    cases Option.some.inj (found.symm.trans (show cert.prog[6]? = some t_06a9_c6 from rfl))
    exact TailWalk.closed hs ⟨⟨_, _, quiet_checked, closed_checked, by decide +kernel⟩, by decide +kernel⟩


/-- **Entry 310** (`encode310`), over any tail-walk relation. -/
theorem encode310R {F : Frame.Run.Node} {R : Frame.Run.Node → Option Frame.Run.Node → Prop} [tw : TailWalk R]
    {nx : Frame.Run.Node} {ek : Option Frame.Run.Node} {M M4 : Memory} {W : World}
    {P Q0 kp info neg tok hoff hlen ret : U256} {rest : List U256}
    (len : hlen.toNat < 2 ^ 64) (lo : 0x80 ≤ P.toNat) (hi : P.toNat < 2 ^ 64)
    (hQ : Q0.toNat = P.toNat + 0x80) (bound : Q0.toNat < 2 ^ 64)
    (pk : Packet M4 Q0 P tok) (lq : LiqP M4 P neg)
    (tp : TickP M4 P ((Bytes.toU256 [2]).signextend (info >>> (Bytes.toU256 [8]).toNat))
        ((Bytes.toU256 [2]).signextend (info >>> (Bytes.toU256 [32]).toNat)))
    (e4 : KeyBelow M kp → keyAt M4 kp = keyAt M kp) (hP : M.wordAt 0x40 = P)
    (hs : SFunc.RunPrefix cert nx t_43f9_c310 ek) (hc : nx.start.context = F.start.context)
    (hst : nx.start.state.stack = (Q0 + Bytes.toU256 [4]) :: kp :: P :: hoff :: hlen :: ret :: rest)
    (hm : nx.start.state.memory.ByteEq M4) (hw : nx.start.state.world = W)
    (k : ∀ mid (E : U256) (M10 : Memory), ek = some mid → mid.start.context = F.start.context →
      mid.start.state.stack = E :: rest → mid.start.state.memory.ByteEq M10 → mid.start.state.world = W →
      EncodedCall F M kp info neg tok hoff hlen M10 Q0 E →
      (∀ bytes : Bytes, FmpOk (M10.write Q0.toNat bytes)) → R mid none) :
    R nx ek := by
  have h4 : (Q0 + Bytes.toU256 [4]).toNat = Q0.toNat + 4 := toNat_add_small (by
    rw [show (Bytes.toU256 [4]).toNat = 4 from rfl]; omega)
  generalize Q0 + Bytes.toU256 [4] = Q at hst h4
  show R nx ek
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
  clear * - tw len hs hc hst hm hw k lo hi hQ bound pk lq h4 tp kq kc
  refine cpsPre_enterCall (R := R) (fun _ _ _ h => TailWalk.irr h) (show cert.prog[318]? = some t_444a_c318 from rfl) hs hc hst hm hw ?_
  intro nx ek'' hs hc hst hm hw cont'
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
  clear * - tw len hs hc hst hm hw k lo hi hQ bound pk lq h4 cont' tq kq kc
  have : SpineStep (fun nx ek'' => R nx ek'') := inferInstanceAs (SpineStep (R))
  have : SpineCut (fun nx ek'' => R nx ek'') := inferInstanceAs (SpineCut (R))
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
  clear * - tw len hs hc hst hm hw k lo hi hQ bound pk lq h4 cont' tq kq kc oq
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
  refine cpsPre_calldatacopy (R := R) hs hc hst hm hw ?_
  intro nx hs hc hst hm hw
  obtain ⟨M9, hm, pk, lq, ln, dq, tq, kq, oq⟩ : ∃ M9, nx.start.state.memory.ByteEq M9 ∧ Packet2 M9 Q0 tok ∧
      LiqQ M9 Q0 neg ∧ LenQ M9 Q0 hlen ∧
      DataQ M9 Q0 (F.start.context.calldata.sliceD hoff.toNat hlen.toNat 0) ∧
      TickQ M9 Q0 (tickWord info (Bytes.toU256 [8]).toNat) (tickWord info (Bytes.toU256 [32]).toNat) ∧
      KeyQ M9 Q0 (wordsAt M5 (Q0.toNat + 4) 5) ∧ OffQ M9 Q0 :=
    ⟨_, hm, pk.write (by omega) (by omega), lq.write (by omega), ln.write (by omega), DataQ.copy hH32,
      tq.write (by omega), kq.write (by omega), oq.write (by omega)⟩
  clear * - tw len hs hc hst hm hw k lo hi hQ bound pk lq ln dq h4 cont' hH hH32 tq kq kc oq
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
  clear * - tw hs hc hst hm hw k lo hi hQ bound pk lq ln dq cont' hE tq kq kc oq pq
  refine cpsPre_ret (R := R) hs hc hst hm hw ?_
  intro mid same hc hst hm hw
  have hs := cont' mid same
  clear cont' same
  refine TailWalk.irr (R := R) (e := ek) ?_
  dsimp only [t_0339_c2] at hs
  step_spine_all
  refine cpsPre_ret (R := R) hs hc hst hm hw ?_
  intro mid same hc hst hm hw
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
  exact TailWalk.irr (k mid E M10 same hc hst hm hw facts f1)


/-- **The burn's manager call as the walk reaches it**: `y` runs `burnCallSite` in `F`'s context,
and its spawn, if any, goes to the manager's `modifyLiquidity` with the token `x0` as its salt
(word `8`) and the data of the exact debit `0 - liq` of the position filed at the check `g`. -/
def BurnCallNode (F g : Frame.Run.Node) (x0 liq : U256) (hook : Bytes) (ek : Option Frame.Run.Node)
    (y : Frame.Run.Node) : Prop :=
  SFunc.RunPrefix cert y burnCallSite ek ∧ y.start.context = F.start.context ∧
    ∀ s, nodeSpawn y = some s → s.child.message.context.recipient = V4.manager ∧
      s.child.message.context.isStatic = F.start.context.isStatic ∧
      calldataSelector s.child.message.context.calldata = V4.selModifyLiquidity ∧
      calldataWord s.child.message.context.calldata 8 = x0.toNat ∧
      s.child.message.context.calldata =
        posmCall (word F.start.context g.start.state.world) x0 (0 - liq) hook

/-- **From `0x425f`, with liquidity, the burn reaches its manager call** (`burnLiquidityExact`'s
stretch up to `0x433d`): over any tail-walk relation, the walk goes on at the call's node. -/
theorem burnToCall {F g : Frame.Run.Node} {R : Frame.Run.Node → Option Frame.Run.Node → Prop} [tw : TailWalk R]
    (rules : F.start.context.block.rules.stateGas = none)
    {nd : Frame.Run.Node} {ek : Option Frame.Run.Node} {M : Memory} {W : World}
    {x4 p1 tl x1 x2 x3 o info liq tu x0 ret : U256} {rest : List U256}
    (pos : BurnPositionAt F g x0 M p1 tl info tu) (nz0 : liq ≠ 0)
    (len : x4.toNat < 2 ^ 64) (fmp : FmpOk M)
    (hs : SFunc.RunPrefix cert nd t_425f_c317 ek) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = x4 :: p1 :: tl :: x1 :: x2 :: x3 :: o :: info :: liq :: tu :: x0 ::
      ret :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (k : ∀ y, SFunc.RunPrefix cert y burnCallSite ek → y.start.context = F.start.context →
      (∀ s, nodeSpawn y = some s → s.child.message.context.recipient = V4.manager ∧
        s.child.message.context.isStatic = F.start.context.isStatic ∧
        calldataSelector s.child.message.context.calldata = V4.selModifyLiquidity ∧
        calldataWord s.child.message.context.calldata 8 = x0.toNat ∧
        s.child.message.context.calldata =
          posmCall (word F.start.context g.start.state.world) x0 (0 - liq)
            (F.start.context.calldata.sliceD x3.toNat x4.toNat 0)) → R y ek) :
    R nd ek := by
  dsimp only [t_425f_c317] at hs
  step_spine_all
  refine cpsPre_branch (R := R) hs hc hst hm hw ?_ ?_
  · intro nx z _ _ _ _ _
    exact absurd z nz0
  intro nx nz hs hc hst hm hw
  clear * - tw nz0 rules pos len fmp hs hc hst hm hw k nz
  show R nx ek
  dsimp only [t_4291_c317] at hs
  step_spine_all
  simp only [List.set] at hst
  clear * - tw nz0 rules pos len fmp hs hc hst hm hw k nz
  refine cpsPre_enterCall (R := R) (fun _ _ _ h => TailWalk.irr h) (show cert.prog[294]? = some t_507e_c294 from rfl) hs hc hst hm hw ?_
  intro nx ek' hs hc hst hm hw cont
  dsimp only [t_507e_c294] at hs
  step_spine_all
  refine cpsPre_branch (R := R) hs hc hst hm hw ?_ ?_
  swap
  · intro nx _ hs _ _ _ _
    exact TailWalk.closed hs ⟨⟨_, _, quiet_checked, closed_checked, by decide +kernel⟩, by decide +kernel⟩
  intro nx _ hs hc hst hm hw
  dsimp only [t_5087_c294] at hs
  refine cpsPre_ret (R := R) hs hc hst hm hw ?_
  intro mid same hc hst hm hw
  have hs := cont mid same
  clear * - tw nz0 rules pos len fmp hs hc hst hm hw k nz
  refine TailWalk.irr (R := R) (e := ek) ?_
  dsimp only [t_42ac_c317] at hs
  step_spine_all
  refine cpsPre_enterCall (R := R) (fun _ _ _ h => TailWalk.irr h) (show cert.prog[150]? = some t_3e06_c150 from rfl) hs hc hst hm hw ?_
  intro nx ek' hs hc hst hm hw cont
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
  have hs := cont mid same
  clear * - tw nz0 rules pos len fmp hs hc hst hm hw k nz
  refine TailWalk.irr (R := R) (e := ek) ?_
  generalize hneg : Bytes.toU256 [] - liq = neg at hst
  dsimp only [t_42b1_c317] at hs
  step_spine_all
  simp only [List.set] at hst
  clear * - tw nz0 nz hneg rules pos len fmp hs hc hst hm hw k
  obtain ⟨lo, hi⟩ := fmp
  generalize hP : M.wordAt 0x40 = P at lo hi
  refine cpsPre_enterCall (R := R) (fun _ _ _ h => TailWalk.irr h) (show cert.prog[309]? = some t_2409_c309 from rfl) hs hc hst hm hw ?_
  intro nx ek' hs hc hst hm hw cont
  dsimp only [t_2409_c309] at hs
  step_spine_all
  rw [show (Bytes.toU256 [64]).toNat = 0x40 from rfl, hP] at hst
  refine cpsPre_enterCall (R := R) (fun _ _ _ h => TailWalk.irr h) (show cert.prog[118]? = some t_06ae_c118 from rfl) hs hc hst hm hw ?_
  intro nx ek'' hs hc hst hm hw cont'
  refine allocSR hs hc hst hm hw ?_
  intro mid Q0 same hc hst hm hw above bound eq
  have hQ := alloc_four_words above eq
  have hs := cont' mid same
  clear cont' same eq above
  refine TailWalk.irr (R := R) (e := ek') ?_
  dsimp only [t_02b5_c309] at hs
  step_spine_all
  refine cpsPre_ret (R := R) hs hc hst hm hw ?_
  intro mid same hc hst hm hw
  have hs := cont mid same
  obtain ⟨M1, hm, e40, e1⟩ : ∃ M1, mid.start.state.memory.ByteEq M1 ∧ M1.wordAt 0x40 = Q0 ∧
      (KeyBelow M p1 → keyAt M1 p1 = keyAt M p1) :=
    ⟨_, hm, Memory.wordAt_write_self _ _ _, fun kb => keyAt_write _ kb.1 (Or.inr (by decide))⟩
  clear * - tw nz0 nz hneg rules pos len hs hc hst hm hw k lo hi hQ bound e40 e1 hP
  refine TailWalk.irr (R := R) (e := ek) ?_
  dsimp only [t_42bd_c317] at hs
  step_spine_all
  simp only [List.set] at hst
  refine cpsPre_jump (show cert.prog[321]? = some t_42c7_c321 from rfl) hs hc hst hm hw ?_
  intro nx hs hc hst hm hw
  dsimp only [t_42c7_c321] at hs
  step_spine_all
  refine cpsPre_jump (show cert.prog[326]? = some t_42d1_c326 from rfl) hs hc hst hm hw ?_
  intro nx hs hc hst hm hw
  dsimp only [t_42d1_c326] at hs
  step_spine_all
  rw [show (Bytes.toU256 [64]).toNat = 0x40 from rfl] at hst hm
  fmp_simp at hst
  fmp_simp at hm
  rw [e40] at hst hm
  rw [pos.lower, pos.upper] at hm
  -- Burn extends each tick once more than increase and decrease before writing it.
  have twice (x : U256) : (Bytes.toU256 [2]).signextend ((Bytes.toU256 [2]).signextend x) =
      (Bytes.toU256 [2]).signextend x := V4.signextend_two_idem x
  rw [twice, twice] at hm
  simp only [List.set] at hst
  obtain ⟨M4, hm, pk, lq, tp, e4⟩ := preparedPacket (info := info) (neg := neg) (tok := x0)
    lo hi hQ e40 e1 hP hm
  clear * - tw nz0 nz hneg rules pos len hs hc hst hm hw k lo hi hQ bound pk lq tp e4 hP
  refine cpsPre_enterCall (R := R) (fun _ _ _ h => TailWalk.irr h) (show cert.prog[310]? = some t_43f9_c310 from rfl) hs hc hst hm hw ?_
  intro nx ek' hs hc hst hm hw cont
  refine encode310R len lo hi hQ bound pk lq tp e4 hP hs hc hst hm hw ?_
  intro mid E M10 same hc hst hm hw facts f1
  have hs := cont mid same
  clear cont same
  refine TailWalk.irr (R := R) (e := ek) ?_
  dsimp only [t_430e_c326] at hs
  step_spine_all
  clear * - tw nz0 nz hneg rules pos hs hc hst hm hw k lo hi hQ bound facts f1
  apply cpsPre_gas hs hc hst hm hw
  intro nx _ hs hc hst hm hw
  show R nx ek
  refine k nx hs hc ?_
  intro s sp
  have hop : nx.start.getOp = some (.next (.message .call)) := by
    cases hs with
    | cut op _ => exact op
    | next op _ _ _ _ => exact op
  obtain ⟨_, actual⟩ := message_spawn_of_nodeSpawn hop sp
  have eqs := message_step_spawn_eq_of_call hst (hc ▸ rules) actual
  have data := eqs.2.2.2.2.2.1.trans (Memory.read_eq_of_agreeOn (hm.agreeOn _ _))
  obtain ⟨sel, _, salt, _, _, _, _, key, full, read⟩ := facts _ data
  refine ⟨eqs.2.2.2.1.trans (by decide +kernel), eqs.2.1.trans (congrArg (·.isStatic) hc), sel, salt, ?_⟩
  subst neg
  rw [full, read ⟨pos.low, pos.high⟩, keyAt_posKeyMem pos.key, pos.record]
  rfl

/-- **With liquidity, a finished frame reaches the burn's manager call** from `0x425f`. -/
theorem burnReachCall {F g : Frame.Run.Node} (rules : F.start.context.block.rules.stateGas = none)
    {nd : Frame.Run.Node} {ek : Option Frame.Run.Node} {M : Memory}
    {x4 p1 tl x1 x2 x3 o info liq tu x0 ret : U256} {rest : List U256}
    (pos : BurnPositionAt F g x0 M p1 tl info tu) (nz0 : liq ≠ 0)
    (len : x4.toNat < 2 ^ 64) (fmp : FmpOk M)
    (hs : SFunc.RunPrefix cert nd t_425f_c317 ek) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = x4 :: p1 :: tl :: x1 :: x2 :: x3 :: o :: info :: liq :: tu :: x0 ::
      ret :: rest)
    (hm : nd.start.state.memory.ByteEq M) :
    Reach F (BurnCallNode F g x0 liq (F.start.context.calldata.sliceD x3.toNat x4.toNat 0) ek) nd ek :=
  burnToCall rules pos nz0 len fmp hs hc hst hm rfl fun y run ctx facts => Reach.done ⟨run, ctx, facts⟩

end Blanc.Lift.UniswapV4.PositionManager.HandlerModifyCall
