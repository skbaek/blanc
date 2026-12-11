import Blanc.Lift.UniswapV4.PositionManager.HandlerMint
import Blanc.Lift.UniswapV4.PositionManager.HandlerEntry
import Blanc.Lift.UniswapV4.PositionManager.HandlerModifyCall

/-! # The mint's call to the manager's `modifyLiquidity`, and its return

Row B2f of goal `blanc-uniswap-line-v1`. After the front of the mint (`HandlerMint.mintFront`,
up to `0x4917`), the mint decodes the pool key a second time (`0x44d0`) and calls
`_modifyLiquidity` (`0x56fc`): it allocates the four parameter words `P` (tick bounds read from
the record word, the liquidity, the salt = the token id), writes the selector `0x5a6bcfda` at the
free pointer `Q₀ = P + 0x80`, encodes the pool key, the parameters and the hook data after it
(`0x43f9`, `0x444a`, `0x23c0`, as the burn does), and calls the manager (`0x5762`); it decodes the
two returned deltas, skips the subscriber notification (the record word's low byte is zero), and
checks the deltas against the caller's maxima (`0x57de`, static), then returns.

`mintCall` walks this stretch. The call's data carries the selector of `modifyLiquidity` and the
token as its ninth word (the salt), by the burn's write chain (`HandlerBurnCall.Packet`).
-/

namespace Blanc.Lift.UniswapV4.PositionManager.HandlerMintCall

open Jaune Blanc.Lift Blanc.Chain
open ApprovalWalk SubscribeWalk HandlerKit HandlerFmp HandlerBurn HandlerBurnCall HandlerMint
open HandlerModifyCall (LiqP LiqQ LenQ DataQ)

section

variable {F g : Frame.Run.Node} {S : Frame.Run.Node → Prop} {C : Frame.Run.Node → Spawn → Prop}

section checks

variable {nd : Frame.Run.Node} {ek : Option Frame.Run.Node} {ctx : CallContext} {M : Memory} {W : World}
  {rest : List U256}

/-- The negation at `0x3e06` (`int128` minimum check, then `0 - v`): it returns or reverts. -/
theorem check150 {v r : U256} (hs : SFunc.RunPrefix cert nd t_3e06_c150 ek) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = v :: r :: rest) (hm : nd.start.state.memory.ByteEq M)
    (hw : nd.start.state.world = W)
    (k : ∀ mid (n : U256), ek = some mid → mid.start.context = ctx → mid.start.state.stack = n :: rest →
      mid.start.state.memory.ByteEq M → mid.start.state.world = W → SAhead F g S C mid none) :
    SAhead F g S C nd ek := by
  dsimp only [t_3e06_c150] at hs
  step_spine_all
  refine cpsPre_branch (R := SAhead F g S C) hs hc hst hm hw ?_ ?_
  · intro nx _ hs hc hst hm hw
    dsimp only [t_3e2e_c150] at hs
    step_spine_all
    try simp only [List.set] at hst
    exact cpsPre_ret (R := SAhead F g S C) hs hc hst hm hw (fun mid => k mid _)
  · intro nx _ hs hc hst hm hw
    dsimp only [t_2bd1_c150] at hs
    step_spine_all
    refine cpsPre_jump (show cert.prog[220]? = some t_2b92_c220 from rfl) hs hc hst hm hw ?_
    intro nx hs hc hst hm hw
    dsimp only [t_2b92_c220] at hs
    step_spine_all
    exact SAhead.drop (Ahead.last hs)

/-- The maxima check's last test (`0x5803`): it returns, keeping memory, or reverts. -/
theorem from5803 {c a b r : U256} (hs : SFunc.RunPrefix cert nd t_5803_c72 ek) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = c :: a :: b :: r :: rest) (hm : nd.start.state.memory.ByteEq M)
    (hw : nd.start.state.world = W)
    (k : ∀ mid, ek = some mid → mid.start.context = ctx → mid.start.state.stack = rest →
      mid.start.state.memory.ByteEq M → mid.start.state.world = W → SAhead F g S C mid none) :
    SAhead F g S C nd ek := by
  dsimp only [t_5803_c72] at hs
  step_spine_all
  refine cpsPre_branch (R := SAhead F g S C) hs hc hst hm hw ?_ ?_
  · intro nx _ hs hc hst hm hw
    dsimp only [t_5808_c72] at hs
    step_spine_all
    exact cpsPre_ret (R := SAhead F g S C) hs hc hst hm hw k
  intro nx _ hs hc hst hm hw
  dsimp only [t_580b_c72] at hs
  step_spine_all
  refine SAhead.enterCall (show cert.prog[150]? = some t_3e06_c150 from rfl) hs hc hst hm hw ?_
  intro nx e1 _ _ hs hc hst hm hw cont
  refine check150 hs hc hst hm hw ?_
  intro mid n same hc hst hm hw
  have hs := cont mid same
  clear cont same
  show SAhead F g S C mid ek
  dsimp only [t_4222_c72] at hs
  step_spine_all
  refine SAhead.enterCall (show cert.prog[152]? = some t_581b_c152 from rfl) hs hc hst hm hw ?_
  intro nx e2 _ _ hs hc hst hm hw cont
  dsimp only [t_581b_c152] at hs
  step_spine_all
  refine cpsPre_ret (R := SAhead F g S C) hs hc hst hm hw ?_
  intro mid same hc hst hm hw
  have hs := cont mid same
  show SAhead F g S C mid ek
  dsimp only [t_1028_c72] at hs
  step_spine_all
  exact SAhead.drop (Ahead.last hs)

/-- The maxima check's second test (`0x57f4`): it returns, keeping memory, or reverts. -/
theorem from57f4 {c u y v z r : U256} (hs : SFunc.RunPrefix cert nd t_57f4_c71 ek)
    (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = c :: u :: y :: v :: z :: r :: rest) (hm : nd.start.state.memory.ByteEq M)
    (hw : nd.start.state.world = W)
    (k : ∀ mid, ek = some mid → mid.start.context = ctx → mid.start.state.stack = rest →
      mid.start.state.memory.ByteEq M → mid.start.state.world = W → SAhead F g S C mid none) :
    SAhead F g S C nd ek := by
  dsimp only [t_57f4_c71] at hs
  step_spine_all
  refine cpsPre_branch (R := SAhead F g S C) hs hc hst hm hw ?_ ?_
  · intro nx _ hs hc hst hm hw
    dsimp only [t_57f9_c71] at hs
    step_spine_all
    refine cpsPre_branch (R := SAhead F g S C) hs hc hst hm hw ?_ ?_
    · intro nx _ hs hc hst hm hw
      exact from5803 hs hc hst hm hw k
    intro nx _ hs hc hst hm hw
    dsimp only [t_585e_c71] at hs
    step_spine_all
    refine SAhead.enterCall (show cert.prog[150]? = some t_3e06_c150 from rfl) hs hc hst hm hw ?_
    intro nx e1 _ _ hs hc hst hm hw cont
    refine check150 hs hc hst hm hw ?_
    intro mid n same hc hst hm hw
    have hs := cont mid same
    clear cont same
    show SAhead F g S C mid ek
    dsimp only [t_587a_c71] at hs
    step_spine_all
    refine cpsPre_jump (show cert.prog[72]? = some t_5803_c72 from rfl) hs hc hst hm hw ?_
    intro nx hs hc hst hm hw
    exact from5803 hs hc hst hm hw k
  intro nx _ hs hc hst hm hw
  dsimp only [t_5895_c71] at hs
  step_spine_all
  refine SAhead.enterCall (show cert.prog[150]? = some t_3e06_c150 from rfl) hs hc hst hm hw ?_
  intro nx e1 _ _ hs hc hst hm hw cont
  refine check150 hs hc hst hm hw ?_
  intro mid n same hc hst hm hw
  have hs := cont mid same
  clear cont same
  show SAhead F g S C mid ek
  dsimp only [t_58b3_c71] at hs
  step_spine_all
  refine cpsPre_jump (show cert.prog[151]? = some t_1028_c151 from rfl) hs hc hst hm hw ?_
  intro nx hs hc hst hm hw
  dsimp only [t_1028_c151] at hs
  step_spine_all
  exact SAhead.drop (Ahead.last hs)

/-- **The maxima check at `0x57de`** (`validateMaxIn`): it returns, keeping memory, or reverts. -/
theorem check296 {x y z r : U256} (hs : SFunc.RunPrefix cert nd t_57de_c296 ek) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = x :: y :: z :: r :: rest) (hm : nd.start.state.memory.ByteEq M)
    (hw : nd.start.state.world = W)
    (k : ∀ mid, ek = some mid → mid.start.context = ctx → mid.start.state.stack = rest →
      mid.start.state.memory.ByteEq M → mid.start.state.world = W → SAhead F g S C mid none) :
    SAhead F g S C nd ek := by
  dsimp only [t_57de_c296] at hs
  step_spine_all
  simp only [List.set] at hst
  generalize (Bytes.toU256 [15]).signextend (x.arithmeticShiftRight (Bytes.toU256 [128]).toNat) = hiD at hst
  generalize (Bytes.toU256 [15]).signextend x = loD at hst
  refine cpsPre_branch (R := SAhead F g S C) hs hc hst hm hw ?_ ?_
  · intro nx _ hs hc hst hm hw
    exact from57f4 hs hc hst hm hw k
  · intro nx _ hs hc hst hm hw
    dsimp only [t_58f7_c296] at hs
    step_spine_all
    refine SAhead.enterCall (show cert.prog[150]? = some t_3e06_c150 from rfl) hs hc hst hm hw ?_
    intro nx e1 _ _ hs hc hst hm hw cont
    refine check150 hs hc hst hm hw ?_
    intro mid n same hc hst hm hw
    have hs := cont mid same
    clear cont same
    show SAhead F g S C mid ek
    dsimp only [t_5912_c296] at hs
    step_spine_all
    refine cpsPre_jump (show cert.prog[71]? = some t_57f4_c71 from rfl) hs hc hst hm hw ?_
    intro nx hs hc hst hm hw
    exact from57f4 hs hc hst hm hw k

end checks

/-- **The mint after its call, from `0x4925`**: the maxima check (`0x57de`, static) and the
return. -/
theorem mintTail {nd : Frame.Run.Node} {ek : Option Frame.Run.Node} {M : Memory} {W : World}
    {d0 d1 a4 a5 ret : U256} {rest : List U256}
    (hs : SFunc.RunPrefix cert nd t_4925_c319 ek) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = d0 :: d1 :: a4 :: a5 :: Bytes.toU256 [2, 181] :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W) (fmp : FmpOk M)
    (k : ∀ mid M', ek = some mid → mid.start.context = F.start.context → mid.start.state.stack = rest →
      mid.start.state.memory.ByteEq M' → FmpOk M' → Ahead F S C mid none) :
    Ahead F S C nd ek := by
  refine SAhead.start fun g _ => ?_
  dsimp only [t_4925_c319] at hs
  step_spine_all
  refine SAhead.enterCall (show cert.prog[296]? = some t_57de_c296 from rfl) hs hc hst hm hw ?_
  intro nx e1 _ _ hs hc hst hm hw cont
  refine check296 hs hc hst hm hw ?_
  intro mid same hc hst hm hw
  have hs := cont mid same
  show SAhead F g S C mid ek
  dsimp only [t_02b5_c319] at hs
  step_spine_all
  refine cpsPre_ret (R := SAhead F g S C) hs hc hst hm hw ?_
  intro mid same hc hst hm hw
  exact SAhead.drop (k mid M same hc hst hm fmp)

/-- The record word's low byte (the subscriber flag) is zero when its low 8 bits are. -/
theorem lowByte_and {I : U256} (h : I.toNat % 2 ^ 8 = 0) : (Bytes.toU256 [255]).and I = 0 := by
  apply U256.toNat_inj
  rw [U256.toNat_and, show (Bytes.toU256 [255]).toNat = 2 ^ 8 - 1 from rfl, Nat.land_comm,
    Nat.and_two_pow_sub_one_eq_mod, h]
  rfl

/-- **After the call's results, `0x57a1`**: the subscriber notification is skipped (the record
word's low byte is zero), `_modifyLiquidity` returns, and the mint finishes (`mintTail`). -/
theorem from57a1 {nd : Frame.Run.Node} {e ek : Option Frame.Run.Node} {M : Memory} {W : World}
    {x1 x2 x3 x4 x5 I a4 a5 ret : U256} {rest : List U256}
    (low : I.toNat % 2 ^ 8 = 0)
    (hs : SFunc.RunPrefix cert nd t_57a1_c70 e)
    (cont : ∀ mid, e = some mid → SFunc.RunPrefix cert mid t_4925_c319 ek)
    (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = x1 :: x2 :: x3 :: x4 :: Bytes.toU256 [73, 37] :: x5 :: I :: a4 :: a5 ::
      Bytes.toU256 [2, 181] :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W) (fmp : FmpOk M)
    (k : ∀ mid M', ek = some mid → mid.start.context = F.start.context → mid.start.state.stack = rest →
      mid.start.state.memory.ByteEq M' → FmpOk M' → Ahead F S C mid none) :
    EAhead F g S C nd e := by
  dsimp only [t_57a1_c70] at hs
  step_spine_all
  simp only [List.set] at hst
  refine cpsPre_branch (R := EAhead F g S C) hs hc hst hm hw ?_ ?_
  · intro nx _ hs hc hst hm hw
    dsimp only [t_57ad_c70] at hs
    step_spine_all
    refine cpsPre_ret (R := EAhead F g S C) hs hc hst hm hw ?_
    intro mid same hc hst hm hw
    show EAhead F g S C mid ek
    exact EAhead.drop (mintTail (cont mid same) hc hst hm hw fmp k)
  intro nx nz
  exact absurd (lowByte_and low) nz

/-- **The mint from `0x4917` to its return, with the tick range** (words `5` and `6`: `SIGNEXTEND 2`
twice of the record word `I` shifted right by `8` and by `32`). It calls the manager once (at `0x577e`), with the
selector of `modifyLiquidity`, the liquidity `L` as word 7, the token `T` as the ninth word and the hook
data `a7`/`a8` (length word 10, bytes from `0x164`), from the check's node with only
static calls between (`hCall` turns that into `C`); every other node neither stores nor spawns
but static calls. It returns with a valid free-memory pointer. `len` (the hook data's length is
below `2^64`) is the action decoder's; `low` (the record word's low byte is zero) is the front's. -/
theorem mintCallT (rules : F.start.context.block.rules.stateGas = none)
    {nd : Frame.Run.Node} {ek : Option Frame.Run.Node} {M : Memory} {W : World}
    {L I a0 T a7 a8 a4 a5 ret : U256} {rest : List U256}
    (hCall : ∀ x s, Frame.Run.spine g.run <:+ Frame.Run.spine F.run → StaticPrefix g x →
      nodeSpawn x = some s → calldataSelector s.child.message.context.calldata = V4.selModifyLiquidity →
      calldataWord s.child.message.context.calldata 5 = ((Bytes.toU256 [2]).signextend ((Bytes.toU256 [2]).signextend (I >>> (Bytes.toU256 [8]).toNat))).toNat →
      calldataWord s.child.message.context.calldata 6 = ((Bytes.toU256 [2]).signextend ((Bytes.toU256 [2]).signextend (I >>> (Bytes.toU256 [32]).toNat))).toNat →
      calldataWord s.child.message.context.calldata 7 = L.toNat →
      calldataWord s.child.message.context.calldata 8 = T.toNat →
      calldataWord s.child.message.context.calldata 10 = a8.toNat →
      (s.child.message.context.calldata.drop 0x164).take a8.toNat =
        F.start.context.calldata.sliceD a7.toNat a8.toNat 0 → C x s)
    (len : a8.toNat < 2 ^ 64) (low : I.toNat % 2 ^ 8 = 0) (fmp : FmpOk M)
    (hs : SFunc.RunPrefix cert nd t_4917_c319 ek) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = L :: Bytes.toU256 [73, 31] :: I :: a0 :: T :: a7 :: a8 ::
      Bytes.toU256 [73, 37] :: a4 :: a5 :: Bytes.toU256 [2, 181] :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (k : ∀ mid M', ek = some mid → mid.start.context = F.start.context → mid.start.state.stack = rest →
      mid.start.state.memory.ByteEq M' → FmpOk M' → Ahead F S C mid none) :
    SAhead F g S C nd ek := by
  dsimp only [t_4917_c319] at hs
  step_spine_all
  step_spine_input
  generalize CallContext.calldata _ = cdata at hst
  step_spine_all
  refine SAhead.enterCall (show cert.prog[302]? = some t_44d0_c302 from rfl) hs hc hst hm hw ?_
  intro nx ek' _ _ hs hc hst hm hw cont
  refine decodeKeyS fmp hs hc hst hm hw ?_
  intro mid K M1 same hc hst hm hw f1
  have hs := cont mid same
  clear * - rules hCall len low hs hc hst hm hw f1 k
  show SAhead F g S C mid ek
  dsimp only [t_491f_c319] at hs
  step_spine_all
  refine SAhead.enterCall (show cert.prog[295]? = some t_56fc_c295 from rfl) hs hc hst hm hw ?_
  intro nx e295 _ _ hs hc hst hm hw c295
  dsimp only [t_56fc_c295] at hs
  step_spine_all
  obtain ⟨lo, hi⟩ := f1
  generalize hP : M1.wordAt 0x40 = P at lo hi
  refine SAhead.enterCall (show cert.prog[309]? = some t_2409_c309 from rfl) hs hc hst hm hw ?_
  intro nx e2 _ _ hs hc hst hm hw cont'
  dsimp only [t_2409_c309] at hs
  step_spine_all
  rw [show (Bytes.toU256 [64]).toNat = 0x40 from rfl, hP] at hst
  refine SAhead.enterCall (show cert.prog[118]? = some t_06ae_c118 from rfl) hs hc hst hm hw ?_
  intro nx e3 _ _ hs hc hst hm hw cont2
  refine allocS hs hc hst hm hw ?_
  intro mid Q0 same hc hst hm hw above bound eq
  have hQ := alloc_four_words above eq
  have hs := cont2 mid same
  clear cont2 same eq above
  show SAhead F g S C mid e2
  dsimp only [t_02b5_c309] at hs
  step_spine_all
  refine cpsPre_ret (R := SAhead F g S C) hs hc hst hm hw ?_
  intro mid same hc hst hm hw
  have hs := cont' mid same
  obtain ⟨M2, hm, e40⟩ : ∃ M2, mid.start.state.memory.ByteEq M2 ∧ M2.wordAt 0x40 = Q0 :=
    ⟨_, hm, Memory.wordAt_write_self _ _ _⟩
  clear * - rules hCall len low hs hc hst hm hw k lo hi hQ bound e40 c295
  show SAhead F g S C mid e295
  dsimp only [t_570d_c295] at hs
  simp only [List.set] at hst
  step_spine_all
  simp only [List.set] at hst
  rw [show (Bytes.toU256 [64]).toNat = 0x40 from rfl] at hst hm
  have r40 : ((((M2.write P.toNat ((Bytes.toU256 [2]).signextend (I >>> (Bytes.toU256 [8]).toNat)).toBytes).write
      (P + Bytes.toU256 [32]).toNat ((Bytes.toU256 [2]).signextend (I >>> (Bytes.toU256 [32]).toNat)).toBytes).write
      (P + Bytes.toU256 [64]).toNat L.toBytes).write (P + Bytes.toU256 [96]).toNat T.toBytes).wordAt 0x40 = Q0 := by
    fmp_simp
    exact e40
  rw [r40] at hst hm
  have h96 : (P + Bytes.toU256 [96]).toNat = P.toNat + 96 := (fmp_add_ge lo hi (by decide)).2
  have h64 : (P + Bytes.toU256 [64]).toNat = P.toNat + 64 := (fmp_add_ge lo hi (by decide)).2
  have h32 : (P + Bytes.toU256 [32]).toNat = P.toNat + 32 := (fmp_add_ge lo hi (by decide)).2
  obtain ⟨M4, hm, pk, lq, tp⟩ : ∃ M4, nx.start.state.memory.ByteEq M4 ∧ Packet M4 Q0 P T ∧ LiqP M4 P L ∧
      HandlerModifyCall.TickP M4 P ((Bytes.toU256 [2]).signextend (I >>> (Bytes.toU256 [8]).toNat)) ((Bytes.toU256 [2]).signextend (I >>> (Bytes.toU256 [32]).toNat)) := by
    refine ⟨_, hm, ⟨selWord_read _ _, ?_, ?_⟩, ?_, ?_⟩
    · rw [Memory.wordAt_write_disjoint _ _ _ _ (Or.inr (by omega)), h96, Memory.wordAt_write_self]
    · rw [wordAt40_write_base _ (by omega), r40]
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
  clear * - rules low c295 hCall len hs hc hst hm hw k lo hi hQ bound pk lq tp
  have h4 : (Q0 + Bytes.toU256 [4]).toNat = Q0.toNat + 4 := toNat_add_small (by
    rw [show (Bytes.toU256 [4]).toNat = 4 from rfl]; omega)
  generalize Q0 + Bytes.toU256 [4] = Q at hst h4
  refine SAhead.enterCall (show cert.prog[310]? = some t_43f9_c310 from rfl) hs hc hst hm hw ?_
  intro nx ek' _ _ hs hc hst hm hw cont
  dsimp only [t_43f9_c310] at hs
  step_spine_all
  obtain ⟨M5, hm, pk, lq, tp⟩ : ∃ M5, nx.start.state.memory.ByteEq M5 ∧ Packet M5 Q0 P T ∧
      LiqP M5 P L ∧ HandlerModifyCall.TickP M5 P ((Bytes.toU256 [2]).signextend (I >>> (Bytes.toU256 [8]).toNat)) ((Bytes.toU256 [2]).signextend (I >>> (Bytes.toU256 [32]).toNat)) := ⟨_, hm, by
    repeat (first | refine Packet.write ?_ hQ lo ?_ | exact pk)
    all_goals first | omega | (rw [toNat_add_lt128 (by omega) (by decide)]; omega), by
    repeat (first | refine LiqP.write ?_ ?_ | exact lq)
    all_goals first | omega | (rw [toNat_add_lt128 (by omega) (by decide)]; omega), by
    repeat (first | refine HandlerModifyCall.TickP.write ?_ ?_ | exact tp)
    all_goals first | omega | (rw [toNat_add_lt128 (by omega) (by decide)]; omega)⟩
  simp only [List.set] at hst
  clear * - rules low c295 hCall len hs hc hst hm hw k lo hi hQ bound pk lq tp h4 cont
  refine SAhead.enterCall (show cert.prog[318]? = some t_444a_c318 from rfl) hs hc hst hm hw ?_
  intro nx ek'' _ _ hs hc hst hm hw cont'
  dsimp only [t_444a_c318] at hs
  iterate 26 step_spine
  have t1v : ∀ a, (M5.write (Q + Bytes.toU256 [160]).toNat a).wordAt (P + Bytes.toU256 [32]).toNat = ((Bytes.toU256 [2]).signextend (I >>> (Bytes.toU256 [32]).toNat)) := by
    intro a
    rw [toNat_add_lt128 (x := P) (by omega) (by decide)]
    exact (tp.write (by idx_arith)).hi
  rw [tp.lo] at hst hm
  rw [t1v] at hst hm
  clear t1v
  have liqv : ∀ a b, ((M5.write (Q + Bytes.toU256 [160]).toNat a).write (Q + Bytes.toU256 [192]).toNat
      b).wordAt (P + Bytes.toU256 [64]).toNat = L := by
    intro a b
    rw [toNat_add_lt128 (x := P) (by omega) (by decide)]
    exact ((lq.write (by idx_arith)).write (by idx_arith)).eq
  rw [liqv] at hst
  clear liqv
  have q160 : (Q + Bytes.toU256 [160]).toNat = Q0.toNat + 0xa4 := by idx_arith
  have q192 : (Q + Bytes.toU256 [192]).toNat = Q0.toNat + 0xc4 := by idx_arith
  obtain ⟨M6, hm, pk, lq, tq⟩ : ∃ M6, nx.start.state.memory.ByteEq M6 ∧ Packet M6 Q0 P T ∧
      LiqP M6 P L ∧ HandlerModifyCall.TickQ M6 Q0 ((Bytes.toU256 [2]).signextend ((Bytes.toU256 [2]).signextend (I >>> (Bytes.toU256 [8]).toNat)))
        ((Bytes.toU256 [2]).signextend ((Bytes.toU256 [2]).signextend (I >>> (Bytes.toU256 [32]).toNat))) := ⟨_, hm, by
    repeat (first | refine Packet.write ?_ hQ lo ?_ | exact pk)
    all_goals omega, by
    repeat (first | refine LiqP.write ?_ ?_ | exact lq)
    all_goals omega, by
    constructor
    · rw [Memory.wordAt_write_disjoint _ _ _ _ (Or.inr (by omega)), ← q160, Memory.wordAt_write_self]
    · rw [← q192, Memory.wordAt_write_self]⟩
  clear * - rules low c295 hCall len hs hc hst hm hw k lo hi hQ bound pk lq tq h4 cont cont'
  have : SpineStep (fun nx ek'' => SAhead F g S C nx ek'') := inferInstanceAs (SpineStep (SAhead F g S C))
  have : SpineCut (fun nx ek'' => SAhead F g S C nx ek'') := inferInstanceAs (SpineCut (SAhead F g S C))
  step_spine_all
  have salt : ∀ bs, (M6.write (Q + Bytes.toU256 [224]).toNat bs).wordAt (P + Bytes.toU256 [96]).toNat = T := by
    intro bs
    rw [toNat_add_lt128 (x := P) (by omega) (by decide)]
    exact (pk.write (j := (Q + Bytes.toU256 [224]).toNat) (bs := bs) hQ lo
      (by rw [toNat_add_lt128 (by omega) (by decide)]; omega)).2.1
  rw [salt] at hm
  obtain ⟨M7, hm, pk, lq, tq⟩ : ∃ M7, nx.start.state.memory.ByteEq M7 ∧ Packet2 M7 Q0 T ∧
      LiqQ M7 Q0 L ∧ HandlerModifyCall.TickQ M7 Q0
        ((Bytes.toU256 [2]).signextend ((Bytes.toU256 [2]).signextend (I >>> (Bytes.toU256 [8]).toNat))) ((Bytes.toU256 [2]).signextend ((Bytes.toU256 [2]).signextend (I >>> (Bytes.toU256 [32]).toNat))) := ⟨_, hm, by
    refine Packet2.write (Packet.copy (pk.write hQ lo ?_) lo hQ ?_) (by omega) ?_
    all_goals first | omega | idx_arith, by
    refine LiqQ.write (LiqQ.write (HandlerModifyCall.LiqQ.copy ?_) ?_) ?_
    all_goals first | omega | idx_arith, by
    repeat (first | refine HandlerModifyCall.TickQ.write ?_ ?_ | exact tq)
    all_goals first | omega | idx_arith⟩
  simp only [List.set] at hst
  clear * - rules low c295 hCall len hs hc hst hm hw k lo hi hQ bound pk lq tq h4 cont cont'
  refine cpsPre_jump (show cert.prog[166]? = some t_23c0_c166 from rfl) hs hc hst hm hw ?_
  intro nx hs hc hst hm hw
  dsimp only [t_23c0_c166] at hs
  step_spine_all
  simp only [List.set] at hst
  have hH : (Q + Bytes.toU256 [1, 64]).toNat = Q0.toNat + 0x144 := by
    rw [toNat_add_lt128 (by omega) (by decide), c1_64]
    omega
  generalize Q + Bytes.toU256 [1, 64] = H at hst hm hH
  obtain ⟨M8, hm, pk, lq, ln, tq⟩ : ∃ M8, nx.start.state.memory.ByteEq M8 ∧ Packet2 M8 Q0 T ∧
      LiqQ M8 Q0 L ∧ LenQ M8 Q0 a8 ∧ HandlerModifyCall.TickQ M8 Q0
        ((Bytes.toU256 [2]).signextend ((Bytes.toU256 [2]).signextend (I >>> (Bytes.toU256 [8]).toNat))) ((Bytes.toU256 [2]).signextend ((Bytes.toU256 [2]).signextend (I >>> (Bytes.toU256 [32]).toNat))) :=
    ⟨_, hm, pk.write (by omega) (by omega), lq.write (by omega), HandlerModifyCall.LenQ.copy hH,
      tq.write (by omega)⟩
  have hH32 : (H + Bytes.toU256 [32]).toNat = Q0.toNat + 0x164 := by
    rw [toNat_add_lt128 (by omega) (by decide), c32]
    omega
  refine cpsPre_calldatacopy (R := SAhead F g S C) hs hc hst hm hw ?_
  intro nx hs hc hst hm hw
  obtain ⟨M9, hm, pk, lq, ln, dq, tq⟩ : ∃ M9, nx.start.state.memory.ByteEq M9 ∧ Packet2 M9 Q0 T ∧
      LiqQ M9 Q0 L ∧ LenQ M9 Q0 a8 ∧
      DataQ M9 Q0 (F.start.context.calldata.sliceD a7.toNat a8.toNat 0) ∧
      HandlerModifyCall.TickQ M9 Q0
        ((Bytes.toU256 [2]).signextend ((Bytes.toU256 [2]).signextend (I >>> (Bytes.toU256 [8]).toNat))) ((Bytes.toU256 [2]).signextend ((Bytes.toU256 [2]).signextend (I >>> (Bytes.toU256 [32]).toNat))) :=
    ⟨_, hm, pk.write (by omega) (by omega), lq.write (by omega), ln.write (by omega),
      HandlerModifyCall.DataQ.copy hH32, tq.write (by omega)⟩
  clear * - rules low c295 hCall len hs hc hst hm hw k lo hi hQ bound pk lq ln dq tq h4 cont cont' hH hH32
  step_spine_all
  have hHx : (H + a8).toNat = H.toNat + a8.toNat := toNat_add_lt128 (by omega) (by omega)
  obtain ⟨M10, hm, pk, lq, ln, dq, tq⟩ : ∃ M10, nx.start.state.memory.ByteEq M10 ∧ Packet2 M10 Q0 T ∧
      LiqQ M10 Q0 L ∧ LenQ M10 Q0 a8 ∧
      DataQ M10 Q0 (F.start.context.calldata.sliceD a7.toNat a8.toNat 0) ∧
      HandlerModifyCall.TickQ M10 Q0
        ((Bytes.toU256 [2]).signextend ((Bytes.toU256 [2]).signextend (I >>> (Bytes.toU256 [8]).toNat))) ((Bytes.toU256 [2]).signextend ((Bytes.toU256 [2]).signextend (I >>> (Bytes.toU256 [32]).toNat))) :=
    ⟨_, hm, pk.write (by omega) (by rw [toNat_add_lt128 (by omega) (by decide), hHx, c32]; omega),
      lq.write (by rw [toNat_add_lt128 (by omega) (by decide), hHx, c32]; omega),
      ln.write (by rw [toNat_add_lt128 (by omega) (by decide), hHx, c32]; omega),
      dq.write (by rw [sliceD_length, toNat_add_lt128 (by omega) (by decide), hHx, c32]; omega),
      tq.write (by rw [toNat_add_lt128 (by omega) (by decide), hHx, c32]; omega)⟩
  have hE : Q0.toNat + 0x124 ≤ ((a8 + Bytes.toU256 [31]).and (Bytes.toU256 [255, 255, 255, 255, 255, 255,
      255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
      255, 255, 255, 255, 224]) + H + Bytes.toU256 [32]).toNat ∧
      ((a8 + Bytes.toU256 [31]).and (Bytes.toU256 [255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
      255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
      224]) + H + Bytes.toU256 [32]).toNat < 2 ^ 128 ∧
      Q0.toNat + 0x164 + a8.toNat ≤ ((a8 + Bytes.toU256 [31]).and (Bytes.toU256 [255, 255, 255, 255,
      255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
      255, 255, 255, 255, 255, 255, 255, 224]) + H + Bytes.toU256 [32]).toNat := by
    have h31 : (a8 + Bytes.toU256 [31]).toNat = a8.toNat + 31 := by
      rw [toNat_add_lt128 (by omega) (by decide), c31]
    have hr := and_toNat_le (a8 + Bytes.toU256 [31]) (Bytes.toU256 [255, 255, 255, 255, 255, 255, 255,
      255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
      255, 255, 255, 255, 224])
    have hrlo : ((a8 + Bytes.toU256 [31]).and (Bytes.toU256 [255, 255, 255, 255, 255, 255, 255,
        255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
        255, 255, 255, 255, 224])).toNat = 32 * ((a8.toNat + 31) / 32) := by
      rw [U256.toNat_and, h31]
      exact ModifyCallHead.and_mask32 _ (by omega)
    rw [h31] at hr
    generalize ((a8 + Bytes.toU256 [31]).and _) = r at hr hrlo ⊢
    have h2 : (r + H).toNat = r.toNat + H.toNat := toNat_add_lt128 (by omega) (by omega)
    rw [toNat_add_lt128 (by omega) (by decide), h2, c32]
    omega
  generalize ((a8 + Bytes.toU256 [31]).and _) + H + Bytes.toU256 [32] = E at hst hE
  simp only [List.set] at hst
  clear * - rules low c295 hCall hs hc hst hm hw k lo hi hQ bound pk lq ln dq tq cont cont' hE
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
  show SAhead F g S C mid e295
  dsimp only [t_5762_c295] at hs
  step_spine_all
  clear * - rules low c295 hCall hs hc hst hm hw k lo hi hQ bound pk lq ln dq tq hE
  apply cpsPre_gas hs hc hst hm hw
  intro nx _ hs hc hst hm hw
  show SAhead F g S C nx e295
  refine SAhead.callE (rules ▸ rfl) hs hc hst hm ?_ ?_
  · intro loc pre s sp data
    have size : 0x124 ≤ (E - Q0).toNat := by rw [PoolManager.toNat_sub_of_le (by omega)]; omega
    obtain ⟨sel, word⟩ := pk.calldata size
    have liq := lq.calldata (le_trans (by decide) size)
    have hl := ln.calldata (n := a8) (m := (E - Q0).toNat) (by
      rw [PoolManager.toNat_sub_of_le (by omega)]; omega)
    have hd := dq.calldata (m := (E - Q0).toNat) (by
      rw [sliceD_length, PoolManager.toNat_sub_of_le (by omega)]; omega)
    rw [sliceD_length] at hd
    obtain ⟨t5, t6⟩ := tq.calldata (n := (E - Q0).toNat) (le_trans (by decide) size)
    rw [← data] at sel word liq hl hd t5 t6
    exact hCall nx s loc pre sp sel t5 t6 liq word hl hd
  intro nx flag bytes hs hc hst _ hm
  have hw : nx.start.state.world = nx.start.state.world := rfl
  have f1 : FmpOk (M10.write Q0.toNat bytes) := by
    rw [FmpOk, Memory.wordAt_fmp_write _ _ (by omega), pk.2.2]
    exact ⟨by omega, bound⟩
  obtain ⟨M11, hm, f1⟩ : ∃ M11, nx.start.state.memory.ByteEq M11 ∧ FmpOk M11 := ⟨_, hm, f1⟩
  have q80 : 0x80 ≤ Q0.toNat := by omega
  clear * - rules low c295 hs hc hst hm hw k f1 q80
  show EAhead F g S C nx e295
  step_spine_all
  refine cpsPre_branch (R := EAhead F g S C) hs hc hst hm hw ?_ ?_
  swap
  · intro nx _ hs hc hst hm hw
    dsimp only [t_13c9_c295] at hs
    step_spine_all
    refine cpsPre_jump (show cert.prog[313]? = some t_23fe_c313 from rfl) hs hc hst hm hw ?_
    intro nx hs _ _ _ _
    exact EAhead.drop (hs.ahead_of_closed quiet_checked closed_checked (by decide +kernel))
  intro nx _ hs hc hst hm hw
  dsimp only [t_5799_c295] at hs
  step_spine_all
  simp only [List.set] at hst
  refine cpsPre_branch (R := EAhead F g S C) hs hc hst hm hw ?_ ?_
  · intro nx _ hs hc hst hm hw
    exact from57a1 low hs c295 hc hst hm hw f1 k
  intro nx _ hs hc hst hm hw
  dsimp only [t_57ba_c295] at hs
  step_spine_all
  apply cpsPre_returndatasize hs hc hst hm hw
  intro nx _ hs hc hst hm hw
  show EAhead F g S C nx e295
  step_spine_all
  refine cpsPre_branch (R := EAhead F g S C) hs hc hst hm hw ?_ ?_
  · intro nx _ hs hc hst hm hw
    try simp only [List.set] at hst
    dsimp only [t_57cd_c295] at hs
    step_spine_all
    refine EAhead.enterCall (show cert.prog[118]? = some t_06ae_c118 from rfl) hs hc hst hm hw ?_
    intro nx ek' hs hc hst hm hw cont
    refine allocE hs hc hst hm hw ?_
    intro mid n same hc hst hm hw above bound
    have hs := cont mid same
    obtain ⟨M12, hm, f2⟩ : ∃ M12, mid.start.state.memory.ByteEq M12 ∧ FmpOk M12 :=
      ⟨_, hm, FmpOk.set (by omega) bound⟩
    clear * - low c295 hs hc hst hm hw k f2
    show EAhead F g S C mid e295
    dsimp only [t_4393_c295] at hs
    step_spine_all
    refine EAhead.enterCall (show cert.prog[311]? = some t_43e3_c311 from rfl) hs hc hst hm hw ?_
    intro nx ek' hs hc hst hm hw cont
    refine decode311 hs hc hst hm hw ?_
    intro mid v1 v2 same hc hst hm hw
    have hs := cont mid same
    show EAhead F g S C mid e295
    dsimp only [t_57d6_c295] at hs
    step_spine_all
    refine cpsPre_jump (show cert.prog[70]? = some t_57a1_c70 from rfl) hs hc hst hm hw ?_
    intro nx hs hc hst hm hw
    try simp only [List.set] at hst
    exact from57a1 low hs c295 hc hst hm hw f2 k
  intro nx _ hs hc hst hm hw
  try simp only [List.set] at hst
  dsimp only [t_43a7_c295] at hs
  step_spine_all
  apply cpsPre_returndatasize hs hc hst hm hw
  intro nx _ hs hc hst hm hw
  show EAhead F g S C nx e295
  step_spine_all
  refine EAhead.enterCall (show cert.prog[312]? = some t_4389_c312 from rfl) hs hc hst hm hw ?_
  intro nx ek' hs hc hst hm hw cont
  dsimp only [t_4389_c312] at hs
  step_spine_all
  refine EAhead.enterCall (show cert.prog[118]? = some t_06ae_c118 from rfl) hs hc hst hm hw ?_
  intro nx ek'' hs hc hst hm hw cont'
  refine allocE hs hc hst hm hw ?_
  intro mid n same hc hst hm hw above bound
  have hs := cont' mid same
  obtain ⟨M12, hm, f2⟩ : ∃ M12, mid.start.state.memory.ByteEq M12 ∧ FmpOk M12 :=
    ⟨_, hm, FmpOk.set (by omega) bound⟩
  clear * - low c295 hs hc hst hm hw k f2 cont
  show EAhead F g S C mid ek'
  dsimp only [t_4393_c312] at hs
  step_spine_all
  refine cpsPre_jump (show cert.prog[311]? = some t_43e3_c311 from rfl) hs hc hst hm hw ?_
  intro nx hs hc hst hm hw
  refine decode311 hs hc hst hm hw ?_
  intro mid v1 v2 same hc hst hm hw
  have hs := cont mid same
  show EAhead F g S C mid e295
  dsimp only [t_57d6_c295] at hs
  step_spine_all
  refine cpsPre_jump (show cert.prog[70]? = some t_57a1_c70 from rfl) hs hc hst hm hw ?_
  intro nx hs hc hst hm hw
  try simp only [List.set] at hst
  exact from57a1 low hs c295 hc hst hm hw f2 k

/-- **The mint from `0x4917` to its return.** It calls the manager once (at `0x577e`), with the
selector of `modifyLiquidity`, the liquidity `L` as word 7, the token `T` as the ninth word and the hook
data `a7`/`a8` (length word 10, bytes from `0x164`), from the check's node with only
static calls between (`hCall` turns that into `C`); every other node neither stores nor spawns
but static calls. It returns with a valid free-memory pointer. `len` (the hook data's length is
below `2^64`) is the action decoder's; `low` (the record word's low byte is zero) is the front's. -/
theorem mintCallL (rules : F.start.context.block.rules.stateGas = none)
    {nd : Frame.Run.Node} {ek : Option Frame.Run.Node} {M : Memory} {W : World}
    {L I a0 T a7 a8 a4 a5 ret : U256} {rest : List U256}
    (hCall : ∀ x s, Frame.Run.spine g.run <:+ Frame.Run.spine F.run → StaticPrefix g x →
      nodeSpawn x = some s → calldataSelector s.child.message.context.calldata = V4.selModifyLiquidity →
      calldataWord s.child.message.context.calldata 7 = L.toNat →
      calldataWord s.child.message.context.calldata 8 = T.toNat →
      calldataWord s.child.message.context.calldata 10 = a8.toNat →
      (s.child.message.context.calldata.drop 0x164).take a8.toNat =
        F.start.context.calldata.sliceD a7.toNat a8.toNat 0 → C x s)
    (len : a8.toNat < 2 ^ 64) (low : I.toNat % 2 ^ 8 = 0) (fmp : FmpOk M)
    (hs : SFunc.RunPrefix cert nd t_4917_c319 ek) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = L :: Bytes.toU256 [73, 31] :: I :: a0 :: T :: a7 :: a8 ::
      Bytes.toU256 [73, 37] :: a4 :: a5 :: Bytes.toU256 [2, 181] :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (k : ∀ mid M', ek = some mid → mid.start.context = F.start.context → mid.start.state.stack = rest →
      mid.start.state.memory.ByteEq M' → FmpOk M' → Ahead F S C mid none) :
    SAhead F g S C nd ek :=
  mintCallT rules (fun x s loc pre sp sel _ _ liq word hl hd => hCall x s loc pre sp sel liq word hl hd)
    len low fmp hs hc hst hm hw k

/-- **The mint from `0x4917`** (`mintCallL` without the liquidity word and the hook data). -/
theorem mintCall (rules : F.start.context.block.rules.stateGas = none)
    {nd : Frame.Run.Node} {ek : Option Frame.Run.Node} {M : Memory} {W : World}
    {L I a0 T a7 a8 a4 a5 ret : U256} {rest : List U256}
    (hCall : ∀ x s, Frame.Run.spine g.run <:+ Frame.Run.spine F.run → StaticPrefix g x →
      nodeSpawn x = some s → calldataSelector s.child.message.context.calldata = V4.selModifyLiquidity →
      calldataWord s.child.message.context.calldata 8 = T.toNat → C x s)
    (len : a8.toNat < 2 ^ 64) (low : I.toNat % 2 ^ 8 = 0) (fmp : FmpOk M)
    (hs : SFunc.RunPrefix cert nd t_4917_c319 ek) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = L :: Bytes.toU256 [73, 31] :: I :: a0 :: T :: a7 :: a8 ::
      Bytes.toU256 [73, 37] :: a4 :: a5 :: Bytes.toU256 [2, 181] :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (k : ∀ mid M', ek = some mid → mid.start.context = F.start.context → mid.start.state.stack = rest →
      mid.start.state.memory.ByteEq M' → FmpOk M' → Ahead F S C mid none) :
    SAhead F g S C nd ek :=
  mintCallL rules (fun x s loc pre sp sel _ word _ _ => hCall x s loc pre sp sel word) len low fmp hs hc hst hm hw k



end

/-! ### The mint body as a handler

`mintSpec` states the mint body's walk in the action loop's shape (`HandlerEntry.HandlerSpec`). -/

/-- **The mint body (`0x478a`, action `0x02`) walks to its return**: every store is a
`MintStore`; its one message that is not static is the manager's `modifyLiquidity`, with the token
`T` as the salt, made after the `ALREADY_MINTED` check's node `g` for `T` with only static calls
between (`hCall`). -/
theorem mintSpec {F : Frame.Run.Node} {S : Frame.Run.Node → Prop} {C : Frame.Run.Node → Spawn → Prop}
    (rules : F.start.context.block.rules.stateGas = none) (hS : ∀ x, MintStore F x → S x)
    (hCall : ∀ g (T : U256) x s, MintAt F g T → T.toBytes ++ (2 : U256).toBytes ∈ hashed F →
      Frame.Run.spine g.run <:+ Frame.Run.spine F.run → StaticPrefix g x → nodeSpawn x = some s →
      calldataSelector s.child.message.context.calldata = V4.selModifyLiquidity →
      calldataWord s.child.message.context.calldata 8 = T.toNat → C x s) :
    HandlerEntry.HandlerSpec F S C t_478a_c268 9 := by
  intro nd ek M args ret rest hlen pre fmp hs hc hst hm k
  match args, hlen, pre, hst with
  | [a0, a1, a2, a3, a4, a5, a6, a7, a8], _, pre, hst =>
    exact mintFront hS hs hc hst hm rfl fmp fun _ g T _ _ _ _ mintAt seen2 hs hc hst hm hw f low =>
      mintCall rules (hCall g T · · mintAt seen2) pre low f hs hc hst hm hw k

end Blanc.Lift.UniswapV4.PositionManager.HandlerMintCall
