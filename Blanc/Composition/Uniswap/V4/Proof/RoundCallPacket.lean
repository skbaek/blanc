import Blanc.Composition.Uniswap.V4.Proof.RoundCallsRequest

/-! The selector carried by the liquidity round's manager call. -/

namespace Blanc.V4.Proof.RoundCallsRequest

open Jaune Blanc.Chain Blanc.V4 Blanc.Lift
open Blanc.Lift.UniswapV4.PositionManager
open HandlerKit HandlerEntry HandlerBurnCall SubscribeWalk TailKit

private theorem read_selector_write (M : Memory) (q d : U256) (bs : Bytes)
    (afterHead : 4 ≤ d.toNat) (fits : d.toNat + bs.length ≤ 2 ^ 256) :
    ((M.write (q + d).toNat bs).read q.toNat 4).1 = (M.read q.toNat 4).1 := by
  apply read_write_ne
  rw [WordBits.toNat_add_lt]
  have hq := U256.toNat_lt q
  have hd := U256.toNat_lt d
  by_cases h : q.toNat + d.toNat < 2 ^ 256
  · right
    rw [Nat.mod_eq_of_lt h]
    omega
  · left
    rw [show q.toNat + d.toNat = (q.toNat + d.toNat - 2 ^ 256) + 2 ^ 256 by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega

private theorem add_sub_base (q offset : U256) : q + offset - q = offset := by
  open WordRepresentation in
  apply WordBits.U256.eq_of_encode
  rw [encode_sub, encode_add, BitVec.add_comm, BitVec.add_sub_cancel]

private def packetEnd (q n : U256) : U256 :=
  (n + 31).and 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0 +
    (q + 4 + 0x140) + 32

private theorem size_ge_four (q n : U256) (len : n.toNat < 2 ^ 64) :
    4 ≤ (packetEnd q n - q).toNat := by
  unfold packetEnd
  generalize hp : (n + 31).and 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0 = padded
  have h31 : (n + (31 : U256)).toNat = n.toNat + 31 := by
    rw [WordBits.toNat_add_lt, show (31 : U256).toNat = 31 from rfl, Nat.mod_eq_of_lt (by omega)]
  have hpadded : padded.toNat ≤ n.toNat + 31 := by
    rw [← hp, ← h31]
    exact and_toNat_le _ _
  rw [U256.add_comm (xs := padded), WordBits.U256.add_assoc q 4 0x140,
    WordBits.U256.add_assoc q (4 + 0x140) padded, WordBits.U256.add_assoc q (4 + 0x140 + padded) 32,
    add_sub_base, WordBits.toNat_add_lt, show (32 : U256).toNat = 32 from rfl,
    WordBits.toNat_add_lt, show ((4 + 0x140 : U256)).toNat = 324 from rfl,
    Nat.mod_eq_of_lt (by omega : 324 + padded.toNat < 2 ^ 256),
    Nat.mod_eq_of_lt (by omega)]
  omega

private theorem encodeTailEnds {F nd : Frame.Run.Node} {ek : Option Frame.Run.Node}
    {M : Memory} {dataStart dataEnd outSize keep : U256} {rest : List U256}
    (rules : F.start.context.block.rules.stateGas = none)
    (hs : SFunc.RunPrefix cert nd t_5762_c295 ek) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = dataEnd :: dataStart :: dataStart :: outSize :: keep :: rest)
    (hm : nd.start.state.memory.ByteEq M)
    (sel : (M.read dataStart.toNat 4).1 = HandlerBurnCall.selBytes)
    (long : 4 ≤ (dataEnd - dataStart).toNat) : Ends F (RoundCalled F) nd ek := by
  have stepInst : SpineStep (fun nx ek => Ends F (RoundCalled F) nx ek) :=
    inferInstanceAs (SpineStep (Ends F (RoundCalled F)))
  have cutInst : SpineCut (fun nx ek => Ends F (RoundCalled F) nx ek) :=
    inferInstanceAs (SpineCut (Ends F (RoundCalled F)))
  have hw : nd.start.state.world = nd.start.state.world := rfl
  dsimp only [t_5762_c295] at hs
  step_spine_all
  refine cpsPre_gas hs hc hst hm hw ?_
  intro nx _ hs hc hst hm hw
  refine ends_callData rules hs hc hst hm ?_ ?_
  · intro member sp spawn recipient data ok
    refine ⟨_, member, sp, spawn, recipient.trans (by decide +kernel), ?_, ok⟩
    rw [data, calldataSelector_read _ long, sel, selModifyLiquidity_bytes]
  · intro nx hs hc hst
    have hm := Memory.ByteEq.refl nx.start.state.memory
    have hw : nx.start.state.world = nx.start.state.world := rfl
    step_spine_all
    refine cpsPre_branch (R := Ends F (RoundCalled F)) hs hc hst hm hw ?_ ?_
    · intro nx hz hs hc hst hm hw
      exact absurd hz (by decide)
    · intro nx _ hs hc hst hm hw
      dsimp only [t_13c9_c295] at hs
      step_spine_all
      refine cpsPre_jump (R := Ends F (RoundCalled F))
        (show cert.prog[313]? = some t_23fe_c313 from rfl) hs hc hst hm hw ?_
      intro nx hs _ _ _ _
      exact TailWalk.closed hs
        ⟨⟨_, _, SubscribeWalk.quiet_checked, SubscribeWalk.closed_checked, by decide +kernel⟩, by decide +kernel⟩

private theorem read_selector_word (M : Memory) (q d v : U256)
    (afterHead : 4 ≤ d.toNat) (fits : d.toNat + 32 ≤ 2 ^ 256) :
    ((M.write (q + d).toNat v.toBytes).read q.toNat 4).1 = (M.read q.toNat 4).1 :=
  read_selector_write M q d _ afterHead (by simpa only [U256.length_toBytes] using fits)

private theorem encode166Ends {F nd : Frame.Run.Node} {ek : Option Frame.Run.Node}
    {M : Memory} {W : World} {q off n ret : U256} {rest : List U256}
    (len : n.toNat < 2 ^ 64)
    (hs : SFunc.RunPrefix cert nd t_23c0_c166 ek) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = off :: n :: (q + 4 + 0x140) :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (sel : (M.read q.toNat 4).1 = HandlerBurnCall.selBytes)
    (k : ∀ mid (M' : Memory), ek = some mid → mid.start.context = F.start.context →
      mid.start.state.stack = packetEnd q n :: rest →
      mid.start.state.memory.ByteEq M' → mid.start.state.world = W →
      (M'.read q.toNat 4).1 = HandlerBurnCall.selBytes → Ends F (RoundCalled F) mid none) :
    Ends F (RoundCalled F) nd ek := by
  have stepInst : SpineStep (fun nx ek => Ends F (RoundCalled F) nx ek) :=
    inferInstanceAs (SpineStep (Ends F (RoundCalled F)))
  have cutInst : SpineCut (fun nx ek => Ends F (RoundCalled F) nx ek) :=
    inferInstanceAs (SpineCut (Ends F (RoundCalled F)))
  dsimp only [t_23c0_c166] at hs
  step_spine_all
  simp only [List.set] at hst
  refine cpsPre_calldatacopy (R := Ends F (RoundCalled F)) hs hc hst hm hw ?_
  intro nx hs hc hst hm hw
  step_spine_all
  simp only [List.set] at hst
  simp only [WordBits.U256.add_assoc] at hm
  have d0 : (4 + 0x140 : U256).toNat = 324 := rfl
  have d1 : (4 + (0x140 + Bytes.toU256 [32]) : U256).toNat = 356 := rfl
  have d2 : (4 + (0x140 + (n + Bytes.toU256 [32])) : U256).toNat = 356 + n.toNat := by
    rw [← WordBits.U256.add_assoc 0x140 n (Bytes.toU256 [32]),
      ← WordBits.U256.add_assoc 4 (0x140 + n) (Bytes.toU256 [32]),
      ← WordBits.U256.add_assoc 4 0x140 n, WordBits.toNat_add_lt, WordBits.toNat_add_lt, d0,
      show (Bytes.toU256 [32]).toNat = 32 from rfl, Nat.mod_eq_of_lt (by omega : 324 + n.toNat < 2 ^ 256),
      Nat.mod_eq_of_lt (by omega)]
    omega
  obtain ⟨M', hm, sel'⟩ : ∃ M' : Memory,
      nx.start.state.memory.ByteEq M' ∧ (M'.read q.toNat 4).1 = HandlerBurnCall.selBytes := by
    refine ⟨_, hm, ?_⟩
    rw [read_selector_word _ q (4 + (0x140 + (n + Bytes.toU256 [32]))) _ (by omega) (by omega),
      read_selector_write _ q (4 + (0x140 + Bytes.toU256 [32])) _ (by omega) (by rw [sliceD_length]; omega),
      read_selector_word _ q (4 + 0x140) _ (by decide) (by decide), sel]
  clear * - hs hc hst hm hw sel' k
  refine cpsPre_ret (R := Ends F (RoundCalled F)) hs hc hst hm hw ?_
  intro mid same hc hst hm hw
  exact k mid _ same hc hst hm hw sel'

private theorem encode318Ends {F nd : Frame.Run.Node} {ek : Option Frame.Run.Node}
    {M : Memory} {W : World} {q p off n ret : U256} {rest : List U256}
    (len : n.toNat < 2 ^ 64)
    (hs : SFunc.RunPrefix cert nd t_444a_c318 ek) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = p :: Bytes.toU256 [96] :: (q + 4) ::
      Bytes.toU256 [1, 64] :: n :: off :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (sel : (M.read q.toNat 4).1 = HandlerBurnCall.selBytes)
    (k : ∀ mid (M' : Memory), ek = some mid → mid.start.context = F.start.context →
      mid.start.state.stack = packetEnd q n :: rest →
      mid.start.state.memory.ByteEq M' → mid.start.state.world = W →
      (M'.read q.toNat 4).1 = HandlerBurnCall.selBytes → Ends F (RoundCalled F) mid none) :
    Ends F (RoundCalled F) nd ek := by
  have stepInst : SpineStep (fun nx ek => Ends F (RoundCalled F) nx ek) :=
    inferInstanceAs (SpineStep (Ends F (RoundCalled F)))
  have cutInst : SpineCut (fun nx ek => Ends F (RoundCalled F) nx ek) :=
    inferInstanceAs (SpineCut (Ends F (RoundCalled F)))
  dsimp only [t_444a_c318] at hs
  step_spine_all
  simp only [List.set] at hst
  simp only [WordBits.U256.add_assoc] at hm
  obtain ⟨M', hm, sel'⟩ : ∃ M' : Memory,
      nx.start.state.memory.ByteEq M' ∧ (M'.read q.toNat 4).1 = HandlerBurnCall.selBytes := by
    refine ⟨_, hm, ?_⟩
    rw [read_selector_word _ q (4 + Bytes.toU256 [1, 32]) _ (by decide) (by decide),
      read_selector_word _ q (4 + Bytes.toU256 [1, 0]) _ (by decide) (by decide),
      read_selector_word _ q (4 + Bytes.toU256 [224]) _ (by decide) (by decide),
      read_selector_word _ q (4 + Bytes.toU256 [192]) _ (by decide) (by decide),
      read_selector_word _ q (4 + Bytes.toU256 [160]) _ (by decide) (by decide), sel]
  refine cpsPre_jump (R := Ends F (RoundCalled F))
    (show cert.prog[166]? = some t_23c0_c166 from rfl) hs hc hst hm hw ?_
  intro nx hs hc hst hm hw
  exact encode166Ends len hs hc hst hm hw sel' k

private theorem encode310Ends {F nd : Frame.Run.Node} {ek : Option Frame.Run.Node}
    {M : Memory} {W : World} {q p kp off n ret : U256} {rest : List U256}
    (len : n.toNat < 2 ^ 64)
    (hs : SFunc.RunPrefix cert nd t_43f9_c310 ek) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = (q + 4) :: kp :: p :: off :: n :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (sel : (M.read q.toNat 4).1 = HandlerBurnCall.selBytes)
    (k : ∀ mid (M' : Memory), ek = some mid → mid.start.context = F.start.context →
      mid.start.state.stack = packetEnd q n :: rest →
      mid.start.state.memory.ByteEq M' → mid.start.state.world = W →
      (M'.read q.toNat 4).1 = HandlerBurnCall.selBytes → Ends F (RoundCalled F) mid none) :
    Ends F (RoundCalled F) nd ek := by
  have stepInst : SpineStep (fun nx ek => Ends F (RoundCalled F) nx ek) :=
    inferInstanceAs (SpineStep (Ends F (RoundCalled F)))
  have cutInst : SpineCut (fun nx ek => Ends F (RoundCalled F) nx ek) :=
    inferInstanceAs (SpineCut (Ends F (RoundCalled F)))
  dsimp only [t_43f9_c310] at hs
  step_spine_all
  simp only [List.set] at hst
  simp only [WordBits.U256.add_assoc] at hm
  obtain ⟨M', hm, sel'⟩ : ∃ M' : Memory,
      nx.start.state.memory.ByteEq M' ∧ (M'.read q.toNat 4).1 = HandlerBurnCall.selBytes := by
    refine ⟨_, hm, ?_⟩
    rw [read_selector_word _ q (4 + Bytes.toU256 [128]) _ (by decide) (by decide),
      read_selector_word _ q (4 + Bytes.toU256 [96]) _ (by decide) (by decide),
      read_selector_word _ q (4 + Bytes.toU256 [64]) _ (by decide) (by decide),
      read_selector_word _ q (4 + Bytes.toU256 [32]) _ (by decide) (by decide),
      read_selector_word _ q 4 _ (by decide) (by decide), sel]
  clear * - stepInst cutInst len hs hc hst hm hw sel' k
  refine LoopWalkF.enterCall (R := Ends F (RoundCalled F))
    (show cert.prog[318]? = some t_444a_c318 from rfl) hs hc hst hm hw ?_
  intro nx e318 hs hc hst hm hw cont318
  refine Ends.irr (encode318Ends len hs hc hst hm hw sel' ?_)
  intro mid M' same hc hst hm hw sel
  have hs := cont318 mid same
  refine Ends.irr (e := ek) (e' := none) ?_
  clear * - stepInst cutInst hs hc hst hm hw sel k
  dsimp only [t_0339_c2] at hs
  step_spine_all
  refine cpsPre_ret (R := Ends F (RoundCalled F)) hs hc hst hm hw ?_
  intro mid same hc hst hm hw
  exact k mid _ same hc hst hm hw sel

/-- From entry 295, a finishing frame sent a successful manager call with the liquidity selector. -/
theorem modify295Ends {F nd : Frame.Run.Node} {ek : Option Frame.Run.Node} {M : Memory}
    {info kp neg tok hoff hlen ret : U256} {rest : List U256}
    (rules : F.start.context.block.rules.stateGas = none) (len : hlen.toNat < 2 ^ 64)
    (hs : SFunc.RunPrefix cert nd t_56fc_c295 ek) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = info :: kp :: neg :: tok :: hoff :: hlen :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq M) : Ends F (RoundCalled F) nd ek := by
  have stepInst : SpineStep (fun nx ek => Ends F (RoundCalled F) nx ek) :=
    inferInstanceAs (SpineStep (Ends F (RoundCalled F)))
  have cutInst : SpineCut (fun nx ek => Ends F (RoundCalled F) nx ek) :=
    inferInstanceAs (SpineCut (Ends F (RoundCalled F)))
  have hw : nd.start.state.world = nd.start.state.world := rfl
  dsimp only [t_56fc_c295] at hs
  step_spine_all
  refine Ends.call fin_checked (by decide +kernel) (show cert.prog[309]? = some t_2409_c309 from rfl)
    (show cert.entries[309]? = some ⟨0x2409, [.ret], 1⟩ from rfl) hs hst ?_
  intro mid mc ⟨out, outLen, hst⟩ hs
  have hc := mc.trans hc
  have hm := Memory.ByteEq.refl mid.start.state.memory
  have hw : mid.start.state.world = mid.start.state.world := rfl
  obtain ⟨P, rfl⟩ : ∃ P, out = [P] := by
    match out, outLen with
    | [P], _ => exact ⟨P, rfl⟩
  simp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil,
    List.drop_succ_cons, List.drop_zero, List.set] at hst
  clear * - stepInst cutInst rules len hs hc hst hm hw
  dsimp only [t_570d_c295] at hs
  iterate 31 step_spine
  obtain ⟨M1, hm⟩ : ∃ M1 : Memory, nx.start.state.memory.ByteEq M1 := ⟨_, hm⟩
  clear * - stepInst cutInst rules len hs hc hst hm hw
  step_spine
  generalize M1.wordAt (Bytes.toU256 [64]).toNat = q at hst
  step_spine_all
  simp only [List.set] at hst
  obtain ⟨M2, hm, sel⟩ : ∃ M2 : Memory,
      nx.start.state.memory.ByteEq M2 ∧ (M2.read q.toNat 4).1 = HandlerBurnCall.selBytes :=
    ⟨_, hm, selWord_read _ _⟩
  clear * - stepInst cutInst rules len hs hc hst hm hw sel
  refine LoopWalkF.enterCall (R := Ends F (RoundCalled F))
    (show cert.prog[310]? = some t_43f9_c310 from rfl) hs hc hst hm hw ?_
  intro nx e310 hs hc hst hm hw cont310
  refine Ends.irr (encode310Ends len hs hc hst hm hw sel ?_)
  intro mid M' same hc hst hm hw sel
  refine Ends.irr (e := ek) (e' := none) ?_
  exact encodeTailEnds rules (cont310 mid same) hc hst hm sel (size_ge_four q hlen len)

end Blanc.V4.Proof.RoundCallsRequest
