import Blanc.Lift.UniswapV4.PositionManager.HandlerFmp
import Blanc.Lift.GasWalk
import Blanc.Lift.WordBits
import Blanc.Lift.ReturnDataStep

/-! The persistent liquidity query and reply inside the position manager's burn helper. -/

namespace Blanc.Lift.UniswapV4.PositionManager.HandlerFmp

open Jaune Blanc.Lift Blanc.Chain
open ApprovalWalk SubscribeWalk HandlerKit

variable {F g : Frame.Run.Node} {S : Frame.Run.Node → Prop} {C : Frame.Run.Node → Spawn → Prop}

/-- The position reader returns the record and pool-key buffer in its entry world. -/
theorem positionVWorld {nd : Frame.Run.Node} {ek : Option Frame.Run.Node} {M : Memory}
    {W : World} {tok ret : U256} {rest : List U256} (fmp : FmpOk M)
    (hs : SFunc.RunPrefix cert nd t_2669_c160 ek) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = tok :: ret :: rest) (hm : nd.start.state.memory.ByteEq M)
    (hw : nd.start.state.world = W)
    (k : ∀ mid (info x : U256) (M' : Memory), ek = some mid → mid.start.context = F.start.context →
      mid.start.state.stack = info :: x :: rest → mid.start.state.memory.ByteEq M' → FmpOk M' →
      mid.start.state.world = W →
      info = word F.start.context W (keccakTwoWords tok (Bytes.toU256 [9])) →
      0x60 ≤ x.toNat → x.toNat + 0xa0 ≤ (M'.wordAt 0x40).toNat →
      PosKeyMem M' x (word F.start.context W) info →
      SAhead F g S C mid none) : SAhead F g S C nd ek := by
  obtain ⟨lo, hi⟩ := fmp
  generalize hx : M.wordAt 0x40 = x at lo hi
  dsimp only [t_2669_c160] at hs
  step_spine_all
  clear * - k hs hc hst hm hw lo hi hx
  rw [show (Bytes.toU256 [64]).toNat = 0x40 from rfl, hx] at hst
  refine SAhead.enterCall (show cert.prog[226]? = some t_068d_c226 from rfl) hs hc hst hm hw ?_
  intro nx ek' _ _ hs hc hst hm hw cont
  refine alloc5S hs hc hst hm hw ?_
  intro mid n same hc hst hm hw above bound eq
  have hs := cont mid same
  clear cont same
  show SAhead F g S C mid ek
  dsimp only [t_2678_c160] at hs
  step_spine_all
  clear * - k hs hc hst hm hw lo hi hx above bound eq
  rw [show (Bytes.toU256 [64]).toNat = 0x40 from rfl] at hst hm
  fmp_simp at hst
  simp only [List.set] at hst
  simp only [keccak_read_mapping, keySlot_eq] at hst hm
  generalize hI : (W.state.get F.start.context.recipient).storage.get
    (keccakTwoWords tok (Bytes.toU256 [9])) = info at hst hm
  have lo2 : 0x80 ≤ n.toNat := by omega
  obtain ⟨M2, hm, f2⟩ : ∃ M2, nx.start.state.memory.ByteEq M2 ∧ FmpOk M2 :=
    ⟨_, hm, fmpOk_of_wordAt (M := M.write 0x40 n.toBytes) (by fmp_simp) (FmpOk.set lo2 bound)⟩
  clear * - k hs hc hst hm hw f2 lo2 bound hI
  refine SAhead.enterCall (show cert.prog[226]? = some t_068d_c226 from rfl) hs hc hst hm hw ?_
  intro nx ek' _ _ hs hc hst hm hw cont
  refine alloc5S hs hc hst hm hw ?_
  intro mid n2 same hc hst hm hw above2 bound2 eq2
  have hs := cont mid same
  clear cont same
  show SAhead F g S C mid ek
  dsimp only [t_26de_c160] at hs
  step_spine_all
  clear * - k hs hc hst hm hw f2 lo2 bound above2 bound2 eq2 hI
  refine cpsPre_jump (show cert.prog[227]? = some t_271c_c227 from rfl) hs hc hst hm hw ?_
  intro nx hs hc hst hm hw
  dsimp only [t_271c_c227] at hs
  show SAhead F g S C nx ek
  step_spine_all
  clear * - k hs hc hst hm hw f2 lo2 bound above2 bound2 eq2 hI
  refine SAhead.enterCall (show cert.prog[258]? = some t_2726_c258 from rfl) hs hc hst hm hw ?_
  intro nx ek' _ _ hs hc hst hm hw cont
  dsimp only [t_2726_c258] at hs
  show SAhead F g S C nx ek'
  step_spine_all
  refine cpsPre_ret (R := SAhead F g S C) hs hc hst hm hw ?_
  intro mid same hc hst hm hw
  have hs := cont mid same
  clear cont same
  show SAhead F g S C mid ek
  dsimp only [t_2734_c227] at hs
  step_spine_all
  refine cpsPre_jump (show cert.prog[259]? = some t_2744_c259 from rfl) hs hc hst hm hw ?_
  intro nx hs hc hst hm hw
  dsimp only [t_2744_c259] at hs
  show SAhead F g S C nx ek
  step_spine_all
  refine cpsPre_ret (R := SAhead F g S C) hs hc hst hm hw ?_
  intro mid same hc hst hm hw
  clear * - k same hc hst hm hw f2 lo2 bound above2 bound2 eq2 hI
  simp only [List.set] at hst
  have hn : n.toNat < 2 ^ 64 := by omega
  have en2 : n2.toNat = n.toNat + 160 := by
    rw [eq2]
    exact (fmp_add_ge lo2 hn (by decide)).2
  refine k mid _ _ _ same hc hst hm (fmpOk_of_wordAt (M := M2.write 0x40 n2.toBytes) (by fmp_simp)
    (FmpOk.set (by omega) bound2)) hw hI.symm (by omega) (by fmp_simp; omega) ?_
  rw [(fmp_add_ge lo2 hn (c := Bytes.toU256 [32]) (by decide)).2,
    (fmp_add_ge lo2 hn (c := Bytes.toU256 [64]) (by decide)).2,
    (fmp_add_ge lo2 hn (c := Bytes.toU256 [96]) (by decide)).2,
    (fmp_add_ge lo2 hn (c := Bytes.toU256 [128]) (by decide)).2,
    show (Bytes.toU256 [32]).toNat = 32 from rfl, show (Bytes.toU256 [64]).toNat = 64 from rfl,
    show (Bytes.toU256 [96]).toNat = 96 from rfl, show (Bytes.toU256 [128]).toNat = 128 from rfl]
  constructor <;>
    simp (disch := first | (rw [U256.length_toBytes]; omega) | omega) only
      [Memory.wordAt_write_disjoint, Memory.wordAt_write_self] <;> rfl

/-- The word decoder at `0x2f8d`, from the check's node: it reads one word of memory at its
first operand or reverts. -/
theorem decodeWordV {nd : Frame.Run.Node} {ek : Option Frame.Run.Node} {ctx : CallContext}
    {M : Memory} {W : World} {a b ret : U256} {rest : List U256}
    (hs : SFunc.RunPrefix cert nd t_2f8d_c142 ek) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = a :: b :: ret :: rest) (hm : nd.start.state.memory.ByteEq M)
    (hw : nd.start.state.world = W)
    (k : ∀ mid, ek = some mid → mid.start.context = ctx →
      mid.start.state.stack = M.wordAt a.toNat :: rest →
      mid.start.state.memory.ByteEq M → mid.start.state.world = W → SAhead F g S C mid none) :
    SAhead F g S C nd ek := by
  dsimp only [t_2f8d_c142] at hs
  step_spine_all
  refine cpsPre_branch (R := SAhead F g S C) hs hc hst hm hw ?_ ?_
  · intro nx _ hs hc hst hm hw
    show SAhead F g S C nx ek
    step_spine_all
    refine cpsPre_ret (R := SAhead F g S C) hs hc hst hm hw ?_
    intro mid same hc hst hm hw
    exact k mid same hc hst hm hw
  · intro nx _ hs _ _ _ _
    exact SAhead.closed quiet_checked closed_checked hs (by decide +kernel)

private theorem add_sub_ptr (p : U256) (n : Nat) :
    (p + n.toU256) - p = n.toU256 := by
  apply WordBits.U256.eq_of_encode
  rw [WordRepresentation.encode_sub, WordRepresentation.encode_add,
    BitVec.add_comm (WordRepresentation.encode p), BitVec.add_sub_cancel]

private theorem read_poolKey_after_scratch (M : Memory) {p k : Nat}
    (below : k + 160 ≤ p) (owner lo hi salt : U256) :
    let packed := ((((M.write (p + 38) salt.toBytes).write (p + 6) hi.toBytes).write
      (p + 3) lo.toBytes).write p owner.toBytes)
    ((((packed.write (p + 64) (0 : U256).toBytes).write (p + 32) (0 : U256).toBytes).write
      p (0 : U256).toBytes).read k 160).1 = (M.read k 160).1 := by
  dsimp only
  iterate 7 rw [read_write_ne _ _ _ _ _ (Or.inr (by omega))]

private theorem read_mapping_after_stores (M : Memory) (p : Nat) (a b : U256) :
    (((M.write p a.toBytes).write (p + 32) b.toBytes).read p 64).1 =
      a.toBytes ++ b.toBytes := by
  refine PoolManager.Memory.read_two_words_eq _ _ ?_ ?_
  · rw [Memory.wordAt_write_disjoint _ _ _ _ (Or.inr (Nat.le_refl _)), Memory.wordAt_write_self]
  · exact Memory.wordAt_write_self _ _ _

private theorem lookup_packet (M : Memory) (p : Nat) (key : U256) :
    let selector : Bytes := [0x1e, 0x2e, 0xae, 0xaf]
    let header := M.write p (Bytes.toU256 [0x1e, 0x2e, 0xae, 0xaf, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).toBytes
    (((header.write (p + 4) key.toBytes).read p 36).1) = selector ++ key.toBytes := by
  intro selector header
  have selectorBytes : ((header.write (p + 4) key.toBytes).read p 4).1 = selector := by
    rw [read_write_ne header p 4 (p + 4) _ (Or.inr (Nat.le_refl _))]
    exact (read_prefix_of_wordAt header p 4 _ (by decide) (Memory.wordAt_write_self _ _ _)).trans
      (by decide +kernel)
  have keyBytes : ((header.write (p + 4) key.toBytes).read (p + 4) 32).1 = key.toBytes := by
    rw [Memory.read_wordAt_bytes, Memory.wordAt_write_self]
  rw [show 36 = 4 + 32 from rfl, Memory.read_append, selectorBytes, keyBytes]

/-- Storage slot queried by the liquidity helper for a pool key already laid out in memory. -/
def liquidityQuerySlot (M : Memory) (poolPtr : U256) (owner : Address) (lo hi salt : U256) : U256 :=
  PoolManager.positionSlot (PoolManager.poolSlot (keccakBytes (M.read poolPtr.toNat 160).1)) owner lo hi salt

/-- The caller decodes the low 128 bits of a successful 32-byte liquidity reply. -/
theorem liquidityReplyS {nd : Frame.Run.Node} {ek : Option Frame.Run.Node} {M : Memory}
    {W : World} {raw ptr ret : U256} {rest : List U256}
    (hs : SFunc.RunPrefix cert nd
      (.next (.plain (.dup 0)) (.next (.plain .iszero)
        (.next (.push [0x13, 0xc9] (by decide)) (.branch t_2f44_c260 t_13c9_c260)))) ek)
    (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = 1 :: ptr :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (ptrLow : 0x80 ≤ ptr.toNat)
    (readWord : M.wordAt ptr.toNat = raw) (reply : nd.start.state.machine.returnData = raw.toBytes)
    (k : ∀ mid (M' : Memory), ek = some mid → mid.start.context = F.start.context →
      mid.start.state.stack = raw.and (Nat.toU256 (2 ^ 128 - 1)) :: rest →
      mid.start.state.memory.ByteEq M' → FmpOk M' → mid.start.state.world = W →
      SAhead F g S C mid none) : SAhead F g S C nd ek := by
  refine (show WithReply raw.toBytes (SAhead F g S C) nd ek from ?_) reply
  step_spine_all
  refine cpsPre_branch hs hc hst hm hw ?_ ?_
  swap
  · intro _ flag
    exact False.elim (flag (by decide))
  intro nx _ hs hc hst hm hw
  dsimp only [t_2f44_c260] at hs
  show WithReply raw.toBytes (SAhead F g S C) nx ek
  step_spine_all
  refine cpsPre_branch hs hc hst hm hw ?_ ?_
  · intro _ flag
    exact False.elim ((by decide : (1 : U256) ≠ 0) flag)
  intro nx _ hs hc hst hm hw
  dsimp only [t_2f60_c260] at hs
  show WithReply raw.toBytes (SAhead F g S C) nx ek
  step_spine_all
  refine cpsPre_returndatasize_reply hs hc hst hm hw ?_
  intro nx hs hc hst hm hw
  rw [U256.length_toBytes] at hst
  show WithReply raw.toBytes (SAhead F g S C) nx ek
  step_spine_all
  refine cpsPre_branch hs hc hst hm hw ?_ ?_
  swap
  · intro _ tooShort
    exact False.elim (tooShort (by decide))
  intro nx _ hs hc hst hm hw
  apply WithReply.drop
  dsimp only [t_2f70_c260] at hs
  show SAhead F g S C nx ek
  step_spine_all
  refine SAhead.enterCall (show cert.prog[118]? = some t_06ae_c118 from rfl) hs hc hst hm hw ?_
  intro nx ek' _ _ hs hc hst hm hw cont
  refine allocS hs hc hst hm hw ?_
  intro mid n same hc hst hm hw above bound _
  have hs := cont mid same
  clear cont same
  show SAhead F g S C mid ek
  dsimp only [t_2f7a_c260] at hs
  step_spine_all
  refine SAhead.enterCall (show cert.prog[142]? = some t_2f8d_c142 from rfl) hs hc hst hm hw ?_
  intro nx ek' _ _ hs hc hst hm hw cont
  refine decodeWordV hs hc hst hm hw ?_
  intro mid same hc hst hm hw
  have hs := cont mid same
  clear cont same
  show SAhead F g S C mid ek
  dsimp only [t_2f82_c260] at hs
  step_spine_all
  refine cpsPre_ret (R := SAhead F g S C) hs hc hst hm hw ?_
  intro mid same hc hst hm hw
  simp only [List.set] at hst
  rw [Memory.wordAt_write_disjoint _ _ _ _ (Or.inl (by rw [U256.length_toBytes]; omega)),
    readWord] at hst
  exact k mid _ same hc hst hm (FmpOk.set (by omega) bound) hw

/-- The position helper reaches the actual lookup with the slot computed from the four entry
operands. The pre-existing pool key is below the scratch region. -/
theorem liquidityQueryPrefixS {nd : Frame.Run.Node} {ek : Option Frame.Run.Node} {M : Memory}
    {W : World} {a1 a2 a3 a4 ret : U256} {rest : List U256}
    (fmp : FmpOk M)
    (hs : SFunc.RunPrefix cert nd t_2e68_c161 ek) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = a1 :: a2 :: a3 :: a4 :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (k : ∀ site (gas ptr key : U256) (M' : Memory),
      SFunc.RunPrefix cert site (.next (.message .staticcall)
        (.next (.plain (.dup 0)) (.next (.plain .iszero)
          (.next (.push [0x13, 0xc9] (by decide)) (.branch t_2f44_c260 t_13c9_c260))))) ek →
      site.start.context = F.start.context →
      site.start.state.stack = gas :: Blanc.V4.manager.toU256 :: ptr :: 36 :: ptr :: 32 :: ptr :: ret :: rest →
      site.start.state.world = W → site.start.state.memory.ByteEq M' →
      M'.wordAt 0x40 = ptr → 0x80 ≤ ptr.toNat → ptr.toNat < 2 ^ 64 →
      (M'.read ptr.toNat 36).1 = [0x1e, 0x2e, 0xae, 0xaf] ++ key.toBytes →
      (a2.toNat + 160 ≤ (M.wordAt 0x40).toNat →
        key = liquidityQuerySlot M a2 F.start.context.recipient a3 a4 a1) →
      SAhead F g S C site ek) : SAhead F g S C nd ek := by
  obtain ⟨lo, hi⟩ := fmp
  generalize hx : M.wordAt 0x40 = x at lo hi
  dsimp only [t_2e68_c161] at hs
  step_spine_all
  apply cpsPre_contextWord (by decide) (word := fun cx => cx.recipient.toU256) step_address hs hc hst hm hw
  intro nx hs hc hst hm hw
  show SAhead F g S C nx ek
  step_spine_all
  clear * - k hs hc hst hm hw lo hi hx
  rw [show (Bytes.toU256 [64]).toNat = 0x40 from rfl, hx] at hst hm
  have off {c : U256} (small : c.toNat < 2 ^ 64) :
      (x + c).toNat = x.toNat + c.toNat := (fmp_add_ge lo hi small).2
  rw [off (c := Bytes.toU256 [38]) (by decide), off (c := Bytes.toU256 [6]) (by decide),
    off (c := Bytes.toU256 [3]) (by decide), off (c := Bytes.toU256 [12]) (by decide),
    off (c := Bytes.toU256 [64]) (by decide), off (c := Bytes.toU256 [32]) (by decide)] at hst
  rw [show (Bytes.toU256 [58]).toNat = 58 from rfl,
    show (Bytes.toU256 [160]).toNat = 160 from rfl,
    show (Bytes.toU256 [38]).toNat = 38 from rfl, show (Bytes.toU256 [6]).toNat = 6 from rfl,
    show (Bytes.toU256 [3]).toNat = 3 from rfl, show (Bytes.toU256 [12]).toNat = 12 from rfl,
    show (Bytes.toU256 [64]).toNat = 64 from rfl, show (Bytes.toU256 [32]).toNat = 32 from rfl,
    Memory.read_positionKey_58] at hst
  simp only [List.set] at hst
  obtain ⟨id, hst, hId⟩ :
      ∃ id, nx.start.state.stack =
          Bytes.toU256 [0x4b, 0xbf] :: id :: Bytes.toU256 [0x2e, 0xa3] ::
            PoolManager.positionKey F.start.context.recipient a3 a4 a1 :: ret :: rest ∧
        (a2.toNat + 160 ≤ (M.wordAt 0x40).toNat → id = keccakBytes (M.read a2.toNat 160).1) := by
    refine ⟨_, hst, ?_⟩
    intro below
    rw [hx] at below
    exact congrArg keccakBytes (read_poolKey_after_scratch M below _ a3 a4 a1)
  obtain ⟨M1, hm, e1⟩ : ∃ M1, nx.start.state.memory.ByteEq M1 ∧ M1.wordAt 0x40 = x :=
    ⟨_, hm, by fmp_simp; exact hx⟩
  clear * - k hId hs hc hst hm hw lo hi e1 off
  refine SAhead.enterCall (show cert.prog[228]? = some t_4bbf_c228 from rfl) hs hc hst hm hw ?_
  intro nx ek' _ _ hs hc hst hm hw cont
  dsimp only [t_4bbf_c228] at hs
  show SAhead F g S C nx ek'
  step_spine_all
  clear * - k hId hs hc hst hm hw lo hi e1 off cont
  rw [show (Bytes.toU256 [64]).toNat = 0x40 from rfl, e1] at hst hm
  refine SAhead.enterCall (show cert.prog[118]? = some t_06ae_c118 from rfl) hs hc hst hm hw ?_
  intro nx ek'' _ _ hs hc hst hm hw cont'
  refine allocS hs hc hst hm hw ?_
  intro mid n same hc hst hm hw above bound _
  have hs := cont' mid same
  clear cont' same
  show SAhead F g S C mid ek'
  dsimp only [t_2563_c228] at hs
  step_spine_all
  rw [Memory.wordAt_write_disjoint _ _ _ _ (Or.inl (by rw [U256.length_toBytes]; omega)),
    Memory.wordAt_write_self] at hst
  rw [off (c := Bytes.toU256 [32]) (by decide), off (c := Bytes.toU256 [64]) (by decide),
    show (Bytes.toU256 [64]).toNat = 64 from rfl, show (Bytes.toU256 [32]).toNat = 32 from rfl] at hst
  rw [read_write_ne _ _ _ _ _ (Or.inl (by rw [U256.length_toBytes]; omega)),
    read_write_ne _ _ _ _ _ (Or.inl (by rw [U256.length_toBytes])),
    show x.toNat + 64 = (x.toNat + 32) + 32 from rfl, read_mapping_after_stores] at hst
  simp only [List.set] at hst
  change nx.start.state.stack =
    Bytes.toU256 [0x2e, 0xa3] :: PoolManager.poolSlot id ::
      PoolManager.positionKey F.start.context.recipient a3 a4 a1 :: ret :: rest at hst
  refine cpsPre_ret (R := SAhead F g S C) hs hc hst hm hw ?_
  intro mid same hc hst hm hw
  have hs := cont mid same
  clear cont same
  obtain ⟨M2, hm, e2⟩ : ∃ M2, mid.start.state.memory.ByteEq M2 ∧ M2.wordAt 0x40 = n :=
    ⟨_, hm, by fmp_simp⟩
  have lo2 : 0x80 ≤ n.toNat := by omega
  clear * - k hId hs hc hst hm hw lo2 bound e2
  show SAhead F g S C mid ek
  dsimp only [t_2ea3_c161] at hs
  step_spine_all
  refine cpsPre_branch (R := SAhead F g S C) hs hc hst hm hw ?_ ?_
  swap
  · intro nx _ hs hc hst hm hw
    clear * - hs hc hst hm hw
    show SAhead F g S C nx ek
    dsimp only [t_2bd1_c161] at hs
    step_spine_all
    refine cpsPre_jump (show cert.prog[230]? = some t_2b92_c230 from rfl) hs hc hst hm hw ?_
    intro nx hs hc hst hm hw
    dsimp only [t_2b92_c230] at hs
    show SAhead F g S C nx ek
    step_spine_all
    exact SAhead.drop (Ahead.last hs)
  intro nx _ hs hc hst hm hw
  clear * - k hId hs hc hst hm hw lo2 bound e2
  show SAhead F g S C nx ek
  dsimp only [t_2eaf_c161] at hs
  step_spine_all
  rw [show (Bytes.toU256 [64]).toNat = 0x40 from rfl, e2] at hst hm
  refine cpsPre_jump (show cert.prog[229]? = some t_0f89_c229 from rfl) hs hc hst hm hw ?_
  intro nx hs hc hst hm hw
  dsimp only [t_0f89_c229] at hs
  show SAhead F g S C nx ek
  step_spine_all
  have span : n + (96 : U256) - n = 96 := add_sub_ptr n 96
  rw [show Bytes.toU256 [96] = (96 : U256) from rfl, span] at hst hm
  rw [show (96 : U256) + Bytes.toU256 [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xe0] = (64 : U256) from rfl] at hm
  refine SAhead.enterCall (show cert.prog[118]? = some t_06ae_c118 from rfl) hs hc hst hm hw ?_
  intro nx ek' _ _ hs hc hst hm hw cont
  refine allocS hs hc hst hm hw ?_
  intro mid n3 same hc hst hm hw above3 bound3 _
  have hs := cont mid same
  clear cont same
  show SAhead F g S C mid ek
  dsimp only [t_2ed4_c229] at hs
  step_spine_all
  rw [show (Bytes.toU256 [64]).toNat = 0x40 from rfl] at hst hm
  fmp_simp at hst
  have lo3 : 0x80 ≤ n3.toNat := by omega
  have off2 {c : U256} (small : c.toNat < 2 ^ 64) :
      (n + c).toNat = n.toNat + c.toNat := (fmp_add_ge lo2 bound small).2
  have off3 : (n3 + Bytes.toU256 [4]).toNat = n3.toNat + 4 :=
    (fmp_add_ge lo3 bound3 (by decide)).2
  obtain ⟨M3, hm, e3, h3⟩ : ∃ M3, nx.start.state.memory.ByteEq M3 ∧ M3.wordAt 0x40 = n3 ∧
      (M3.read n3.toNat 36).1 = [0x1e, 0x2e, 0xae, 0xaf] ++
        (PoolManager.positionSlot (PoolManager.poolSlot id) F.start.context.recipient a3 a4 a1).toBytes := by
    refine ⟨_, hm, by fmp_simp, ?_⟩
    rw [Memory.wordAt_write_self, off3]
    rw [lookup_packet]
    congr 2
    rw [Memory.wordAt_write_disjoint _ _ _ _ (Or.inl (by rw [U256.length_toBytes]; omega)),
      Memory.wordAt_write_self, show (64 : U256).toNat = 64 from rfl]
    rw [U256.add_comm (xs := Bytes.toU256 [32]), off2 (c := Bytes.toU256 [32]) (by decide),
      off2 (c := Bytes.toU256 [64]) (by decide),
      show (Bytes.toU256 [32]).toNat = 32 from rfl, show (Bytes.toU256 [64]).toNat = 64 from rfl]
    rw [read_write_ne _ _ _ _ _ (Or.inl (by rw [U256.length_toBytes]; omega)),
      read_write_ne _ _ _ _ _ (Or.inl (by rw [U256.length_toBytes]))]
    rw [show n.toNat + 64 = (n.toNat + 32) + 32 by omega, read_mapping_after_stores]
    rfl
  clear * - k hId hs hc hst hm hw lo3 bound3 e3 h3
  refine cpsPre_jump (show cert.prog[260]? = some t_2f0f_c260 from rfl) hs hc hst hm hw ?_
  intro nx hs hc hst hm hw
  dsimp only [t_2f0f_c260] at hs
  show SAhead F g S C nx ek
  step_spine_all
  apply cpsPre_gas hs hc hst hm hw
  intro nx _ hs hc hst hm hw
  show SAhead F g S C nx ek
  have span : n3 + (36 : U256) - n3 = 36 := add_sub_ptr n3 36
  rw [show Bytes.toU256 [4] = (4 : U256) from rfl, show Bytes.toU256 [32] = (32 : U256) from rfl,
    WordBits.U256.add_assoc, show (4 : U256) + 32 = (36 : U256) from rfl, span] at hst
  simp only [List.set] at hst
  exact k nx _ _ _ _ hs hc hst hw hm e3 lo3 bound3 h3 (fun below => by rw [hId below]; rfl)

end Blanc.Lift.UniswapV4.PositionManager.HandlerFmp
