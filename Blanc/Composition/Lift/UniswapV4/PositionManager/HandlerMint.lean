import Blanc.Lift.SpineAll
import Blanc.Composition.Lift.UniswapV4.PositionManager.HandlerMintPath

/-! # The deployed `MINT_POSITION` handler, from its entry to its call of `_modifyLiquidity`

Row B2f of goal `blanc-uniswap-line-v1`. The mint body at `0x478a` reads and bumps `nextTokenId`
(slot `8`, the token `T`), requires the recipient to be nonzero (`0x3094`), and runs solmate's
`_mint`: it reads the token's owner word `keccak(T, 2)` and reverts with `ALREADY_MINTED` unless
its address bits are zero (`0x47b4`). From that check on, with only static calls between, it
increments the recipient's balance (`0x4800`), writes the owner word (`0x0c0e`), logs the
transfer, decodes the pool key into memory (`0x44d0`), hashes it (`0x4848`), stores the record
`keccak(T, 9)` (`0x489e`) whose top 200 bits are the hash's, reads the tick spacing of the key
filed under the record's pool id (`0x48fc`) and, if it is zero, files the key (`0x4636`: four
stores to the three words), checks the liquidity's sign (`0x507e`) and decodes the key again,
reaching the call of `_modifyLiquidity` at `0x491f`.

`mintFront` walks this stretch for any obligations `S` and `C`: every store on it is a
`MintStore`, every spawn is static, and it hands the walk on at `0x491f` from the check's node
(`MintAt`: the token has no owner there), with the record's low byte zero (the minted position has
no subscriber) and a valid free-memory pointer.
-/

namespace Blanc.Lift.UniswapV4.PositionManager.HandlerMint

open Jaune Blanc.Lift Blanc.Chain
open ApprovalWalk SubscribeWalk HandlerKit HandlerFmp HandlerBurn

/-- **The check's node of a minting**: `g` runs in `F`'s context, and in its world the token `tok`
has no owner (solmate's `ALREADY_MINTED` require passed there). -/
def MintAt (F g : Frame.Run.Node) (tok : U256) : Prop :=
  g.start.context = F.start.context ∧ loadedOwner F.start.context g.start.state.world tok = 0

/-- **A store of the mint**: `nextTokenId` (slot `8`); a balance word, whose key the frame hashed;
after the check's node `g` for `tok` with only static calls between, the owner word of `tok`, or
its record word, whose top 200 bits are those of a 160-byte input the frame hashed at a node `h`
before it; or, after the filing check's node `g` for `pid` with no spawn and only stores to the same key between, one of
the three words filed under `pid`. -/
def MintStore (F x : Frame.Run.Node) : Prop :=
  SStoreKey x = 8 ∨
    (∃ k : U256, k.toBytes ++ (3 : U256).toBytes ∈ hashed F ∧ SStoreKey x = keccakTwoWords k 3) ∨
    (∃ g tok, MintAt F g tok ∧ Frame.Run.spine g.run <:+ Frame.Run.spine F.run ∧ MintPrefix F tok g x ∧
      ((tok.toBytes ++ (2 : U256).toBytes ∈ hashed F ∧ SStoreKey x = keccakTwoWords tok 2) ∨
        (tok.toBytes ++ (9 : U256).toBytes ∈ hashed F ∧ SStoreKey x = keccakTwoWords tok 9 ∧
          ∃ h pre, h ∈ Frame.Run.spine F.run ∧ x ∈ Frame.Run.spine h.run ∧
            hashedAt? (bare h) = some pre ∧ pre.length = 160 ∧
            (SStoreVal x).toNat / 2 ^ 56 = pre.keccak.toNat / 2 ^ 56 ∧
            (SStoreVal x).toNat % 2 ^ 8 = 0))) ∨
    ∃ g pid, ∃ j : Nat, FileAt F g pid ∧ Frame.Run.spine g.run <:+ Frame.Run.spine F.run ∧
      FiledPrefix pid g x ∧ j < 3 ∧ SStoreKey x = keccakTwoWords pid 10 + j.toU256

/-- **A store of the mint, the owner word carrying the owner `own`**: as `MintStore`, the owner
word of `tok` holding `own` in its low 160 bits (the address field `ownerOf` reads; the store keeps
the slot's top 96 bits). -/
def MintStoreOf (F : Frame.Run.Node) (own : U256) (x : Frame.Run.Node) : Prop :=
  SStoreKey x = 8 ∨
    (∃ k : U256, k.toBytes ++ (3 : U256).toBytes ∈ hashed F ∧ SStoreKey x = keccakTwoWords k 3) ∨
    (∃ g tok, MintAt F g tok ∧ Frame.Run.spine g.run <:+ Frame.Run.spine F.run ∧ MintPrefix F tok g x ∧
      ((tok.toBytes ++ (2 : U256).toBytes ∈ hashed F ∧ SStoreKey x = keccakTwoWords tok 2 ∧
          (SStoreVal x).toNat % 2 ^ 160 = own.toNat % 2 ^ 160) ∨
        (tok.toBytes ++ (9 : U256).toBytes ∈ hashed F ∧ SStoreKey x = keccakTwoWords tok 9 ∧
          ∃ h pre, h ∈ Frame.Run.spine F.run ∧ x ∈ Frame.Run.spine h.run ∧
            hashedAt? (bare h) = some pre ∧ pre.length = 160 ∧
            (SStoreVal x).toNat / 2 ^ 56 = pre.keccak.toNat / 2 ^ 56 ∧
            (SStoreVal x).toNat % 2 ^ 8 = 0))) ∨
    ∃ g pid, ∃ j : Nat, FileAt F g pid ∧ Frame.Run.spine g.run <:+ Frame.Run.spine F.run ∧
      FiledPrefix pid g x ∧ j < 3 ∧ SStoreKey x = keccakTwoWords pid 10 + j.toU256

/-- `MintStoreOf` forgets the owner to `MintStore`. -/
theorem MintStoreOf.weak {F x : Frame.Run.Node} {own : U256} (h : MintStoreOf F own x) : MintStore F x := by
  rcases h with h | h | ⟨g, tok, a, b, c, ⟨d, e, _⟩ | d⟩ | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl ⟨g, tok, a, b, c, Or.inl ⟨d, e⟩⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨g, tok, a, b, c, Or.inr d⟩))
  · exact Or.inr (Or.inr (Or.inr h))

/-- **The owner word's low 160 bits** (`0x0c0e`): the slot's top 96 bits kept, the owner's address
bits written below. -/
theorem ownerWord_low (x a : U256) :
    ((x.and (Bytes.toU256 [255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0])).or ((Bytes.toU256 [1] <<< (Bytes.toU256 [160]).toNat - Bytes.toU256 [1]).and a)).toNat %
      2 ^ 160 = a.toNat % 2 ^ 160 := by
  have c1 : (Bytes.toU256 [255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0]).toNat = (2 ^ 96 - 1) <<< 160 := by decide
  have c2 : (Bytes.toU256 [1] <<< (Bytes.toU256 [160]).toNat - Bytes.toU256 [1]).toNat = 2 ^ 160 - 1 := by
    decide
  rw [U256.toNat_or, U256.toNat_and, U256.toNat_and, c1, c2]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
  by_cases hi : i < 160
  · rw [decide_eq_true hi, Bool.true_and, Bool.true_and, Nat.testBit_or, Nat.testBit_and, Nat.testBit_and,
      Nat.testBit_shiftLeft, decide_eq_false (show ¬ i ≥ 160 by omega), Bool.false_and, Bool.and_false,
      Bool.false_or, Nat.testBit_two_pow_sub_one, decide_eq_true hi, Bool.true_and]
  · rw [decide_eq_false hi, Bool.false_and, Bool.false_and]

set_option hygiene false in
/-- Step a `CALLDATALOAD` of a walk whose hypotheses are named `hs hc hst hm hw`, naming the word
loaded `cdv`. -/
macro "cd_step" : tactic =>
  `(tactic| (try simp only [List.set] at hst
             refine cpsPre_calldataload hs hc hst hm hw ?_
             intro nx hs hc hst hm hw
             generalize Bytes.toU256 _ = cdv at hst))

variable {F g : Frame.Run.Node} {S : Frame.Run.Node → Prop} {C : Frame.Run.Node → Spawn → Prop}
  {c : Cert} {nd : Frame.Run.Node} {f : SFunc} {endN : Option Frame.Run.Node}

/-- **Return to an earlier check's node**: a walk from `g` is one from a later node `r` that `g`'s
place in the frame and the static prefix from `g` to `r` reach. -/
theorem SAhead.back {r : Frame.Run.Node} (loc : Frame.Run.spine g.run <:+ Frame.Run.spine F.run)
    (pre : StaticPrefix g r) (h : SAhead F g S C nd endN) : SAhead F r S C nd endN :=
  fun _ p => h loc (pre.trans p)

/-- Pass a hash from the check's node, exposing the node's recorded input. -/
theorem SAhead.hashAt {i len : U256} {rest : List U256} {mem : Memory}
    (run : SFunc.RunPrefix c nd (.next (.plain .keccak256) f) endN)
    (stack : nd.start.state.stack = i :: len :: rest) (memory : nd.start.state.memory.ByteEq mem)
    (k : hashedAt? (bare nd) = some (mem.read i.toNat len.toNat).1 → SAhead F g S C nd endN) :
    SAhead F g S C nd endN := by
  have op : nd.start.context.code.getOp nd.start.pc = some (.next (.plain .keccak256)) := by
    cases run with
    | cut hop _ => exact hop
    | next hop _ _ _ _ => exact hop
  have raw := nodeHash_keccak op stack
  have readEq : (nd.start.state.memory.read i.toNat len.toNat).1 = (mem.read i.toNat len.toNat).1 :=
    Memory.read_eq_of_agreeOn (memory.agreeOn _ _)
  refine k ?_
  unfold nodeHash at raw
  cases input : hashedAt? (bare nd) with
  | none => rw [input] at raw; cases raw
  | some bytes =>
    rw [input, Option.toList_some, List.singleton_inj, readEq] at raw
    exact congrArg some raw

/-- The `ALREADY_MINTED` check's condition: a word whose address bits are zero has the zero address. -/
theorem toAddress_eq_zero_of_and {v : U256}
    (h : v.and (Bytes.toU256 [1] <<< (Bytes.toU256 [160]).toNat - Bytes.toU256 [1]) = 0) :
    v.toAddress = 0 := by
  rw [show (Bytes.toU256 [1] <<< (Bytes.toU256 [160]).toNat - Bytes.toU256 [1]) = PoolManager.mask160
    from by decide] at h
  have eq := PoolManager.mask160_and_toAddress_toU256 v
  change v.and PoolManager.mask160 = _ at eq
  rw [h] at eq
  rw [← toAddress_toU256 v.toAddress, ← eq]
  decide

section

variable {ek : Option Frame.Run.Node} {ctx : CallContext} {M : Memory} {W : World} {rest : List U256}

/-- The address check at `0x0295`: it returns or reverts; it stores and spawns nothing. -/
theorem check155Eq {R : Frame.Run.Node → Option Frame.Run.Node → Prop}
    [SpineStep R] [SpineCut R] [ValidatorWalk R] {v r : U256} (hs : SFunc.RunPrefix cert nd t_0295_c155 ek) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = v :: r :: rest) (hm : nd.start.state.memory.ByteEq M)
    (hw : nd.start.state.world = W)
    (k : ∀ mid, ek = some mid → mid.start.context = ctx → mid.start.state.stack = rest →
      mid.start.state.memory.ByteEq M → mid.start.state.world = W → v.and (Bytes.toU256 [1] <<< (Bytes.toU256 [160]).toNat - Bytes.toU256 [1]) = v → R mid ek) :
    R nd ek := by
  dsimp only [t_0295_c155] at hs
  step_spine_all
  refine cpsPre_branch (R := R) hs hc hst hm hw ?_ ?_
  · intro nx zero hs hc hst hm hw
    dsimp only [t_02a5_c155] at hs
    exact cpsPre_ret (R := R) hs hc hst hm hw fun mid same hc hst hm hw =>
      k mid same hc hst hm hw (WordBits.U256.sub_eq_zero_iff'.mp zero)
  · intro nx _ hs _ _ _ _
    exact ValidatorWalk.closed quiet_checked closed_checked hs (by decide +kernel)

/-- The same validator with the validated return without its word equality. -/
theorem check155 {R : Frame.Run.Node → Option Frame.Run.Node → Prop}
    [SpineStep R] [SpineCut R] [ValidatorWalk R] {v r : U256} (hs : SFunc.RunPrefix cert nd t_0295_c155 ek) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = v :: r :: rest) (hm : nd.start.state.memory.ByteEq M)
    (hw : nd.start.state.world = W)
    (k : ∀ mid, ek = some mid → mid.start.context = ctx → mid.start.state.stack = rest →
      mid.start.state.memory.ByteEq M → mid.start.state.world = W → R mid ek) :
    R nd ek :=
  check155Eq hs hc hst hm hw fun mid same hc hst hm hw _ =>
    k mid same hc hst hm hw

/-- The `int256` range check at `0x507e` (`SafeCast.toInt256`): it returns or reverts. -/
theorem check294 {v r : U256} (hs : SFunc.RunPrefix cert nd t_507e_c294 ek) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = v :: r :: rest) (hm : nd.start.state.memory.ByteEq M)
    (hw : nd.start.state.world = W)
    (k : ∀ mid, ek = some mid → mid.start.context = ctx → mid.start.state.stack = v :: rest →
      mid.start.state.memory.ByteEq M → mid.start.state.world = W → SAhead F g S C mid none) :
    SAhead F g S C nd ek := by
  dsimp only [t_507e_c294] at hs
  step_spine_all
  refine cpsPre_branch (R := SAhead F g S C) hs hc hst hm hw ?_ ?_
  · intro nx _ hs hc hst hm hw
    dsimp only [t_5087_c294] at hs
    try simp only [List.set] at hst
    exact cpsPre_ret (R := SAhead F g S C) hs hc hst hm hw k
  · intro nx _ hs _ _ _ _
    exact SAhead.closed quiet_checked closed_checked hs (by decide +kernel)

/-- The `uint24` check at `0x2896`. -/
theorem check248Eq {R : Frame.Run.Node → Option Frame.Run.Node → Prop}
    [SpineStep R] [SpineCut R] [ValidatorWalk R] {v r : U256} (hs : SFunc.RunPrefix cert nd t_2896_c248 ek) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = v :: r :: rest) (hm : nd.start.state.memory.ByteEq M)
    (hw : nd.start.state.world = W)
    (k : ∀ mid, ek = some mid → mid.start.context = ctx → mid.start.state.stack = rest →
      mid.start.state.memory.ByteEq M → mid.start.state.world = W → v.and (Bytes.toU256 [255, 255, 255]) = v → R mid ek) :
    R nd ek := by
  dsimp only [t_2896_c248] at hs
  step_spine_all
  refine cpsPre_branch (R := R) hs hc hst hm hw ?_ ?_
  · intro nx zero hs hc hst hm hw
    dsimp only [t_28a2_c248] at hs
    exact cpsPre_ret (R := R) hs hc hst hm hw fun mid same hc hst hm hw =>
      k mid same hc hst hm hw (WordBits.U256.sub_eq_zero_iff'.mp zero)
  · intro nx _ hs _ _ _ _
    exact ValidatorWalk.closed quiet_checked closed_checked hs (by decide +kernel)

/-- The same validator with the validated return without its word equality. -/
theorem check248 {R : Frame.Run.Node → Option Frame.Run.Node → Prop}
    [SpineStep R] [SpineCut R] [ValidatorWalk R] {v r : U256} (hs : SFunc.RunPrefix cert nd t_2896_c248 ek) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = v :: r :: rest) (hm : nd.start.state.memory.ByteEq M)
    (hw : nd.start.state.world = W)
    (k : ∀ mid, ek = some mid → mid.start.context = ctx → mid.start.state.stack = rest →
      mid.start.state.memory.ByteEq M → mid.start.state.world = W → R mid ek) :
    R nd ek :=
  check248Eq hs hc hst hm hw fun mid same hc hst hm hw _ =>
    k mid same hc hst hm hw

/-- The `int24` check at `0x2876`. -/
theorem check249Eq {R : Frame.Run.Node → Option Frame.Run.Node → Prop}
    [SpineStep R] [SpineCut R] [ValidatorWalk R] {v r : U256} (hs : SFunc.RunPrefix cert nd t_2876_c249 ek) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = v :: r :: rest) (hm : nd.start.state.memory.ByteEq M)
    (hw : nd.start.state.world = W)
    (k : ∀ mid, ek = some mid → mid.start.context = ctx → mid.start.state.stack = rest →
      mid.start.state.memory.ByteEq M → mid.start.state.world = W → (Bytes.toU256 [2]).signextend v = v → R mid ek) :
    R nd ek := by
  dsimp only [t_2876_c249] at hs
  step_spine_all
  refine cpsPre_branch (R := R) hs hc hst hm hw ?_ ?_
  · intro nx zero hs hc hst hm hw
    dsimp only [t_2880_c249] at hs
    exact cpsPre_ret (R := R) hs hc hst hm hw fun mid same hc hst hm hw =>
      k mid same hc hst hm hw (WordBits.U256.sub_eq_zero_iff'.mp zero)
  · intro nx _ hs _ _ _ _
    exact ValidatorWalk.closed quiet_checked closed_checked hs (by decide +kernel)

/-- The same validator with the validated return without its word equality. -/
theorem check249 {R : Frame.Run.Node → Option Frame.Run.Node → Prop}
    [SpineStep R] [SpineCut R] [ValidatorWalk R] {v r : U256} (hs : SFunc.RunPrefix cert nd t_2876_c249 ek) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = v :: r :: rest) (hm : nd.start.state.memory.ByteEq M)
    (hw : nd.start.state.world = W)
    (k : ∀ mid, ek = some mid → mid.start.context = ctx → mid.start.state.stack = rest →
      mid.start.state.memory.ByteEq M → mid.start.state.world = W → R mid ek) :
    R nd ek :=
  check249Eq hs hc hst hm hw fun mid same hc hst hm hw _ =>
    k mid same hc hst hm hw

/-- Name the memory a walk carries, with its word at `0x40`. -/
theorem carry40 {m M : Memory} {n : U256} (hm : m.ByteEq M) (e : M.wordAt 0x40 = n) :
    ∃ M1 : Memory, m.ByteEq M1 ∧ M1.wordAt 0x40 = n :=
  ⟨M, hm, e⟩

/-- Name the memory a walk carries, with a valid free-memory pointer. -/
theorem carryFmp {m M : Memory} (hm : m.ByteEq M) (f : FmpOk M) : ∃ M1 : Memory, m.ByteEq M1 ∧ FmpOk M1 :=
  ⟨M, hm, f⟩

/-- **The pool key the decoder at `0x44d0` lays at `p`**: its five words are the call data's words
at `off`, `off + 0x20`, …, `off + 0x80`. -/
structure KeyCd (M : Memory) (p : U256) (cd : Bytes) (off : U256) : Prop where
  w0 : M.wordAt p.toNat = Bytes.toU256 (cd.sliceD off.toNat 32 0)
  w1 : M.wordAt (p.toNat + 32) = Bytes.toU256 (cd.sliceD (off + Bytes.toU256 [32]).toNat 32 0)
  w2 : M.wordAt (p.toNat + 64) = Bytes.toU256 (cd.sliceD (off + Bytes.toU256 [64]).toNat 32 0)
  w3 : M.wordAt (p.toNat + 96) = Bytes.toU256 (cd.sliceD (off + Bytes.toU256 [96]).toNat 32 0)
  w4 : M.wordAt (p.toNat + 128) = Bytes.toU256 (cd.sliceD (off + Bytes.toU256 [128]).toNat 32 0)

/-- The call data word at byte offset `o`, as `CALLDATALOAD` reads it. -/
def cdWord (cd : Bytes) (o : U256) : U256 := Bytes.toU256 (cd.sliceD o.toNat 32 0)

/-- The address, fee and spacing words accepted by the mint's pool-key decoder are canonical. -/
structure CanonicalKeyCd (cd : Bytes) (off : U256) : Prop where
  currency0 : (cdWord cd off).and PoolManager.mask160 = cdWord cd off
  currency1 : (cdWord cd (off + 32)).and PoolManager.mask160 = cdWord cd (off + 32)
  fee : (cdWord cd (off + 64)).and 0xffffff = cdWord cd (off + 64)
  spacing : (2 : U256).signextend (cdWord cd (off + 96)) = cdWord cd (off + 96)
  hooks : (cdWord cd (off + 128)).and PoolManager.mask160 = cdWord cd (off + 128)

set_option hygiene false in
/-- `cd_step`, keeping the loaded word's equation. -/
macro "cd_stepV " h:ident : tactic =>
  `(tactic| (try simp only [List.set] at hst
             refine cpsPre_calldataload hs hc hst hm hw ?_
             intro nx hs hc hst hm hw
             generalize $h:ident : Bytes.toU256 _ = cdv at hst))

/-- **The pool-key decoder at `0x44d0`, with its values**: it allocates five words below the
free-memory pointer, copies the key from call data at `off` into them (checking each field,
`KeyCd`) and returns their pointer; it keeps `FmpOk`, stores nothing and spawns nothing. -/
theorem decodeKeyCanonical {off sz r : U256} (fmp : FmpOk M)
    (hs : SFunc.RunPrefix cert nd t_44d0_c302 ek) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = off :: sz :: r :: rest) (hm : nd.start.state.memory.ByteEq M)
    (hw : nd.start.state.world = W)
    (k : ∀ mid (p : U256) (M' : Memory), ek = some mid → mid.start.context = ctx →
      mid.start.state.stack = p :: rest → mid.start.state.memory.ByteEq M' →
      mid.start.state.world = W → FmpOk M' →
      0x60 ≤ p.toNat → p.toNat + 0xa0 ≤ (M'.wordAt 0x40).toNat → KeyCd M' p ctx.calldata off →
      CanonicalKeyCd ctx.calldata off →
      SAhead F g S C mid none) :
    SAhead F g S C nd ek := by
  dsimp only [t_44d0_c302] at hs
  step_spine_all
  refine cpsPre_branch (R := SAhead F g S C) hs hc hst hm hw ?_ ?_
  swap
  · intro nx _ hs _ _ _ _
    exact SAhead.closed quiet_checked closed_checked hs (by decide +kernel)
  intro nx _ hs hc hst hm hw
  dsimp only [t_44dd_c302] at hs
  obtain ⟨lo, hi⟩ := fmp
  generalize hP : M.wordAt 0x40 = P at lo hi
  step_spine_all
  rw [show (Bytes.toU256 [64]).toNat = 0x40 from rfl, hP] at hst
  refine SAhead.enterCall (show cert.prog[226]? = some t_068d_c226 from rfl) hs hc hst hm hw ?_
  intro nx ek' _ _ hs hc hst hm hw cont
  refine alloc5S hs hc hst hm hw ?_
  intro mid n same hc hst hm hw above bound eqn
  have hs := cont mid same
  have fn : FmpOk (M.write 0x40 n.toBytes) := FmpOk.set (by omega) bound
  clear cont same
  show SAhead F g S C mid ek
  dsimp only [t_44e8_c302] at hs
  step_spine_all
  cd_stepV hv0
  step_spine_all
  refine SAhead.enterCall (show cert.prog[155]? = some t_0295_c155 from rfl) hs hc hst hm hw ?_
  intro nx ek'' _ _ hs hc hst hm hw cont'
  refine check155Eq hs hc hst hm hw ?_
  intro mid same hc hst hm hw clean0
  have hs := cont' mid same
  clear cont' same
  show SAhead F g S C mid ek
  dsimp only [t_44f8_c302] at hs
  step_spine_all
  cd_stepV hv1
  step_spine_all
  refine SAhead.enterCall (show cert.prog[155]? = some t_0295_c155 from rfl) hs hc hst hm hw ?_
  intro nx ek'' _ _ hs hc hst hm hw cont'
  refine check155Eq hs hc hst hm hw ?_
  intro mid same hc hst hm hw clean1
  have hs := cont' mid same
  clear cont' same
  show SAhead F g S C mid ek
  dsimp only [t_4508_c302] at hs
  step_spine_all
  cd_stepV hv2
  step_spine_all
  refine SAhead.enterCall (show cert.prog[248]? = some t_2896_c248 from rfl) hs hc hst hm hw ?_
  intro nx ek'' _ _ hs hc hst hm hw cont'
  refine check248Eq hs hc hst hm hw ?_
  intro mid same hc hst hm hw clean2
  have hs := cont' mid same
  clear cont' same
  show SAhead F g S C mid ek
  dsimp only [t_451b_c302] at hs
  step_spine_all
  cd_stepV hv3
  step_spine_all
  refine SAhead.enterCall (show cert.prog[249]? = some t_2876_c249 from rfl) hs hc hst hm hw ?_
  intro nx ek'' _ _ hs hc hst hm hw cont'
  refine check249Eq hs hc hst hm hw ?_
  intro mid same hc hst hm hw clean3
  have hs := cont' mid same
  clear cont' same
  show SAhead F g S C mid ek
  dsimp only [t_452e_c302] at hs
  step_spine_all
  cd_stepV hv4
  step_spine_all
  refine SAhead.enterCall (show cert.prog[155]? = some t_0295_c155 from rfl) hs hc hst hm hw ?_
  intro nx ek'' _ _ hs hc hst hm hw cont'
  refine check155Eq hs hc hst hm hw ?_
  intro mid same hc hst hm hw clean4
  have hs := cont' mid same
  clear cont' same
  show SAhead F g S C mid ek
  dsimp only [t_453f_c302] at hs
  step_spine_all
  refine cpsPre_ret (R := SAhead F g S C) hs hc hst hm hw ?_
  intro mid same hc hst hm hw
  have en : n.toNat = P.toNat + 160 := by
    rw [eqn]
    exact (fmp_add_ge lo hi (by decide)).2
  refine k mid _ _ same hc hst hm hw (fmpOk_of_wordAt (M := M.write 0x40 n.toBytes) (by fmp_simp) fn)
    (by omega) (by fmp_simp; omega) ?_ ?_
  · rw [(fmp_add_ge lo hi (c := Bytes.toU256 [32]) (by decide)).2,
      (fmp_add_ge lo hi (c := Bytes.toU256 [64]) (by decide)).2,
      (fmp_add_ge lo hi (c := Bytes.toU256 [96]) (by decide)).2,
      (fmp_add_ge lo hi (c := Bytes.toU256 [128]) (by decide)).2,
      show (Bytes.toU256 [32]).toNat = 32 from rfl, show (Bytes.toU256 [64]).toNat = 64 from rfl,
      show (Bytes.toU256 [96]).toNat = 96 from rfl, show (Bytes.toU256 [128]).toNat = 128 from rfl]
    constructor <;>
      simp (disch := first | (rw [U256.length_toBytes]; omega) | omega) only
        [Memory.wordAt_write_disjoint, Memory.wordAt_write_self] <;>
      first | exact hv0.symm | exact hv1.symm | exact hv2.symm | exact hv3.symm | exact hv4.symm
  · have m : (Bytes.toU256 [1] <<< (Bytes.toU256 [160]).toNat - Bytes.toU256 [1]) =
        PoolManager.mask160 := by decide
    have c32 : Bytes.toU256 [32] = (32 : U256) := by decide
    have c64 : Bytes.toU256 [64] = (64 : U256) := by decide
    have c96 : Bytes.toU256 [96] = (96 : U256) := by decide
    have c128 : Bytes.toU256 [128] = (128 : U256) := by decide
    have f24 : Bytes.toU256 [255, 255, 255] = (0xffffff : U256) := by decide
    have two : Bytes.toU256 [2] = (2 : U256) := by decide
    rw [m] at clean0 clean1 clean4
    rw [f24] at clean2
    rw [two] at clean3
    rw [c32] at hv1
    rw [c64] at hv2
    rw [c96] at hv3
    rw [c128] at hv4
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> unfold cdWord
    · rw [hv0]; exact clean0
    · rw [hv1]; exact clean1
    · rw [hv2]; exact clean2
    · rw [hv3]; exact clean3
    · rw [hv4]; exact clean4

/-- The validated decoder, keeping its five memory equations. -/
theorem decodeKeyV {off sz r : U256} (fmp : FmpOk M)
    (hs : SFunc.RunPrefix cert nd t_44d0_c302 ek) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = off :: sz :: r :: rest) (hm : nd.start.state.memory.ByteEq M)
    (hw : nd.start.state.world = W)
    (k : ∀ mid (p : U256) (M' : Memory), ek = some mid → mid.start.context = ctx →
      mid.start.state.stack = p :: rest → mid.start.state.memory.ByteEq M' →
      mid.start.state.world = W → FmpOk M' →
      0x60 ≤ p.toNat → p.toNat + 0xa0 ≤ (M'.wordAt 0x40).toNat → KeyCd M' p ctx.calldata off →
      SAhead F g S C mid none) :
    SAhead F g S C nd ek :=
  decodeKeyCanonical fmp hs hc hst hm hw fun mid p M' same hc hst hm hw f lo hi key _ =>
    k mid p M' same hc hst hm hw f lo hi key

/-- **The pool-key decoder at `0x44d0`**: it allocates five words, copies the key from call data
into them (checking each field) and returns their pointer; it keeps `FmpOk`, stores nothing and
spawns nothing. (`decodeKeyV` without its values.) -/
theorem decodeKeyS {off sz r : U256} (fmp : FmpOk M)
    (hs : SFunc.RunPrefix cert nd t_44d0_c302 ek) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = off :: sz :: r :: rest) (hm : nd.start.state.memory.ByteEq M)
    (hw : nd.start.state.world = W)
    (k : ∀ mid (p : U256) (M' : Memory), ek = some mid → mid.start.context = ctx →
      mid.start.state.stack = p :: rest → mid.start.state.memory.ByteEq M' →
      mid.start.state.world = W → FmpOk M' → SAhead F g S C mid none) :
    SAhead F g S C nd ek :=
  decodeKeyV fmp hs hc hst hm hw fun mid p M' same hc hst hm hw f _ _ _ => k mid p M' same hc hst hm hw f

end

/-- The record word the mint builds at `0x4848` (`PositionInfoLibrary.initialize`): the top 200 bits
of the key's hash `H`, the upper tick's 24 bits at bit `32`, the lower tick's at bit `8`. -/
def infoWord (A B H : U256) : U256 :=
  ((A.and (Bytes.toU256 [255, 255, 255, 0, 0, 0, 0])).or
      (H.and (Bytes.toU256 [255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
        255, 255, 255, 255, 255, 255, 255, 255, 255, 0, 0, 0, 0, 0, 0, 0]))).or
    (B.and (Bytes.toU256 [255, 255, 255, 0]))

/-- **The record's tick fields**: shifted right by `8` (by `32`), the record's low 24 bits are the
lower (upper) tick word's low 24 bits. -/
theorem infoWord_ticks (a1 a2 H : U256) :
    ((infoWord (a2 <<< (Bytes.toU256 [32]).toNat) (a1 <<< (Bytes.toU256 [8]).toNat) H) >>>
        (Bytes.toU256 [8]).toNat).toNat % 2 ^ 24 = a1.toNat % 2 ^ 24 ∧
      ((infoWord (a2 <<< (Bytes.toU256 [32]).toNat) (a1 <<< (Bytes.toU256 [8]).toNat) H) >>>
        (Bytes.toU256 [32]).toNat).toNat % 2 ^ 24 = a2.toNat % 2 ^ 24 := by
  have c1 : (Bytes.toU256 [255, 255, 255, 0, 0, 0, 0]).toNat = 0xffffff00000000 := by decide
  have c2 : (Bytes.toU256 [255, 255, 255, 0]).toNat = 0xffffff00 := by decide
  have c3 : (Bytes.toU256 [255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
      255, 255, 255, 255, 255, 255, 255, 255, 255, 0, 0, 0, 0, 0, 0, 0]).toNat = (2 ^ 200 - 1) <<< 56 := by
    decide
  have s8 : (Bytes.toU256 [8]).toNat = 8 := by decide
  have s32 : (Bytes.toU256 [32]).toNat = 32 := by decide
  unfold infoWord
  rw [U256.toNat_shiftRight, U256.toNat_shiftRight, U256.toNat_or, U256.toNat_or, U256.toNat_and,
    U256.toNat_and, U256.toNat_and, c1, c2, c3, U256.toNat_shiftLeft, U256.toNat_shiftLeft, s8, s32]
  generalize a1.toNat = x
  generalize a2.toNat = y
  generalize H.toNat = h
  constructor
  · apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow x]
    by_cases hi : i < 24
    · have e1 : ∀ j < 24, (0xffffff00000000 : Nat).testBit (8 + j) = false := by decide
      have e2 : ∀ j < 24, (0xffffff00 : Nat).testBit (8 + j) = true := by decide
      have e3 : ∀ j < 24, ((2 ^ 200 - 1) <<< 56 : Nat).testBit (8 + j) = false := by decide
      rw [decide_eq_true hi, Bool.true_and, Bool.true_and, Nat.testBit_shiftRight, Nat.testBit_or,
        Nat.testBit_or, Nat.testBit_and, Nat.testBit_and, Nat.testBit_and, e1 i hi, e2 i hi, e3 i hi,
        Bool.and_false, Bool.and_false, Bool.false_or, Bool.false_or, Bool.and_true,
        Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, decide_eq_true (show 8 + i < 256 by omega),
        decide_eq_true (show 8 + i ≥ 8 by omega), Bool.true_and, Bool.true_and, Nat.add_sub_cancel_left]
    · rw [decide_eq_false hi, Bool.false_and, Bool.false_and]
  · apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow y]
    by_cases hi : i < 24
    · have e1 : ∀ j < 24, (0xffffff00000000 : Nat).testBit (32 + j) = true := by decide
      have e2 : ∀ j < 24, (0xffffff00 : Nat).testBit (32 + j) = false := by decide
      have e3 : ∀ j < 24, ((2 ^ 200 - 1) <<< 56 : Nat).testBit (32 + j) = false := by decide
      rw [decide_eq_true hi, Bool.true_and, Bool.true_and, Nat.testBit_shiftRight, Nat.testBit_or,
        Nat.testBit_or, Nat.testBit_and, Nat.testBit_and, Nat.testBit_and, e1 i hi, e2 i hi, e3 i hi,
        Bool.and_false, Bool.and_false, Bool.or_false, Bool.or_false, Bool.and_true,
        Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, decide_eq_true (show 32 + i < 256 by omega),
        decide_eq_true (show 32 + i ≥ 32 by omega), Bool.true_and, Bool.true_and, Nat.add_sub_cancel_left]
    · rw [decide_eq_false hi, Bool.false_and, Bool.false_and]

/-- **The record's pool-id bits are the hash's, and its low byte (the subscriber flag) is zero.** -/
theorem infoWord_bits (A B H : U256) :
    (infoWord A B H).toNat / 2 ^ 56 = H.toNat / 2 ^ 56 ∧ (infoWord A B H).toNat % 2 ^ 8 = 0 := by
  have c1 : (Bytes.toU256 [255, 255, 255, 0, 0, 0, 0]).toNat = 0xffffff00000000 := by decide
  have c2 : (Bytes.toU256 [255, 255, 255, 0]).toNat = 0xffffff00 := by decide
  have c3 : (Bytes.toU256 [255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
      255, 255, 255, 255, 255, 255, 255, 255, 255, 0, 0, 0, 0, 0, 0, 0]).toNat = (2 ^ 200 - 1) <<< 56 := by
    decide
  have hH := U256.toNat_lt H
  unfold infoWord
  rw [U256.toNat_or, U256.toNat_or, U256.toNat_and, U256.toNat_and, U256.toNat_and, c1, c2, c3]
  generalize A.toNat = a at *
  generalize B.toNat = b at *
  generalize H.toNat = h at *
  constructor
  · apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_div_two_pow, Nat.testBit_div_two_pow]
    have e1 : (0xffffff00000000 : Nat).testBit (i + 56) = false :=
      Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le (show _ < 2 ^ 56 by decide) (Nat.pow_le_pow_right (by decide) (by omega)))
    have e2 : (0xffffff00 : Nat).testBit (i + 56) = false :=
      Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le (show _ < 2 ^ 56 by decide) (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_and, Nat.testBit_and, Nat.testBit_and, e1, e2,
      Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, Bool.and_false, Bool.and_false, Bool.false_or,
      Bool.or_false]
    by_cases hi : i < 200
    · rw [decide_eq_true (show i + 56 ≥ 56 by omega), decide_eq_true (show i + 56 - 56 < 200 by omega),
        Bool.true_and, Bool.and_true]
    · rw [Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hH (Nat.pow_le_pow_right (by decide) (by omega))),
        Bool.false_and]
  · apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow, Nat.zero_testBit]
    by_cases hi : i < 8
    · have e1 : ∀ j < 8, (0xffffff00000000 : Nat).testBit j = false := by decide
      have e2 : ∀ j < 8, (0xffffff00 : Nat).testBit j = false := by decide
      have e3 : ∀ j < 8, ((2 ^ 200 - 1) <<< 56 : Nat).testBit j = false := by decide
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_and, Nat.testBit_and, Nat.testBit_and, e1 i hi,
        e2 i hi, e3 i hi, Bool.and_false, Bool.and_false, Bool.and_false, Bool.or_false, Bool.or_false,
        Bool.and_false]
    · rw [decide_eq_false hi, Bool.false_and]

/-- `SIGNEXTEND 2` keeps the low 24 bits. -/
theorem signextend_two_mod (x : U256) :
    (U256.signextend (Bytes.toU256 [2]) x).toNat % 2 ^ 24 = x.toNat % 2 ^ 24 := by
  have h2 : (Bytes.toU256 [2]).toNat = 2 := by decide
  have hr := Nat.mod_lt x.toNat (show 2 ^ 24 > 0 by decide)
  rw [U256.toNat_signextend, h2, ite_eq_left (by decide)]
  rw [show 8 * 2 + 8 = 24 from rfl]
  split <;> omega

/-- `SIGNEXTEND 2` reads only the low 24 bits. -/
theorem signextend_two_congr {x y : U256} (h : x.toNat % 2 ^ 24 = y.toNat % 2 ^ 24) :
    U256.signextend (Bytes.toU256 [2]) x = U256.signextend (Bytes.toU256 [2]) y := by
  apply U256.toNat_inj
  have h2 : (Bytes.toU256 [2]).toNat = 2 := by decide
  have b23 : x.toNat.testBit 23 = y.toNat.testBit 23 := by
    have hx := Nat.testBit_mod_two_pow x.toNat 24 23
    have hy := Nat.testBit_mod_two_pow y.toNat 24 23
    rw [h, hy, decide_eq_true (show 23 < 24 by omega), Bool.true_and, Bool.true_and] at hx
    exact hx.symm
  rw [U256.toNat_signextend, U256.toNat_signextend, h2, ite_eq_left (show (2 : Nat) < 31 by decide),
    ite_eq_left (show (2 : Nat) < 31 by decide), show 8 * 2 + 7 = 23 from rfl,
    show 8 * 2 + 8 = 24 from rfl, b23, h]

/-- `SIGNEXTEND 2` twice of a word with the same low 24 bits as `y` is `SIGNEXTEND 2` of `y`. -/
theorem signextend_two_twice {x y : U256} (h : x.toNat % 2 ^ 24 = y.toNat % 2 ^ 24) :
    U256.signextend (Bytes.toU256 [2]) (U256.signextend (Bytes.toU256 [2]) x) =
      U256.signextend (Bytes.toU256 [2]) y := by
  rw [signextend_two_congr h]
  exact signextend_two_congr (signextend_two_mod y)

/-- **The filing check**: the deployed code reads the tick spacing as `SIGNEXTEND 2` twice of the
word shifted right by `184`; it takes the "not yet filed" branch when that is zero, which means the
spacing's 24 bits are zero. -/
theorem spacing_zero {y : U256}
    (h : U256.signextend (Bytes.toU256 [2])
      (U256.signextend (Bytes.toU256 [2]) (y >>> (Bytes.toU256 [184]).toNat)) = 0) :
    y.toNat / 2 ^ 184 % 2 ^ 24 = 0 := by
  have h1 := signextend_two_mod (U256.signextend (Bytes.toU256 [2]) (y >>> (Bytes.toU256 [184]).toNat))
  rw [h, signextend_two_mod, U256.toNat_shiftRight] at h1
  rw [Nat.shiftRight_eq_div_pow, show (Bytes.toU256 [184]).toNat = 184 from by decide] at h1
  rw [← h1]
  rfl

/-- Adding zero, with the zero a cast natural. -/
theorem add_natZero (k : U256) : k + (0 : Nat).toU256 = k := by
  apply U256.toNat_inj
  rw [U256.toNat_add, U256.toNat_toU256_of_lt (by decide), Nat.add_zero,
    Nat.lowBits_eq_of_lt (U256.toNat_lt k)]

/-- **The mint's token number is `nextTokenId`'s word, and the mint bumps it**: at a node `y` of
the frame's spine, with only static calls from `y` to the check's node `g`, slot `8` of the
frame's account holds `T`, and the node after `y` (`y`'s `SSTORE`) has `T + 1` there and every other
slot of the account as at `y`. -/
def MintSlotAt (F g : Frame.Run.Node) (T : U256) : Prop :=
  ∃ y y', y ∈ Frame.Run.spine F.run ∧ y.parentNext = some y' ∧ StaticPrefix y g ∧
    (y.start.state.world.state.get F.start.context.recipient).storage.get (Bytes.toU256 [8]) = T ∧
    (y'.start.state.world.state.get F.start.context.recipient).storage.get (Bytes.toU256 [8]) = T + 1 ∧
    ∀ k', k' ≠ Bytes.toU256 [8] →
      (y'.start.state.world.state.get F.start.context.recipient).storage.get k' =
        (y.start.state.world.state.get F.start.context.recipient).storage.get k'

/-- **`MintSlotAt` at the named nodes**: `y` (the store of `nextTokenId`) and `y'` (the node after
it) witness `MintSlotAt F g T`. -/
def MintSlotOf (F g : Frame.Run.Node) (T : U256) (y y' : Frame.Run.Node) : Prop :=
  y ∈ Frame.Run.spine F.run ∧ y.parentNext = some y' ∧ StaticPrefix y g ∧
    (y.start.state.world.state.get F.start.context.recipient).storage.get (Bytes.toU256 [8]) = T ∧
    (y'.start.state.world.state.get F.start.context.recipient).storage.get (Bytes.toU256 [8]) = T + 1 ∧
    ∀ k', k' ≠ Bytes.toU256 [8] →
      (y'.start.state.world.state.get F.start.context.recipient).storage.get k' =
        (y.start.state.world.state.get F.start.context.recipient).storage.get k'

theorem MintSlotOf.slotAt {F g y y' : Frame.Run.Node} {T : U256} (h : MintSlotOf F g T y y') :
    MintSlotAt F g T :=
  ⟨y, y', h⟩

/-- **No store from `a` to `b`**: `b` lies on `a`'s spine and no node before it there is an
`SSTORE`. -/
def StoreFree (a b : Frame.Run.Node) : Prop :=
  ∃ pre, pre ++ Frame.Run.spine b.run = Frame.Run.spine a.run ∧ ∀ w ∈ pre, ¬ IsSStoreNode w

theorem StoreFree.refl (a : Frame.Run.Node) : StoreFree a a :=
  ⟨[], rfl, fun _ h => by cases h⟩

/-- A step from a node that is not a store keeps `StoreFree`. -/
theorem StoreFree.step {a nd nx : Frame.Run.Node} (h : StoreFree a nd) (next : nd.parentNext = some nx)
    (ns : ¬ IsSStoreNode nd) : StoreFree a nx := by
  obtain ⟨pre, eq, hp⟩ := h
  refine ⟨pre ++ [nd], ?_, ?_⟩
  · rw [List.append_assoc, List.singleton_append, ← spine_of_parentNext_some next, eq]
  · intro w hw
    rcases List.mem_append.mp hw with m | m
    · exact hp w m
    · rw [List.mem_singleton.mp m]; exact ns

/-- **A walk relation from a node reached with no store since `a`.** -/
def Spared (a : Frame.Run.Node) (R : Frame.Run.Node → Option Frame.Run.Node → Prop)
    (nd : Frame.Run.Node) (endN : Option Frame.Run.Node) : Prop :=
  StoreFree a nd → R nd endN

instance {a : Frame.Run.Node} {R : Frame.Run.Node → Option Frame.Run.Node → Prop} [SpineStep R] :
    SpineStep (Spared a R) where
  step hop quiet noStore next k := fun sf =>
    SpineStep.step hop quiet noStore next (k (sf.step next fun st => noStore (Option.some.inj (hop.symm.trans st.1))))

instance {a : Frame.Run.Node} {R : Frame.Run.Node → Option Frame.Run.Node → Prop} [SpineCut R] :
    SpineCut (Spared a R) where
  cut hop quiet noStore last := fun _ => SpineCut.cut hop quiet noStore last

/-- **One store to the frame's account**: in `V'` the word at `key` is `val` and every other word of
the frame's account is as in `V`. -/
def SlotUpd (F : Frame.Run.Node) (V V' : World) (key val : U256) : Prop :=
  (V'.state.get F.start.context.recipient).storage.get key = val ∧
    ∀ k, k ≠ key → (V'.state.get F.start.context.recipient).storage.get k =
      (V.state.get F.start.context.recipient).storage.get k

/-- An `SSTORE` node running in `F`'s context is one `SlotUpd` from its world to the next node's. -/
theorem slotUpd_of_run {F nd nx : Frame.Run.Node} {key val : U256} {rest : List U256} {V : World}
    (hc : nd.start.context = F.start.context) (hw : nd.start.state.world = V)
    (hst : nd.start.state.stack = key :: val :: rest)
    (run : NextOp.Run nd.start.context nd.start.state (.plain .sstore) nx.start.state) :
    SlotUpd F V nx.start.state.world key val := by
  obtain ⟨-, -, -, h1, h2, -, -⟩ := step_sstore_world hst run
  rw [hc] at h1 h2
  rw [hw] at h2
  exact ⟨h1, h2⟩

/-- The five ABI words the mint hashes to obtain the pool id. -/
def keyCdBytes (cd : Bytes) (off : U256) : Bytes :=
  (cdWord cd off).toBytes ++ (cdWord cd (off + Bytes.toU256 [32])).toBytes ++
    (cdWord cd (off + Bytes.toU256 [64])).toBytes ++ (cdWord cd (off + Bytes.toU256 [96])).toBytes ++
    (cdWord cd (off + Bytes.toU256 [128])).toBytes

/-- Reading the five key words from the decoder's memory gives the five calldata words. -/
theorem KeyCd.read_bytes {M : Memory} {p off : U256} {cd : Bytes} (h : KeyCd M p cd off) :
    (M.read p.toNat 160).1 = keyCdBytes cd off := by
  rw [show (160 : Nat) = 32 + 128 from rfl, Memory.read_append M p.toNat 32 128,
    show (128 : Nat) = 32 + 96 from rfl, Memory.read_append M (p.toNat + 32) 32 96,
    show (96 : Nat) = 32 + 64 from rfl, Memory.read_append M (p.toNat + 64) 32 64,
    show (64 : Nat) = 32 + 32 from rfl, Memory.read_append M (p.toNat + 96) 32 32]
  simp only [Memory.read_wordAt_bytes, h.w0, h.w1, h.w2, h.w3, h.w4, keyCdBytes, cdWord, List.append_assoc]

/-- The filed key's second word as the mint writes it at `0x4720` over `o`: `o`'s low 160 bits (the
second currency, written before) and top 48 bits kept, the fee's 24 bits at bit `160`, the tick
spacing's 24 bits at bit `184`. -/
def keyWord1 (o c64 c96 : U256) : U256 :=
  ((o.and (Bytes.toU256 [255, 255, 255, 255, 255, 255, 0, 0, 0, 0, 0, 0, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255])).or
      ((c64 <<< (Bytes.toU256 [160]).toNat).and (Bytes.toU256 [255, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]))).or
    ((Bytes.toU256 [255, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).and (c96 <<< (Bytes.toU256 [184]).toNat))

/-- **The second key word's fields**: its low 160 bits are `o`'s, its fee bits `c64`'s low 24 bits, its
tick spacing bits `c96`'s low 24 bits. -/
theorem keyWord1_bits (o c64 c96 : U256) :
    (keyWord1 o c64 c96).toNat % 2 ^ 160 = o.toNat % 2 ^ 160 ∧
      (keyWord1 o c64 c96).toNat / 2 ^ 160 % 2 ^ 24 = c64.toNat % 2 ^ 24 ∧
      (keyWord1 o c64 c96).toNat / 2 ^ 184 % 2 ^ 24 = c96.toNat % 2 ^ 24 := by
  have cA : (Bytes.toU256 [255, 255, 255, 255, 255, 255, 0, 0, 0, 0, 0, 0, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255]).toNat = 0xffffffffffff000000000000ffffffffffffffffffffffffffffffffffffffff := by decide
  have cB : (Bytes.toU256 [255, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).toNat = 0xffffff0000000000000000000000000000000000000000 := by decide
  have cC : (Bytes.toU256 [255, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).toNat = 0xffffff0000000000000000000000000000000000000000000000 := by decide
  have s160 : (Bytes.toU256 [160]).toNat = 160 := by decide
  have s184 : (Bytes.toU256 [184]).toNat = 184 := by decide
  unfold keyWord1
  rw [U256.toNat_or, U256.toNat_or, U256.toNat_and, U256.toNat_and, U256.toNat_and, cA, cB, cC,
    U256.toNat_shiftLeft, U256.toNat_shiftLeft, s160, s184]
  generalize o.toNat = x
  generalize c64.toNat = y
  generalize c96.toNat = z
  refine ⟨?_, ?_, ?_⟩
  · apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow x]
    by_cases hi : i < 160
    · have eA : ∀ j < 160, (0xffffffffffff000000000000ffffffffffffffffffffffffffffffffffffffff : Nat).testBit j = true := by decide +kernel
      have eB : ∀ j < 160, (0xffffff0000000000000000000000000000000000000000 : Nat).testBit j = false := by decide +kernel
      have eC : ∀ j < 160, (0xffffff0000000000000000000000000000000000000000000000 : Nat).testBit j = false := by decide +kernel
      rw [decide_eq_true hi, Bool.true_and, Bool.true_and, Nat.testBit_or, Nat.testBit_or, Nat.testBit_and,
        Nat.testBit_and, Nat.testBit_and, eA i hi, eB i hi, eC i hi, Bool.and_true, Bool.and_false,
        Bool.false_and, Bool.or_false, Bool.or_false]
    · rw [decide_eq_false hi, Bool.false_and, Bool.false_and]
  · apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow y, Nat.testBit_div_two_pow]
    by_cases hi : i < 24
    · have eA : ∀ j < 24, (0xffffffffffff000000000000ffffffffffffffffffffffffffffffffffffffff : Nat).testBit (j + 160) = false := by decide +kernel
      have eB : ∀ j < 24, (0xffffff0000000000000000000000000000000000000000 : Nat).testBit (j + 160) = true := by decide +kernel
      have eC : ∀ j < 24, (0xffffff0000000000000000000000000000000000000000000000 : Nat).testBit (j + 160) = false := by decide +kernel
      rw [decide_eq_true hi, Bool.true_and, Bool.true_and, Nat.testBit_or, Nat.testBit_or, Nat.testBit_and,
        Nat.testBit_and, Nat.testBit_and, eA i hi, eB i hi, eC i hi, Bool.and_false, Bool.and_true,
        Bool.false_and, Bool.false_or, Bool.or_false, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft,
        decide_eq_true (show i + 160 < 256 by omega), decide_eq_true (show i + 160 ≥ 160 by omega),
        Bool.true_and, Bool.true_and, Nat.add_sub_cancel]
    · rw [decide_eq_false hi, Bool.false_and, Bool.false_and]
  · apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow z, Nat.testBit_div_two_pow]
    by_cases hi : i < 24
    · have eA : ∀ j < 24, (0xffffffffffff000000000000ffffffffffffffffffffffffffffffffffffffff : Nat).testBit (j + 184) = false := by decide +kernel
      have eB : ∀ j < 24, (0xffffff0000000000000000000000000000000000000000 : Nat).testBit (j + 184) = false := by decide +kernel
      have eC : ∀ j < 24, (0xffffff0000000000000000000000000000000000000000000000 : Nat).testBit (j + 184) = true := by decide +kernel
      rw [decide_eq_true hi, Bool.true_and, Bool.true_and, Nat.testBit_or, Nat.testBit_or, Nat.testBit_and,
        Nat.testBit_and, Nat.testBit_and, eA i hi, eB i hi, eC i hi, Bool.and_false, Bool.and_false,
        Bool.false_or, Bool.false_or, Bool.true_and, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft,
        decide_eq_true (show i + 184 < 256 by omega), decide_eq_true (show i + 184 ≥ 184 by omega),
        Bool.true_and, Bool.true_and, Nat.add_sub_cancel]
    · rw [decide_eq_false hi, Bool.false_and, Bool.false_and]

/-- **The filing check's other branch**: the tick spacing the deployed code reads is nonzero, so the
spacing's 24 bits are nonzero. -/
theorem spacing_nonzero {y : U256}
    (h : U256.signextend (Bytes.toU256 [2])
      (U256.signextend (Bytes.toU256 [2]) (y >>> (Bytes.toU256 [184]).toNat)) ≠ 0) :
    y.toNat / 2 ^ 184 % 2 ^ 24 ≠ 0 := by
  intro hz
  apply h
  have e : (y >>> (Bytes.toU256 [184]).toNat).toNat % 2 ^ 24 = (0 : U256).toNat % 2 ^ 24 := by
    rw [U256.toNat_shiftRight, Nat.shiftRight_eq_div_pow, show (Bytes.toU256 [184]).toNat = 184 from by decide]
    exact hz
  rw [signextend_two_twice e]
  decide

/-- **The words the mint files under the pool id `pid`** (`0x4636`), from `V` to `V'`: the first word
with the call data word at `a0`'s low 160 bits (the first currency), the second with the next word's
low 160 bits (the second currency), then the fee and tick spacing bits (`keyWord1`) from the words at
`a0 + 64` and `a0 + 96`, the third with the word at `a0 + 128`'s low 160 bits (the hooks). -/
def FiledWrites (F : Frame.Run.Node) (a0 pid : U256) (V V' : World) : Prop :=
  ∃ (v0 v1 v2 v3 : U256) (V5 V6 V7 : World),
    SlotUpd F V V5 (keccakTwoWords pid 10) v0 ∧
      v0.toNat % 2 ^ 160 = (cdWord F.start.context.calldata a0).toNat % 2 ^ 160 ∧
    SlotUpd F V5 V6 (keccakTwoWords pid 10 + 1) v1 ∧
      v1.toNat % 2 ^ 160 = (cdWord F.start.context.calldata (a0 + 32)).toNat % 2 ^ 160 ∧
    SlotUpd F V6 V7 (keccakTwoWords pid 10 + 1) v2 ∧ v2.toNat % 2 ^ 160 = v1.toNat % 2 ^ 160 ∧
      v2.toNat / 2 ^ 160 % 2 ^ 24 = (cdWord F.start.context.calldata (a0 + 64)).toNat % 2 ^ 24 ∧
      v2.toNat / 2 ^ 184 % 2 ^ 24 = (cdWord F.start.context.calldata (a0 + 96)).toNat % 2 ^ 24 ∧
    SlotUpd F V7 V' (keccakTwoWords pid 10 + 2) v3 ∧
      v3.toNat % 2 ^ 160 = (cdWord F.start.context.calldata (a0 + 128)).toNat % 2 ^ 160

/-- **The mint front's stores, from the handler's world `W` to the world `W'` at `0x4917`**:
`nextTokenId` from `T` to `T + 1`; a balance word whose key the frame hashed; the owner word of `T`
holding `a6`'s low 160 bits; the record word of `T` (the frame having hashed `(T, 9)`), `I`; then, `pid` the record's top 200 bits, the
frame having hashed `(pid, 10)`: either the tick spacing filed under `pid` is nonzero at `W4` and
nothing more is stored, or it is zero there and the key is filed (`FiledWrites`). -/
def MintWrites (F : Frame.Run.Node) (a0 a6 T I : U256) (W W' : World) : Prop :=
  ∃ (kb v3 v2 pid : U256) (W1 W2 W3 W4 : World),
    kb.toBytes ++ (3 : U256).toBytes ∈ hashed F ∧ T.toBytes ++ (9 : U256).toBytes ∈ hashed F ∧
    SlotUpd F W W1 (Bytes.toU256 [8]) (T + 1) ∧ SlotUpd F W1 W2 (keccakTwoWords kb 3) v3 ∧
    SlotUpd F W2 W3 (keccakTwoWords T 2) v2 ∧ v2.toNat % 2 ^ 160 = a6.toNat % 2 ^ 160 ∧
    SlotUpd F W3 W4 (keccakTwoWords T 9) I ∧
    pid = (Bytes.toU256 [255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
      255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 0, 0, 0, 0, 0, 0, 0]).and
        ((Bytes.toU256 [255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
          255, 255, 255, 255, 255, 255, 255, 255, 255, 0, 0, 0, 0, 0, 0, 0]).and I) ∧
    pid.toBytes ++ (10 : U256).toBytes ∈ hashed F ∧
    ((W' = W4 ∧ ((W4.state.get F.start.context.recipient).storage.get
        (keccakTwoWords pid 10 + 1)).toNat / 2 ^ 184 % 2 ^ 24 ≠ 0) ∨
      (((W4.state.get F.start.context.recipient).storage.get
        (keccakTwoWords pid 10 + 1)).toNat / 2 ^ 184 % 2 ^ 24 = 0 ∧ FiledWrites F a0 pid W4 W'))

/-- **The `INVALID_RECIPIENT` check** (`0x3094`): past it, the recipient's address bits are nonzero. -/
theorem recipient_nonzero {v : U256}
    (h : (((v.and (Bytes.toU256 [1] <<< (Bytes.toU256 [160]).toNat - Bytes.toU256 [1])).eqCheck 0).eqCheck 0).eqCheck
      0 = 0) :
    v.toNat % 2 ^ 160 ≠ 0 := by
  have h1 : ((v.and (Bytes.toU256 [1] <<< (Bytes.toU256 [160]).toNat - Bytes.toU256 [1])).eqCheck 0).eqCheck 0 ≠ 0 :=
    fun h0 => by rw [h0] at h; exact absurd h (by decide)
  have h2 := U256.eqCheck_ne_zero_iff.mp h1
  have h3 : v.and (Bytes.toU256 [1] <<< (Bytes.toU256 [160]).toNat - Bytes.toU256 [1]) ≠ 0 :=
    fun h0 => by rw [h0] at h2; exact absurd h2 (by decide)
  have c2 : (Bytes.toU256 [1] <<< (Bytes.toU256 [160]).toNat - Bytes.toU256 [1]).toNat = 2 ^ 160 - 1 := by
    decide
  intro hz
  apply h3
  apply U256.toNat_inj
  rw [U256.toNat_and, c2, Nat.and_two_pow_sub_one_eq_mod, hz]
  rfl

/-- `MintWrites` on the path that files nothing (the tick spacing filed under `pid` is nonzero). -/
theorem writesN {F : Frame.Run.Node} {a0 a6 T I pid : U256} {W W1 W2 W3 W4 : World}
    (u1 : SlotUpd F W W1 (Bytes.toU256 [8]) (T + Bytes.toU256 [1]))
    (u2 : ∃ kb v, kb.toBytes ++ (3 : U256).toBytes ∈ hashed F ∧ SlotUpd F W1 W2 (keccakTwoWords kb 3) v)
    (u3 : ∃ v, SlotUpd F W2 W3 (keccakTwoWords T 2) v ∧ v.toNat % 2 ^ 160 = a6.toNat % 2 ^ 160)
    (u4 : SlotUpd F W3 W4 (keccakTwoWords T 9) I) (seen9 : T.toBytes ++ (9 : U256).toBytes ∈ hashed F)
    (hpid : (Bytes.toU256 [255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
      255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 0, 0, 0, 0, 0, 0, 0]).and ((Bytes.toU256 [255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
      255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 0, 0, 0, 0, 0, 0, 0]).and I) = pid)
    (seen10 : pid.toBytes ++ (10 : U256).toBytes ∈ hashed F)
    (nf : ((Bytes.toU256 [2]).signextend ((Bytes.toU256 [2]).signextend
      ((W4.state.get F.start.context.recipient).storage.get
        (keccakTwoWords pid (Bytes.toU256 [10]) + Bytes.toU256 [1]) >>> (Bytes.toU256 [184]).toNat))).eqCheck 0 = 0) :
    MintWrites F a0 a6 T I W W4 := by
  obtain ⟨kb, v3, s3, u2⟩ := u2
  obtain ⟨v2, u3, o3⟩ := u3
  have ne : (Bytes.toU256 [2]).signextend ((Bytes.toU256 [2]).signextend
      ((W4.state.get F.start.context.recipient).storage.get
        (keccakTwoWords pid (Bytes.toU256 [10]) + Bytes.toU256 [1]) >>> (Bytes.toU256 [184]).toNat)) ≠ 0 :=
    fun h0 => by rw [h0] at nf; exact absurd nf (by decide)
  exact ⟨kb, v3, v2, pid, W1, W2, W3, W4, s3, seen9, u1, u2, u3, o3, u4, hpid.symm, seen10,
    Or.inl ⟨rfl, spacing_nonzero ne⟩⟩

/-- `MintWrites` on the path that files the key (the tick spacing filed under `pid` is zero). -/
theorem writesF {F : Frame.Run.Node} {a0 a6 T I pid : U256} {W W1 W2 W3 W4 W5 W6 W7 W8 : World}
    (u1 : SlotUpd F W W1 (Bytes.toU256 [8]) (T + Bytes.toU256 [1]))
    (u2 : ∃ kb v, kb.toBytes ++ (3 : U256).toBytes ∈ hashed F ∧ SlotUpd F W1 W2 (keccakTwoWords kb 3) v)
    (u3 : ∃ v, SlotUpd F W2 W3 (keccakTwoWords T 2) v ∧ v.toNat % 2 ^ 160 = a6.toNat % 2 ^ 160)
    (u4 : SlotUpd F W3 W4 (keccakTwoWords T 9) I) (seen9 : T.toBytes ++ (9 : U256).toBytes ∈ hashed F)
    (hpid : (Bytes.toU256 [255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
      255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 0, 0, 0, 0, 0, 0, 0]).and ((Bytes.toU256 [255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
      255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 0, 0, 0, 0, 0, 0, 0]).and I) = pid)
    (seen10 : pid.toBytes ++ (10 : U256).toBytes ∈ hashed F)
    (z4 : ((W4.state.get F.start.context.recipient).storage.get (keccakTwoWords pid 10 + 1)).toNat /
      2 ^ 184 % 2 ^ 24 = 0)
    (u5 : ∃ v, SlotUpd F W4 W5 (keccakTwoWords pid 10) v ∧
      v.toNat % 2 ^ 160 = (cdWord F.start.context.calldata a0).toNat % 2 ^ 160)
    (u6 : ∃ v, SlotUpd F W5 W6 (keccakTwoWords pid 10 + 1) v ∧
      v.toNat % 2 ^ 160 = (cdWord F.start.context.calldata (a0 + 32)).toNat % 2 ^ 160)
    (u7 : ∃ v, SlotUpd F W6 W7 (keccakTwoWords pid 10 + 1) v ∧
      v = keyWord1 ((W6.state.get F.start.context.recipient).storage.get (keccakTwoWords pid 10 + 1))
        (cdWord F.start.context.calldata (a0 + 64)) (cdWord F.start.context.calldata (a0 + 96)))
    (u8 : ∃ v, SlotUpd F W7 W8 (keccakTwoWords pid 10 + 2) v ∧
      v.toNat % 2 ^ 160 = (cdWord F.start.context.calldata (a0 + 128)).toNat % 2 ^ 160) :
    MintWrites F a0 a6 T I W W8 := by
  obtain ⟨kb, v3, s3, u2⟩ := u2
  obtain ⟨v2, u3, o3⟩ := u3
  obtain ⟨w0, u5, o5⟩ := u5
  obtain ⟨w1, u6, o6⟩ := u6
  obtain ⟨w2, u7, e7⟩ := u7
  obtain ⟨w3, u8, o8⟩ := u8
  have b := keyWord1_bits ((W6.state.get F.start.context.recipient).storage.get (keccakTwoWords pid 10 + 1))
    (cdWord F.start.context.calldata (a0 + 64)) (cdWord F.start.context.calldata (a0 + 96))
  rw [← e7, u6.1] at b
  exact ⟨kb, v3, v2, pid, W1, W2, W3, W4, s3, seen9, u1, u2, u3, o3, u4, hpid.symm, seen10,
    Or.inr ⟨z4, w0, w1, w2, w3, W5, W6, W7, u5, o5, u6, o6, u7, b.1, b.2.1, b.2.2, u8, o8⟩⟩

/-- The successful owner and record stores in their actual order from the mint check to the
call preparation. Each successor witnesses that the corresponding store has executed. -/
def MintStoreNodes (g z : Frame.Run.Node) (T owner info : U256) : Prop :=
  ∃ o o' r r', StaticPrefix g o ∧ IsSStoreNode o ∧ SStoreKey o = keccakTwoWords T 2 ∧
    (SStoreVal o).toNat % 2 ^ 160 = owner.toNat % 2 ^ 160 ∧ o.parentNext = some o' ∧
    StaticPrefix o' r ∧ IsSStoreNode r ∧ SStoreKey r = keccakTwoWords T 9 ∧
    SStoreVal r = info ∧ r.parentNext = some r' ∧ StaticPrefix r' z

/-- **The mint's front with its stores' values** (`MintWrites`): as `mintFrontAtOfY`, the
continuation also handed the world at the store `y` of `nextTokenId` (`W`), that the recipient argument `a6` has nonzero low 160 bits (solmate's
`INVALID_RECIPIENT` check at `0x3094`) and the chain of single-slot updates the front makes to the
frame's account from the handler's world `W` to the world `W'` at `0x4917`. -/
theorem mintFrontAtOfStores
    {ek : Option Frame.Run.Node} {M : Memory} {W : World} {a0 a1 a2 a3 a4 a5 a6 a7 a8 ret : U256}
    {rest : List U256} (hS : ∀ x, MintStoreOf F a6 x → S x)
    (hs : SFunc.RunPrefix cert nd t_478a_c268 ek) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (fmp : FmpOk M)
    (k : ∀ nx g (T L I : U256) (M' : Memory) (W' : World), MintAt F g T →
      T.toBytes ++ (2 : U256).toBytes ∈ hashed F → SFunc.RunPrefix cert nx t_4917_c319 ek →
      nx.start.context = F.start.context →
      nx.start.state.stack = L :: Bytes.toU256 [73, 31] :: I :: a0 :: T :: a7 :: a8 :: Bytes.toU256 [73, 37] ::
        a4 :: a5 :: Bytes.toU256 [2, 181] :: ret :: rest →
      nx.start.state.memory.ByteEq M' → nx.start.state.world = W' → FmpOk M' → I.toNat % 2 ^ 8 = 0 →
      (I >>> (Bytes.toU256 [8]).toNat).toNat % 2 ^ 24 = a1.toNat % 2 ^ 24 →
      (I >>> (Bytes.toU256 [32]).toNat).toNat % 2 ^ 24 = a2.toNat % 2 ^ 24 →
      (W.state.get F.start.context.recipient).storage.get (Bytes.toU256 [8]) = T → L = a3 →
      (∃ y y', MintSlotOf F g T y y' ∧ StoreFree nd y ∧ y.start.state.world = W) → a6.toNat % 2 ^ 160 ≠ 0 →
      MintWrites F a0 a6 T I W W' →
      I.toNat / 2 ^ 56 = (keccakBytes (keyCdBytes F.start.context.calldata a0)).toNat / 2 ^ 56 →
      CanonicalKeyCd F.start.context.calldata a0 → MintStoreNodes g nx T a6 I →
      SAhead F g S C nx ek) : Ahead F S C nd ek := by
  refine SAhead.start fun g0 _ => ?_
  obtain ⟨a, ha⟩ : ∃ a, a = nd := ⟨nd, rfl⟩
  refine (show Spared a (SAhead F g0 S C) nd ek → _ from fun h => h (ha ▸ StoreFree.refl a)) ?_
  dsimp only [t_478a_c268] at hs
  step_spine_all
  simp only [List.set] at hst
  generalize hT : (W.state.get F.start.context.recipient).storage.get (Bytes.toU256 [8]) = T at hst
  intro sf
  rw [ha] at sf
  refine SAhead.rebaseFrom fun locN preN => ?_
  have yMem : nx ∈ Frame.Run.spine F.run := locN.subset preN.mem
  have yW : (nx.start.state.world.state.get F.start.context.recipient).storage.get (Bytes.toU256 [8]) = T := by
    rw [hw]; exact hT
  have yC := hc
  obtain ⟨y, hy⟩ : ∃ y, y = nx := ⟨nx, rfl⟩
  rw (occs := .pos [1]) [← hy]
  rw [← hy] at yMem yW yC sf
  refine SAhead.store hs (fun _ _ _ => hS _ (Or.inl ?_)) ?_
  · simp only [SStoreKey, hst, List.headD_cons]
    rfl
  intro nx hpn run hs
  rw [← hy] at hpn run hst hc hm
  have yWw : y.start.state.world = W := by rw [hy]; exact hw
  have u1 := slotUpd_of_run (V := W) hc yWw hst run
  obtain ⟨hst, hm', -, w8, wk, -, -⟩ := step_sstore_world hst run
  rw [yC] at w8 wk
  have slot : ∀ g, StaticPrefix y g → ∃ y', MintSlotOf F g T y y' := fun g pre => ⟨nx, yMem, hpn, pre, yW,
    by rw [w8, show Bytes.toU256 [1] = (1 : U256) from by decide],
    fun k' ne => wk k' ne⟩
  have hc : nx.start.context = F.start.context := (parentNext_context hpn).1.trans hc
  have hm : nx.start.state.memory.ByteEq _ := byteEq_of_eq hm' hm
  generalize hw : nx.start.state.world = W1 at u1 ⊢
  clear * - k hS hT slot sf hs hc hst hm hw fmp u1 yWw
  show SAhead F y S C nx ek
  step_spine_all
  refine SAhead.enterCall (show cert.prog[233]? = some t_3094_c233 from rfl) hs hc hst hm hw ?_
  intro nx ek' _ _ hs hc hst hm hw cont
  dsimp only [t_3094_c233] at hs
  step_spine_all
  refine cpsPre_branch (R := SAhead F y S C) hs hc hst hm hw ?_ ?_
  swap
  · intro nx _ hs _ _ _ _
    exact SAhead.closed quiet_checked closed_checked hs (by decide +kernel)
  intro nx rnz hs hc hst hm hw
  dsimp only [t_309a_c233] at hs
  refine cpsPre_ret (R := SAhead F y S C) hs hc hst hm hw ?_
  intro mid same hc hst hm hw
  have hs := cont mid same
  clear * - k hS hT slot sf hs hc hst hm hw fmp u1 rnz yWw
  show SAhead F y S C mid ek
  dsimp only [t_47b4_c268] at hs
  iterate 14 step_spine
  simp only [List.set] at hst
  apply SAhead.mappingHash hs hc hst hm hw (readMapping _ _ _)
  intro nx hs hc hst hm hw seen2
  clear * - k hS hT slot sf hs hc hst hm hw fmp seen2 u1 rnz yWw
  show SAhead F y S C nx ek
  step_spine_all
  refine cpsPre_branch (R := SAhead F y S C) hs hc hst hm hw ?_ ?_
  swap
  · intro nx _ hs _ _ _ _
    exact SAhead.closed quiet_checked closed_checked hs (by decide +kernel)
  intro nx free hs hc hst hm hw
  clear * - k hS hT slot sf hs hc hst hm hw fmp seen2 free u1 rnz yWw
  have mintAt : MintAt F nx T := ⟨hc, by rw [hw]; exact toAddress_eq_zero_of_and free⟩
  rw [show Bytes.toU256 [2] = (2 : U256) from by decide] at seen2
  clear free
  obtain ⟨gM, hg, mintAt⟩ : ∃ gM, gM = nx ∧ MintAt F gM T := ⟨nx, rfl, mintAt⟩
  refine SAhead.rebaseFrom fun _ preYM => ?_
  have slotM : ∃ y y', MintSlotOf F gM T y y' ∧ StoreFree nd y ∧ y.start.state.world = W :=
    (hg ▸ slot _ preYM).elim fun y' h => ⟨y, y', h, sf, yWw⟩
  have start : MintPrefix F T gM nx := by rw [hg]; exact StorePath.refl _
  rw (occs := .pos [1]) [← hg]
  clear hg slot sf
  suffices walk : MintAhead F gM T gM S C nx ek from walk start
  dsimp only [t_47cf_c268] at hs
  iterate 26 step_spine
  simp only [List.set] at hst
  apply MintAhead.mappingHash hs hc hst hm hw (readMapping _ _ _)
  intro nx hs hc hst hm hw seen3
  clear * - k hS hT slotM hs hc hst hm hw fmp seen2 seen3 mintAt u1 rnz
  show MintAhead F gM T gM S C nx ek
  step_spine_all
  refine cpsPre_jump (show cert.prog[301]? = some t_4800_c301 from rfl) hs hc hst hm hw ?_
  intro nx hs hc hst hm hw
  dsimp only [t_4800_c301] at hs
  step_spine_all
  simp only [List.set] at hst
  intro path
  have bal : ∃ k : U256, k.toBytes ++ (3 : U256).toBytes ∈ hashed F ∧
      SStoreKey nx = keccakTwoWords k 3 := by
    refine ⟨_, seen3, ?_⟩
    simp only [SStoreKey, hst, List.headD_cons]
    rfl
  have hop : nx.start.context.code.getOp nx.start.pc = some (.next (.plain .sstore)) := hs.headOp_eq
  refine SAhead.store hs (fun _ _ _ => hS _ (Or.inr (Or.inl bal))) ?_
  intro nx hpn run hs
  have path' : MintPrefix F T gM nx := path.step hop rfl hpn (fun _ => .inl bal)
  suffices walk : MintAhead F gM T gM S C nx ek from walk path'
  have u2 : ∃ kb v, kb.toBytes ++ (3 : U256).toBytes ∈ hashed F ∧
      SlotUpd F W1 nx.start.state.world (keccakTwoWords kb 3) v := ⟨_, _, seen3, slotUpd_of_run hc hw hst run⟩
  obtain ⟨hst, hm', -, -, -, -, -⟩ := step_sstore_world hst run
  have hc : nx.start.context = F.start.context := (parentNext_context hpn).1.trans hc
  have hm : nx.start.state.memory.ByteEq _ := byteEq_of_eq hm' hm
  generalize hw : nx.start.state.world = W2 at u2 ⊢
  clear * - k hS hT slotM hs hc hst hm hw fmp seen2 mintAt u1 rnz u2
  show MintAhead F gM T gM S C nx ek
  iterate 9 step_spine
  apply MintAhead.mappingHash hs hc hst hm hw (readMapping _ _ _)
  intro nx hs hc hst hm hw _
  clear * - k hS hT slotM hs hc hst hm hw fmp seen2 mintAt u1 rnz u2
  show MintAhead F gM T gM S C nx ek
  step_spine_all
  refine cpsPre_enterCall (R := MintAhead F gM T gM S C) (fun _ _ _ h => h) (show cert.prog[168]? = some t_0c0e_c168 from rfl) hs hc hst hm hw ?_
  intro nx ek' hs hc hst hm hw cont
  dsimp only [t_0c0e_c168] at hs
  step_spine_all
  simp only [List.set] at hst
  intro pathO
  refine SAhead.rebaseFrom fun locM preMO => ?_
  obtain ⟨o, ho⟩ : ∃ o, o = nx := ⟨_, rfl⟩
  rw [← ho] at hs hst hc hm hw preMO pathO ⊢
  have oKey : SStoreKey o = keccakTwoWords T 2 := by
    simp only [SStoreKey, hst, List.headD_cons]
    rfl
  have oVal : (SStoreVal o).toNat % 2 ^ 160 = a6.toNat % 2 ^ 160 := by
    simp only [SStoreVal, hst, List.headD_cons, List.tail_cons]
    exact ownerWord_low _ _
  have oRun := hs
  refine SAhead.store hs (fun _ _ _ => hS _ (Or.inr (Or.inr (Or.inl
    ⟨gM, T, mintAt, locM, pathO, Or.inl ⟨seen2, oKey, oVal⟩⟩)))) ?_
  intro nx hpn run hs
  have oStore : IsSStoreNode o := by
    cases oRun with
    | cut hop last => rw [hpn] at last; cases last
    | next hop run next step _ =>
      exact (isSStore_of_runSpine_sstore hop run next step).1
  have throughOwner : MintPrefix F T gM nx := pathO.step oStore.1 rfl hpn (fun _ => .inr oKey)
  refine SAhead.rebaseFrom fun _ _ => ?_
  have oNext : o.parentNext = some nx := hpn
  obtain ⟨o', ho'⟩ : ∃ o', o' = nx := ⟨_, rfl⟩
  rw [← ho'] at oNext
  rw (occs := .pos [1]) [← ho']
  suffices walk : MintAhead F gM T o' S C nx ek' from walk throughOwner
  have u3 : ∃ v, SlotUpd F W2 nx.start.state.world (keccakTwoWords T 2) v ∧
      v.toNat % 2 ^ 160 = a6.toNat % 2 ^ 160 := ⟨_, slotUpd_of_run hc hw hst run, ownerWord_low _ _⟩
  obtain ⟨hst, hm', -, -, -, -, -⟩ := step_sstore_world hst run
  have hc : nx.start.context = F.start.context := (parentNext_context hpn).1.trans hc
  have hm : nx.start.state.memory.ByteEq _ := byteEq_of_eq hm' hm
  generalize hw : nx.start.state.world = W3 at u3 ⊢
  clear * - oKey oVal oStore oNext preMO locM k hS hT slotM hs hc hst hm hw fmp seen2 mintAt cont u1 rnz u2 u3
  show MintAhead F gM T o' S C nx ek'
  refine cpsPre_ret (R := MintAhead F gM T o' S C) hs hc hst hm hw ?_
  intro mid same hc hst hm hw
  have hs := cont mid same
  clear * - oKey oVal oStore oNext preMO locM k hS hT slotM hs hc hst hm hw fmp seen2 mintAt u1 rnz u2 u3
  show MintAhead F gM T o' S C mid ek
  dsimp only [t_4819_c301] at hs
  step_spine_all
  obtain ⟨M1, hm, f1⟩ := carryFmp hm (fmpOk_carry hm (by fmp_simp) fmp)
  clear fmp
  refine cpsPre_log (R := MintAhead F gM T o' S C) (topics := [_, _, _, _]) hs hc hst rfl hm hw ?_
  intro nx hs hc hst hm hw
  step_spine_all
  step_spine_input
  generalize CallContext.calldata _ = cdata at hst
  step_spine_all
  refine cpsPre_enterCall (R := MintAhead F gM T o' S C) (fun _ _ _ h => h) (show cert.prog[302]? = some t_44d0_c302 from rfl) hs hc hst hm hw ?_
  intro nx ek' hs hc hst hm hw cont
  intro pathD
  have decoder := hs
  refine decodeKeyCanonical f1 hs hc hst hm hw ?_
  intro mid K M2 same hc hst hm hw f2 _ _ keyCd canonical
  suffices walk : MintAhead F gM T o' S C mid ek from walk (MintPrefix.decode pathD decoder same)
  have hs := cont mid same
  clear * - oKey oVal oStore oNext preMO locM k hS hT slotM hs hc hst hm hw f2 seen2 mintAt u1 rnz u2 u3 keyCd canonical
  show MintAhead F gM T o' S C mid ek
  dsimp only [t_4848_c301] at hs
  iterate 6 step_spine
  intro pathH
  refine SAhead.rebaseFrom fun _ preOH => ?_
  have preMH : StaticPrefix gM nx :=
    preMO.trans ((StaticPrefix.step oNext (nodeSpawn_none_of_op oStore.1 (by
      intro m h; cases h))).trans preOH)
  obtain ⟨gH, hgH⟩ : ∃ gH, gH = nx := ⟨nx, rfl⟩
  rw (occs := .pos [1]) [← hgH]
  refine SAhead.hashAt hs hst hm ?_
  intro hashedH
  suffices walk : MintAhead F gM T gH S C nx ek from walk pathH
  rw [← hgH] at hashedH preMH preOH
  clear hgH
  refine cpsPre_keccak256 (R := MintAhead F gM T gH S C) hs hc hst hm hw ?_
  intro nx hs hc hst hm hw
  generalize hH : keccakBytes (M2.read K.toNat (Bytes.toU256 [160]).toNat).1 = H at hst
  clear * - oKey oVal oStore oNext preMO preOH canonical k hS hT slotM hs hc hst hm hw f2 seen2 mintAt locM preMH hashedH hH u1 rnz u2 u3 keyCd
  step_spine_all
  simp only [List.set] at hst
  rw [show ∀ A B H : U256, ((A.and (Bytes.toU256 [255, 255, 255, 0, 0, 0, 0])).or
      (H.and (Bytes.toU256 [255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
        255, 255, 255, 255, 255, 255, 255, 255, 255, 0, 0, 0, 0, 0, 0, 0]))).or
      (B.and (Bytes.toU256 [255, 255, 255, 0])) = infoWord A B H from fun _ _ _ => rfl] at hst
  have bitsI := infoWord_bits (a2 <<< (Bytes.toU256 [32]).toNat) (a1 <<< (Bytes.toU256 [8]).toNat) H
  have tickI := infoWord_ticks a1 a2 H
  generalize infoWord (a2 <<< (Bytes.toU256 [32]).toNat) (a1 <<< (Bytes.toU256 [8]).toNat) H = I at hst bitsI tickI
  have bitsK : I.toNat / 2 ^ 56 = (keccakBytes (keyCdBytes F.start.context.calldata a0)).toNat / 2 ^ 56 := by
    rw [bitsI.1, ← hH]
    rw [show (Bytes.toU256 [160]).toNat = 160 from rfl, keyCd.read_bytes]
  clear keyCd
  refine cpsPre_jump (show cert.prog[316]? = some t_488a_c316 from rfl) hs hc hst hm hw ?_
  intro nx hs hc hst hm hw
  dsimp only [t_488a_c316] at hs
  iterate 12 step_spine
  simp only [List.set] at hst
  apply MintAhead.mappingHash hs hc hst hm hw (readMapping _ _ _)
  intro nx hs hc hst hm hw seen9
  rw [show Bytes.toU256 [9] = (9 : U256) from by decide] at seen9
  clear * - oKey oVal oStore oNext preMO preOH canonical k hS hT slotM hs hc hst hm hw f2 seen2 seen9 mintAt locM preMH hashedH hH bitsI tickI u1 rnz u2 u3 bitsK
  show MintAhead F gM T gH S C nx ek
  step_spine_all
  refine cpsPre_jump (show cert.prog[319]? = some t_489e_c319 from rfl) hs hc hst hm hw ?_
  intro nx hs hc hst hm hw
  dsimp only [t_489e_c319] at hs
  step_spine_all
  simp only [List.set] at hst
  intro pathR
  refine SAhead.rebaseFrom fun locH preHR => ?_
  obtain ⟨r, hr⟩ : ∃ r, r = nx := ⟨_, rfl⟩
  rw [← hr] at hs hst hc hm hw preHR pathR ⊢
  have rKey : SStoreKey r = keccakTwoWords T 9 := by
    simp only [SStoreKey, hst, List.headD_cons]
    rfl
  have rVal : SStoreVal r = I := by simp only [SStoreVal, hst, List.tail_cons, List.headD_cons]
  have rRun := hs
  refine SAhead.store hs (fun _ _ _ => hS _ (Or.inr (Or.inr (Or.inl
    ⟨gM, T, mintAt, locM, pathR, Or.inr
      ⟨seen9, rKey, gH, _, locH.subset (spine_self_mem _), preHR.mem, hashedH,
        Memory.read_length _ _ _, ?_, ?_⟩⟩)))) ?_
  · rw [rVal, bitsI.1, ← hH]
    rfl
  · rw [rVal]
    exact bitsI.2
  intro nx hpn run hs
  have rStore : IsSStoreNode r := by
    cases rRun with
    | cut hop last => rw [hpn] at last; cases last
    | next hop run next step _ =>
      exact (isSStore_of_runSpine_sstore hop run next step).1
  refine SAhead.rebaseFrom fun _ _ => ?_
  obtain ⟨r', hr'⟩ : ∃ r', r' = nx := ⟨_, rfl⟩
  have rNext : r.parentNext = some r' := by rw [hr']; exact hpn
  have frontStores : ∀ z, StaticPrefix r' z → MintStoreNodes gM z T a6 I :=
    fun z pre => ⟨o, o', r, r', preMO, oStore, oKey, oVal, oNext, preOH.trans preHR,
      rStore, rKey, rVal, rNext, pre⟩
  have preMR' : StaticPrefix gM r' := (preMH.trans preHR).trans
    (StaticPrefix.step rNext (nodeSpawn_none_of_op rStore.1 (by intro m h; cases h)))
  rw (occs := .pos [1]) [← hr']
  have u4 : SlotUpd F W3 nx.start.state.world (keccakTwoWords T 9) I := slotUpd_of_run hc hw hst run
  obtain ⟨hst, hm', -, -, -, -, -⟩ := step_sstore_world hst run
  have hc : nx.start.context = F.start.context := (parentNext_context hpn).1.trans hc
  have hm : nx.start.state.memory.ByteEq _ := byteEq_of_eq hm' hm
  generalize hw : nx.start.state.world = W4 at u4 ⊢
  replace bitsI := bitsI.2
  clear * - frontStores canonical preMR' k hS hT slotM hs hc hst hm hw f2 seen2 mintAt locM bitsI tickI u1 rnz u2 u3 u4 seen9 bitsK
  show SAhead F r' S C nx ek
  iterate 17 step_spine
  apply SAhead.mappingHash hs hc hst hm hw (readMapping _ _ _)
  intro nx hs hc hst hm hw seen10
  rw [show Bytes.toU256 [10] = (10 : U256) from by decide] at seen10
  generalize hpid : (Bytes.toU256 [255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
    255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 0, 0, 0, 0, 0, 0, 0]).and
      ((Bytes.toU256 [255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
        255, 255, 255, 255, 255, 255, 255, 255, 255, 0, 0, 0, 0, 0, 0, 0]).and I) = pid at hst seen10
  clear * - frontStores canonical preMR' k hS hT slotM hs hc hst hm hw f2 seen2 mintAt locM bitsI seen10 hpid tickI u1 rnz u2 u3 u4 seen9 bitsK
  show SAhead F r' S C nx ek
  step_spine_all
  refine SAhead.enterCall (show cert.prog[322]? = some t_48fc_c322 from rfl) hs hc hst hm hw ?_
  intro nx ek' _ _ hs hc hst hm hw cont
  dsimp only [t_48fc_c322] at hs
  step_spine_all
  refine cpsPre_ret (R := SAhead F r' S C) hs hc hst hm hw ?_
  intro mid same hc hst hm hw
  have hs := cont mid same
  clear cont same
  show SAhead F r' S C mid ek
  dsimp only [t_4907_c319] at hs
  try simp only [List.set] at hst
  step_spine_all
  refine cpsPre_branch (R := SAhead F r' S C) hs hc hst hm hw ?_ ?_
  · intro nx nf hs hc hst hm hw
    dsimp only [t_4910_c319] at hs
    step_spine_all
    refine SAhead.enterCall (show cert.prog[294]? = some t_507e_c294 from rfl) hs hc hst hm hw ?_
    intro nx ek' _ _ hs hc hst hm hw cont
    refine check294 hs hc hst hm hw ?_
    intro mid same hc hst hm hw
    have hs := cont mid same
    obtain ⟨M3, hm, f3⟩ := carryFmp hm (fmpOk_carry hm (by fmp_simp) f2)
    exact SAhead.rebaseFrom fun _ pre => SAhead.drop
      (k _ gM _ _ _ _ _ mintAt seen2 hs hc hst hm hw f3 bitsI tickI.1 tickI.2 hT rfl slotM
        (recipient_nonzero rnz) (writesN u1 u2 u3 u4 seen9 hpid seen10 nf) bitsK canonical
        (frontStores _ pre) locM (preMR'.trans pre))
  intro nx nz hs hc hst hm hw
  have fileAt : FileAt F nx pid := by
    refine ⟨hc, seen10, ?_⟩
    rw [hw]
    refine spacing_zero ?_
    unfold U256.eqCheck at nz
    split at nz
    · assumption
    · exact absurd rfl nz
  have z4 : ((W4.state.get F.start.context.recipient).storage.get (keccakTwoWords pid 10 + 1)).toNat /
      2 ^ 184 % 2 ^ 24 = 0 := by
    have h := fileAt.2.2
    rw [hw] at h
    exact h
  clear nz
  refine SAhead.rebaseFrom fun _ preRF => ?_
  obtain ⟨gF, hgF, fileAt⟩ : ∃ gF, gF = nx ∧ FileAt F gF pid := ⟨nx, rfl, fileAt⟩
  rw (occs := .pos [1]) [← hgF]
  rw [← hgF] at preRF
  clear hgF
  dsimp only [t_492b_c319] at hs
  iterate 13 step_spine
  try simp only [List.set] at hst
  rw [hpid] at hm
  apply SAhead.mappingHash hs hc hst hm hw (readMapping _ _ _)
  intro nx hs hc hst hm hw _
  clear * - frontStores canonical preMR' k hS hT slotM hs hc hst hm hw f2 fileAt bitsI seen2 mintAt locM preRF tickI u1 rnz u2 u3 u4 z4 hpid seen10 seen9 bitsK
  show SAhead F gF S C nx ek
  step_spine_all
  try simp only [List.set] at hst
  refine SAhead.enterCall (show cert.prog[323]? = some t_4962_c323 from rfl) hs hc hst hm hw ?_
  intro nx ek' _ _ hs hc hst hm hw cont
  dsimp only [t_4962_c323] at hs
  step_spine_all
  refine cpsPre_jump (show cert.prog[327]? = some t_4636_c327 from rfl) hs hc hst hm hw ?_
  intro nx hs hc hst hm hw
  dsimp only [t_4636_c327] at hs
  repeat step_spine_input
  refine SAhead.enterCall (show cert.prog[155]? = some t_0295_c155 from rfl) hs hc hst hm hw ?_
  intro nx ek'' _ _ hs hc hst hm hw cont'
  refine check155 hs hc hst hm hw ?_
  intro mid same hc hst hm hw
  have hs := cont' mid same
  clear cont' same
  show SAhead F gF S C mid ek'
  dsimp only [t_464c_c327] at hs
  repeat step_spine_input
  try simp only [List.set] at hst
  refine FilingAhead.start (pid := pid) ⟨hc, seen10, ?_⟩ ?_
  · rw [hw]
    exact z4
  refine FilingAhead.store (j := 0) hs (by decide) ?_ ?_ ?_
  · simp only [SStoreKey, hst, List.headD_cons]
    rw [show Bytes.toU256 [10] = (10 : U256) from by decide, add_natZero]
  · rintro ⟨first, zero, loc, path⟩ key
    exact hS _ (Or.inr (Or.inr (Or.inr ⟨first, pid, 0, zero, loc, path, by decide, key⟩)))
  intro nx hpn run hs
  have u5 : ∃ v, SlotUpd F W4 nx.start.state.world (keccakTwoWords pid 10) v ∧
      v.toNat % 2 ^ 160 = (cdWord F.start.context.calldata a0).toNat % 2 ^ 160 :=
    ⟨_, slotUpd_of_run hc hw hst run, ownerWord_low _ _⟩
  obtain ⟨hst, hm', -, -, -, -, -⟩ := step_sstore_world hst run
  have hc : nx.start.context = F.start.context := (parentNext_context hpn).1.trans hc
  have hm : nx.start.state.memory.ByteEq _ := byteEq_of_eq hm' hm
  generalize hw : nx.start.state.world = W5 at u5 ⊢
  clear * - frontStores canonical preMR' k hS hT slotM hs hc hst hm hw f2 fileAt bitsI seen2 mintAt locM preRF cont tickI u1 rnz u2 u3 u4 z4 u5 hpid seen10 seen9 bitsK
  show FilingAhead F gF S C pid nx ek'
  refine cpsPre_enterCall (R := FilingAhead F gF S C pid) (fun _ _ _ h => h) (show cert.prog[330]? = some t_4680_c330 from rfl) hs hc hst hm hw ?_
  intro nx ek2 hs hc hst hm hw cont2
  dsimp only [t_4680_c330] at hs
  repeat step_spine_input
  refine cpsPre_enterCall (R := FilingAhead F gF S C pid) (fun _ _ _ h => h) (show cert.prog[155]? = some t_0295_c155 from rfl) hs hc hst hm hw ?_
  intro nx ekc hs hc hst hm hw contc
  refine check155 hs hc hst hm hw ?_
  intro mid same hc hst hm hw
  have hs := contc mid same
  clear contc same
  show FilingAhead F gF S C pid mid ek2
  dsimp only [t_4695_c330] at hs
  repeat step_spine_input
  try simp only [List.set] at hst
  refine FilingAhead.store (j := 1) hs (by decide) ?_ ?_ ?_
  · simp only [SStoreKey, hst, List.headD_cons]
    rw [show Bytes.toU256 [10] = (10 : U256) from by decide, show Bytes.toU256 [1] = Nat.toU256 1 from by decide]
  · rintro ⟨first, zero, loc, path⟩ key
    exact hS _ (Or.inr (Or.inr (Or.inr ⟨first, pid, 1, zero, loc, path, by decide, key⟩)))
  intro nx hpn run hs
  have u6 : ∃ v, SlotUpd F W5 nx.start.state.world (keccakTwoWords pid 10 + 1) v ∧
      v.toNat % 2 ^ 160 = (cdWord F.start.context.calldata (a0 + 32)).toNat % 2 ^ 160 :=
    ⟨_, slotUpd_of_run hc hw hst run, ownerWord_low _ _⟩
  obtain ⟨hst, hm', -, -, -, -, -⟩ := step_sstore_world hst run
  have hc : nx.start.context = F.start.context := (parentNext_context hpn).1.trans hc
  have hm : nx.start.state.memory.ByteEq _ := byteEq_of_eq hm' hm
  generalize hw : nx.start.state.world = W6 at u6 ⊢
  clear * - frontStores canonical preMR' k hS hT slotM hs hc hst hm hw f2 fileAt bitsI seen2 mintAt locM preRF cont cont2 tickI u1 rnz u2 u3 u4 z4 u5 u6 hpid seen10 seen9 bitsK
  show FilingAhead F gF S C pid nx ek2
  refine cpsPre_jump (show cert.prog[331]? = some t_46c9_c331 from rfl) hs hc hst hm hw ?_
  intro nx hs hc hst hm hw
  dsimp only [t_46c9_c331] at hs
  repeat step_spine_input
  refine cpsPre_enterCall (R := FilingAhead F gF S C pid) (fun _ _ _ h => h) (show cert.prog[248]? = some t_2896_c248 from rfl) hs hc hst hm hw ?_
  intro nx ekc hs hc hst hm hw contc
  refine check248 hs hc hst hm hw ?_
  intro mid same hc hst hm hw
  have hs := contc mid same
  clear contc same
  show FilingAhead F gF S C pid mid ek2
  dsimp only [t_46d7_c331] at hs
  repeat step_spine_input
  refine cpsPre_enterCall (R := FilingAhead F gF S C pid) (fun _ _ _ h => h) (show cert.prog[249]? = some t_2876_c249 from rfl) hs hc hst hm hw ?_
  intro nx ekc hs hc hst hm hw contc
  refine check249 hs hc hst hm hw ?_
  intro mid same hc hst hm hw
  have hs := contc mid same
  clear contc same
  show FilingAhead F gF S C pid mid ek2
  dsimp only [t_4720_c331] at hs
  repeat step_spine_input
  try simp only [List.set] at hst
  refine FilingAhead.store (j := 1) hs (by decide) ?_ ?_ ?_
  · simp only [SStoreKey, hst, List.headD_cons]
    rw [show Bytes.toU256 [10] = (10 : U256) from by decide, show Bytes.toU256 [1] = Nat.toU256 1 from by decide]
  · rintro ⟨first, zero, loc, path⟩ key
    exact hS _ (Or.inr (Or.inr (Or.inr ⟨first, pid, 1, zero, loc, path, by decide, key⟩)))
  intro nx hpn run hs
  have u7 : ∃ v, SlotUpd F W6 nx.start.state.world (keccakTwoWords pid 10 + 1) v ∧
      v = keyWord1 ((W6.state.get F.start.context.recipient).storage.get (keccakTwoWords pid 10 + 1))
        (cdWord F.start.context.calldata (a0 + 64)) (cdWord F.start.context.calldata (a0 + 96)) :=
    ⟨_, slotUpd_of_run hc hw hst run, rfl⟩
  obtain ⟨hst, hm', -, -, -, -, -⟩ := step_sstore_world hst run
  have hc : nx.start.context = F.start.context := (parentNext_context hpn).1.trans hc
  have hm : nx.start.state.memory.ByteEq _ := byteEq_of_eq hm' hm
  generalize hw : nx.start.state.world = W7 at u7 ⊢
  clear * - frontStores canonical preMR' k hS hT slotM hs hc hst hm hw f2 fileAt bitsI seen2 mintAt locM preRF cont cont2 tickI u1 rnz u2 u3 u4 z4 u5 u6 u7 hpid seen10 seen9 bitsK
  show FilingAhead F gF S C pid nx ek2
  repeat step_spine_input
  refine cpsPre_enterCall (R := FilingAhead F gF S C pid) (fun _ _ _ h => h) (show cert.prog[155]? = some t_0295_c155 from rfl) hs hc hst hm hw ?_
  intro nx ekc hs hc hst hm hw contc
  refine check155 hs hc hst hm hw ?_
  intro mid same hc hst hm hw
  have hs := contc mid same
  clear contc same
  show FilingAhead F gF S C pid mid ek2
  dsimp only [t_4756_c331] at hs
  repeat step_spine_input
  try simp only [List.set] at hst
  refine FilingAhead.store (j := 2) hs (by decide) ?_ ?_ ?_
  · simp only [SStoreKey, hst, List.headD_cons]
    rw [show Bytes.toU256 [10] = (10 : U256) from by decide, show Bytes.toU256 [2] = Nat.toU256 2 from by decide]
  · rintro ⟨first, zero, loc, path⟩ key
    exact hS _ (Or.inr (Or.inr (Or.inr ⟨first, pid, 2, zero, loc, path, by decide, key⟩)))
  intro nx hpn run hs _
  have u8 : ∃ v, SlotUpd F W7 nx.start.state.world (keccakTwoWords pid 10 + 2) v ∧
      v.toNat % 2 ^ 160 = (cdWord F.start.context.calldata (a0 + 128)).toNat % 2 ^ 160 :=
    ⟨_, slotUpd_of_run hc hw hst run, ownerWord_low _ _⟩
  obtain ⟨hst, hm', -, -, -, -, -⟩ := step_sstore_world hst run
  have hc : nx.start.context = F.start.context := (parentNext_context hpn).1.trans hc
  have hm : nx.start.state.memory.ByteEq _ := byteEq_of_eq hm' hm
  generalize hw : nx.start.state.world = W8 at u8 ⊢
  clear * - frontStores canonical preMR' k hS hT slotM hs hc hst hm hw f2 fileAt bitsI seen2 mintAt locM preRF cont cont2 tickI u1 rnz u2 u3 u4 z4 u5 u6 u7 u8 hpid seen10 seen9 bitsK
  show SAhead F gF S C nx ek2
  refine cpsPre_ret (R := SAhead F gF S C) hs hc hst hm hw ?_
  intro mid same hc hst hm hw
  have hs := cont2 mid same
  clear cont2 same
  show SAhead F gF S C mid ek'
  dsimp only [t_02b5_c327] at hs
  step_spine_all
  refine cpsPre_ret (R := SAhead F gF S C) hs hc hst hm hw ?_
  intro mid same hc hst hm hw
  have hs := cont mid same
  clear cont same
  show SAhead F gF S C mid ek
  dsimp only [t_4967_c319] at hs
  step_spine_all
  refine SAhead.enterCall (show cert.prog[324]? = some t_4910_c324 from rfl) hs hc hst hm hw ?_
  intro nx ek' _ _ hs hc hst hm hw cont
  dsimp only [t_4910_c324] at hs
  step_spine_all
  refine cpsPre_jump (show cert.prog[294]? = some t_507e_c294 from rfl) hs hc hst hm hw ?_
  intro nx hs hc hst hm hw
  refine check294 hs hc hst hm hw ?_
  intro mid same hc hst hm hw
  have hs := cont mid same
  obtain ⟨M3, hm, f3⟩ := carryFmp hm (fmpOk_carry hm (by fmp_simp) f2)
  exact SAhead.rebaseFrom fun _ pre => SAhead.drop
    (k _ gM _ _ _ _ _ mintAt seen2 hs hc hst hm hw f3 bitsI tickI.1 tickI.2 hT rfl slotM
      (recipient_nonzero rnz) (writesF u1 u2 u3 u4 seen9 hpid seen10 z4 u5 u6 u7 u8)
      bitsK canonical (frontStores _ (preRF.trans pre)) locM (preMR'.trans (preRF.trans pre)))

/-- The mint front and its slot-update equations. -/
theorem mintFrontAtOfV
    {ek : Option Frame.Run.Node} {M : Memory} {W : World} {a0 a1 a2 a3 a4 a5 a6 a7 a8 ret : U256}
    {rest : List U256} (hS : ∀ x, MintStoreOf F a6 x → S x)
    (hs : SFunc.RunPrefix cert nd t_478a_c268 ek) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (fmp : FmpOk M)
    (k : ∀ nx g (T L I : U256) (M' : Memory) (W' : World), MintAt F g T →
      T.toBytes ++ (2 : U256).toBytes ∈ hashed F → SFunc.RunPrefix cert nx t_4917_c319 ek →
      nx.start.context = F.start.context →
      nx.start.state.stack = L :: Bytes.toU256 [73, 31] :: I :: a0 :: T :: a7 :: a8 :: Bytes.toU256 [73, 37] ::
        a4 :: a5 :: Bytes.toU256 [2, 181] :: ret :: rest →
      nx.start.state.memory.ByteEq M' → nx.start.state.world = W' → FmpOk M' → I.toNat % 2 ^ 8 = 0 →
      (I >>> (Bytes.toU256 [8]).toNat).toNat % 2 ^ 24 = a1.toNat % 2 ^ 24 →
      (I >>> (Bytes.toU256 [32]).toNat).toNat % 2 ^ 24 = a2.toNat % 2 ^ 24 →
      (W.state.get F.start.context.recipient).storage.get (Bytes.toU256 [8]) = T → L = a3 →
      (∃ y y', MintSlotOf F g T y y' ∧ StoreFree nd y ∧ y.start.state.world = W) → a6.toNat % 2 ^ 160 ≠ 0 →
      MintWrites F a0 a6 T I W W' →
      I.toNat / 2 ^ 56 = (keccakBytes (keyCdBytes F.start.context.calldata a0)).toNat / 2 ^ 56 →
      SAhead F g S C nx ek) : Ahead F S C nd ek :=
  mintFrontAtOfStores hS hs hc hst hm hw fmp
    fun nx g T L I M' W' mintAt seen2 hs hc hst hm hw f low t8 t32 h8 hL slot nz writes key _ _ =>
      k nx g T L I M' W' mintAt seen2 hs hc hst hm hw f low t8 t32 h8 hL slot nz writes key

/-- **The mint's front, the owner word carrying the owner** `a6`, with its token number's store:
as `mintFrontAtOfN`, the continuation also handed the store `y` of `nextTokenId` and the node `y'`
after it (`MintSlotOf`), with no store from the handler's entry `nd` to `y` (`StoreFree`). -/
theorem mintFrontAtOfY
    {ek : Option Frame.Run.Node} {M : Memory} {W : World} {a0 a1 a2 a3 a4 a5 a6 a7 a8 ret : U256}
    {rest : List U256} (hS : ∀ x, MintStoreOf F a6 x → S x)
    (hs : SFunc.RunPrefix cert nd t_478a_c268 ek) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (fmp : FmpOk M)
    (k : ∀ nx g (T L I : U256) (M' : Memory) (W' : World), MintAt F g T →
      T.toBytes ++ (2 : U256).toBytes ∈ hashed F → SFunc.RunPrefix cert nx t_4917_c319 ek →
      nx.start.context = F.start.context →
      nx.start.state.stack = L :: Bytes.toU256 [73, 31] :: I :: a0 :: T :: a7 :: a8 :: Bytes.toU256 [73, 37] ::
        a4 :: a5 :: Bytes.toU256 [2, 181] :: ret :: rest →
      nx.start.state.memory.ByteEq M' → nx.start.state.world = W' → FmpOk M' → I.toNat % 2 ^ 8 = 0 →
      (I >>> (Bytes.toU256 [8]).toNat).toNat % 2 ^ 24 = a1.toNat % 2 ^ 24 →
      (I >>> (Bytes.toU256 [32]).toNat).toNat % 2 ^ 24 = a2.toNat % 2 ^ 24 →
      (W.state.get F.start.context.recipient).storage.get (Bytes.toU256 [8]) = T → L = a3 →
      (∃ y y', MintSlotOf F g T y y' ∧ StoreFree nd y) → SAhead F g S C nx ek) : Ahead F S C nd ek :=
  mintFrontAtOfV hS hs hc hst hm hw fmp
    fun nx g T L I M' W' mintAt seen2 hs hc hst hm hw f low t8 t32 h8 hL slot _ _ _ =>
      k nx g T L I M' W' mintAt seen2 hs hc hst hm hw f low t8 t32 h8 hL
        (slot.elim fun y h => h.elim fun y' h => ⟨y, y', h.1, h.2.1⟩)

/-- **The mint's front, the owner word carrying the owner** `a6`, with its token number's slot:
as `mintFrontAtOf`, the continuation also handed `MintSlotAt F g T` (the first store of the mint,
`nextTokenId` from `T` to `T + 1`, only static calls from it to the check's node `g`). -/
theorem mintFrontAtOfN
    {ek : Option Frame.Run.Node} {M : Memory} {W : World} {a0 a1 a2 a3 a4 a5 a6 a7 a8 ret : U256}
    {rest : List U256} (hS : ∀ x, MintStoreOf F a6 x → S x)
    (hs : SFunc.RunPrefix cert nd t_478a_c268 ek) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (fmp : FmpOk M)
    (k : ∀ nx g (T L I : U256) (M' : Memory) (W' : World), MintAt F g T →
      T.toBytes ++ (2 : U256).toBytes ∈ hashed F → SFunc.RunPrefix cert nx t_4917_c319 ek →
      nx.start.context = F.start.context →
      nx.start.state.stack = L :: Bytes.toU256 [73, 31] :: I :: a0 :: T :: a7 :: a8 :: Bytes.toU256 [73, 37] ::
        a4 :: a5 :: Bytes.toU256 [2, 181] :: ret :: rest →
      nx.start.state.memory.ByteEq M' → nx.start.state.world = W' → FmpOk M' → I.toNat % 2 ^ 8 = 0 →
      (I >>> (Bytes.toU256 [8]).toNat).toNat % 2 ^ 24 = a1.toNat % 2 ^ 24 →
      (I >>> (Bytes.toU256 [32]).toNat).toNat % 2 ^ 24 = a2.toNat % 2 ^ 24 →
      (W.state.get F.start.context.recipient).storage.get (Bytes.toU256 [8]) = T → L = a3 →
      MintSlotAt F g T → SAhead F g S C nx ek) : Ahead F S C nd ek :=
  mintFrontAtOfY hS hs hc hst hm hw fmp
    fun nx g T L I M' W' mintAt seen2 hs hc hst hm hw f low t8 t32 h8 hL slot =>
      k nx g T L I M' W' mintAt seen2 hs hc hst hm hw f low t8 t32 h8 hL
        (slot.elim fun _ h => h.elim fun _ h => h.1.slotAt)

/-- **The mint's front, the owner word carrying the owner** `a6` (the handler's seventh argument,
the recipient map's output): every store is a `MintStoreOf F a6`. -/
theorem mintFrontAtOf
    {ek : Option Frame.Run.Node} {M : Memory} {W : World} {a0 a1 a2 a3 a4 a5 a6 a7 a8 ret : U256}
    {rest : List U256} (hS : ∀ x, MintStoreOf F a6 x → S x)
    (hs : SFunc.RunPrefix cert nd t_478a_c268 ek) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (fmp : FmpOk M)
    (k : ∀ nx g (T L I : U256) (M' : Memory) (W' : World), MintAt F g T →
      T.toBytes ++ (2 : U256).toBytes ∈ hashed F → SFunc.RunPrefix cert nx t_4917_c319 ek →
      nx.start.context = F.start.context →
      nx.start.state.stack = L :: Bytes.toU256 [73, 31] :: I :: a0 :: T :: a7 :: a8 :: Bytes.toU256 [73, 37] ::
        a4 :: a5 :: Bytes.toU256 [2, 181] :: ret :: rest →
      nx.start.state.memory.ByteEq M' → nx.start.state.world = W' → FmpOk M' → I.toNat % 2 ^ 8 = 0 →
      (I >>> (Bytes.toU256 [8]).toNat).toNat % 2 ^ 24 = a1.toNat % 2 ^ 24 →
      (I >>> (Bytes.toU256 [32]).toNat).toNat % 2 ^ 24 = a2.toNat % 2 ^ 24 →
      (W.state.get F.start.context.recipient).storage.get (Bytes.toU256 [8]) = T → L = a3 →
      SAhead F g S C nx ek) : Ahead F S C nd ek :=
  mintFrontAtOfN hS hs hc hst hm hw fmp
    fun nx g T L I M' W' mintAt seen2 hs hc hst hm hw f low t8 t32 h8 hL _ =>
      k nx g T L I M' W' mintAt seen2 hs hc hst hm hw f low t8 t32 h8 hL

/-- **The mint's front, for the stores of any owner** (`mintFrontAtOf`, the owner forgotten). -/
theorem mintFrontAt (hS : ∀ x, MintStore F x → S x)
    {ek : Option Frame.Run.Node} {M : Memory} {W : World} {a0 a1 a2 a3 a4 a5 a6 a7 a8 ret : U256}
    {rest : List U256}
    (hs : SFunc.RunPrefix cert nd t_478a_c268 ek) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (fmp : FmpOk M)
    (k : ∀ nx g (T L I : U256) (M' : Memory) (W' : World), MintAt F g T →
      T.toBytes ++ (2 : U256).toBytes ∈ hashed F → SFunc.RunPrefix cert nx t_4917_c319 ek →
      nx.start.context = F.start.context →
      nx.start.state.stack = L :: Bytes.toU256 [73, 31] :: I :: a0 :: T :: a7 :: a8 :: Bytes.toU256 [73, 37] ::
        a4 :: a5 :: Bytes.toU256 [2, 181] :: ret :: rest →
      nx.start.state.memory.ByteEq M' → nx.start.state.world = W' → FmpOk M' → I.toNat % 2 ^ 8 = 0 →
      (W.state.get F.start.context.recipient).storage.get (Bytes.toU256 [8]) = T → L = a3 →
      SAhead F g S C nx ek) : Ahead F S C nd ek :=
  mintFrontAtOf (fun x h => hS x h.weak) hs hc hst hm hw fmp
    fun nx g T L I M' W' mintAt seen2 hs hc hst hm hw f low _ _ h8 hL =>
      k nx g T L I M' W' mintAt seen2 hs hc hst hm hw f low h8 hL

/-- **The mint's front** (`mintFrontAt` without the token id's slot and the liquidity). -/
theorem mintFront (hS : ∀ x, MintStore F x → S x)
    {ek : Option Frame.Run.Node} {M : Memory} {W : World} {a0 a1 a2 a3 a4 a5 a6 a7 a8 ret : U256}
    {rest : List U256}
    (hs : SFunc.RunPrefix cert nd t_478a_c268 ek) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (fmp : FmpOk M)
    (k : ∀ nx g (T L I : U256) (M' : Memory) (W' : World), MintAt F g T →
      T.toBytes ++ (2 : U256).toBytes ∈ hashed F → SFunc.RunPrefix cert nx t_4917_c319 ek →
      nx.start.context = F.start.context →
      nx.start.state.stack = L :: Bytes.toU256 [73, 31] :: I :: a0 :: T :: a7 :: a8 :: Bytes.toU256 [73, 37] ::
        a4 :: a5 :: Bytes.toU256 [2, 181] :: ret :: rest →
      nx.start.state.memory.ByteEq M' → nx.start.state.world = W' → FmpOk M' → I.toNat % 2 ^ 8 = 0 →
      SAhead F g S C nx ek) : Ahead F S C nd ek :=
  mintFrontAt hS hs hc hst hm hw fmp fun nx g T L I M' W' mintAt seen2 hs hc hst hm hw f low _ _ =>
    k nx g T L I M' W' mintAt seen2 hs hc hst hm hw f low

end Blanc.Lift.UniswapV4.PositionManager.HandlerMint
