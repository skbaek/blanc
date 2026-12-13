import Blanc.Composition.Lift.UniswapV4.PositionManager.TransferLockCheck

/-!
# A transfer stores only a nonzero owner

Goal `blanc-uniswap-line-v1`, brief `v4-mac-wt-20261212`. The position manager's three transfer
entries (solmate `transferFrom`, as inlined into `transferFrom` and the two `safeTransferFrom`)
revert unless `to` is not the zero address (`require 233`, `INVALID_RECIPIENT`) before they write
`_ownerOf[id] = to`. `TransferStore` (`TransferKit`) records only that the owner word (base `2`)
is written. This module walks the transfer code again, over the same certificate and with
`TransferKit`'s and `TransferLockCheck`'s steps, carrying the stored value: every store meets
`TransferStoreNZ`, which is `TransferStore` with the owner store's value nonzero.

The walk below is `TransferKit`'s, in namespace `Owner`, with these changes only: the goal is
`Owner.Goal` (obligation `TransferStoreNZ`); helpers that are not store-aware are the generic
`…At` steps; the recipient check's flag is carried from the guard to the owner store.
-/

namespace Blanc.Lift.UniswapV4.PositionManager.TransferWalk

open Jaune Blanc.Lift Blanc.Chain

/-- **What a store of a transfer writes, owner value named**: `TransferStore`, with the store to
the owner word (base `2`) of a word whose address bits are not all zero, after the check that the
`from` argument is the owner as read (solmate's `WRONG_FROM`). -/
def TransferStoreNZ (F x : Frame.Run.Node) : Prop :=
  (∃ k : U256, k.toBytes ++ (3 : U256).toBytes ∈ hashes F ∧ SStoreKey x = keccakTwoWords k 3) ∨
    ∃ g token base, g ∈ Frame.Run.spine F.run ∧ x ∈ Frame.Run.spine g.run ∧
      TransferAllowed F.start.context g.start.state.world token ∧
      token = Bytes.toU256 (F.start.context.calldata.sliceD 68 32 0) ∧
      token.toBytes ++ base.toBytes ∈ hashes F ∧ SStoreKey x = keccakTwoWords token base ∧
      (base = 2 ∧ (SStoreVal x).toAddress ≠ 0 ∧
        (argWord F.start.context 4).toAddress =
          ApprovalWalk.loadedOwner F.start.context g.start.state.world token ∨ base = 4 ∨
        base = 7 ∧ ((x.start.state.world.state.get F.start.context.recipient).storage.get
          (keccakTwoWords token 9)).toNat % 2 ^ 8 = 0 ∨
        base = 9 ∧ SStoreVal x = ((x.start.state.world.state.get F.start.context.recipient).storage.get
          (SStoreKey x)).and highBytes)

/-- `TransferStoreNZ` refines `TransferStore`. -/
theorem TransferStoreNZ.toStore {F x : Frame.Run.Node} (h : TransferStoreNZ F x) : TransferStore F x := by
  rcases h with bal | ⟨g, token, base, gF, inG, allowed, tokArg, seen, key, which⟩
  · exact Or.inl bal
  · refine Or.inr ⟨g, token, base, gF, inG, allowed, tokArg, seen, key, ?_⟩
    rcases which with h | h | h | h
    · exact Or.inl h.1
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))

namespace Owner

open ApprovalWalk (loadedOwner ApproveAllowed)

/-- The goal of the owner-valued transfer walk. -/
abbrev Goal (F g x : Frame.Run.Node) : Frame.Run.Node → Option Frame.Run.Node → Prop :=
  AtNode F g x (TransferStoreNZ F) TransferCall

/-- A store to the word of `token` under `base` after the check at `g`. -/
theorem tokenStore {F g y : Frame.Run.Node} {token base : U256}
    (gF : g ∈ Frame.Run.spine F.run)
    (tokArg : token = Bytes.toU256 (F.start.context.calldata.sliceD 68 32 0))
    (allowed : TransferAllowed F.start.context g.start.state.world token)
    (seen : token.toBytes ++ base.toBytes ∈ hashes F) (key : SStoreKey y = keccakTwoWords token base)
    (which : base = 2 ∧ (SStoreVal y).toAddress ≠ 0 ∧
      (argWord F.start.context 4).toAddress = loadedOwner F.start.context g.start.state.world token ∨ base = 4 ∨
      base = 7 ∧ ((y.start.state.world.state.get F.start.context.recipient).storage.get
        (keccakTwoWords token 9)).toNat % 2 ^ 8 = 0 ∨
      base = 9 ∧ SStoreVal y =
      ((y.start.state.world.state.get F.start.context.recipient).storage.get (SStoreKey y)).and highBytes)
    (inG : y ∈ Frame.Run.spine g.run) : TransferStoreNZ F y :=
  Or.inr ⟨g, token, base, gF, inG, allowed, tokArg, seen, key, which⟩

/-- The owner word a transfer writes: the old word's high bytes or the masked recipient. Its
address bits are the recipient's, so they are not all zero when the masked recipient is not. -/
theorem ownerVal_addr_ne_zero {v old r : U256}
    (eq : v = (old.and (Bytes.toU256 [255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])).or
      ((Bytes.toU256 [1] <<< (Bytes.toU256 [160]).toNat - Bytes.toU256 [1]).and r))
    (nz : (Bytes.toU256 [1] <<< (Bytes.toU256 [160]).toNat - Bytes.toU256 [1]).and r ≠ 0) :
    v.toAddress ≠ 0 := by
  subst eq
  intro zero
  apply nz
  have masked := congrArg U256.toNat (maskRight ((old.and (Bytes.toU256 [255, 255, 255, 255, 255, 255,
    255, 255, 255, 255, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])).or
    ((Bytes.toU256 [1] <<< (Bytes.toU256 [160]).toNat - Bytes.toU256 [1]).and r)))
  rw [zero, U256.toNat_and, U256.toNat_or, U256.toNat_and, U256.toNat_and, Nat.and_or_distrib_right] at masked
  have low := (Nat.or_eq_zero_iff.mp (masked.trans rfl)).2
  rw [Nat.and_comm, ← Nat.and_assoc, Nat.and_self] at low
  apply U256.toNat_inj
  rw [U256.toNat_and]
  exact low

/-- The recipient check (`require 233`) passes only for a recipient whose address bits are not
all zero. -/
theorem toNonzero {r : U256}
    (h : ((r.and (Bytes.toU256 [1] <<< (Bytes.toU256 [160]).toNat - Bytes.toU256 [1])).eqCheck 0).eqCheck 0 ≠ 0) :
    (Bytes.toU256 [1] <<< (Bytes.toU256 [160]).toNat - Bytes.toU256 [1]).and r ≠ 0 := by
  have h1 := U256.eqCheck_eq_zero_iff.mp (U256.eqCheck_ne_zero_iff.mp h)
  exact fun e => h1 ((WordBits.U256.and_comm _ _).trans e)

theorem replySized {F g x nd : Frame.Run.Node} {f : SFunc} {endN : Option Frame.Run.Node}
    {ctx : CallContext} {mem : Memory} {W : World} {a b ret : U256} {rest : List U256}
    (hs : SFunc.RunPrefix cert nd (.callNext 143 f) endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = Bytes.toU256 [0x2f, 0x70] :: a :: b :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = W)
    (k : ∀ mid m' v, SFunc.RunPrefix cert mid f endN → mid.start.context = ctx →
      mid.start.state.stack = v :: rest → mid.start.state.memory.ByteEq m' →
      mid.start.state.world = W → Goal F g x mid endN) : Goal F g x nd endN := by
  apply AtNode.enterCall (show cert.prog[143]? = some t_2f70_c143 from rfl) hs hc hst hm hw
  intro nx ek hs hc hst hm hw tail
  dsimp only [t_2f70_c143] at hs
  repeat step_spine_input
  apply bumpPointerAt hs hc hst hm hw
  intro nx m' hs hc hst hm hw
  dsimp only [t_2f7a_c143] at hs
  repeat step_spine_input
  refine cpsPre_jump (show cert.prog[142]? = some t_2f8d_c142 from rfl) hs hc hst hm hw ?_
  intro nx hs hc hst hm hw
  dsimp only [t_2f8d_c142] at hs
  repeat step_spine_input
  apply cpsPre_branch hs hc hst hm hw
  · intro nx _ hs hc hst hm hw
    dsimp only [t_2f99_c142] at hs
    repeat step_spine_input
    apply cpsPre_ret hs hc hst hm hw
    intro mid he hc hst hm hw
    exact k mid _ _ (tail mid he) hc hst hm hw
  · intro nx _ hs _ _ _ _
    exact haltsAt hs (by decide +kernel) (by decide +kernel)



theorem readAddressAt {S : Frame.Run.Node → Prop} {F g x nd : Frame.Run.Node} {f : SFunc} {endN : Option Frame.Run.Node}
    {ctx : CallContext} {mem : Memory} {W : World} {key ret : U256} {rest : List U256}
    (hs : SFunc.RunPrefix cert nd (.callNext 122 f) endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = Bytes.toU256 [0x0b, 0x3b] :: key :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = W)
    (k : ∀ mid, SFunc.RunPrefix cert mid f endN → mid.start.context = ctx →
      mid.start.state.stack =
        ((W.state.get ctx.recipient).storage.get key).toAddress.toU256 :: rest →
      mid.start.state.memory.ByteEq mem → mid.start.state.world = W → AtNode F g x S TransferCall mid endN) :
    AtNode F g x S TransferCall nd endN := by
  apply AtNode.enterCall (show cert.prog[122]? = some t_0b3b_c122 from rfl) hs hc hst hm hw
  intro nx ek hs hc hst hm hw tail
  dsimp only [t_0b3b_c122] at hs
  repeat step_spine_input
  rw [ApprovalWalk.stackAddressMask] at hst
  apply cpsPre_ret hs hc hst hm hw
  intro mid he hc hst hm hw
  exact k mid (tail mid he) hc hst hm hw

/-- **The lock check** (`0x2f9c`): a static `exttload` of the manager's lock word; it returns a
flag, or reverts. -/
theorem lockCheck {F g x nd : Frame.Run.Node} {f : SFunc} {endN : Option Frame.Run.Node}
    {ctx : CallContext} {mem : Memory} {W : World} {target ret : U256} {rest : List U256}
    (rules : ctx.block.rules.stateGas = none)
    (hs : SFunc.RunPrefix cert nd (.callNext 163 f) endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = Bytes.toU256 [0x2f, 0x9c] :: target :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = W)
    (k : ∀ mid v, SFunc.RunPrefix cert mid f endN → mid.start.context = ctx →
      mid.start.state.stack = v :: rest → Goal F g x mid endN) : Goal F g x nd endN := by
  apply AtNode.enterCall (show cert.prog[163]? = some t_2f9c_c163 from rfl) hs hc hst hm hw
  intro nx ek hs hc hst hm hw tail
  dsimp only [t_2f9c_c163] at hs
  repeat step_spine_input
  apply cpsPre_gas hs hc hst hm hw
  intro nx v hs hc hst hm hw
  apply AtNode.staticcall hs hc rules hst hm
  · intro s _ static _ data
    refine ⟨?_, Or.inl static⟩
    rw [data, selector_of_read _ _ (by decide), read4_write_past _ _ _ _ (by decide) (by decide),
      read4_write_self]
    decide +kernel
  · intro nx flag hs hc hst
    obtain ⟨_, hm⟩ : ∃ m, nx.start.state.memory.ByteEq m := ⟨_, Memory.ByteEq.refl _⟩
    obtain ⟨_, hw⟩ : ∃ w, nx.start.state.world = w := ⟨_, rfl⟩
    repeat step_spine_input
    apply cpsPre_branch hs hc hst hm hw
    · intro nx _ hs hc hst hm hw
      dsimp only [t_3004_c163] at hs
      repeat step_spine_input
      apply cpsPre_branch hs hc hst hm hw
      · intro nx _ hs hc hst _ _
        exact lockReturnAt hs hc hst (fun mid v hs hc hst _ => k mid v hs hc hst) tail
      · intro nx _ hs hc hst hm hw
        dsimp only [t_3010_c163] at hs
        repeat step_spine_input
        apply cpsPre_returndatasize hs hc hst hm hw
        intro nx v hs hc hst hm hw
        repeat step_spine_input
        apply cpsPre_branch hs hc hst hm hw
        · intro nx _ hs hc hst hm hw
          dsimp only [t_3020_c163] at hs
          repeat step_spine_input
          apply bumpPointerAt hs hc hst hm hw
          intro nx _ hs hc hst hm hw
          dsimp only [t_2f7a_c163] at hs
          repeat step_spine_input
          apply replyWordAt hs hc hst hm hw
          intro nx hs hc hst hm hw
          dsimp only [t_3029_c163] at hs
          repeat step_spine_input
          refine cpsPre_jump (show cert.prog[30]? = some t_300a_c30 from rfl) hs hc hst hm hw ?_
          intro nx hs hc hst _ _
          exact lockReturnAt hs hc hst (fun mid v hs hc hst _ => k mid v hs hc hst) tail
        · intro nx _ hs hc hst hm hw
          dsimp only [t_2f86_c163] at hs
          repeat step_spine_input
          apply cpsPre_returndatasize hs hc hst hm hw
          intro nx _ hs hc hst hm hw
          repeat step_spine_input
          apply replySized hs hc hst hm hw
          intro nx _ _ hs hc hst hm hw
          dsimp only [t_3029_c163] at hs
          repeat step_spine_input
          refine cpsPre_jump (show cert.prog[30]? = some t_300a_c30 from rfl) hs hc hst hm hw ?_
          intro nx hs hc hst _ _
          exact lockReturnAt hs hc hst (fun mid v hs hc hst _ => k mid v hs hc hst) tail
    · intro nx _ hs _ _ _ _
      exact haltsAt hs (by decide +kernel) (by decide +kernel)



/-- **A `require`** helper (`JUMPDEST ISZERO PUSH BRANCH`): it returns when its condition is not
zero, and otherwise runs a calm revert. -/
theorem require {F g x nd : Frame.Run.Node} {f rv : SFunc} {endN : Option Frame.Run.Node}
    {ctx : CallContext} {mem : Memory} {W : World} {i : Nat} {bs : Bytes} {hb : bs.length ≤ 32}
    {dest cond ret : U256} {rest : List U256}
    (found : cert.prog[i]? = some (.dest (.next (.plain .iszero) (.next (.push bs hb) (.branch .ret rv)))))
    (close : ∀ nd' e, SFunc.RunPrefix cert nd' rv e → Goal F g x nd' e)
    (hs : SFunc.RunPrefix cert nd (.callNext i f) endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = dest :: cond :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = W)
    (k : cond ≠ 0 → ∀ mid, SFunc.RunPrefix cert mid f endN → mid.start.context = ctx →
      mid.start.state.stack = rest → mid.start.state.memory.ByteEq mem →
      mid.start.state.world = W → Goal F g x mid endN) : Goal F g x nd endN := by
  apply AtNode.enterCall found hs hc hst hm hw
  intro nx ek hs hc hst hm hw tail
  repeat step_spine_input
  apply cpsPre_branch hs hc hst hm hw
  · intro nx zero hs hc hst hm hw
    apply cpsPre_ret hs hc hst hm hw
    intro mid he hc hst hm hw
    exact k (U256.eqCheck_eq_zero_iff.mp zero) mid (tail mid he) hc hst hm hw
  · intro nx _ hs _ _ _ _
    exact close _ _ hs



/-- The end of `_unsubscribe` (`0x31d2`): the `Unsubscription` log, and the return. -/
theorem unsubscribedAt {S : Frame.Run.Node → Prop} {F g x nd : Frame.Run.Node} {f : SFunc} {ek : Option Frame.Run.Node}
    {mem : Memory} {W : World} {sub tok ret : U256} {rest : List U256}
    (hs : SFunc.RunPrefix cert nd t_31d2_c31 ek) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = sub :: tok :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = W)
    (k : ∀ mid, SFunc.RunPrefix cert mid f none → mid.start.context = F.start.context →
      mid.start.state.stack = rest → AtNode F g x S TransferCall mid none)
    (tail : ∀ mid, ek = some mid → SFunc.RunPrefix cert mid f none) : AtNode F g x S TransferCall nd ek := by
  dsimp only [t_31d2_c31] at hs
  repeat xfer_step
  apply cpsPre_log (topics := [_, _, _]) hs hc hst rfl hm hw
  intro nx hs hc hst hm hw
  apply cpsPre_ret hs hc hst hm hw
  intro mid he hc hst _ _
  exact k mid (tail mid he) hc hst


/-- After the notification (`0x326f`): drop the flag and finish `_unsubscribe`. -/
theorem afterNotifyAt {S : Frame.Run.Node → Prop} {F g x nd : Frame.Run.Node} {f : SFunc} {ek : Option Frame.Run.Node}
    {mem : Memory} {W : World} {v sub tok ret : U256} {rest : List U256}
    (hs : SFunc.RunPrefix cert nd t_326f_c32 ek) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = v :: sub :: tok :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = W)
    (k : ∀ mid, SFunc.RunPrefix cert mid f none → mid.start.context = F.start.context →
      mid.start.state.stack = rest → AtNode F g x S TransferCall mid none)
    (tail : ∀ mid, ek = some mid → SFunc.RunPrefix cert mid f none) : AtNode F g x S TransferCall nd ek := by
  dsimp only [t_326f_c32] at hs
  repeat xfer_step
  refine cpsPre_jump (show cert.prog[31]? = some t_31d2_c31 from rfl) hs hc hst hm hw ?_
  intro nx hs hc hst hm hw
  exact unsubscribedAt hs hc hst hm hw k tail

/-- **`_unsubscribe`** (`0x315e`) of `tok`: it stores the record word (only its low byte changes)
and the subscriber word after the check, then may call the subscriber's `notifyUnsubscribe`;
nothing after that call stores. -/
theorem unsubscribe {F g x nd : Frame.Run.Node} {f : SFunc} {mem : Memory} {W : World}
    {tok ret : U256} {rest : List U256}
    (rules : F.start.context.block.rules.stateGas = none)
    (hs : SFunc.RunPrefix cert nd (.callNext 189 f) none) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = Bytes.toU256 [0x31, 0x5e] :: tok :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = W)
    (gF : g ∈ Frame.Run.spine F.run)
    (tokArg : tok = Bytes.toU256 (F.start.context.calldata.sliceD 68 32 0))
    (allowed : TransferAllowed F.start.context g.start.state.world tok)
    (free : ∀ mid, SFunc.RunPrefix cert mid f none → SpineSStoreP mid (fun _ => False))
    (k : ∀ mid, SFunc.RunPrefix cert mid f none → mid.start.context = F.start.context →
      mid.start.state.stack = rest → Goal F g x mid none) : Goal F g x nd none := by
  apply AtNode.enterCall (show cert.prog[189]? = some t_315e_c189 from rfl) hs hc hst hm hw
  intro nx ek hs hc hst hm hw tail
  dsimp only [t_315e_c189] at hs
  repeat xfer_step
  xfer_hash seen7
  repeat xfer_step
  apply readAddressAt hs hc hst hm hw
  intro nx hs hc hst hm hw
  dsimp only [t_317b_c189] at hs
  repeat xfer_step
  apply cpsPre_branch hs hc hst hm hw
  · intro nx _ hs hc hst hm hw
    dsimp only [t_3184_c189] at hs
    repeat xfer_step
    dsimp only [List.set] at hst
    xfer_hash seen9
    repeat xfer_step
    apply AtNode.sstoreWorld hs hc hst hm (fun inG _ _ => tokenStore gF tokArg allowed seen9
      (by rw [SStoreKey, hst]; rfl)
      (Or.inr (Or.inr (Or.inr ⟨rfl, by
        rw [SStoreVal, SStoreKey, hst, hw]
        exact WordBits.U256.and_comm _ _⟩))) inG)
    intro nx hs hc hst hm infoCleared
    obtain ⟨W1, hw⟩ : ∃ w, nx.start.state.world = w := ⟨_, rfl⟩
    rw [hw] at infoCleared
    have infoLow : ((W1.state.get F.start.context.recipient).storage.get (keccakTwoWords tok 9)).toNat % 2 ^ 8 = 0 := by
      rw [show (Bytes.toU256 [9] : U256) = 9 from rfl] at infoCleared
      rw [infoCleared]
      have hcomm : ∀ v : U256, (Bytes.toU256 [255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
        255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 0]).and v =
        v.and highBytes := fun v => WordBits.U256.and_comm _ v
      rw [hcomm]
      exact and_highBytes_mod _
    change Goal F g x nx ek
    repeat xfer_step
    xfer_hash seen7'
    repeat xfer_step
    apply AtNode.enterCall (show cert.prog[204]? = some t_0c56_c204 from rfl) hs hc hst hm hw
    intro nx ek' hs hc hst hm hw tail'
    dsimp only [t_0c56_c204] at hs
    repeat xfer_step
    apply AtNode.sstore hs hc hst hm (fun inG _ _ => tokenStore gF tokArg allowed seen7'
      (by rw [SStoreKey, hst]; rfl) (Or.inr (Or.inr (Or.inl ⟨rfl, by rw [hw]; exact infoLow⟩))) inG)
    intro nx hs hc hst hm
    obtain ⟨_, hw⟩ : ∃ w, nx.start.state.world = w := ⟨_, rfl⟩
    apply cpsPre_ret hs hc hst hm hw
    intro nx he hc hst hm hw
    have hs := tail' nx he
    change Goal F g x nx ek
    clear tail' he
    dsimp only [t_31cb_c189] at hs
    repeat xfer_step
    apply cpsPre_extcodesize hs hc hst hm hw
    intro nx _ hs hc hst hm hw
    repeat xfer_step
    apply cpsPre_branch hs hc hst hm hw
    · intro nx _ hs hc hst hm hw
      exact unsubscribedAt hs hc hst hm hw k tail
    · intro nx _ hs hc hst hm hw
      dsimp only [t_31f8_c189] at hs
      repeat xfer_step
      apply cpsPre_gas hs hc hst hm hw
      intro nx _ hs hc hst hm hw
      repeat xfer_step
      apply cpsPre_branch hs hc hst hm hw
      · intro nx _ hs hc hst hm hw
        dsimp only [t_3222_c189] at hs
        repeat xfer_step
        apply cpsPre_extcodesize hs hc hst hm hw
        intro nx _ hs hc hst hm hw
        repeat xfer_step
        apply cpsPre_branch hs hc hst hm hw
        · intro nx _ hs hc hst hm hw
          dsimp only [t_3229_c189] at hs
          obtain ⟨M, hm⟩ : ∃ M, nx.start.state.memory.ByteEq M := ⟨_, hm⟩
          repeat xfer_step
          refine cpsPre_jump (show cert.prog[245]? = some t_3267_c245 from rfl) hs hc hst hm hw ?_
          intro nx hs hc hst hm hw
          dsimp only [t_3267_c245] at hs
          repeat xfer_step
          dsimp only [List.set] at hst
          apply AtNode.call hs hc rules hst hm
          · intro _ _ s _ _ cd
            refine ⟨?_, Or.inr (hs.noSStore_of_tree storeFree_checked (by decide +kernel)
              (fun mid he => free mid (tail mid he)))⟩
            rw [cd, span36, selector_of_read _ _ (by decide), read4_write_past _ _ _ _ (by decide)
              (by rw [U256.length_toBytes]; decide), read4_write_self]
            decide +kernel
          · intro nx _ hs hc hst
            obtain ⟨_, hm⟩ : ∃ m, nx.start.state.memory.ByteEq m := ⟨_, Memory.ByteEq.refl _⟩
            obtain ⟨_, hw⟩ : ∃ w, nx.start.state.world = w := ⟨_, rfl⟩
            repeat xfer_step
            apply cpsPre_branch hs hc hst hm hw
            · intro nx _ hs hc hst hm hw
              exact afterNotifyAt hs hc hst hm hw k tail
            · intro nx _ hs hc hst hm hw
              dsimp only [t_3275_c245] at hs
              repeat xfer_step
              dsimp only [List.set] at hst
              apply bumpPointerAt hs hc hst hm hw
              intro nx m' hs hc hst hm hw
              dsimp only [t_050e_c245] at hs
              repeat xfer_step
              apply AtNode.enterCall (show cert.prog[139]? = some t_0656_c139 from rfl) hs hc hst hm hw
              intro nx ek' hs hc hst hm hw tail'
              dsimp only [t_0656_c139] at hs
              repeat xfer_step
              apply cpsPre_branch hs hc hst hm hw
              · intro nx _ hs hc hst hm hw
                dsimp only [t_065f_c139] at hs
                apply cpsPre_ret hs hc hst hm hw
                intro nx he hc hst hm hw
                have hs := tail' nx he
                change Goal F g x nx ek
                clear tail' he
                rw [show t_3283_c245 = .dest (.next (.push [] (by decide)) (.next (.push [0x32, 0x6f]
                  (by decide)) (.jump 32))) from rfl] at hs
                repeat xfer_step
                refine cpsPre_jump (show cert.prog[32]? = some t_326f_c32 from rfl) hs hc hst hm hw ?_
                intro nx hs hc hst hm hw
                exact afterNotifyAt hs hc hst hm hw k tail
              · intro nx _ hs _ _ _ _
                exact haltsAt hs (by decide +kernel) (by decide +kernel)
        · intro nx _ hs _ _ _ _
          exact haltsAt hs (by decide +kernel) (by decide +kernel)
      · intro nx _ hs _ _ _ _
        exact haltsAt hs (by decide +kernel) (by decide +kernel)
  · intro nx _ hs _ _ _ _
    exact haltsAt hs (by decide +kernel) (by decide +kernel)

/-- **The stores of `transferFrom`** (`0x0bb4`), after the check. -/
theorem fromStores {F g x nd : Frame.Run.Node} {mem : Memory} {W : World}
    {k toW fromM toM tok : U256} {rest : List U256}
    (rules : F.start.context.block.rules.stateGas = none)
    (hs : SFunc.RunPrefix cert nd t_0bb4_c121 none) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = keccakTwoWords k (Bytes.toU256 [3]) :: toW ::
      Bytes.toU256 [0x0c, 0x41] :: fromM :: toM :: tok :: tok :: rest)
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = W)
    (seen : k.toBytes ++ (Bytes.toU256 [3]).toBytes ∈ hashes F)
    (gW : g.start.state.world = W) (gF : g ∈ Frame.Run.spine F.run)
    (tokArg : tok = Bytes.toU256 (F.start.context.calldata.sliceD 68 32 0))
    (allowed : TransferAllowed F.start.context W tok)
    (toNZ : (Bytes.toU256 [1] <<< (Bytes.toU256 [160]).toNat - Bytes.toU256 [1]).and toW ≠ 0)
    (fromOwner : (argWord F.start.context 4).toAddress = loadedOwner F.start.context W tok) :
    Goal F g x nd none := by
  rw [← gW] at allowed
  dsimp only [t_0bb4_c121] at hs
  repeat xfer_step
  apply AtNode.sstore hs hc hst hm (fun _ _ _ => Or.inl ⟨k, seen, by rw [SStoreKey, hst]; rfl⟩)
  intro nx hs hc hst hm
  obtain ⟨_, hw⟩ : ∃ w, nx.start.state.world = w := ⟨_, rfl⟩
  repeat xfer_step
  xfer_hash seen1
  repeat xfer_step
  refine cpsPre_jump (show cert.prog[124]? = some t_0bf5_c124 from rfl) hs hc hst hm hw ?_
  intro nx hs hc hst hm hw
  dsimp only [t_0bf5_c124] at hs
  repeat xfer_step
  apply AtNode.sstore hs hc hst hm (fun _ _ _ => Or.inl ⟨_, seen1, by rw [SStoreKey, hst]; rfl⟩)
  intro nx hs hc hst hm
  obtain ⟨_, hw⟩ : ∃ w, nx.start.state.world = w := ⟨_, rfl⟩
  repeat xfer_step
  xfer_hash seen2
  repeat xfer_step
  dsimp only [List.set] at hst
  apply AtNode.enterCall (show cert.prog[168]? = some t_0c0e_c168 from rfl) hs hc hst hm hw
  intro nx ek hs hc hst hm hw tail
  dsimp only [t_0c0e_c168] at hs
  repeat xfer_step
  apply AtNode.sstore hs hc hst hm (fun inG _ _ => tokenStore gF tokArg allowed seen2
    (by rw [SStoreKey, hst]; rfl) (Or.inl ⟨rfl, ownerVal_addr_ne_zero (by rw [SStoreVal, hst]; rfl) toNZ, by rw [gW]; exact fromOwner⟩) inG)
  intro nx hs hc hst hm
  obtain ⟨_, hw⟩ : ∃ w, nx.start.state.world = w := ⟨_, rfl⟩
  apply cpsPre_ret hs hc hst hm hw
  intro nx he hc hst hm hw
  have hs := tail nx he
  change Goal F g x nx none
  clear tail he
  dsimp only [t_0c41_c124] at hs
  repeat xfer_step
  xfer_hash seen3
  repeat xfer_step
  apply AtNode.enterCall (show cert.prog[204]? = some t_0c56_c204 from rfl) hs hc hst hm hw
  intro nx ek hs hc hst hm hw tail
  dsimp only [t_0c56_c204] at hs
  repeat xfer_step
  apply AtNode.sstore hs hc hst hm (fun inG _ _ => tokenStore gF tokArg allowed seen3
    (by rw [SStoreKey, hst]; rfl) (Or.inr (Or.inl rfl)) inG)
  intro nx hs hc hst hm
  obtain ⟨_, hw⟩ : ∃ w, nx.start.state.world = w := ⟨_, rfl⟩
  apply cpsPre_ret hs hc hst hm hw
  intro nx he hc hst hm hw
  have hs := tail nx he
  change Goal F g x nx none
  clear tail he
  dsimp only [t_0c7e_c124] at hs
  repeat xfer_step
  apply cpsPre_log (topics := [_, _, _, _]) hs hc hst rfl hm hw
  intro nx hs hc hst hm hw
  repeat xfer_step
  xfer_hash seen4
  repeat xfer_step
  apply AtNode.enterCall (show cert.prog[205]? = some t_0cb7_c205 from rfl) hs hc hst hm hw
  intro nx ek hs hc hst hm hw tail
  dsimp only [t_0cb7_c205] at hs
  repeat xfer_step
  apply cpsPre_ret hs hc hst hm hw
  intro nx he hc hst hm hw
  have hs := tail nx he
  change Goal F g x nx none
  clear tail he
  dsimp only [t_0cbe_c124] at hs
  repeat xfer_step
  apply cpsPre_branch hs hc hst hm hw
  · intro nx _ hs _ _ _ _
    exact haltsAt hs (by decide +kernel) (by decide +kernel)
  · intro nx _ hs hc hst hm hw
    dsimp only [t_0cc4_c124] at hs
    repeat xfer_step
    dsimp only [List.set] at hst
    exact unsubscribe rules hs hc hst hm hw gF tokArg allowed (fun _ h => storeFree h (by decide +kernel))
      (fun mid hs _ _ => haltsAt hs (by decide +kernel) (by decide +kernel))

/-- **The authorisation join of `transferFrom`** (`0x0b8d`): with a flag that, if not zero, means
the owner-or-operator check passed, every path stores only after the transfer check. -/
theorem fromAuth {F g x nd : Frame.Run.Node} {mem : Memory} {W : World}
    {cond a toW fromM toM tok : U256} {rest : List U256}
    (rules : F.start.context.block.rules.stateGas = none)
    (hs : SFunc.RunPrefix cert nd t_0b8d_c12 none) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = cond :: a :: Bytes.toU256 [0x0b, 0xb4] :: toW ::
      Bytes.toU256 [0x0c, 0x41] :: fromM :: toM :: tok :: tok :: rest)
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = W)
    (gW : g.start.state.world = W) (gF : g ∈ Frame.Run.spine F.run)
    (tokArg : tok = Bytes.toU256 (F.start.context.calldata.sliceD 68 32 0))
    (pass : cond ≠ 0 → ApproveAllowed F.start.context W tok)
    (toNZ : (Bytes.toU256 [1] <<< (Bytes.toU256 [160]).toNat - Bytes.toU256 [1]).and toW ≠ 0)
    (fromOwner : (argWord F.start.context 4).toAddress = loadedOwner F.start.context W tok) :
    Goal F g x nd none := by
  dsimp only [t_0b8d_c12] at hs
  repeat xfer_step
  apply cpsPre_branch hs hc hst hm hw
  · intro nx _ hs hc hst hm hw
    dsimp only [t_0b94_c12] at hs
    repeat xfer_step
    apply require (i := 120) rfl (fun _ _ h => haltsAt h (by decide +kernel) (by decide +kernel)) hs hc hst hm hw
    intro passed nx hs hc hst hm hw
    dsimp only [t_0b9d_c12] at hs
    repeat xfer_step
    xfer_hash seen
    repeat xfer_step
    refine cpsPre_jump (show cert.prog[121]? = some t_0bb4_c121 from rfl) hs hc hst hm hw ?_
    intro nx hs hc hst hm hw
    dsimp only [List.set] at hst
    exact fromStores rules hs hc hst hm hw seen gW gF tokArg (Or.inl (pass passed)) toNZ fromOwner
  · intro nx zero hs hc hst hm hw
    dsimp only [t_0ccd_c12] at hs
    repeat xfer_step
    xfer_hash seen0
    repeat xfer_step
    apply readAddressAt hs hc hst hm hw
    intro nx hs hc hst hm hw
    dsimp only [t_0b48_c12] at hs
    repeat xfer_step
    apply AtNode.enterCall (show cert.prog[123]? = some t_0ce9_c123 from rfl) hs hc hst hm hw
    intro nx ek hs hc hst hm hw tail
    dsimp only [t_0ce9_c123] at hs
    repeat xfer_step
    refine cpsPre_jump (show cert.prog[203]? = some t_0b94_c203 from rfl) hs hc hst hm hw ?_
    intro nx hs hc hst hm hw
    dsimp only [t_0b94_c203] at hs
    repeat xfer_step
    apply require (i := 120) rfl (fun _ _ h => haltsAt h (by decide +kernel) (by decide +kernel)) hs hc hst hm hw
    intro passed nx hs hc hst hm hw
    dsimp only [t_0b9d_c203] at hs
    repeat xfer_step
    xfer_hash seen
    repeat xfer_step
    apply cpsPre_ret hs hc hst hm hw
    intro nx he hc hst hm hw
    have hs := tail nx he
    change Goal F g x nx none
    clear tail he
    dsimp only [List.set] at hst
    refine fromStores rules (by exact (show t_0bb4_c12 = t_0bb4_c121 from rfl) ▸ hs) hc hst hm hw seen gW gF tokArg
      (Or.inr ?_) toNZ fromOwner
    have h := U256.eqCheck_ne_zero_iff.mp passed
    rw [ApprovalWalk.stackAddressMask, toAddress_toU256] at h
    exact (toAddress_toU256 _).symm.trans ((congrArg U256.toAddress h).trans (toAddress_toU256 _))

theorem fromGuard {F g x nd : Frame.Run.Node} {mem : Memory} {W : World}
    {fromW toW tok : U256} {rest : List U256}
    (rules : F.start.context.block.rules.stateGas = none)
    (hs : SFunc.RunPrefix cert nd t_0b1f_c82 none) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = fromW :: toW :: tok :: rest)
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = W)
    (gW : g.start.state.world = W) (gF : g ∈ Frame.Run.spine F.run)
    (tokArg : tok = Bytes.toU256 (F.start.context.calldata.sliceD 68 32 0))
    (fromArg : fromW = argWord F.start.context 4) : Goal F g x nd none := by
  dsimp only [t_0b1f_c82] at hs
  repeat xfer_step
  xfer_hash seen0
  repeat xfer_step
  apply readAddressAt hs hc hst hm hw
  intro nx hs hc hst hm hw
  dsimp only [t_0b48_c82] at hs
  repeat xfer_step
  refine cpsPre_jump (show cert.prog[164]? = some t_0b54_c164 from rfl) hs hc hst hm hw ?_
  intro nx hs hc hst hm hw
  dsimp only [t_0b54_c164] at hs
  repeat xfer_step
  clear seen0
  apply require (i := 232) rfl (fun _ _ h => haltsAt h (by decide +kernel) (by decide +kernel)) hs hc hst hm hw
  intro fromOk nx hs hc hst hm hw
  dsimp only [t_0b6a_c164] at hs
  repeat xfer_step
  apply require (i := 233) rfl (fun _ _ h => haltsAt h (by decide +kernel) (by decide +kernel)) hs hc hst hm hw
  intro toOk nx hs hc hst hm hw
  dsimp only [t_0b83_c164] at hs
  repeat xfer_step
  dsimp only [List.set] at hst
  have owner : fromW.toAddress = loadedOwner F.start.context W tok := by
    have h := U256.eqCheck_ne_zero_iff.mp fromOk
    rw [ApprovalWalk.stackAddressMask, toAddress_toU256, maskRight] at h
    exact (toAddress_toU256 _).symm.trans ((congrArg U256.toAddress h).trans (toAddress_toU256 _))
  apply cpsPre_branch hs hc hst hm hw
  · intro nx zero hs hc hst hm hw
    refine fromAuth rules hs hc hst hm hw gW gF tokArg (fun eq => Or.inl ?_) (toNonzero toOk) (by rw [← fromArg]; exact owner)
    have h := U256.eqCheck_ne_zero_iff.mp eq
    rw [maskRight] at h
    rw [← owner]
    exact (toAddress_toU256 _).symm.trans ((congrArg U256.toAddress h).trans (toAddress_toU256 _))
  · intro nx _ hs hc hst hm hw
    dsimp only [t_0cf2_c164] at hs
    repeat xfer_step
    xfer_hash seen1
    repeat xfer_step
    apply AtNode.enterCall (show cert.prog[234]? = some t_0d15_c234 from rfl) hs hc hst hm hw
    intro nx ek hs hc hst hm hw tail
    dsimp only [t_0d15_c234] at hs
    repeat xfer_step
    xfer_hash seen2
    repeat xfer_step
    apply cpsPre_ret hs hc hst hm hw
    intro nx he hc hst hm hw
    have hs := tail nx he
    change Goal F g x nx none
    clear tail he seen1 seen2
    dsimp only [t_0cb7_c164] at hs
    repeat xfer_step
    refine cpsPre_jump (show cert.prog[235]? = some t_0d2b_c235 from rfl) hs hc hst hm hw ?_
    intro nx hs hc hst hm hw
    dsimp only [t_0d2b_c235] at hs
    repeat xfer_step
    refine cpsPre_jump (show cert.prog[12]? = some t_0b8d_c12 from rfl) hs hc hst hm hw ?_
    intro nx hs hc hst hm hw
    refine fromAuth rules hs hc hst hm hw gW gF tokArg (fun flag => Or.inr ?_) (toNonzero toOk) (by rw [← fromArg]; exact owner)
    rw [ApprovalWalk.stackAddressMask, toAddress_toU256, ApprovalWalk.stackAddressMask, owner,
      show Bytes.toU256 [5] = (5 : U256) from rfl] at flag
    change (Bytes.toU256 [255]) &&& _ ≠ 0 at flag
    rw [WordBits.U256.and_comm] at flag
    exact flag




/-! ## The `transferFrom` entry -/

/-- **`transferFrom`** from its wrapper (`0x025e`): the call-value and decoding checks, the lock
read, then the transfer body from the node after the read. -/
theorem transferFrom_body {F x nd : Frame.Run.Node} {mem : Memory} {W : World}
    (rules : F.start.context.block.rules.stateGas = none)
    (hs : SFunc.RunPrefix cert nd t_025e_c341 none) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = [TransferEntry.transferFrom.selector])
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = W) :
    Goal F F x nd none := by
  dsimp only [t_025e_c341] at hs
  step_spine_all
  refine cpsPre_jump (show cert.prog[82]? = some t_0ae2_c82 from rfl) hs hc hst hm hw ?_
  intro nx hs hc hst hm hw
  dsimp only [t_0ae2_c82] at hs
  repeat step_spine_input
  apply cpsPre_branch hs hc hst hm hw
  · intro nx _ hs hc hst hm hw
    dsimp only [t_0ae8_c82] at hs
    repeat step_spine_input
    apply decode3At hs hc hst hm hw
    intro nx hs hc hst hm hw
    dsimp only [t_0af0_c82] at hs
    repeat step_spine_input
    apply lockCheck rules hs hc hst hm hw
    intro nx _ hs hc hst
    obtain ⟨_, hm⟩ : ∃ m, nx.start.state.memory.ByteEq m := ⟨_, Memory.ByteEq.refl _⟩
    obtain ⟨_, hw⟩ : ∃ w, nx.start.state.world = w := ⟨_, rfl⟩
    dsimp only [t_0b1a_c82] at hs
    repeat step_spine_input
    apply cpsPre_branch hs hc hst hm hw
    · intro nx _ hs hc hst hm hw
      apply AtNode.from
      intro loc
      dsimp only [List.set] at hst
      exact fromGuard rules hs hc hst hm hw hw (loc.mem (spine_self_mem _)) rfl rfl
    · intro nx _ hs _ _ _ _
      exact haltsAt hs (by decide +kernel) (by decide +kernel)
  · intro nx _ hs _ _ _ _
    exact haltsAt hs (by decide +kernel) (by decide +kernel)

end Owner

end Blanc.Lift.UniswapV4.PositionManager.TransferWalk
