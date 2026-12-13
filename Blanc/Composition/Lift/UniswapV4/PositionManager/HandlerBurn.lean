import Blanc.Composition.Lift.UniswapV4.PositionManager.HandlerBoundary
import Blanc.Composition.Lift.UniswapV4.PositionManager.HandlerFmp
import Blanc.Lift.UniswapV4.PositionManager.GasToCall
import Blanc.Composition.Lift.UniswapV4.PositionManager.TransferKit
import Blanc.Lift.UniswapV4.PositionManager.HandlerLockSites

/-! # The deployed `BURN_POSITION` handler, from its entry to the end of solmate's `_burn`

Row B2f of goal `blanc-uniswap-line-v1`. The burn body at `0x41c1` reads the lock's transient word
(`msgSender()`), runs the `onlyIfApproved` check (`0x32b6`) for that word and the token, reads the
position's key and record (`0x2669`, no store, no call) and its liquidity (`0x2e68`, whose only
message is a `STATICCALL` to the manager), the owner (`0x2648`), clears the record (`0x4256`), and
runs solmate's `_burn` (`0x4faa`): the owner's balance (`0x4ffe`), the owner word (`0x502b`) and the
approval word (`0x5058`), each cleared in its address bits.

`burnFront` walks this stretch for any obligations `S` and `C`: every store on it is a
`BurnStore` (a balance word, or one of the three token words written after the check passed at the
check's node, with only static calls between), its one spawn is the liquidity read's static call,
whose data begins with `extsload`'s `0x1e` (so it meets `C` by `SendsSafe C`), and it hands the walk
on at `0x425f` (after `_burn` returns) with the check's node kept, and with the node that read the
lock for the check (`LockReadAt`: the read at `0x41e7`, in the check's world).
-/

namespace Blanc.Lift.UniswapV4.PositionManager.HandlerBurn

open Jaune Blanc.Lift Blanc.Chain
open ApprovalWalk SubscribeWalk HandlerKit HandlerFmp
open Blanc.Lift.UniswapV4.PositionManager.GasToCall (lockKey lockWord)

/-- **The lock was read for the check**: a node `r` of `F`'s spine that is one of the handlers'
reads of the lock (`HandlerLockSites.handlerReads`, if `F` runs the position manager's code and `r` is
at an instruction start, which a frame entered at pc `0` gives every node), whose world is the check
node `g`'s (between the two lie only stack operations and the jump into the check). -/
def LockReadAt (F g : Frame.Run.Node) : Prop :=
  ∃ r ∈ Frame.Run.spine F.run,
    (r.start.context.code = code → StartAt code r.start.pc → r.start.pc ∈ HandlerLockSites.handlerReads) ∧
      r.start.state.world = g.start.state.world

/-- **The check's node of a handler**: `g` is the first node of the `onlyIfApproved` check at
`0x32b6`, in `F`'s context, the check passes there for the lock's holder and `tok`, and the lock was
read for it by a handler's read in `g`'s world (`LockReadAt`). -/
def GuardAt (F g : Frame.Run.Node) (tok : U256) : Prop :=
  g.start.pc = 0x32b6 ∧ g.start.context = F.start.context ∧
    GuardPass F g.start.state.world (lockWord g.start.state.world F.start.context).toAddress tok ∧
    LockReadAt F g

/-- **A store of the burn's front stretch**: a balance word, whose key the frame hashed; or, after
the check's node `g` for `tok` with only static calls between, the record word of `tok` set to
zero, or its owner or approval word with its address bits cleared. -/
def BurnStore (F x : Frame.Run.Node) : Prop :=
  (∃ k : U256, k.toBytes ++ (3 : U256).toBytes ∈ hashed F ∧ SStoreKey x = keccakTwoWords k 3) ∨
    ∃ g tok, GuardAt F g tok ∧ Frame.Run.spine g.run <:+ Frame.Run.spine F.run ∧ StaticPrefix g x ∧
      ((tok.toBytes ++ (9 : U256).toBytes ∈ hashed F ∧ SStoreKey x = keccakTwoWords tok 9 ∧
          SStoreVal x = 0) ∨
        ∃ b : U256, (b = 2 ∨ b = 4) ∧ tok.toBytes ++ b.toBytes ∈ hashed F ∧
          SStoreKey x = keccakTwoWords tok b ∧ (SStoreVal x).toAddress = 0)

/-- **A store of the burn's front stretch, for the token `tok`**: `BurnStore` with the token whose
check passed named. -/
def BurnStoreOf (F : Frame.Run.Node) (tok : U256) (x : Frame.Run.Node) : Prop :=
  (∃ k : U256, k.toBytes ++ (3 : U256).toBytes ∈ hashed F ∧ SStoreKey x = keccakTwoWords k 3) ∨
    ∃ g, GuardAt F g tok ∧ Frame.Run.spine g.run <:+ Frame.Run.spine F.run ∧ StaticPrefix g x ∧
      ((tok.toBytes ++ (9 : U256).toBytes ∈ hashed F ∧ SStoreKey x = keccakTwoWords tok 9 ∧
          SStoreVal x = 0) ∨
        ∃ b : U256, (b = 2 ∨ b = 4) ∧ tok.toBytes ++ b.toBytes ∈ hashed F ∧
          SStoreKey x = keccakTwoWords tok b ∧ (SStoreVal x).toAddress = 0)

/-- A store for a named token is a store of the burn. -/
theorem BurnStore.of {F x : Frame.Run.Node} {tok : U256} (h : BurnStoreOf F tok x) : BurnStore F x := by
  rcases h with h | ⟨g, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨g, tok, h⟩

variable {F g : Frame.Run.Node} {S : Frame.Run.Node → Prop} {C : Frame.Run.Node → Spawn → Prop}
  {c : Cert} {nd : Frame.Run.Node} {f : SFunc} {endN : Option Frame.Run.Node}

/-- Pass an internal helper whose result is not tracked, from the check's node. -/
theorem SAhead.callOver {idx : Nat} {gf : SFunc} {e : Entry} {ctx : CallContext} {d : U256}
    {rest : List U256} (found : c.prog[idx]? = some gf) (entry : c.entries[idx]? = some e)
    (run : SFunc.RunPrefix c nd (.callNext idx f) endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = d :: rest)
    (body : ∀ nx ek, SFunc.RunPrefix c nx gf ek → nx.start.context = ctx →
      nx.start.state.stack = rest → (∀ mid, ek = some mid → SAhead F g S C mid none) →
      SAhead F g S C nx ek)
    (k : ∀ mid (out : List U256), out.length = e.rets → mid.start.context = ctx →
      mid.start.state.stack = out ++ rest.drop e.frame.length → SFunc.RunPrefix c mid f endN →
      SAhead F g S C mid endN) : SAhead F g S C nd endN := by
  cases run with
  | cut hop hpn => exact SpineCut.cut (R := SAhead F g S C) hop rfl (by intro h; cases h) hpn
  | callHalt d hg hop next burn subrun =>
    cases Option.some.inj (hg.symm.trans found)
    have st := burn.stack_eq
    rw [hst, List.singleton_append] at st
    exact SpineStep.step (R := SAhead F g S C) hop rfl (by intro h; cases h) next
      (body _ none subrun ((parentNext_context next).1.trans hc) (List.cons.inj st).2.symm
        (fun _ h => by cases h))
  | @callRet _ nx mid _ e' _ _ _ d he hg hop next burn subrun hstack cont =>
    cases Option.some.inj (hg.symm.trans found)
    cases Option.some.inj (he.symm.trans entry)
    have st := burn.stack_eq
    rw [hst, List.singleton_append] at st
    have enterStack : nx.start.state.stack = rest := (List.cons.inj st).2.symm
    have enterCtx := (parentNext_context next).1.trans hc
    obtain ⟨out, len, stack⟩ := hstack
    rw [enterStack] at stack
    have midCtx := subrun.end_context.1.trans enterCtx
    exact SpineStep.step (R := SAhead F g S C) hop rfl (by intro h; cases h) next
      (body nx (some mid) subrun enterCtx enterStack
        (fun _ h => by cases Option.some.inj h; exact k mid out len midCtx stack cont))

/-- Re-anchor a walk at a later node: what holds from `nx` as the check's node holds there. -/
theorem SAhead.rebase {nx : Frame.Run.Node} {ek : Option Frame.Run.Node}
    (h : SAhead F nx S C nx ek) : SAhead F g S C nx ek :=
  SAhead.drop (SAhead.fix h)

/-- Start a walk from `nd` with `nd` itself as the check's node, kept abstract. -/
theorem SAhead.start {ek : Option Frame.Run.Node} (h : ∀ g, g = nd → SAhead F g S C nd ek) :
    Ahead F S C nd ek :=
  SAhead.fix (h nd rfl)

/-- The word solmate's `_burn` stores when it deletes an address word (`0x5010`, `0x503d`): the old
word with its address bits replaced by zero's. Its address bits are zero. -/
theorem clearedWord_toAddress (old : U256) :
    (((~~~((Bytes.toU256 [1] <<< (Bytes.toU256 [160]).toNat - Bytes.toU256 [1]) <<<
          (Bytes.toU256 [] <<< (Bytes.toU256 [3]).toNat).toNat)).and old).or
        ((Bytes.toU256 []).and (Bytes.toU256 [1] <<< (Bytes.toU256 [160]).toNat - Bytes.toU256 [1]) <<<
          (Bytes.toU256 [] <<< (Bytes.toU256 [3]).toNat).toNat)).toAddress = 0 := by
  rw [show (Bytes.toU256 [1] <<< (Bytes.toU256 [160]).toNat - Bytes.toU256 [1]) <<<
      (Bytes.toU256 [] <<< (Bytes.toU256 [3]).toNat).toNat = PoolManager.mask160 from by decide,
    show (Bytes.toU256 []).and (Bytes.toU256 [1] <<< (Bytes.toU256 [160]).toNat - Bytes.toU256 [1]) <<<
      (Bytes.toU256 [] <<< (Bytes.toU256 [3]).toNat).toNat = 0 from by decide]
  generalize hv : ((~~~PoolManager.mask160).and old).or 0 = v
  have zero : v &&& PoolManager.mask160 = 0 := by
    apply U256.toNat_inj
    rw [← hv]
    change (U256.and (U256.or (U256.and (~~~PoolManager.mask160) old) 0) PoolManager.mask160).toNat = 0
    rw [U256.toNat_and, U256.toNat_or, U256.toNat_and, U256.toNat_complement,
      show PoolManager.mask160.toNat = 2 ^ 160 - 1 from by decide, show (0 : U256).toNat = 0 from rfl,
      Nat.or_zero, show 2 ^ 256 - 1 - (2 ^ 160 - 1) = 2 ^ 256 - 2 ^ 160 from by decide,
      Nat.two_pow_sub_two_pow_eq_shiftLeft (by decide)]
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, Nat.zero_testBit]
    by_cases h : i < 160 <;> simp only [h, Nat.not_le.mpr, decide_true, decide_false, Bool.and_false,
      Bool.false_and, Bool.and_true, ge_iff_le]
  have eq := PoolManager.mask160_and_toAddress_toU256 v
  rw [zero] at eq
  rw [← toAddress_toU256 v.toAddress, ← eq]
  decide

/-- A four-word allocation that does not wrap moves the pointer by exactly `0x80`. -/
theorem alloc_four_words {x n : U256} (above : x.toNat ≤ n.toNat)
    (eq : n = x + (Bytes.toU256 [0x80] + Bytes.toU256 [31]).and roundMask) :
    n.toNat = x.toNat + 0x80 := by
  rw [show (Bytes.toU256 [0x80] + Bytes.toU256 [31]).and roundMask = Bytes.toU256 [0x80] from by
    decide] at eq
  subst eq
  rw [WordBits.toNat_add_lt, show (Bytes.toU256 [0x80]).toNat = 0x80 from rfl] at above ⊢
  have lt := U256.toNat_lt x
  omega

/-- **The record word of `tok` is zero in `W`**, provided `keccak(tok, 9)` is apart from every
hashed key of bases `2, 3, 4` (`_burn`'s stores). -/
def BurnRecordCleared (F : Frame.Run.Node) (tok : U256) (W : World) : Prop :=
  (∀ k b : U256, (b = 2 ∨ b = 3 ∨ b = 4) → k.toBytes ++ b.toBytes ∈ hashed F →
    keccakTwoWords tok 9 ≠ keccakTwoWords k b) →
  (W.state.get F.start.context.recipient).storage.get (keccakTwoWords tok 9) = 0

/-- **Solmate's `_burn` at `0x4faa`, after the check's node `g` for `tok`**: it reads the owner
(reverting if it is zero), decrements the owner's balance, clears the address bits of the owner and
approval words, and logs the transfer; every store is a `BurnStore`, and it spawns nothing. -/
theorem burnTokenS {Q : Frame.Run.Node → Prop} {M : Memory} {W : World} {tok ret : U256} {rest : List U256}
    {ek : Option Frame.Run.Node} (guard : GuardAt F g tok)
    (cleared : BurnRecordCleared F tok W)
    (hS : ∀ x, Frame.Run.spine g.run <:+ Frame.Run.spine F.run → StaticPrefix g x →
      ReachesBoundary F Q x → BurnStoreOf F tok x → S x)
    (hs : SFunc.RunPrefix cert nd t_4faa_c320 ek) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = tok :: ret :: rest) (hm : nd.start.state.memory.ByteEq M)
    (hw : nd.start.state.world = W)
    (k : ∀ mid (M' : Memory), ek = some mid → mid.start.context = F.start.context →
      mid.start.state.stack = rest → mid.start.state.memory.ByteEq M' → (FmpOk M → FmpOk M') →
      AllocatedMemoryKept M M' → BurnRecordCleared F tok mid.start.state.world →
      ToBoundary F g S C Q mid none) : ToBoundary F g S C Q nd ek := by
  dsimp only [t_4faa_c320] at hs
  iterate 15 step_spine
  clear * - guard cleared hS k hs hc hst hm hw
  apply ToBoundary.mappingHash hs hc hst hm hw (readMapping _ _ _)
  intro nx hs hc hst hm hw _
  clear * - guard cleared hS k hs hc hst hm hw
  show ToBoundary F g S C Q nx ek
  step_spine_all
  clear * - guard cleared hS k hs hc hst hm hw
  refine cpsPre_enterCall (R := ToBoundary F g S C Q) (fun _ _ _ h => h) (show cert.prog[209]? = some t_25e3_c209 from rfl) hs hc hst hm hw ?_
  intro nx ek' hs hc hst hm hw cont
  dsimp only [t_25e3_c209] at hs
  step_spine_all
  refine cpsPre_branch (R := ToBoundary F g S C Q) hs hc hst hm hw ?_ ?_
  · intro nx _ hs hc hst hm hw
    show ToBoundary F g S C Q nx ek'
    dsimp only [t_25e9_c209] at hs
    refine cpsPre_ret (R := ToBoundary F g S C Q) hs hc hst hm hw ?_
    intro mid same hc hst hm hw
    have hs := cont mid same
    clear * - guard cleared hS k hs hc hst hm hw
    show ToBoundary F g S C Q mid ek
    dsimp only [t_4fcc_c320] at hs
    iterate 9 step_spine
    clear * - guard cleared hS k hs hc hst hm hw
    apply ToBoundary.mappingHash hs hc hst hm hw (readMapping _ _ _)
    intro nx hs hc hst hm hw seen3
    clear * - guard cleared hS k hs hc hst hm hw seen3
    show ToBoundary F g S C Q nx ek
    iterate 5 step_spine
    simp only [List.set] at hst
    refine ToBoundary.store hs (fun loc pre reached _ => hS _ loc pre reached (Or.inl ⟨_, seen3, ?_⟩)) ?_
    · simp only [SStoreKey, hst, List.headD_cons]
      rfl
    intro nx hpn run hs
    obtain ⟨hst, hm', -, -, keep, -, -⟩ := step_sstore_world hst run
    rw [hc, hw] at keep
    have cleared1 : BurnRecordCleared F tok nx.start.state.world := fun apart => by
      rw [keep _ (apart _ 3 (Or.inr (Or.inl rfl)) seen3)]
      exact cleared apart
    have hc : nx.start.context = F.start.context := (parentNext_context hpn).1.trans hc
    have hm : nx.start.state.memory.ByteEq _ := byteEq_of_eq hm' hm
    generalize hw : nx.start.state.world = W1 at cleared1
    clear * - guard cleared1 hS k hs hc hst hm hw
    show ToBoundary F g S C Q nx ek
    iterate 9 step_spine
    clear * - guard cleared1 hS k hs hc hst hm hw
    apply ToBoundary.mappingHash hs hc hst hm hw (readMapping _ _ _)
    intro nx hs hc hst hm hw seen2
    clear * - guard cleared1 hS k hs hc hst hm hw seen2
    show ToBoundary F g S C Q nx ek
    step_spine_all
    refine cpsPre_jump (show cert.prog[325]? = some t_5010_c325 from rfl) hs hc hst hm hw ?_
    intro nx hs hc hst hm hw
    clear * - guard cleared1 hS k hs hc hst hm hw seen2
    dsimp only [t_5010_c325] at hs
    step_spine_all
    simp only [List.set] at hst
    refine ToBoundary.store hs (fun loc pre reached _ => hS _ loc pre reached (Or.inr ⟨g, guard, loc, pre,
      Or.inr ⟨2, Or.inl rfl, seen2, ?_, ?_⟩⟩)) ?_
    · simp only [SStoreKey, hst, List.headD_cons]
      rfl
    · simp only [SStoreVal, hst, List.tail_cons, List.headD_cons]
      exact clearedWord_toAddress _
    intro nx hpn run hs
    obtain ⟨hst, hm', -, -, keep, -, -⟩ := step_sstore_world hst run
    rw [hc, hw] at keep
    have cleared2 : BurnRecordCleared F tok nx.start.state.world := fun apart => by
      rw [keep _ (apart _ 2 (Or.inl rfl) seen2)]
      exact cleared1 apart
    have hc : nx.start.context = F.start.context := (parentNext_context hpn).1.trans hc
    have hm : nx.start.state.memory.ByteEq _ := byteEq_of_eq hm' hm
    generalize hw : nx.start.state.world = W2 at cleared2
    clear * - guard cleared2 hS k hs hc hst hm hw
    show ToBoundary F g S C Q nx ek
    iterate 9 step_spine
    clear * - guard cleared2 hS k hs hc hst hm hw
    apply ToBoundary.mappingHash hs hc hst hm hw (readMapping _ _ _)
    intro nx hs hc hst hm hw seen4
    clear * - guard cleared2 hS k hs hc hst hm hw seen4
    show ToBoundary F g S C Q nx ek
    step_spine_all
    refine cpsPre_jump (show cert.prog[328]? = some t_503d_c328 from rfl) hs hc hst hm hw ?_
    intro nx hs hc hst hm hw
    clear * - guard cleared2 hS k hs hc hst hm hw seen4
    dsimp only [t_503d_c328] at hs
    step_spine_all
    simp only [List.set] at hst
    refine ToBoundary.store hs (fun loc pre reached _ => hS _ loc pre reached (Or.inr ⟨g, guard, loc, pre,
      Or.inr ⟨4, Or.inr rfl, seen4, ?_, ?_⟩⟩)) ?_
    · simp only [SStoreKey, hst, List.headD_cons]
      rfl
    · simp only [SStoreVal, hst, List.tail_cons, List.headD_cons]
      exact clearedWord_toAddress _
    intro nx hpn run hs
    obtain ⟨hst, hm', -, -, keep, -, -⟩ := step_sstore_world hst run
    rw [hc, hw] at keep
    have cleared3 : BurnRecordCleared F tok nx.start.state.world := fun apart => by
      rw [keep _ (apart _ 4 (Or.inr (Or.inr rfl)) seen4)]
      exact cleared2 apart
    have hc : nx.start.context = F.start.context := (parentNext_context hpn).1.trans hc
    have hm : nx.start.state.memory.ByteEq _ := byteEq_of_eq hm' hm
    generalize hw : nx.start.state.world = W3 at cleared3
    clear * - guard cleared3 hS k hs hc hst hm hw
    show ToBoundary F g S C Q nx ek
    step_spine_all
    refine cpsPre_log (R := ToBoundary F g S C Q) (topics := [_, _, _, _]) hs hc hst rfl hm hw ?_
    intro nx hs hc hst hm hw
    refine cpsPre_ret (R := ToBoundary F g S C Q) hs hc hst hm hw ?_
    intro mid same hc hst hm hwm
    refine k mid _ same hc hst hm (fun f => fmpOk_carry hm (by fmp_simp) f) ?_ (hwm ▸ cleared3)
    constructor
    · fmp_simp
      exact Nat.le_refl _
    · intro j low _
      simp (disch := (apply Nat.le_trans _ low; rw [U256.length_toBytes]; decide)) only
        [Memory.byteAt_write_of_ge]
  · intro nx _ hs _ _ _ _
    show ToBoundary F g S C Q nx ek'
    exact ToBoundary.closed hs ⟨⟨_, _, quiet_checked, closed_checked, by decide +kernel⟩, by decide +kernel⟩

/-- The burn's read of the lock (`TLOAD`, then `PUSH2 0x41f1`) is at `0x41e7`, unless the frame
stopped there. -/
theorem tload_pc_or {f : SFunc} {hp : [(0x41 : UInt8), 0xf1].length ≤ 32}
    (hs : SFunc.RunPrefix cert nd (.next (.plain .tload) (.next (.push [0x41, 0xf1] hp) f)) endN) :
    nd.parentNext = none ∨
      (nd.start.context.code = code → StartAt code nd.start.pc → nd.start.pc = 0x41e7) := by
  cases hs with
  | cut _ hpn => exact .inl hpn
  | @next _ n1 _ _ _ hop _ hpn _ hs' =>
    refine .inr fun hcode hstart => ?_
    have hop' : nd.start.context.code.getOp nd.start.pc = some (.next (.plain .tload)) := hop
    have pc1 : n1.start.pc = nd.start.pc + 1 := by
      rcases parentNext_step hpn with h | ⟨_, _, h⟩
      · rcases step_next_pc h with ⟨n, hn, hpc⟩ | ⟨j, hj, -⟩
        · cases hop'.symm.trans hn
          exact hpc
        · rw [hop'] at hj; cases hj
      · obtain ⟨x, hx, -⟩ := step_spawn_pc h
        rw [hop'] at hx; cases hx
    have op1 : n1.start.context.code.getOp n1.start.pc = some (.next (.push [0x41, 0xf1] hp)) := by
      cases hs' with
      | cut hop1 _ => exact hop1
      | next hop1 _ _ _ _ => exact hop1
    rw [(parentNext_context hpn).1, hcode, pc1] at op1
    rw [hcode] at hop'
    exact HandlerLockSites.burn_tload_site hstart hop' op1

/-- Position data at the burn's approval check, still available when encoding the call. -/
structure BurnPositionAt (F g : Frame.Run.Node) (t : U256) (M : Memory)
    (p tl info tu : U256) : Prop where
  record : info = word F.start.context g.start.state.world (keccakTwoWords t (Bytes.toU256 [9]))
  lower : tl = (Bytes.toU256 [2]).signextend (info >>> (Bytes.toU256 [8]).toNat)
  upper : tu = (Bytes.toU256 [2]).signextend (info >>> (Bytes.toU256 [32]).toNat)
  low : 0x60 ≤ p.toNat
  high : p.toNat + 0xa0 ≤ (M.wordAt 0x40).toNat
  seen : KeyHashed F g.start.state.world t
  key : PosKeyMem M p (word F.start.context g.start.state.world) info

theorem BurnPositionAt.keep {t p tl info tu : U256} {M M' : Memory}
    (pos : BurnPositionAt F g t M p tl info tu) (kept : AllocatedMemoryKept M M') :
    BurnPositionAt F g t M' p tl info tu := by
  have lo := pos.low
  have hi := pos.high
  refine ⟨pos.record, pos.lower, pos.upper, lo, hi.trans kept.grew, pos.seen, ?_⟩
  constructor
  · exact (kept.word lo (by omega)).trans pos.key.w0
  · exact (kept.word (by omega) (by omega)).trans pos.key.w1
  · exact (kept.word (by omega) (by omega)).trans pos.key.w2
  · exact (kept.word (by omega) (by omega)).trans pos.key.w3
  · exact (kept.word (by omega) (by omega)).trans pos.key.w4

/-- A read either discharges the walk or identifies the word returned at the unique
continuation. The latter lets us reuse the memory-preservation walk independently. -/
def BurnRead (F : Frame.Run.Node) (S : Frame.Run.Node → Prop) (C : Frame.Run.Node → Spawn → Prop)
    (R : World → U256 → U256 → Prop) : Prop :=
  ∀ {g nd : Frame.Run.Node} {ek : Option Frame.Run.Node} {M : Memory}
    {t ptr lo info hi ret : U256} {rest : List U256},
    GuardAt F g t → BurnPositionAt F g t M ptr lo info hi → FmpOk M →
    SFunc.RunPrefix cert nd t_2e68_c161 ek → nd.start.context = F.start.context →
    nd.start.state.stack = t :: ptr :: lo :: hi :: ret :: rest →
    nd.start.state.memory.ByteEq M → nd.start.state.world = g.start.state.world →
    SAhead F g S C nd ek ∨
      ∃ mid v, ek = some mid ∧ mid.start.state.stack = v :: rest ∧ R g.start.state.world t ((Nat.toU256 (2 ^ 128 - 1)).and v)

/-- The value-free walk accepts every return word. -/
theorem burnRead_any (rules : F.start.context.block.rules.stateGas = none) (safe : SendsSafe C) :
    BurnRead F S C (fun _ _ _ => True) := by
  intro g nd ek M t ptr lo info hi ret rest _ _ fmp hs hc hst hm hw
  by_cases returned : ∃ mid v, ek = some mid ∧ mid.start.state.stack = v :: rest ∧ True
  · exact .inr returned
  left
  refine liquidityS rules safe fmp hs hc hst hm hw ?_
  intro mid v _ same _ stack _ _ _
  exact (returned ⟨mid, v, same, stack, trivial⟩).elim

/-- The 0x425f continuation of this same burn, including the exact read and key buffer. -/
def BurnBoundary (F g : Frame.Run.Node) (t x4 : U256) (R : World → U256 → U256 → Prop)
    (mid : Frame.Run.Node) : Prop :=
  ∃ (p tl o info liq tu x1 x2 x3 ret : U256) (rest : List U256) (M : Memory)
    (ek : Option Frame.Run.Node),
    BurnPositionAt F g t M p tl info tu ∧ R g.start.state.world t liq ∧
    SFunc.RunPrefix cert mid t_425f_c317 ek ∧ mid.start.context = F.start.context ∧
    mid.start.state.stack = x4 :: p :: tl :: x1 :: x2 :: x3 :: o :: info :: liq :: tu :: t ::
        ret :: rest ∧ mid.start.state.memory.ByteEq M ∧ FmpOk M

/-- The earlier guard and the next liquidity branch for the same token at a clearing store. -/
def BurnOrderOf (F : Frame.Run.Node) (t x4 : U256) (R : World → U256 → U256 → Prop)
    (x : Frame.Run.Node) : Prop :=
  ∃ g, GuardAt F g t ∧ (loadedOwner F.start.context g.start.state.world t).toU256 ≠ 0 ∧
    Frame.Run.spine g.run <:+ Frame.Run.spine F.run ∧ StaticPrefix g x ∧
    ReachesBoundary F (BurnBoundary F g t x4 R) x

/-- **The burn's front stretch** (`0x41c1` to `0x425f`): the lock's holder passes the check for the
token with a nonzero owner at the check, every store is a `BurnStore`, and every spawn is
a static call whose data begins with `0x1e` (it meets `C` by `SendsSafe C`), and the walk goes on at `0x425f` from
the check's node `g`. Given a valid free-memory pointer at the entry (`fmp`, which the action
loop supplies), the pointer is still valid at `0x425f`. -/
theorem burnFrontOrdered {R : World → U256 → U256 → Prop} (read : BurnRead F S C R)
    (rules : F.start.context.block.rules.stateGas = none)
    {x0 x4 : U256} (hS : ∀ x, BurnStoreOf F x0 x → BurnOrderOf F x0 x4 R x → S x)
    (safe : SendsSafe C)
    {ek : Option Frame.Run.Node} {M : Memory} {W : World} {x1 x2 x3 ret : U256}
    {rest : List U256}
    (hs : SFunc.RunPrefix cert nd t_41c1_c272 ek) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = x0 :: x1 :: x2 :: x3 :: x4 :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (k : ∀ g mid (p1 tl o info liq tu : U256) (M' : Memory), GuardAt F g x0 →
      (loadedOwner F.start.context g.start.state.world x0).toU256 ≠ 0 →
      BurnPositionAt F g x0 M' p1 tl info tu → R g.start.state.world x0 liq →
      SFunc.RunPrefix cert mid t_425f_c317 ek → mid.start.context = F.start.context →
      mid.start.state.stack = x4 :: p1 :: tl :: x1 :: x2 :: x3 :: o :: info :: liq :: tu :: x0 ::
        ret :: rest →
      mid.start.state.memory.ByteEq M' → FmpOk M' → BurnRecordCleared F x0 mid.start.state.world →
      SAhead F g S C mid ek)
    (fmp : FmpOk M) : Ahead F S C nd ek := by
  refine SAhead.start fun g0 _ => ?_
  dsimp only [t_41c1_c272] at hs
  step_spine_all
  simp only [List.set] at hst
  rcases tload_pc_or hs with last | pcR
  · cases hs with
    | cut hop hpn => exact SpineCut.cut (R := SAhead F g0 S C) hop rfl (by intro h; cases h) hpn
    | next _ _ hpn _ _ => rw [last] at hpn; cases hpn
  generalize hr : nx = r at hs hc hst hm hw pcR ⊢
  refine SAhead.rebase ?_
  have hwR := hw
  refine cpsPre_tload (R := SAhead F r S C) hs hc hst hm hw ?_
  intro nx hs hc hst hm hw
  step_spine_all
  clear * - rules read hS safe k hs hc hst hm hw fmp pcR hwR
  refine SAhead.enterCall (show cert.prog[167]? = some t_32b6_c167 from rfl) hs hc hst hm hw ?_
  intro gN ek' _ gpc hs hc hst hm gw cont
  refine SAhead.rebaseFrom fun locR _ => ?_
  have lockRead : LockReadAt F gN :=
    ⟨r, locR.subset (spine_self_mem r), fun hcode hstart => by rw [pcR hcode hstart]; decide,
      hwR.trans gw.symm⟩
  clear pcR hwR locR
  have gc := hc
  refine guardWalkZ hs hc hst hm gw ?_
  intro mid v M1 same hc hst hm hw pass owner fm1
  have ownerNZ : (loadedOwner F.start.context gN.start.state.world x0).toU256 ≠ 0 := by
    rw [gw]
    exact owner
  clear owner
  have f1 := fm1 fmp
  clear fm1 fmp
  have hs := cont mid same
  clear cont same
  show SAhead F gN S C mid ek
  dsimp only [t_41f1_c272] at hs
  step_spine_all
  refine cpsPre_branch (R := SAhead F gN S C) hs hc hst hm hw ?_ ?_
  · intro nx nz hs hc hst hm hw
    have pc : gN.start.pc = 0x32b6 := by rw [gpc]; decide +kernel
    have v0 : v ≠ 0 := by intro h; rw [h] at nz; exact absurd nz (by decide)
    have key : Bytes.toU256 [10, 237, 214, 189, 225, 14, 58, 162, 173, 236, 9, 43, 2, 163, 227, 232, 5,
        121, 85, 22, 205, 164, 31, 39, 170, 20, 91, 143, 48, 10, 248, 122] = lockKey := by decide +kernel
    have pass' := pass v0
    rw [key] at pass'
    have guard : GuardAt F gN x0 := ⟨pc, gc, by rw [gw]; exact pass', lockRead⟩
    clear * - rules read hS safe k hs hc hst hm hw guard f1 ownerNZ gw
    show SAhead F gN S C nx ek
    dsimp only [t_41f7_c272] at hs
    step_spine_all
    have f1 := fmpOk_carry hm (by first | (fmp_simp; done) | rfl) f1
    refine SAhead.enterCall (show cert.prog[160]? = some t_2669_c160 from rfl) hs hc hst hm hw ?_
    intro nx ek' _ _ hs hc hst hm hw cont
    refine positionV f1 hs hc hst hm hw ?_
    intro mid i0 i1 M2 same hc hst hm f2 world record low high seen key
    rw [← gw] at record key seen
    have pos : BurnPositionAt F gN x0 M2 i1
        ((Bytes.toU256 [2]).signextend (i0 >>> (Bytes.toU256 [8]).toNat)) i0
        ((Bytes.toU256 [2]).signextend (i0 >>> (Bytes.toU256 [32]).toNat)) :=
      ⟨record, rfl, rfl, low, high, seen, key⟩
    have hs := cont mid same
    clear * - rules read hS safe k hs hc hst hm guard f2 ownerNZ pos world gw
    have hw := world.trans gw.symm
    show SAhead F gN S C mid ek
    dsimp only [t_4200_c272] at hs
    step_spine_all
    simp only [List.set] at hst
    have f2 := fmpOk_carry hm (by first | (fmp_simp; done) | rfl) f2
    refine SAhead.enterCall (show cert.prog[161]? = some t_2e68_c161 from rfl) hs hc hst hm hw ?_
    intro nx ek' _ _ hs hc hst hm hw cont
    rcases read guard pos f2 hs hc hst hm hw with done | ⟨dest, v, retEq, stack, value⟩
    · exact done
    refine liquidityS rules safe f2 hs hc hst hm hw ?_
    intro mid l0 M3 same hc hst hm f3 kept
    have destEq : dest = mid := Option.some.inj (retEq.symm.trans same)
    subst dest
    have value : R gN.start.state.world x0 ((Nat.toU256 (2 ^ 128 - 1)).and l0) :=
      (List.cons.inj (stack.symm.trans hst)).1 ▸ value
    have pos := pos.keep kept
    have hs := cont mid same
    clear * - rules value hS safe k hs hc hst hm guard f3 ownerNZ pos
    show SAhead F gN S C mid ek
    dsimp only [t_4222_c272] at hs
    obtain ⟨W2, hw⟩ : ∃ W2, mid.start.state.world = W2 := ⟨_, rfl⟩
    step_spine_all
    refine cpsPre_jump (show cert.prog[303]? = some t_4237_c303 from rfl) hs hc hst hm hw ?_
    intro nx hs hc hst hm hw
    dsimp only [t_4237_c303] at hs
    step_spine_all
    simp only [List.set] at hst
    have f3 := fmpOk_carry hm (by first | (fmp_simp; done) | rfl) f3
    clear * - rules value hS safe k hs hc hst hm hw guard f3 ownerNZ pos
    refine SAhead.enterCall (show cert.prog[137]? = some t_2648_c137 from rfl) hs hc hst hm hw ?_
    intro nx ek' _ _ hs hc hst hm hw cont
    refine ownerReadSZ hs hc hst hm hw ?_
    intro mid M1 same hc hst hm hw seen2 _ fm kept
    have pos := pos.keep kept
    have hs := cont mid same
    have f4 := fm f3
    show SAhead F gN S C mid ek
    dsimp only [t_4241_c303] at hs
    clear * - rules value hS safe k hs hc hst hm hw guard f4 ownerNZ pos
    iterate 12 step_spine
    simp only [List.set] at hst
    apply SAhead.mappingHash hs hc hst hm hw (readMapping _ _ _)
    intro nx hs hc hst hm hw seen9
    have pos := pos.keep (M' := (M1.write (Bytes.toU256 []).toNat x0.toBytes).write
      (Bytes.toU256 [32]).toNat (Bytes.toU256 [9]).toBytes)
      ((AllocatedMemoryKept.scratch (by decide)).trans (AllocatedMemoryKept.scratch (by decide)))
    have f4 := fmpOk_carry hm (by first | (fmp_simp; done) | rfl) f4
    clear * - rules value hS safe k hs hc hst hm hw guard seen9 f4 ownerNZ pos
    show SAhead F gN S C nx ek
    step_spine_all
    refine cpsPre_jump (show cert.prog[317]? = some t_4255_c317 from rfl) hs hc hst hm hw ?_
    intro nx hs hc hst hm hw
    dsimp only [t_4255_c317] at hs
    step_spine
    simp only [List.set] at hst
    refine ToBoundary.ahead (Q := BurnBoundary F gN x0 x4 R) ?_
    refine ToBoundary.store hs (fun loc pre reached _ => hS _ (Or.inr ⟨gN, guard, loc, pre,
      Or.inl ⟨seen9, ?_, ?_⟩⟩) ⟨gN, guard, ownerNZ, loc, pre, reached⟩) ?_
    · simp only [SStoreKey, hst, List.headD_cons]
      rfl
    · simp only [SStoreVal, hst, List.tail_cons, List.headD_cons]
      rfl
    intro nx hpn run hs
    obtain ⟨hst, hm', -, written, -, -, -⟩ := step_sstore_world hst run
    rw [hc] at written
    have cleared : BurnRecordCleared F x0 nx.start.state.world := fun _ => by
      rw [show (Bytes.toU256 [9] : U256) = 9 from rfl] at written
      exact written
    have hc : nx.start.context = F.start.context := (parentNext_context hpn).1.trans hc
    have hm : nx.start.state.memory.ByteEq _ := byteEq_of_eq hm' hm
    generalize hw : nx.start.state.world = W3 at cleared
    clear * - rules value hS safe k hs hc hst hm hw guard f4 ownerNZ pos cleared
    show ToBoundary F gN S C (BurnBoundary F gN x0 x4 R) nx ek
    step_spine_all
    have f4 := fmpOk_carry hm (by first | (fmp_simp; done) | rfl) f4
    refine cpsPre_enterCall (R := ToBoundary F gN S C (BurnBoundary F gN x0 x4 R)) (fun _ _ _ h => h)
      (show cert.prog[320]? = some t_4faa_c320 from rfl) hs hc hst hm hw ?_
    intro nx ek' hs hc hst hm hw cont
    refine burnTokenS guard cleared (fun x loc pre reached store => hS x store ⟨gN, guard, ownerNZ, loc, pre, reached⟩)
      hs hc hst hm hw ?_
    intro mid M5 same hc hst hm f5 kept clearedM
    refine ToBoundary.done ?_ ?_
    · exact k gN mid _ _ _ _ _ _ _ guard ownerNZ (pos.keep kept) value (cont mid same) hc hst hm (f5 f4) clearedM
    · exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, pos.keep kept, value, cont mid same, hc,
        hst, hm, f5 f4⟩
  · intro nx _ hs _ _ _ _
    exact SAhead.closed quiet_checked closed_checked hs (by decide +kernel)


/-- Forget the future boundary when only the value is needed. -/
theorem burnFrontWith {R : World → U256 → U256 → Prop} (read : BurnRead F S C R)
    (rules : F.start.context.block.rules.stateGas = none)
    {x0 : U256} (hS : ∀ x, BurnStoreOf F x0 x → S x) (safe : SendsSafe C)
    {ek : Option Frame.Run.Node} {M : Memory} {W : World} {x1 x2 x3 x4 ret : U256}
    {rest : List U256}
    (hs : SFunc.RunPrefix cert nd t_41c1_c272 ek) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = x0 :: x1 :: x2 :: x3 :: x4 :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (k : ∀ g mid (p1 tl o info liq tu : U256) (M' : Memory), GuardAt F g x0 →
      (loadedOwner F.start.context g.start.state.world x0).toU256 ≠ 0 →
      BurnPositionAt F g x0 M' p1 tl info tu → R g.start.state.world x0 liq →
      SFunc.RunPrefix cert mid t_425f_c317 ek → mid.start.context = F.start.context →
      mid.start.state.stack = x4 :: p1 :: tl :: x1 :: x2 :: x3 :: o :: info :: liq :: tu :: x0 ::
        ret :: rest →
      mid.start.state.memory.ByteEq M' → FmpOk M' → BurnRecordCleared F x0 mid.start.state.world →
      SAhead F g S C mid ek)
    (fmp : FmpOk M) : Ahead F S C nd ek :=
  burnFrontOrdered (R := R) read rules (fun x store _ => hS x store) safe hs hc hst hm hw k fmp

/-- The original position walk forgets only the returned liquidity. -/
theorem burnFrontAt (rules : F.start.context.block.rules.stateGas = none)
    {x0 : U256} (hS : ∀ x, BurnStoreOf F x0 x → S x) (safe : SendsSafe C)
    {ek : Option Frame.Run.Node} {M : Memory} {W : World} {x1 x2 x3 x4 ret : U256}
    {rest : List U256}
    (hs : SFunc.RunPrefix cert nd t_41c1_c272 ek) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = x0 :: x1 :: x2 :: x3 :: x4 :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (k : ∀ g mid (p1 tl o info liq tu : U256) (M' : Memory), GuardAt F g x0 →
      (loadedOwner F.start.context g.start.state.world x0).toU256 ≠ 0 →
      BurnPositionAt F g x0 M' p1 tl info tu →
      SFunc.RunPrefix cert mid t_425f_c317 ek → mid.start.context = F.start.context →
      mid.start.state.stack = x4 :: p1 :: tl :: x1 :: x2 :: x3 :: o :: info :: liq :: tu :: x0 ::
        ret :: rest →
      mid.start.state.memory.ByteEq M' → FmpOk M' → BurnRecordCleared F x0 mid.start.state.world →
      SAhead F g S C mid ek)
    (fmp : FmpOk M) : Ahead F S C nd ek :=
  burnFrontWith (R := fun _ _ _ => True) (burnRead_any (S := S) rules safe) rules hS safe hs hc hst hm hw
    (fun g mid p1 tl o info liq tu M' guard owner pos _ =>
      k g mid p1 tl o info liq tu M' guard owner pos) fmp

/-- **The burn's front stretch** (`burnFrontAt`, every store a `BurnStore`). -/
theorem burnFront (rules : F.start.context.block.rules.stateGas = none)
    (hS : ∀ x, BurnStore F x → S x) (safe : SendsSafe C)
    {ek : Option Frame.Run.Node} {M : Memory} {W : World} {x0 x1 x2 x3 x4 ret : U256}
    {rest : List U256}
    (hs : SFunc.RunPrefix cert nd t_41c1_c272 ek) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = x0 :: x1 :: x2 :: x3 :: x4 :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (k : ∀ g mid (p1 tl o info liq tu : U256) (M' : Memory), GuardAt F g x0 →
      SFunc.RunPrefix cert mid t_425f_c317 ek → mid.start.context = F.start.context →
      mid.start.state.stack = x4 :: p1 :: tl :: x1 :: x2 :: x3 :: o :: info :: liq :: tu :: x0 ::
        ret :: rest →
      mid.start.state.memory.ByteEq M' → FmpOk M' → BurnRecordCleared F x0 mid.start.state.world →
      SAhead F g S C mid ek)
    (fmp : FmpOk M) : Ahead F S C nd ek :=
  burnFrontAt rules (fun x h => hS x (BurnStore.of h)) safe hs hc hst hm hw
    (fun g mid p1 tl o info liq tu M' guard _ _ hs hc hst hm f cleared =>
      k g mid p1 tl o info liq tu M' guard hs hc hst hm f cleared) fmp

end Blanc.Lift.UniswapV4.PositionManager.HandlerBurn
