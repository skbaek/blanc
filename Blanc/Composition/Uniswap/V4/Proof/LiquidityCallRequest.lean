import Blanc.Composition.Uniswap.V4.Proof.SlippageRequest

/-! # The action frame asks the manager to modify liquidity at most once

Goal `blanc-uniswap-line-v1`, the `AsksOnce` clause of the addition and removal headlines. In a
frame of the position manager entered with a request `pay.before ++ a :: pay.after` whose payment
only settles and whose one other action `a` is an increase, a decrease or a mint, any two
`modifyLiquidity` spawns on the frame's spine are the same node (`request_modifyOnce`).

The action loop is walked with one obligation per round (`HandlerEntry.loopWalkAtI`): up to and
including the round of `a` (index `pay.before.length`) the obligation is `Last F` (a
`modifyLiquidity` spawn is followed by no other), after it `NoMod` (no spawn carries
`modifyLiquidity`). The settling rounds meet either by their static bodies (`SendsSafe`). The round
of `a` is a two-obligation walk (`BodySpec2 F _ (Last F) NoMod`): its handler's own call meets
`Last F` by the transport its walk hands it (the handler's tail, then the rest of the frame,
walked in `Ahead F _ NoMod`), every other spawn of the round carries a notification.
-/

namespace Blanc.V4.Proof.LiquidityCallRequest

open Jaune Blanc.Chain Blanc.V4 Blanc.V4.Headline Blanc.Lift
open Blanc.Lift.UniswapV4.PositionManager (cert cert_check t_0000_c0 t_4a0e_c265 t_4b63_c262 t_478a_c268)
open Blanc.Lift.UniswapV4.PositionManager.HandlerEntry (BodySpec BodySpec2 ActionSpecsAtH2 actionCode
  paramOff Ahead.mono_spawn)
open Blanc.Lift.UniswapV4.PositionManager.CallbackActions (callbackData callbackCount callbackParams)
open Blanc.Lift.UniswapV4.PositionManager.ShellLoop (wuActions wuCount wuParams)
open Blanc.Lift.UniswapV4.PositionManager.HandlerKit (SendsSafe)
open Blanc.Lift.UniswapV4.PositionManager.ActionBodies
  (body0b body0d body0e body11 body12 body13 body14 body15 body16)
open Blanc.V4.Proof.SlippageRequest (code_toNat)

/-! ### The obligations -/

/-- **The spawn does not carry `modifyLiquidity`.** -/
def NoMod (_ : Frame.Run.Node) (s : Spawn) : Prop :=
  calldataSelector s.child.message.context.calldata ≠ selModifyLiquidity

/-- **A `modifyLiquidity` spawn is the frame's last**: from the next node on, no spawn of `F`'s
spine carries it. -/
def Last (F x : Frame.Run.Node) (s : Spawn) : Prop :=
  calldataSelector s.child.message.context.calldata = selModifyLiquidity →
    ∀ nx, x.parentNext = some nx → Ahead F (fun _ => True) NoMod nx none

theorem last_of_noMod {F x : Frame.Run.Node} {s : Spawn} (h : NoMod x s) : Last F x s :=
  fun sel => (h sel).elim

/-- Data whose first byte is not `0x5a` does not carry `modifyLiquidity`. -/
theorem noMod_of_head {x : Frame.Run.Node} {s : Spawn}
    (h : s.child.message.context.calldata.headD 0 ≠ 0x5a) : NoMod x s := by
  intro sel
  have modify : selModifyLiquidity = (Bytes.toU256 [0x5a, 0x6b, 0xcf, 0xda]).toNat := by decide +kernel
  rw [modify] at sel
  exact calldataSelector_ne_of_head rfl h sel

theorem noMod_sendsSafe : SendsSafe NoMod := fun _ _ _ h5a _ _ => noMod_of_head h5a

theorem last_sendsSafe {F : Frame.Run.Node} : SendsSafe (Last F) :=
  fun _ _ _ h5a _ _ => last_of_noMod (noMod_of_head h5a)

/-- A notification's data (first byte `0xd8`) does not carry `modifyLiquidity`. -/
theorem noMod_d8 : ∀ x s, nodeSpawn x = some s → s.child.message.context.calldata.headD 0 = 0xd8 →
    NoMod x s := fun _ _ _ h => noMod_of_head (by rw [h]; decide)

/-! ### Two-obligation walks -/

/-- **A two-obligation walk under weaker obligations**: a stronger conclusion obligation, a weaker
continuation obligation and a stronger premise. -/
theorem bodySpec2_conv {F : Frame.Run.Node} {S : Frame.Run.Node → Prop}
    {C C' D D' : Frame.Run.Node → Spawn → Prop} {body : SFunc} {n : Nat} {P Q : List U256 → Prop}
    (hP : ∀ args, P args → Q args) (hC : ∀ x s, C x s → D x s) (hC' : ∀ x s, D' x s → C' x s)
    (spec : BodySpec2 F S C C' body n Q) : BodySpec2 F S D D' body n P :=
  fun nd ek M args ret rest len pre fmp hs hc hst hm k =>
    Ahead.mono_spawn hC (spec nd ek M args ret rest len (hP _ pre) fmp hs hc hst hm
      fun mid M' same hc hst hm f => Ahead.mono_spawn hC' (k mid M' same hc hst hm f))

section

variable {F : Frame.Run.Node}

/-- **The increase handler from `Last` to `NoMod`**: its manager call is the last (`increaseWalkG`
walks the rest of the frame from the call's next node in `Ahead _ NoMod`). -/
theorem increaseSpec2 (rules : F.start.context.block.rules.stateGas = none) :
    BodySpec2 F (fun _ => True) (Last F) NoMod t_4b63_c262 6 fun args =>
      (args.getLastD 0).toNat < 2 ^ 64 := by
  intro nd ek M args ret rest len pre fmp hs hc hst hm k
  match args, len, pre, hst with
  | [x0, x1, x2, x3, x4, x5], _, pre, hst =>
    exact Blanc.Lift.UniswapV4.PositionManager.HandlerSlippageWalks.increaseWalkG rules
      (fun _ _ _ _ _ _ _ _ _ _ _ _ _ T _ nx next => T NoMod _ noMod_d8 k nx next)
      (fun x s sp h => last_of_noMod (noMod_d8 x s sp h)) fmp pre hs hc hst hm rfl
      fun mid M' same hc hst hm f _ => Ahead.mono_spawn (fun _ _ => last_of_noMod) (k mid M' same hc hst hm f)

/-- **The decrease handler from `Last` to `NoMod`** (`decreaseWalkG`). -/
theorem decreaseSpec2 (rules : F.start.context.block.rules.stateGas = none) :
    BodySpec2 F (fun _ => True) (Last F) NoMod t_4a0e_c265 6 fun args =>
      (args.getLastD 0).toNat < 2 ^ 64 := by
  intro nd ek M args ret rest len pre fmp hs hc hst hm k
  match args, len, pre, hst with
  | [x0, x1, x2, x3, x4, x5], _, pre, hst =>
    exact Blanc.Lift.UniswapV4.PositionManager.HandlerSlippageWalks.decreaseWalkG rules
      (fun _ _ _ _ _ _ _ _ _ _ _ _ _ T _ nx next => T NoMod _ noMod_d8 k nx next)
      (fun x s sp h => last_of_noMod (noMod_d8 x s sp h)) fmp pre hs hc hst hm rfl
      fun mid M' same hc hst hm f _ => Ahead.mono_spawn (fun _ _ => last_of_noMod) (k mid M' same hc hst hm f)

/-- **The mint from `Last` to `NoMod`** (`mintFront`, then `mintCallG`). -/
theorem mintSpec2 (rules : F.start.context.block.rules.stateGas = none) :
    BodySpec2 F (fun _ => True) (Last F) NoMod t_478a_c268 9 fun args =>
      (args.getLastD 0).toNat < 2 ^ 64 := by
  intro nd ek M args ret rest hlen pre fmp hs hc hst hm k
  match args, hlen, pre, hst with
  | [a0, a1, a2, a3, a4, a5, a6, a7, a8], _, pre, hst =>
    exact Blanc.Lift.UniswapV4.PositionManager.HandlerMint.mintFront (fun _ _ => trivial) hs hc hst hm rfl
      fmp fun _ _ _ _ _ _ _ _ _ hs hc hst hm hw f low =>
        Blanc.Lift.UniswapV4.PositionManager.HandlerMintCall.mintCallG rules
          (fun _ _ _ _ _ _ _ _ _ _ _ _ _ T _ nx next => T NoMod _ noMod_d8 k nx next)
          pre low f hs hc hst hm hw fun mid M' same hc hst hm f =>
            Ahead.mono_spawn (fun _ _ => last_of_noMod) (k mid M' same hc hst hm f)

end

/-! ### The rounds -/

/-- **Round `r`'s obligation** for a request whose liquidity action is round `n`: `Last` up to and
including round `n`, `NoMod` after. -/
def RoundC (F : Frame.Run.Node) (n r : Nat) (x : Frame.Run.Node) (s : Spawn) : Prop :=
  if r ≤ n then Last F x s else NoMod x s

/-- **What the loop must know of round `r`**: its code is that of the request's action `r`. -/
def RoundOk (acts : List PosmAction) (r : Nat) (c _p : U256) : Prop :=
  ∃ act, acts[r]? = some act ∧ c = Nat.toU256 act.code.toNat

theorem roundC_of_noMod {F x : Frame.Run.Node} {s : Spawn} {n r : Nat} (h : NoMod x s) :
    RoundC F n r x s := by
  unfold RoundC
  split
  · exact last_of_noMod h
  · exact h

theorem roundC_succ {F : Frame.Run.Node} {n r : Nat} :
    ∀ x s, RoundC F n (r + 1) x s → RoundC F n r x s := by
  intro x s h
  unfold RoundC at h ⊢
  by_cases h1 : r + 1 ≤ n
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h1)] at h
    rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
    exact h
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h1)] at h
    exact roundC_of_noMod h

theorem roundC_zero {F x : Frame.Run.Node} {s : Spawn} {n : Nat} (h : RoundC F n 0 x s) :
    Last F x s := by
  unfold RoundC at h
  rw [ite_eq_left_of_eq_true _ _ (eq_true (Nat.zero_le n))] at h
  exact h

theorem roundC_self {F : Frame.Run.Node} {n : Nat} : ∀ x s, Last F x s → RoundC F n n x s := by
  intro x s h
  unfold RoundC
  rw [ite_eq_left_of_eq_true _ _ (eq_true (Nat.le_refl n))]
  exact h

theorem roundC_self_succ {F : Frame.Run.Node} {n : Nat} :
    ∀ x s, RoundC F n (n + 1) x s → NoMod x s := by
  intro x s h
  unfold RoundC at h
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))] at h
  exact h

theorem roundC_sendsSafe {F : Frame.Run.Node} {n r : Nat} : SendsSafe (RoundC F n r) :=
  fun _ _ _ h5a _ _ => roundC_of_noMod (noMod_of_head h5a)

/-- **In a request `pay.before ++ a :: pay.after` whose payment only settles, an action with code
at most `0x05` is round `pay.before.length`, the action `a`.** -/
theorem round_low {pay : Payment} (settles : pay.Settles) {a : PosmAction} {r : Nat} {act : PosmAction}
    (get : (pay.before ++ a :: pay.after)[r]? = some act) (low : act.code.toNat ≤ 0x05) :
    r = pay.before.length ∧ act = a := by
  have notSettles : ¬ act.Settles := by
    intro st
    have := st.1
    rw [UInt8.le_iff_toNat_le_toNat] at this
    have e : (0x0b : UInt8).toNat = 11 := rfl
    omega
  rcases Nat.lt_trichotomy r pay.before.length with lt | eq | gt
  · rw [List.getElem?_append_left lt] at get
    exact (notSettles (settles.1 act (List.mem_of_getElem? get))).elim
  · subst eq
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero] at get
    exact ⟨rfl, (Option.some.inj get).symm⟩
  · rw [List.getElem?_append_right (Nat.le_of_lt gt)] at get
    obtain ⟨k, hk⟩ : ∃ k, r - pay.before.length = k + 1 := ⟨r - pay.before.length - 1, by omega⟩
    rw [hk, List.getElem?_cons_succ] at get
    exact (notSettles (settles.2 act (List.mem_of_getElem? get))).elim

/-- **Every round's walk**, `Last` to `Last` before the liquidity action, `Last` to `NoMod` at it,
`NoMod` to `NoMod` after. -/
theorem roundSpecs {F : Frame.Run.Node} (frame : PosmFrame F) {pay : Payment} (settles : pay.Settles)
    {a : PosmAction} (low : a.code.toNat ≤ 0x02) (r : Nat) :
    ActionSpecsAtH2 F (fun _ => True) (RoundC F pay.before.length r) (RoundC F pay.before.length (r + 1))
      (RoundOk (pay.before ++ a :: pay.after) r) :=
  have rules := frame.noStateGas
  have liq : ∀ {k : Nat} {p : U256}, k ≤ 0x05 → k < 256 → RoundOk (pay.before ++ a :: pay.after) r (Nat.toU256 k) p →
      r = pay.before.length ∧ k ≤ 0x02 := fun {k p} hk k256 ⟨act, get, code⟩ => by
    have c := code_toNat k256 code
    obtain ⟨e, rfl⟩ := round_low settles get (by omega)
    exact ⟨e, by omega⟩
  have hd : ∀ {args : List U256} {cd : Bytes} {p : U256},
      Blanc.Lift.UniswapV4.PositionManager.HandlerEntry.IncDecArgsH cd p args → (args.getLastD 0).toNat < 2 ^ 64 :=
    fun h => by obtain ⟨_, _, lt, rfl⟩ := h.weak; exact lt
  have hm : ∀ {args : List U256} {cd : Bytes} {p : U256},
      Blanc.Lift.UniswapV4.PositionManager.HandlerEntry.MintArgsH cd p args → (args.getLastD 0).toNat < 2 ^ 64 :=
    fun h => by obtain ⟨_, _, _, lt, rfl⟩ := h.weak; exact lt
  { increase := fun _ h => by
      obtain ⟨rfl, -⟩ := liq (k := 0x00) (by decide) (by decide) h
      exact bodySpec2_conv (fun _ h => hd h) roundC_self roundC_self_succ (increaseSpec2 rules)
    decrease := fun _ h => by
      obtain ⟨rfl, -⟩ := liq (k := 0x01) (by decide) (by decide) h
      exact bodySpec2_conv (fun _ h => hd h) roundC_self roundC_self_succ (decreaseSpec2 rules)
    mint := fun _ h => by
      obtain ⟨rfl, -⟩ := liq (k := 0x02) (by decide) (by decide) h
      exact bodySpec2_conv (fun _ h => hm h) roundC_self roundC_self_succ (mintSpec2 rules)
    burn := fun _ h => absurd (liq (k := 0x03) (by decide) (by decide) h).2 (by decide)
    increaseDeltas := fun _ h => absurd (liq (k := 0x04) (by decide) (by decide) h).2 (by decide)
    mintDeltas := fun _ h => absurd (liq (k := 0x05) (by decide) (by decide) h).2 (by decide)
    settle := fun _ _ _ => BodySpec2.mono ((body0b rules roundC_sendsSafe).mono fun _ _ => trivial) roundC_succ
    settlePair := fun _ _ _ => BodySpec2.mono ((body0d rules roundC_sendsSafe).mono fun _ _ => trivial) roundC_succ
    take := fun _ _ _ => BodySpec2.mono ((body0e rules roundC_sendsSafe).mono fun _ _ => trivial) roundC_succ
    takePair := fun _ _ _ => BodySpec2.mono ((body11 rules roundC_sendsSafe).mono fun _ _ => trivial) roundC_succ
    closeCurrency := fun _ _ _ =>
      BodySpec2.mono ((body12 rules roundC_sendsSafe).mono fun _ _ => trivial) roundC_succ
    clearOrTake := fun _ _ _ =>
      BodySpec2.mono ((body13 rules roundC_sendsSafe).mono fun _ _ => trivial) roundC_succ
    sweep := fun _ _ _ => BodySpec2.mono ((body14 rules roundC_sendsSafe).mono fun _ _ => trivial) roundC_succ
    wrap := fun _ _ _ => BodySpec2.mono ((body15 rules roundC_sendsSafe).mono fun _ _ => trivial) roundC_succ
    unwrap := fun _ _ _ => BodySpec2.mono ((body16 rules roundC_sendsSafe).mono fun _ _ => trivial) roundC_succ }

/-! ### The frames -/

theorem withoutUnlock_last {F : Frame.Run.Node} (frame : PosmFrame F) (sized : FrameSized F)
    {pay : Payment} (settles : pay.Settles) {a : PosmAction} (low : a.code.toNat ≤ 0x02)
    (e : F.start.context.calldata = actionsRequest .withoutUnlock (pay.before ++ a :: pay.after))
    (short : F.start.context.calldata.length < 2 ^ 32) :
    ∀ x ∈ Frame.Run.spine F.run, ∀ s, nodeSpawn x = some s → Last F x s := by
  have sel : entrySelector F = 0x4afe393c := by
    unfold entrySelector
    rw [e, actionsRequest,
      calldataSelector_append_four (by simp only [List.length_drop, wordOf, U256.length_toBytes])]
    decide +kernel
  have word := Blanc.Lift.UniswapV4.PoolManager.calldataWord_shr_of_selector sel (by decide)
  rw [show (0x4afe393c : Nat).toU256 =
    Blanc.Lift.UniswapV4.PositionManager.ShellLock.Shell.selector .withoutUnlock by
      decide +kernel] at word
  have four := Blanc.Lift.UniswapV4.PositionManager.ShellLock.four_le_length
    (S := [0x4a, 0xfe, 0x39, 0x3c]) rfl (by decide) (sel.trans (by decide +kernel))
  have ok : ∀ j : U256, j.toNat < (wuCount F.start.context.calldata).toNat →
      RoundOk (pay.before ++ a :: pay.after) j.toNat (actionCode F.start.context.calldata
        (wuActions F.start.context.calldata) j) (paramOff F.start.context.calldata
          (wuParams F.start.context.calldata) j) := by
    intro j lt
    rw [e] at lt ⊢
    obtain ⟨hj, code, -⟩ := withoutUnlock_slices _ (by rw [← e]; exact short) j lt
    exact ⟨_, List.getElem?_eq_getElem hj, code⟩
  obtain ⟨tree, found, spine⟩ := lift_prefix_node cert_check frame.code frame.entered.pc
  cases Option.some.inj (found.symm.trans (show cert.prog[0]? = some t_0000_c0 from rfl))
  have memory : F.start.state.memory.ByteEq Memory.empty :=
    frame.entered.memory ▸ Memory.ByteEq.refl _
  intro x hx s sp
  exact roundC_zero ((Blanc.Lift.UniswapV4.PositionManager.ShellLoop.withoutUnlockFrameAtI
    (roundSpecs frame settles low) ok word four sized.1 spine rfl frame.entered.stack memory rfl
    List.suffix_rfl x hx).2 s sp)

theorem callback_last {F : Frame.Run.Node} (frame : PosmFrame F) (sized : FrameSized F)
    {pay : Payment} (settles : pay.Settles) {a : PosmAction} (low : a.code.toNat ≤ 0x02)
    (e : F.start.context.calldata = callbackRequest (pay.before ++ a :: pay.after))
    (short : F.start.context.calldata.length < 2 ^ 32) :
    ∀ x ∈ Frame.Run.spine F.run, ∀ s, nodeSpawn x = some s → Last F x s := by
  have sel : entrySelector F = 0x91dd7346 := by
    unfold entrySelector
    rw [e, callbackRequest, List.append_assoc,
      calldataSelector_append_four (by simp only [List.length_drop, wordOf, U256.length_toBytes])]
    decide +kernel
  have word := Blanc.Lift.UniswapV4.PoolManager.calldataWord_shr_of_selector sel (by decide)
  rw [show (0x91dd7346 : Nat).toU256 = Bytes.toU256 [0x91, 0xdd, 0x73, 0x46] by
    decide +kernel] at word
  have four := Blanc.Lift.UniswapV4.PositionManager.ShellLock.four_le_length
    (S := [0x91, 0xdd, 0x73, 0x46]) rfl (by decide) (sel.trans (by decide +kernel))
  have ok : ∀ j : U256, j.toNat < (callbackCount F.start.context.calldata).toNat →
      RoundOk (pay.before ++ a :: pay.after) j.toNat (actionCode F.start.context.calldata
        (callbackData F.start.context.calldata + Bytes.toU256 [96]) j) (paramOff F.start.context.calldata
          (callbackParams F.start.context.calldata) j) := by
    intro j lt
    rw [e] at lt ⊢
    obtain ⟨hj, code, -⟩ := callback_slices _ (by rw [← e]; exact short) j lt
    exact ⟨_, List.getElem?_eq_getElem hj, code⟩
  obtain ⟨tree, found, spine⟩ := lift_prefix_node cert_check frame.code frame.entered.pc
  cases Option.some.inj (found.symm.trans (show cert.prog[0]? = some t_0000_c0 from rfl))
  have memory : F.start.state.memory.ByteEq Memory.empty :=
    frame.entered.memory ▸ Memory.ByteEq.refl _
  intro x hx s sp
  exact roundC_zero ((Blanc.Lift.UniswapV4.PositionManager.CallbackActions.callbackFrameOkAtI
    (roundSpecs frame settles low) ok word four sized.1 spine rfl frame.entered.stack memory rfl
    List.suffix_rfl x hx).2 s sp)

/-! ### At most one call -/

/-- A `modifyLiquidity` spawn that is the last is the only one on its spine. -/
theorem eq_of_last {F x x' : Frame.Run.Node} {s s' : Spawn}
    (hx : Frame.Run.spine x.run <:+ Frame.Run.spine F.run) (last : Last F x s)
    (sel : calldataSelector s.child.message.context.calldata = selModifyLiquidity)
    (mem : x' ∈ Frame.Run.spine x.run) (sp' : nodeSpawn x' = some s')
    (sel' : calldataSelector s'.child.message.context.calldata = selModifyLiquidity) : x = x' := by
  by_contra ne
  cases h : x.parentNext with
  | none =>
    rw [spine_of_parentNext_none h] at mem
    exact ne (List.mem_singleton.mp mem).symm
  | some nx =>
    rw [spine_of_parentNext_some h] at mem hx
    have m := (List.mem_cons.mp mem).resolve_left (Ne.symm ne)
    exact ((last sel nx h) ((List.suffix_cons _ _).trans hx) x' m).2 s' sp' sel'

/-- **The action frame asks the manager to modify liquidity at most once.** In a frame of the
position manager entered with a request `pay.before ++ a :: pay.after` (`modifyLiquidities`,
`modifyLiquiditiesWithoutUnlock` or `unlockCallback`) whose payment only settles and whose action
`a` is an increase, a decrease or a mint (code at most `0x02`), any two `modifyLiquidity` spawns on
the frame's spine are the same node. `short` bounds the frame's own call data. Entered with
`modifyLiquidities` the frame makes no such call (`modify_spawn_head`). -/
theorem request_modifyOnce {F : Frame.Run.Node} (frame : PosmFrame F) (sized : FrameSized F)
    (entry : Headline.Entry) {pay : Payment} (settles : pay.Settles) {a : PosmAction}
    (low : a.code.toNat ≤ 0x02)
    (data : F.start.context.calldata = actionsRequest entry (pay.before ++ a :: pay.after) ∨
      F.start.context.calldata = callbackRequest (pay.before ++ a :: pay.after))
    (short : F.start.context.calldata.length < 2 ^ 32) :
    ∀ x ∈ Frame.Run.spine F.run, ∀ x' ∈ Frame.Run.spine F.run, ∀ s s',
      nodeSpawn x = some s → nodeSpawn x' = some s' →
      calldataSelector s.child.message.context.calldata = selModifyLiquidity →
      calldataSelector s'.child.message.context.calldata = selModifyLiquidity → x = x' := by
  have last : ∀ x ∈ Frame.Run.spine F.run, ∀ s, nodeSpawn x = some s → Last F x s := by
    rcases data with e | e
    · cases entry with
      | unlocking deadline =>
        have selE : entrySelector F = selModifyLiquidities := by
          unfold entrySelector
          rw [e, actionsRequest, List.append_assoc, List.append_assoc,
            calldataSelector_append_four (by simp only [List.length_drop, wordOf, U256.length_toBytes])]
          decide +kernel
        intro x hx s sp
        exact last_of_noMod (noMod_of_head (by rw [modify_spawn_head selE frame sized x hx s sp]; decide))
      | withoutUnlock => exact withoutUnlock_last frame sized settles low e short
    · exact callback_last frame sized settles low e short
  intro x hx x' hx' s s' sp sp' sel sel'
  have sx := spine_suffix_of_mem hx
  have sx' := spine_suffix_of_mem hx'
  rcases List.suffix_or_suffix_of_suffix sx sx' with h | h
  · exact (eq_of_last sx' (last x' hx' s' sp') sel' (h.subset (spine_self_mem x)) sp sel).symm
  · exact eq_of_last sx (last x hx s sp) sel (h.subset (spine_self_mem x')) sp' sel'

end Blanc.V4.Proof.LiquidityCallRequest
