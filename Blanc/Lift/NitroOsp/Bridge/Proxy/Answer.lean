import Blanc.Lift.NitroOsp.Bridge.Impl.Answer
import Blanc.Lift.NitroOsp.Bridge.Proxy.Walk

/-!
# What the Bridge answers to a getter

The proxy hands the call on to its implementation, which runs in the proxy's storage, and returns
what comes back. `Proxy.finished` says what a run that finished returned, at any gas and for any
caller; `Proxy.finishes` says when a run finishes.
-/

namespace Blanc.Lift.NitroOsp.Bridge.Proxy

open Jaune Blanc.Lift
open Blanc.Nitro (Inbox)

variable {ctx : CallContext} {W : World}

/-- A frame that is about to run the Bridge for record `x` of an inbox, with the implementation in
place. -/
structure Asked (ctx : CallContext) (W : World) (i : Inbox) (x : U256) : Prop where
  runtime : ctx.code = code
  fork : WalkRules ctx.block.fork
  size : ctx.calldata.length = 36
  sel : Bytes.toU256 (ctx.calldata.sliceD (U256.toNat 0) 32 0) >>> (0xe0 : U256).toNat =
    getterSelector i
  arg : Bytes.toU256 (ctx.calldata.sliceD (U256.toNat 4) 32 0) = x
  direct : (Jaune.State.get W.state (implementation W ctx.recipient)).code = Bridge.Impl.code
  ordinary : ¬ ctx.block.rules.isPrecompile (implementation W ctx.recipient)

private theorem reverts {n pc : Nat} (hc : ctx.code = code)
    (h : failsAt (getOpT 12 codeTrie.bytes) n pc = true) (s : Frame.State) :
    Fails ⟨pc, ctx, s⟩ :=
  fails_of_failsAt (getOpT_eq codeTrie) hc n pc h s

/-- What is on the stack under the operands of the `DELEGATECALL`. -/
def saved (ctx : CallContext) (W : World) (i : Inbox) : List U256 :=
  [(implementation W ctx.recipient).toU256, 0x116, 0x5b, getterSelector i]

/-- The frame is at its `DELEGATECALL`, after 4,678 gas when storage is cold. -/
def AtCall (W : World) (ctx : CallContext) (i : Inbox) (G : Nat) (r : Frame.Running) : Prop :=
  ∃ s G', r = ⟨0x352, ctx, s⟩ ∧ G ≤ G' ∧ G' ≤ G + 4000 ∧
    Sh W s ((G' - 4678).toU256 :: (implementation W ctx.recipient).toU256 :: 0 :: 0x24 :: 0 :: 0 ::
      saved ctx W i) (request ctx) G' 4678

/-- Another caller than the admin gets to the implementation; the admin gets a revert. -/
theorem walk {i : Inbox} {x : U256} {s : Frame.State} {G : Nat} (A : Asked ctx W i x)
    (h : Sh W s [] Memory.empty G 0) :
    Reach ⟨0, ctx, s⟩ fun r =>
      (Fails r ∧ (G < 4678 ∨ ctx.caller = admin W ctx.recipient)) ∨ AtCall W ctx i G r := by
  have hc := A.runtime
  have hf := A.fork
  have L : Lose (fun r => (Fails r ∧ (G < 4678 ∨ ctx.caller = admin W ctx.recipient)) ∨
      AtCall W ctx i G r) 4678 G := fun lt r f => .inl ⟨f, .inl lt⟩
  refine start hc hf A.size A.sel L h fun _ h => dispatch hc L h fun _ h =>
    readAdmin hc hf L h fun _ G₁ lo₁ hi₁ L h => ?_
  by_cases other : ctx.caller = admin W ctx.recipient
  · pay_bin 0x2b7 .eq 1 (ite_eq_left (congrArg Address.toU256 other)) 2401
    pay_un 0x2b8 .iszero 0 (by decide +kernel) 2404
    pay_push 0x2b9 [1, 22] 0x116 2407
    pay_fall 0x2bc 2417
    exact Reach.here (.inl ⟨reverts (n := 60) hc (by decide +kernel) _, .inr other⟩)
  · pay_bin 0x2b7 .eq 0 (ite_eq_right fun e => other (Address.toU256_inj e)) 2401
    refine readImplementation hc hf L h fun _ G₂ lo₂ hi₂ L h =>
      toCall hc A.size L h fun s h => Reach.here (.inr ⟨s, G₂, rfl, ?_, ?_, h⟩) <;> omega

/-! ### After the call -/

/-- A zero status leads to a revert, whatever came back. -/
theorem failed {S : List U256} (hc : ctx.code = code) (room : S.length + 6 < 1024)
    (s : Frame.State) (stack : s.machine.stack = 0 :: S) : Fails ⟨0x353, ctx, s⟩ := by
  have h : Sh s.world s (0 :: S) s.machine.memory s.machine.gasLeft 0 :=
    ⟨stack, rfl, rfl, Nat.zero_le _, rfl⟩
  have lose : ∀ T G, Lose Fails T G := fun _ _ _ _ f => f
  have L := lose 100 s.machine.gasLeft
  refine Fails.of_reach ?_
  refine h.pay (pc := 0x353) L (k := 2) (by decide)
    (die_word hc .returndatasize rfl (fun _ => rfl)
      (nextAt_trie (by decide +kernel))) fun hg => h.returndatasize hc
        (nextAt_trie (by decide +kernel)) hg
        (by simp only [List.length_cons]; omega) 2 rfl fun _ h r1 => ?_
  refine h.pay (pc := 0x354) L (k := 3) (by decide) (die_push hc (bs := [0]) (hb := by decide)
    (by decide) (nextAt_trie (by decide +kernel))) fun hg => h.pushR hc [0]
      (by decide) (nextAt_trie (by decide +kernel)) (by decide) hg
      (by simp only [List.length_cons]; omega) 0 5 (by decide +kernel) rfl fun _ h r2 => ?_
  refine h.pay (pc := 0x356) L (k := 3) (by decide) (die_shuffle hc (.dup 0) rfl rfl
    (nextAt_trie (by decide +kernel))) fun hg => h.dupR hc 0 (v := 0) rfl
      (nextAt_trie (by decide +kernel)) hg (by simp only [List.length_cons]; omega) 8 rfl
      fun _ h r3 => ?_
  refine h.pay (pc := 0x357) (lose _ _) (Nat.le_refl _) (dead_returndatacopy (r := ⟨0x357, ctx, _⟩)
    (dec_plain (pc := 0x357) hc (nextAt_trie (by decide +kernel))) h.stack h.memory rfl) fun hg =>
      h.returndatacopy (dec_plain hc (nextAt_trie (by decide +kernel))) (r3.trans (r2.trans r1))
      (by
        rw [show (0 : U256).toNat = 0 from rfl, Nat.zero_add]
        rw [U256.toNat_toU256]; exact Nat.mod_le _ _) rfl hg rfl fun t h => ?_
  obtain ⟨G, m, h⟩ : ∃ G m, Sh s.world t (0 :: S) m G 0 :=
    ⟨_, _, h.regas (Nat.zero_le (_ - _)) (Nat.sub_zero _).symm⟩
  replace L := lose 100 G
  refine h.pay (pc := 0x358) L (k := 3) (by decide) (die_shuffle hc (.dup 0) rfl rfl
    (nextAt_trie (by decide +kernel))) fun hg => h.dup hc 0 (v := 0) rfl
      (nextAt_trie (by decide +kernel)) hg (by simp only [List.length_cons]; omega) 3 rfl
      fun _ h => ?_
  refine h.pay (pc := 0x359) L (k := 3) (by decide) (die_shuffle hc (.dup 0) rfl rfl
    (nextAt_trie (by decide +kernel))) fun hg => h.dup hc 0 (v := 0) rfl
      (nextAt_trie (by decide +kernel)) hg (by simp only [List.length_cons]; omega) 6 rfl
      fun _ h => ?_
  refine h.pay (pc := 0x35a) L (k := 3) (by decide) (die_word hc .iszero rfl (fun _ => rfl)
      (nextAt_trie (by decide +kernel))) fun hg => h.un hc (op := .iszero) rfl
      (nextAt_trie (by decide +kernel)) hg (by simp only [List.length_cons]; omega) 1
      (by decide +kernel) 9 rfl fun _ h => ?_
  refine h.pay (pc := 0x35b) L (k := 3) (by decide) (die_push hc (bs := [3, 99]) (hb := by decide)
    (by decide) (nextAt_trie (by decide +kernel))) fun hg => h.push hc [3, 99]
      (by decide) (nextAt_trie (by decide +kernel)) (by decide) hg
      (by simp only [List.length_cons]; omega) 0x363 12 (by decide +kernel) rfl fun _ h => ?_
  pay_taken 0x35e 0x363 (by decide) 22
  exact Reach.here (reverts (n := 5) hc (by decide +kernel) _)

/-- After a status of one the 32 bytes that came back are returned, for 41 gas. -/
theorem forwards {S : List U256} {s : Frame.State} {m : Memory} {G : Nat} {out : Bytes}
    (hc : ctx.code = code) (h : Sh W s (1 :: S) m G 0) (msize : m.size = 96)
    (room : S.length + 6 < 1024) (reply : s.machine.returnData = out) (len : out.length = 32) :
    Reach ⟨0x353, ctx, s⟩ fun r =>
      (Fails r ∧ G < 41) ∨
      ∃ o, Frame.run r = .ok (.finished out o) ∧ o.machine.gasLeft = G - 41 := by
  have L : Lose (fun r => (Fails r ∧ G < 41) ∨
      ∃ o, Frame.run r = .ok (.finished out o) ∧ o.machine.gasLeft = G - 41) 41 G :=
    fun lt r f => .inl ⟨f, lt⟩
  have size := h
  refine h.pay (pc := 0x353) L (k := 2) (by decide)
    (die_word hc .returndatasize rfl (fun _ => rfl)
      (nextAt_trie (by decide +kernel))) fun hg => h.returndatasize hc
        (nextAt_trie (by decide +kernel)) hg
        (by simp only [List.length_cons]; omega) 2 rfl fun _ h r1 => ?_
  rw [reply, len] at h
  refine h.pay (pc := 0x354) L (k := 3) (by decide) (die_push hc (bs := [0]) (hb := by decide)
    (by decide) (nextAt_trie (by decide +kernel))) fun hg => h.pushR hc [0]
      (by decide) (nextAt_trie (by decide +kernel)) (by decide) hg
      (by simp only [List.length_cons]; omega) 0 5 (by decide +kernel) rfl fun _ h r2 => ?_
  refine h.pay (pc := 0x356) L (k := 3) (by decide) (die_shuffle hc (.dup 0) rfl rfl
    (nextAt_trie (by decide +kernel))) fun hg => h.dupR hc 0 (v := 0) rfl
      (nextAt_trie (by decide +kernel)) hg (by simp only [List.length_cons]; omega) 8 rfl
      fun _ h r3 => ?_
  have price : Gas.veryLow + Gas.returnDataCopy * ceilDiv (Nat.toU256 32).toNat 32 +
      (calculateMemoryGasCost (memorySizeAfterAccesses m.size
        [((0 : U256).toNat, (Nat.toU256 32).toNat)]) - calculateMemoryGasCost m.size) = 6 := by
    rw [msize]; decide +kernel
  refine h.pay (pc := 0x357) L (k := 6) (by decide) (dead_returndatacopy (r := ⟨0x357, ctx, _⟩)
    (dec_plain (pc := 0x357) hc (nextAt_trie (by decide +kernel))) h.stack h.memory price) fun hg =>
      h.returndatacopyR (dec_plain hc (nextAt_trie (by decide +kernel)))
      (r3.trans (r2.trans (r1.trans reply))) (by rw [len]; decide) (c' := 14) price hg rfl
      fun _ h copy => ?_
  have whole : out.sliceD 0 32 0 = out := by rw [← len, bytes_window_all]
  change Sh W _ (1 :: S) (m.write 0 (out.sliceD 0 32 0)) G 14 at h
  rw [whole] at h
  refine h.pay (pc := 0x358) L (k := 3) (by decide) (die_shuffle hc (.dup 0) rfl rfl
    (nextAt_trie (by decide +kernel))) fun hg => h.dupR hc 0 (v := 1) rfl
      (nextAt_trie (by decide +kernel)) hg (by simp only [List.length_cons]; omega) 17 rfl
      fun _ h r4 => ?_
  refine h.pay (pc := 0x359) L (k := 3) (by decide) (die_shuffle hc (.dup 0) rfl rfl
    (nextAt_trie (by decide +kernel))) fun hg => h.dupR hc 0 (v := 1) rfl
      (nextAt_trie (by decide +kernel)) hg (by simp only [List.length_cons]; omega) 20 rfl
      fun _ h r5 => ?_
  refine h.pay (pc := 0x35a) L (k := 3) (by decide) (die_word hc .iszero rfl (fun _ => rfl)
      (nextAt_trie (by decide +kernel))) fun hg => h.unR hc (op := .iszero) rfl
      (nextAt_trie (by decide +kernel)) hg (by simp only [List.length_cons]; omega) 0
      (by decide +kernel) 23 rfl fun _ h r6 => ?_
  refine h.pay (pc := 0x35b) L (k := 3) (by decide) (die_push hc (bs := [3, 99]) (hb := by decide)
    (by decide) (nextAt_trie (by decide +kernel))) fun hg => h.pushR hc [3, 99]
      (by decide) (nextAt_trie (by decide +kernel)) (by decide) hg
      (by simp only [List.length_cons]; omega) 0x363 26 (by decide +kernel) rfl fun _ h r7 => ?_
  refine h.pay (pc := 0x35e) L (k := 10) (by decide)
    (die_jump hc .jumpi rfl (jumpAt_trie (by decide +kernel))) fun hg =>
      h.jumpi_fallR hc (jumpAt_trie (by decide +kernel)) hg 36 rfl fun _ h r8 => ?_
  refine h.pay (pc := 0x35f) L (k := 2) (by decide)
    (die_word hc .returndatasize rfl (fun _ => rfl)
      (nextAt_trie (by decide +kernel))) fun hg => h.returndatasize hc
        (nextAt_trie (by decide +kernel)) hg
        (by simp only [List.length_cons]; omega) 38 rfl fun _ h _ => ?_
  rw [r8, r7, r6, r5, r4, copy, len] at h
  refine h.pay (pc := 0x360) L (k := 3) (by decide) (die_push hc (bs := [0]) (hb := by decide)
    (by decide) (nextAt_trie (by decide +kernel))) fun hg => h.push hc [0]
      (by decide) (nextAt_trie (by decide +kernel)) (by decide) hg
      (by simp only [List.length_cons]; omega) 0 41 (by decide +kernel) rfl fun _ h =>
        Reach.here (.inr ?_)
  have paid : (m.write 0 out).size = 96 :=
    size_write_of_inside msize (by decide) 0 out (by rw [len]; decide)
  have decoded : HaltOp.At ctx.code 0x362 .return_ := by
    rw [HaltOp.At, hc]
    exact getOp_of_haltAt (by decide +kernel)
  obtain ⟨o, ⟨run⟩, _, left⟩ := h.returnBytes decoded (by rw [paid]; decide) (output := out) (by
    change ((m.write 0 out).read 0 32).1 = out
    rw [← len, Memory.read_write_exact])
  exact ⟨o, (Frame.run_iff _ _).mp ⟨run⟩, left⟩

/-! ### The whole frame -/

theorem request_size (ctx : CallContext) : (request ctx).size = 96 :=
  size_write_of_inside (n := 96) (by decide +kernel) (by decide) _ _
    (by rw [sliceD_length]; decide)

theorem request_bytes (h : ctx.calldata.length = 36) :
    Array.sliceD (request ctx).data (0 : U256).toNat (0x24 : U256).toNat 0 = ctx.calldata := by
  rw [← read_fst]
  have whole : ctx.calldata.sliceD (U256.toNat 0) (U256.toNat 0x24) 0 = ctx.calldata := by
    change ctx.calldata.sliceD 0 36 0 = _
    rw [← h, bytes_window_all]
  rw [request, whole]
  change ((mem0.write 0 ctx.calldata).read 0 36).1 = _
  rw [← h, Memory.read_write_exact]

theorem word_length (w : U256) : w.toBytes.length = 32 := U256.length_toBytes w

/-- The implementation is asked the same thing, on the proxy's storage. -/
theorem Asked.inner {i : Inbox} {x : U256} (A : Asked ctx W i x) (code : ByteArray)
    (hc : code = Bridge.Impl.code) :
    Bridge.Impl.Asked (delegated ctx code ctx.calldata) i x :=
  ⟨hc, A.fork, A.size, A.sel, A.arg⟩

theorem callee (a : Address) : a.toU256.toAddress = a := toAddress_toU256 a

/-- **What the Bridge returned, at any gas and to any caller.** If the proxy's frame finishes, the
index is in the array, and the output is the record, both in the proxy's storage in the world that
it started in. -/
theorem finished {i : Inbox} {x : U256} {s last : Frame.State} {G : Nat} {d : Bytes}
    (A : Asked ctx W i x) (h : Sh W s [] Memory.empty G 0)
    (run : Frame.run ⟨0, ctx, s⟩ = .ok (.finished d last)) :
    x < recordCount W ctx.recipient i ∧ d = (recordAt W ctx.recipient i x).toBytes := by
  obtain ⟨r, ⟨p⟩, e⟩ := walk A h
  have run := (Frame.Run.run_eq_of_prefix p.1).symm.trans run
  rcases e with ⟨f, _⟩ | ⟨s, G', rfl, _, _, h⟩
  · exact (f _ _ run).elim
  have direct := A.direct
  have ordinary := A.ordinary
  rw [← callee (implementation W ctx.recipient)] at direct ordinary
  obtain ⟨_, t, g, out, o, resumed, G'', start, child, after, reply, rest⟩ :=
    h.delegate_finished (dec_next A.runtime (nextAt_trie (by decide +kernel))) A.fork
      (by simp only [saved, List.length_cons, List.length_nil]; omega)
      (by rw [direct]; exact Bridge.Impl.not_delegation) ordinary
      (by rw [request_size]; decide)
      (failed A.runtime (by simp only [saved, List.length_cons, List.length_nil]; omega)) run
  rw [request_bytes A.size] at child
  obtain ⟨inside, same⟩ := Bridge.Impl.finished (A.inner _ direct) start child
  subst same
  obtain ⟨r, ⟨q⟩, e⟩ := forwards A.runtime after (request_size ctx)
    (by simp only [saved, List.length_cons, List.length_nil]; omega) reply (word_length _)
  have rest := (Frame.Run.run_eq_of_prefix q.1).symm.trans rest
  rcases e with ⟨f, _⟩ | ⟨o, e, _⟩
  · exact (f _ _ rest).elim
  · cases e.symm.trans rest
    exact ⟨inside, rfl⟩

/-- **When the Bridge answers.** With 12,000 gas, room for one more call, no value, another caller
than the proxy's admin and an index in the array, the frame finishes and returns the record. It
spends 11,952 gas or less. -/
theorem finishes {i : Inbox} {x : U256} {s : Frame.State} {G : Nat}
    (A : Asked ctx W i x) (h : Sh W s [] Memory.empty G 0) (gas : 12000 ≤ G) (big : G < 2 ^ 256)
    (depth : ctx.depthLeft ≠ 0) (value : ctx.value = 0)
    (caller : ctx.caller ≠ admin W ctx.recipient) (inside : x < recordCount W ctx.recipient i) :
    ∃ o, Frame.run ⟨0, ctx, s⟩ = .ok (.finished (recordAt W ctx.recipient i x).toBytes o) ∧
      G ≤ o.machine.gasLeft + 11952 := by
  obtain ⟨r, ⟨p⟩, e⟩ := walk A h
  rw [Frame.Run.run_eq_of_prefix p.1]
  rcases e with ⟨_, low | c⟩ | ⟨s, G', rfl, lo, hi, h⟩
  · omega
  · exact (caller c).elim
  have direct := A.direct
  have ordinary := A.ordinary
  rw [← callee (implementation W ctx.recipient)] at direct ordinary
  rw [← Nat.sub_zero (G' - 4678)] at h
  have h0 : Sh W s ((G' - 4678 - 0).toU256 :: (implementation W ctx.recipient).toU256 :: 0 ::
      0x24 :: 0 :: 0 :: saved ctx W i) (request ctx) (G' - 4678) 0 :=
    h.regas (G' := G' - 4678) (c' := 0) (Nat.zero_le _) (Nat.sub_zero _).symm
  refine h0.delegate_finishes (budget := 4633) A.runtime (nextAt_trie (by decide +kernel)) A.fork
    (by simp only [saved, List.length_cons, List.length_nil]; omega) depth
    (by rw [direct]; exact Bridge.Impl.not_delegation) ordinary
    (by rw [request_size]; decide) (by omega) (by omega) ?_ ?_
  · intro t g floor start
    rw [request_bytes A.size]
    exact Bridge.Impl.finishes (A.inner _ direct) start
      (Nat.le_trans (by unfold except64th; omega) floor) value inside
  · intro w t g floor kept after reply
    obtain ⟨r, ⟨q⟩, e⟩ := forwards A.runtime after (request_size ctx)
      (by simp only [saved, List.length_cons, List.length_nil]; omega) reply (word_length _)
    rw [Frame.Run.run_eq_of_prefix q.1]
    rcases e with ⟨_, low⟩ | ⟨o, done, left⟩
    · omega
    · exact ⟨o, done, by omega⟩

end Blanc.Lift.NitroOsp.Bridge.Proxy
