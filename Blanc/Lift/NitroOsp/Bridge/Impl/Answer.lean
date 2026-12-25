import Blanc.Lift.NitroOsp.Bridge.Impl.Walk

/-!
# What the Bridge's implementation answers to a getter

The implementation runs in the storage of its caller, the proxy. `Impl.finished` says what a run
that finished returned, at any gas; `Impl.finishes` says when a run finishes.
-/

namespace Blanc.Lift.NitroOsp.Bridge.Impl

open Jaune Blanc.Lift
open Blanc.Nitro (Inbox)

variable {ctx : CallContext} {W : World}

/-- A frame that is about to run the getter of an inbox for record `x`. -/
structure Asked (ctx : CallContext) (i : Inbox) (x : U256) : Prop where
  runtime : ctx.code = code
  fork : WalkRules ctx.block.fork
  size : ctx.calldata.length = 36
  sel : Bytes.toU256 (ctx.calldata.sliceD (U256.toNat 0) 32 0) >>> (0xe0 : U256).toNat =
    getterSelector i
  arg : Bytes.toU256 (ctx.calldata.sliceD (U256.toNat 4) 32 0) = x

/-- Where the walk ends: the run failed, for lack of gas or for a call that has no answer; or it
finishes with the record, for 4,633 gas or less. -/
def End (W : World) (ctx : CallContext) (i : Inbox) (x : U256) (G : Nat) (r : Frame.Running) :
    Prop :=
  (Fails r ∧ (G < 4633 ∨ ctx.value ≠ 0 ∨ ¬ x < recordCount W ctx.recipient i)) ∨
    x < recordCount W ctx.recipient i ∧
      ∃ o, Frame.run r = .ok (.finished (recordAt W ctx.recipient i x).toBytes o) ∧
        G ≤ o.machine.gasLeft + 4633

private theorem reverts {n pc : Nat} (hc : ctx.code = code)
    (h : failsAt (getOpT 13 codeTrie.bytes) n pc = true) (s : Frame.State) :
    Fails ⟨pc, ctx, s⟩ :=
  fails_of_failsAt (getOpT_eq codeTrie) hc n pc h s

private theorem returns {P : Frame.Running → Prop} {i : Inbox} {x y : U256} {s : Frame.State}
    {G : Nat} (hc : ctx.code = code)
    (h : Sh W s [0x80, 0x20, 0x195, y] (mem2 i (recordAt W ctx.recipient i x)) G 4633)
    (done : ∀ r, (∃ o, Frame.run r = .ok (.finished (recordAt W ctx.recipient i x).toBytes o) ∧
      o.machine.gasLeft = G - 4633) → P r) :
    Reach ⟨0x1a7, ctx, s⟩ P := by
  have decoded : HaltOp.At ctx.code 0x1a7 .return_ := by
    rw [HaltOp.At, hc]
    exact getOp_of_haltAt (by decide +kernel)
  obtain ⟨o, ⟨run⟩, _, left⟩ := h.returnBytes decoded (by rw [mem2_size]; decide)
    (output := (recordAt W ctx.recipient i x).toBytes)
    (by exact Memory.read_write_exact (mem1 i) _ (recordAt W ctx.recipient i x).toBytes)
  exact Reach.here (done _ ⟨o, (Frame.run_iff _ _).mp ⟨run⟩, left⟩)

theorem walk {i : Inbox} {x : U256} {s : Frame.State} {G : Nat} (A : Asked ctx i x)
    (h : Sh W s [] Memory.empty G 0) : Reach ⟨0, ctx, s⟩ (End W ctx i x G) := by
  have hc := A.runtime
  have hf := A.fork
  have L : Lose (End W ctx i x G) 4633 G := fun lt r f => .inl ⟨f, .inl lt⟩
  cases i with
  | delayed =>
    refine delayedDispatch hc hf A.size A.sel L h fun _ h => ?_
    by_cases value : ctx.value = 0
    · refine delayedCount hc hf A.size A.arg value L h fun _ G' lo hi L h => ?_
      by_cases inside : x < recordCount W ctx.recipient .delayed
      · pay_bin 0x146d .lt 1 (ite_eq_left inside) 2372
        pay_push 0x146e [4, 188] 0x4bc 2375
        pay_taken 0x1471 0x4bc (by decide) 2385
        exact element (i := .delayed) hc hf (L.mono (Nat.le_add_right _ 24))
          (h.regas (G' := G' + 24) (c' := 2409) (by have := h.le; omega) (by omega))
          fun _ G'' _ _ _ h => returns hc h fun r ⟨o, d, left⟩ => .inr ⟨inside, o, d, by omega⟩
      · pay_bin 0x146d .lt 0 (ite_eq_right inside) 2372
        pay_push 0x146e [4, 188] 0x4bc 2375
        pay_fall 0x1471 2385
        exact Reach.here (.inl ⟨reverts (n := 5) hc (by decide +kernel) _, .inr (.inr inside)⟩)
    · pay_callvalue 0x418 143
      pay_dup 0x419 0 ctx.value 146
      pay_un 0x41a .iszero 0 (ite_eq_right value) 149
      pay_push 0x41b [4, 35] 0x423 152
      pay_fall 0x41e 162
      exact Reach.here (.inl ⟨reverts (n := 5) hc (by decide +kernel) _, .inr (.inl value)⟩)
  | sequencer =>
    refine sequencerDispatch hc hf A.size A.sel L h fun _ h => ?_
    by_cases value : ctx.value = 0
    · refine sequencerCount hc hf A.size A.arg value L h fun _ G' lo hi L h => ?_
      by_cases inside : x < recordCount W ctx.recipient .sequencer
      · pay_bin 0x4b3 .lt 1 (ite_eq_left inside) 2396
        pay_push 0x4b4 [4, 188] 0x4bc 2399
        pay_taken 0x4b7 0x4bc (by decide) 2409
        exact element (i := .sequencer) hc hf L h
          fun _ G'' _ _ _ h => returns hc h fun r ⟨o, d, left⟩ => .inr ⟨inside, o, d, by omega⟩
      · pay_bin 0x4b3 .lt 0 (ite_eq_right inside) 2396
        pay_push 0x4b4 [4, 188] 0x4bc 2399
        pay_fall 0x4b7 2409
        exact Reach.here (.inl ⟨reverts (n := 5) hc (by decide +kernel) _, .inr (.inr inside)⟩)
    · pay_callvalue 0x1a9 167
      pay_dup 0x1aa 0 ctx.value 170
      pay_un 0x1ab .iszero 0 (ite_eq_right value) 173
      pay_push 0x1ac [1, 180] 0x1b4 176
      pay_fall 0x1af 186
      exact Reach.here (.inl ⟨reverts (n := 5) hc (by decide +kernel) _, .inr (.inl value)⟩)

/-- **What a getter returned, at any gas.** If the implementation finishes, the index is in the
array, and the output is the record in the storage that it runs in. -/
theorem finished {i : Inbox} {x : U256} {s last : Frame.State} {G : Nat} {d : Bytes}
    (A : Asked ctx i x) (h : Sh W s [] Memory.empty G 0)
    (run : Frame.run ⟨0, ctx, s⟩ = .ok (.finished d last)) :
    x < recordCount W ctx.recipient i ∧ d = (recordAt W ctx.recipient i x).toBytes := by
  obtain ⟨r, ⟨p⟩, e⟩ := walk A h
  have run := (Frame.Run.run_eq_of_prefix p.1).symm.trans run
  rcases e with ⟨f, _⟩ | ⟨inside, o, e, _⟩
  · exact (f _ _ run).elim
  · cases e.symm.trans run
    exact ⟨inside, rfl⟩

/-- **When a getter answers.** With 4,633 gas, no value and an index in the array, the
implementation finishes and returns the record, and spends no more than that. The figure is for
storage that is cold. -/
theorem finishes {i : Inbox} {x : U256} {s : Frame.State} {G : Nat}
    (A : Asked ctx i x) (h : Sh W s [] Memory.empty G 0) (gas : 4633 ≤ G) (value : ctx.value = 0)
    (inside : x < recordCount W ctx.recipient i) :
    ∃ o, Frame.run ⟨0, ctx, s⟩ = .ok (.finished (recordAt W ctx.recipient i x).toBytes o) ∧
      G ≤ o.machine.gasLeft + 4633 := by
  obtain ⟨r, ⟨p⟩, e⟩ := walk A h
  rw [Frame.Run.run_eq_of_prefix p.1]
  rcases e with ⟨_, low | v | out⟩ | ⟨_, done⟩
  · omega
  · exact (v value).elim
  · exact (out inside).elim
  · exact done

end Blanc.Lift.NitroOsp.Bridge.Impl
