import Blanc.Lift.GasWalkCopy

/-!
# Keeping a child reply through a forward gas walk

Pass the unchanged return-data buffer between the size reads and the copy.
A message instruction may reset it, so each step supplies its own equality.
-/

namespace Blanc.Lift

open Jaune

variable {code : ByteArray} {ctx : CallContext} {P : Frame.Running → Prop} {W : World}

/-- Transport the buffer through any word step with the indicated stack and gas effect. -/
theorem Sh.wordReply {pc next cost c c' G : Nat} {s : Frame.State} {m : Memory}
    {S result target : List U256} (h : Sh W s S m G c)
    (run : step ⟨pc, ctx, s⟩ = .ok (.next next (wordPost s result cost)))
    (stack : result = target) (paid : c + cost ≤ G) (spent : c + cost = c')
    (k : ∀ t, Sh W t target m G c' → t.machine.returnData = s.machine.returnData →
      Reach ⟨next, ctx, t⟩ P) : Reach ⟨pc, ctx, s⟩ P :=
  replyWordStep h rfl run (by omega) spent fun t shaped reply =>
    k t (shaped.stack_eq stack) reply

theorem Sh.pushR {pc : Nat} {s : Frame.State} {S : List U256} {m : Memory} {G c : Nat}
    (h : Sh W s S m G c) (hc : ctx.code = code) (bs : Bytes) (hb : bs.length ≤ 32)
    (hdec : nextAt code pc (.push bs hb) = true) (hne : bs ≠ []) (hg : c + 3 ≤ G)
    (hr : S.length < 1024)
    (v : U256) (c' : Nat) (hv : bs.toU256 = v)
    (hc' : c + 3 = c')
    (k : ∀ s', Sh W s' (v :: S) m G c' → s'.machine.returnData = s.machine.returnData →
      Reach ⟨pc + bs.length + 1, ctx, s'⟩ P) :
    Reach ⟨pc, ctx, s⟩ P :=
  h.wordReply (Forward.step_push (r := ⟨pc, ctx, s⟩) (dec_push hc hdec) hne
      (by dsimp only; rw [h.gas]; unfold Gas.veryLow; omega) (by dsimp only; rw [h.stack]; exact hr))
    (by rw [h.stack, hv]) hg hc' k

theorem Sh.dupR {pc : Nat} {s : Frame.State} {S : List U256} {m : Memory} {G c : Nat}
    (h : Sh W s S m G c) (hc : ctx.code = code) (n : Fin 16) {v : U256} (hv : S[n.val]? = some v)
    (hdec : nextAt code pc (.plain (.dup n)) = true) (hg : c + 3 ≤ G) (hr : S.length < 1024)
    (c' : Nat) (hc' : c + 3 = c')
    (k : ∀ s', Sh W s' (v :: S) m G c' → s'.machine.returnData = s.machine.returnData →
      Reach ⟨pc + 1, ctx, s'⟩ P) :
    Reach ⟨pc, ctx, s⟩ P :=
  h.wordReply (Forward.step_dup (r := ⟨pc, ctx, s⟩) (dec_plain hc hdec) (by dsimp only; rw [h.stack]; exact hv)
      (by dsimp only; rw [h.gas]; unfold Gas.veryLow; omega) (by dsimp only; rw [h.stack]; exact hr))
    (by rw [h.stack]) hg hc' k

theorem Sh.swapR {pc : Nat} {s : Frame.State} {S : List U256} {m : Memory} {G c : Nat}
    (h : Sh W s S m G c) (hc : ctx.code = code) (n : Fin 16) {S' : List U256}
    (hsw : Jaune.List.swap S n.val = some S')
    (hdec : nextAt code pc (.plain (.swap n)) = true) (hg : c + 3 ≤ G)
    (c' : Nat) (hc' : c + 3 = c')
    (k : ∀ s', Sh W s' S' m G c' → s'.machine.returnData = s.machine.returnData →
      Reach ⟨pc + 1, ctx, s'⟩ P) :
    Reach ⟨pc, ctx, s⟩ P :=
  h.wordReply (Forward.step_swap (r := ⟨pc, ctx, s⟩) (dec_plain hc hdec)
      (by dsimp only; rw [h.stack]; exact hsw)
      (by dsimp only; rw [h.gas]; unfold Gas.veryLow; omega))
    rfl hg hc' k

theorem Sh.popR {pc : Nat} {s : Frame.State} {x : U256} {S : List U256} {m : Memory} {G c : Nat}
    (h : Sh W s (x :: S) m G c) (hc : ctx.code = code) (hdec : nextAt code pc (.plain .pop) = true)
    (hg : c + 2 ≤ G) (c' : Nat) (hc' : c + 2 = c')
    (k : ∀ s', Sh W s' S m G c' → s'.machine.returnData = s.machine.returnData →
      Reach ⟨pc + 1, ctx, s'⟩ P) :
    Reach ⟨pc, ctx, s⟩ P :=
  h.wordReply (Forward.step_pop (r := ⟨pc, ctx, s⟩) (dec_plain hc hdec) h.stack
      (by dsimp only; rw [h.gas]; unfold Gas.base; omega))
    rfl hg hc' k

theorem Sh.jumpi_fallR {pc : Nat} {s : Frame.State} {d : U256} {S : List U256} {m : Memory}
    {G c : Nat} (h : Sh W s (d :: 0 :: S) m G c) (hc : ctx.code = code)
    (hdec : jumpAt code pc .jumpi = true) (hg : c + 10 ≤ G)
    (c' : Nat) (hc' : c + 10 = c')
    (k : ∀ s', Sh W s' S m G c' → s'.machine.returnData = s.machine.returnData →
      Reach ⟨pc + 1, ctx, s'⟩ P) :
    Reach ⟨pc, ctx, s⟩ P :=
  h.wordReply (Forward.step_jumpi_fall (r := ⟨pc, ctx, s⟩) (dec_jump hc hdec) h.stack
      (by dsimp only; rw [h.gas]; unfold Gas.high; omega))
    rfl hg hc' k

theorem Sh.binR {pc : Nat} {s : Frame.State} {x y : U256} {S : List U256} {m : Memory}
    {G c : Nat} (h : Sh W s (x :: y :: S) m G c) (hc : ctx.code = code) {op : PlainOp}
    {f : U256 → U256 → U256} (hf : PlainOp.family op = .word (WordRow.binary f Gas.veryLow))
    (hdec : nextAt code pc (.plain op) = true) (hg : c + 3 ≤ G) (hr : S.length < 1024)
    (v : U256) (hv : f x y = v) (c' : Nat) (hc' : c + 3 = c')
    (k : ∀ s', Sh W s' (v :: S) m G c' → s'.machine.returnData = s.machine.returnData →
      Reach ⟨pc + 1, ctx, s'⟩ P) :
    Reach ⟨pc, ctx, s⟩ P :=
  h.wordReply (Forward.step_binary (r := ⟨pc, ctx, s⟩) hf (dec_plain hc hdec) h.stack
      (by dsimp only; rw [h.gas]; unfold Gas.veryLow; omega) hr)
    (by rw [hv]) hg hc' k

theorem Sh.unR {pc : Nat} {s : Frame.State} {x : U256} {S : List U256} {m : Memory}
    {G c : Nat} (h : Sh W s (x :: S) m G c) (hc : ctx.code = code) {op : PlainOp}
    {f : U256 → U256} (hf : PlainOp.family op = .word (WordRow.unary f Gas.veryLow))
    (hdec : nextAt code pc (.plain op) = true) (hg : c + 3 ≤ G) (hr : S.length < 1024)
    (v : U256) (hv : f x = v) (c' : Nat) (hc' : c + 3 = c')
    (k : ∀ s', Sh W s' (v :: S) m G c' → s'.machine.returnData = s.machine.returnData →
      Reach ⟨pc + 1, ctx, s'⟩ P) :
    Reach ⟨pc, ctx, s⟩ P :=
  h.wordReply (Forward.step_unary (r := ⟨pc, ctx, s⟩) hf (dec_plain hc hdec) h.stack
      (by dsimp only; rw [h.gas]; unfold Gas.veryLow; omega) hr)
    (by rw [hv]) hg hc' k

theorem Sh.mloadR {pc : Nat} {s : Frame.State} {i : U256} {S : List U256} {m : Memory}
    {G c : Nat} (h : Sh W s (i :: S) m G c) (hc : ctx.code = code)
    (hdec : nextAt code pc (.plain .mload) = true)
    (hin : memorySizeAfterAccess m.size i.toNat 32 = m.size)
    (hg : c + 3 ≤ G) (hr : S.length < 1024)
    (v : U256) (hv : Bytes.toU256 (Array.sliceD m.data i.toNat 32 0) = v)
    (c' : Nat) (hc' : c + 3 = c')
    (k : ∀ s', Sh W s' (v :: S) m G c' → s'.machine.returnData = s.machine.returnData →
      Reach ⟨pc + 1, ctx, s'⟩ P) :
    Reach ⟨pc, ctx, s⟩ P :=
  Reach.next (Forward.step_mload (r := ⟨pc, ctx, s⟩) (c := 3) (dec_plain hc hdec) h.stack
      (by dsimp only; rw [h.memory]; simp only [memorySizeAfterAccesses, hin, Nat.sub_self]; rfl)
      (by dsimp only; rw [h.gas]; omega) hr)
    (k _ ⟨by dsimp only; rw [h.memory, hv], by dsimp only; rw [h.memory]; exact Memory.extend_eq_self hin,
      by dsimp only; rw [h.gas]; omega, by omega, h.world⟩ rfl)

theorem Sh.mstoreR {pc : Nat} {s : Frame.State} {i y : U256} {S : List U256} {m : Memory}
    {G c : Nat} (h : Sh W s (i :: y :: S) m G c) (hc : ctx.code = code)
    (hdec : nextAt code pc (.plain .mstore) = true) {k : Nat}
    (hk : Gas.veryLow + (calculateMemoryGasCost (memorySizeAfterAccesses m.size [(i.toNat, 32)]) -
      calculateMemoryGasCost m.size) = k) (hg : c + k ≤ G)
    (c' : Nat) (hc' : c + k = c')
    (kont : ∀ s', Sh W s' S (m.write i.toNat y.toBytes) G c' → s'.machine.returnData = s.machine.returnData →
      Reach ⟨pc + 1, ctx, s'⟩ P) :
    Reach ⟨pc, ctx, s⟩ P :=
  Reach.next (Forward.step_mstore (r := ⟨pc, ctx, s⟩) (c := k) (dec_plain hc hdec) h.stack
      (by rw [h.memory]; exact hk) (by dsimp only; rw [h.gas]; omega))
    (kont _ ⟨rfl, by dsimp only; rw [h.memory], by dsimp only; rw [h.gas]; omega, by omega, h.world⟩ rfl)

end Blanc.Lift
