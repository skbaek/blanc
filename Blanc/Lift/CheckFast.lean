import Blanc.Lift.Check
import Blanc.CodeTrie

/-!
# Kernel-economical certificate checking

`checkNode` decodes through Jaune's `ByteArray.getOp`, which indexes the code's byte array: under
`decide +kernel` each read is linear in the code size and the kernel keeps every intermediate
term, so a 6,358-byte certificate does not finish in the kernel (W0b's measurement).

`checkNodeD dec` is `checkNode` arm by arm with the decoder `code.getOp` replaced by a function
`dec`; `checkNodeD_eq` says it is `checkNode` whenever `dec` agrees with `code.getOp` at every
program counter. The fast instance reads the operation from a balanced trie of the code's bytes
(`getOpT`, `Blanc/CodeTrie.lean`), whose agreement is `getOpT_eq`. So a per-entry kernel
decision is made on `checkNodeD (getOpT d T.bytes)` and rewritten back (`checkNode_of_fast`), and
`Cert.check_of_entries` assembles the entries into `Cert.check`, which `lift_sound` consumes. The
trusted definitions in `Check.lean` are not changed, and nothing here is assumed: every fast
acceptance is an acceptance of `Cert.check`.

The old fast checker (Blanc `main`, `CheckFast.lean`) also had a jump-destination half
(`jumpsOkNodeT`, over an instruction-start trie). The rebased checker has none: a lifted jump's
run is Jaune's `JumpOp.run`, which itself requires a valid destination, so the soundness proof
needs no checked destination table, and that half has no counterpart here.
-/

namespace Blanc.Lift

open Jaune

/-- `nextAt` over the decoder `dec`. -/
def nextAtD (dec : Nat → Option Op) (pc : Nat) (n : NextOp) : Bool :=
  match dec pc with
  | some (.next n') => decide (n' = n)
  | _ => false

/-- `haltAt` over the decoder `dec`. -/
def haltAtD (dec : Nat → Option Op) (pc : Nat) (l : HaltOp) : Bool :=
  match dec pc with
  | some (.halt l') => decide (l' = l)
  | _ => false

/-- `jumpAt` over the decoder `dec`. -/
def jumpAtD (dec : Nat → Option Op) (pc : Nat) (j : JumpOp) : Bool :=
  match dec pc with
  | some (.jump j') => decide (j' = j)
  | _ => false

/-- `checkNode` with the decoder `dec` in place of `code.getOp`; every other arm identical. -/
def checkNodeD (dec : Nat → Option Op) (es : List Entry) (m : Nat) :
    Nat → List AVal → SFunc → Bool
  | pc, a, .next n f =>
    nextAtD dec pc n && nextPcFree n &&
      match absNext n a with
      | some a' => (nextFrames n f a').all fun b => checkNodeD dec es m (pc + n.size) b f
      | none => false
  | pc, _, .last l => haltAtD dec pc l
  | pc, a, .dest f => jumpAtD dec pc .jumpdest && checkNodeD dec es m (pc + 1) a f
  | pc, a, .branch f g =>
    match a with
    | .const t :: v :: a' =>
      jumpAtD dec pc .jumpi &&
        (v.jumps? == some true || checkNodeD dec es m (pc + 1) a' f) &&
        (v.jumps? == some false || checkNodeD dec es m t.toNat a' g)
    | _ => false
  | pc, a, .branchTo f k =>
    match a, es[k]? with
    | .const t :: v :: a', some e =>
      jumpAtD dec pc .jumpi &&
        (v.jumps? == some false ||
          (e.pc == t.toNat && e.rets == m && gotoCompat a' e.frame)) &&
        (v.jumps? == some true || checkNodeD dec es m (pc + 1) a' f)
    | _, _ => false
  | pc, a, .jump k =>
    match a, es[k]? with
    | .const t :: a', some e =>
      jumpAtD dec pc .jump && e.pc == t.toNat && e.rets == m && gotoCompat a' e.frame
    | _, _ => false
  | pc, a, .callNext k f =>
    match a, f, es[k]? with
    | .const t :: a', .dest _, some e =>
      jumpAtD dec pc .jump && e.pc == t.toNat &&
        decide (e.frame.length ≤ a'.length) &&
        (match e.frame.findIdx? (· == .ret) with
         | some i =>
           match a'[i]? with
           | some (.const r) =>
             callCompat r a' e.frame &&
               checkNodeD dec es m r.toNat
                 (List.replicate e.rets .unk ++ a'.drop e.frame.length) f
           | _ => false
         | none => callCompat 0 a' e.frame)
    | _, _, _ => false
  | pc, a, .ret =>
    match a with
    | .ret :: a' => jumpAtD dec pc .jump && a'.length == m
    | _ => false
  | pc, a, .pcAt p f =>
    nextAtD dec pc (.plain .pc) && p == pc &&
      checkNodeD dec es m (pc + 1) (.const pc.toU256 :: a) f
  | pc, _, .undefined => (dec pc).isNone

/-- **The twin is the checker.** With a decoder that agrees with Jaune's at every program
counter, `checkNodeD` computes exactly `checkNode`. -/
theorem checkNodeD_eq {code : ByteArray} {dec : Nat → Option Op}
    (hdec : ∀ pc, dec pc = code.getOp pc) (es : List Entry) (m : Nat) :
    ∀ (f : SFunc) (pc : Nat) (a : List AVal),
      checkNodeD dec es m pc a f = checkNode code es m pc a f := by
  have hn : ∀ pc n, nextAtD dec pc n = nextAt code pc n := fun pc n => by
    simp only [nextAtD, nextAt, hdec]; rfl
  have hh : ∀ pc l, haltAtD dec pc l = haltAt code pc l := fun pc l => by
    simp only [haltAtD, haltAt, hdec]; rfl
  have hj : ∀ pc j, jumpAtD dec pc j = jumpAt code pc j := fun pc j => by
    simp only [jumpAtD, jumpAt, hdec]; rfl
  -- The twin agrees on every tree; a `callNext` unfolds its `.dest` continuation one level,
  -- so the induction also carries the agreement on a `.dest` node's body.
  have hall : ∀ f : SFunc,
      (∀ (pc : Nat) (a : List AVal), checkNodeD dec es m pc a f = checkNode code es m pc a f) ∧
      ∀ g, f = .dest g →
        ∀ (pc : Nat) (a : List AVal), checkNodeD dec es m pc a g = checkNode code es m pc a g := by
    intro f
    induction f with
    | next n f ih =>
      refine ⟨fun pc a => ?_, fun _ h => by cases h⟩
      cases h : absNext n a <;> simp only [checkNodeD, checkNode, hn, h, ih.1, Bool.and_false]
    | last l => exact ⟨fun pc a => by simp only [checkNodeD, checkNode, hh], fun _ h => by cases h⟩
    | dest f ih =>
      exact ⟨fun pc a => by simp only [checkNodeD, checkNode, hj, ih.1],
        fun _ h => by cases h; exact ih.1⟩
    | branch f g ihf ihg =>
      refine ⟨fun pc a => ?_, fun _ h => by cases h⟩
      rcases a with _ | ⟨_ | _ | _ | _, _ | ⟨_, a⟩⟩ <;>
        simp only [checkNodeD, checkNode, hj, ihf.1, ihg.1]
    | branchTo f k ih =>
      refine ⟨fun pc a => ?_, fun _ h => by cases h⟩
      rcases a with _ | ⟨_ | _ | _ | _, _ | ⟨_, a⟩⟩ <;> cases es[k]? <;>
        simp only [checkNodeD, checkNode, hj, ih.1] <;> rfl
    | jump k =>
      refine ⟨fun pc a => ?_, fun _ h => by cases h⟩
      rcases a with _ | ⟨_ | _ | _ | _, a⟩ <;> cases es[k]? <;>
        simp only [checkNodeD, checkNode, hj] <;> rfl
    | callNext k f ih =>
      refine ⟨fun pc a => ?_, fun _ h => by cases h⟩
      rcases a with _ | ⟨_ | _ | _ | _, a⟩ <;> cases f <;> cases es[k]? <;>
        first
        | (simp only [checkNodeD, checkNode, hj]; done)
        | (simp only [checkNodeD, checkNode, hj, ih.2 _ rfl]; rfl)
    | ret =>
      refine ⟨fun pc a => ?_, fun _ h => by cases h⟩
      rcases a with _ | ⟨_ | _ | _ | _, a⟩ <;> simp only [checkNodeD, checkNode, hj]
    | pcAt p f ih =>
      exact ⟨fun pc a => by simp only [checkNodeD, checkNode, hn, ih.1], fun _ h => by cases h⟩
    | undefined => exact ⟨fun pc a => by simp only [checkNodeD, checkNode, hdec], fun _ h => by cases h⟩
  exact fun f => (hall f).1

/-- **A fast acceptance is an acceptance.** An entry the trie-reading checker accepts is accepted
by `checkNode`. -/
theorem checkNode_of_fast {code : ByteArray} {d : Nat} (T : CodeTrie code d) {es : List Entry}
    {m pc : Nat} {a : List AVal} {f : SFunc}
    (h : checkNodeD (getOpT d T.bytes) es m pc a f = true) : checkNode code es m pc a f = true := by
  rwa [checkNodeD_eq (getOpT_eq T)] at h

/-- `Cert.check` from its head condition and each entry's check, so a certificate can be checked
by one kernel decision per entry. -/
theorem Cert.check_of_entries {code : ByteArray} {c : Cert}
    (hhead : (match c with
      | (e, _) :: _ => e.pc == 0 && e.frame == []
      | [] => false) = true)
    (hall : ∀ p ∈ c, checkNode code c.entries p.1.rets p.1.pc p.1.frame p.2 = true) :
    Cert.check code c = true := by
  unfold Cert.check
  rw [Bool.and_eq_true, List.all_eq_true]
  exact ⟨hhead, fun ⟨e, f⟩ hp => hall _ hp⟩

/-- Every entry of `c` checks, against the entry list `es`. -/
def Cert.EntriesOk (code : ByteArray) (es : List Entry) (c : Cert) : Prop :=
  ∀ p ∈ c, checkNode code es p.1.rets p.1.pc p.1.frame p.2 = true

theorem Cert.EntriesOk.nil {code : ByteArray} {es : List Entry} : Cert.EntriesOk code es [] :=
  fun _ hp => nomatch hp

theorem Cert.EntriesOk.cons {code : ByteArray} {es : List Entry} {e : Entry} {f : SFunc}
    {c : Cert} (h : checkNode code es e.rets e.pc e.frame f = true) (t : Cert.EntriesOk code es c) :
    Cert.EntriesOk code es ((e, f) :: c) := by
  intro p hp
  rcases List.mem_cons.mp hp with rfl | hp
  · exact h
  · exact t p hp

/-- `Cert.check` from its head condition and `EntriesOk`, which a generated module builds entry by
entry over `List.drop`, with no membership case split over the whole certificate. -/
theorem Cert.check_of_entriesOk {code : ByteArray} {c : Cert}
    (hhead : (match c with
      | (e, _) :: _ => e.pc == 0 && e.frame == []
      | [] => false) = true)
    (h : Cert.EntriesOk code c.entries c) : Cert.check code c = true :=
  Cert.check_of_entries hhead h

/-- `Cert.check` over the decoder `dec`: one kernel decision for a whole small certificate. -/
def Cert.checkD (dec : Nat → Option Op) (c : Cert) : Bool :=
  (match c with
   | (e, _) :: _ => e.pc == 0 && e.frame == []
   | [] => false) &&
    c.all fun (e, f) => checkNodeD dec c.entries e.rets e.pc e.frame f

theorem Cert.checkD_eq {code : ByteArray} {dec : Nat → Option Op}
    (hdec : ∀ pc, dec pc = code.getOp pc) (c : Cert) : Cert.checkD dec c = Cert.check code c := by
  simp only [Cert.checkD, Cert.check, checkNodeD_eq hdec]
  rfl

/-- A whole certificate the trie-reading checker accepts is accepted by `Cert.check`. -/
theorem Cert.check_of_fast {code : ByteArray} {d : Nat} (T : CodeTrie code d) {c : Cert}
    (h : Cert.checkD (getOpT d T.bytes) c = true) : Cert.check code c = true := by
  rwa [Cert.checkD_eq (getOpT_eq T)] at h

end Blanc.Lift
