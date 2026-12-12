import Blanc.Lift.CallDataTrack
import Blanc.Lift.MemoryWindows
import Blanc.Lift.Store

/-! # Tracking the first bytes of an outgoing call

The packet tracks the four bytes at the free pointer and the following word. A write at a
checked relative offset preserves the free pointer. Overlapping writes clear the affected
facts. Other effects that may change the memory or world discard the description.
-/

namespace Blanc.Lift.CallDataTrack

open Jaune Blanc.Lift.FreePtr

def storageAt (a : Address) (s : Frame.State) : Storage :=
  (s.world.state.get a).storage

/-- Facts about the top of the stack and the first 36 bytes at the current free pointer. -/
structure Packet where
  stack : List Value
  header : Option Bytes
  argument : Value
  copyOfThird : Bool := false

def Packet.init : Packet := ⟨[], none, .unknown, false⟩

def Packet.Matches (owner : Address) (p : Packet) (s : Frame.State) : Prop :=
  let fp := s.memory.wordAt 64
  StackMatches fp (storageAt owner s) p.stack s.stack ∧
    (∀ bs, p.header = some bs → FpGood fp ∧ (s.memory.read fp.toNat 4).1 = bs) ∧
    p.argument.Matches fp (storageAt owner s) (s.memory.wordAt (fp.toNat + 4)) ∧
    (p.copyOfThird = true → s.stack[0]? = s.stack[2]?)

theorem Packet.Matches.init (owner : Address) (s : Frame.State) :
    Packet.init.Matches owner s :=
  ⟨StackMatches.empty _ _ _, (fun _ h => by cases h), trivial, fun h => by cases h⟩

def Packet.pop (p : Packet) (n : Nat) : Packet := {p with stack := p.stack.drop n, copyOfThird := false}

def Packet.push (p : Packet) (v : Value) : Packet := {p with stack := v :: p.stack, copyOfThird := false}

/-- The selector's bytes when the whole word to be stored is known. -/
private def toHeader : Value → Option Bytes
  | .constant w => some (w.toBytes.take 4)
  | _ => none

/-- Effects of an `MSTORE` at a relative offset. The small-offset check excludes wraparound. -/
def Packet.store (p : Packet) : Packet :=
  match atWord p.stack 0 with
  | .relative k =>
    if k.toNat < 2 ^ 32 then
      { stack := p.stack.drop 2,
        header := if k = 0 then toHeader (atWord p.stack 1)
          else if 4 ≤ k.toNat then p.header else none,
        argument := if k = 4 then atWord p.stack 1
          else if 36 ≤ k.toNat then p.argument else .unknown }
    else .init
  | .above k _ =>
    { stack := if p.copyOfThird then setWord (p.stack.drop 2) 0 (.above k memCap) else p.stack.drop 2,
      header := if 4 ≤ k then p.header else none,
      argument := if 36 ≤ k then p.argument else .unknown }
  | .constant k =>
    if k.toNat ≤ 32 then {p.pop 2 with argument := .unknown} else .init
  | _ => .init

/-- A load of the free pointer returns the base of the packet. -/
def Packet.load (p : Packet) : Packet :=
  (p.pop 1).push (if atWord p.stack 0 = .constant 64 then .relative 0 else .unknown)

/-- A table of storage words known to the consumer at the original frame node. -/
abbrev StorageSpec := U256 → Option U256

def StorageSpec.Holds (spec : StorageSpec) (st : Storage) : Prop :=
  ∀ k w, spec k = some w → st.get k = w

def Packet.sload (p : Packet) (spec : StorageSpec) : Packet :=
  (p.pop 1).push (match atWord p.stack 0 with
    | .constant k => (spec k).elim (.slot k) Value.constant
    | _ => .unknown)

def Packet.bin (p : Packet) (f : Value → Value → Value) : Packet :=
  (p.pop 2).push (f (atWord p.stack 0) (atWord p.stack 1))

/-- Ordinary stack effects carry no precision about newly computed words. -/
def Packet.shape (p : Packet) : Shape → Packet
  | .pops n false => p.pop n
  | .pops n true => (p.pop n).push .unknown
  | .shuffle (.dup i) => {p.push (atWord p.stack i) with copyOfThird := i == 1}
  | .shuffle (.swap i) =>
    {p with
      stack := atWord p.stack (i + 1) :: setWord p.stack.tail i (atWord p.stack 0)
      copyOfThird := false}
  | .shuffle (.exchange ..) => .init

/-- Precise cases for the operands that form the packet, then the quiet stack-shape fallback. -/
def Packet.step (p : Packet) (spec : StorageSpec) (n : NextOp) : Packet :=
  match n with
  | .push bs _ => p.push (.constant bs.toU256)
  | .plain .add => p.bin Value.add
  | .plain .sub => p.bin Value.sub
  | .plain .and => p.bin Value.and
  | .plain .mul => p.bin (Value.constants (· * ·))
  | .plain .div => p.bin (Value.constants (· / ·))
  | .plain .or => p.bin (Value.constants (· ||| ·))
  | .plain .shl => p.bin (Value.constants fun a b => b <<< a.toNat)
  | .plain .mload => p.load
  | .plain .sload => p.sload spec
  | .plain .mstore => p.store
  | n =>
    if nextOpPreservesWorld n && nextOpPreservesMem n then
      match nextShape n with
      | some sh => p.shape sh
      | none => .init
    else .init

private theorem read_write_head (m : Memory) (i : Nat) (v : U256) :
    ((m.write i v.toBytes).read i 4).1 = v.toBytes.take 4 := by
  have h := Memory.read_write_exact m i v.toBytes
  rw [U256.length_toBytes, show 32 = 4 + 28 by decide, Memory.read_append] at h
  have ht := congrArg (List.take 4) h
  rwa [List.take_left' (Memory.read_length _ _ _)] at ht

private theorem Packet.Matches.readCongr {p q : Packet} {owner : Address} {s s' : Frame.State}
    (hm : p.Matches owner s) (hmem : s'.memory.ByteEq s.memory) (hw : s'.world = s.world)
    (hh : q.header = p.header) (ha : q.argument = p.argument)
    (hs : StackMatches (s.memory.wordAt 64) (storageAt owner s) q.stack s'.stack)
    (hl : q.copyOfThird = true → s'.stack[0]? = s'.stack[2]?) :
    q.Matches owner s' := by
  have hfp := Memory.wordAt_eq_of_agreeOn (hmem.agreeOn 64 (64 + 32))
  have hstore : storageAt owner s' = storageAt owner s := by unfold storageAt; rw [hw]
  unfold Packet.Matches
  dsimp only
  rw [hfp, hstore, hh, ha]
  refine ⟨hs, (fun bs hbs => ?_), ?_, hl⟩
  · rw [Memory.read_eq_of_agreeOn (fun j _ _ => hmem j)]
    exact hm.2.1 bs hbs
  · rw [Memory.wordAt_eq_of_agreeOn (fun j _ _ => hmem j)]
    exact hm.2.2.1

theorem Packet.Matches.burn {p : Packet} {owner : Address} {s s' : Frame.State}
    (hm : p.Matches owner s) (h : Burn s s') : p.Matches owner s' := by
  refine hm.readCongr (by rw [h.memory_eq]; exact Memory.ByteEq.refl _) h.world_eq rfl rfl ?_ ?_
  · rw [h.stack_eq]
    exact hm.1
  · intro hl
    rw [h.stack_eq]
    exact hm.2.2.2 hl

theorem Packet.Matches.popBurn {p : Packet} {owner : Address} {s s' : Frame.State}
    {xs : List U256} (hm : p.Matches owner s) (h : PopBurn xs s s') :
    (p.pop xs.length).Matches owner s' := by
  refine hm.readCongr (q := p.pop xs.length)
    (by rw [h.memory_eq]; exact Memory.ByteEq.refl _) h.world_eq rfl rfl ?_ (fun hl => by cases hl)
  have hdrop := hm.1.drop xs.length
  rw [h.stack_eq, List.drop_left] at hdrop
  exact hdrop

private theorem Packet.Matches.store {p : Packet} {ctx : CallContext}
    {s s' : Frame.State} {i v : U256} {rest : List U256}
    (hm : p.Matches ctx.recipient s) (hs : s.stack = i :: v :: rest)
    (hpot : Machine.memoryPotential s'.machine < 2 ^ 256)
    (run : NextOp.Run ctx s (.plain .mstore) s') : p.store.Matches ctx.recipient s' := by
  obtain ⟨hst, hmem, hw⟩ := step_mstore hs run
  have hi := hm.1 0 i (hs ▸ rfl)
  have hv := hm.1 1 v (hs ▸ rfl)
  unfold Packet.store
  split
  · rename_i k hk
    split
    · rename_i hklt
      rw [hk] at hi
      have hiNat := Value.relative_toNat hi hklt
      let f := (s.memory.wordAt 64).toNat
      have hlow : 0x80 ≤ f := hi.1.1
      have hd : i.toNat = f + k.toNat := hiNat
      have hfp : s'.memory.wordAt 64 = s.memory.wordAt 64 := by
        rw [hmem, Memory.wordAt_write_disjoint _ _ _ _ (Or.inr (by omega))]
      have hstore : storageAt ctx.recipient s' = storageAt ctx.recipient s := by
        unfold storageAt
        rw [hw]
      unfold Packet.Matches
      dsimp only
      rw [hfp, hstore]
      refine ⟨?_, ?_, ?_, fun hl => by cases hl⟩
      · have hdrop := hm.1.drop 2
        rw [hs] at hdrop
        rw [hst]
        exact hdrop
      · intro bs hbs
        refine ⟨hi.1, ?_⟩
        split at hbs
        · rename_i hzero
          have hd0 : i.toNat = f := by rw [hd, hzero]; rfl
          unfold toHeader at hbs
          split at hbs
          · rename_i w hw'
            rw [hw'] at hv
            change v = w at hv
            cases hbs
            rw [hmem, hd0, hv]
            exact read_write_head _ _ _
          · cases hbs
        · split at hbs
          · rename_i hfar
            have heq : s'.memory.AgreeOn f (f + 4) s.memory := by
              rw [hmem]
              exact Memory.agreeOn_write_of_disjoint _ _ _ _ _ (Or.inr (by omega))
            rw [Memory.read_eq_of_agreeOn heq]
            exact (hm.2.1 bs hbs).2
          · cases hbs
      · split
        · rename_i hfour
          have hd4 : i.toNat = f + 4 := by rw [hd, hfour]; rfl
          rw [hmem, ← hd4, Memory.wordAt_write_self]
          exact hv
        · split
          · rename_i hfar
            rw [hmem, Memory.wordAt_write_disjoint _ _ _ _ (Or.inr (by omega))]
            exact hm.2.2.1
          · trivial
    · exact Packet.Matches.init _ _
  · rename_i k cap hk
    rw [hk] at hi
    let f := (s.memory.wordAt 64).toNat
    have hlo : f + k ≤ i.toNat := hi.2.1
    have hflow : 0x80 ≤ f := hi.1.1
    have hfp : s'.memory.wordAt 64 = s.memory.wordAt 64 := by
      rw [hmem, Memory.wordAt_write_disjoint _ _ _ _ (Or.inr (by omega))]
    have hstore : storageAt ctx.recipient s' = storageAt ctx.recipient s := by
      unfold storageAt
      rw [hw]
    unfold Packet.Matches
    dsimp only
    rw [hfp, hstore]
    refine ⟨?_, ?_, ?_, fun hl => by cases hl⟩
    · have hdrop := hm.1.drop 2
      rw [hs] at hdrop
      rw [hst]
      split
      · rename_i hcopy
        have hi' : rest[0]? = some i := by
          have he := hm.2.2.2 hcopy
          rw [hs] at he
          exact he.symm
        have hsize := memory_size_lt_memCap hpot
        change s'.memory.size < memCap at hsize
        rw [hmem] at hsize
        have hend := memory_size_write_ge s.memory i.toNat (bs := v.toBytes) (by
          intro he
          have h := congrArg List.length he
          rw [U256.length_toBytes] at h
          cases h)
        exact hdrop.set_same (x := Value.above k memCap) ⟨hi.1, hlo, by omega⟩ hi'
      · exact hdrop
    · intro bs hbs
      split at hbs
      · rename_i hfar
        refine ⟨hi.1, ?_⟩
        have heq : s'.memory.AgreeOn f (f + 4) s.memory := by
          rw [hmem]
          exact Memory.agreeOn_write_of_disjoint _ _ _ _ _ (Or.inr (by omega))
        rw [Memory.read_eq_of_agreeOn heq]
        exact (hm.2.1 bs hbs).2
      · cases hbs
    · split
      · rename_i hfar
        rw [hmem, Memory.wordAt_write_disjoint _ _ _ _ (Or.inr (by omega))]
        exact hm.2.2.1
      · trivial
  · rename_i k hk
    split
    · rename_i hlow
      rw [hk] at hi
      have hi' : i = k := hi
      have hend : i.toNat + v.toBytes.length ≤ 64 := by
        rw [U256.length_toBytes, hi']
        omega
      have hfp : s'.memory.wordAt 64 = s.memory.wordAt 64 := by
        rw [hmem, Memory.wordAt_write_disjoint _ _ _ _ (Or.inl hend)]
      have hstore : storageAt ctx.recipient s' = storageAt ctx.recipient s := by
        unfold storageAt
        rw [hw]
      unfold Packet.Matches
      dsimp only
      rw [hfp, hstore]
      refine ⟨?_, ?_, trivial, fun hl => by cases hl⟩
      · have hdrop := hm.1.drop 2
        rw [hs] at hdrop
        rw [hst]
        exact hdrop
      · intro bs hbs
        have h := hm.2.1 bs hbs
        refine ⟨h.1, ?_⟩
        let f := (s.memory.wordAt 64).toNat
        have hf : 0x80 ≤ f := h.1.1
        have ha : s'.memory.AgreeOn f (f + 4) s.memory := by
          rw [hmem]
          exact Memory.agreeOn_write_of_disjoint _ _ _ _ _ (Or.inl (by omega))
        rw [Memory.read_eq_of_agreeOn ha]
        exact h.2
    · exact Packet.Matches.init _ _
  · exact Packet.Matches.init _ _

private theorem Packet.Matches.load {p : Packet} {ctx : CallContext}
    {s s' : Frame.State} {i : U256} {rest : List U256}
    (hm : p.Matches ctx.recipient s) (hs : s.stack = i :: rest)
    (hgood : i = 64 → FpGood (s.memory.wordAt 64))
    (run : NextOp.Run ctx s (.plain .mload) s') : p.load.Matches ctx.recipient s' := by
  obtain ⟨hst, hmem, hw⟩ := step_mload hs run
  refine hm.readCongr (q := p.load) hmem hw rfl rfl ?_ (fun hl => by cases hl)
  have hdrop := hm.1.drop 1
  rw [hs] at hdrop
  rw [hst]
  apply StackMatches.cons ?_ hdrop
  split
  · rename_i h
    have hi := hm.1 0 i (hs ▸ rfl)
    rw [h] at hi
    change i = 64 at hi
    subst i
    refine ⟨hgood rfl, ?_⟩
    rw [U256.add_zero]
    rfl
  · trivial

private theorem Packet.Matches.sload {p : Packet} {ctx : CallContext}
    {s s' : Frame.State} {i : U256} {rest : List U256} {spec : StorageSpec}
    (hm : p.Matches ctx.recipient s) (hs : s.stack = i :: rest)
    (hwords : spec.Holds (storageAt ctx.recipient s))
    (run : NextOp.Run ctx s (.plain .sload) s') : (p.sload spec).Matches ctx.recipient s' := by
  obtain ⟨hst, hmem, hw⟩ := step_sload hs run
  refine hm.readCongr (q := p.sload spec) (by rw [hmem]; exact Memory.ByteEq.refl _)
    hw rfl rfl ?_ (fun hl => by cases hl)
  have hdrop := hm.1.drop 1
  rw [hs] at hdrop
  rw [hst]
  apply StackMatches.cons ?_ hdrop
  split
  · rename_i k hk
    have hi := hm.1 0 i (hs ▸ rfl)
    rw [hk] at hi
    change i = k at hi
    subst i
    cases he : spec k with
    | none => rfl
    | some w => exact hwords k w he
  · trivial


private theorem Packet.Matches.shape {p : Packet} {ctx : CallContext}
    {s s' : Frame.State} {sh : Shape} (hm : p.Matches ctx.recipient s)
    (hmem : s'.memory.ByteEq s.memory) (hw : s'.world = s.world)
    (hs : sh.Holds s.stack s'.stack) : (p.shape sh).Matches ctx.recipient s' := by
  cases sh with
  | pops n push =>
    obtain ⟨args, rest, hstack, hlen, hout⟩ := hs
    have hdrop := hm.1.drop n
    have hd : s.stack.drop n = rest := by rw [hstack, ← hlen, List.drop_left]
    rw [hd] at hdrop
    cases push with
    | false =>
      change s'.stack = rest at hout
      refine hm.readCongr (q := p.pop n) hmem hw rfl rfl ?_ (fun hl => by cases hl)
      rw [hout]
      exact hdrop
    | true =>
      obtain ⟨w, hw'⟩ := hout
      refine hm.readCongr (q := (p.pop n).push .unknown) hmem hw rfl rfl ?_ (fun hl => by cases hl)
      rw [hw']
      exact StackMatches.cons trivial hdrop
  | shuffle sh =>
    cases sh with
    | dup i =>
      simp only [Shape.Holds, Shuffle.apply, Option.map_eq_some_iff] at hs
      obtain ⟨a, ha, hst⟩ := hs
      refine hm.readCongr (q := p.shape (.shuffle (.dup i))) hmem hw rfl rfl ?_ ?_
      · rw [← hst]
        exact StackMatches.cons (hm.1 i a ha) hm.1
      · intro hi
        have hi' : i = 1 := beq_iff_eq.mp hi
        subst i
        rw [← hst]
        exact ha.symm
    | swap i =>
      cases hstack : s.stack with
      | nil =>
        simp only [Shape.Holds, Shuffle.apply, hstack, Jaune.List.swap, reduceCtorEq] at hs
      | cons v vs =>
        simp only [Shape.Holds, Shuffle.apply, hstack, Jaune.List.swap, Option.bind_eq_bind,
          Option.bind_eq_some_iff, Option.some.injEq] at hs
        obtain ⟨w, hget, hout⟩ := hs
        refine hm.readCongr (q := p.shape (.shuffle (.swap i))) hmem hw rfl rfl ?_
          (fun hl => by cases hl)
        have htail := hm.1.drop 1
        rw [List.drop_one, hstack] at htail
        have hv := hm.1 0 v (hstack ▸ rfl)
        have hw' := hm.1 (i + 1) w (by rw [hstack]; exact hget)
        rw [← hout]
        exact StackMatches.cons hw' (htail.set hv i)
    | exchange _ _ => exact Packet.Matches.init _ _

private theorem Packet.Matches.quiet {p : Packet} {ctx : CallContext}
    {s s' : Frame.State} {n : NextOp} (hm : p.Matches ctx.recipient s)
    (run : NextOp.Run ctx s n s') (hkeep : nextOpPreservesWorld n && nextOpPreservesMem n = true)
    {sh : Shape} (hsh : nextShape n = some sh) : (p.shape sh).Matches ctx.recipient s' := by
  obtain ⟨hw, hmem⟩ := Bool.and_eq_true_iff.mp hkeep
  have hn : ∀ x, n ≠ .message x := by
    rintro x rfl
    cases hw
  exact hm.shape (NextOp.Run.byteEq_of_preservesMem hmem run) (NextOp.Run.world_eq_of_preservesWorld hw run)
    (nodeRun_shape hsh hn (.of_nextOpRun run))

private theorem Packet.Matches.binary {p : Packet} {ctx : CallContext}
    {s s' : Frame.State} {op : PlainOp} {f : U256 → U256 → U256} {g : Value → Value → Value}
    {cost : Nat} {available : OpcodeRules → Bool}
    (hm : p.Matches ctx.recipient s) (run : NextOp.Run ctx s (.plain op) s')
    (hfamily : PlainOp.family op = .word { WordRow.binary f cost with available })
    (hf : ∀ x y a b, x.Matches (s.memory.wordAt 64) (storageAt ctx.recipient s) a →
      y.Matches (s.memory.wordAt 64) (storageAt ctx.recipient s) b →
      (g x y).Matches (s.memory.wordAt 64) (storageAt ctx.recipient s) (f a b)) :
    (p.bin g).Matches ctx.recipient s' := by
  obtain ⟨_, ⟨a, b⟩, rest, hst, hmem, hw, hout⟩ := step_word_ok hfamily run
  change s.stack = a :: b :: rest at hst
  change s'.stack = f a b :: rest at hout
  refine hm.readCongr (q := p.bin g) (by rw [hmem]; exact Memory.ByteEq.refl _) hw rfl rfl ?_
    (fun hl => by cases hl)
  have hd := hm.1.drop 2
  rw [hst] at hd
  rw [hout]
  exact StackMatches.cons (hf _ _ a b (hm.1 0 a (hst ▸ rfl)) (hm.1 1 b (hst ▸ rfl))) hd

private theorem preStack {ctx : CallContext} {s s' : Frame.State} {n : NextOp} {m : Nat}
    {push : Bool} (run : NextOp.Run ctx s n s') (hshape : nextShape n = some (.pops m push))
    (hn : ∀ x, n ≠ .message x) :
    ∃ args rest, s.stack = args ++ rest ∧ args.length = m := by
  obtain ⟨args, rest, hs, hl, _⟩ := nodeRun_shape hshape hn (.of_nextOpRun run)
  exact ⟨args, rest, hs, hl⟩

/-- Every successful next step preserves the packet description under the computed transfer.
The free-pointer bound is used at its load, the memory bound at a completed store, and the
storage description at a read. -/
theorem Packet.Matches.step {p : Packet} {ctx : CallContext}
    {s s' : Frame.State} {n : NextOp} {spec : StorageSpec} (hm : p.Matches ctx.recipient s)
    (hgood : n = .plain .mload → s.stack.head? = some 64 → FpGood (s.memory.wordAt 64))
    (hpot : Machine.memoryPotential s'.machine < 2 ^ 256)
    (hwords : spec.Holds (storageAt ctx.recipient s))
    (run : NextOp.Run ctx s n s') : (p.step spec n).Matches ctx.recipient s' := by
  unfold Packet.step
  split
  · obtain ⟨hst, hmem, hw⟩ := step_push run
    refine hm.readCongr (q := p.push (.constant _)) (by rw [hmem]; exact Memory.ByteEq.refl _)
      hw rfl rfl ?_ (fun hl => by cases hl)
    rw [hst]
    exact StackMatches.cons rfl hm.1
  · exact hm.binary run rfl (fun _ _ _ _ => Value.add_sound)
  · exact hm.binary run rfl (fun _ _ _ _ => Value.sub_sound)
  · exact hm.binary run rfl (fun _ _ _ _ => Value.and_sound)
  · exact hm.binary run rfl (fun _ _ _ _ => Value.constants_sound _)
  · exact hm.binary run rfl (fun _ _ _ _ => Value.constants_sound _)
  · exact hm.binary run rfl (fun _ _ _ _ => Value.constants_sound _)
  · exact hm.binary run rfl (fun _ _ _ _ => Value.constants_sound _)
  · obtain ⟨args, rest, hs, hn⟩ := preStack run (m := 1) rfl (fun _ h => by cases h)
    obtain ⟨i, rfl⟩ := List.length_eq_one_iff.mp hn
    exact hm.load hs (fun hi => hgood rfl (by rw [hi] at hs; rw [hs]; rfl)) run
  · obtain ⟨args, rest, hs, hn⟩ := preStack run (m := 1) rfl (fun _ h => by cases h)
    obtain ⟨i, rfl⟩ := List.length_eq_one_iff.mp hn
    exact hm.sload hs hwords run
  · obtain ⟨args, rest, hs, hn⟩ := preStack run (m := 2) rfl (fun _ h => by cases h)
    obtain ⟨i, v, rfl⟩ := List.length_eq_two.mp hn
    exact hm.store hs hpot run
  · split
    · rename_i hkeep
      split
      · rename_i sh hsh
        exact hm.quiet run hkeep hsh
      · exact Packet.Matches.init _ _
    · exact Packet.Matches.init _ _

/-- An entry description must be a weakening of the description at its incoming edge. -/
def Packet.le (p q : Packet) : Bool :=
  stackLe p.stack q.stack &&
    decide (q.header = none ∨ p.header = q.header) &&
    p.argument.le q.argument &&
    decide (q.copyOfThird = true → p.copyOfThird = true)

theorem Packet.Matches.weaken {p q : Packet} {s : Frame.State} {a : Address}
    (hm : p.Matches a s) (h : p.le q = true) : q.Matches a s := by
  simp only [Packet.le, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hst, hhead⟩, harg⟩, hlink⟩ := h
  refine ⟨hm.1.weaken hst, ?_, Value.le_sound harg hm.2.2.1, fun he => hm.2.2.2 (hlink he)⟩
  intro bs hh
  rcases hhead with hn | he
  · rw [hn] at hh
    cases hh
  · exact hm.2.1 bs (he.trans hh)

end Blanc.Lift.CallDataTrack
