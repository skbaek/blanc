import Blanc.Lift.DispatchSuffix
import Blanc.Lift.SolcStringDecode
import Blanc.Uniswap.V4.Usdc.StringWrite
import Blanc.Uniswap.V4.Usdc.V2RoleFrame
import Blanc.Uniswap.V4.Usdc.V2StringTags

/-! # Storage before and after the USDC string writer

After the writer returns the name initializer stores the domain separator
and version. The symbol initializer migrates blacklist entries as well.
The key checker starts again at the exact return to the caller. -/

namespace Blanc.V4.Usdc.Upgrade

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.BinaryDispatch Blanc.Lift.Keys
open Blanc.Lift.SolcStringStore Blanc.Lift.SolcStringDecode Blanc.V4.Headline

variable {F x : Frame.Run.Node} {c : Cert} {e : Option Frame.Run.Node}
    {t : Tags} {j n : Nat} {f : SFunc}

def postKey : SVal → Bool
  | .const k => k.toNat == 15 || k.toNat == 18
  | .hash _ (.const b) d => d == 0 && (b.toNat == 3 || b.toNat == 9)
  | _ => false

private theorem postKind (asUsdc : RunsAs usdc F.start.context = true)
    (accepted : Accepted F postKey x) : UsdcStoreKind F x := by
  obtain ⟨v, ok, hit⟩ := accepted
  unfold postKey at ok
  split at ok
  · rename_i k
    change SStoreKey x = k at hit
    simp only [Bool.or_eq_true, beq_iff_eq] at ok
    refine .plain ?_ ?_ ?_
    · rw [hit]
      unfold usdcPlainSlots
      omega
    · rw [hit]
      intro h
      omega
    · simp only [hit, usdcStringSlots, List.mem_cons, List.not_mem_nil, or_false]
      intro h
      omega
  · simp only [Bool.and_eq_true, beq_iff_eq] at ok
    obtain ⟨rfl, _⟩ := ok
    rw [SVal.Matches] at hit
    obtain ⟨key, base, _, _, seen, store⟩ := hit
    rw [U256.add_zero] at store
    exact (frameMapping asUsdc seen store).1
  · cases ok

abbrev Origin (F : Frame.Run.Node) : SpineOrigin := ⟨some F⟩

abbrev Region (F : Frame.Run.Node) := LocatedStores (Origin F) (UsdcStoreKind F)

/-- Certificate facts for a string assignment and its caller's remaining code. -/
structure Checked (c : Cert) (t : Tags) (j n : Nat) (f : SFunc) (ids : List Nat) : Prop where
  writer : c.prog[j]? = some (helper t) ∧ Entries t c
  shape : c.entries[j]?.map (fun a => (a.frame.length, a.rets)) = some (4, 1)
  quiet : entriesNoSStore c.prog (List.replicate c.prog.length false) = true
  entries : entriesK c.prog c.entries (unknownEntries c ids) postKey (fun _ => true) = true
  suffix : checkK c.entries (unknownEntries c ids) postKey (fun _ => true) (unknownStack (n + 3)) f = true

def assign (ret dest : Label) (field : UInt8) (j : Nat) (f : SFunc) : SFunc :=
  .dest (.next (tag ret) (.next (byte field) (.next (.plain (.dup 3))
    (.next (.plain (.dup 3)) (.next (tag dest) (.callNext j f))))))

theorem Checked.assignStores {ids : List Nat} {p : Nat} {field : UInt8} {ret dest : Label}
    {len ptr : U256} {rest : List U256}
    (checked : Checked c t j n f ids) (asUsdc : RunsAs usdc F.start.context = true)
    (slot : p ∈ usdcStringSlots) (word : Bytes.toU256 [field] = p.toU256)
    (hs : SFunc.RunPrefix c x (assign ret dest field j f) e)
    (hst : x.start.state.stack = len :: ptr :: rest) (enough : n ≤ rest.length)
    (small : len.toNat ≤ 2 ^ 32) (safe : ptr.toNat ≤ 2 ^ 32 + 36)
    (returned : ∀ mid, e = some mid → SFunc.RunPrefix c mid (.dest (.last .stop)) none) :
    Region F x e := by
  have : SpineStep (fun a b => Region F a b) := inferInstanceAs (SpineStep (LocatedStores (Origin F) (UsdcStoreKind F)))
  have : SpineCut (fun a b => Region F a b) := inferInstanceAs (SpineCut (LocatedStores (Origin F) (UsdcStoreKind F)))
  have hc : x.start.context = x.start.context := rfl
  have hm : x.start.state.memory.ByteEq x.start.state.memory := fun _ => rfl
  have hw : x.start.state.world = x.start.state.world := rfl
  unfold assign at hs
  step_spine_all
  refine callSuffix (n := n + 3) checked.writer.1 ?_ hs hst ?_ ?_
  · intro entry found
    have shape := checked.shape
    rw [found, Option.map_some, Option.some.injEq, Prod.mk.injEq] at shape
    rw [shape.1, shape.2]
    simp only [List.length_cons]
    omega
  · intro y endN run stack
    rw [word] at stack
    exact stringStores checked.writer.2 checked.quiet slot small safe run stack
  · intro y run depth loc z mem st
    exact postKind asUsdc (suffixKeys checked.entries checked.suffix run depth returned loc z mem st)

open Blanc.Lift.Usdc.ImplV2 in
theorem nameV2 : Checked cert v2StringTags 68 1 t_365e_c18 [69] :=
  ⟨v2StringWriter, rfl, by decide +kernel, by decide +kernel, by decide +kernel⟩

open Blanc.Lift.Usdc.ImplV2_1 in
theorem nameV21 : Checked cert v21StringTags 64 1 t_327a_c5 [65] :=
  ⟨v21StringWriter, rfl, by decide +kernel, by decide +kernel, by decide +kernel⟩

open Blanc.Lift.Usdc.Impl in
theorem nameV22 : Checked cert v22StringTags 74 1 t_3786_c5 [75, 77] :=
  ⟨v22StringWriter, rfl, by decide +kernel, by decide +kernel, by decide +kernel⟩

open Blanc.Lift.Usdc.Impl in
theorem symbolV22 : Checked cert v22StringTags 74 3 t_2556_c55 [10, 86, 96, 101, 109] :=
  ⟨v22StringWriter, rfl, by decide +kernel, by decide +kernel, by decide +kernel⟩

end Blanc.V4.Usdc.Upgrade
