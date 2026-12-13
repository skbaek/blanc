import Blanc.Chain.DidCallSites
import Blanc.Lift.DispatchSuffix
import Blanc.Lift.SolcStringDecode
import Blanc.Composition.Uniswap.V4.Usdc.PackedMigrationLoop
import Blanc.Composition.Uniswap.V4.Usdc.StringWrite
import Blanc.Composition.Uniswap.V4.Usdc.V2RoleFrame
import Blanc.Composition.Uniswap.V4.Usdc.V2StringTags

/-! # Storage before and after the USDC string writer

After the writer returns the name initializer stores the domain separator
and version. The symbol initializer migrates blacklist entries as well.
The key checker starts again at the exact return to the caller. -/

namespace Blanc.V4.Usdc.Upgrade

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.BinaryDispatch Blanc.Lift.Keys
open Blanc.Lift.SolcStringStore Blanc.Lift.SolcStringDecode Blanc.Lift.SolcPush Blanc.V4.Headline

variable {F x : Frame.Run.Node} {c : Cert} {e : Option Frame.Run.Node}
    {t : Tags} {j n : Nat} {f : SFunc}

def postKey (n : Nat) : SVal → Bool
  | .const k => k.toNat == 15 || k.toNat == 18
  | .hash _ (.const b) d => n == 3 && d == 0 && (b.toNat == 3 || b.toNat == 9)
  | _ => false

def Post (F x : Frame.Run.Node) : Prop :=
  (SStoreKey x).toNat = 15 ∨ (SStoreKey x).toNat = 18 ∨
    word F.start.context.calldata = 0x430239b4 ∧
    ∃ (key : U256) (base : Nat), (base = 3 ∨ base = 9) ∧
      (mapPre key.toBytes base, 0) ∈ usdcFrameRefs F ∧
      (SStoreKey x).toNat = hashSlot (mapPre key.toBytes base) 0 ∧ Packed.MoveFlags.Safe x

private def AfterWrite (F : Frame.Run.Node) (n : Nat) (x : Frame.Run.Node) : Prop :=
  Accepted F (postKey n) x ∧ (n = 3 → Packed.MoveFlags.Safe x)

private theorem postKind (symbol : n = 3 → word F.start.context.calldata = 0x430239b4) (asUsdc : RunsAs usdc F.start.context = true)
    (accepted : AfterWrite F n x) : UsdcStoreKind F x ∧ Post F x := by
  obtain ⟨⟨v, ok, hit⟩, safe⟩ := accepted
  unfold postKey at ok
  split at ok
  · rename_i k
    change SStoreKey x = k at hit
    simp only [Bool.or_eq_true, beq_iff_eq] at ok
    refine ⟨.plain ?_ ?_ ?_, ?_⟩
    · rw [hit]
      unfold usdcPlainSlots
      omega
    · rw [hit]
      intro h
      omega
    · simp only [hit, usdcStringSlots, List.mem_cons, List.not_mem_nil, or_false]
      intro h
      omega
    · unfold Post
      rw [hit]
      exact ok.imp id Or.inl
  · rename_i _ b _
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at ok
    obtain ⟨⟨three, rfl⟩, baseOk⟩ := ok
    rw [SVal.Matches] at hit
    obtain ⟨key, base, _, fixed, seen, store⟩ := hit
    change base = b at fixed
    subst base
    rw [U256.add_zero] at store
    obtain ⟨kind, used, eq⟩ := frameMapping asUsdc seen store
    exact ⟨kind, .inr (.inr ⟨symbol three, key, b.toNat, baseOk, used, eq, safe three⟩)⟩
  · cases ok

/-- Once a long header has been written, every store through the end of
the frame belongs either to the same assignment or to the checked suffix. -/
def Header (F : Frame.Run.Node) (slot old len : U256) : Prop :=
  ∃ h ∈ Frame.Run.spine F.run, IsSStoreNode h ∧ SStoreKey h = slot ∧
    SStoreVal h = 1 + (len + len) ∧
    SpineSStoreP h (fun z => Write slot old len z ∨ Post F z)

def Detail (F x : Frame.Run.Node) : Prop :=
  Post F x ∨ ∃ (p : Nat) (old len : U256), p ∈ usdcStringSlots ∧
    len.toNat < 2 ^ 255 ∧ Write p.toU256 old len x ∧
    (32 ≤ len.toNat → Header F p.toU256 old len)

def Classified (F x : Frame.Run.Node) : Prop :=
  UsdcStoreKind F x ∧ Detail F x

private theorem writerDetails {mask : List Bool} {p : Nat} {len ptr : U256} {rest : List U256}
    (entries : Entries t c) (quiet : entriesNoSStore c.prog mask = true)
    (slot : p ∈ usdcStringSlots) (small : len.toNat ≤ 2 ^ 32) (safe : ptr.toNat ≤ 2 ^ 32 + 36)
    (symbol : n = 3 → word F.start.context.calldata = 0x430239b4)
    (asUsdc : RunsAs usdc F.start.context = true)
    (run : SFunc.RunPrefix c x (helper t) e)
    (stack : x.start.state.stack = len :: ptr :: p.toU256 :: rest)
    (loc : (⟨some F⟩ : SpineOrigin).At x)
    (after : ∀ mid, e = some mid → SpineSStoreP mid (AfterWrite F n)) :
    SpineSStoreP x (Classified F) := by
  have room : p.toU256.toBytes.keccak.toNat + (len.toNat + 31) / 32 < 2 ^ 256 := by
    have bound : p.toU256.toBytes.keccak.toNat + 2 ^ 250 ≤ 2 ^ 256 := stringTail_room slot
    omega
  let old := (x.start.state.world.state.get x.start.context.recipient).storage.get p.toU256
  let R := fun z => (Write p.toU256 old len z ∧ (32 ≤ len.toNat → LongHeader x p.toU256 len)) ∨
    AfterWrite F n z
  have all : SpineSStoreP x R := by
    refine storesWithHeader (P := R) entries quiet run stack room (by omega)
      (fun _ write seen => .inl ⟨write, seen⟩) ?_
    exact fun mid eq y mem st => .inr (after mid eq y mem st)
  intro y mem st
  rcases all y mem st with ⟨write, seen⟩ | post
  · refine ⟨stringWrite_kind slot (by omega) write, .inr ⟨p, old, len, slot, by omega, write, ?_⟩⟩
    intro large
    obtain ⟨h, member, store, key, value⟩ := seen large
    refine ⟨h, (loc F rfl).subset member, store, key, value, ?_⟩
    intro z mz hit
    exact (all z (CallView.spine_mem_trans member mz) hit).imp And.left (fun a => (postKind symbol asUsdc a).2)
  · obtain ⟨kind, detail⟩ := postKind symbol asUsdc post
    exact ⟨kind, .inl detail⟩

abbrev Origin (F : Frame.Run.Node) : SpineOrigin := ⟨some F⟩

abbrev Region (F : Frame.Run.Node) := LocatedStores (Origin F) (Classified F)

/-- Certificate facts for a string assignment and its caller's remaining code. -/
structure Checked (c : Cert) (t : Tags) (j n : Nat) (f : SFunc) (ids : List Nat) : Prop where
  writer : c.prog[j]? = some (helper t) ∧ Entries t c
  shape : c.entries[j]?.map (fun a => (a.frame.length, a.rets)) = some (4, 1)
  quiet : entriesNoSStore c.prog (List.replicate c.prog.length false) = true
  entries : entriesK c.prog c.entries (unknownEntries c ids) (postKey n) (fun _ => true) = true
  suffix : checkK c.entries (unknownEntries c ids) (postKey n) (fun _ => true) (unknownStack (n + 3)) f = true
  migration : n = 3 → ∀ {y endN}, SFunc.RunPrefix c y f endN → n + 3 ≤ y.start.state.stack.length →
    (∀ mid, endN = some mid → SFunc.RunPrefix c mid (.dest (.last .stop)) none) →
    SpineSStoreP y Packed.MoveFlags.Safe

def assign (ret dest : Label) (field : UInt8) (j : Nat) (f : SFunc) : SFunc :=
  .dest (.next (tag ret) (.next (byte field) (.next (.plain (.dup 3))
    (.next (.plain (.dup 3)) (.next (tag dest) (.callNext j f))))))

theorem Checked.assignStores {ids : List Nat} {p : Nat} {field : UInt8} {ret dest : Label}
    {len ptr : U256} {rest : List U256}
    (checked : Checked c t j n f ids) (asUsdc : RunsAs usdc F.start.context = true)
    (symbol : n = 3 → BinaryDispatch.word F.start.context.calldata = 0x430239b4)
    (slot : p ∈ usdcStringSlots) (word : Bytes.toU256 [field] = p.toU256)
    (hs : SFunc.RunPrefix c x (assign ret dest field j f) e)
    (hst : x.start.state.stack = len :: ptr :: rest) (enough : n ≤ rest.length)
    (small : len.toNat ≤ 2 ^ 32) (safe : ptr.toNat ≤ 2 ^ 32 + 36)
    (returned : ∀ mid, e = some mid → SFunc.RunPrefix c mid (.dest (.last .stop)) none) :
    Region F x e := by
  have : SpineStep (fun a b => Region F a b) := inferInstanceAs (SpineStep (LocatedStores (Origin F) (Classified F)))
  have : SpineCut (fun a b => Region F a b) := inferInstanceAs (SpineCut (LocatedStores (Origin F) (Classified F)))
  have hc : x.start.context = x.start.context := rfl
  have hm : x.start.state.memory.ByteEq x.start.state.memory := fun _ => rfl
  have hw : x.start.state.world = x.start.state.world := rfl
  unfold assign at hs
  step_spine_all
  refine callSuffixWith (R := AfterWrite F n) (n := n + 3) checked.writer.1 ?_ hs hst ?_ ?_
  · intro entry found
    have shape := checked.shape
    rw [found, Option.map_some, Option.some.injEq, Prod.mk.injEq] at shape
    rw [shape.1, shape.2]
    simp only [List.length_cons]
    omega
  · intro y endN run stack
    rw [word] at stack
    exact writerDetails checked.writer.2 checked.quiet slot small safe symbol asUsdc run stack
  · intro y run depth loc z mem st
    exact ⟨suffixKeys checked.entries checked.suffix run depth returned loc z mem st,
      fun three => checked.migration three run depth returned z mem st⟩

open Blanc.Lift.Usdc.ImplV2 in
theorem nameV2 : Checked cert v2StringTags 68 1 t_365e_c18 [69] :=
  ⟨v2StringWriter, rfl, by decide +kernel, by decide +kernel, by decide +kernel,
    fun h => by cases h⟩

open Blanc.Lift.Usdc.ImplV2_1 in
theorem nameV21 : Checked cert v21StringTags 64 1 t_327a_c5 [65] :=
  ⟨v21StringWriter, rfl, by decide +kernel, by decide +kernel, by decide +kernel,
    fun h => by cases h⟩

open Blanc.Lift.Usdc.Impl in
theorem nameV22 : Checked cert v22StringTags 74 1 t_3786_c5 [75, 77] :=
  ⟨v22StringWriter, rfl, by decide +kernel, by decide +kernel, by decide +kernel,
    fun h => by cases h⟩

open Blanc.Lift.Usdc.Impl in
theorem symbolV22 : Checked cert v22StringTags 74 3 t_2556_c55 [10, 86, 96, 101, 109] :=
  ⟨v22StringWriter, rfl, by decide +kernel, by decide +kernel, by decide +kernel,
    fun _ => Packed.MoveFlags.suffix⟩

end Blanc.V4.Usdc.Upgrade
