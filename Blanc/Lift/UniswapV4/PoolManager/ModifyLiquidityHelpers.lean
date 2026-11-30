import Blanc.Lift.Store
import Blanc.Lift.UniswapV4.PoolManager.Lift
import Blanc.Lift.UniswapV4.PoolManager.Layout
import Jaune.WordFacts

/-!
# Shared stepping combinators and callee lemmas for `modifyLiquidity`

Provides computable `noSStoreMask` and `noMemWriteOnRetMask` certificates over `PoolManager.cert`,
CPS-style `SFunc.RunSpine` advancement helpers preserving `SpineSeg`, and modular postconditions
for the internal helpers of `modifyLiquidity`:
`c153`/`c143`/`c138` (allocators), `c133` (`decodePoolKey`), `c44`/`c205`/`c200`/`c171` (hook calldata
encoder), `c139` (`callHook`), `c31`/`c32`/`c33`/`c34` (`beforeModifyLiquidity` hook dispatch), and
`c170` (`flipTick`).
-/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift

/-! ### Computable `SSTORE`-free and return-memory-preserving masks -/

/-- Boolean mask over `List.range n` selecting the indices in `ks`. -/
def maskOfList (n : Nat) (ks : List Nat) : List Bool :=
  (List.range n).map (fun k => ks.contains k)

/-- All entries reachable from `c222` (`modifyLiquidity`) that contain zero `SSTORE`s. -/
def noSStoreEntries : List Nat :=
  [21, 22, 23, 44, 46, 52, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78,
   79, 80, 81, 82, 118, 119, 120, 128, 129, 133, 134, 135, 136, 138, 139, 143, 153, 157, 160, 161,
   162, 164, 165, 166, 167, 169, 171, 173, 174, 178, 179, 180, 181, 182, 184, 191, 193, 195, 198,
   199, 200, 201, 204, 205, 206]

def noSStoreMask : List Bool :=
  maskOfList cert.prog.length noSStoreEntries

theorem entriesNoSStore_ok : entriesNoSStore cert.prog noSStoreMask = true := by
  decide +kernel

/-- Returning paths of these entries never write to memory (revert-only writes ignored). -/
def noMemWriteOnRetEntries : List Nat :=
  [46, 52, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82,
   118, 119, 120, 128, 134, 135, 136, 160, 161, 162, 164, 165, 166, 169, 173, 174, 178, 179, 180,
   181, 182, 184, 191, 201]

def noMemWriteOnRetMask : List Bool :=
  maskOfList cert.prog.length noMemWriteOnRetEntries

theorem entriesNoMemWriteOnRet_ok :
    entriesNoMemWriteOnRet cert.prog noMemWriteOnRetMask = true := by
  decide +kernel

theorem spineSStore_of_noSStoreEntry {k : Nat} {g : SFunc} {nd : Frame.Run.Node}
    {endN : Option Frame.Run.Node} {P : Frame.Run.Node → Prop}
    (hmk : noSStoreMask.getD k false = true) (hg : cert.prog[k]? = some g)
    (hs : SFunc.RunSpine cert nd g endN)
    (hend : ∀ mid, endN = some mid → SpineSStoreP mid P) :
    SpineSStoreP nd P :=
  SFunc.RunSpine.noSStore_of_entry entriesNoSStore_ok hmk hg hs hend

theorem mem_byteEq_of_noMemWriteOnRetEntry {k : Nat} {g : SFunc} {nd mid : Frame.Run.Node}
    (hmk : noMemWriteOnRetMask.getD k false = true) (hg : cert.prog[k]? = some g)
    (hs : SFunc.RunSpine cert nd g (some mid)) :
    mid.start.state.memory.ByteEq nd.start.state.memory :=
  SFunc.RunSpine.noMemWriteOnRet_of_entry entriesNoMemWriteOnRet_ok hmk hg hs

/-! ### Memory and `U256` arithmetic helpers -/

theorem Memory.byteEq_refl (m : Memory) : m.ByteEq m :=
  fun _ => rfl

theorem Memory.byteEq_symm {m₁ m₂ : Memory} (h : m₁.ByteEq m₂) : m₂.ByteEq m₁ :=
  fun j => (h j).symm

theorem Memory.byteEq_trans {m₁ m₂ m₃ : Memory} (h12 : m₁.ByteEq m₂) (h23 : m₂.ByteEq m₃) :
    m₁.ByteEq m₃ :=
  fun j => (h12 j).trans (h23 j)

theorem Memory.byteEq_write_congr {m₁ m₂ : Memory} (h : m₁.ByteEq m₂) (i : Nat) (bs : Bytes) :
    (m₁.write i bs).ByteEq (m₂.write i bs) := by
  intro j
  by_cases h1 : i ≤ j ∧ j < i + bs.length
  · rw [Memory.byteAt_write_in h1.1 h1.2, Memory.byteAt_write_in h1.1 h1.2]
  · rw [not_and_or, Nat.not_le, Nat.not_lt] at h1
    rcases h1 with hlt | hge
    · rw [Memory.byteAt_write_of_lt hlt, Memory.byteAt_write_of_lt hlt]
      exact h j
    · rw [Memory.byteAt_write_of_ge hge, Memory.byteAt_write_of_ge hge]
      exact h j

theorem Memory.agreeOn_of_byteEq {m₁ m₂ : Memory} {lo hi : Nat} (h : m₁.ByteEq m₂) :
    m₁.AgreeOn lo hi m₂ :=
  fun j _ _ => h j

theorem Memory.agreeOn_of_byteEq_left {m₁ m₂ m₃ : Memory} {lo hi : Nat}
    (h12 : m₁.ByteEq m₂) (h23 : m₂.AgreeOn lo hi m₃) : m₁.AgreeOn lo hi m₃ :=
  fun j h1 h2 => (h12 j).trans (h23 j h1 h2)

theorem Memory.agreeOn_of_byteEq_right {m₁ m₂ m₃ : Memory} {lo hi : Nat}
    (h12 : m₁.AgreeOn lo hi m₂) (h23 : m₂.ByteEq m₃) : m₁.AgreeOn lo hi m₃ :=
  fun j h1 h2 => (h12 j h1 h2).trans (h23 j)

theorem Memory.agreeOn_write_of_ge (m : Memory) (lo hi i : Nat) (bs : Bytes) (hge : hi ≤ i) :
    (m.write i bs).AgreeOn lo hi m :=
  Memory.agreeOn_write_of_disjoint m i lo hi bs (Or.inr hge)

theorem Memory.agreeOn_write_of_lt (m : Memory) (lo hi i : Nat) (bs : Bytes)
    (hlt : i + bs.length ≤ lo) : (m.write i bs).AgreeOn lo hi m :=
  Memory.agreeOn_write_of_disjoint m i lo hi bs (Or.inl hlt)

theorem Memory.wordAt_eq_of_agreeOn_off {m₁ m₂ : Memory} {lo hi i : Nat}
    (hag : m₁.AgreeOn lo hi m₂) (h1 : lo ≤ i) (h2 : i + 32 ≤ hi) :
    m₁.wordAt i = m₂.wordAt i :=
  Memory.wordAt_eq_of_agreeOn (Memory.agreeOn_mono hag h1 h2)

theorem Memory.read_eq_of_byteEq {m₁ m₂ : Memory} (h : m₁.ByteEq m₂) (i sz : Nat) :
    (m₁.read i sz).1 = (m₂.read i sz).1 :=
  Memory.read_eq_of_agreeOn (Memory.agreeOn_of_byteEq h)

private theorem uint64_or_eq_zero {a b : UInt64} (h : a ||| b = 0) : a = 0 ∧ b = 0 := by
  have hn := congrArg UInt64.toNat h
  rw [UInt64.toNat_or] at hn
  have hz := Nat.or_eq_zero_iff.mp hn
  exact ⟨UInt64.toNat_inj.mp hz.1, UInt64.toNat_inj.mp hz.2⟩

theorem u256_or_eq_zero_iff {a b : U256} : a ||| b = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    rcases a with ⟨⟨a3, a2⟩, ⟨a1, a0⟩⟩
    rcases b with ⟨⟨b3, b2⟩, ⟨b1, b0⟩⟩
    change (⟨⟨a3 ||| b3, a2 ||| b2⟩, ⟨a1 ||| b1, a0 ||| b0⟩⟩ : U256) = ⟨⟨0, 0⟩, ⟨0, 0⟩⟩ at h
    obtain ⟨hh, hl⟩ := Prod.mk.inj h
    obtain ⟨h3, h2⟩ := Prod.mk.inj hh
    obtain ⟨h1, h0⟩ := Prod.mk.inj hl
    obtain ⟨rfl, rfl⟩ := uint64_or_eq_zero h3
    obtain ⟨rfl, rfl⟩ := uint64_or_eq_zero h2
    obtain ⟨rfl, rfl⟩ := uint64_or_eq_zero h1
    obtain ⟨rfl, rfl⟩ := uint64_or_eq_zero h0
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    rfl

theorem toNat_lt_64_of_gtCheck_max64_eq_zero {x : U256}
    (h : U256.gtCheck x (Nat.toU256 0xffffffffffffffff) = 0) :
    x.toNat < 2 ^ 64 := by
  have hnot := U256.not_lt_of_ltCheck_eq_zero (x := Nat.toU256 0xffffffffffffffff) (y := x) h
  rw [U256.lt_iff_toNat_lt_toNat, U256.toNat_toU256_of_lt (by omega)] at hnot
  omega

theorem toNat_le_of_ltCheck_eq_zero {x y : U256} (h : U256.ltCheck x y = 0) :
    y.toNat ≤ x.toNat := by
  have hnot := U256.not_lt_of_ltCheck_eq_zero h
  rw [U256.lt_iff_toNat_lt_toNat] at hnot
  omega

private theorem shiftLeft_or_le_of_le {k p q p' q' : Nat}
    (hp : p ≤ p') (hq : q ≤ q') (hl : q < 2 ^ k) (hr : q' < 2 ^ k) :
    (p <<< k ||| q) ≤ (p' <<< k ||| q') := by
  rw [← Nat.shiftLeft_add_eq_or_of_lt hl, ← Nat.shiftLeft_add_eq_or_of_lt hr,
    Nat.shiftLeft_eq, Nat.shiftLeft_eq]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ hp) hq

theorem toNat_and_mask_align32 (x : U256) :
    (x &&& Nat.toU256 (2 ^ 256 - 32)).toNat ≤ x.toNat := by
  have hu64 : ∀ a b : UInt64, (a &&& b).toNat ≤ a.toNat := fun a b => by
    rw [UInt64.toNat_and]; exact Nat.and_le_left
  have hu128 : ∀ a b : U128, (a &&& b).toNat ≤ a.toNat := fun a b => by
    change U128.toNat ⟨a.1 &&& b.1, a.2 &&& b.2⟩ ≤ U128.toNat a
    simp only [U128.toNat]
    exact shiftLeft_or_le_of_le (hu64 a.1 b.1) (hu64 a.2 b.2)
      (UInt64.toNat_lt _) (UInt64.toNat_lt _)
  change U256.toNat ⟨x.1 &&& (Nat.toU256 (2 ^ 256 - 32)).1,
    x.2 &&& (Nat.toU256 (2 ^ 256 - 32)).2⟩ ≤ U256.toNat x
  simp only [U256.toNat]
  exact shiftLeft_or_le_of_le (hu128 _ _) (hu128 _ _) U128.toNat_lt U128.toNat_lt

theorem toNat_round32_lt {x : U256} (hx : x.toNat + 64 < 2 ^ 256) :
    ((x + 0x1f) &&& Nat.toU256 (2 ^ 256 - 32)).toNat ≤ x.toNat + 0x1f := by
  refine Nat.le_trans (toNat_and_mask_align32 _) ?_
  have hlt : x.toNat + (Nat.toU256 0x1f).toNat < 2 ^ 256 := by
    rw [U256.toNat_toU256_of_lt (by omega)]; omega
  rw [show (0x1f : U256) = Nat.toU256 0x1f from rfl, U256.toNat_add_toU256_of_lt (by omega)]

theorem toNat_round63_le {x : U256} (hx : x.toNat + 64 < 2 ^ 256) :
    ((x + 0x3f) &&& Nat.toU256 (2 ^ 256 - 32)).toNat ≤ x.toNat + 0x3f := by
  refine Nat.le_trans (toNat_and_mask_align32 _) ?_
  rw [show (0x3f : U256) = Nat.toU256 0x3f from rfl, U256.toNat_add_toU256_of_lt (by omega)]

/-! ### `SpineSeg` and CPS `SFunc.RunSpine` combinators -/

theorem spineSeg_of_noSStoreEntry {k : Nat} {g : SFunc} {nd : Frame.Run.Node}
    {endN : Option Frame.Run.Node} {P Q : Frame.Run.Node → Prop}
    (hmk : noSStoreMask.getD k false = true) (hg : cert.prog[k]? = some g)
    (hs : SFunc.RunSpine cert nd g endN) (hq : ∀ mid, endN = some mid → Q mid) :
    SpineSeg P Q nd endN :=
  ⟨fun hend => spineSStore_of_noSStoreEntry hmk hg hs hend, hq⟩

theorem spineSStore_of_noSStoreEntry_none {k : Nat} {g : SFunc} {nd : Frame.Run.Node}
    {P : Frame.Run.Node → Prop}
    (hmk : noSStoreMask.getD k false = true) (hg : cert.prog[k]? = some g)
    (hs : SFunc.RunSpine cert nd g none) :
    SpineSStoreP nd P :=
  spineSStore_of_noSStoreEntry hmk hg hs (fun _ h => by cases h)

theorem spineSeg_noSStore_alwaysHalts {f : SFunc} {nd : Frame.Run.Node}
    {endN : Option Frame.Run.Node} {P Q : Frame.Run.Node → Prop}
    (hf : f.noSStore noSStoreMask = true) (hh : f.alwaysHalts = true)
    (hs : SFunc.RunSpine cert nd f endN) :
    SpineSeg P Q nd endN :=
  ⟨fun hend => hs.noSStore_of_tree entriesNoSStore_ok hf hend, fun _ hm => by
    cases hm
    exact False.elim (hs.false_of_alwaysHalts hh)⟩

theorem parentNext_context {nd nx : Frame.Run.Node} (hpn : nd.parentNext = some nx) :
    nx.start.context = nd.start.context := by
  rcases nd with ⟨start, exit, run⟩
  cases run <;> simp only [Frame.Run.Node.parentNext, reduceCtorEq] at hpn
  all_goals (obtain ⟨rfl⟩ := Option.some.inj hpn; rfl)

theorem cps_last {c : Cert} {nd : Frame.Run.Node} {l : HaltOp} {P Q : Frame.Run.Node → Prop}
    (hs : SFunc.RunSpine c nd (.last l) none) :
    SpineSeg P Q nd none := by
  cases hs with
  | last hop _ hpn _ =>
    refine ⟨fun _ w hw hst => ?_, fun _ h => by cases h⟩
    rw [spine_of_parentNext_none hpn, List.mem_singleton] at hw
    subst hw
    exact False.elim (not_isSStore_of_code_ne (by rw [hop]; intro h; cases h) hst)

theorem cps_last_some_false {c : Cert} {nd mid : Frame.Run.Node} {l : HaltOp} :
    SFunc.RunSpine c nd (.last l) (some mid) → False := by
  intro hs; cases hs

theorem cps_ret {c : Cert} {nd : Frame.Run.Node} {endN : Option Frame.Run.Node}
    {P Q : Frame.Run.Node → Prop} {d : U256} {rest : List U256} {mem : Memory}
    (hs : SFunc.RunSpine c nd .ret endN) (hst : nd.start.state.stack = d :: rest)
    (hmem : nd.start.state.memory.ByteEq mem)
    (hq : ∀ nx, endN = some nx → nx.start.context = nd.start.context →
      nx.start.state.stack = rest → nx.start.state.memory.ByteEq mem → Q nx) :
    SpineSeg P Q nd endN := by
  cases hs with
  | ret d' hop hpn pb =>
    have hctx := parentNext_context hpn
    have hpb := pb.stack_eq
    rw [hst, List.singleton_append] at hpb
    have hst' : _ := (List.cons.inj hpb).2.symm
    have hmem' : _ := fun j => (congrArg (fun m => m.byteAt j) (PopBurn.memory_eq pb)).trans (hmem j)
    refine ⟨fun hend w hw hwst => ?_, fun mid hm => ?_⟩
    · rw [spine_of_parentNext_some hpn, List.mem_cons] at hw
      rcases hw with rfl | hw
      · exact False.elim (not_isSStore_of_code_ne (by rw [hop]; intro h; cases h) hwst)
      · exact hend _ rfl w hw hwst
    · obtain ⟨rfl⟩ := Option.some.inj hm
      exact hq _ rfl hctx hst' hmem'

theorem cps_dest {c : Cert} {nd : Frame.Run.Node} {f : SFunc} {endN : Option Frame.Run.Node}
    {P Q : Frame.Run.Node → Prop} {ctx : CallContext} {st : List U256} {mem : Memory}
    (hs : SFunc.RunSpine c nd (.dest f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = st) (hmem : nd.start.state.memory.ByteEq mem)
    (k : ∀ nx, SFunc.RunSpine c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = st → nx.start.state.memory.ByteEq mem → SpineSeg P Q nx endN) :
    SpineSeg P Q nd endN := by
  cases hs with
  | dest hop hpn hb hs' =>
    have hc' := (parentNext_context hpn).trans hctx
    have hs1 : _ := (Burn.stack_eq hb).trans hst
    have hm1 : _ := fun j => (congrArg (fun m => m.byteAt j) (Burn.memory_eq hb)).trans (hmem j)
    exact spineSeg_step_non_sstore hop (by intro h; cases h) hpn (k _ hs' hc' hs1 hm1)

theorem cps_jump {c : Cert} {nd : Frame.Run.Node} {jIdx : Nat} {endN : Option Frame.Run.Node}
    {P Q : Frame.Run.Node → Prop} {ctx : CallContext} {d : U256} {rest : List U256} {mem : Memory}
    (hs : SFunc.RunSpine c nd (.jump jIdx) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = d :: rest) (hmem : nd.start.state.memory.ByteEq mem)
    (k : ∀ nx g, c.prog[jIdx]? = some g → SFunc.RunSpine c nx g endN → nx.start.context = ctx →
      nx.start.state.stack = rest → nx.start.state.memory.ByteEq mem → SpineSeg P Q nx endN) :
    SpineSeg P Q nd endN := by
  cases hs with
  | jump d' hg hop hpn pb hs' =>
    have hc' := (parentNext_context hpn).trans hctx
    have hpb := pb.stack_eq
    rw [hst, List.singleton_append] at hpb
    have hs1 : _ := (List.cons.inj hpb).2.symm
    have hm1 : _ := fun j => (congrArg (fun m => m.byteAt j) (PopBurn.memory_eq pb)).trans (hmem j)
    exact spineSeg_step_non_sstore hop (by intro h; cases h) hpn (k _ _ hg hs' hc' hs1 hm1)

theorem cps_branch {c : Cert} {nd : Frame.Run.Node} {f g : SFunc} {endN : Option Frame.Run.Node}
    {P Q : Frame.Run.Node → Prop} {ctx : CallContext} {d w : U256} {rest : List U256} {mem : Memory}
    (hs : SFunc.RunSpine c nd (.branch f g) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = d :: w :: rest) (hmem : nd.start.state.memory.ByteEq mem)
    (kz : ∀ nx, w = 0 → SFunc.RunSpine c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = rest → nx.start.state.memory.ByteEq mem → SpineSeg P Q nx endN)
    (knz : ∀ nx, w ≠ 0 → SFunc.RunSpine c nx g endN → nx.start.context = ctx →
      nx.start.state.stack = rest → nx.start.state.memory.ByteEq mem → SpineSeg P Q nx endN) :
    SpineSeg P Q nd endN := by
  cases hs with
  | zero d' hop hpn pb hs' =>
    have hc' := (parentNext_context hpn).trans hctx
    have hpb := pb.stack_eq
    rw [hst] at hpb
    obtain ⟨_, hwr⟩ := List.cons.inj hpb
    obtain ⟨hw0, hst'⟩ := List.cons.inj hwr
    have hm1 : _ := fun j => (congrArg (fun m => m.byteAt j) (PopBurn.memory_eq pb)).trans (hmem j)
    exact spineSeg_step_non_sstore hop (by intro h; cases h) hpn (kz _ hw0 hs' hc' hst'.symm hm1)
  | succ d' w' hwnz hop hpn pb hs' =>
    have hc' := (parentNext_context hpn).trans hctx
    have hpb := pb.stack_eq
    rw [hst] at hpb
    obtain ⟨_, hwr⟩ := List.cons.inj hpb
    obtain ⟨hweq, hst'⟩ := List.cons.inj hwr
    have hm1 : _ := fun j => (congrArg (fun m => m.byteAt j) (PopBurn.memory_eq pb)).trans (hmem j)
    exact spineSeg_step_non_sstore hop (by intro h; cases h) hpn
      (knz _ (by rw [hweq]; exact hwnz) hs' hc' hst'.symm hm1)

theorem cps_branchTo {c : Cert} {nd : Frame.Run.Node} {f : SFunc} {kIdx : Nat}
    {endN : Option Frame.Run.Node} {P Q : Frame.Run.Node → Prop} {ctx : CallContext}
    {d w : U256} {rest : List U256} {mem : Memory}
    (hs : SFunc.RunSpine c nd (.branchTo f kIdx) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = d :: w :: rest) (hmem : nd.start.state.memory.ByteEq mem)
    (kz : ∀ nx, w = 0 → SFunc.RunSpine c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = rest → nx.start.state.memory.ByteEq mem → SpineSeg P Q nx endN)
    (knz : ∀ nx g, w ≠ 0 → c.prog[kIdx]? = some g → SFunc.RunSpine c nx g endN →
      nx.start.context = ctx → nx.start.state.stack = rest → nx.start.state.memory.ByteEq mem →
      SpineSeg P Q nx endN) :
    SpineSeg P Q nd endN := by
  cases hs with
  | toZero d' hop hpn pb hs' =>
    have hc' := (parentNext_context hpn).trans hctx
    have hpb := pb.stack_eq
    rw [hst] at hpb
    obtain ⟨_, hwr⟩ := List.cons.inj hpb
    obtain ⟨hw0, hst'⟩ := List.cons.inj hwr
    have hm1 : _ := fun j => (congrArg (fun m => m.byteAt j) (PopBurn.memory_eq pb)).trans (hmem j)
    exact spineSeg_step_non_sstore hop (by intro h; cases h) hpn (kz _ hw0 hs' hc' hst'.symm hm1)
  | toSucc d' w' hwnz hg hop hpn pb hs' =>
    have hc' := (parentNext_context hpn).trans hctx
    have hpb := pb.stack_eq
    rw [hst] at hpb
    obtain ⟨_, hwr⟩ := List.cons.inj hpb
    obtain ⟨hweq, hst'⟩ := List.cons.inj hwr
    have hm1 : _ := fun j => (congrArg (fun m => m.byteAt j) (PopBurn.memory_eq pb)).trans (hmem j)
    exact spineSeg_step_non_sstore hop (by intro h; cases h) hpn
      (knz _ _ (by rw [hweq]; exact hwnz) hg hs' hc' hst'.symm hm1)

theorem cps_callNext {c : Cert} {nd : Frame.Run.Node} {kIdx : Nat} {f : SFunc}
    {endN : Option Frame.Run.Node} {P Q : Frame.Run.Node → Prop}
    {Qk : Frame.Run.Node → Frame.Run.Node → Prop} {ctx : CallContext}
    {d : U256} {rest : List U256} {mem : Memory}
    (hs : SFunc.RunSpine c nd (.callNext kIdx f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = d :: rest) (hmem : nd.start.state.memory.ByteEq mem)
    (hcallee : ∀ nx g endK, c.prog[kIdx]? = some g → SFunc.RunSpine c nx g endK →
      nx.start.context = ctx → nx.start.state.stack = rest → nx.start.state.memory.ByteEq mem →
      SpineSeg P (Qk nx) nx endK)
    (hcont : ∀ nx mid e, c.entries[kIdx]? = some e →
      nx.start.context = ctx → nx.start.state.stack = rest → nx.start.state.memory.ByteEq mem →
      (∃ S1, S1.length = e.rets ∧ mid.start.state.stack = S1 ++ rest.drop e.frame.length) →
      mid.start.context = ctx → Qk nx mid →
      SFunc.RunSpine c mid f endN → SpineSeg P Q mid endN) :
    SpineSeg P Q nd endN := by
  cases hs with
  | callHalt d' hg hop hpn pb hs' =>
    have hc' := (parentNext_context hpn).trans hctx
    have hpb := pb.stack_eq
    rw [hst, List.singleton_append] at hpb
    have hs1 : _ := (List.cons.inj hpb).2.symm
    have hm1 : _ := fun j => (congrArg (fun m => m.byteAt j) (PopBurn.memory_eq pb)).trans (hmem j)
    have hc := hcallee _ _ none hg hs' hc' hs1 hm1
    exact spineSeg_step_non_sstore hop (by intro h; cases h) hpn
      ⟨fun _ => hc.1 (fun _ h => by cases h), fun _ h => by cases h⟩
  | @callRet _ _ mid _ e _ _ _ d' he hg hop hpn pb hs1 hstk hs2 =>
    have hc' := (parentNext_context hpn).trans hctx
    have hpb := pb.stack_eq
    rw [hst, List.singleton_append] at hpb
    have hst1 : _ := (List.cons.inj hpb).2.symm
    have hm1 : _ := fun j => (congrArg (fun m => m.byteAt j) (PopBurn.memory_eq pb)).trans (hmem j)
    have hc := hcallee _ _ (some mid) hg hs1 hc' hst1 hm1
    have hstk' : ∃ S1, S1.length = e.rets ∧ mid.start.state.stack = S1 ++ rest.drop e.frame.length := by
      rw [hst1] at hstk
      exact hstk
    have hmctx := hs1.end_context.1.trans hc'
    have hres := hcont _ mid e he hc' hst1 hm1 hstk' hmctx (hc.2 _ rfl) hs2
    refine spineSeg_step_non_sstore hop (by intro h; cases h) hpn ⟨fun hend => ?_, hres.2⟩
    exact hc.1 (fun m hm => by obtain ⟨rfl⟩ := Option.some.inj hm; exact hres.1 hend)

theorem cps_push {c : Cert} {nd : Frame.Run.Node} {bs : Bytes} {hb : bs.length ≤ 32} {f : SFunc}
    {endN : Option Frame.Run.Node} {P Q : Frame.Run.Node → Prop} {ctx : CallContext}
    {st : List U256} {mem : Memory}
    (hs : SFunc.RunSpine c nd (.next (.push bs hb) f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = st) (hmem : nd.start.state.memory.ByteEq mem)
    (k : ∀ nx, SFunc.RunSpine c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = bs.toU256 :: st → nx.start.state.memory.ByteEq mem →
      SpineSeg P Q nx endN) :
    SpineSeg P Q nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hmem', _⟩ := step_push hrun
    have hc' := (parentNext_context hpn).trans hctx
    rw [hst] at hst'
    have hm' : _ := fun j => (congrArg (fun m => m.byteAt j) hmem').trans (hmem j)
    exact spineSeg_step_non_sstore hop (by intro h; cases h) hpn (k _ hs' hc' hst' hm')

theorem cps_dup {c : Cert} {nd : Frame.Run.Node} {i : Fin 16} {f : SFunc}
    {endN : Option Frame.Run.Node} {P Q : Frame.Run.Node → Prop} {ctx : CallContext}
    {st : List U256} {v : U256} {mem : Memory}
    (hs : SFunc.RunSpine c nd (.next (.plain (.dup i)) f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = st) (hv : st[i.val]? = some v)
    (hmem : nd.start.state.memory.ByteEq mem)
    (k : ∀ nx, SFunc.RunSpine c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = v :: st → nx.start.state.memory.ByteEq mem →
      SpineSeg P Q nx endN) :
    SpineSeg P Q nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    have hv' : nd.start.state.stack[i.val]? = some v := by rw [hst]; exact hv
    obtain ⟨hst', hmem', _⟩ := step_dup hv' hrun
    have hc' := (parentNext_context hpn).trans hctx
    rw [hst] at hst'
    have hm' : _ := fun j => (congrArg (fun m => m.byteAt j) hmem').trans (hmem j)
    exact spineSeg_step_non_sstore hop (by intro h; cases h) hpn (k _ hs' hc' hst' hm')

theorem cps_swap {c : Cert} {nd : Frame.Run.Node} {i : Fin 16} {f : SFunc}
    {endN : Option Frame.Run.Node} {P Q : Frame.Run.Node → Prop} {ctx : CallContext}
    {x y : U256} {xs : List U256} {mem : Memory}
    (hs : SFunc.RunSpine c nd (.next (.plain (.swap i)) f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = x :: xs) (hy : xs[i.val]? = some y)
    (hmem : nd.start.state.memory.ByteEq mem)
    (k : ∀ nx, SFunc.RunSpine c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = y :: xs.set i.val x → nx.start.state.memory.ByteEq mem →
      SpineSeg P Q nx endN) :
    SpineSeg P Q nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hmem', _⟩ := step_swap hst hy hrun
    have hc' := (parentNext_context hpn).trans hctx
    have hm' : _ := fun j => (congrArg (fun m => m.byteAt j) hmem').trans (hmem j)
    exact spineSeg_step_non_sstore hop (by intro h; cases h) hpn (k _ hs' hc' hst' hm')

theorem cps_pop {c : Cert} {nd : Frame.Run.Node} {f : SFunc}
    {endN : Option Frame.Run.Node} {P Q : Frame.Run.Node → Prop} {ctx : CallContext}
    {x : U256} {rest : List U256} {mem : Memory}
    (hs : SFunc.RunSpine c nd (.next (.plain .pop) f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = x :: rest) (hmem : nd.start.state.memory.ByteEq mem)
    (k : ∀ nx, SFunc.RunSpine c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = rest → nx.start.state.memory.ByteEq mem →
      SpineSeg P Q nx endN) :
    SpineSeg P Q nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hmem', _⟩ := step_pop hst hrun
    have hc' := (parentNext_context hpn).trans hctx
    have hm' : _ := fun j => (congrArg (fun m => m.byteAt j) hmem').trans (hmem j)
    exact spineSeg_step_non_sstore hop (by intro h; cases h) hpn (k _ hs' hc' hst' hm')

theorem cps_unary {c : Cert} {nd : Frame.Run.Node} {op : PlainOp} {fn : U256 → U256}
    {cost : Nat} {f : SFunc} {endN : Option Frame.Run.Node} {P Q : Frame.Run.Node → Prop}
    {ctx : CallContext} {x : U256} {rest : List U256} {mem : Memory}
    (hne : op ≠ .sstore) (hf : PlainOp.family op = .word (.unary fn cost))
    (hs : SFunc.RunSpine c nd (.next (.plain op) f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = x :: rest) (hmem : nd.start.state.memory.ByteEq mem)
    (k : ∀ nx, SFunc.RunSpine c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = fn x :: rest → nx.start.state.memory.ByteEq mem →
      SpineSeg P Q nx endN) :
    SpineSeg P Q nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hmem', _⟩ := step_unary hf hst hrun
    have hc' := (parentNext_context hpn).trans hctx
    have hm' : _ := fun j => (congrArg (fun m => m.byteAt j) hmem').trans (hmem j)
    exact spineSeg_step_non_sstore hop (fun h => hne (by cases h; rfl)) hpn (k _ hs' hc' hst' hm')

theorem cps_binary {c : Cert} {nd : Frame.Run.Node} {op : PlainOp} {fn : U256 → U256 → U256}
    {cost : Nat} {f : SFunc} {endN : Option Frame.Run.Node} {P Q : Frame.Run.Node → Prop}
    {ctx : CallContext} {x y : U256} {rest : List U256} {mem : Memory}
    (hne : op ≠ .sstore) (hf : PlainOp.family op = .word (.binary fn cost))
    (hs : SFunc.RunSpine c nd (.next (.plain op) f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = x :: y :: rest) (hmem : nd.start.state.memory.ByteEq mem)
    (k : ∀ nx, SFunc.RunSpine c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = fn x y :: rest → nx.start.state.memory.ByteEq mem →
      SpineSeg P Q nx endN) :
    SpineSeg P Q nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hmem', _⟩ := step_binary hf hst hrun
    have hc' := (parentNext_context hpn).trans hctx
    have hm' : _ := fun j => (congrArg (fun m => m.byteAt j) hmem').trans (hmem j)
    exact spineSeg_step_non_sstore hop (fun h => hne (by cases h; rfl)) hpn (k _ hs' hc' hst' hm')

theorem cps_binary_shift {c : Cert} {nd : Frame.Run.Node} {op : PlainOp}
    {fn : U256 → U256 → U256} {cost : Nat} {f : SFunc} {endN : Option Frame.Run.Node}
    {P Q : Frame.Run.Node → Prop} {ctx : CallContext} {x y : U256} {rest : List U256}
    {mem : Memory} (hne : op ≠ .sstore)
    (hf : PlainOp.family op = .word { WordRow.binary fn cost with available := OpcodeRules.shifts })
    (hs : SFunc.RunSpine c nd (.next (.plain op) f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = x :: y :: rest) (hmem : nd.start.state.memory.ByteEq mem)
    (k : ∀ nx, SFunc.RunSpine c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = fn x y :: rest → nx.start.state.memory.ByteEq mem →
      SpineSeg P Q nx endN) :
    SpineSeg P Q nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hmem', _⟩ := step_binary_shift hf hst hrun
    have hc' := (parentNext_context hpn).trans hctx
    have hm' : _ := fun j => (congrArg (fun m => m.byteAt j) hmem').trans (hmem j)
    exact spineSeg_step_non_sstore hop (fun h => hne (by cases h; rfl)) hpn (k _ hs' hc' hst' hm')

theorem cps_mload {c : Cert} {nd : Frame.Run.Node} {f : SFunc} {endN : Option Frame.Run.Node}
    {P Q : Frame.Run.Node → Prop} {ctx : CallContext} {i : U256} {rest : List U256} {mem : Memory}
    (hs : SFunc.RunSpine c nd (.next (.plain .mload) f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = i :: rest) (hmem : nd.start.state.memory.ByteEq mem)
    (k : ∀ nx, SFunc.RunSpine c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = mem.wordAt i.toNat :: rest → nx.start.state.memory.ByteEq mem →
      SpineSeg P Q nx endN) :
    SpineSeg P Q nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hmem', _⟩ := step_mload hst hrun
    have hc' := (parentNext_context hpn).trans hctx
    rw [Memory.wordAt_eq_of_byteEq hmem i.toNat] at hst'
    exact spineSeg_step_non_sstore hop (by intro h; cases h) hpn
      (k _ hs' hc' hst' (Memory.byteEq_trans hmem' hmem))

theorem cps_mstore {c : Cert} {nd : Frame.Run.Node} {f : SFunc} {endN : Option Frame.Run.Node}
    {P Q : Frame.Run.Node → Prop} {ctx : CallContext} {i x : U256} {rest : List U256} {mem : Memory}
    (hs : SFunc.RunSpine c nd (.next (.plain .mstore) f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = i :: x :: rest) (hmem : nd.start.state.memory.ByteEq mem)
    (k : ∀ nx, SFunc.RunSpine c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = rest →
      nx.start.state.memory.ByteEq (mem.write i.toNat x.toBytes) →
      SpineSeg P Q nx endN) :
    SpineSeg P Q nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hmem', _⟩ := step_mstore hst hrun
    have hc' := (parentNext_context hpn).trans hctx
    have hmw : _ := fun j =>
      (congrArg (fun m => m.byteAt j) hmem').trans (Memory.byteEq_write_congr hmem i.toNat x.toBytes j)
    exact spineSeg_step_non_sstore hop (by intro h; cases h) hpn (k _ hs' hc' hst' hmw)

theorem cps_mstore_opaque {c : Cert} {nd : Frame.Run.Node} {f : SFunc}
    {endN : Option Frame.Run.Node} {P Q : Frame.Run.Node → Prop} {ctx : CallContext}
    {i x : U256} {rest : List U256} {mem : Memory}
    (hs : SFunc.RunSpine c nd (.next (.plain .mstore) f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = i :: x :: rest) (hmem : nd.start.state.memory.ByteEq mem)
    (k : ∀ nx (mem' : Memory), SFunc.RunSpine c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = rest → nx.start.state.memory.ByteEq mem' →
      mem'.ByteEq (mem.write i.toNat x.toBytes) → SpineSeg P Q nx endN) :
    SpineSeg P Q nd endN :=
  cps_mstore hs hctx hst hmem fun nx hs' hc' hst' hm' =>
    k nx (mem.write i.toNat x.toBytes) hs' hc' hst' hm' (fun _ => rfl)

theorem cps_keccak256 {c : Cert} {nd : Frame.Run.Node} {f : SFunc} {endN : Option Frame.Run.Node}
    {P Q : Frame.Run.Node → Prop} {ctx : CallContext} {i sz : U256} {rest : List U256}
    {mem : Memory} (hs : SFunc.RunSpine c nd (.next (.plain .keccak256) f) endN)
    (hctx : nd.start.context = ctx) (hst : nd.start.state.stack = i :: sz :: rest)
    (hmem : nd.start.state.memory.ByteEq mem)
    (k : ∀ nx, SFunc.RunSpine c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = keccakBytes (mem.read i.toNat sz.toNat).1 :: rest →
      nx.start.state.memory.ByteEq mem → SpineSeg P Q nx endN) :
    SpineSeg P Q nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hmem', _⟩ := step_keccak256 hst hrun
    have hc' := (parentNext_context hpn).trans hctx
    rw [Memory.read_eq_of_byteEq hmem i.toNat sz.toNat] at hst'
    exact spineSeg_step_non_sstore hop (by intro h; cases h) hpn
      (k _ hs' hc' hst' (Memory.byteEq_trans hmem' hmem))

theorem cps_calldataload {c : Cert} {nd : Frame.Run.Node} {f : SFunc} {endN : Option Frame.Run.Node}
    {P Q : Frame.Run.Node → Prop} {ctx : CallContext} {x : U256} {rest : List U256} {mem : Memory}
    (hs : SFunc.RunSpine c nd (.next (.plain .calldataload) f) endN)
    (hctx : nd.start.context = ctx) (hst : nd.start.state.stack = x :: rest)
    (hmem : nd.start.state.memory.ByteEq mem)
    (k : ∀ nx, SFunc.RunSpine c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = calldataWord ctx.calldata x.toNat :: rest →
      nx.start.state.memory.ByteEq mem → SpineSeg P Q nx endN) :
    SpineSeg P Q nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hmem', _⟩ := step_calldataload hst hrun
    have hc' := (parentNext_context hpn).trans hctx
    rw [hctx] at hst'
    have hm' : _ := fun j => (congrArg (fun m => m.byteAt j) hmem').trans (hmem j)
    exact spineSeg_step_non_sstore hop (by intro h; cases h) hpn (k _ hs' hc' hst' hm')

theorem cps_calldatasize {c : Cert} {nd : Frame.Run.Node} {f : SFunc}
    {endN : Option Frame.Run.Node} {P Q : Frame.Run.Node → Prop} {ctx : CallContext}
    {st : List U256} {mem : Memory}
    (hs : SFunc.RunSpine c nd (.next (.plain .calldatasize) f) endN)
    (hctx : nd.start.context = ctx) (hst : nd.start.state.stack = st)
    (hmem : nd.start.state.memory.ByteEq mem)
    (k : ∀ nx, SFunc.RunSpine c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = ctx.calldata.length.toU256 :: st →
      nx.start.state.memory.ByteEq mem → SpineSeg P Q nx endN) :
    SpineSeg P Q nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hmem', _⟩ := step_calldatasize hrun
    have hc' := (parentNext_context hpn).trans hctx
    rw [hst, hctx] at hst'
    have hm' : _ := fun j => (congrArg (fun m => m.byteAt j) hmem').trans (hmem j)
    exact spineSeg_step_non_sstore hop (by intro h; cases h) hpn (k _ hs' hc' hst' hm')

theorem cps_callvalue {c : Cert} {nd : Frame.Run.Node} {f : SFunc} {endN : Option Frame.Run.Node}
    {P Q : Frame.Run.Node → Prop} {ctx : CallContext} {st : List U256} {mem : Memory}
    (hs : SFunc.RunSpine c nd (.next (.plain .callvalue) f) endN)
    (hctx : nd.start.context = ctx) (hst : nd.start.state.stack = st)
    (hmem : nd.start.state.memory.ByteEq mem)
    (k : ∀ nx, SFunc.RunSpine c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = ctx.value :: st → nx.start.state.memory.ByteEq mem →
      SpineSeg P Q nx endN) :
    SpineSeg P Q nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hmem', _⟩ := step_callvalue hrun
    have hc' := (parentNext_context hpn).trans hctx
    rw [hst, hctx] at hst'
    have hm' : _ := fun j => (congrArg (fun m => m.byteAt j) hmem').trans (hmem j)
    exact spineSeg_step_non_sstore hop (by intro h; cases h) hpn (k _ hs' hc' hst' hm')

theorem cps_caller {c : Cert} {nd : Frame.Run.Node} {f : SFunc} {endN : Option Frame.Run.Node}
    {P Q : Frame.Run.Node → Prop} {ctx : CallContext} {st : List U256} {mem : Memory}
    (hs : SFunc.RunSpine c nd (.next (.plain .caller) f) endN)
    (hctx : nd.start.context = ctx) (hst : nd.start.state.stack = st)
    (hmem : nd.start.state.memory.ByteEq mem)
    (k : ∀ nx, SFunc.RunSpine c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = ctx.caller.toU256 :: st → nx.start.state.memory.ByteEq mem →
      SpineSeg P Q nx endN) :
    SpineSeg P Q nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hmem', _⟩ := step_caller hrun
    have hc' := (parentNext_context hpn).trans hctx
    rw [hst, hctx] at hst'
    have hm' : _ := fun j => (congrArg (fun m => m.byteAt j) hmem').trans (hmem j)
    exact spineSeg_step_non_sstore hop (by intro h; cases h) hpn (k _ hs' hc' hst' hm')

theorem cps_calldatacopy {c : Cert} {nd : Frame.Run.Node} {f : SFunc}
    {endN : Option Frame.Run.Node} {P Q : Frame.Run.Node → Prop} {ctx : CallContext}
    {d o sz : U256} {rest : List U256} {mem : Memory}
    (hs : SFunc.RunSpine c nd (.next (.plain .calldatacopy) f) endN)
    (hctx : nd.start.context = ctx) (hst : nd.start.state.stack = d :: o :: sz :: rest)
    (hmem : nd.start.state.memory.ByteEq mem)
    (k : ∀ nx, SFunc.RunSpine c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = rest →
      nx.start.state.memory.ByteEq (mem.write d.toNat (ctx.calldata.sliceD o.toNat sz.toNat 0)) →
      SpineSeg P Q nx endN) :
    SpineSeg P Q nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hmem', _⟩ := step_calldatacopy hst hrun
    have hc' := (parentNext_context hpn).trans hctx
    rw [hctx] at hmem'
    have hmw : _ := fun j =>
      (congrArg (fun m => m.byteAt j) hmem').trans
        (Memory.byteEq_write_congr hmem d.toNat (ctx.calldata.sliceD o.toNat sz.toNat 0) j)
    exact spineSeg_step_non_sstore hop (by intro h; cases h) hpn (k _ hs' hc' hst' hmw)

theorem cps_sload {c : Cert} {nd : Frame.Run.Node} {f : SFunc} {endN : Option Frame.Run.Node}
    {P Q : Frame.Run.Node → Prop} {ctx : CallContext} {skey : U256} {rest : List U256}
    {mem : Memory} (hs : SFunc.RunSpine c nd (.next (.plain .sload) f) endN)
    (hctx : nd.start.context = ctx) (hst : nd.start.state.stack = skey :: rest)
    (hmem : nd.start.state.memory.ByteEq mem)
    (k : ∀ nx sval, SFunc.RunSpine c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = sval :: rest → nx.start.state.memory.ByteEq mem →
      SpineSeg P Q nx endN) :
    SpineSeg P Q nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hmem', _⟩ := step_sload hst hrun
    have hc' := (parentNext_context hpn).trans hctx
    have hm' : _ := fun j => (congrArg (fun m => m.byteAt j) hmem').trans (hmem j)
    exact spineSeg_step_non_sstore hop (by intro h; cases h) hpn (k _ _ hs' hc' hst' hm')

theorem cps_tload {c : Cert} {nd : Frame.Run.Node} {f : SFunc} {endN : Option Frame.Run.Node}
    {P Q : Frame.Run.Node → Prop} {ctx : CallContext} {tkey : U256} {rest : List U256}
    {mem : Memory} (hs : SFunc.RunSpine c nd (.next (.plain .tload) f) endN)
    (hctx : nd.start.context = ctx) (hst : nd.start.state.stack = tkey :: rest)
    (hmem : nd.start.state.memory.ByteEq mem)
    (k : ∀ nx tval, SFunc.RunSpine c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = tval :: rest → nx.start.state.memory.ByteEq mem →
      SpineSeg P Q nx endN) :
    SpineSeg P Q nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hmem', _⟩ := step_tload hst hrun
    have hc' := (parentNext_context hpn).trans hctx
    have hm' : _ := fun j => (congrArg (fun m => m.byteAt j) hmem').trans (hmem j)
    exact spineSeg_step_non_sstore hop (by intro h; cases h) hpn (k _ _ hs' hc' hst' hm')

theorem cps_tstore {c : Cert} {nd : Frame.Run.Node} {f : SFunc} {endN : Option Frame.Run.Node}
    {P Q : Frame.Run.Node → Prop} {ctx : CallContext} {tkey val : U256} {rest : List U256}
    {mem : Memory} (hs : SFunc.RunSpine c nd (.next (.plain .tstore) f) endN)
    (hctx : nd.start.context = ctx) (hst : nd.start.state.stack = tkey :: val :: rest)
    (hmem : nd.start.state.memory.ByteEq mem)
    (k : ∀ nx, SFunc.RunSpine c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = rest → nx.start.state.memory.ByteEq mem →
      SpineSeg P Q nx endN) :
    SpineSeg P Q nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hmem'⟩ := step_tstore hst hrun
    have hc' := (parentNext_context hpn).trans hctx
    have hm' : _ := fun j => (congrArg (fun m => m.byteAt j) hmem').trans (hmem j)
    exact spineSeg_step_non_sstore hop (by intro h; cases h) hpn (k _ hs' hc' hst' hm')

theorem cps_log {c : Cert} {nd : Frame.Run.Node} {n : Fin 5} {f : SFunc}
    {endN : Option Frame.Run.Node} {P Q : Frame.Run.Node → Prop} {ctx : CallContext}
    {off sz : U256} {topics rest : List U256} {mem : Memory}
    (hs : SFunc.RunSpine c nd (.next (.plain (.log n)) f) endN)
    (hctx : nd.start.context = ctx) (hst : nd.start.state.stack = off :: sz :: topics ++ rest)
    (hlen : topics.length = n.val) (hmem : nd.start.state.memory.ByteEq mem)
    (k : ∀ nx, SFunc.RunSpine c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = rest → nx.start.state.memory.ByteEq mem →
      SpineSeg P Q nx endN) :
    SpineSeg P Q nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hmem', _⟩ := step_log hst hlen hrun
    have hc' := (parentNext_context hpn).trans hctx
    exact spineSeg_step_non_sstore hop (by intro h; cases h) hpn
      (k _ hs' hc' hst' (Memory.byteEq_trans hmem' hmem))

theorem cps_sstore {c : Cert} {nd : Frame.Run.Node} {f : SFunc} {endN : Option Frame.Run.Node}
    {P Q : Frame.Run.Node → Prop} {ctx : CallContext} {slot val : U256} {rest : List U256}
    {mem : Memory} (hs : SFunc.RunSpine c nd (.next (.plain .sstore) f) endN)
    (hctx : nd.start.context = ctx) (hst : nd.start.state.stack = slot :: val :: rest)
    (hmem : nd.start.state.memory.ByteEq mem)
    (hp : ∀ w, IsSStoreNode w → SStoreKey w = slot → P w)
    (k : ∀ nx, SFunc.RunSpine c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = rest → nx.start.state.memory.ByteEq mem →
      SpineSeg P Q nx endN) :
    SpineSeg P Q nd endN := by
  cases hs with
  | next hop hrun hpn hstep hs' =>
    obtain ⟨_, _, _, _, hst0, hkey, _, hstk', hmem'⟩ :=
      isSStore_of_runSpine_sstore hop hrun hpn hstep
    rw [hst] at hst0
    obtain ⟨rfl, hvr⟩ := List.cons.inj hst0
    obtain ⟨rfl, rfl⟩ := List.cons.inj hvr
    have hc' := (parentNext_context hpn).trans hctx
    have hm' : _ := fun j => (congrArg (fun m => m.byteAt j) hmem').trans (hmem j)
    have hnext := k _ hs' hc' hstk' hm'
    refine ⟨fun hend w hw hwst => ?_, hnext.2⟩
    rw [spine_of_parentNext_some hpn, List.mem_cons] at hw
    rcases hw with rfl | hw
    · exact hp _ hwst hkey
    · exact (hnext.1 hend) w hw hwst

theorem cps_callNext_noSStore_noMem {nd : Frame.Run.Node} {kIdx : Nat} {g : SFunc} {e}
    {f : SFunc} {endN : Option Frame.Run.Node} {P Q : Frame.Run.Node → Prop} {ctx : CallContext}
    {d : U256} {rest : List U256} {mem : Memory}
    (hg : cert.prog[kIdx]? = some g) (he : cert.entries[kIdx]? = some e)
    (hns : noSStoreMask.getD kIdx false = true)
    (hnw : noMemWriteOnRetMask.getD kIdx false = true)
    (hs : SFunc.RunSpine cert nd (.callNext kIdx f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = d :: rest) (hmem : nd.start.state.memory.ByteEq mem)
    (k : ∀ nx S1, S1.length = e.rets → SFunc.RunSpine cert nx f endN →
      nx.start.context = ctx → nx.start.state.stack = S1 ++ rest.drop e.frame.length →
      nx.start.state.memory.ByteEq mem → SpineSeg P Q nx endN) :
    SpineSeg P Q nd endN := by
  refine cps_callNext (Qk := fun nx mid => mid.start.state.memory.ByteEq nx.start.state.memory)
    hs hctx hst hmem
    (fun nx g' endK hg' hs' _ _ _ => by
      rw [hg] at hg'
      obtain ⟨rfl⟩ := Option.some.inj hg'
      exact spineSeg_of_noSStoreEntry hns hg hs' fun mid hm => by
        cases hm
        exact mem_byteEq_of_noMemWriteOnRetEntry hnw hg hs')
    (fun nx mid e' he' _ _ hm1 hstk hmctx hqk hs2 => by
      rw [he] at he'
      obtain ⟨rfl⟩ := Option.some.inj he'
      obtain ⟨S1, hS1len, hS1eq⟩ := hstk
      exact k mid S1 hS1len hs2 hmctx hS1eq (Memory.byteEq_trans hqk hm1))

theorem cps_jump_noSStore {nd : Frame.Run.Node} {jIdx : Nat} {g : SFunc}
    {P Q : Frame.Run.Node → Prop} {ctx : CallContext} {d : U256} {rest : List U256} {mem : Memory}
    (hmk : noSStoreMask.getD jIdx false = true) (hg : cert.prog[jIdx]? = some g)
    (hs : SFunc.RunSpine cert nd (.jump jIdx) none) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = d :: rest) (hmem : nd.start.state.memory.ByteEq mem) :
    SpineSeg P Q nd none :=
  cps_jump hs hctx hst hmem fun _ _ hg' hs' _ _ _ => by
    rw [hg] at hg'
    obtain ⟨rfl⟩ := Option.some.inj hg'
    exact spineSeg_of_noSStoreEntry hmk hg hs' (fun _ h => by cases h)

theorem cps_jump_noSStore_noMem {nd : Frame.Run.Node} {jIdx : Nat} {g : SFunc}
    {endN : Option Frame.Run.Node} {P Q : Frame.Run.Node → Prop} {ctx : CallContext}
    {d : U256} {rest : List U256} {mem : Memory}
    (hns : noSStoreMask.getD jIdx false = true)
    (hnw : noMemWriteOnRetMask.getD jIdx false = true) (hg : cert.prog[jIdx]? = some g)
    (hs : SFunc.RunSpine cert nd (.jump jIdx) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = d :: rest) (hmem : nd.start.state.memory.ByteEq mem)
    (hq : ∀ mid, endN = some mid → mid.start.context = ctx → mid.start.state.memory.ByteEq mem →
      Q mid) :
    SpineSeg P Q nd endN :=
  cps_jump hs hctx hst hmem fun nx _ hg' hs' hc' _ hm' => by
    rw [hg] at hg'
    obtain ⟨rfl⟩ := Option.some.inj hg'
    refine spineSeg_of_noSStoreEntry hns hg hs' fun mid hm => ?_
    cases hm
    exact hq mid rfl ((hs'.end_context).1.trans hc')
      (Memory.byteEq_trans (mem_byteEq_of_noMemWriteOnRetEntry hnw hg hs') hm')

private theorem word_next_returnData {ctx : CallContext} {s s' : Frame.State} {op : PlainOp}
    {row : WordRow} (hf : PlainOp.family op = .word row)
    (hrun : NextOp.Run ctx s (.plain op) s') :
    s'.machine.returnData = s.machine.returnData := by
  obtain ⟨pc, h⟩ := nodeRun_plain (NodeRun.of_nextOpRun hrun)
  simp only [PlainOp.step, PlainOp.stepCore, hf, Family.step] at h
  obtain ⟨m, hm, rfl⟩ := liftMachine_ok h
  obtain ⟨_, _, _, _, _, _, _, _, hrd⟩ := WordRow.step_ok hm
  exact hrd

private theorem memory_next_returnData {ctx : CallContext} {s s' : Frame.State} {op : PlainOp}
    {row : MemoryRow} (hf : PlainOp.family op = .memory row)
    (hrun : NextOp.Run ctx s (.plain op) s') :
    s'.machine.returnData = s.machine.returnData := by
  obtain ⟨pc, h⟩ := nodeRun_plain (NodeRun.of_nextOpRun hrun)
  simp only [PlainOp.step, PlainOp.stepCore, hf, Family.step] at h
  obtain ⟨m, hm, rfl⟩ := liftMachine_ok h
  obtain ⟨_, _, _, _, _, _, _, _, _, hrd⟩ := MemoryRow.step_ok hm
  exact hrd

private theorem push_next_returnData {ctx : CallContext} {s s' : Frame.State} {bs : Bytes}
    {hb : bs.length ≤ 32} (hrun : NextOp.Run ctx s (.push bs hb) s') :
    s'.machine.returnData = s.machine.returnData := by
  cases NodeRun.of_nextOpRun hrun with
  | next _ h =>
    obtain ⟨m, hm, hst_eq⟩ := liftMachine_ok (ofHalt_next h).1
    obtain ⟨_, _, _, _, _, _, _, _, hrd⟩ := WordRow.step_ok hm
    rw [hst_eq]
    exact hrd
  | callDone _ h => exact absurd h ofHalt_ne_spawn
  | callRan _ h => exact absurd h ofHalt_ne_spawn

private theorem shuffle_next_returnData {ctx : CallContext} {s s' : Frame.State} {op : PlainOp}
    {sh : ShuffleRow} (hf : PlainOp.family op = .shuffle sh)
    (hrun : NextOp.Run ctx s (.plain op) s') :
    s'.machine.returnData = s.machine.returnData := by
  obtain ⟨pc, h⟩ := nodeRun_plain (NodeRun.of_nextOpRun hrun)
  simp only [PlainOp.step, PlainOp.stepCore, hf, Family.step] at h
  obtain ⟨m, hm, rfl⟩ := liftMachine_ok h
  obtain ⟨_, _, _, _, _, _, _, rfl⟩ := ShuffleRow.step_ok hm
  rfl

theorem cps_pop_rd {c : Cert} {nd : Frame.Run.Node} {f : SFunc} {endN : Option Frame.Run.Node}
    {P Q : Frame.Run.Node → Prop} {ctx : CallContext} {x : U256} {rest : List U256} {mem : Memory}
    (hs : SFunc.RunSpine c nd (.next (.plain .pop) f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = x :: rest) (hmem : nd.start.state.memory.ByteEq mem)
    (k : ∀ nx, SFunc.RunSpine c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = rest → nx.start.state.memory.ByteEq mem →
      nx.start.state.machine.returnData = nd.start.state.machine.returnData →
      SpineSeg P Q nx endN) :
    SpineSeg P Q nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hmem', _⟩ := step_pop hst hrun
    have hc' := (parentNext_context hpn).trans hctx
    have hm' : _ := fun j => (congrArg (fun m => m.byteAt j) hmem').trans (hmem j)
    have hrd := word_next_returnData (op := .pop) rfl hrun
    exact spineSeg_step_non_sstore hop (by intro h; cases h) hpn (k _ hs' hc' hst' hm' hrd)

theorem cps_mload_rd {c : Cert} {nd : Frame.Run.Node} {f : SFunc} {endN : Option Frame.Run.Node}
    {P Q : Frame.Run.Node → Prop} {ctx : CallContext} {i : U256} {rest : List U256} {mem : Memory}
    (hs : SFunc.RunSpine c nd (.next (.plain .mload) f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = i :: rest) (hmem : nd.start.state.memory.ByteEq mem)
    (k : ∀ nx, SFunc.RunSpine c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = mem.wordAt i.toNat :: rest → nx.start.state.memory.ByteEq mem →
      nx.start.state.machine.returnData = nd.start.state.machine.returnData →
      SpineSeg P Q nx endN) :
    SpineSeg P Q nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hmem', _⟩ := step_mload hst hrun
    have hc' := (parentNext_context hpn).trans hctx
    rw [Memory.wordAt_eq_of_byteEq hmem i.toNat] at hst'
    have hrd := memory_next_returnData (op := .mload) rfl hrun
    exact spineSeg_step_non_sstore hop (by intro h; cases h) hpn
      (k _ hs' hc' hst' (Memory.byteEq_trans hmem' hmem) hrd)

theorem cps_dup_rd {c : Cert} {nd : Frame.Run.Node} {i : Fin 16} {f : SFunc}
    {endN : Option Frame.Run.Node} {P Q : Frame.Run.Node → Prop} {ctx : CallContext}
    {st : List U256} {v : U256} {mem : Memory}
    (hs : SFunc.RunSpine c nd (.next (.plain (.dup i)) f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = st) (hv : st[i.val]? = some v)
    (hmem : nd.start.state.memory.ByteEq mem)
    (k : ∀ nx, SFunc.RunSpine c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = v :: st → nx.start.state.memory.ByteEq mem →
      nx.start.state.machine.returnData = nd.start.state.machine.returnData →
      SpineSeg P Q nx endN) :
    SpineSeg P Q nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hmem', _⟩ := step_dup (by rw [hst]; exact hv) hrun
    rw [hst] at hst'
    have hc' := (parentNext_context hpn).trans hctx
    have hm' : _ := fun j => (congrArg (fun m => m.byteAt j) hmem').trans (hmem j)
    have hrd := shuffle_next_returnData (op := .dup i) rfl hrun
    exact spineSeg_step_non_sstore hop (by intro h; cases h) hpn (k _ hs' hc' hst' hm' hrd)

theorem cps_swap_rd {c : Cert} {nd : Frame.Run.Node} {i : Fin 16} {f : SFunc}
    {endN : Option Frame.Run.Node} {P Q : Frame.Run.Node → Prop} {ctx : CallContext}
    {x y : U256} {xs : List U256} {mem : Memory}
    (hs : SFunc.RunSpine c nd (.next (.plain (.swap i)) f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = x :: xs) (hy : xs[i.val]? = some y)
    (hmem : nd.start.state.memory.ByteEq mem)
    (k : ∀ nx, SFunc.RunSpine c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = y :: xs.set i.val x → nx.start.state.memory.ByteEq mem →
      nx.start.state.machine.returnData = nd.start.state.machine.returnData →
      SpineSeg P Q nx endN) :
    SpineSeg P Q nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hmem', _⟩ := step_swap hst hy hrun
    have hc' := (parentNext_context hpn).trans hctx
    have hm' : _ := fun j => (congrArg (fun m => m.byteAt j) hmem').trans (hmem j)
    have hrd := shuffle_next_returnData (op := .swap i) rfl hrun
    exact spineSeg_step_non_sstore hop (by intro h; cases h) hpn (k _ hs' hc' hst' hm' hrd)

theorem cps_branch_rd {c : Cert} {nd : Frame.Run.Node} {f g : SFunc}
    {endN : Option Frame.Run.Node} {P Q : Frame.Run.Node → Prop} {ctx : CallContext}
    {d w : U256} {rest : List U256} {mem : Memory}
    (hs : SFunc.RunSpine c nd (.branch f g) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = d :: w :: rest) (hmem : nd.start.state.memory.ByteEq mem)
    (kz : ∀ nx, w = 0 → SFunc.RunSpine c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = rest → nx.start.state.memory.ByteEq mem →
      nx.start.state.machine.returnData = nd.start.state.machine.returnData →
      SpineSeg P Q nx endN)
    (knz : ∀ nx, w ≠ 0 → SFunc.RunSpine c nx g endN → nx.start.context = ctx →
      nx.start.state.stack = rest → nx.start.state.memory.ByteEq mem →
      nx.start.state.machine.returnData = nd.start.state.machine.returnData →
      SpineSeg P Q nx endN) :
    SpineSeg P Q nd endN := by
  cases hs with
  | zero d' hop hpn hpop hs' =>
    obtain ⟨⟨hst', hmem', _, _, hrd⟩, _, _, _⟩ := hpop
    change nd.start.state.stack = d' :: 0 :: _ at hst'
    rw [hst] at hst'
    obtain ⟨_, hwr⟩ := List.cons.inj hst'
    obtain ⟨hw0, hstk⟩ := List.cons.inj hwr
    have hc' := (parentNext_context hpn).trans hctx
    have hm' : _ := fun j => (congrArg (fun m => m.byteAt j) hmem').symm.trans (hmem j)
    exact spineSeg_step_non_sstore hop (by intro h; cases h) hpn
      (kz _ hw0 hs' hc' hstk.symm hm' hrd.symm)
  | succ d' w' hw' hop hpn hpop hs' =>
    obtain ⟨⟨hst', hmem', _, _, hrd⟩, _, _, _⟩ := hpop
    change nd.start.state.stack = d' :: w' :: _ at hst'
    rw [hst] at hst'
    obtain ⟨_, hwr⟩ := List.cons.inj hst'
    obtain ⟨hww, hstk⟩ := List.cons.inj hwr
    subst hww
    have hc' := (parentNext_context hpn).trans hctx
    have hm' : _ := fun j => (congrArg (fun m => m.byteAt j) hmem').symm.trans (hmem j)
    exact spineSeg_step_non_sstore hop (by intro h; cases h) hpn
      (knz _ hw' hs' hc' hstk.symm hm' hrd.symm)

theorem cps_returndatasize {c : Cert} {nd : Frame.Run.Node} {f : SFunc}
    {endN : Option Frame.Run.Node} {P Q : Frame.Run.Node → Prop} {ctx : CallContext}
    {st : List U256} {mem : Memory}
    (hs : SFunc.RunSpine c nd (.next (.plain .returndatasize) f) endN)
    (hctx : nd.start.context = ctx) (hst : nd.start.state.stack = st)
    (hmem : nd.start.state.memory.ByteEq mem)
    (k : ∀ nx, SFunc.RunSpine c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = nd.start.state.machine.returnData.length.toU256 :: st →
      nx.start.state.memory.ByteEq mem →
      nx.start.state.machine.returnData = nd.start.state.machine.returnData →
      SpineSeg P Q nx endN) :
    SpineSeg P Q nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hmem', _⟩ := step_returndatasize hrun
    have hc' := (parentNext_context hpn).trans hctx
    rw [hst] at hst'
    have hm' : _ := fun j => (congrArg (fun m => m.byteAt j) hmem').trans (hmem j)
    have hrd : _ := word_next_returnData (op := .returndatasize) rfl hrun
    exact spineSeg_step_non_sstore hop (by intro h; cases h) hpn (k _ hs' hc' hst' hm' hrd)

theorem cps_returndatacopy {c : Cert} {nd : Frame.Run.Node} {f : SFunc}
    {endN : Option Frame.Run.Node} {P Q : Frame.Run.Node → Prop} {ctx : CallContext}
    {d o sz : U256} {rest : List U256} {mem : Memory}
    (hs : SFunc.RunSpine c nd (.next (.plain .returndatacopy) f) endN)
    (hctx : nd.start.context = ctx) (hst : nd.start.state.stack = d :: o :: sz :: rest)
    (hmem : nd.start.state.memory.ByteEq mem)
    (k : ∀ nx, SFunc.RunSpine c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = rest →
      nx.start.state.memory.ByteEq
        (mem.write d.toNat (nd.start.state.machine.returnData.sliceD o.toNat sz.toNat 0)) →
      nx.start.state.machine.returnData = nd.start.state.machine.returnData →
      SpineSeg P Q nx endN) :
    SpineSeg P Q nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hmem', _⟩ := step_returndatacopy hst hrun
    have hc' := (parentNext_context hpn).trans hctx
    have hmw : _ := fun j =>
      (congrArg (fun m => m.byteAt j) hmem').trans
        (Memory.byteEq_write_congr hmem d.toNat
          (nd.start.state.machine.returnData.sliceD o.toNat sz.toNat 0) j)
    have hrd := memory_next_returnData (op := .returndatacopy) rfl hrun
    exact spineSeg_step_non_sstore hop (by intro h; cases h) hpn (k _ hs' hc' hst' hmw hrd)

theorem cps_gas {c : Cert} {nd : Frame.Run.Node} {f : SFunc} {endN : Option Frame.Run.Node}
    {P Q : Frame.Run.Node → Prop} {ctx : CallContext} {st : List U256} {mem : Memory}
    (hs : SFunc.RunSpine c nd (.next (.plain .gas) f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = st) (hmem : nd.start.state.memory.ByteEq mem)
    (k : ∀ nx g, SFunc.RunSpine c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = g :: st → nx.start.state.memory.ByteEq mem → SpineSeg P Q nx endN) :
    SpineSeg P Q nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hmem', _⟩ := step_gas hrun
    have hc' := (parentNext_context hpn).trans hctx
    rw [hst] at hst'
    have hm' : _ := fun j => (congrArg (fun m => m.byteAt j) hmem').trans (hmem j)
    exact spineSeg_step_non_sstore hop (by intro h; cases h) hpn (k _ _ hs' hc' hst' hm')

theorem cps_call {c : Cert} {nd : Frame.Run.Node} {f : SFunc} {endN : Option Frame.Run.Node}
    {P Q : Frame.Run.Node → Prop} {ctx : CallContext} {gas target value ii sz oi os : U256}
    {rest : List U256} {mem : Memory}
    (hs : SFunc.RunSpine c nd (.next (.message .call) f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = gas :: target :: value :: ii :: sz :: oi :: os :: rest)
    (hmem : nd.start.state.memory.ByteEq mem)
    (hn : ctx.block.rules.stateGas = none) (hsz : sz.toNat < 2 ^ 160)
    (k : ∀ nx flag, SFunc.RunSpine c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = flag :: rest →
      nx.start.state.memory.AgreeOn 0 oi.toNat mem →
      (∀ j, oi.toNat + os.toNat ≤ j → nx.start.state.memory.byteAt j = mem.byteAt j) →
      nx.start.state.machine.returnData.length < 2 ^ 160 →
      SpineSeg P Q nx endN) :
    SpineSeg P Q nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨⟨flag, hstk⟩, ha1, ha2⟩ := step_call hst hrun
    have hrd := step_call_returnData_lt hst (hctx ▸ hn) hsz hrun
    have hc' := (parentNext_context hpn).trans hctx
    have ha1' : _ := Memory.agreeOn_of_byteEq_right ha1 hmem
    have ha2' : _ := fun j hj => (ha2 j hj).trans (hmem j)
    exact spineSeg_step_non_sstore hop (by intro h; cases h) hpn
      (k _ flag hs' hc' hstk ha1' ha2' hrd)

theorem cps_mstore_rd {c : Cert} {nd : Frame.Run.Node} {f : SFunc} {endN : Option Frame.Run.Node}
    {P Q : Frame.Run.Node → Prop} {ctx : CallContext} {i x : U256} {rest : List U256} {mem : Memory}
    (hs : SFunc.RunSpine c nd (.next (.plain .mstore) f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = i :: x :: rest) (hmem : nd.start.state.memory.ByteEq mem)
    (k : ∀ nx, SFunc.RunSpine c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = rest →
      nx.start.state.memory.ByteEq (mem.write i.toNat x.toBytes) →
      nx.start.state.machine.returnData = nd.start.state.machine.returnData →
      SpineSeg P Q nx endN) :
    SpineSeg P Q nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hmem', _⟩ := step_mstore hst hrun
    have hc' := (parentNext_context hpn).trans hctx
    have hmw : _ := fun j =>
      (congrArg (fun m => m.byteAt j) hmem').trans (Memory.byteEq_write_congr hmem i.toNat x.toBytes j)
    have hrd := memory_next_returnData (op := .mstore) rfl hrun
    exact spineSeg_step_non_sstore hop (by intro h; cases h) hpn (k _ hs' hc' hst' hmw hrd)

theorem cps_unary_rd {c : Cert} {nd : Frame.Run.Node} {op : PlainOp} {fn : U256 → U256}
    {cost : Nat} {f : SFunc} {endN : Option Frame.Run.Node} {P Q : Frame.Run.Node → Prop}
    {ctx : CallContext} {x : U256} {rest : List U256} {mem : Memory}
    (hne : op ≠ .sstore) (hf : PlainOp.family op = .word (.unary fn cost))
    (hs : SFunc.RunSpine c nd (.next (.plain op) f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = x :: rest) (hmem : nd.start.state.memory.ByteEq mem)
    (k : ∀ nx, SFunc.RunSpine c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = fn x :: rest → nx.start.state.memory.ByteEq mem →
      nx.start.state.machine.returnData = nd.start.state.machine.returnData →
      SpineSeg P Q nx endN) :
    SpineSeg P Q nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hmem', _⟩ := step_unary hf hst hrun
    have hc' := (parentNext_context hpn).trans hctx
    have hm' : _ := fun j => (congrArg (fun m => m.byteAt j) hmem').trans (hmem j)
    have hrd := word_next_returnData hf hrun
    exact spineSeg_step_non_sstore hop (fun h => hne (by cases h; rfl)) hpn (k _ hs' hc' hst' hm' hrd)

theorem cps_binary_rd {c : Cert} {nd : Frame.Run.Node} {op : PlainOp} {fn : U256 → U256 → U256}
    {cost : Nat} {f : SFunc} {endN : Option Frame.Run.Node} {P Q : Frame.Run.Node → Prop}
    {ctx : CallContext} {x y : U256} {rest : List U256} {mem : Memory}
    (hne : op ≠ .sstore) (hf : PlainOp.family op = .word (.binary fn cost))
    (hs : SFunc.RunSpine c nd (.next (.plain op) f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = x :: y :: rest) (hmem : nd.start.state.memory.ByteEq mem)
    (k : ∀ nx, SFunc.RunSpine c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = fn x y :: rest → nx.start.state.memory.ByteEq mem →
      nx.start.state.machine.returnData = nd.start.state.machine.returnData →
      SpineSeg P Q nx endN) :
    SpineSeg P Q nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hmem', _⟩ := step_binary hf hst hrun
    have hc' := (parentNext_context hpn).trans hctx
    have hm' : _ := fun j => (congrArg (fun m => m.byteAt j) hmem').trans (hmem j)
    have hrd := word_next_returnData hf hrun
    exact spineSeg_step_non_sstore hop (fun h => hne (by cases h; rfl)) hpn (k _ hs' hc' hst' hm' hrd)

theorem cps_push_rd {c : Cert} {nd : Frame.Run.Node} {bs : Bytes} {hb : bs.length ≤ 32} {f : SFunc}
    {endN : Option Frame.Run.Node} {P Q : Frame.Run.Node → Prop} {ctx : CallContext}
    {st : List U256} {mem : Memory}
    (hs : SFunc.RunSpine c nd (.next (.push bs hb) f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = st) (hmem : nd.start.state.memory.ByteEq mem)
    (k : ∀ nx, SFunc.RunSpine c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = bs.toU256 :: st → nx.start.state.memory.ByteEq mem →
      nx.start.state.machine.returnData = nd.start.state.machine.returnData →
      SpineSeg P Q nx endN) :
    SpineSeg P Q nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hmem', _⟩ := step_push hrun
    have hc' := (parentNext_context hpn).trans hctx
    rw [hst] at hst'
    have hm' : _ := fun j => (congrArg (fun m => m.byteAt j) hmem').trans (hmem j)
    have hrd := push_next_returnData hrun
    exact spineSeg_step_non_sstore hop (by intro h; cases h) hpn (k _ hs' hc' hst' hm' hrd)

theorem fin16_0 : (0 : Fin 16).val = 0 := rfl
theorem fin16_1 : (1 : Fin 16).val = 1 := rfl
theorem fin16_2 : (2 : Fin 16).val = 2 := rfl
theorem fin16_3 : (3 : Fin 16).val = 3 := rfl
theorem fin16_4 : (4 : Fin 16).val = 4 := rfl
theorem fin16_5 : (5 : Fin 16).val = 5 := rfl
theorem fin16_6 : (6 : Fin 16).val = 6 := rfl
theorem fin16_7 : (7 : Fin 16).val = 7 := rfl
theorem fin16_8 : (8 : Fin 16).val = 8 := rfl
theorem fin16_9 : (9 : Fin 16).val = 9 := rfl
theorem fin16_10 : (10 : Fin 16).val = 10 := rfl
theorem fin16_11 : (11 : Fin 16).val = 11 := rfl
theorem fin16_12 : (12 : Fin 16).val = 12 := rfl
theorem fin16_13 : (13 : Fin 16).val = 13 := rfl
theorem fin16_14 : (14 : Fin 16).val = 14 := rfl
theorem fin16_15 : (15 : Fin 16).val = 15 := rfl

/-- Steps one straight-line CPS `SFunc.RunSpine` instruction assuming context variables
`hs`, `hc`, `hst`, `hm`. -/
syntax "step_cps" : tactic

open Lean in
macro_rules
  | `(tactic| step_cps) => do
    let hs := mkIdent `hs
    let hc := mkIdent `hc
    let hst := mkIdent `hst
    let hm := mkIdent `hm
    let nx := mkIdent `nx
    `(tactic|
      first
      | (apply cps_push $hs $hc $hst $hm; intro $nx $hs $hc $hst $hm)
      | (apply cps_dup $hs $hc $hst rfl $hm; intro $nx $hs $hc $hst $hm)
      | (apply cps_swap $hs $hc $hst rfl $hm; intro $nx $hs $hc $hst $hm)
      | (apply cps_binary (by decide) rfl $hs $hc $hst $hm; intro $nx $hs $hc $hst $hm)
      | (apply cps_mstore $hs $hc $hst $hm; intro $nx $hs $hc $hst $hm)
      | (apply cps_mload $hs $hc $hst $hm; intro $nx $hs $hc $hst $hm)
      | (apply cps_unary (by decide) rfl $hs $hc $hst $hm; intro $nx $hs $hc $hst $hm)
      | (apply cps_pop $hs $hc $hst $hm; intro $nx $hs $hc $hst $hm)
      | (apply cps_dest $hs $hc $hst $hm; intro $nx $hs $hc $hst $hm)
      | (apply cps_binary_shift (by decide) rfl $hs $hc $hst $hm; intro $nx $hs $hc $hst $hm)
      | (apply cps_calldataload $hs $hc $hst $hm; intro $nx $hs $hc $hst $hm)
      | (apply cps_keccak256 $hs $hc $hst $hm; intro $nx $hs $hc $hst $hm)
      | (apply cps_caller $hs $hc $hst $hm; intro $nx $hs $hc $hst $hm)
      | (apply cps_calldatasize $hs $hc $hst $hm; intro $nx $hs $hc $hst $hm)
      | (apply cps_callvalue $hs $hc $hst $hm; intro $nx $hs $hc $hst $hm)
      | (apply cps_calldatacopy $hs $hc $hst $hm; intro $nx $hs $hc $hst $hm)
      | (apply cps_tstore $hs $hc $hst $hm; intro $nx $hs $hc $hst $hm))

/-- Repeats `step_cps` until a branch, call, jump, `SLOAD`/`TLOAD`/`SSTORE`/`LOG`, or exit. -/
macro "step_cps_all" : tactic => `(tactic| repeat step_cps)

/-- Like `step_cps`, but stops at `mstore` so callers can introduce an opaque memory name. -/
syntax "step_cps_nom" : tactic

open Lean in
macro_rules
  | `(tactic| step_cps_nom) => do
    let hs := mkIdent `hs
    let hc := mkIdent `hc
    let hst := mkIdent `hst
    let hm := mkIdent `hm
    let nx := mkIdent `nx
    `(tactic|
      first
      | (apply cps_push $hs $hc $hst $hm; intro $nx $hs $hc $hst $hm)
      | (apply cps_dup $hs $hc $hst rfl $hm; intro $nx $hs $hc $hst $hm)
      | (apply cps_swap $hs $hc $hst rfl $hm; intro $nx $hs $hc $hst $hm)
      | (apply cps_binary (by decide) rfl $hs $hc $hst $hm; intro $nx $hs $hc $hst $hm)
      | (apply cps_mload $hs $hc $hst $hm; intro $nx $hs $hc $hst $hm)
      | (apply cps_unary (by decide) rfl $hs $hc $hst $hm; intro $nx $hs $hc $hst $hm)
      | (apply cps_pop $hs $hc $hst $hm; intro $nx $hs $hc $hst $hm)
      | (apply cps_dest $hs $hc $hst $hm; intro $nx $hs $hc $hst $hm)
      | (apply cps_binary_shift (by decide) rfl $hs $hc $hst $hm; intro $nx $hs $hc $hst $hm)
      | (apply cps_calldataload $hs $hc $hst $hm; intro $nx $hs $hc $hst $hm)
      | (apply cps_keccak256 $hs $hc $hst $hm; intro $nx $hs $hc $hst $hm)
      | (apply cps_caller $hs $hc $hst $hm; intro $nx $hs $hc $hst $hm)
      | (apply cps_calldatasize $hs $hc $hst $hm; intro $nx $hs $hc $hst $hm)
      | (apply cps_callvalue $hs $hc $hst $hm; intro $nx $hs $hc $hst $hm)
      | (apply cps_calldatacopy $hs $hc $hst $hm; intro $nx $hs $hc $hst $hm)
      | (apply cps_tstore $hs $hc $hst $hm; intro $nx $hs $hc $hst $hm))

/-- Repeats `step_cps_nom` until `mstore` or a control-flow boundary. -/
macro "step_cps_nom_all" : tactic => `(tactic| repeat step_cps_nom)

/-- Reduces nested `List.set` terms on a stack equality hypothesis `h` with `Fin 16` indices. -/
macro "norm_stack " h:Lean.Parser.Tactic.locationHyp : tactic =>
  `(tactic| simp only [fin16_0, fin16_1, fin16_2, fin16_3, fin16_4, fin16_5, fin16_6, fin16_7,
    fin16_8, fin16_9, fin16_10, fin16_11, fin16_12, fin16_13, fin16_14, fin16_15, List.set] at $h)

theorem Memory.read_positionKeyBytes_eq (m : Memory) (p : Nat) (owner : Address)
    (tickUpper tickLower salt : U256) :
    let m1 := m.write (p + 0x26) salt.toBytes
    let m2 := m1.write (p + 0x06) tickUpper.toBytes
    let m3 := m2.write (p + 0x03) tickLower.toBytes
    let m4 := m3.write p (owner.toU256 &&& Nat.toU256 (2 ^ 160 - 1)).toBytes
    (m4.read (p + 0x0c) 0x3a).1 = positionKeyBytes owner tickLower tickUpper salt := by
  rw [Address.toU256_and_mask160]
  exact Memory.read_positionKey_58 m p owner.toU256 tickUpper tickLower salt

/-! ### Internal callee specifications: allocators (`c153`, `c143`, `c138`) and `c170` (`flipTick`) -/

private theorem panic41_revert_spec {c : Cert} {nd : Frame.Run.Node} {endN : Option Frame.Run.Node}
    {P Q : Frame.Run.Node → Prop} {ctx : CallContext} {st : List U256} {mem : Memory}
    (hs : SFunc.RunSpine c nd
      (.dest (.next (.push [0x4e, 0x48, 0x7b, 0x71, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
        0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
        0x00, 0x00, 0x00, 0x00, 0x00] (by decide)) (.next (.push [] (by decide))
        (.next (.plain .mstore) (.next (.push [0x41] (by decide)) (.next (.push [0x04] (by decide))
        (.next (.plain .mstore) (.next (.push [0x24] (by decide)) (.next (.push [] (by decide))
        (.last .revert)))))))))) endN)
    (hctx : nd.start.context = ctx) (hst : nd.start.state.stack = st)
    (hmem : nd.start.state.memory.ByteEq mem) :
    SpineSeg P Q nd endN := by
  apply cps_dest hs hctx hst hmem; intro nx hs hc hst hm
  apply cps_push hs hc hst hm; intro nx hs hc hst hm
  apply cps_push hs hc hst hm; intro nx hs hc hst hm
  apply cps_mstore hs hc hst hm; intro nx hs hc hst hm
  apply cps_push hs hc hst hm; intro nx hs hc hst hm
  apply cps_push hs hc hst hm; intro nx hs hc hst hm
  apply cps_mstore hs hc hst hm; intro nx hs hc hst hm
  apply cps_push hs hc hst hm; intro nx hs hc hst hm
  apply cps_push hs hc hst hm; intro nx hs hc hst hm
  cases endN with
  | none => exact cps_last hs
  | some _ => exact False.elim (cps_last_some_false hs)

/-- `c153` (`alloc 0xa0`): zero `SSTORE`s; on return updates `mem[0x40]` to `ptr + 0xa0` (`< 2 ^ 64`). -/
theorem c153_spec {nd : Frame.Run.Node} {endN : Option Frame.Run.Node} {P : Frame.Run.Node → Prop}
    {ctx : CallContext} {ptr retAddr : U256} {rest : List U256} {mem : Memory}
    (hs : SFunc.RunSpine cert nd t_2e12_c153 endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = ptr :: retAddr :: rest) (hmem : nd.start.state.memory.ByteEq mem) :
    SpineSeg P
      (fun mid =>
        mid.start.state.stack = rest ∧
          mid.start.state.memory.ByteEq (mem.write 0x40 (ptr + Nat.toU256 0xa0).toBytes) ∧
          ptr.toNat ≤ (ptr + Nat.toU256 0xa0).toNat ∧
          (ptr + Nat.toU256 0xa0).toNat < 2 ^ 64)
      nd endN := by
  dsimp only [t_2e12_c153] at hs
  apply cps_dest hs hctx hst hmem; intro nx hs hc hst hm
  apply cps_push hs hc hst hm; intro nx hs hc hst hm
  apply cps_dup hs hc hst rfl hm; intro nx hs hc hst hm
  apply cps_binary (by decide) rfl hs hc hst hm; intro nx hs hc hst hm
  apply cps_swap hs hc hst rfl hm; intro nx hs hc hst hm
  apply cps_dup hs hc hst rfl hm; intro nx hs hc hst hm
  apply cps_binary (by decide) rfl hs hc hst hm; intro nx hs hc hst hm
  apply cps_push hs hc hst hm; intro nx hs hc hst hm
  apply cps_dup hs hc hst rfl hm; intro nx hs hc hst hm
  apply cps_binary (by decide) rfl hs hc hst hm; intro nx hs hc hst hm
  apply cps_binary (by decide) rfl hs hc hst hm; intro nx hs hc hst hm
  apply cps_push hs hc hst hm; intro nx hs hc hst hm
  apply cps_branch hs hc hst hm
  · intro nx hwz hs hc hst hm
    rcases u256_or_eq_zero_iff.mp hwz with ⟨hgt, hlt⟩
    dsimp only [t_2e2a_c153] at hs
    apply cps_push hs hc hst hm; intro nx hs hc hst hm
    apply cps_mstore hs hc hst hm; intro nx hs hc hst hm
    apply cps_ret hs hst hm
    intro mid _ _ hst' hm'
    exact ⟨hst', hm', toNat_le_of_ltCheck_eq_zero hlt, toNat_lt_64_of_gtCheck_max64_eq_zero hgt⟩
  · intro nx _ hs hc hst hm
    exact panic41_revert_spec hs hc hst hm

/-- `c143` (`alloc 0x80`): zero `SSTORE`s; on return updates `mem[0x40]` to `ptr + 0x80` (`< 2 ^ 64`). -/
theorem c143_spec {nd : Frame.Run.Node} {endN : Option Frame.Run.Node} {P : Frame.Run.Node → Prop}
    {ctx : CallContext} {ptr retAddr : U256} {rest : List U256} {mem : Memory}
    (hs : SFunc.RunSpine cert nd t_2dda_c143 endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = ptr :: retAddr :: rest) (hmem : nd.start.state.memory.ByteEq mem) :
    SpineSeg P
      (fun mid =>
        mid.start.state.stack = rest ∧
          mid.start.state.memory.ByteEq (mem.write 0x40 (ptr + Nat.toU256 0x80).toBytes) ∧
          ptr.toNat ≤ (ptr + Nat.toU256 0x80).toNat ∧
          (ptr + Nat.toU256 0x80).toNat < 2 ^ 64)
      nd endN := by
  dsimp only [t_2dda_c143] at hs
  apply cps_dest hs hctx hst hmem; intro nx hs hc hst hm
  apply cps_push hs hc hst hm; intro nx hs hc hst hm
  apply cps_dup hs hc hst rfl hm; intro nx hs hc hst hm
  apply cps_binary (by decide) rfl hs hc hst hm; intro nx hs hc hst hm
  apply cps_swap hs hc hst rfl hm; intro nx hs hc hst hm
  apply cps_dup hs hc hst rfl hm; intro nx hs hc hst hm
  apply cps_binary (by decide) rfl hs hc hst hm; intro nx hs hc hst hm
  apply cps_push hs hc hst hm; intro nx hs hc hst hm
  apply cps_dup hs hc hst rfl hm; intro nx hs hc hst hm
  apply cps_binary (by decide) rfl hs hc hst hm; intro nx hs hc hst hm
  apply cps_binary (by decide) rfl hs hc hst hm; intro nx hs hc hst hm
  apply cps_push hs hc hst hm; intro nx hs hc hst hm
  apply cps_branch hs hc hst hm
  · intro nx hwz hs hc hst hm
    rcases u256_or_eq_zero_iff.mp hwz with ⟨hgt, hlt⟩
    dsimp only [t_2df2_c143] at hs
    apply cps_push hs hc hst hm; intro nx hs hc hst hm
    apply cps_mstore hs hc hst hm; intro nx hs hc hst hm
    apply cps_ret hs hst hm
    intro mid _ _ hst' hm'
    exact ⟨hst', hm', toNat_le_of_ltCheck_eq_zero hlt, toNat_lt_64_of_gtCheck_max64_eq_zero hgt⟩
  · intro nx _ hs hc hst hm
    exact panic41_revert_spec hs hc hst hm

/-- `c138` (`allocDynamic`): zero `SSTORE`s; on return updates `mem[0x40]` to `ptr + rounded`
(`ptr.toNat ≤ newPtr.toNat` and `newPtr.toNat < 2 ^ 64`). -/
theorem c138_spec {nd : Frame.Run.Node} {endN : Option Frame.Run.Node} {P : Frame.Run.Node → Prop}
    {ctx : CallContext} {ptr sz retAddr : U256} {rest : List U256} {mem : Memory}
    (hs : SFunc.RunSpine cert nd t_2e2e_c138 endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = ptr :: sz :: retAddr :: rest)
    (hmem : nd.start.state.memory.ByteEq mem) :
    SpineSeg P
      (fun mid =>
        let newPtr := ptr + ((sz + 0x1f) &&& Nat.toU256 (2 ^ 256 - 32))
        mid.start.state.stack = rest ∧
          mid.start.state.memory.ByteEq (mem.write 0x40 newPtr.toBytes) ∧
          ptr.toNat ≤ newPtr.toNat ∧ newPtr.toNat < 2 ^ 64)
      nd endN := by
  dsimp only [t_2e2e_c138] at hs
  apply cps_dest hs hctx hst hmem; intro nx hs hc hst hm
  apply cps_swap hs hc hst rfl hm; intro nx hs hc hst hm
  apply cps_push hs hc hst hm; intro nx hs hc hst hm
  apply cps_push hs hc hst hm; intro nx hs hc hst hm
  apply cps_swap hs hc hst rfl hm; intro nx hs hc hst hm
  apply cps_binary (by decide) rfl hs hc hst hm; intro nx hs hc hst hm
  apply cps_binary (by decide) rfl hs hc hst hm; intro nx hs hc hst hm
  apply cps_dup hs hc hst rfl hm; intro nx hs hc hst hm
  apply cps_binary (by decide) rfl hs hc hst hm; intro nx hs hc hst hm
  apply cps_swap hs hc hst rfl hm; intro nx hs hc hst hm
  apply cps_dup hs hc hst rfl hm; intro nx hs hc hst hm
  apply cps_binary (by decide) rfl hs hc hst hm; intro nx hs hc hst hm
  apply cps_push hs hc hst hm; intro nx hs hc hst hm
  apply cps_dup hs hc hst rfl hm; intro nx hs hc hst hm
  apply cps_binary (by decide) rfl hs hc hst hm; intro nx hs hc hst hm
  apply cps_binary (by decide) rfl hs hc hst hm; intro nx hs hc hst hm
  apply cps_push hs hc hst hm; intro nx hs hc hst hm
  apply cps_branch hs hc hst hm
  · intro nx hwz hs hc hst hm
    rcases u256_or_eq_zero_iff.mp hwz with ⟨hgt, hlt⟩
    dsimp only [t_2e6b_c138] at hs
    apply cps_push hs hc hst hm; intro nx hs hc hst hm
    apply cps_mstore hs hc hst hm; intro nx hs hc hst hm
    apply cps_ret hs hst hm
    intro mid _ _ hst' hm'
    have heq : Bytes.toU256 [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
        0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
        0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xe0] = Nat.toU256 (2 ^ 256 - 32) := by decide
    have h1f : Bytes.toU256 [0x1f] = (0x1f : U256) := by decide
    have h40 : (Bytes.toU256 [0x40]).toNat = 0x40 := by decide
    have hmax64 : Bytes.toU256 [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff] =
        Nat.toU256 0xffffffffffffffff := by decide
    have hand_eq : ∀ a b : U256, a.and b = a &&& b := fun _ _ => rfl
    rw [hand_eq, heq, h1f, h40] at hm'
    rw [hand_eq, heq, h1f, hmax64] at hgt
    rw [hand_eq, heq, h1f] at hlt
    exact ⟨hst', hm', toNat_le_of_ltCheck_eq_zero hlt, toNat_lt_64_of_gtCheck_max64_eq_zero hgt⟩
  · intro nx _ hs hc hst hm
    exact panic41_revert_spec hs hc hst hm

/-- `c170` (`flipTick`): the sole `SSTORE` writes `tickBitmapSlot pSlot wordPos`, and returning paths
modify only `mem[0x00..0x40)` (preserving all bytes at `0x40 ≤ j`). -/
theorem c170_spec {nd : Frame.Run.Node} {endN : Option Frame.Run.Node} {P : Frame.Run.Node → Prop}
    {ctx : CallContext} {pSlot tick tickSpacing retAddr : U256} {rest : List U256} {mem : Memory}
    (hs : SFunc.RunSpine cert nd t_410c_c170 endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = (pSlot + 5) :: tick :: tickSpacing :: retAddr :: rest)
    (hmem : nd.start.state.memory.ByteEq mem)
    (hbitmap : ∀ (wordPos : U256) (w : Frame.Run.Node),
      IsSStoreNode w → SStoreKey w = tickBitmapSlot pSlot wordPos → P w) :
    SpineSeg P
      (fun mid =>
        mid.start.state.stack = rest ∧
          ∀ j, 0x40 ≤ j → mid.start.state.memory.byteAt j = mem.byteAt j)
      nd endN := by
  dsimp only [t_410c_c170] at hs
  apply cps_dest hs hctx hst hmem; intro nx hs hc hst hm
  apply cps_swap hs hc hst rfl hm; intro nx hs hc hst hm
  apply cps_swap hs hc hst rfl hm; intro nx hs hc hst hm
  apply cps_push hs hc hst hm; intro nx hs hc hst hm
  apply cps_binary (by decide) rfl hs hc hst hm; intro nx hs hc hst hm
  apply cps_swap hs hc hst rfl hm; intro nx hs hc hst hm
  apply cps_push hs hc hst hm; intro nx hs hc hst hm
  apply cps_binary (by decide) rfl hs hc hst hm; intro nx hs hc hst hm
  apply cps_swap hs hc hst rfl hm; intro nx hs hc hst hm
  apply cps_dup hs hc hst rfl hm; intro nx hs hc hst hm
  apply cps_dup hs hc hst rfl hm; intro nx hs hc hst hm
  apply cps_binary (by decide) rfl hs hc hst hm; intro nx hs hc hst hm
  apply cps_push hs hc hst hm; intro nx hs hc hst hm
  apply cps_branch hs hc hst hm
  · intro nx _ hs hc hst hm
    dsimp only [t_411e_c170] at hs
    apply cps_binary (by decide) rfl hs hc hst hm; intro nx hs hc hst hm
    apply cps_swap hs hc hst rfl hm; intro nx hs hc hst hm
    apply cps_dup hs hc hst rfl hm; intro nx hs hc hst hm
    apply cps_push hs hc hst hm; intro nx hs hc hst hm
    apply cps_binary_shift (by decide) rfl hs hc hst hm; intro nx hs hc hst hm
    apply cps_push hs hc hst hm; intro nx hs hc hst hm
    apply cps_mstore hs hc hst hm; intro nx hs hc hst hm
    apply cps_push hs hc hst hm; intro nx hs hc hst hm
    apply cps_mstore hs hc hst hm; intro nx hs hc hst hm
    apply cps_push hs hc hst hm; intro nx hs hc hst hm
    apply cps_push hs hc hst hm; intro nx hs hc hst hm
    apply cps_push hs hc hst hm; intro nx hs hc hst hm
    apply cps_push hs hc hst hm; intro nx hs hc hst hm
    apply cps_keccak256 hs hc hst hm; intro nx hs hc hst hm
    apply cps_swap hs hc hst rfl hm; intro nx hs hc hst hm
    apply cps_binary (by decide) rfl hs hc hst hm; intro nx hs hc hst hm
    apply cps_binary_shift (by decide) rfl hs hc hst hm; intro nx hs hc hst hm
    apply cps_dup hs hc hst rfl hm; intro nx hs hc hst hm
    apply cps_sload hs hc hst hm; intro nx sval hs hc hst hm
    apply cps_binary (by decide) rfl hs hc hst hm; intro nx hs hc hst hm
    apply cps_swap hs hc hst rfl hm; intro nx hs hc hst hm
    apply cps_sstore hs hc hst hm ?_
    · intro nx hs hc hst hm
      apply cps_ret hs hst hm
      intro mid _ _ hst' hm'
      refine ⟨hst', fun j hj => ?_⟩
      rw [hm' j]
      have h32 : 0x20 + (pSlot + 5).toBytes.length ≤ j := by
        rw [U256.length_toBytes]; omega
      rw [show (Bytes.toU256 [0x20]).toNat = 0x20 from rfl, show (Bytes.toU256 []).toNat = 0 from rfl]
      rw [Memory.byteAt_write_of_ge h32]
      exact Memory.byteAt_write_of_ge (index := 0) (by rw [U256.length_toBytes]; omega)
    · intro w hwst hkey
      refine hbitmap
        ((((Bytes.toU256 [2]).signextend tick).sdiv
            ((Bytes.toU256 [2]).signextend tickSpacing)).arithmeticShiftRight 8)
        w hwst ?_
      rw [hkey]
      rw [show (Bytes.toU256 [0x40]).toNat = 0x40 from rfl,
        show (Bytes.toU256 [0x20]).toNat = 0x20 from rfl,
        show (Bytes.toU256 [0x08]).toNat = 8 from rfl,
        show (Bytes.toU256 []).toNat = 0 from rfl]
      rw [show (0x40 : Nat) = 64 from rfl]
      refine congrArg keccakBytes (Memory.read_two_words_eq _ 0 ?_ ?_)
      · rw [Memory.wordAt_write_disjoint _ 0 0x20 _ (Or.inr (by omega)),
          Memory.wordAt_write_self]
      · rw [show (0x20 : Nat) = 0 + 32 from rfl]
        exact Memory.wordAt_write_self _ 0x20 _
  · intro nx _ hs hc hst hm
    dsimp only [t_413a_c170] at hs
    apply cps_dest hs hc hst hm; intro nx hs hc hst hm
    apply cps_push hs hc hst hm; intro nx hs hc hst hm
    apply cps_swap hs hc hst rfl hm; intro nx hs hc hst hm
    apply cps_push hs hc hst hm; intro nx hs hc hst hm
    apply cps_swap hs hc hst rfl hm; intro nx hs hc hst hm
    apply cps_push hs hc hst hm; intro nx hs hc hst hm
    apply cps_mload hs hc hst hm; intro nx hs hc hst hm
    apply cps_swap hs hc hst rfl hm; intro nx hs hc hst hm
    apply cps_push hs hc hst hm; intro nx hs hc hst hm
    apply cps_dup hs hc hst rfl hm; intro nx hs hc hst hm
    apply cps_mstore hs hc hst hm; intro nx hs hc hst hm
    apply cps_push hs hc hst hm; intro nx hs hc hst hm
    apply cps_dup hs hc hst rfl hm; intro nx hs hc hst hm
    apply cps_binary (by decide) rfl hs hc hst hm; intro nx hs hc hst hm
    apply cps_mstore hs hc hst hm; intro nx hs hc hst hm
    apply cps_push hs hc hst hm; intro nx hs hc hst hm
    apply cps_dup hs hc hst rfl hm; intro nx hs hc hst hm
    apply cps_binary (by decide) rfl hs hc hst hm; intro nx hs hc hst hm
    apply cps_mstore hs hc hst hm; intro nx hs hc hst hm
    apply cps_binary (by decide) rfl hs hc hst hm; intro nx hs hc hst hm
    cases endN with
    | none => exact cps_last hs
    | some _ => exact False.elim (cps_last_some_false hs)

theorem c133_spec_u256_sub_eq_zero {a b : U256} (h : a - b = 0) : a = b := by
  have hn := congrArg U256.toNat h
  rw [U256.toNat_sub, U256.toNat_zero, Nat.lowBits] at hn
  have ha := @U256.toNat_lt a
  have hb := @U256.toNat_lt b
  by_cases hle : b.toNat ≤ a.toNat
  · have heq : (2 ^ 256 + a.toNat - b.toNat) % 2 ^ 256 = a.toNat - b.toNat := by
      rw [show 2 ^ 256 + a.toNat - b.toNat = 2 ^ 256 + (a.toNat - b.toNat) by omega,
        Nat.add_mod_left]
      exact Nat.mod_eq_of_lt (by omega)
    rw [heq] at hn
    exact U256.toNat_inj a b (by omega)
  · have hlt : (2 ^ 256 + a.toNat - b.toNat) % 2 ^ 256 = 2 ^ 256 + a.toNat - b.toNat :=
      Nat.mod_eq_of_lt (by omega)
    rw [hlt] at hn
    omega

private theorem halt_zero_revert_spec {c : Cert} {nd : Frame.Run.Node} {endN : Option Frame.Run.Node}
    {P Q : Frame.Run.Node → Prop} {ctx : CallContext} {st : List U256} {mem : Memory}
    (hs : SFunc.RunSpine c nd (.dest (.next (.push [] (by decide))
      (.next (.plain (.dup 0)) (.last .revert)))) endN)
    (hc : nd.start.context = ctx) (hst : nd.start.state.stack = st)
    (hm : nd.start.state.memory.ByteEq mem) :
    SpineSeg P Q nd endN := by
  step_cps_all
  cases endN with
  | none => exact cps_last hs
  | some _ => exact False.elim (cps_last_some_false hs)

private theorem error_revert_spec {c : Cert} {nd : Frame.Run.Node} {endN : Option Frame.Run.Node}
    {P Q : Frame.Run.Node → Prop} {ctx : CallContext} {st : List U256} {mem : Memory} {bs : Bytes}
    {hb : bs.length ≤ 32}
    (hs : SFunc.RunSpine c nd (.dest (.next (.push bs hb) (.next (.push [] (by decide))
      (.next (.plain .mstore) (.next (.push [0x04] (by decide)) (.next (.push [] (by decide))
      (.last .revert))))))) endN)
    (hc : nd.start.context = ctx) (hst : nd.start.state.stack = st)
    (hm : nd.start.state.memory.ByteEq mem) :
    SpineSeg P Q nd endN := by
  step_cps_all
  cases endN with
  | none => exact cps_last hs
  | some _ => exact False.elim (cps_last_some_false hs)

/-- `c133` (`decodePoolKey`): zero `SSTORE`s; on return updates `mem[0x40]` to `fmp + 0xa0` (`< 2 ^ 64`),
stores the 5 `PoolKey` words at `[fmp, fmp + 0xa0)`, preserves `[0x60, fmp)` and `[fmp + 0xa0, ∞)`,
and enforces the fee (`uint24`) and tickSpacing (`int24`) well-formedness checks. -/
theorem c133_spec {nd : Frame.Run.Node} {endN : Option Frame.Run.Node} {P : Frame.Run.Node → Prop}
    {ctx : CallContext} {cdLen retAddr : U256} {rest : List U256} {mem : Memory}
    (hs : SFunc.RunSpine cert nd t_2e81_c133 endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = cdLen :: retAddr :: rest) (hm : nd.start.state.memory.ByteEq mem)
    (hfmp : 0x80 ≤ (mem.wordAt 0x40).toNat ∧ (mem.wordAt 0x40).toNat < 2 ^ 64) :
    SpineSeg P
      (fun mid =>
        let fmp := mem.wordAt 0x40
        let w04 := calldataWord ctx.calldata 0x04
        let w24 := calldataWord ctx.calldata 0x24
        let w44 := calldataWord ctx.calldata 0x44
        let w64 := calldataWord ctx.calldata 0x64
        let w84 := calldataWord ctx.calldata 0x84
        mid.start.state.stack = fmp :: rest ∧
          mid.start.state.memory.ByteEq
            ((((((mem.write 0x40 (fmp + Nat.toU256 0xa0).toBytes).write
              fmp.toNat w04.toBytes).write
              (fmp.toNat + 0x20) w24.toBytes).write
              (fmp.toNat + 0x40) w44.toBytes).write
              (fmp.toNat + 0x60) w64.toBytes).write
              (fmp.toNat + 0x80) w84.toBytes) ∧
          fmp.toNat + 0xa0 = (fmp + Nat.toU256 0xa0).toNat ∧
          (fmp + Nat.toU256 0xa0).toNat < 2 ^ 64 ∧
          w04 &&& Nat.toU256 (2 ^ 160 - 1) = w04 ∧
          w24 &&& Nat.toU256 (2 ^ 160 - 1) = w24 ∧
          w44 &&& Nat.toU256 0xffffff = w44 ∧
          U256.signextend 2 w64 = w64 ∧
          w84 &&& Nat.toU256 (2 ^ 160 - 1) = w84)
      nd endN := by
  dsimp only [t_2e81_c133] at hs
  step_cps_all
  apply cps_branch hs hc hst hm
  · intro nx _ hs hc hst hm
    dsimp only [t_2eac_c133] at hs
    step_cps_all
    refine cps_callNext hs hc hst hm
      (fun nx' g' endK hg' hs' hc' hst' hm' => by
        rw [show cert.prog[153]? = some t_2e12_c153 from rfl] at hg'
        obtain ⟨rfl⟩ := Option.some.inj hg'
        exact c153_spec hs' hc' hst' hm') ?_
    intro nx mid e _ _ _ hm1 _ hmctx hq hs2
    obtain ⟨hst153, hm153, _, hfmp64⟩ := hq
    have hfmp_eq : (mem.wordAt 0x40 + Nat.toU256 0xa0).toNat =
        (mem.wordAt 0x40).toNat + 0xa0 :=
      U256.toNat_add_toU256_of_lt (by omega)
    have h20 : (mem.wordAt 0x40 + Nat.toU256 0x20).toNat = (mem.wordAt 0x40).toNat + 0x20 :=
      U256.toNat_add_toU256_of_lt (by omega)
    have h40' : (mem.wordAt 0x40 + Nat.toU256 0x40).toNat = (mem.wordAt 0x40).toNat + 0x40 :=
      U256.toNat_add_toU256_of_lt (by omega)
    have h60 : (mem.wordAt 0x40 + Nat.toU256 0x60).toNat = (mem.wordAt 0x40).toNat + 0x60 :=
      U256.toNat_add_toU256_of_lt (by omega)
    have h80 : (mem.wordAt 0x40 + Nat.toU256 0x80).toNat = (mem.wordAt 0x40).toNat + 0x80 :=
      U256.toNat_add_toU256_of_lt (by omega)
    have h40c : (Bytes.toU256 [0x40]).toNat = 0x40 := rfl
    rw [h40c] at hm153 hst153
    clear hs hm1
    have hs := hs2
    clear hs2
    have hc := hmctx
    have hst := hst153
    have hm := hm153
    dsimp only [t_2eb8_c133] at hs
    step_cps_all
    apply cps_branch hs hc hst hm
    · intro nx h04 hs hc hst hm
      have hw04 := (c133_spec_u256_sub_eq_zero h04).symm
      dsimp only [t_2eda_c133] at hs
      step_cps_all
      apply cps_branch hs hc hst hm
      · intro nx h24 hs hc hst hm
        have hw24 := (c133_spec_u256_sub_eq_zero h24).symm
        dsimp only [t_2efc_c133] at hs
        step_cps_all
        apply cps_branch hs hc hst hm
        · intro nx h44 hs hc hst hm
          have hw44 := (c133_spec_u256_sub_eq_zero h44).symm
          dsimp only [t_2f10_c133] at hs
          step_cps_all
          apply cps_branch hs hc hst hm
          · intro nx h64 hs hc hst hm
            have hw64 := (c133_spec_u256_sub_eq_zero h64).symm
            dsimp only [t_2f22_c133] at hs
            step_cps_all
            apply cps_branch hs hc hst hm
            · intro nx h84 hs hc hst hm
              have hw84 := (c133_spec_u256_sub_eq_zero h84).symm
              dsimp only [t_2f48_c133] at hs
              step_cps_all
              apply cps_ret hs hst hm
              intro fin _ _ hst' hm'
              have hn04 : (Bytes.toU256 [0x04]).toNat = 0x04 := rfl
              have hn24 : (Bytes.toU256 [0x24]).toNat = 0x24 := rfl
              have hn44 : (Bytes.toU256 [0x44]).toNat = 0x44 := rfl
              have hn64 : (Bytes.toU256 [0x64]).toNat = 0x64 := rfl
              have hn84 : (Bytes.toU256 [0x84]).toNat = 0x84 := rfl
              have hn20 : (Bytes.toU256 [0x20] : U256) = Nat.toU256 0x20 := rfl
              have hn40 : (Bytes.toU256 [0x40] : U256) = Nat.toU256 0x40 := rfl
              have hn60 : (Bytes.toU256 [0x60] : U256) = Nat.toU256 0x60 := rfl
              have hn80 : (Bytes.toU256 [0x80] : U256) = Nat.toU256 0x80 := rfl
              have hm160 : Bytes.toU256 [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
                  0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff] =
                  Nat.toU256 (2 ^ 160 - 1) := by decide
              have hm24 : Bytes.toU256 [0xff, 0xff, 0xff] = Nat.toU256 0xffffff := by decide
              have hand_eq : ∀ a b : U256, a.and b = a &&& b := fun _ _ => rfl
              rw [hn04, hm160, hand_eq] at hw04
              rw [hn24, hm160, hand_eq] at hw24
              rw [hn44, hm24, hand_eq] at hw44
              rw [hn64] at hw64
              rw [hn84, hm160, hand_eq] at hw84
              rw [hn04, hn24, hn44, hn64, hn84, hn20, hn40, hn60, hn80,
                U256.add_comm (xs := Nat.toU256 0x80) (ys := mem.wordAt 0x40),
                h20, h40', h60, h80] at hm'
              exact ⟨hst', hm', hfmp_eq.symm, hfmp64, hw04, hw24, hw44, hw64, hw84⟩
            · intro nx _ hs hc hst hm; exact halt_zero_revert_spec hs hc hst hm
          · intro nx _ hs hc hst hm; exact halt_zero_revert_spec hs hc hst hm
        · intro nx _ hs hc hst hm; exact halt_zero_revert_spec hs hc hst hm
      · intro nx _ hs hc hst hm; exact halt_zero_revert_spec hs hc hst hm
    · intro nx _ hs hc hst hm; exact halt_zero_revert_spec hs hc hst hm
  · intro nx _ hs hc hst hm
    exact halt_zero_revert_spec hs hc hst hm

/-! ### Hook calldata encoder (`c44`, `c205`, `c200`, `c171`) and `callHook` (`c139`) -/

private theorem endPtr_bounds {dPtr len : U256} (hd : dPtr.toNat < 2 ^ 100)
    (hlen : len.toNat < 2 ^ 100) :
    let rounded := (len + 0x1f) &&& Nat.toU256 (2 ^ 256 - 32)
    let endPtr := rounded + dPtr + 0x20
    dPtr.toNat ≤ endPtr.toNat ∧ endPtr.toNat ≤ dPtr.toNat + len.toNat + 0x40 := by
  have hpow : (2 : Nat) ^ 100 + 2 ^ 100 + 0x40 < 2 ^ 256 := by decide
  have hr : ((len + 0x1f) &&& Nat.toU256 (2 ^ 256 - 32)).toNat ≤ len.toNat + 0x1f :=
    toNat_round32_lt (by omega)
  have hlt1 : ((len + 0x1f) &&& Nat.toU256 (2 ^ 256 - 32)).toNat + 0x20 < 2 ^ 256 := by omega
  have hr1 : (((len + 0x1f) &&& Nat.toU256 (2 ^ 256 - 32)) + Nat.toU256 0x20).toNat =
      ((len + 0x1f) &&& Nat.toU256 (2 ^ 256 - 32)).toNat + 0x20 :=
    U256.toNat_add_toU256_of_lt hlt1
  have hlt2 : (((len + 0x1f) &&& Nat.toU256 (2 ^ 256 - 32)) + dPtr).toNat =
      ((len + 0x1f) &&& Nat.toU256 (2 ^ 256 - 32)).toNat + dPtr.toNat := by
    rw [U256.toNat_add, Nat.lowBits_eq_of_lt (by omega)]
  have hr2 : (((len + 0x1f) &&& Nat.toU256 (2 ^ 256 - 32)) + dPtr + 0x20).toNat =
      ((len + 0x1f) &&& Nat.toU256 (2 ^ 256 - 32)).toNat + dPtr.toNat + 0x20 := by
    rw [show (0x20 : U256) = Nat.toU256 0x20 from rfl, U256.toNat_add_toU256_of_lt (by rw [hlt2]; omega),
      hlt2]
  dsimp only
  rw [hr2]
  exact ⟨by omega, by omega⟩

/-- The ABI bytes tail preserves the entire memory prefix before its destination. -/
theorem c44_prefix_spec {nd : Frame.Run.Node} {endN : Option Frame.Run.Node} {P : Frame.Run.Node → Prop}
    {ctx : CallContext} {off len dPtr retAddr : U256} {rest : List U256} {mem : Memory}
    (hs : SFunc.RunSpine cert nd t_306c_c44 endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = off :: len :: dPtr :: retAddr :: rest)
    (hm : nd.start.state.memory.ByteEq mem)
    (hdhi : dPtr.toNat < 2 ^ 100) (hlen : len.toNat < 2 ^ 100) :
    SpineSeg P
      (fun mid =>
        ∃ endPtr : U256,
          mid.start.state.stack = endPtr :: rest ∧
          dPtr.toNat ≤ endPtr.toNat ∧
          endPtr.toNat ≤ dPtr.toNat + len.toNat + 0x40 ∧
          mid.start.state.memory.AgreeOn 0 dPtr.toNat mem)
      nd endN := by
  dsimp only [t_306c_c44] at hs
  step_cps_all
  apply cps_ret hs hst hm
  intro mid _ _ hst' hm'
  have hpow : (2 : Nat) ^ 100 + 2 ^ 100 + 0x40 < 2 ^ 256 := by decide
  have heq : Bytes.toU256 [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
      0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
      0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xe0] = Nat.toU256 (2 ^ 256 - 32) := by decide
  have h1f : Bytes.toU256 [0x1f] = (0x1f : U256) := by decide
  have h20 : Bytes.toU256 [0x20] = (0x20 : U256) := by decide
  have hand_eq : ∀ a b : U256, a.and b = a &&& b := fun _ _ => rfl
  have hd20 : (dPtr + 0x20).toNat = dPtr.toNat + 0x20 := by
    rw [show (0x20 : U256) = Nat.toU256 0x20 from rfl]
    exact U256.toNat_add_toU256_of_lt (by omega)
  have hdlen1 : (dPtr + len).toNat = dPtr.toNat + len.toNat := by
    rw [U256.toNat_add, Nat.lowBits_eq_of_lt (by omega)]
  have hdlen : (dPtr + len + Bytes.toU256 [0x20]).toNat = dPtr.toNat + len.toNat + 0x20 := by
    rw [h20, show (0x20 : U256) = Nat.toU256 0x20 from rfl,
      U256.toNat_add_toU256_of_lt (by rw [hdlen1]; omega), hdlen1]
  have hag : mid.start.state.memory.AgreeOn 0 dPtr.toNat mem := by
    refine Memory.agreeOn_of_byteEq_left hm' ?_
    refine Memory.AgreeOn.trans
      (Memory.agreeOn_write_of_ge _ 0 dPtr.toNat _ _ (by rw [hdlen]; omega)) ?_
    refine Memory.AgreeOn.trans
      (Memory.agreeOn_write_of_ge _ 0 dPtr.toNat _ _ (by rw [h20, hd20]; omega)) ?_
    exact Memory.agreeOn_write_of_ge _ 0 dPtr.toNat _ _ (Nat.le_refl _)
  have ⟨hb1, hb2⟩ := endPtr_bounds hdhi hlen
  refine ⟨_, hst', ?_, ?_, hag⟩
  · rw [hand_eq, heq, h1f, h20]
    exact hb1
  · rw [hand_eq, heq, h1f, h20]
    exact hb2

/-- `c44` (`copyCalldataBytesAndPad`): zero `SSTORE`s; writes only at `≥ dPtr.toNat`, preserving
`AgreeOn 0x40 0x1c0` when `0x1c0 ≤ dPtr.toNat < 2 ^ 100` and `len.toNat < 2 ^ 100`. -/
theorem c44_spec {nd : Frame.Run.Node} {endN : Option Frame.Run.Node} {P : Frame.Run.Node → Prop}
    {ctx : CallContext} {off len dPtr retAddr : U256} {rest : List U256} {mem : Memory}
    (hs : SFunc.RunSpine cert nd t_306c_c44 endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = off :: len :: dPtr :: retAddr :: rest)
    (hm : nd.start.state.memory.ByteEq mem)
    (hdlo : 0x1c0 ≤ dPtr.toNat) (hdhi : dPtr.toNat < 2 ^ 100) (hlen : len.toNat < 2 ^ 100) :
    SpineSeg P
      (fun mid =>
        ∃ endPtr : U256,
          mid.start.state.stack = endPtr :: rest ∧
          dPtr.toNat ≤ endPtr.toNat ∧
          endPtr.toNat ≤ dPtr.toNat + len.toNat + 0x40 ∧
          mid.start.state.memory.AgreeOn 0x40 0x1c0 mem)
      nd endN := by
  obtain ⟨stores, post⟩ := c44_prefix_spec (P := P) hs hc hst hm hdhi hlen
  refine ⟨stores, fun mid he => ?_⟩
  obtain ⟨p, stack, lo, hi, kept⟩ := post mid he
  exact ⟨p, stack, lo, hi, kept.mono (by decide) hdlo⟩

/-- `c205` (`encodeHookHeaderTail`): zero `SSTORE`s; writes at `dBase + 0x140` and delegates to
`c44`, preserving the prefix below the destination. -/
theorem c205_preserves_prefix {nd : Frame.Run.Node} {endN : Option Frame.Run.Node} {P : Frame.Run.Node → Prop}
    {ctx : CallContext} {dBase hdRel hdLen hdOff retAddr : U256} {rest : List U256} {mem : Memory}
    (hs : SFunc.RunSpine cert nd t_3777_c205 endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = dBase :: hdRel :: hdLen :: hdOff :: retAddr :: rest)
    (hm : nd.start.state.memory.ByteEq mem)
    (hdhi : dBase.toNat < 2 ^ 64 + 64)
    (hrel : hdRel.toNat < 2 ^ 16) (hlen : hdLen.toNat < 2 ^ 64)
    (keepEnd : Nat) (keepField : keepEnd ≤ dBase.toNat + 0x140)
    (keepCopy : keepEnd ≤ dBase.toNat + hdRel.toNat) :
    SpineSeg P
      (fun mid =>
        ∃ endPtr : U256,
          mid.start.state.stack = endPtr :: rest ∧
          dBase.toNat + hdRel.toNat ≤ endPtr.toNat ∧
          endPtr.toNat ≤ dBase.toNat + hdRel.toNat + hdLen.toNat + 0x40 ∧
          mid.start.state.memory.AgreeOn 0x40 keepEnd mem)
      nd endN := by
  dsimp only [t_3777_c205] at hs
  step_cps_all
  refine cps_jump hs hc hst hm fun nx g' hg' hs' hc' hst' hm' => ?_
  rw [show cert.prog[44]? = some t_306c_c44 from rfl] at hg'
  obtain ⟨rfl⟩ := Option.some.inj hg'
  have h140 : Bytes.toU256 [0x01, 0x40] = Nat.toU256 0x140 := by decide
  have h1f : (1 : Fin 16).val = 1 := rfl
  rw [h1f] at hst'
  dsimp only [List.set] at hst'
  have hpow : (2 : Nat) ^ 64 + 64 + 2 ^ 16 + 0x200 < 2 ^ 256 := by decide
  have hpow100 : (2 : Nat) ^ 64 + 64 + 2 ^ 16 < 2 ^ 100 := by decide
  have hd140 : (dBase + Bytes.toU256 [0x01, 0x40]).toNat = dBase.toNat + 0x140 := by
    rw [h140]
    exact U256.toNat_add_toU256_of_lt (by omega)
  have hptr : (dBase + hdRel).toNat = dBase.toNat + hdRel.toNat := by
    rw [U256.toNat_add, Nat.lowBits_eq_of_lt (by omega)]
  have hdhi' : (dBase + hdRel).toNat < 2 ^ 100 := by omega
  have hres := c44_prefix_spec (P := P) hs' hc' hst' hm' hdhi' (by omega)
  refine ⟨hres.1, fun mid hm => ?_⟩
  obtain ⟨endPtr, hstk, hb1, hb2, hag⟩ := hres.2 mid hm
  refine ⟨endPtr, hstk, by omega, by omega, ?_⟩
  exact (hag.mono (by decide) (by omega : keepEnd ≤ (dBase + hdRel).toNat)).trans (Memory.agreeOn_write_of_ge _ 0x40 keepEnd _ _ (by omega))

/-- `c205` (`encodeHookHeaderTail`): zero `SSTORE`s; writes at `dBase + 0x140` and delegates to
`c44`, preserving the prefix below the destination. -/
theorem c205_prefix_spec {nd : Frame.Run.Node} {endN : Option Frame.Run.Node} {P : Frame.Run.Node → Prop}
    {ctx : CallContext} {dBase hdRel hdLen hdOff retAddr : U256} {rest : List U256} {mem : Memory}
    (hs : SFunc.RunSpine cert nd t_3777_c205 endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = dBase :: hdRel :: hdLen :: hdOff :: retAddr :: rest)
    (hm : nd.start.state.memory.ByteEq mem)
    (hdlo : 0x1c0 ≤ dBase.toNat) (hdhi : dBase.toNat < 2 ^ 64)
    (hrel : hdRel.toNat < 2 ^ 16) (hlen : hdLen.toNat < 2 ^ 64)
    (keepEnd : Nat) (keep : keepEnd ≤ dBase.toNat) :
    SpineSeg P
      (fun mid =>
        ∃ endPtr : U256,
          mid.start.state.stack = endPtr :: rest ∧
          dBase.toNat ≤ endPtr.toNat ∧
          endPtr.toNat ≤ dBase.toNat + hdRel.toNat + hdLen.toNat + 0x40 ∧
          mid.start.state.memory.AgreeOn 0x40 keepEnd mem)
      nd endN := by
  obtain ⟨stores, post⟩ := c205_preserves_prefix (P := P) hs hc hst hm (by omega) hrel hlen keepEnd
    (by omega) (by omega)
  refine ⟨stores, fun node eq => ?_⟩
  obtain ⟨last, stack, lo, hi, kept⟩ := post node eq
  exact ⟨last, stack, by omega, hi, kept⟩

/-- The fixed manager-memory prefix before callback encoding. -/
theorem c205_spec {nd : Frame.Run.Node} {endN : Option Frame.Run.Node} {P : Frame.Run.Node → Prop}
    {ctx : CallContext} {dBase hdRel hdLen hdOff retAddr : U256} {rest : List U256} {mem : Memory}
    (hs : SFunc.RunSpine cert nd t_3777_c205 endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = dBase :: hdRel :: hdLen :: hdOff :: retAddr :: rest)
    (hm : nd.start.state.memory.ByteEq mem)
    (hdlo : 0x1c0 ≤ dBase.toNat) (hdhi : dBase.toNat < 2 ^ 64)
    (hrel : hdRel.toNat < 2 ^ 16) (hlen : hdLen.toNat < 2 ^ 64) :
    SpineSeg P
      (fun mid =>
        ∃ endPtr : U256,
          mid.start.state.stack = endPtr :: rest ∧
          dBase.toNat ≤ endPtr.toNat ∧
          endPtr.toNat ≤ dBase.toNat + hdRel.toNat + hdLen.toNat + 0x40 ∧
          mid.start.state.memory.AgreeOn 0x40 0x1c0 mem)
      nd endN :=
  c205_prefix_spec hs hc hst hm hdlo hdhi hrel hlen 0x1c0 hdlo

/-- `c200` (`encodeModifyLiquidityParams`): zero `SSTORE`s; encodes the 4 `ModifyLiquidityParams`
words at `dst + 0xc0 .. dst + 0x120`, delegates to `c205`, preserves the requested prefix below the destination. -/
theorem c200_preserves_prefix {nd : Frame.Run.Node} {endN : Option Frame.Run.Node} {P : Frame.Run.Node → Prop}
    {ctx : CallContext} {paramsPtr ret205 dst hdRel hdLen hdOff ret364f retAddr : U256}
    {rest : List U256} {mem : Memory}
    (hs : SFunc.RunSpine cert nd t_3748_c200 endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack =
      paramsPtr :: ret205 :: dst :: hdRel :: hdLen :: hdOff :: ret364f :: retAddr :: rest)
    (hm : nd.start.state.memory.ByteEq mem)
    (hdhi : dst.toNat < 2 ^ 64 + 64)
    (hrel : hdRel.toNat < 2 ^ 16) (hlen : hdLen.toNat < 2 ^ 64)
    (keepEnd : Nat) (keepField : keepEnd ≤ dst.toNat + 0xc0)
    (keepCopy : keepEnd ≤ dst.toNat + hdRel.toNat) :
    SpineSeg P
      (fun mid =>
        ∃ endPtr : U256,
          mid.start.state.stack = endPtr :: rest ∧
          dst.toNat + hdRel.toNat ≤ endPtr.toNat ∧
          endPtr.toNat ≤ dst.toNat + hdRel.toNat + hdLen.toNat + 0x40 ∧
          mid.start.state.memory.AgreeOn 0x40 keepEnd mem)
      nd endN := by
  dsimp only [t_3748_c200] at hs
  step_cps_all
  refine cps_callNext hs hc hst hm
    (fun nx g' endK hg' hs' hc' hst' hm' => by
      rw [show cert.prog[205]? = some t_3777_c205 from rfl] at hg'
      obtain ⟨rfl⟩ := Option.some.inj hg'
      exact c205_preserves_prefix hs' hc' hst' hm' hdhi hrel hlen keepEnd (by omega) keepCopy) ?_
  intro nx mid e _ _ _ hm1 _ hmctx hq hs2
  obtain ⟨endPtr', hstk205, hb1, hb2, hag⟩ := hq
  have hpow : (2 : Nat) ^ 64 + 64 + 0x200 < 2 ^ 256 := by decide
  have hlo1 : keepEnd ≤ (dst + Bytes.toU256 [0xc0]).toNat := by
    rw [show Bytes.toU256 [0xc0] = Nat.toU256 0xc0 from rfl,
      U256.toNat_add_toU256_of_lt (by omega)]
    omega
  have hlo2 : keepEnd ≤ (dst + Bytes.toU256 [0xe0]).toNat := by
    rw [show Bytes.toU256 [0xe0] = Nat.toU256 0xe0 from rfl,
      U256.toNat_add_toU256_of_lt (by omega)]
    omega
  have hlo3 : keepEnd ≤ (dst + Bytes.toU256 [0x01, 0x00]).toNat := by
    rw [show Bytes.toU256 [0x01, 0x00] = Nat.toU256 0x100 from by decide,
      U256.toNat_add_toU256_of_lt (by omega)]
    omega
  have hlo4 : keepEnd ≤ (dst + Bytes.toU256 [0x01, 0x20]).toNat := by
    rw [show Bytes.toU256 [0x01, 0x20] = Nat.toU256 0x120 from by decide,
      U256.toNat_add_toU256_of_lt (by omega)]
    omega
  have hag0 : mid.start.state.memory.AgreeOn 0x40 keepEnd mem := by
    refine hag.trans ?_
    refine Memory.AgreeOn.trans (Memory.agreeOn_write_of_ge _ 0x40 keepEnd _ _ hlo4) ?_
    refine Memory.AgreeOn.trans (Memory.agreeOn_write_of_ge _ 0x40 keepEnd _ _ hlo3) ?_
    refine Memory.AgreeOn.trans (Memory.agreeOn_write_of_ge _ 0x40 keepEnd _ _ hlo2) ?_
    exact Memory.agreeOn_write_of_ge _ 0x40 keepEnd _ _ hlo1
  dsimp only [t_364f_c200] at hs2
  refine cps_dest hs2 hmctx hstk205 (Memory.byteEq_refl _) fun nx hs hc hst hm => ?_
  refine cps_swap hs hc hst rfl hm fun nx hs hc hst hm => ?_
  refine cps_ret hs hst hm fun fin _ _ hst'' hm'' => ?_
  exact ⟨endPtr', hst'', hb1, hb2, (Memory.agreeOn_of_byteEq_left hm'' hag0)⟩

/-- `c200` (`encodeModifyLiquidityParams`): zero `SSTORE`s; encodes the 4 `ModifyLiquidityParams`
words at `dst + 0xc0 .. dst + 0x120`, delegates to `c205`, preserves the requested prefix below the destination. -/
theorem c200_prefix_spec {nd : Frame.Run.Node} {endN : Option Frame.Run.Node} {P : Frame.Run.Node → Prop}
    {ctx : CallContext} {paramsPtr ret205 dst hdRel hdLen hdOff ret364f retAddr : U256}
    {rest : List U256} {mem : Memory}
    (hs : SFunc.RunSpine cert nd t_3748_c200 endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack =
      paramsPtr :: ret205 :: dst :: hdRel :: hdLen :: hdOff :: ret364f :: retAddr :: rest)
    (hm : nd.start.state.memory.ByteEq mem)
    (_hplo : 0x40 ≤ paramsPtr.toNat) (_hphi : paramsPtr.toNat < 2 ^ 64)
    (hdlo : 0x1c0 ≤ dst.toNat) (hdhi : dst.toNat < 2 ^ 64)
    (hrel : hdRel.toNat < 2 ^ 16) (hlen : hdLen.toNat < 2 ^ 64)
    (keepEnd : Nat) (keep : keepEnd ≤ dst.toNat) :
    SpineSeg P
      (fun mid =>
        ∃ endPtr : U256,
          mid.start.state.stack = endPtr :: rest ∧
          dst.toNat ≤ endPtr.toNat ∧
          endPtr.toNat ≤ dst.toNat + hdRel.toNat + hdLen.toNat + 0x40 ∧
          mid.start.state.memory.AgreeOn 0x40 keepEnd mem)
      nd endN := by
  obtain ⟨stores, post⟩ := c200_preserves_prefix (P := P) hs hc hst hm (by omega) hrel hlen keepEnd
    (by omega) (by omega)
  refine ⟨stores, fun node eq => ?_⟩
  obtain ⟨last, stack, lo, hi, kept⟩ := post node eq
  exact ⟨last, stack, by omega, hi, kept⟩

/-- The fixed manager-memory prefix before callback encoding. -/
theorem c200_spec {nd : Frame.Run.Node} {endN : Option Frame.Run.Node} {P : Frame.Run.Node → Prop}
    {ctx : CallContext} {paramsPtr ret205 dst hdRel hdLen hdOff ret364f retAddr : U256}
    {rest : List U256} {mem : Memory}
    (hs : SFunc.RunSpine cert nd t_3748_c200 endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack =
      paramsPtr :: ret205 :: dst :: hdRel :: hdLen :: hdOff :: ret364f :: retAddr :: rest)
    (hm : nd.start.state.memory.ByteEq mem)
    (_hplo : 0x40 ≤ paramsPtr.toNat) (_hphi : paramsPtr.toNat < 2 ^ 64)
    (hdlo : 0x1c0 ≤ dst.toNat) (hdhi : dst.toNat < 2 ^ 64)
    (hrel : hdRel.toNat < 2 ^ 16) (hlen : hdLen.toNat < 2 ^ 64) :
    SpineSeg P
      (fun mid =>
        ∃ endPtr : U256,
          mid.start.state.stack = endPtr :: rest ∧
          dst.toNat ≤ endPtr.toNat ∧
          endPtr.toNat ≤ dst.toNat + hdRel.toNat + hdLen.toNat + 0x40 ∧
          mid.start.state.memory.AgreeOn 0x40 0x1c0 mem)
      nd endN :=
  c200_prefix_spec hs hc hst hm _hplo _hphi hdlo hdhi hrel hlen 0x1c0 hdlo

/-- `c171` (`encodeBeforeModifyLiquidityCalldata`): zero `SSTORE`s; writes only at `≥ dst.toNat`,
preserving the requested prefix below the destination and bounding the returned end pointer. -/
theorem c171_prefix_spec {nd : Frame.Run.Node} {endN : Option Frame.Run.Node} {P : Frame.Run.Node → Prop}
    {ctx : CallContext} {dst sender keyPtr paramsPtr hdOff hdLen retAddr : U256}
    {rest : List U256} {mem : Memory}
    (hs : SFunc.RunSpine cert nd t_36cb_c171 endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack =
      dst :: sender :: keyPtr :: paramsPtr :: hdOff :: hdLen :: retAddr :: rest)
    (hm : nd.start.state.memory.ByteEq mem)
    (_hklo : 0x40 ≤ keyPtr.toNat) (_hkhi : keyPtr.toNat < 2 ^ 64)
    (_hplo : 0x40 ≤ paramsPtr.toNat) (_hphi : paramsPtr.toNat < 2 ^ 64)
    (hdlo : 0x1c0 ≤ dst.toNat) (hdhi : dst.toNat < 2 ^ 64)
    (hlen : hdLen.toNat < 2 ^ 64)
    (keepEnd : Nat) (keep : keepEnd ≤ dst.toNat) :
    SpineSeg P
      (fun mid =>
        ∃ endPtr : U256,
          mid.start.state.stack = endPtr :: rest ∧
          dst.toNat ≤ endPtr.toNat ∧
          endPtr.toNat ≤ dst.toNat + 0x160 + hdLen.toNat + 0x40 ∧
          mid.start.state.memory.AgreeOn 0x40 keepEnd mem)
      nd endN := by
  have h20 : Bytes.toU256 [0x20] = Nat.toU256 0x20 := rfl
  have h40 : Bytes.toU256 [0x40] = Nat.toU256 0x40 := rfl
  have h60 : Bytes.toU256 [0x60] = Nat.toU256 0x60 := rfl
  have h80 : Bytes.toU256 [0x80] = Nat.toU256 0x80 := rfl
  have ha0 : Bytes.toU256 [0xa0] = Nat.toU256 0xa0 := rfl
  have hpow : (2 : Nat) ^ 64 + 0x200 < 2 ^ 256 := by decide
  have hrel : (Bytes.toU256 [0x01, 0x60]).toNat = 0x160 := by decide
  have hlo1 : keepEnd ≤ (dst + Bytes.toU256 [0x20]).toNat := by
    rw [h20, U256.toNat_add_toU256_of_lt (by omega)]
    omega
  have hd20_lt : (dst + Bytes.toU256 [0x20]).toNat < 2 ^ 64 + 0x20 := by
    rw [h20, U256.toNat_add_toU256_of_lt (by omega)]
    omega
  have hlo2 : keepEnd ≤ (dst + Bytes.toU256 [0x20] + Bytes.toU256 [0x20]).toNat := by
    nth_rw 2 [h20]
    rw [U256.toNat_add_toU256_of_lt (by omega)]
    have : keepEnd ≤ (dst + Bytes.toU256 [0x20]).toNat := hlo1
    omega
  have hlo3 : keepEnd ≤ (dst + Bytes.toU256 [0x20] + Bytes.toU256 [0x40]).toNat := by
    rw [h40, U256.toNat_add_toU256_of_lt (by omega)]
    omega
  have hlo4 : keepEnd ≤ (dst + Bytes.toU256 [0x20] + Bytes.toU256 [0x60]).toNat := by
    rw [h60, U256.toNat_add_toU256_of_lt (by omega)]
    omega
  have hlo5 : keepEnd ≤ (dst + Bytes.toU256 [0x20] + Bytes.toU256 [0x80]).toNat := by
    rw [h80, U256.toNat_add_toU256_of_lt (by omega)]
    omega
  dsimp only [t_36cb_c171] at hs
  step_cps_nom_all
  try norm_stack hst
  refine cps_mstore_opaque hs hc hst hm fun nx m1 hs hc hst hm hm1 => ?_
  have hag1 : m1.AgreeOn 0x40 keepEnd mem :=
    Memory.agreeOn_of_byteEq_left hm1 (Memory.agreeOn_write_of_ge _ 0x40 keepEnd _ _ keep)
  step_cps_nom_all
  try norm_stack hst
  refine cps_mstore_opaque hs hc hst hm fun nx m2 hs hc hst hm hm2 => ?_
  have hag2 : m2.AgreeOn 0x40 keepEnd m1 :=
    Memory.agreeOn_of_byteEq_left hm2 (Memory.agreeOn_write_of_ge _ 0x40 keepEnd _ _ hlo1)
  step_cps_nom_all
  refine cps_mstore_opaque hs hc hst hm fun nx m3 hs hc hst hm hm3 => ?_
  have hag3 : m3.AgreeOn 0x40 keepEnd m2 :=
    Memory.agreeOn_of_byteEq_left hm3 (Memory.agreeOn_write_of_ge _ 0x40 keepEnd _ _ hlo2)
  step_cps_nom_all
  refine cps_mstore_opaque hs hc hst hm fun nx m4 hs hc hst hm hm4 => ?_
  have hag4 : m4.AgreeOn 0x40 keepEnd m3 :=
    Memory.agreeOn_of_byteEq_left hm4 (Memory.agreeOn_write_of_ge _ 0x40 keepEnd _ _ hlo3)
  step_cps_nom_all
  refine cps_mstore_opaque hs hc hst hm fun nx m5 hs hc hst hm hm5 => ?_
  have hag5 : m5.AgreeOn 0x40 keepEnd m4 :=
    Memory.agreeOn_of_byteEq_left hm5 (Memory.agreeOn_write_of_ge _ 0x40 keepEnd _ _ hlo4)
  step_cps_nom_all
  try norm_stack hst
  refine cps_mstore_opaque hs hc hst hm fun nx m6 hs hc hst hm hm6 => ?_
  have hag6 : m6.AgreeOn 0x40 keepEnd m5 :=
    Memory.agreeOn_of_byteEq_left hm6 (Memory.agreeOn_write_of_ge _ 0x40 keepEnd _ _ hlo5)
  refine cps_jump hs hc hst hm fun nx g' hg' hs' hc' hst' hm' => ?_
  rw [show cert.prog[200]? = some t_3748_c200 from rfl] at hg'
  obtain ⟨rfl⟩ := Option.some.inj hg'
  have hres := c200_prefix_spec (P := P) hs' hc' hst' hm' _hplo _hphi hdlo hdhi (by rw [hrel]; omega) hlen keepEnd keep
  refine ⟨hres.1, fun mid hm => ?_⟩
  obtain ⟨endPtr, hstk, hb1, hb2, hag⟩ := hres.2 mid hm
  refine ⟨endPtr, hstk, hb1, by rw [hrel] at hb2; omega, ?_⟩
  exact hag.trans (hag6.trans (hag5.trans (hag4.trans (hag3.trans (hag2.trans hag1)))))

/-- The fixed manager-memory prefix before callback encoding. -/
theorem c171_spec {nd : Frame.Run.Node} {endN : Option Frame.Run.Node} {P : Frame.Run.Node → Prop}
    {ctx : CallContext} {dst sender keyPtr paramsPtr hdOff hdLen retAddr : U256}
    {rest : List U256} {mem : Memory}
    (hs : SFunc.RunSpine cert nd t_36cb_c171 endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack =
      dst :: sender :: keyPtr :: paramsPtr :: hdOff :: hdLen :: retAddr :: rest)
    (hm : nd.start.state.memory.ByteEq mem)
    (_hklo : 0x40 ≤ keyPtr.toNat) (_hkhi : keyPtr.toNat < 2 ^ 64)
    (_hplo : 0x40 ≤ paramsPtr.toNat) (_hphi : paramsPtr.toNat < 2 ^ 64)
    (hdlo : 0x1c0 ≤ dst.toNat) (hdhi : dst.toNat < 2 ^ 64)
    (hlen : hdLen.toNat < 2 ^ 64) :
    SpineSeg P
      (fun mid =>
        ∃ endPtr : U256,
          mid.start.state.stack = endPtr :: rest ∧
          dst.toNat ≤ endPtr.toNat ∧
          endPtr.toNat ≤ dst.toNat + 0x160 + hdLen.toNat + 0x40 ∧
          mid.start.state.memory.AgreeOn 0x40 0x1c0 mem)
      nd endN :=
  c171_prefix_spec hs hc hst hm _hklo _hkhi _hplo _hphi hdlo hdhi hlen 0x1c0 hdlo

private theorem c62_spec {nd : Frame.Run.Node} {endN : Option Frame.Run.Node}
    {P : Frame.Run.Node → Prop} {ctx : CallContext} {a b cond retAddr rv : U256}
    {rest : List U256} {mem : Memory}
    (hs : SFunc.RunSpine cert nd t_3f87_c62 endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = a :: b :: cond :: retAddr :: rv :: rest)
    (hm : nd.start.state.memory.ByteEq mem) :
    SpineSeg P (fun mid => mid.start.state.stack = rv :: rest ∧ mid.start.state.memory.ByteEq mem)
      nd endN := by
  dsimp only [t_3f87_c62] at hs
  step_cps_all
  apply cps_branch hs hc hst hm
  · intro nx _ hs hc hst hm
    dsimp only [t_3f8e_c62] at hs
    apply cps_ret hs hst hm
    intro mid _ _ hst' hm'
    exact ⟨hst', hm'⟩
  · intro nx _ hs hc hst hm
    exact error_revert_spec hs hc hst hm

/-- When the callback reports failure, c139 cannot return to its caller. -/
theorem c139_revert_spec {nd : Frame.Run.Node} {endN : Option Frame.Run.Node}
    {P Q : Frame.Run.Node → Prop} {ctx : CallContext} {a0 a1 retAddr ptr20 : U256}
    {rest : List U256} {mem : Memory}
    (hs : SFunc.RunSpine cert nd t_3fc3_c139 endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = a0 :: a1 :: retAddr :: ptr20 :: rest)
    (hm : nd.start.state.memory.ByteEq mem) :
    SpineSeg P Q nd endN := by
  dsimp only [t_3fc3_c139] at hs
  step_cps_all
  apply cps_branch hs hc hst hm
  · intro nx _ hs _ _ _
    exact spineSeg_noSStore_alwaysHalts (by decide) rfl hs
  · intro nx _ hs hc hst hm
    dsimp only [t_40d7_c139] at hs
    step_cps_all
    refine cps_jump hs hc hst hm fun nx g' hg' hs' _ _ _ => ?_
    rw [show cert.prog[195]? = some t_3ff3_c195 from rfl] at hg'
    obtain ⟨rfl⟩ := Option.some.inj hg'
    exact spineSeg_of_noSStoreEntry (k := 195) (by decide +kernel) rfl hs' fun _ hm_eq => by
      cases hm_eq
      exact False.elim (hs'.false_of_alwaysHalts rfl)

/-- The return buffer holds the exact length and bytes supplied by the child, and the free
pointer at `0x40` is at most `0x3f` bytes past them. -/
structure HookReplyImage (M : Memory) (p : Nat) (out : Bytes) : Prop where
  length : (M.wordAt p).toNat = out.length
  bytes : (M.read (p + 32) out.length).1 = out
  free : (M.wordAt 0x40).toNat ≤ p + out.length + 0x3f

private theorem hookReplyImage_write {M N : Memory} {p : Nat} {out : Bytes}
    (bound : out.length < 2^256)
    (eq : N.ByteEq ((M.write p out.length.toU256.toBytes).write (p + 32) out))
    (free : (N.wordAt 0x40).toNat ≤ p + out.length + 0x3f) : HookReplyImage N p out := by
  refine ⟨?_, ?_, free⟩
  · rw [Memory.wordAt_eq_of_byteEq eq, Memory.wordAt_write_disjoint _ p _ _ (.inr (by omega)),
      Memory.wordAt_write_self, U256.toNat_toU256_of_lt bound]
  · rw [Memory.read_eq_of_byteEq eq, Memory.read_write_exact]

/-- On the successful child branch, the helper returns the actual pointer and its reply bytes. -/
theorem c139_success_reply {nd : Frame.Run.Node} {endN : Option Frame.Run.Node}
    {P : Frame.Run.Node → Prop} {ctx : CallContext} {a0 a1 retAddr ptr20 : U256}
    {rest : List U256} {mem : Memory}
    (hs : SFunc.RunSpine cert nd t_3f3d_c139 endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = a0 :: a1 :: retAddr :: ptr20 :: rest)
    (hm : nd.start.state.memory.ByteEq mem)
    (hrdlt : nd.start.state.machine.returnData.length < 2 ^ 160)
    (hfmp_lo : 0x1c0 ≤ (mem.wordAt 0x40).toNat)
    (hfmp_hi : (mem.wordAt 0x40).toNat < 2 ^ 200) :
    SpineSeg P
      (fun mid =>
        mid.start.state.stack = mem.wordAt 64 :: rest ∧
        mid.start.state.memory.AgreeOn 0x80 0x1c0 mem ∧
        0x1c0 ≤ (mid.start.state.memory.wordAt 0x40).toNat ∧
        HookReplyImage mid.start.state.memory (mem.wordAt 64).toNat nd.start.state.machine.returnData)
      nd endN := by
  set rd := nd.start.state.machine.returnData
  dsimp only [t_3f3d_c139] at hs
  apply cps_pop_rd hs hc hst hm; intro nx hs hc hst hm hrd_a
  apply cps_pop_rd hs hc hst hm; intro nx hs hc hst hm hrd_b
  apply cps_push_rd hs hc hst hm; intro nx hs hc hst hm hrd_c
  apply cps_mload_rd hs hc hst hm; intro nx hs hc hst hm hrd_d
  apply cps_swap_rd hs hc hst rfl hm; intro nx hs hc hst hm hrd_e
  norm_stack hst
  apply cps_push_rd hs hc hst hm; intro nx hs hc hst hm hrd_f
  apply cps_push_rd hs hc hst hm; intro nx0 hs hc hst hm hrd_g
  have hrd0 : nx0.start.state.machine.returnData = rd :=
    hrd_g.trans (hrd_f.trans (hrd_e.trans (hrd_d.trans (hrd_c.trans (hrd_b.trans hrd_a)))))
  apply cps_returndatasize hs hc hst hm; intro nx1 hs hc hst hm hrd1
  rw [hrd0] at hst
  apply cps_binary_rd (op := .add) (by decide) rfl hs hc hst hm
  intro nx2 hs hc hst hm hrd2
  apply cps_binary_rd (op := .and) (by decide) rfl hs hc hst hm
  intro nx3 hs hc hst hm hrd3
  apply cps_dup_rd hs hc hst rfl hm; intro nx3b hs hc hst hm hrd3b
  apply cps_binary_rd (op := .add) (by decide) rfl hs hc hst hm
  intro nx4 hs hc hst hm hrd4
  apply cps_push_rd hs hc hst hm; intro nx5 hs hc hst hm hrd5
  apply cps_mstore_rd hs hc hst hm; intro nx6 hs hc hst hm hrd6
  have hrd6_eq : nx6.start.state.machine.returnData = rd :=
    hrd6.trans (hrd5.trans (hrd4.trans (hrd3b.trans (hrd3.trans (hrd2.trans (hrd1.trans hrd0))))))
  apply cps_returndatasize hs hc hst hm; intro nx7 hs hc hst hm hrd7
  rw [hrd6_eq] at hst
  apply cps_dup_rd hs hc hst rfl hm; intro nx8 hs hc hst hm hrd8
  apply cps_mstore_rd hs hc hst hm; intro nx9 hs hc hst hm hrd9
  have hrd9_eq : nx9.start.state.machine.returnData = rd :=
    hrd9.trans (hrd8.trans (hrd7.trans hrd6_eq))
  apply cps_returndatasize hs hc hst hm; intro nx10 hs hc hst hm hrd10
  rw [hrd9_eq] at hst
  apply cps_swap_rd hs hc hst rfl hm; intro nx10a hs hc hst hm hrd10a
  norm_stack hst
  apply cps_push_rd hs hc hst hm; intro nx10b hs hc hst hm hrd10b
  apply cps_dup_rd hs hc hst rfl hm; intro nx10c hs hc hst hm hrd10c
  apply cps_binary_rd (op := .add) (by decide) rfl hs hc hst hm
  intro nx11 hs hc hst hm hrd11
  apply cps_swap_rd hs hc hst rfl hm; intro nx11a hs hc hst hm hrd11a
  norm_stack hst
  apply cps_push_rd hs hc hst hm; intro nx12 hs hc hst hm hrd12
  apply cps_dup_rd hs hc hst rfl hm; intro nx13 hs hc hst hm hrd13
  have hrd13_eq : nx13.start.state.machine.returnData = rd :=
    hrd13.trans (hrd12.trans (hrd11a.trans (hrd11.trans
      (hrd10c.trans (hrd10b.trans (hrd10a.trans (hrd10.trans hrd9_eq)))))))
  apply cps_returndatacopy hs hc hst hm; intro nx hs hc hst hm _
  rw [hrd13_eq] at hm
  apply cps_push hs hc hst hm; intro nx hs hc hst hm
  apply cps_dup hs hc hst rfl hm; intro nx hs hc hst hm
  apply cps_mload hs hc hst hm; intro nx hs hc hst hm
  apply cps_binary (by decide) rfl hs hc hst hm; intro nx hs hc hst hm
  apply cps_swap hs hc hst rfl hm; intro nx hs hc hst hm
  apply cps_dup hs hc hst rfl hm; intro nx hs hc hst hm
  apply cps_unary (by decide) rfl hs hc hst hm; intro nx hs hc hst hm
  apply cps_push hs hc hst hm; intro nx hs hc hst hm
  have h40n : (Bytes.toU256 [0x40]).toNat = 0x40 := rfl
  rw [h40n] at hst hm
  norm_stack hst
  set fmp := mem.wordAt 0x40
  have heq : Bytes.toU256 [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
      0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
      0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xe0] = Nat.toU256 (2 ^ 256 - 32) := by decide
  have h3f : Bytes.toU256 [0x3f] = (0x3f : U256) := by decide
  have hand_eq : ∀ a b : U256, a.and b = a &&& b := fun _ _ => rfl
  have hpow160 : (2 : Nat) ^ 160 + 0x3f < 2 ^ 256 := by decide
  have hpow200 : (2 : Nat) ^ 200 + 2 ^ 160 + 0x40 < 2 ^ 256 := by decide
  have hr63 : ((rd.length.toU256 + 0x3f) &&& Nat.toU256 (2 ^ 256 - 32)).toNat ≤
      rd.length + 0x3f := by
    have hrl : rd.length.toU256.toNat = rd.length :=
      U256.toNat_toU256_of_lt (by omega)
    have hle := toNat_round63_le (x := rd.length.toU256) (by rw [hrl]; omega)
    rw [hrl] at hle
    exact hle
  have hadd_fmp : (fmp + ((rd.length.toU256 + 0x3f) &&& Nat.toU256 (2 ^ 256 - 32))).toNat =
      fmp.toNat + ((rd.length.toU256 + 0x3f) &&& Nat.toU256 (2 ^ 256 - 32)).toNat := by
    rw [U256.toNat_add, Nat.lowBits_eq_of_lt (by omega)]
  have h20 : Bytes.toU256 [0x20] = Nat.toU256 0x20 := rfl
  have hfmp20 : (fmp + Bytes.toU256 [0x20]).toNat = fmp.toNat + 0x20 := by
    rw [h20]
    exact U256.toNat_add_toU256_of_lt (by omega)
  have hag_ret : ∀ (m : Memory),
      m.ByteEq
        ((((mem.write 0x40 (fmp + (rd.length.toU256 + Bytes.toU256 [0x3f]).and
            (Bytes.toU256 [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
              0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
              0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xe0])).toBytes).write
          fmp.toNat rd.length.toU256.toBytes).write
          (fmp + Bytes.toU256 [0x20]).toNat (rd.sliceD (Bytes.toU256 []).toNat
            rd.length.toU256.toNat 0))) →
      m.AgreeOn 0x80 0x1c0 mem ∧ 0x1c0 ≤ (m.wordAt 0x40).toNat ∧ HookReplyImage m fmp.toNat rd := by
    intro m hm_eq
    have hag1 : m.AgreeOn 0x80 0x1c0 mem := by
      refine Memory.agreeOn_of_byteEq_left hm_eq ?_
      refine Memory.AgreeOn.trans
        (Memory.agreeOn_write_of_ge _ 0x80 0x1c0 _ _ (by rw [hfmp20]; omega)) ?_
      refine Memory.AgreeOn.trans
        (Memory.agreeOn_write_of_ge _ 0x80 0x1c0 _ _ hfmp_lo) ?_
      exact Memory.agreeOn_write_of_lt _ 0x80 0x1c0 _ _
        (by rw [U256.length_toBytes]; omega)
    have hw40 : m.wordAt 0x40 =
        (fmp + (rd.length.toU256 + Bytes.toU256 [0x3f]).and
          (Bytes.toU256 [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
            0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
            0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xe0])) := by
      rw [Memory.wordAt_eq_of_byteEq hm_eq 0x40]
      rw [Memory.wordAt_write_disjoint _ 0x40 _ _ (Or.inr (by rw [hfmp20]; omega))]
      rw [Memory.wordAt_write_disjoint _ 0x40 _ _ (Or.inr (by omega))]
      exact Memory.wordAt_write_self _ 0x40 _
    have freeTo : (m.wordAt 0x40).toNat = fmp.toNat +
        ((rd.length.toU256 + 0x3f) &&& Nat.toU256 (2 ^ 256 - 32)).toNat := by
      rw [hw40, hand_eq, heq, h3f, hadd_fmp]
    have image : HookReplyImage m fmp.toNat rd := by
      have rdLen : rd.length.toU256.toNat = rd.length := U256.toNat_toU256_of_lt (by omega)
      rw [hfmp20, rdLen, show (Bytes.toU256 []).toNat = 0 by decide,
        List.sliceD, List.drop_zero, List.takeD_eq_self _ rfl] at hm_eq
      exact hookReplyImage_write (by omega) hm_eq (by rw [freeTo]; omega)
    rw [freeTo]
    exact ⟨hag1, by omega, image⟩
  apply cps_branch hs hc hst hm
  · intro nx _ hs hc hst hm
    have hres := c62_spec (P := P) hs hc hst hm
    refine ⟨hres.1, fun mid hm_eq => ?_⟩
    obtain ⟨hstk', hm'⟩ := hres.2 mid hm_eq
    obtain ⟨hag, hlo, image⟩ := hag_ret mid.start.state.memory hm'
    exact ⟨hstk', hag, hlo, image⟩
  · intro nx _ hs hc hst hm
    dsimp only [t_3f8f_c139] at hs
    step_cps_all
    norm_stack hst
    refine cps_jump hs hc hst hm fun nx g' hg' hs' hc' hst' hm' => ?_
    rw [show cert.prog[62]? = some t_3f87_c62 from rfl] at hg'
    obtain ⟨rfl⟩ := Option.some.inj hg'
    have hres := c62_spec (P := P) hs' hc' hst' hm'
    refine ⟨hres.1, fun mid hm_eq => ?_⟩
    obtain ⟨hstk', hm''⟩ := hres.2 mid hm_eq
    obtain ⟨hag, hlo, image⟩ := hag_ret mid.start.state.memory hm''
    exact ⟨hstk', hag, hlo, image⟩

/-- `c139` (`callHook`): zero `SSTORE`s; under `stateGas = none`, bounded `mem[0x40]` in
`[0x1c0, 2 ^ 200)`, and calldata size `< 2 ^ 160`, preserves `AgreeOn 0x80 0x1c0` and maintains
`0x1c0 ≤ (mem'[0x40]).toNat` on return. -/
theorem c139_spec {nd : Frame.Run.Node} {endN : Option Frame.Run.Node} {P : Frame.Run.Node → Prop}
    {ctx : CallContext} {target dataPtr retAddr : U256} {rest : List U256} {mem : Memory}
    (hs : SFunc.RunSpine cert nd t_3f25_c139 endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = target :: dataPtr :: retAddr :: rest)
    (hm : nd.start.state.memory.ByteEq mem)
    (hn : ctx.block.rules.stateGas = none)
    (hsz : (mem.wordAt dataPtr.toNat).toNat < 2 ^ 160)
    (hfmp_lo : 0x1c0 ≤ (mem.wordAt 0x40).toNat)
    (hfmp_hi : (mem.wordAt 0x40).toNat < 2 ^ 200) :
    SpineSeg P
      (fun mid =>
        (∃ rv : U256, mid.start.state.stack = rv :: rest) ∧
        mid.start.state.memory.AgreeOn 0x80 0x1c0 mem ∧
        0x1c0 ≤ (mid.start.state.memory.wordAt 0x40).toNat)
      nd endN := by
  dsimp only [t_3f25_c139] at hs
  iterate 15 step_cps
  try norm_stack hst
  step_cps_all
  apply cps_gas hs hc hst hm; intro nx _ hs hc hst hm
  refine cps_call hs hc hst hm hn hsz fun nx0 flag hs hc hst ha1 ha2 hrdlt => ?_
  have hc_byteEq : nx0.start.state.memory.ByteEq mem := by
    intro j
    exact ha2 j (by rw [show (Bytes.toU256 [] : U256).toNat = 0 from rfl]; omega)
  clear ha1 ha2
  have hm := hc_byteEq
  apply cps_unary_rd (by decide) rfl hs hc hst hm; intro nx1 hs hc hst hm hrd1
  apply cps_push_rd hs hc hst hm; intro nx2 hs hc hst hm hrd2
  apply cps_branch_rd hs hc hst hm
  · intro nx _ hs hc hst hm hrd3
    have hrd_nx : nx.start.state.machine.returnData.length < 2 ^ 160 := by
      rw [hrd3, hrd2, hrd1]; exact hrdlt
    obtain ⟨stores, post⟩ := c139_success_reply (P := P) hs hc hst hm hrd_nx hfmp_lo hfmp_hi
    refine ⟨stores, fun mid he => ?_⟩
    obtain ⟨st, mem, lo, _⟩ := post mid he
    exact ⟨⟨_, st⟩, mem, lo⟩
  · intro nx _ hs hc hst hm _
    exact c139_revert_spec hs hc hst hm

/-! ### `c134` (bytes calldata decoder) and fixed-shape `noSStore` / `noMemWriteOnRet` helpers -/

/-- `c134` (`decodeBytes`): zero `SSTORE`s, preserves memory, returns `len :: (off + 0x20) :: rest`
with `len.toNat < 2 ^ 64`. -/
theorem c134_spec {nd : Frame.Run.Node} {endN : Option Frame.Run.Node} {P : Frame.Run.Node → Prop}
    {ctx : CallContext} {off cdSize retAddr : U256} {rest : List U256} {mem : Memory}
    (hs : SFunc.RunSpine cert nd t_2f4d_c134 endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = off :: cdSize :: retAddr :: rest)
    (hm : nd.start.state.memory.ByteEq mem) :
    SpineSeg P
      (fun mid =>
        let hdLen := calldataWord ctx.calldata off.toNat
        mid.start.state.stack = hdLen :: (off + Nat.toU256 0x20) :: rest ∧
          mid.start.state.memory.ByteEq mem ∧ hdLen.toNat < 2 ^ 64)
      nd endN := by
  dsimp only [t_2f4d_c134] at hs
  step_cps_all
  apply cps_branch hs hc hst hm
  · intro nx _ hs hc hst hm
    dsimp only [t_2f5a_c134] at hs
    step_cps_all
    apply cps_branch hs hc hst hm
    · intro nx hgt hs hc hst hm
      have hmax64 : Bytes.toU256 [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff] =
          Nat.toU256 0xffffffffffffffff := by decide
      rw [hmax64] at hgt
      have hlt := toNat_lt_64_of_gtCheck_max64_eq_zero hgt
      dsimp only [t_2f6c_c134] at hs
      step_cps_all
      apply cps_branch hs hc hst hm
      · intro nx _ hs hc hst hm
        dsimp only [t_2f7a_c134] at hs
        apply cps_ret hs hst hm
        intro mid _ _ hst' hm'
        rw [show Bytes.toU256 [0x20] = Nat.toU256 0x20 from rfl] at hst'
        norm_stack hst'
        exact ⟨hst', hm', hlt⟩
      · intro nx _ hs hc hst hm
        exact halt_zero_revert_spec hs hc hst hm
    · intro nx _ hs hc hst hm
      exact halt_zero_revert_spec hs hc hst hm
  · intro nx _ hs hc hst hm
    exact halt_zero_revert_spec hs hc hst hm

def entryShapeOk (k frameLen rets : Nat) : Bool :=
  match cert.entries[k]? with
  | some e => e.frame.length == frameLen && e.rets == rets
  | none => false

theorem entryShape_of_ok {k frameLen rets : Nat} {e : Entry}
    (h : entryShapeOk k frameLen rets = true) (he : cert.entries[k]? = some e) :
    e.frame.length = frameLen ∧ e.rets = rets := by
  unfold entryShapeOk at h
  rw [he] at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h

theorem cps_callNext_noSStore_noMem_0 {nd : Frame.Run.Node} {kIdx frameLen : Nat} {g : SFunc}
    {f : SFunc} {endN : Option Frame.Run.Node} {P Q : Frame.Run.Node → Prop} {ctx : CallContext}
    {d : U256} {rest post : List U256} {mem : Memory}
    (hg : cert.prog[kIdx]? = some g)
    (hsh : entryShapeOk kIdx frameLen 0 = true)
    (hns : noSStoreMask.getD kIdx false = true)
    (hnw : noMemWriteOnRetMask.getD kIdx false = true)
    (hdrop : rest.drop frameLen = post)
    (hs : SFunc.RunSpine cert nd (.callNext kIdx f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = d :: rest) (hmem : nd.start.state.memory.ByteEq mem)
    (k : ∀ nx, SFunc.RunSpine cert nx f endN → nx.start.context = ctx →
      nx.start.state.stack = post → nx.start.state.memory.ByteEq mem → SpineSeg P Q nx endN) :
    SpineSeg P Q nd endN := by
  refine cps_callNext (Qk := fun nx mid => mid.start.state.memory.ByteEq nx.start.state.memory)
    hs hctx hst hmem
    (fun nx g' endK hg' hs' _ _ _ => by
      rw [hg] at hg'
      obtain ⟨rfl⟩ := Option.some.inj hg'
      exact spineSeg_of_noSStoreEntry hns hg hs' fun mid hm => by
        cases hm
        exact mem_byteEq_of_noMemWriteOnRetEntry hnw hg hs')
    (fun nx mid e he _ _ hm1 hstk hmctx hqk hs2 => by
      obtain ⟨hflen, hrets⟩ := entryShape_of_ok hsh he
      obtain ⟨S1, hS1len, hS1eq⟩ := hstk
      rw [hrets, List.length_eq_zero_iff] at hS1len
      subst hS1len
      rw [List.nil_append, hflen, hdrop] at hS1eq
      exact k mid hs2 hmctx hS1eq (Memory.byteEq_trans hqk hm1))

theorem cps_callNext_noSStore_noMem_1 {nd : Frame.Run.Node} {kIdx frameLen : Nat} {g : SFunc}
    {f : SFunc} {endN : Option Frame.Run.Node} {P Q : Frame.Run.Node → Prop} {ctx : CallContext}
    {d : U256} {rest post : List U256} {mem : Memory}
    (hg : cert.prog[kIdx]? = some g)
    (hsh : entryShapeOk kIdx frameLen 1 = true)
    (hns : noSStoreMask.getD kIdx false = true)
    (hnw : noMemWriteOnRetMask.getD kIdx false = true)
    (hdrop : rest.drop frameLen = post)
    (hs : SFunc.RunSpine cert nd (.callNext kIdx f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = d :: rest) (hmem : nd.start.state.memory.ByteEq mem)
    (k : ∀ nx rv, SFunc.RunSpine cert nx f endN → nx.start.context = ctx →
      nx.start.state.stack = rv :: post → nx.start.state.memory.ByteEq mem → SpineSeg P Q nx endN) :
    SpineSeg P Q nd endN := by
  refine cps_callNext (Qk := fun nx mid => mid.start.state.memory.ByteEq nx.start.state.memory)
    hs hctx hst hmem
    (fun nx g' endK hg' hs' _ _ _ => by
      rw [hg] at hg'
      obtain ⟨rfl⟩ := Option.some.inj hg'
      exact spineSeg_of_noSStoreEntry hns hg hs' fun mid hm => by
        cases hm
        exact mem_byteEq_of_noMemWriteOnRetEntry hnw hg hs')
    (fun nx mid e he _ _ hm1 hstk hmctx hqk hs2 => by
      obtain ⟨hflen, hrets⟩ := entryShape_of_ok hsh he
      obtain ⟨S1, hS1len, hS1eq⟩ := hstk
      rw [hrets] at hS1len
      rcases S1 with _ | ⟨rv, _ | _⟩
      · cases hS1len
      · rw [List.singleton_append, hflen, hdrop] at hS1eq
        exact k mid rv hs2 hmctx hS1eq (Memory.byteEq_trans hqk hm1)
      · cases hS1len)

end Blanc.Lift.UniswapV4.PoolManager
