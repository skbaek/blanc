import Blanc.Lift.UniswapV4.PoolManager.DonateHookSite

/-! The before-donation ABI encoder leaves the leading four bytes of its packet intact. -/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift

private theorem donate_tail_before {nd : Frame.Run.Node} {endN : Option Frame.Run.Node}
    {P : Frame.Run.Node → Prop} {ctx : CallContext} {mem : Memory}
    {a₀ a₁ hlen hoff ret : U256} {rest : List U256}
    (hs : SFunc.RunSpine cert nd t_3637_c194 endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = a₀ :: a₁ :: Nat.toU256 0x164 :: Nat.toU256 0x120 ::
      hlen :: hoff :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq mem) (hLen : hlen.toNat < 2 ^ 64) :
    SpineSeg P (fun nx => ∃ p : U256, nx.start.state.stack = p :: rest ∧
      0x284 ≤ p.toNat ∧ p.toNat ≤ 0x284 + hlen.toNat + 0x40 ∧
      nx.start.state.memory.AgreeOn 0x160 0x164 mem) nd endN := by
  dsimp only [t_3637_c194] at hs
  step_cps_all
  norm_stack hst
  apply cps_jump hs hc hst hm
  intro nx g hg hs hc hst hm
  rw [show cert.prog[44]? = some t_306c_c44 from rfl] at hg
  obtain ⟨rfl⟩ := Option.some.inj hg
  have hsz : hlen.toNat < 2 ^ 100 := by omega
  obtain ⟨hkeep, hk⟩ := c44_spec (P := P) hs hc hst hm (by decide) (by decide) hsz
  refine ⟨hkeep, fun nx hnx => ?_⟩
  obtain ⟨p, hst, hlo, hhi, hEq⟩ := hk nx hnx
  refine ⟨p, hst, hlo, hhi, fun j hj₁ hj₂ => ?_⟩
  rw [hEq j (by omega) (by omega)]
  repeat rw [Memory.byteAt_write_of_lt (Nat.lt_of_lt_of_le hj₂ (by decide))]

/-- The before-hook encoder writes from the first ABI argument onward. It keeps the four
selector bytes immediately before that argument. -/
theorem donate_before_arguments {nd : Frame.Run.Node} {endN : Option Frame.Run.Node}
    {P : Frame.Run.Node → Prop} {ctx : CallContext} {mem : Memory}
    {caller key a₀ a₁ hlen hoff ret : U256} {rest : List U256}
    (hs : SFunc.RunSpine cert nd t_35bc_c137 endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = Nat.toU256 0x164 :: caller :: key :: a₀ :: a₁ ::
      hoff :: hlen :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq mem) (hLen : hlen.toNat < 2 ^ 64) :
    SpineSeg P (fun nx => ∃ p : U256, nx.start.state.stack = p :: rest ∧
      0x284 ≤ p.toNat ∧ p.toNat ≤ 0x284 + hlen.toNat + 0x40 ∧
      nx.start.state.memory.AgreeOn 0x160 0x164 mem) nd endN := by
  dsimp only [t_35bc_c137] at hs
  step_cps_all
  norm_stack hst
  refine cps_callNext hs hc hst hm
    (fun nd g mid hg hs hc hst hm => by
      rw [show cert.prog[194]? = some t_3637_c194 from rfl] at hg
      obtain ⟨rfl⟩ := Option.some.inj hg
      exact donate_tail_before hs hc hst hm hLen) ?_
  intro nx mid e _ _ _ _ _ hc hp hs
  obtain ⟨p, hst, hlo, hhi, hm'⟩ := hp
  have hm : mid.start.state.memory.ByteEq mid.start.state.memory := Memory.byteEq_refl _
  dsimp only [t_364f_c137] at hs
  step_cps_all
  norm_stack hst
  apply cps_ret hs hst hm
  intro nx _ _ hst hm
  refine ⟨p, hst, hlo, hhi, fun j hlo hhi => ?_⟩
  rw [hm j, hm' j hlo hhi]
  repeat rw [Memory.byteAt_write_of_lt (Nat.lt_of_lt_of_le hhi (by decide))]

/-- Finalize the packet size and allocation without changing the before-hook selector. -/
theorem donate_before_header {nd : Frame.Run.Node} {ctx : CallContext}
    {O : NodeOb} {H : List Bytes} {mem : Memory} {p target ret : U256} {rest : List U256}
    (hs : SFunc.RunSpine cert nd t_1f36_c213 none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = p :: Nat.toU256 0x140 :: Bytes.toU256 [0x12, 0xaa] ::
      target :: Nat.toU256 0x140 :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq mem)
    (hp : 0x284 ≤ p.toNat)
    (k : ∀ nx M, SFunc.RunSpine cert nx (.callNext 139 t_2994_c213) none →
      nx.start.context = ctx → nx.start.state.memory.ByteEq M →
      nx.start.state.stack = Bytes.toU256 [0x3f, 0x25] :: target :: Nat.toU256 0x140 :: ret :: rest →
      4 ≤ (M.wordAt 0x140).toNat →
      (M.read 0x160 4).1 = (mem.read 0x160 4).1 →
      SpineSegH O (fun _ _ => False) H nx none) :
    SpineSegH O (fun _ _ => False) H nd none := by
  let diff := p - Nat.toU256 0x140
  let size := diff + Bytes.toU256 [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
    0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
    0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xe0]
  let M' := mem.write 0x140 size.toBytes
  have hsize : 4 ≤ size.toNat := by
    have hdiff : diff.toNat = p.toNat - 0x140 := by
      unfold diff
      rw [U256.toNat_sub_eq_of_le _ _ (U256.le_iff_toNat_le_toNat.mpr (by
        rw [show (Nat.toU256 0x140).toNat = 0x140 by decide]; omega))]
      rfl
    have hpmax := U256.toNat_lt p
    unfold size
    rw [Blanc.Lift.WordBits.toNat_add_lt, hdiff]
    have he : (Bytes.toU256 [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
      0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
      0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xe0]).toNat = 2 ^ 256 - 32 := by decide
    rw [he]
    omega
  dsimp only [t_1f36_c213] at hs
  step_h_all
  refine cpsH_callNext entriesQuietH_ok (by decide +kernel) hs hc hst hm
    (fun nx g mid hg hs hc hst hm => by
      rw [show cert.prog[138]? = some t_2e2e_c138 from rfl] at hg
      obtain ⟨rfl⟩ := Option.some.inj hg
      exact (c138_spec (P := fun _ => True) hs hc hst hm).2 _ rfl) ?_
  intro nx mid e _ _ _ _ _ hc hq hs
  obtain ⟨hst, hm, _, _⟩ := hq
  dsimp only [t_12aa_c213] at hs
  step_h_all
  refine k _ _ hs hc hm hst ?_ ?_
  · rw [Memory.wordAt_write_disjoint _ _ 0x40 _ (.inl (by rw [U256.length_toBytes]; decide))]
    change 4 ≤ (M'.wordAt 0x140).toNat
    rw [show M'.wordAt 0x140 = size from Memory.wordAt_write_self _ _ _]
    exact hsize
  · rw [Memory.read_eq_of_agreeOn (Memory.agreeOn_write_of_lt _ _ _ 0x40 _
      (by rw [U256.length_toBytes]; decide))]
    exact Memory.read_eq_of_agreeOn (Memory.agreeOn_write_of_lt _ _ _ 0x140 _
      (by rw [U256.length_toBytes]))

/-- On the before-hook arm, the deployed encoder and allocator deliver the exact selector at the
inner hook call, with a packet long enough to contain it. -/
theorem donate_before_packet {nd : Frame.Run.Node} {ctx : CallContext}
    {O : NodeOb} {H : List Bytes} {mem : Memory}
    {target hptr key off a₁ a₀ len base pid sel : U256} {rest : List U256}
    (hs : SFunc.RunSpine cert nd t_2951_c213 none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = target :: hptr :: key :: off :: a₁ :: a₀ :: len :: base :: pid ::
      sel :: rest)
    (hm : nd.start.state.memory.ByteEq mem) (hfp : mem.wordAt 0x40 = Nat.toU256 0x140)
    (hLen : len.toNat < 2 ^ 64)
    (k : ∀ nx M, SFunc.RunSpine cert nx (.callNext 139 t_2994_c213) none →
      nx.start.context = ctx → nx.start.state.memory.ByteEq M →
      nx.start.state.stack = Bytes.toU256 [0x3f, 0x25] :: target :: Nat.toU256 0x140 ::
        Bytes.toU256 [0x29, 0x94] :: hptr :: key :: off :: a₁ :: a₀ :: len :: base :: pid :: sel ::
        rest →
      4 ≤ (M.wordAt 0x140).toNat → (M.read 0x160 4).1 = [0xb6, 0xa8, 0xb0, 0xfa] →
      SpineSegH O (fun _ _ => False) H nx none) :
    SpineSegH O (fun _ _ => False) H nd none := by
  dsimp only [t_2951_c213] at hs
  step_h_all
  norm_stack hst
  rw [show (Bytes.toU256 [0x40]).toNat = 0x40 by decide, hfp] at hst hm
  have hOff : (Nat.toU256 0x140 + Bytes.toU256 [0x20]).toNat = 0x160 := by decide
  rw [hOff] at hm
  have hArgs : Nat.toU256 0x140 + Bytes.toU256 [0x24] = Nat.toU256 0x164 := by decide
  rw [hArgs] at hst
  refine cpsH_callNext entriesQuietH_ok (by decide +kernel) hs hc hst hm
    (fun nx g mid hg hs hc hst hm => by
      rw [show cert.prog[137]? = some t_35bc_c137 from rfl] at hg
      obtain ⟨rfl⟩ := Option.some.inj hg
      exact (donate_before_arguments (P := fun _ => True) hs hc hst hm hLen).2 _ rfl) ?_
  intro nx mid e _ _ _ _ _ hc hq hs
  obtain ⟨p, hst, hlo, hhi, hmem⟩ := hq
  have hm := Memory.byteEq_refl mid.start.state.memory
  refine donate_before_header hs hc hst hm hlo (fun nx M hs hc hm hst hsiz hread => ?_)
  refine k nx M hs hc hm hst hsiz ?_
  rw [hread, Memory.read_eq_of_agreeOn hmem]
  let b := (Bytes.toU256 ([0xb6, 0xa8, 0xb0, 0xfa] ++ List.replicate 28 0)).toBytes
  change ((mem.write 0x160 b).read 0x160 4).1 = _
  have hread := Memory.read_write_exact mem 0x160 b
  have hlen : b.length = 4 + 28 := U256.length_toBytes _
  rw [hlen, Memory.read_append] at hread
  have hfirst := congrArg (List.take 4) hread
  have h4 := Memory.read_length (mem.write 0x160 b) 0x160 4
  rw [List.take_append_of_le_length (Nat.le_of_eq h4.symm),
    List.take_of_length_le (Nat.le_of_eq h4)] at hfirst
  exact hfirst.trans (by decide)

end Blanc.Lift.UniswapV4.PoolManager
