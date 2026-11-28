import Blanc.Lift.UniswapV4.PoolManager.DonateBodyGrowth
import Blanc.Lift.UniswapV4.PoolManager.DonateSpine
import Blanc.Uniswap.V4.Proof.Interface

/-! Read the deployed donation body's two storage writes through the frozen pool view. -/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.V4 Blanc.Lift.UniswapV4.PoolManager

private theorem donation_tick_pre_ne {S : List Bytes} {key : V4.PoolKey}
    (hA : PreApart S) (hp : poolPre key ∈ S) (t : Int) :
    tickPre key t ≠ poolPre key := by
  intro he
  unfold tickPre poolPre mapPre at he
  have hw := (List.append_inj he (by simp only [intWord, wordOf, U256.length_toBytes])).2
  have hn := congrArg (fun b : Bytes => (Bytes.toU256 b).toNat) hw
  unfold wordOf at hn
  rw [U256.toU256_toBytes, U256.toU256_toBytes, U256.toNat_toU256_of_lt
    (Nat.mod_lt _ (by decide)), show (Nat.toU256 6).toNat = 6 by decide] at hn
  have hbase : poolBase key < 2 ^ 256 := Nat.mod_lt _ (by decide)
  have hbad : poolBase key = 2 := by omega
  exact hA.2 _ hp 0 (mem_slotOffsets_of_lt (by decide)) 2 (by decide) hbad

private theorem donation_base_offset_toNat (key : V4.PoolKey) {i : Nat} (hi : i < 2 ^ 256) :
    (liftBase key + Nat.toU256 i).toNat = hashSlot (poolPre key) i := by
  rw [← poolBase_add _ hi]
  unfold poolBase hashSlot
  rw [Nat.add_zero, Nat.mod_add_mod]

private theorem donation_tick_slot_ne {S : List Bytes} {key : V4.PoolKey} {t : Int}
    (hA : PreApart S) (hp : poolPre key ∈ S) (ht : tickPre key t ∈ S)
    {j i : Nat} (hj : j < 3) (hi : i < 3) :
    Nat.toU256 (hashSlot (tickPre key t) j) ≠ liftBase key + Nat.toU256 i := by
  intro he
  have hn := congrArg U256.toNat he
  have hb : hashSlot (tickPre key t) j < 2 ^ 256 := Nat.mod_lt _ (by decide)
  rw [U256.toNat_toU256_of_lt hb, donation_base_offset_toNat _ (by omega)] at hn
  exact donation_tick_pre_ne hA hp t (hA.1 _ ht _ hp _
    (mem_slotOffsets_of_lt (by omega)) _ (mem_slotOffsets_of_lt (by omega)) hn).1

private theorem donation_base_ne_offset (base : U256) {i : Nat} (h : 0 < i) (hi : i < 3) :
    base ≠ base + Nat.toU256 i := by
  intro he
  have hn := congrArg U256.toNat he
  rw [toNat_add_toU256 _ (by omega)] at hn
  have hb := U256.toNat_lt base
  omega

/-- Exact body readback gives the credit, wrapped growth, stored tick, and all the observed
tick records of the calldata pool. -/
theorem donation_growth_readback {S : List Bytes} {key : V4.PoolKey} {before after : World}
    {a₀ a₁ : U256} (hA : PreApart S) (hp : poolPre key ∈ S)
    (h₀ : a₀.toNat < 2 ^ 127) (h₁ : a₁.toNat < 2 ^ 127)
    (hL : ((sget before manager (liftBase key + 3)).and mask128W) ≠ 0)
    (h : DonationGrowth manager (liftBase key) a₀ a₁
      ((sget before manager (liftBase key + 3)).and mask128W) before after)
    (i : Fin 2) :
    ∃ cr, Blanc.CL.donateCredit (poolView before key) a₀.toNat a₁.toNat i = some cr ∧
      (poolView after key).feeGrowthGlobal i =
        ((poolView before key).feeGrowthGlobal i + cr.growth) % 2 ^ 256 ∧
      (poolView after key).tick = (poolView before key).tick ∧
      ∀ t, tickPre key t ∈ S → (poolView after key).ticks t = (poolView before key).ticks t := by
  let L := (sget before manager (liftBase key + 3)).and mask128W
  have hv : (poolView before key).liquidity = L.toNat := liquidity_eq _ _
  have htick : (poolView after key).tick = (poolView before key).tick := by
    have h0 := h.other (liftBase key) (donation_base_ne_offset _ (i := 1) (by decide) (by decide))
      (donation_base_ne_offset _ (i := 2) (by decide) (by decide))
    change liftWord after (liftBase key) = liftWord before (liftBase key) at h0
    simp only [poolView]
    rw [tick_eq, tick_eq, h0]
  have hticks (t : Int) (ht : tickPre key t ∈ S) :
      (poolView after key).ticks t = (poolView before key).ticks t := by
    have hword (j : Nat) (hj : j < 3) :
        sload manager after (hashSlot (tickPre key t) j) = sload manager before (hashSlot (tickPre key t) j) :=
      congrArg U256.toNat (h.other _ (donation_tick_slot_ne hA hp ht hj (i := 1) (by decide))
        (donation_tick_slot_ne hA hp ht hj (i := 2) (by decide)))
    simp only [poolView]
    unfold tickInfo
    rw [hword 0 (by decide), hword 1 (by decide), hword 2 (by decide)]
  refine ⟨_, donate_credit_word hL hv h₀ h₁ i, ?_, htick, hticks⟩
  have hi : i = 0 ∨ i = 1 := by
    have h : i.val = 0 ∨ i.val = 1 := by have := i.isLt; omega
    exact h.elim (fun h => .inl (Fin.ext h)) (fun h => .inr (Fin.ext h))
  rcases hi with rfl | rfl
  · simp only [Blanc.CL.PoolView.feeGrowthGlobal, poolView, ite_true]
    rw [feeGrowthGlobal_eq after key 0, feeGrowthGlobal_eq before key 0]
    change (sget after manager (liftBase key + 1)).toNat =
      ((sget before manager (liftBase key + 1)).toNat + ((a₀ <<< 128) / L).toNat) % 2 ^ 256
    rw [h.first, Blanc.Lift.WordBits.toNat_add_lt]
  · have hn : (1 : Fin 2) ≠ 0 := by decide
    simp only [Blanc.CL.PoolView.feeGrowthGlobal, hn, ↓reduceIte, poolView]
    rw [feeGrowthGlobal_eq after key 1, feeGrowthGlobal_eq before key 1]
    change (sget after manager (liftBase key + 2)).toNat =
      ((sget before manager (liftBase key + 2)).toNat + ((a₁ <<< 128) / L).toNat) % 2 ^ 256
    rw [h.second, Blanc.Lift.WordBits.toNat_add_lt]

private theorem preApart_sub {P' P : List Bytes} (hsub : ∀ x ∈ P', x ∈ P) (hA : PreApart P) :
    PreApart P' :=
  ⟨fun x hx y hy i hi j hj heq => hA.1 x (hsub _ hx) y (hsub _ hy) i hi j hj heq,
    fun x hx i hi n hn => hA.2 x (hsub _ hx) i hi n hn⟩

private theorem poolView_eq_of_state {w₁ w₂ : World} (hs : w₁.state = w₂.state) (key : PoolKey) :
    poolView w₁ key = poolView w₂ key := by
  unfold poolView sqrtPrice tick protocolFee lpFee liquidity feeGrowthGlobal bitmapWord tickInfo
    slot0 sload
  rw [hs]

private theorem segEndN_unique {n m₁ m₂ : Frame.Run.Node}
    (h1 : SegEndN n m₁) (h2 : SegEndN n m₂) : m₁ = m₂ := by
  obtain ⟨i₁, hi₁, hd₁⟩ := List.getElem_of_mem h1.1
  obtain ⟨i₂, hi₂, hd₂⟩ := List.getElem_of_mem h2.1
  have hl1 := Blanc.Chain.spine_drop_length n.run (by rw [List.getElem?_eq_getElem hi₁, hd₁])
  have hl2 := Blanc.Chain.spine_drop_length n.run (by rw [List.getElem?_eq_getElem hi₂, hd₂])
  have hd_eq1 := Blanc.Chain.spine_drop n.run i₁ m₁ (by rw [List.getElem?_eq_getElem hi₁, hd₁])
  have hd_eq2 := Blanc.Chain.spine_drop n.run i₂ m₂ (by rw [List.getElem?_eq_getElem hi₂, hd₂])
  by_cases hlt : i₁ < i₂
  · exfalso
    have hmem : m₂ ∈ Frame.Run.spine m₁.run := by
      rw [hd_eq1]
      refine List.mem_iff_getElem.mpr ⟨i₂ - i₁, ?_, ?_⟩
      · simp only [List.length_drop]; omega
      · simp only [List.getElem_drop, Nat.add_sub_cancel' (Nat.le_of_lt hlt)]
        exact hd₂
    have hne : m₁ ≠ m₂ := by
      intro heq
      have := congrArg (fun x : Frame.Run.Node => (Frame.Run.spine x.run).length) heq
      omega
    rcases h2.2.2.2 m₁ h1.1 hmem hne with hfalse | ⟨rfl, hdone⟩
    · rw [h1.2.1] at hfalse; cases hfalse
    · rw [h1.2.2.1 rfl] at hdone; cases hdone
  · by_cases hgt : i₂ < i₁
    · exfalso
      have hmem : m₁ ∈ Frame.Run.spine m₂.run := by
        rw [hd_eq2]
        refine List.mem_iff_getElem.mpr ⟨i₁ - i₂, ?_, ?_⟩
        · simp only [List.length_drop]; omega
        · simp only [List.getElem_drop, Nat.add_sub_cancel' (Nat.le_of_lt hgt)]
          exact hd₁
      have hne : m₂ ≠ m₁ := by
        intro heq
        have := congrArg (fun x : Frame.Run.Node => (Frame.Run.spine x.run).length) heq
        omega
      rcases h1.2.2.2 m₂ h2.1 hmem hne with hfalse | ⟨rfl, hdone⟩
      · rw [h2.2.1] at hfalse; cases hfalse
      · rw [h2.2.2.1 rfl] at hdone; cases hdone
    · have hi : i₁ = i₂ := by omega
      subst hi
      exact hd₁.symm.trans hd₂

private theorem mem_spine_of_parentNext {a b : Frame.Run.Node} (h : a.parentNext = some b) :
    ∀ x ∈ Frame.Run.spine b.run, x ∈ Frame.Run.spine a.run := by
  intro x hx
  rcases a with ⟨r, out, run⟩
  cases run <;>
    simp only [Frame.Run.Node.parentNext, Frame.Run.spine] at h ⊢
  all_goals first | contradiction | (obtain ⟨rfl⟩ := Option.some.inj h; rw [List.mem_cons]; exact Or.inr hx)

private theorem spine_mem_self (a : Frame.Run.Node) : a ∈ Frame.Run.spine a.run := by
  rcases a with ⟨r, out, run⟩
  cases run <;> simp only [Frame.Run.spine, List.mem_cons, true_or]

private theorem segPreN_sub_of_mem {a b m : Frame.Run.Node}
    (hb : b ∈ Frame.Run.spine a.run) (hm : m ∈ Frame.Run.spine b.run) {x : Bytes}
    (hx : x ∈ segPreN b m) : x ∈ segPreN a m := by
  obtain ⟨k, hk, hkd⟩ := List.getElem_of_mem hb
  have hdrop := Blanc.Chain.spine_drop a.run k b (by rw [List.getElem?_eq_getElem hk, hkd])
  have hlen_b := Blanc.Chain.spine_drop_length a.run (by rw [List.getElem?_eq_getElem hk, hkd])
  obtain ⟨j, hj, hjd⟩ := List.getElem_of_mem hm
  have hlen_m := Blanc.Chain.spine_drop_length b.run (by rw [List.getElem?_eq_getElem hj, hjd])
  have hm_pos : 0 < (Frame.Run.spine m.run).length := by
    rcases m with ⟨r, out, run⟩
    cases run <;> simp only [Frame.Run.spine, List.length_cons, Nat.zero_lt_succ]
  unfold segPreN segNodes at hx ⊢
  obtain ⟨w, hw, hpw⟩ := List.mem_filterMap.mp hx
  refine List.mem_filterMap.mpr ⟨w, ?_, hpw⟩
  have hsum : (Frame.Run.spine a.run).length - (Frame.Run.spine m.run).length + 1 =
      k + ((Frame.Run.spine b.run).length - (Frame.Run.spine m.run).length + 1) := by omega
  rw [hsum, List.take_add, List.mem_append, ← hdrop]
  exact Or.inr hw

private theorem segPreN_pref_of_mem {a b m : Frame.Run.Node}
    (hm : m ∈ Frame.Run.spine b.run) {x : Bytes} (hx : x ∈ segPreN a b) : x ∈ segPreN a m := by
  obtain ⟨j, hj, hjd⟩ := List.getElem_of_mem hm
  have hlen_m := Blanc.Chain.spine_drop_length b.run (by rw [List.getElem?_eq_getElem hj, hjd])
  unfold segPreN segNodes at hx ⊢
  obtain ⟨w, hw, hpw⟩ := List.mem_filterMap.mp hx
  refine List.mem_filterMap.mpr ⟨w, ?_, hpw⟩
  have hle : (Frame.Run.spine a.run).length - (Frame.Run.spine b.run).length + 1 ≤
      (Frame.Run.spine a.run).length - (Frame.Run.spine m.run).length + 1 := by omega
  have ht : ((Frame.Run.spine a.run).take ((Frame.Run.spine a.run).length - (Frame.Run.spine m.run).length + 1)).take
      ((Frame.Run.spine a.run).length - (Frame.Run.spine b.run).length + 1) =
      (Frame.Run.spine a.run).take ((Frame.Run.spine a.run).length - (Frame.Run.spine b.run).length + 1) := by
    rw [List.take_take, Nat.min_eq_left hle]
  exact List.mem_of_mem_take (ht.symm ▸ hw)

private theorem isDoneCall_false_of_noCF {n : Frame.Run.Node} (h : NoCF n) : IsDoneCall n = false := by
  simp only [NoCF, Bool.or_eq_false_iff] at h
  unfold IsDoneCall
  cases hh : n.head with
  | callDone =>
    have hc : IsCallNode n = true := by
      unfold IsCallNode Frame.Run.Head.spawned?; rw [hh]; rfl
    rw [h.1] at hc; cases hc
  | halt | next | callRan | callDoneEnd | callRanEnd => rfl

private theorem isDoneCall_of_call_not_ran {n nx : Frame.Run.Node}
    (hpn : n.parentNext = some nx) (hc : IsCallNode n = true) (hr : IsRanCall n = false) :
    IsDoneCall n = true := by
  rcases n with ⟨r, out, run⟩
  cases run <;>
    simp only [IsCallNode, IsRanCall, IsDoneCall, Frame.Run.Node.head, Frame.Run.Node.parentNext,
      Frame.Run.Head.spawned?, Option.isSome_none, Option.isSome_some,
      Bool.false_eq_true, Bool.true_eq_false] at hpn hc hr ⊢
  all_goals cases hpn

/-- **The deployed `donate` implementation satisfies `DonateRefines`.** -/
theorem donateRefines : DonateRefines := by
  intro F S prev n m u hF hfin _hstatic _hsz hsel hupdStart hmEnd hupd hApart _hFresh i
  obtain ⟨_, _, u', m_body, hupd', hno_u', hq_u', hbody, hbranch, _, _⟩ :=
    donate_updateNode_world_eq hF hfin hsel hF.noStateGas
  obtain ⟨rfl⟩ := Option.some.inj (hupd'.symm.trans hupd)
  obtain ⟨_, _, _, hnoCF_F, _, ⟨nx_F, hpn_F, _, _⟩, _⟩ :=
    donate_frame_segments hF hfin hsel hF.noStateGas
  obtain ⟨a₀Eq, a₁Eq, a₀Lt, a₁Lt, hL_ne, wGrowth, wAfter157, hgr, hwst, _, hafter⟩ := hbody
  have hrec : F.start.context.recipient = manager := beq_iff_eq.mp hF.runsAs
  rw [hrec] at hL_ne hgr
  have hm_eq : m = m_body := by
    rcases hbranch with ⟨hnone, _, _, _⟩ | ⟨cB, _, _, _, _, _, _, hbc, hcB, _, hpnB, _, _, _, _, _, _, _, _⟩
    · unfold IsUpdateStart at hupdStart
      rw [hnone] at hupdStart
      obtain ⟨_, hn_eq⟩ := hupdStart
      rw [hn_eq] at hmEnd
      unfold updateNode at hupd
      rw [hnone] at hupd
      have hq_F : QuietChain F m_body := .step hnoCF_F hupd hq_u'
      exact segEndN_unique hmEnd (hq_F.segEndN hafter.isCF
        (fun heq => by subst heq; exact isDoneCall_false_of_noCF hnoCF_F))
    · unfold IsUpdateStart at hupdStart
      rw [hbc] at hupdStart
      dsimp only at hupdStart
      cases hrc : IsRanCall cB with
      | true =>
        rw [ite_eq_left hrc] at hupdStart
        have hn_eq : n = u := Option.some.inj (hupdStart.2.symm.trans hpnB)
        rw [hn_eq] at hmEnd
        exact segEndN_unique hmEnd (hq_u'.segEndN hafter.isCF
          (fun heq => by subst heq; exact isDoneCall_false_of_noCF hno_u'))
      | false =>
        rw [ite_eq_right (by rw [hrc]; decide)] at hupdStart
        obtain ⟨_, hn_eq⟩ := hupdStart
        rw [hn_eq] at hmEnd
        exact segEndN_unique hmEnd
          (QuietChain.segEndN_done (isDoneCall_of_call_not_ran hpnB hcB hrc) hpnB hq_u' hafter.isCF)
  subst hm_eq
  have hpool_in_seg : poolPre (frameKey F) ∈ segPreN F m := by
    rcases hbranch with ⟨hnone, _, _, hpool_u⟩ | ⟨cB, _, _, _, _, _, _, hbc, _, _, hpnB, _, _, _, _, _, _, _, hpool_cB⟩
    · unfold updateNode at hupd
      rw [hnone] at hupd
      have hu_mem : u ∈ Frame.Run.spine F.run :=
        mem_spine_of_parentNext hupd u (spine_mem_self u)
      exact segPreN_sub_of_mem hu_mem hq_u'.mem hpool_u
    · have hF_cB : cB ∈ Frame.Run.spine F.run := by
        unfold beforeCall firstCallNode at hbc
        cases hf : (Frame.Run.spine F.run).find? IsCallNode with
        | none => rw [hf] at hbc; cases hbc
        | some c' =>
          rw [hf] at hbc
          dsimp only at hbc
          cases hs : nodeSpawn c' with
          | none => rw [hs] at hbc; cases hbc
          | some s' =>
            rw [hs] at hbc
            dsimp only at hbc
            split at hbc
            · obtain ⟨rfl⟩ := Option.some.inj hbc
              exact List.mem_of_find?_eq_some hf
            · cases hbc
      exact segPreN_pref_of_mem (mem_spine_of_parentNext hpnB m hq_u'.mem) hpool_cB
  have hpool_in : poolPre (frameKey F) ∈ S ++ segPreN F m := List.mem_append_right _ hpool_in_seg
  have hApart' : PreApart (S ++ segPreN F m) :=
    preApart_sub (fun _ hx => List.mem_append_left _ hx) hApart
  have hm_world : nodeWorldN m = wAfter157 := by
    rcases hafter.branch with ⟨_, _, hwm⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hwm, _⟩ <;>
      exact hwm
  have hm_view : poolView (nodeWorldN m) (frameKey F) = poolView wGrowth (frameKey F) := by
    rw [hm_world]
    exact poolView_eq_of_state hwst (frameKey F)
  obtain ⟨cr, hcr, hfg, htk, hticks⟩ :=
    donation_growth_readback hApart' hpool_in a₀Lt a₁Lt hL_ne hgr i
  rw [a₀Eq, a₁Eq] at hcr
  rw [← hm_view] at hfg htk hticks
  exact ⟨cr, hcr, hfg, htk, hticks⟩

end Blanc.V4.Proof
