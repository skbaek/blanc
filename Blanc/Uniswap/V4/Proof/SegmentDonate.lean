import Blanc.Lift.UniswapV4.PoolManager.DonateSpine
import Blanc.Uniswap.V4.Proof.DonateReadback
import Blanc.Uniswap.V4.Proof.SegmentQuietAccounting
import Blanc.Uniswap.V4.Proof.SegmentParseInput
import Blanc.Uniswap.V4.Proof.SolvencyDrop
import Blanc.Uniswap.V4.Proof.OwedEncoding
import Blanc.Chain.DoneCallFacts
import Blanc.Chain.SegmentBridgeEnd

/-!
# Segment accounting for `donate`

Proves `SegmentRulesAt F` for finished `PoolManager.donate` frames (`0x234266d7`).

The execution spine of a finished `donate` call splits into at most three segments:
1. Pre-`beforeDonate` (quiet): world preserved (`quiet_segment_effect`).
2. Body / update segment (`u` -> `m_body`, bridged across `cB.parentNext = some u` when
   `IsDoneCall cB = true` via `parentNext_done_keeps`, or across `F.parentNext = some u` when
   `beforeCall F selBeforeDonate = none`): updates `feeGrowthGlobal{0,1}X128` via `DonationGrowth`
   (refining `Blanc.CL.Model.donate` via `donate_wellFormed` and `donate_law`) and decrements
   the caller's two transient currency deltas (`0 - a₀`, `0 - a₁`) while keeping `Unlocked`,
   `syncedCurrency`, `syncedReserve`, exact `nonzeroDeltas` count, and the persistent and
   transient frames.
3. Post-`afterDonate` (quiet): world preserved (`quiet_segment_effect`).

Notice that `donate` checks `Unlocked` at entry (`t_275c_c213`) before invoking `beforeDonate`, and
never re-checks `Unlocked` after `beforeDonate` returns. Consequently, per-segment accounting on the
post-`beforeDonate` body segment requires `Unlocked (nodeWorldN u)` (provided by
`segmentRulesAt_donate_of_unlocked` or `segmentRulesAt_donate_of_callsKeepUnlocked`), which in the
full solvency proof follows from the system-wide lock-preservation invariant across `PoolManager`
calls.
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.UniswapV4.PoolManager Blanc.V4

/-! ## Spine & `SegStartDone` classification -/

private theorem noCF_not_call {w : Frame.Run.Node} (h : NoCF w) : IsCallNode w = false :=
  (Bool.or_eq_false_iff.mp h).1

private theorem noCF_not_finish {w : Frame.Run.Node} (h : NoCF w) : IsFinishNode w = false :=
  (Bool.or_eq_false_iff.mp h).2

private theorem noCF_not_ranCall {w : Frame.Run.Node} (h : NoCF w) : IsRanCall w = false := by
  unfold IsRanCall
  cases hh : w.head with
  | callRan =>
    have hc : IsCallNode w = true := by simp only [IsCallNode, hh]; rfl
    exact absurd hc (by rw [noCF_not_call h]; decide)
  | next | halt | callDone | callDoneEnd | callRanEnd => rfl

private theorem noCF_not_doneCall {w : Frame.Run.Node} (h : NoCF w) : IsDoneCall w = false := by
  unfold IsDoneCall
  cases hh : w.head with
  | callDone =>
    have hc : IsCallNode w = true := by simp only [IsCallNode, hh]; rfl
    exact absurd hc (by rw [noCF_not_call h]; decide)
  | next | halt | callRan | callDoneEnd | callRanEnd => rfl

private theorem callNode_not_finish {w : Frame.Run.Node} (hc : IsCallNode w = true) :
    IsFinishNode w = false := by
  unfold IsCallNode at hc
  unfold IsFinishNode
  cases hh : w.head
  · simp only [hh] at hc; cases hc
  · simp only [hh] at hc; cases hc
  · rfl
  · rfl
  · rfl
  · rfl

private theorem finishNode_not_call {w : Frame.Run.Node} (hf : IsFinishNode w = true) :
    IsCallNode w = false := by
  cases hc : IsCallNode w
  · rfl
  · exact absurd (callNode_not_finish hc) (by rw [hf]; decide)

private theorem callNode_hashedAt_none {w : Frame.Run.Node} (hc : IsCallNode w = true) :
    hashedAt? (bare w) = none := by
  obtain ⟨x, hx⟩ := isCallNode_getOp hc
  unfold hashedAt? bare Frame.Run.Node.start Frame.Running.getOp at *
  dsimp only at hx ⊢
  rw [hx]

private theorem segEndN_uniq {n m₁ m₂ : Frame.Run.Node}
    (h₁ : SegEndN n m₁) (h₂ : SegEndN n m₂) : m₁ = m₂ := by
  obtain ⟨j₁, hj₁⟩ := List.mem_iff_getElem?.mp h₁.1
  obtain ⟨j₂, hj₂⟩ := List.mem_iff_getElem?.mp h₂.1
  have hnot (m₁ m₂ : Frame.Run.Node) {j₁ j₂ : Nat}
      (hj₁ : (Frame.Run.spine n.run)[j₁]? = some m₁) (hj₂ : (Frame.Run.spine n.run)[j₂]? = some m₂)
      (a₁ : SegEndN n m₁) (a₂ : SegEndN n m₂) (hlt : j₁ < j₂) : False := by
    have hmem : m₂ ∈ Frame.Run.spine m₁.run := spine_mem_drop n.run hj₁ hj₂ (Nat.le_of_lt hlt)
    have hne : m₁ ≠ m₂ := fun he => by
      subst he
      exact Nat.ne_of_lt hlt (spine_index_unique n.run hj₁ hj₂)
    rcases a₂.2.2.2 m₁ a₁.1 hmem hne with hno | ⟨hm1_eq, hdone⟩
    · rw [a₁.2.1] at hno; cases hno
    · have hj₁' : (Frame.Run.spine n.run)[j₁]? = some n := hm1_eq ▸ hj₁
      have h0 : (Frame.Run.spine n.run)[0]? = some n := spine_zero n.run
      have hjeq := spine_index_unique n.run hj₁' h0
      subst hjeq
      have h0d := a₁.2.2.1 hm1_eq
      rw [h0d] at hdone; cases hdone
  rcases Nat.lt_trichotomy j₁ j₂ with hlt | heq | hgt
  · exact (hnot m₁ m₂ hj₁ hj₂ h₁ h₂ hlt).elim
  · subst heq; exact Option.some.inj (hj₁.symm.trans hj₂)
  · exact (hnot m₂ m₁ hj₂ hj₁ h₂ h₁ hgt).elim

private theorem quietChain_split {a b : Frame.Run.Node} (hq : QuietChain a b) :
    ∃ P, Frame.Run.spine a.run = P ++ Frame.Run.spine b.run ∧ ∀ x ∈ P, NoCF x := by
  induction hq with
  | here => exact ⟨[], rfl, fun _ h => absurd h List.not_mem_nil⟩
  | step hno hnext _ ih =>
    obtain ⟨P, hsp, hP⟩ := ih
    have hsp' := spine_of_parentNext_some hnext
    rw [hsp, ← List.cons_append] at hsp'
    exact ⟨_, hsp', fun w hw => (List.mem_cons.mp hw).elim (fun he => he ▸ hno) (hP w)⟩

private theorem quietChain_length_le {a b : Frame.Run.Node} (hq : QuietChain a b) :
    (Frame.Run.spine b.run).length ≤ (Frame.Run.spine a.run).length := by
  obtain ⟨P, hsp, _⟩ := quietChain_split hq
  rw [hsp, List.length_append]
  omega

private theorem quietChain_noCall_in {a b c : Frame.Run.Node} (hq : QuietChain a b)
    (hc : c ∈ Frame.Run.spine a.run) (hcall : IsCallNode c = true) :
    c ∈ Frame.Run.spine b.run := by
  obtain ⟨P, hsp, hP⟩ := quietChain_split hq
  rw [hsp, List.mem_append] at hc
  rcases hc with hmem | hmem
  · exact absurd hcall (by rw [noCF_not_call (hP c hmem)]; decide)
  · exact hmem

private theorem segPreN_quiet_step_eq {a b m : Frame.Run.Node}
    (hnext : a.parentNext = some b) (hnone : hashedAt? (bare a) = none)
    (hle : (Frame.Run.spine m.run).length ≤ (Frame.Run.spine b.run).length) :
    segPreN a m = segPreN b m := by
  unfold segPreN segNodes
  rw [spine_of_parentNext_some hnext, List.length_cons]
  have htake : ((a :: Frame.Run.spine b.run).take
      ((Frame.Run.spine b.run).length + 1 - (Frame.Run.spine m.run).length + 1)) =
      a :: (Frame.Run.spine b.run).take
        ((Frame.Run.spine b.run).length - (Frame.Run.spine m.run).length + 1) := by
    rw [show (Frame.Run.spine b.run).length + 1 - (Frame.Run.spine m.run).length + 1 =
      ((Frame.Run.spine b.run).length - (Frame.Run.spine m.run).length + 1) + 1 by omega]
    rfl
  rw [htake, List.filterMap_cons, hnone]

private theorem priorFrameHashes_segPreN_call {F c u : Frame.Run.Node} {S : List Bytes}
    (hmem : c ∈ Frame.Run.spine F.run) (hnext : c.parentNext = some u)
    (priorU : PriorFrameHashes F u S) :
    ∀ x ∈ segPreN F c, x ∈ S := by
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hmem
  have hdrop := spine_drop F.run j c hj
  have hlen : (Frame.Run.spine c.run).length = (Frame.Run.spine F.run).length - j := by
    rw [hdrop, List.length_drop]
  have hjlt : j < (Frame.Run.spine F.run).length := (List.getElem?_eq_some_iff.mp hj).1
  have hpos : 0 < (Frame.Run.spine c.run).length := by
    rw [spine_of_parentNext_some hnext, List.length_cons]; omega
  have hsp : Frame.Run.spine F.run = segNodes F c ++ Frame.Run.spine u.run := by
    unfold segNodes
    have hidx : (Frame.Run.spine F.run).length - (Frame.Run.spine c.run).length + 1 = j + 1 := by omega
    rw [hidx]
    have htake : Frame.Run.spine F.run = (Frame.Run.spine F.run).take j ++ Frame.Run.spine c.run := by
      rw [hdrop]; exact (List.take_append_drop j (Frame.Run.spine F.run)).symm
    have htake1 : (Frame.Run.spine F.run).take (j + 1) = (Frame.Run.spine F.run).take j ++ [c] := by
      rw [List.take_succ_eq_append_getElem hjlt]
      congr 2
      exact Option.some.inj ((List.getElem?_eq_getElem hjlt).symm.trans hj)
    rw [htake1, List.append_assoc, List.cons_append, List.nil_append, ← spine_of_parentNext_some hnext]
    exact htake
  exact priorU (segNodes F c) hsp

private theorem priorFrameHashes_segPreN_done {F c : Frame.Run.Node} {S : List Bytes}
    (hmem : c ∈ Frame.Run.spine F.run) (hcall : IsCallNode c = true)
    (priorC : PriorFrameHashes F c S) :
    ∀ x ∈ segPreN F c, x ∈ S := by
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hmem
  have hdrop := spine_drop F.run j c hj
  have hlen : (Frame.Run.spine c.run).length = (Frame.Run.spine F.run).length - j := by
    rw [hdrop, List.length_drop]
  have hjlt : j < (Frame.Run.spine F.run).length := (List.getElem?_eq_some_iff.mp hj).1
  have hpos : 0 < (Frame.Run.spine c.run).length := by rw [hlen]; omega
  have hsp : Frame.Run.spine F.run = (Frame.Run.spine F.run).take j ++ Frame.Run.spine c.run := by
    rw [hdrop]; exact (List.take_append_drop j (Frame.Run.spine F.run)).symm
  have hpre : segNodes F c = (Frame.Run.spine F.run).take j ++ [c] := by
    unfold segNodes
    have hidx : (Frame.Run.spine F.run).length - (Frame.Run.spine c.run).length + 1 = j + 1 := by omega
    rw [hidx]
    exact List.take_succ_eq_append_getElem hjlt |>.trans (by
      congr 2
      exact Option.some.inj ((List.getElem?_eq_getElem hjlt).symm.trans hj))
  intro x hx
  unfold segPreN at hx
  rw [hpre, List.filterMap_append, List.filterMap_cons, callNode_hashedAt_none hcall,
    List.filterMap_nil, List.append_nil] at hx
  exact priorC ((Frame.Run.spine F.run).take j) hsp x hx

private theorem isFinishNode_last {F w : Frame.Run.Node} {k : Nat}
    (hk : (Frame.Run.spine F.run)[k]? = some w) (hf : IsFinishNode w = true) :
    k + 1 = (Frame.Run.spine F.run).length := by
  have hlen1 : (Frame.Run.spine w.run).length = 1 := by
    rcases w with ⟨r, out, run⟩
    cases run with
    | halt => simp only [Frame.Run.spine, List.length_singleton]
    | _ => cases hf
  have hlt := (List.getElem?_eq_some_iff.mp hk).1
  have hlen := spine_drop_length F.run hk
  omega

private theorem firstCallNode_segEndN {F cB : Frame.Run.Node}
    (hf : firstCallNode F = some cB) (hnc : IsCallNode F = false) :
    SegEndN F cB := by
  unfold firstCallNode at hf
  have hmem : cB ∈ Frame.Run.spine F.run := List.mem_of_find?_eq_some hf
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hmem
  have hcall : IsCallNode cB = true := List.find?_some hf
  refine ⟨hmem, by simp only [hcall, Bool.true_or], ?_, ?_⟩
  · intro h0
    subst h0
    rw [hnc] at hcall; cases hcall
  · intro x hx hcx hne
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hx
    obtain ⟨j', hkj', hj'⟩ := mem_spine_drop F.run hk hcx
    have hj_eq : j' = j := spine_index_unique F.run hj' hj
    rw [hj_eq] at hkj'
    have hkj : k < j := by
      rcases Nat.lt_or_eq_of_le hkj' with hlt | heq
      · exact hlt
      · subst heq
        exact absurd (Option.some.inj (hk.symm.trans hj)) hne
    obtain ⟨_, as, bs, hsp_eq, has⟩ := List.find?_eq_some_iff_append.mp hf
    have has_len : as.length = j := by
      have hc : (Frame.Run.spine F.run)[as.length]? = some cB := by
        rw [hsp_eq, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]
      exact spine_index_unique F.run hc hj
    have hx_as : x ∈ as := by
      have hk' : k < as.length := by omega
      have hget : as[k] = x := by
        have h1 : (Frame.Run.spine F.run)[k]? = some as[k] := by
          rw [hsp_eq, List.getElem?_append_left hk', List.getElem?_eq_getElem hk']
        exact Option.some.inj (h1.symm.trans hk)
      rw [← hget]
      exact List.getElem_mem hk'
    have hnc_x : IsCallNode x = false := by
      have hb := has x hx_as
      cases h : IsCallNode x
      · rfl
      · rw [h] at hb; cases hb
    have hnf_x : IsFinishNode x = false := by
      cases hf_x : IsFinishNode x
      · rfl
      · have hlast := isFinishNode_last hk hf_x
        have hjlt := (List.getElem?_eq_some_iff.mp hj).1
        omega
    left
    rw [hnc_x, hnf_x]; rfl

private theorem quietChain_after_noCall {nx ret c : Frame.Run.Node}
    (hq : QuietChain nx ret) (hf : IsFinishNode ret = true)
    (hc : c ∈ Frame.Run.spine nx.run) (hcall : IsCallNode c = true) : False := by
  have hc' := quietChain_noCall_in hq hc hcall
  rcases ret with ⟨r, out, run⟩
  cases run with
  | halt =>
    rw [Frame.Run.spine, List.mem_singleton] at hc'
    subst hc'
    exact absurd (finishNode_not_call hf) (by rw [hcall]; decide)
  | _ => cases hf

private theorem callNode_of_ranCall {c : Frame.Run.Node} (h : IsRanCall c = true) :
    IsCallNode c = true := by
  unfold IsRanCall at h
  cases hh : c.head <;> simp only [hh] at h
  all_goals first | contradiction | (unfold IsCallNode Frame.Run.Head.spawned?; rw [hh]; rfl)

private theorem callNode_of_doneCall {c : Frame.Run.Node} (h : IsDoneCall c = true) :
    IsCallNode c = true := by
  unfold IsDoneCall at h
  cases hh : c.head <;> simp only [hh] at h
  all_goals first | contradiction | (unfold IsCallNode Frame.Run.Head.spawned?; rw [hh]; rfl)

private theorem firstCallNode_of_beforeCall {F cB : Frame.Run.Node} {sel : Nat}
    (hb : beforeCall F sel = some cB) :
    firstCallNode F = some cB ∧ cB ∈ Frame.Run.spine F.run := by
  unfold beforeCall at hb
  have hfc_eq : firstCallNode F = some cB := by
    cases hfc : firstCallNode F with
    | none => rw [hfc] at hb; cases hb
    | some c =>
      rw [hfc] at hb
      dsimp only at hb
      cases hsp : nodeSpawn c with
      | none => rw [hsp] at hb; cases hb
      | some s =>
        rw [hsp] at hb
        dsimp only at hb
        split at hb
        · cases hb; rfl
        · cases hb
  exact ⟨hfc_eq, by unfold firstCallNode at hfc_eq; exact List.mem_of_find?_eq_some hfc_eq⟩

private theorem spine_mem_of_parentNext {a u x : Frame.Run.Node}
    (hnext : a.parentNext = some u)
    (hx : x ∈ Frame.Run.spine a.run) (hne : x ≠ a) :
    x ∈ Frame.Run.spine u.run := by
  rw [spine_of_parentNext_some hnext, List.mem_cons] at hx
  exact hx.resolve_left hne

/-! ## Preimage and slot separation helpers -/

private theorem const_mem (s : String)
    (hs : s ∈ (["Unlocked", "NonzeroDeltaCount", "Currency", "ReservesOf"] : List String)) :
    asciiBytes s ∈ constantPres := List.mem_map_of_mem hs

private theorem offset_max_mem : 2 ^ 256 - 1 ∈ slotOffsets := by
  unfold slotOffsets
  exact List.mem_append_right _ (List.mem_singleton_self _)

private theorem poolKey_idPre_inj {k₁ k₂ : PoolKey} (h : k₁.idPre = k₂.idPre) : k₁ = k₂ := by
  rw [← (keyOfPre_holds k₁).2, ← (keyOfPre_holds k₂).2, h]

private theorem slot_ne_of_pre_ne {P : List Bytes} (apart : PreApart P)
    {p q : Bytes} (hp : p ∈ P) (hq : q ∈ P) {i j : Nat}
    (hi : i ∈ slotOffsets) (hj : j ∈ slotOffsets) (hne : p ≠ q ∨ i ≠ j) :
    hashSlot p i ≠ hashSlot q j := by
  intro heq
  obtain ⟨rfl, rfl⟩ := apart.1 p hp q hq i hi j hj heq
  exact hne.elim (fun h => h rfl) (fun h => h rfl)

private theorem delta_ne_const {T : List Bytes} (apart : PreApart (T ++ constantPres))
    {target cur : Address} (hmem : deltaPre target cur ∈ T)
    {s : String} (hs : s ∈ (["Unlocked", "NonzeroDeltaCount", "Currency", "ReservesOf"] : List String))
    {j : Nat} (hj : j ∈ slotOffsets) :
    hashSlot (deltaPre target cur) 0 ≠ hashSlot (asciiBytes s) j := by
  apply slot_ne_of_pre_ne apart (List.mem_append_left _ hmem) (List.mem_append_right _ (const_mem s hs))
    (mem_slotOffsets (by decide)) hj
  left
  intro hpre
  have h1 : (deltaPre target cur).length = 64 := by
    unfold deltaPre; rw [List.length_append, addrWord_length, addrWord_length]
  have h2 : (asciiBytes s).length < 64 := by
    rcases List.mem_cons.mp hs with rfl | hs
    · decide +kernel
    · rcases List.mem_cons.mp hs with rfl | hs
      · decide +kernel
      · rcases List.mem_cons.mp hs with rfl | hs
        · decide +kernel
        · rcases List.mem_singleton.mp hs with rfl
          decide +kernel
  have hlen := congrArg List.length hpre
  omega

private theorem mapPre_base_ne_six_of_hash {P : List Bytes} (apart : PreApart P)
    {x : Bytes} (hx : x ∈ P) (offset : Nat) (ho : offset ∈ slotOffsets)
    {k k0 : Bytes} (hk : k.length = 32) (hk0 : k0.length = 32) :
    mapPre k (hashSlot x offset) ≠ mapPre k0 6 := by
  intro heq
  have hb := mapPre_base_eq hk hk0 (hashSlot_lt x offset) (by decide) heq
  exact apart.2 x hx offset ho 6 (by decide) hb

private theorem mapPre_base_ne_six_of_plain {k k0 : Bytes} (hk : k.length = 32) (hk0 : k0.length = 32)
    {b : Nat} (hb : b < 6) :
    mapPre k b ≠ mapPre k0 6 := by
  intro heq
  have h := mapPre_base_eq hk hk0 (lt_trans hb (by decide)) (by decide) heq
  omega

private theorem poolPre_ne_of_ne {T : List Bytes} (apart : PreApart (T ++ constantPres))
    {key k' : PoolKey} (hkey : key.idPre ∈ T) (hk' : k'.idPre ∈ T) (hne : k' ≠ key) :
    poolPre k' ≠ poolPre key := by
  intro heq
  have hwa := congrArg (wordAt · 0) heq
  unfold poolPre mapPre wordOf PoolKey.id keccakN at hwa
  rw [wordAt_toBytes_append, wordAt_toBytes_append] at hwa
  rw [U256.toNat_toU256_of_lt (U256.toNat_lt k'.idPre.keccak),
    U256.toNat_toU256_of_lt (U256.toNat_lt key.idPre.keccak)] at hwa
  have hid : hashSlot k'.idPre 0 = hashSlot key.idPre 0 := by
    unfold hashSlot keccakN
    rw [Nat.add_zero, Nat.add_zero, hwa]
  have hpre := (apart.1 k'.idPre (List.mem_append_left _ hk') key.idPre (List.mem_append_left _ hkey)
    0 (mem_slotOffsets (by decide)) 0 (mem_slotOffsets (by decide)) hid).1
  exact hne (poolKey_idPre_inj hpre)

private theorem poolBase_add_eq (key : PoolKey) (j : Nat) :
    (poolBase key + j) % 2 ^ 256 = hashSlot (poolPre key) j := by
  rw [poolBase_add]

private theorem liftBase_add_eq (key : PoolKey) (j : Nat) (hj : j < 2 ^ 256) :
    (liftBase key + Nat.toU256 j).toNat = hashSlot (poolPre key) j := by
  rw [← Blanc.Lift.UniswapV4.PoolManager.poolBase_add key hj, poolBase_add]

theorem deltaSlotU256_eq (target cur : Address) :
    deltaSlotU256 target.toU256 cur.toU256 = Nat.toU256 (hashSlot (deltaPre target cur) 0) := by
  unfold deltaSlotU256 deltaPre hashSlot keccakN addrWord
  have hm160 : mask160 = Nat.toU256 (2 ^ 160 - 1) := by decide
  rw [hm160, Address.toU256_and_mask160, Address.toU256_and_mask160]
  apply U256.toNat_inj
  rw [U256.toNat_toU256_of_lt (Nat.mod_lt _ (by decide)), Nat.add_zero,
    Nat.mod_eq_of_lt (U256.toNat_lt _)]

theorem countSlotU256_eq : countSlotU256 = Nat.toU256 countSlot := by
  decide +kernel

private theorem countSlot_eq_hashSlot :
    countSlot = hashSlot (asciiBytes "NonzeroDeltaCount") (2 ^ 256 - 1) := by
  unfold countSlot stringSlot hashSlot
  rfl

private theorem sload_toNat_eq_sget (w : World) (a : Address) (x : U256) :
    sload a w x.toNat = (sget w a x).toNat := by
  unfold sload sget
  rw [toU256_toNat]

private theorem keccakN_eq_hashSlot_zero (pre : Bytes) : keccakN pre = hashSlot pre 0 := by
  unfold hashSlot keccakN
  rw [Nat.add_zero, Nat.mod_eq_of_lt (U256.toNat_lt _)]

/-! ## Persistent frame & `RelOn` across `DonationGrowth` -/

private theorem donationGrowth_persistent_other {W0 W1 : World} {key : PoolKey} {a₀ a₁ L : U256}
    (hg : DonationGrowth manager (liftBase key) a₀ a₁ L W0 W1)
    {k : Nat} (hk : k < 2 ^ 256)
    (hne1 : k ≠ hashSlot (poolPre key) 1) (hne2 : k ≠ hashSlot (poolPre key) 2) :
    sload manager W1 k = sload manager W0 k := by
  show (sget W1 manager (Nat.toU256 k)).toNat = (sget W0 manager (Nat.toU256 k)).toNat
  have h1 : Nat.toU256 k ≠ liftBase key + 1 := by
    intro h
    apply hne1
    have := congrArg U256.toNat h
    rw [U256.toNat_toU256_of_lt hk] at this
    rwa [show (1 : U256) = Nat.toU256 1 from rfl, liftBase_add_eq key 1 (by decide)] at this
  have h2 : Nat.toU256 k ≠ liftBase key + 2 := by
    intro h
    apply hne2
    have := congrArg U256.toNat h
    rw [U256.toNat_toU256_of_lt hk] at this
    rwa [show (2 : U256) = Nat.toU256 2 from rfl, liftBase_add_eq key 2 (by decide)] at this
  exact congrArg U256.toNat (hg.other (Nat.toU256 k) h1 h2)

private theorem donationGrowth_persistent_frame {T : List Bytes} {key : PoolKey}
    {a₀ a₁ L : U256} {W0 W1 : World}
    (hidPre : key.idPre ∈ T) (hpoolPre : poolPre key ∈ T)
    (hg : DonationGrowth manager (liftBase key) a₀ a₁ L W0 W1) :
    (∀ k < 2 ^ 256, ¬ StoreOrigin T k → sload manager W1 k = sload manager W0 k) ∧
      (∀ k < 2 ^ 256, ¬ Attributed (T ++ constantPres) k → sload manager W1 k = sload manager W0 k) := by
  have horig1 : StoreOrigin T (hashSlot (poolPre key) 1) :=
    Or.inr ⟨poolPre key, hpoolPre, 1, by decide, rfl, StorePreOrigin.pool key.idPre hidPre⟩
  have horig2 : StoreOrigin T (hashSlot (poolPre key) 2) :=
    Or.inr ⟨poolPre key, hpoolPre, 2, by decide, rfl, StorePreOrigin.pool key.idPre hidPre⟩
  have hattr1 : Attributed (T ++ constantPres) (hashSlot (poolPre key) 1) :=
    Or.inr ⟨poolPre key, List.mem_append_left _ hpoolPre, 1, mem_slotOffsets (by decide), rfl⟩
  have hattr2 : Attributed (T ++ constantPres) (hashSlot (poolPre key) 2) :=
    Or.inr ⟨poolPre key, List.mem_append_left _ hpoolPre, 2, mem_slotOffsets (by decide), rfl⟩
  refine ⟨fun k hk hn => ?_, fun k hk hn => ?_⟩
  · exact donationGrowth_persistent_other hg hk (fun he => hn (he ▸ horig1)) (fun he => hn (he ▸ horig2))
  · exact donationGrowth_persistent_other hg hk (fun he => hn (he ▸ hattr1)) (fun he => hn (he ▸ hattr2))

private theorem poolLanePre_ne_poolPre {T : List Bytes} (apart : PreApart (T ++ constantPres))
    {k' key : PoolKey} (hk' : poolPre k' ∈ T) (h_word : Bytes) (hlen : h_word.length = 32)
    (lane : Nat) (hlane : lane ∈ slotOffsets) :
    mapPre h_word (hashSlot (poolPre k') lane) ≠ poolPre key := by
  unfold poolPre
  exact mapPre_base_ne_six_of_hash apart (List.mem_append_left _ hk') lane hlane hlen (U256.length_toBytes _)

private theorem bitmapPre_ne_poolPre {T : List Bytes} (apart : PreApart (T ++ constantPres))
    {k' key : PoolKey} (hk' : poolPre k' ∈ T) (pos : Int) :
    bitmapPre k' pos ≠ poolPre key := by
  unfold bitmapPre
  rw [poolBase_add_eq]
  exact poolLanePre_ne_poolPre apart hk' (intWord pos) (U256.length_toBytes _) 5 (mem_slotOffsets (by decide))

private theorem tickPre_ne_poolPre {T : List Bytes} (apart : PreApart (T ++ constantPres))
    {k' key : PoolKey} (hk' : poolPre k' ∈ T) (t : Int) :
    tickPre k' t ≠ poolPre key := by
  unfold tickPre
  rw [poolBase_add_eq]
  exact poolLanePre_ne_poolPre apart hk' (intWord t) (U256.length_toBytes _) 4 (mem_slotOffsets (by decide))

private theorem positionPre_ne_poolPre {T : List Bytes} (apart : PreApart (T ++ constantPres))
    {pos : Pos} {key : PoolKey} (hk' : poolPre pos.key ∈ T) :
    positionPre pos ≠ poolPre key := by
  unfold positionPre
  rw [poolBase_add_eq]
  exact poolLanePre_ne_poolPre apart hk' (wordOf pos.key32) (U256.length_toBytes _) 6 (mem_slotOffsets (by decide))

private theorem viewOn_congr {S : List Bytes} {w1 w2 : World} {k : PoolKey}
    (hs0 : poolPre k ∈ S → slot0 w1 k = slot0 w2 k)
    (hfg0 : poolPre k ∈ S → feeGrowthGlobal w1 k 0 = feeGrowthGlobal w2 k 0)
    (hfg1 : poolPre k ∈ S → feeGrowthGlobal w1 k 1 = feeGrowthGlobal w2 k 1)
    (hliq : poolPre k ∈ S → liquidity w1 k = liquidity w2 k)
    (hbm : ∀ pos, bitmapPre k pos ∈ S → bitmapWord w1 k pos = bitmapWord w2 k pos)
    (htk : ∀ t, tickPre k t ∈ S → tickInfo w1 k t = tickInfo w2 k t) :
    viewOn S w1 k = viewOn S w2 k := by
  unfold viewOn
  have h1 : (if poolPre k ∈ S then sqrtPrice w1 k else 0) =
      if poolPre k ∈ S then sqrtPrice w2 k else 0 := by
    by_cases hp : poolPre k ∈ S
    · simp only [ite_eq_left hp, sqrtPrice, hs0 hp]
    · simp only [ite_eq_right hp]
  have h2 : (if poolPre k ∈ S then tick w1 k else 0) =
      if poolPre k ∈ S then tick w2 k else 0 := by
    by_cases hp : poolPre k ∈ S
    · simp only [ite_eq_left hp, tick, hs0 hp]
    · simp only [ite_eq_right hp]
  have h3 : (if poolPre k ∈ S then protocolFee w1 k else 0) =
      if poolPre k ∈ S then protocolFee w2 k else 0 := by
    by_cases hp : poolPre k ∈ S
    · simp only [ite_eq_left hp, protocolFee, hs0 hp]
    · simp only [ite_eq_right hp]
  have h4 : (if poolPre k ∈ S then lpFee w1 k else 0) =
      if poolPre k ∈ S then lpFee w2 k else 0 := by
    by_cases hp : poolPre k ∈ S
    · simp only [ite_eq_left hp, lpFee, hs0 hp]
    · simp only [ite_eq_right hp]
  have h5 : (if poolPre k ∈ S then liquidity w1 k else 0) =
      if poolPre k ∈ S then liquidity w2 k else 0 := by
    by_cases hp : poolPre k ∈ S
    · simp only [ite_eq_left hp, hliq hp]
    · simp only [ite_eq_right hp]
  have h6 : (if poolPre k ∈ S then feeGrowthGlobal w1 k 0 else 0) =
      if poolPre k ∈ S then feeGrowthGlobal w2 k 0 else 0 := by
    by_cases hp : poolPre k ∈ S
    · simp only [ite_eq_left hp, hfg0 hp]
    · simp only [ite_eq_right hp]
  have h7 : (if poolPre k ∈ S then feeGrowthGlobal w1 k 1 else 0) =
      if poolPre k ∈ S then feeGrowthGlobal w2 k 1 else 0 := by
    by_cases hp : poolPre k ∈ S
    · simp only [ite_eq_left hp, hfg1 hp]
    · simp only [ite_eq_right hp]
  have h8 : (fun pos => if bitmapPre k pos ∈ S then bitmapWord w1 k pos else 0) =
      (fun pos => if bitmapPre k pos ∈ S then bitmapWord w2 k pos else 0) := by
    funext pos
    by_cases hp : bitmapPre k pos ∈ S
    · simp only [ite_eq_left hp, hbm pos hp]
    · simp only [ite_eq_right hp]
  have h9 : (fun t => if tickPre k t ∈ S then tickInfo w1 k t else ⟨0, 0, 0, 0⟩) =
      (fun t => if tickPre k t ∈ S then tickInfo w2 k t else ⟨0, 0, 0, 0⟩) := by
    funext t
    by_cases hp : tickPre k t ∈ S
    · simp only [ite_eq_left hp, htk t hp]
    · simp only [ite_eq_right hp]
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9]

private theorem viewOn_donationGrowth_eq_other {T : List Bytes} (apart : PreApart (T ++ constantPres))
    {key k' : PoolKey} (hidPre : key.idPre ∈ T) (hpoolPre : poolPre key ∈ T)
    (hk'id : k'.idPre ∈ T) (hk'pool : poolPre k' ∈ T) (hne : k' ≠ key)
    {a₀ a₁ L : U256} {W0 W1 : World} (hg : DonationGrowth manager (liftBase key) a₀ a₁ L W0 W1) :
    viewOn T W1 k' = viewOn T W0 k' := by
  have hpoolNe : poolPre k' ≠ poolPre key := poolPre_ne_of_ne apart hidPre hk'id hne
  have hs_pool (j : Nat) (hj : j ∈ slotOffsets) :
      sload manager W1 (hashSlot (poolPre k') j) = sload manager W0 (hashSlot (poolPre k') j) :=
    donationGrowth_persistent_other hg (hashSlot_lt _ _)
      (slot_ne_of_pre_ne apart (List.mem_append_left _ hk'pool) (List.mem_append_left _ hpoolPre)
        hj (mem_slotOffsets (by decide)) (Or.inl hpoolNe))
      (slot_ne_of_pre_ne apart (List.mem_append_left _ hk'pool) (List.mem_append_left _ hpoolPre)
        hj (mem_slotOffsets (by decide)) (Or.inl hpoolNe))
  refine viewOn_congr (fun _ => ?_) (fun _ => ?_) (fun _ => ?_) (fun _ => ?_) ?_ ?_
  · unfold slot0 poolBase; exact hs_pool 0 (mem_slotOffsets (by decide))
  · unfold feeGrowthGlobal
    rw [Nat.add_assoc, show (1 : Nat) + (0 : Fin 2).val = 1 from rfl, poolBase_add_eq]
    exact hs_pool 1 (mem_slotOffsets (by decide))
  · unfold feeGrowthGlobal
    rw [Nat.add_assoc, show (1 : Nat) + (1 : Fin 2).val = 2 from rfl, poolBase_add_eq]
    exact hs_pool 2 (mem_slotOffsets (by decide))
  · unfold liquidity; rw [poolBase_add_eq, hs_pool 3 (mem_slotOffsets (by decide))]
  · intro pos hbmMem
    unfold bitmapWord
    have hnebm := bitmapPre_ne_poolPre apart (k' := k') (key := key) hk'pool pos
    exact donationGrowth_persistent_other hg (hashSlot_lt _ _)
      (slot_ne_of_pre_ne apart (List.mem_append_left _ hbmMem) (List.mem_append_left _ hpoolPre)
        (mem_slotOffsets (by decide)) (mem_slotOffsets (by decide)) (Or.inl hnebm))
      (slot_ne_of_pre_ne apart (List.mem_append_left _ hbmMem) (List.mem_append_left _ hpoolPre)
        (mem_slotOffsets (by decide)) (mem_slotOffsets (by decide)) (Or.inl hnebm))
  · intro t htkMem
    unfold tickInfo
    have hnetk := tickPre_ne_poolPre apart (k' := k') (key := key) hk'pool t
    have hs (j : Nat) (hj : j ∈ slotOffsets) :
        sload manager W1 (hashSlot (tickPre k' t) j) = sload manager W0 (hashSlot (tickPre k' t) j) :=
      donationGrowth_persistent_other hg (hashSlot_lt _ _)
        (slot_ne_of_pre_ne apart (List.mem_append_left _ htkMem) (List.mem_append_left _ hpoolPre)
          hj (mem_slotOffsets (by decide)) (Or.inl hnetk))
        (slot_ne_of_pre_ne apart (List.mem_append_left _ htkMem) (List.mem_append_left _ hpoolPre)
          hj (mem_slotOffsets (by decide)) (Or.inl hnetk))
    rw [hs 0 (mem_slotOffsets (by decide)), hs 1 (mem_slotOffsets (by decide)),
      hs 2 (mem_slotOffsets (by decide))]

private theorem poolStoreOn_donationGrowth_positions_eq {T : List Bytes}
    (apart : PreApart (T ++ constantPres))
    {key k' : PoolKey} (hpoolPre : poolPre key ∈ T) (hk'pool : poolPre k' ∈ T)
    {a₀ a₁ L : U256} {W0 W1 : World} (hg : DonationGrowth manager (liftBase key) a₀ a₁ L W0 W1) :
    (poolStoreOn T W1 k').positions = (poolStoreOn T W0 k').positions := by
  unfold poolStoreOn
  dsimp only
  funext pk
  by_cases hpMem : positionPre (posOf k' pk) ∈ T
  · simp only [ite_eq_left hpMem]
    have hnep : positionPre (posOf k' pk) ≠ poolPre key :=
      positionPre_ne_poolPre apart (pos := posOf k' pk) (key := key) hk'pool
    have hs (j : Nat) (hj : j ∈ slotOffsets) :
        sload manager W1 (hashSlot (positionPre (posOf k' pk)) j) =
          sload manager W0 (hashSlot (positionPre (posOf k' pk)) j) :=
      donationGrowth_persistent_other hg (hashSlot_lt _ _)
        (slot_ne_of_pre_ne apart (List.mem_append_left _ hpMem) (List.mem_append_left _ hpoolPre)
          hj (mem_slotOffsets (by decide)) (Or.inl hnep))
        (slot_ne_of_pre_ne apart (List.mem_append_left _ hpMem) (List.mem_append_left _ hpoolPre)
          hj (mem_slotOffsets (by decide)) (Or.inl hnep))
    unfold positionLiquidity positionLast
    rw [hs 0 (mem_slotOffsets (by decide)),
      show (1 : Nat) + (0 : Fin 2).val = 1 from rfl,
      show (1 : Nat) + (1 : Fin 2).val = 2 from rfl,
      hs 1 (mem_slotOffsets (by decide)), hs 2 (mem_slotOffsets (by decide))]
  · simp only [ite_eq_right hpMem]

private theorem viewOn_donationGrowth_eq_self {T : List Bytes} (apart : PreApart (T ++ constantPres))
    {key : PoolKey} (hpoolPre : poolPre key ∈ T)
    {a₀ a₁ L : U256} {W0 W1 : World} (hg : DonationGrowth manager (liftBase key) a₀ a₁ L W0 W1) :
    viewOn T W1 key =
      ⟨(viewOn T W0 key).sqrtPrice, (viewOn T W0 key).tick, (viewOn T W0 key).protocolFee,
        (viewOn T W0 key).lpFee, (viewOn T W0 key).liquidity, feeGrowthGlobal W1 key 0,
        feeGrowthGlobal W1 key 1, (viewOn T W0 key).tickSpacing, (viewOn T W0 key).bitmap,
        (viewOn T W0 key).ticks⟩ := by
  have hs_self (j : Nat) (hj : j ∈ slotOffsets) (hne1 : j ≠ 1) (hne2 : j ≠ 2) :
      sload manager W1 (hashSlot (poolPre key) j) = sload manager W0 (hashSlot (poolPre key) j) :=
    donationGrowth_persistent_other hg (hashSlot_lt _ _)
      (slot_ne_of_pre_ne apart (List.mem_append_left _ hpoolPre) (List.mem_append_left _ hpoolPre)
        hj (mem_slotOffsets (by decide)) (Or.inr hne1))
      (slot_ne_of_pre_ne apart (List.mem_append_left _ hpoolPre) (List.mem_append_left _ hpoolPre)
        hj (mem_slotOffsets (by decide)) (Or.inr hne2))
  have hs0 : slot0 W1 key = slot0 W0 key := by
    unfold slot0 poolBase; exact hs_self 0 (mem_slotOffsets (by decide)) (by decide) (by decide)
  have hliq : liquidity W1 key = liquidity W0 key := by
    unfold liquidity; rw [poolBase_add_eq, hs_self 3 (mem_slotOffsets (by decide)) (by decide) (by decide)]
  have hbm (pos : Int) (hbmMem : bitmapPre key pos ∈ T) : bitmapWord W1 key pos = bitmapWord W0 key pos := by
    unfold bitmapWord
    have hnebm := bitmapPre_ne_poolPre apart (k' := key) (key := key) hpoolPre pos
    exact donationGrowth_persistent_other hg (hashSlot_lt _ _)
      (slot_ne_of_pre_ne apart (List.mem_append_left _ hbmMem) (List.mem_append_left _ hpoolPre)
        (mem_slotOffsets (by decide)) (mem_slotOffsets (by decide)) (Or.inl hnebm))
      (slot_ne_of_pre_ne apart (List.mem_append_left _ hbmMem) (List.mem_append_left _ hpoolPre)
        (mem_slotOffsets (by decide)) (mem_slotOffsets (by decide)) (Or.inl hnebm))
  have htk (t : Int) (htkMem : tickPre key t ∈ T) : tickInfo W1 key t = tickInfo W0 key t := by
    unfold tickInfo
    have hnetk := tickPre_ne_poolPre apart (k' := key) (key := key) hpoolPre t
    have hs (j : Nat) (hj : j ∈ slotOffsets) :
        sload manager W1 (hashSlot (tickPre key t) j) = sload manager W0 (hashSlot (tickPre key t) j) :=
      donationGrowth_persistent_other hg (hashSlot_lt _ _)
        (slot_ne_of_pre_ne apart (List.mem_append_left _ htkMem) (List.mem_append_left _ hpoolPre)
          hj (mem_slotOffsets (by decide)) (Or.inl hnetk))
        (slot_ne_of_pre_ne apart (List.mem_append_left _ htkMem) (List.mem_append_left _ hpoolPre)
          hj (mem_slotOffsets (by decide)) (Or.inl hnetk))
    rw [hs 0 (mem_slotOffsets (by decide)), hs 1 (mem_slotOffsets (by decide)),
      hs 2 (mem_slotOffsets (by decide))]
  have hbm' : (fun pos => if bitmapPre key pos ∈ T then bitmapWord W1 key pos else 0) =
      (fun pos => if bitmapPre key pos ∈ T then bitmapWord W0 key pos else 0) := by
    funext pos; by_cases hp : bitmapPre key pos ∈ T
    · simp only [ite_eq_left hp, hbm pos hp]
    · simp only [ite_eq_right hp]
  have htk' : (fun t => if tickPre key t ∈ T then tickInfo W1 key t else ⟨0, 0, 0, 0⟩) =
      (fun t => if tickPre key t ∈ T then tickInfo W0 key t else ⟨0, 0, 0, 0⟩) := by
    funext t; by_cases hp : tickPre key t ∈ T
    · simp only [ite_eq_left hp, htk t hp]
    · simp only [ite_eq_right hp]
  unfold viewOn
  simp only [ite_eq_left hpoolPre]
  rw [Blanc.CL.PoolView.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, hliq, rfl, rfl, rfl, hbm', htk'⟩
  · unfold sqrtPrice; rw [hs0]
  · unfold tick; rw [hs0]
  · unfold protocolFee; rw [hs0]
  · unfold lpFee; rw [hs0]

private theorem feeGrowthGlobal_donationGrowth (key : PoolKey) (a₀ a₁ L : U256)
    (hL : L.toNat ≠ 0) (ha0 : a₀.toNat < 2 ^ 127) (ha1 : a₁.toNat < 2 ^ 127)
    {W0 W1 : World} (hg : DonationGrowth manager (liftBase key) a₀ a₁ L W0 W1) :
    feeGrowthGlobal W1 key 0 =
      (feeGrowthGlobal W0 key 0 + if 0 < a₀.toNat then Blanc.CL.growthCredit a₀.toNat L.toNat else 0) % 2 ^ 256 ∧
    feeGrowthGlobal W1 key 1 =
      (feeGrowthGlobal W0 key 1 + if 0 < a₁.toNat then Blanc.CL.growthCredit a₁.toNat L.toNat else 0) % 2 ^ 256 := by
  have hside (a : U256) (ha : a.toNat < 2 ^ 127) (i : Fin 2)
      (hfg : sget W1 manager (liftBase key + Nat.toU256 (1 + i.val)) =
        sget W0 manager (liftBase key + Nat.toU256 (1 + i.val)) + a <<< 128 / L) :
      feeGrowthGlobal W1 key i =
        (feeGrowthGlobal W0 key i + if 0 < a.toNat then Blanc.CL.growthCredit a.toNat L.toNat else 0) % 2 ^ 256 := by
    have hslot (w : World) :
        feeGrowthGlobal w key i = (sget w manager (liftBase key + Nat.toU256 (1 + i.val))).toNat := by
      unfold feeGrowthGlobal
      rw [Nat.add_assoc, poolBase_add_eq, ← liftBase_add_eq key (1 + i.val) (by omega),
        sload_toNat_eq_sget]
    rw [hslot W1, hslot W0, hfg, U256.toNat_add, Nat.lowBits_eq]
    have hL_u : L ≠ 0 := fun hz => hL (hz ▸ U256.toNat_zero)
    rw [donate_div_eq_floor ha hL_u]
    by_cases hpos : 0 < a.toNat
    · rw [ite_eq_left hpos, Blanc.CL.growthCredit_eq hL (lt_trans ha (by decide))]
    · have ha0 : a.toNat = 0 := by omega
      rw [ite_eq_right hpos, ha0, Nat.zero_mul, Nat.zero_div, Nat.add_zero]
  refine ⟨hside a₀ ha0 0 hg.first, hside a₁ ha1 1 ?_⟩
  simpa only [show Nat.toU256 (1 + (1 : Fin 2).val) = 2 from rfl] using hg.second

private theorem refines_donationGrowth {T : List Bytes} (apart : PreApart (T ++ constantPres))
    {key : PoolKey} (hpoolPre : poolPre key ∈ T)
    {W0 W1 : World} {a₀ a₁ L : U256} (hL_eq : L.toNat = liquidity W0 key) (hL_ne : L ≠ 0)
    (ha0 : a₀.toNat < 2 ^ 127) (ha1 : a₁.toNat < 2 ^ 127)
    (hg : DonationGrowth manager (liftBase key) a₀ a₁ L W0 W1)
    {s0 s' : Blanc.CL.Model.Pool Blanc.CL.Model.V4KeyW}
    (hRef0 : Blanc.CL.Model.Refines (poolStoreOn T W0 key) s0)
    (hgLiq : s0.liquidity = liquidity W0 key)
    (hs'_eq : s' = { s0 with
      global0 := if 0 < a₀.toNat then s0.global0 + Blanc.CL.growthCredit a₀.toNat s0.liquidity else s0.global0
      global1 := if 0 < a₁.toNat then s0.global1 + Blanc.CL.growthCredit a₁.toNat s0.liquidity else s0.global1 }) :
    Blanc.CL.Model.Refines (poolStoreOn T W1 key) s' := by
  have hv1 := viewOn_donationGrowth_eq_self apart hpoolPre hg
  have hp1 := poolStoreOn_donationGrowth_positions_eq apart (k' := key) hpoolPre hpoolPre hg
  have ⟨hfg0, hfg1⟩ := feeGrowthGlobal_donationGrowth key a₀ a₁ L
    (fun hz => hL_ne (U256.toNat_inj _ _ (hz.trans U256.toNat_zero.symm))) ha0 ha1 hg
  have hps_view : (poolStoreOn T W1 key).view = viewOn T W1 key := rfl
  have hps_pos : (poolStoreOn T W1 key).positions = (poolStoreOn T W0 key).positions := hp1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hps_view, hv1, hs'_eq]; exact hRef0.sqrtPrice
  · rw [hps_view, hv1, hs'_eq]; exact hRef0.tick
  · rw [hps_view, hv1, hs'_eq]; exact hRef0.protocolFee
  · rw [hps_view, hv1, hs'_eq]; exact hRef0.lpFee
  · rw [hps_view, hv1, hs'_eq]; exact hRef0.tickSpacing
  · rw [hps_view, hv1, hs'_eq]; exact hRef0.liquidity
  · intro i
    have hi_cases : i = 0 ∨ i = 1 := by omega
    rcases hi_cases with rfl | rfl
    · have h00 := hRef0.global 0
      have h0v : (poolStoreOn T W0 key).view.feeGrowthGlobal 0 = feeGrowthGlobal W0 key 0 := by
        unfold poolStoreOn viewOn; simp only [ite_eq_left hpoolPre]; rfl
      rw [h0v] at h00
      have hv1_0 : ((poolStoreOn T W1 key).view.feeGrowthGlobal 0 : Int) = feeGrowthGlobal W1 key 0 := by
        rw [hps_view, hv1]; rfl
      rw [hv1_0, hs'_eq, hfg0, hL_eq, ← hgLiq, Int.natCast_emod,
        show ((2 ^ 256 : Nat) : Int) = 2 ^ 256 by norm_num only]
      by_cases hpos : 0 < a₀.toNat
      · rw [ite_eq_left hpos, ite_eq_left hpos, Nat.cast_add, Int.add_emod, h00, Int.emod_emod, ← Int.add_emod]; rfl
      · rw [ite_eq_right hpos, ite_eq_right hpos, Nat.add_zero, h00, Int.emod_emod]; rfl
    · have h10 := hRef0.global 1
      have h1v : (poolStoreOn T W0 key).view.feeGrowthGlobal 1 = feeGrowthGlobal W0 key 1 := by
        unfold poolStoreOn viewOn; simp only [ite_eq_left hpoolPre]; rfl
      rw [h1v] at h10
      have hv1_1 : ((poolStoreOn T W1 key).view.feeGrowthGlobal 1 : Int) = feeGrowthGlobal W1 key 1 := by
        rw [hps_view, hv1]; rfl
      rw [hv1_1, hs'_eq, hfg1, hL_eq, ← hgLiq, Int.natCast_emod,
        show ((2 ^ 256 : Nat) : Int) = 2 ^ 256 by norm_num only]
      by_cases hpos : 0 < a₁.toNat
      · rw [ite_eq_left hpos, ite_eq_left hpos, Nat.cast_add, Int.add_emod, h10, Int.emod_emod, ← Int.add_emod]; rfl
      · rw [ite_eq_right hpos, ite_eq_right hpos, Nat.add_zero, h10, Int.emod_emod]; rfl
  · intro t ht; rw [hps_view, hv1, hs'_eq]; exact hRef0.gross t ht
  · intro t ht; rw [hps_view, hv1, hs'_eq]; exact hRef0.net t ht
  · intro t ht i; rw [hps_view, hv1, hs'_eq]; exact hRef0.outside t ht i
  · intro w hw; rw [hps_view, hv1, hs'_eq]; exact hRef0.bitmap w hw
  · intro k; rw [hps_pos, hs'_eq]; exact hRef0.posLiquidity k
  · intro k i; rw [hps_pos, hs'_eq]; exact hRef0.posLast k i

private theorem donationGrowth_claims_eq {T : List Bytes} (apart : PreApart (T ++ constantPres))
    {key : PoolKey} (hpoolPre : poolPre key ∈ T)
    {a₀ a₁ L : U256} {W0 W1 : World} (hg : DonationGrowth manager (liftBase key) a₀ a₁ L W0 W1)
    (c h : Address) (hseen : h ∈ claimHoldersOf T) :
    (if claimOuterPre h c ∈ T then (claimBalance W1 c h : ℚ) else 0) =
      if claimOuterPre h c ∈ T then (claimBalance W0 c h : ℚ) else 0 := by
  by_cases houter : claimOuterPre h c ∈ T
  · simp only [ite_eq_left houter]
    have hinner : claimInnerPre h ∈ T := mem_claimHoldersOf_iff.mp hseen
    have hne_pre : claimOuterPre h c ≠ poolPre key := by
      unfold claimOuterPre poolPre
      rw [keccakN_eq_hashSlot_zero]
      exact mapPre_base_ne_six_of_hash apart (List.mem_append_left _ hinner) 0 (mem_slotOffsets (by decide))
        (U256.length_toBytes _) (U256.length_toBytes _)
    unfold claimBalance
    rw [donationGrowth_persistent_other hg (hashSlot_lt _ _)
      (slot_ne_of_pre_ne apart (List.mem_append_left _ houter) (List.mem_append_left _ hpoolPre)
        (mem_slotOffsets (by decide)) (mem_slotOffsets (by decide)) (Or.inl hne_pre))
      (slot_ne_of_pre_ne apart (List.mem_append_left _ houter) (List.mem_append_left _ hpoolPre)
        (mem_slotOffsets (by decide)) (mem_slotOffsets (by decide)) (Or.inl hne_pre))]
  · simp only [ite_eq_right houter]

private theorem donationGrowth_fees_eq {T : List Bytes} (apart : PreApart (T ++ constantPres))
    {key : PoolKey} (hpoolPre : poolPre key ∈ T)
    {a₀ a₁ L : U256} {W0 W1 : World} (hg : DonationGrowth manager (liftBase key) a₀ a₁ L W0 W1)
    (c : Address) :
    (if feesPre c ∈ T then (protocolFeesAccrued W1 c : ℚ) else 0) =
      if feesPre c ∈ T then (protocolFeesAccrued W0 c : ℚ) else 0 := by
  by_cases hfees : feesPre c ∈ T
  · simp only [ite_eq_left hfees]
    have hne_pre : feesPre c ≠ poolPre key := by
      unfold feesPre poolPre
      exact mapPre_base_ne_six_of_plain (U256.length_toBytes _) (U256.length_toBytes _) (by decide)
    unfold protocolFeesAccrued
    rw [donationGrowth_persistent_other hg (hashSlot_lt _ _)
      (slot_ne_of_pre_ne apart (List.mem_append_left _ hfees) (List.mem_append_left _ hpoolPre)
        (mem_slotOffsets (by decide)) (mem_slotOffsets (by decide)) (Or.inl hne_pre))
      (slot_ne_of_pre_ne apart (List.mem_append_left _ hfees) (List.mem_append_left _ hpoolPre)
        (mem_slotOffsets (by decide)) (mem_slotOffsets (by decide)) (Or.inl hne_pre))]
  · simp only [ite_eq_right hfees]

private theorem donationGrowth_relOn_and_claims {T : List Bytes} (apart : PreApart (T ++ constantPres))
    {key : PoolKey} (hidPre : key.idPre ∈ T) (hpoolPre : poolPre key ∈ T)
    {W0 W1 : World} {a₀ a₁ L : U256} (hL : L = (sget W0 manager (liftBase key + 3)).and mask128W)
    (hL_ne : L ≠ 0) (ha0 : a₀.toNat < 2 ^ 127) (ha1 : a₁.toNat < 2 ^ 127)
    (hg : DonationGrowth manager (liftBase key) a₀ a₁ L W0 W1)
    {G0 : Ghost} (hrel0 : RelOn T W0 G0) :
    ∃ G1 : Ghost,
      RelOn T W1 G1 ∧
      (∀ c, (match key.side c with | some i => (G1 key).potential i | none => (0 : ℚ)) ≤
        (match key.side c with | some i => (G0 key).potential i | none => (0 : ℚ)) +
          (if key.currency0 = c then (a₀.toNat : ℚ) else 0) +
          (if key.currency1 = c then (a₁.toNat : ℚ) else 0)) ∧
      (∀ k', k' ≠ key → G1 k' = G0 k') ∧
      (∀ c h, h ∈ claimHoldersOf T →
        (if claimOuterPre h c ∈ T then (claimBalance W1 c h : ℚ) else 0) =
          if claimOuterPre h c ∈ T then (claimBalance W0 c h : ℚ) else 0) ∧
      (∀ c, (if feesPre c ∈ T then (protocolFeesAccrued W1 c : ℚ) else 0) =
        if feesPre c ∈ T then (protocolFeesAccrued W0 c : ℚ) else 0) := by
  have hmemKey : key ∈ poolKeysOf T := mem_poolKeysOf_iff.mpr ⟨hidPre, hpoolPre⟩
  have hotherRel (G1 : Ghost) (hG1 : ∀ k', k' ≠ key → G1 k' = G0 k') :
      ∀ k' ∈ poolKeysOf T, k' ≠ key →
        (Blanc.CL.Model.Inv (G1 k') ∧ Blanc.CL.Model.Refines (poolStoreOn T W1 k') (G1 k')) ∨
          ((viewOn T W1 k').sqrtPrice = 0 ∧ (∀ t, ((viewOn T W1 k').ticks t).liquidityGross = 0) ∧
            (∀ k, ((poolStoreOn T W1 k').positions k).liquidity = 0) ∧ ∀ i, (G1 k').potential i = 0) := by
    intro k' hk' hkeq
    have hk'ids := mem_poolKeysOf_iff.mp hk'
    have hv_eq := viewOn_donationGrowth_eq_other apart hidPre hpoolPre hk'ids.1 hk'ids.2 hkeq hg
    have hp_eq := poolStoreOn_donationGrowth_positions_eq apart (k' := k') hpoolPre hk'ids.2 hg
    have hps_eq : poolStoreOn T W1 k' = poolStoreOn T W0 k' := by
      unfold poolStoreOn
      rw [hv_eq]
      exact congrArg (Blanc.CL.Model.Store.mk _) hp_eq
    rw [hG1 k' hkeq, hps_eq, hv_eq]
    exact hrel0 k' hk'
  rcases hrel0 key hmemKey with ⟨hInv0, hRef0⟩ | ⟨hs0_zero, htg0, hpl0, hpot0⟩
  · have hL_eq : L.toNat = liquidity W0 key := by
      rw [hL]
      unfold liquidity
      rw [poolBase_add_eq]
      have h3 : (liftBase key + 3).toNat = hashSlot (poolPre key) 3 := by
        have h3u : (3 : U256) = Nat.toU256 3 := rfl
        rw [h3u, liftBase_add_eq key 3 (by decide)]
      rw [← h3, sload_toNat_eq_sget]
      have hmask : (mask128W : U256).toNat = 2 ^ 128 - 1 := by decide
      unfold bits
      rw [Nat.pow_zero, Nat.div_one, U256.toNat_and, hmask, Nat.and_two_pow_sub_one_eq_mod]
    have hviewL : (viewOn T W0 key).liquidity = liquidity W0 key := by
      unfold viewOn
      simp only [ite_eq_left hpoolPre]
    have hgLiq : (G0 key).liquidity = liquidity W0 key := by
      rw [← hRef0.liquidity]
      exact hviewL
    have hdon : ∃ s' ch, Blanc.CL.Model.donate (G0 key) a₀.toNat a₁.toNat = some (s', ch) ∧
        s' = { (G0 key) with
          global0 := if 0 < a₀.toNat then (G0 key).global0 + Blanc.CL.growthCredit a₀.toNat (G0 key).liquidity else (G0 key).global0
          global1 := if 0 < a₁.toNat then (G0 key).global1 + Blanc.CL.growthCredit a₁.toNat (G0 key).liquidity else (G0 key).global1 } ∧
        ch = ⟨a₀.toNat, a₁.toNat, 0, 0⟩ := by
      unfold Blanc.CL.Model.donate
      have hL_pos : liquidity W0 key ≠ 0 := by
        rw [← hL_eq]
        intro hz
        exact hL_ne (U256.toNat_inj _ _ (hz.trans U256.toNat_zero.symm))
      have hcond : ¬ ((G0 key).liquidity = 0 ∨ 2 ^ 127 ≤ a₀.toNat ∨ 2 ^ 127 ≤ a₁.toNat) := by
        rw [hgLiq]
        omega
      rw [ite_eq_right hcond]
      exact ⟨_, _, rfl, rfl, rfl⟩
    obtain ⟨s', ch, hdon_eq, hs'_eq, hch_eq⟩ := hdon
    have ⟨hwf', hfv'⟩ := Blanc.CL.Model.donate_wellFormed hInv0.1 hdon_eq
    have hInv' : Blanc.CL.Model.Inv s' := ⟨hwf', hfv' hInv0.2⟩
    have hlaw := Blanc.CL.Model.donate_law hInv0.1 hdon_eq
    have hRef' := refines_donationGrowth apart hpoolPre hL_eq hL_ne ha0 ha1 hg hRef0 hgLiq hs'_eq
    let G1 : Ghost := fun k => if k = key then s' else G0 k
    refine ⟨G1, ?_, ?_, fun k' hne => ite_eq_right hne,
      donationGrowth_claims_eq apart hpoolPre hg, donationGrowth_fees_eq apart hpoolPre hg⟩
    · intro k' hk'
      by_cases hkeq : k' = key
      · subst hkeq
        left
        simpa only [G1, ↓reduceIte] using ⟨hInv', hRef'⟩
      · exact hotherRel G1 (fun _ hne => ite_eq_right hne) k' hk' hkeq
    · intro c
      simp only [G1, ↓reduceIte]
      unfold PoolKey.side
      by_cases h0 : c = key.currency0
      · rw [ite_eq_left h0, ite_eq_left h0.symm]
        dsimp only
        have hl0 := hlaw 0
        rw [hch_eq] at hl0
        unfold Blanc.CL.Model.Charge.protocol Blanc.CL.Model.Charge.amount at hl0
        simp only [↓reduceIte, Int.cast_natCast] at hl0
        have hnonneg : (0 : ℚ) ≤ if key.currency1 = c then (a₁.toNat : ℚ) else 0 := by
          split <;> [exact Nat.cast_nonneg _; exact le_refl 0]
        linarith
      · by_cases h1 : c = key.currency1
        · rw [ite_eq_right h0, ite_eq_left h1, ite_eq_right (Ne.symm h0), ite_eq_left h1.symm]
          dsimp only
          have hl1 := hlaw 1
          rw [hch_eq] at hl1
          unfold Blanc.CL.Model.Charge.protocol Blanc.CL.Model.Charge.amount at hl1
          have h10 : (1 : Fin 2) ≠ 0 := by decide
          simp only [h10, ↓reduceIte, Int.cast_natCast] at hl1
          linarith
        · rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right (Ne.symm h0), ite_eq_right (Ne.symm h1)]
          dsimp only
          linarith
  · refine ⟨G0, ?_, ?_, fun _ _ => rfl,
      donationGrowth_claims_eq apart hpoolPre hg, donationGrowth_fees_eq apart hpoolPre hg⟩
    · intro k' hk'
      by_cases hkeq : k' = key
      · subst k'
        right
        have hv1 := viewOn_donationGrowth_eq_self apart hpoolPre hg
        have hp1 := poolStoreOn_donationGrowth_positions_eq apart (k' := key) hpoolPre hpoolPre hg
        refine ⟨?_, ?_, ?_, hpot0⟩
        · rw [hv1]; exact hs0_zero
        · intro t; rw [hv1]; exact htg0 t
        · intro k; rw [hp1]; exact hpl0 k
      · exact hotherRel G0 (fun _ _ => rfl) k' hk' hkeq
    · intro c
      have hle_side : (match key.side c with | some i => (G0 key).potential i | none => (0 : ℚ)) = 0 := by
        cases key.side c <;> [rfl; exact hpot0 _]
      rw [hle_side]
      have ha0_nn : (0 : ℚ) ≤ if key.currency0 = c then (a₀.toNat : ℚ) else 0 := by
        split <;> [exact Nat.cast_nonneg _; exact le_refl 0]
      have ha1_nn : (0 : ℚ) ≤ if key.currency1 = c then (a₁.toNat : ℚ) else 0 := by
        split <;> [exact Nat.cast_nonneg _; exact le_refl 0]
      linarith

/-! ## Single `DonateTStoreStep` accounting lemmas -/

private theorem donateTStoreStep_other {caller cur : Address} {amt : U256} {w w' : World}
    (hs : DonateTStoreStep manager (deltaSlotU256 caller.toU256 cur.toU256) amt w w')
    {k : Nat} (hk : k < 2 ^ 256)
    (hneD : k ≠ hashSlot (deltaPre caller cur) 0) (hneC : k ≠ countSlot) :
    tload manager w' k = tload manager w k := by
  show ((w'.transientStorage.getD manager Storage.empty).get (Nat.toU256 k)).toNat =
    ((w.transientStorage.getD manager Storage.empty).get (Nat.toU256 k)).toNat
  have hd : Nat.toU256 k ≠ deltaSlotU256 caller.toU256 cur.toU256 := by
    intro h
    apply hneD
    rw [deltaSlotU256_eq] at h
    have := congrArg U256.toNat h
    rwa [U256.toNat_toU256_of_lt hk, U256.toNat_toU256_of_lt (hashSlot_lt _ _)] at this
  have hc : Nat.toU256 k ≠ countSlotU256 := by
    intro h
    apply hneC
    rw [countSlotU256_eq] at h
    have := congrArg U256.toNat h
    rwa [U256.toNat_toU256_of_lt hk, U256.toNat_toU256_of_lt
      (by unfold countSlot stringSlot; exact Nat.mod_lt _ (by decide))] at this
  exact congrArg U256.toNat (hs.otherSlot (Nat.toU256 k) hd hc)

private theorem u256_add_sub_cancel_of_le1 (x b : U256) (hb : b.toNat ≤ 1) : x + b - b = x := by
  apply U256.toNat_inj
  rw [U256.toNat_sub, U256.toNat_add]
  unfold Nat.lowBits
  have hx := U256.toNat_lt x
  omega

private theorem donateTStoreStep_preserves_tload_of_zero {caller cur : Address} {w w' : World}
    (hs : DonateTStoreStep manager (deltaSlotU256 caller.toU256 cur.toU256) 0 w w')
    {k : Nat} (hk : k < 2 ^ 256) :
    tload manager w' k = tload manager w k := by
  by_cases hD : k = hashSlot (deltaPre caller cur) 0
  · rw [hD]
    show ((w'.transientStorage.getD manager Storage.empty).get (Nat.toU256 _)).toNat =
      ((w.transientStorage.getD manager Storage.empty).get (Nat.toU256 _)).toNat
    rw [← deltaSlotU256_eq, hs.slotVal, U256.add_zero]
  · by_cases hC : k = countSlot
    · rw [hC]
      show ((w'.transientStorage.getD manager Storage.empty).get (Nat.toU256 _)).toNat =
        ((w.transientStorage.getD manager Storage.empty).get (Nat.toU256 _)).toNat
      rw [← countSlotU256_eq, hs.countVal, U256.add_zero]
      let xC := (w.transientStorage.getD manager Storage.empty).get countSlotU256
      let bC : U256 := if (w.transientStorage.getD manager Storage.empty).get (deltaSlotU256 caller.toU256 cur.toU256) ≠ 0
        then 1 else 0
      have hb : bC.toNat ≤ 1 := by
        by_cases h : (w.transientStorage.getD manager Storage.empty).get (deltaSlotU256 caller.toU256 cur.toU256) ≠ 0
        · simp only [bC, ite_eq_left h, U256.toNat_one, le_refl]
        · simp only [bC, ite_eq_right h, U256.toNat_zero, Nat.zero_le]
      exact congrArg U256.toNat (u256_add_sub_cancel_of_le1 xC bC hb)
    · exact donateTStoreStep_other hs hk hD hC

theorem donateTStoreStep_const_eq {T : List Bytes} (apart : PreApart (T ++ constantPres))
    {caller cur : Address} {amt : U256} {w w' : World}
    (hmem : amt ≠ 0 → deltaPre caller cur ∈ T)
    (hs : DonateTStoreStep manager (deltaSlotU256 caller.toU256 cur.toU256) amt w w')
    (s : String) (hstr : s = "Unlocked" ∨ s = "Currency" ∨ s = "ReservesOf") :
    tload manager w' (stringSlot s) = tload manager w (stringSlot s) := by
  by_cases h0 : amt = 0
  · subst h0
    exact donateTStoreStep_preserves_tload_of_zero hs (by unfold stringSlot; exact Nat.mod_lt _ (by decide))
  · have hD : stringSlot s ≠ hashSlot (deltaPre caller cur) 0 := by
      unfold stringSlot
      have hs' : s ∈ (["Unlocked", "NonzeroDeltaCount", "Currency", "ReservesOf"] : List String) := by
        rcases hstr with rfl | rfl | rfl <;> decide
      exact (delta_ne_const apart (hmem h0) hs' offset_max_mem).symm
    have hC : stringSlot s ≠ countSlot := by
      unfold stringSlot countSlot
      have hs' : s ∈ (["Unlocked", "NonzeroDeltaCount", "Currency", "ReservesOf"] : List String) := by
        rcases hstr with rfl | rfl | rfl <;> decide
      have he : asciiBytes s ≠ asciiBytes "NonzeroDeltaCount" := by
        rcases hstr with rfl | rfl | rfl <;> decide +kernel
      exact slot_ne_of_pre_ne apart (List.mem_append_right _ (const_mem s hs'))
        (List.mem_append_right _ (const_mem "NonzeroDeltaCount" (by decide)))
        offset_max_mem offset_max_mem (Or.inl he)
    exact donateTStoreStep_other hs (by unfold stringSlot; exact Nat.mod_lt _ (by decide)) hD hC

theorem donateTStoreStep_frame {T : List Bytes}
    {caller cur : Address} {amt : U256} {w w' : World}
    (hmem : amt ≠ 0 → deltaPre caller cur ∈ T)
    (hs : DonateTStoreStep manager (deltaSlotU256 caller.toU256 cur.toU256) amt w w')
    {k : Nat} (hk : k < 2 ^ 256) (hnot : ¬ Attributed (T ++ constantPres) k) :
    tload manager w' k = tload manager w k := by
  by_cases h0 : amt = 0
  · subst h0
    exact donateTStoreStep_preserves_tload_of_zero hs hk
  · refine donateTStoreStep_other hs hk ?_ ?_
    · intro he
      exact hnot (he ▸ Or.inr ⟨deltaPre caller cur, List.mem_append_left _ (hmem h0), 0,
        mem_slotOffsets (by decide), rfl⟩)
    · intro he
      exact hnot (he ▸ Or.inr ⟨asciiBytes "NonzeroDeltaCount",
        List.mem_append_right _ (const_mem "NonzeroDeltaCount" (by decide)), 2 ^ 256 - 1,
        offset_max_mem, rfl⟩)

theorem donateTStoreStep_count {T : List Bytes} (apart : PreApart (T ++ constantPres))
    {caller cur : Address} {amt : U256} {w w' : World}
    (hmem : amt ≠ 0 → deltaPre caller cur ∈ T)
    (hs : DonateTStoreStep manager (deltaSlotU256 caller.toU256 cur.toU256) amt w w') :
    ((deltaCount w' : Int) - (deltaCount w : Int)) % 2 ^ 256 =
      ((nonzeroDeltas T w' : Int) - (nonzeroDeltas T w : Int)) % 2 ^ 256 := by
  by_cases h0 : amt = 0
  · subst h0
    have hc : deltaCount w' = deltaCount w :=
      donateTStoreStep_preserves_tload_of_zero hs (by unfold countSlot stringSlot; exact Nat.mod_lt _ (by decide))
    have hnd : nonzeroDeltas T w' = nonzeroDeltas T w := by
      unfold nonzeroDeltas
      exact congrArg List.length (List.filter_congr fun x _ => by
        rw [donateTStoreStep_preserves_tload_of_zero hs (hashSlot_lt x 0)])
    rw [hc, hnd, sub_self, sub_self]
  · let pre := deltaPre caller cur
    have hwritten : pre ∈ T := hmem h0
    let ds := deltaPresOf T
    let common := (ds.filter fun x => decide (x ≠ pre)).filter fun x => decide (tload manager w (hashSlot x 0) ≠ 0)
    have hbase : List.Nodup ds := List.nodup_dedup _
    have bunchanged (x : Bytes) (hx : x ∈ ds) (hne : x ≠ pre) :
        tload manager w' (hashSlot x 0) = tload manager w (hashSlot x 0) := by
      have hT := mem_deltaPresOf hx
      obtain ⟨_, _, shape⟩ := mem_deltaPresOf_iff.mp hx
      have hd : hashSlot x 0 ≠ hashSlot pre 0 :=
        slot_ne_of_pre_ne apart (List.mem_append_left _ hT) (List.mem_append_left _ hwritten)
          (mem_slotOffsets (by decide)) (mem_slotOffsets (by decide)) (Or.inl hne)
      have hc : hashSlot x 0 ≠ countSlot := by
        have hT_shape : deltaPre (wordAddr (wordAt x 0)) (wordAddr (wordAt x 1)) ∈ T := by
          rwa [shape]
        rw [← shape, countSlot_eq_hashSlot]
        exact delta_ne_const apart hT_shape (by decide) offset_max_mem
      exact donateTStoreStep_other hs (hashSlot_lt x 0) hd hc
    have hpre_ds : pre ∈ ds := mem_deltaPresOf_of hwritten rfl
    have hnot_pre_common : pre ∉ common := by
      intro hmemc
      have hf := (List.mem_filter.mp (List.mem_filter.mp hmemc).1).2
      rw [decide_eq_true_iff] at hf
      exact hf rfl
    have hperm_w : (ds.filter fun x => decide (tload manager w (hashSlot x 0) ≠ 0)).Perm
        (if tload manager w (hashSlot pre 0) = 0 then common else pre :: common) := by
      have hnd_rhs : (if tload manager w (hashSlot pre 0) = 0 then common else pre :: common).Nodup := by
        split
        · exact (hbase.filter _).filter _
        · exact List.nodup_cons.mpr ⟨hnot_pre_common, (hbase.filter _).filter _⟩
      refine (List.perm_ext_iff_of_nodup (hbase.filter _) hnd_rhs).mpr fun x => ?_
      rw [List.mem_filter, decide_eq_true_eq]
      by_cases hxp : x = pre
      · subst hxp
        by_cases hz : tload manager w (hashSlot pre 0) = 0
        · rw [ite_eq_left hz]
          exact ⟨fun h => False.elim (h.2 hz), fun h => False.elim (hnot_pre_common h)⟩
        · rw [ite_eq_right hz, List.mem_cons]
          exact ⟨fun _ => Or.inl rfl, fun _ => ⟨hpre_ds, hz⟩⟩
      · by_cases hz : tload manager w (hashSlot pre 0) = 0
        · rw [ite_eq_left hz]
          simp only [common, List.mem_filter, decide_eq_true_eq]
          exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h1, hxp⟩, h2⟩, fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩⟩
        · rw [ite_eq_right hz, List.mem_cons, or_iff_right hxp]
          simp only [common, List.mem_filter, decide_eq_true_eq]
          exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h1, hxp⟩, h2⟩, fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩⟩
    have hperm_w' : (ds.filter fun x => decide (tload manager w' (hashSlot x 0) ≠ 0)).Perm
        (if tload manager w' (hashSlot pre 0) = 0 then common else pre :: common) := by
      have hnd_rhs : (if tload manager w' (hashSlot pre 0) = 0 then common else pre :: common).Nodup := by
        split
        · exact (hbase.filter _).filter _
        · exact List.nodup_cons.mpr ⟨hnot_pre_common, (hbase.filter _).filter _⟩
      refine (List.perm_ext_iff_of_nodup (hbase.filter _) hnd_rhs).mpr fun x => ?_
      rw [List.mem_filter, decide_eq_true_eq]
      by_cases hxp : x = pre
      · subst hxp
        by_cases hz : tload manager w' (hashSlot pre 0) = 0
        · rw [ite_eq_left hz]
          exact ⟨fun h => False.elim (h.2 hz), fun h => False.elim (hnot_pre_common h)⟩
        · rw [ite_eq_right hz, List.mem_cons]
          exact ⟨fun _ => Or.inl rfl, fun _ => ⟨hpre_ds, hz⟩⟩
      · by_cases hz : tload manager w' (hashSlot pre 0) = 0
        · rw [ite_eq_left hz]
          rw [List.mem_filter, List.mem_filter, decide_eq_true_eq, decide_eq_true_eq]
          exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h1, hxp⟩, by rw [← bunchanged x h1 hxp]; exact h2⟩,
            fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, by rw [bunchanged x h1 hxp]; exact h2⟩⟩
        · rw [ite_eq_right hz, List.mem_cons, or_iff_right hxp,
            List.mem_filter, List.mem_filter, decide_eq_true_eq, decide_eq_true_eq]
          exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h1, hxp⟩, by rw [← bunchanged x h1 hxp]; exact h2⟩,
            fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, by rw [bunchanged x h1 hxp]; exact h2⟩⟩
    have hnd_diff : ((nonzeroDeltas T w' : Int) - (nonzeroDeltas T w : Int)) =
        (if tload manager w' (hashSlot pre 0) = 0 then (0 : Int) else 1) -
          (if tload manager w (hashSlot pre 0) = 0 then (0 : Int) else 1) := by
      change ((ds.filter fun x => decide (tload manager w' (hashSlot x 0) ≠ 0)).length : Int) -
          ((ds.filter fun x => decide (tload manager w (hashSlot x 0) ≠ 0)).length : Int) = _
      rw [hperm_w'.length_eq, hperm_w.length_eq]
      split <;> split <;> (try simp only [List.length_cons, Nat.cast_add, Nat.cast_one]) <;> omega
    rw [hnd_diff]
    have hpre_slot_eq : ((w'.transientStorage.getD manager Storage.empty).get (deltaSlotU256 caller.toU256 cur.toU256)).toNat =
        tload manager w' (hashSlot pre 0) ∧
        ((w.transientStorage.getD manager Storage.empty).get (deltaSlotU256 caller.toU256 cur.toU256)).toNat =
        tload manager w (hashSlot pre 0) := by
      rw [deltaSlotU256_eq]
      exact ⟨rfl, rfl⟩
    have hiff1 : ((w'.transientStorage.getD manager Storage.empty).get (deltaSlotU256 caller.toU256 cur.toU256) ≠ 0) ↔
        tload manager w' (hashSlot pre 0) ≠ 0 := by
      constructor <;> intro hn hz
      · exact hn (U256.toNat_inj _ _ (by rw [hpre_slot_eq.1, hz]; rfl))
      · exact hn (by rw [← hpre_slot_eq.1, hz]; rfl)
    have hiff0 : ((w.transientStorage.getD manager Storage.empty).get (deltaSlotU256 caller.toU256 cur.toU256) ≠ 0) ↔
        tload manager w (hashSlot pre 0) ≠ 0 := by
      constructor <;> intro hn hz
      · exact hn (U256.toNat_inj _ _ (by rw [hpre_slot_eq.2, hz]; rfl))
      · exact hn (by rw [← hpre_slot_eq.2, hz]; rfl)
    have hcw' : deltaCount w' = ((w'.transientStorage.getD manager Storage.empty).get countSlotU256).toNat := by
      unfold deltaCount; rw [countSlotU256_eq]; rfl
    have hcw : deltaCount w = ((w.transientStorage.getD manager Storage.empty).get countSlotU256).toNat := by
      unfold deltaCount; rw [countSlotU256_eq]; rfl
    have hc := hs.countVal
    rw [hs.slotVal.symm] at hc
    have hsub_u : ∀ x b1 b0 : U256, b1.toNat ≤ 1 → b0.toNat ≤ 1 →
        ((((x + b1) - b0).toNat : Int) - (x.toNat : Int)) % 2 ^ 256 =
          ((b1.toNat : Int) - (b0.toNat : Int)) % 2 ^ 256 := by
      intro x b1 b0 hb1 hb0
      have hxlt := U256.toNat_lt x
      have hsub1 : (x + b1 - b0).toNat = ((x + b1).toNat + 2 ^ 256 - b0.toNat) % 2 ^ 256 := by
        rw [U256.toNat_sub]
        unfold Nat.lowBits
        have hlt := U256.toNat_lt (x + b1)
        omega
      have hadd1 : (x + b1).toNat = (x.toNat + b1.toNat) % 2 ^ 256 := by
        rw [U256.toNat_add]; rfl
      omega
    rw [hcw', hcw, hc]
    have hb1 : (if (w'.transientStorage.getD manager Storage.empty).get (deltaSlotU256 caller.toU256 cur.toU256) ≠ 0 then (1 : U256) else 0).toNat ≤ 1 := by
      split <;> decide
    have hb0 : (if (w.transientStorage.getD manager Storage.empty).get (deltaSlotU256 caller.toU256 cur.toU256) ≠ 0 then (1 : U256) else 0).toNat ≤ 1 := by
      split <;> decide
    rw [hsub_u _ _ _ hb1 hb0]
    by_cases h1 : tload manager w' (hashSlot pre 0) = 0 <;>
      by_cases h0' : tload manager w (hashSlot pre 0) = 0
    · rw [ite_eq_right (mt hiff1.mp (not_not.mpr h1)),
        ite_eq_right (mt hiff0.mp (not_not.mpr h0')), ite_eq_left h1, ite_eq_left h0']; rfl
    · rw [ite_eq_right (mt hiff1.mp (not_not.mpr h1)), ite_eq_left (hiff0.mpr h0'),
        ite_eq_left h1, ite_eq_right h0']; rfl
    · rw [ite_eq_left (hiff1.mpr h1), ite_eq_right (mt hiff0.mp (not_not.mpr h0')),
        ite_eq_right h1, ite_eq_left h0']; rfl
    · rw [ite_eq_left (hiff1.mpr h1), ite_eq_left (hiff0.mpr h0'),
        ite_eq_right h1, ite_eq_right h0']; rfl

private theorem wrapI_256_eq_toInt (u : U256) :
    Blanc.CL.wrapI 256 u.toNat = u.toInt := by
  unfold Blanc.CL.wrapI U256.toInt
  have hmod : (u.toNat : Int) % (2 ^ 256 : Int) = u.toNat := Int.emod_eq_of_lt (Int.natCast_nonneg _)
    (Int.ofNat_lt.mpr (U256.toNat_lt u))
  rw [hmod]
  split <;> split <;> omega

private theorem neg_u256_toInt_of_lt {a : U256} (ha : a.toNat < 2 ^ 127) :
    (0 - a).toInt = -(a.toNat : Int) := by
  by_cases hz : a = 0
  · subst hz; decide
  · have hpos : 0 < a.toNat := by
      rcases Nat.eq_zero_or_pos a.toNat with h0 | hp
      · exact absurd (U256.toNat_inj _ _ (h0.trans U256.toNat_zero.symm)) hz
      · exact hp
    have hnat : (0 - a).toNat = 2 ^ 256 - a.toNat := by
      rw [U256.toNat_sub]
      have hz0 : (0 : U256).toNat = 0 := rfl
      rw [hz0]
      unfold Nat.lowBits
      omega
    unfold U256.toInt
    have hge : 2 ^ 255 ≤ (0 - a).toNat := by omega
    rw [ite_eq_right (by omega), hnat]
    omega

/-- A checked signed posting changes the touched delta sum by precisely its signed
increment for the posted currency. -/
theorem accountDelta_signed_sum {T : List Bytes} (apart : PreApart (T ++ constantPres))
    {caller cur : Address} {a : U256} {w w' : World}
    (hmem : a ≠ 0 → deltaPre caller cur ∈ T)
    (hs : DonateTStoreStep manager (deltaSlotU256 caller.toU256 cur.toU256) a w w')
    (c : Address) :
    ((deltaAccountsOf T c).map fun x => (delta w' x c : ℚ)).sum =
      ((deltaAccountsOf T c).map fun x => (delta w x c : ℚ)).sum +
        (if cur = c then (a.toInt : ℚ) else 0) := by
  by_cases h0 : a = 0
  · subst a
    have hd_eq : (deltaAccountsOf T c).map (fun x => (delta w' x c : ℚ)) =
        (deltaAccountsOf T c).map (fun x => (delta w x c : ℚ)) :=
      List.map_congr_left fun x _ => by
        unfold delta
        rw [donateTStoreStep_preserves_tload_of_zero hs (hashSlot_lt _ _)]
    rw [hd_eq, show (0 : U256).toInt = 0 from rfl, Int.cast_zero]
    split <;> simp only [add_zero]
  · have hwritten : deltaPre caller cur ∈ T := hmem h0
    have bunchanged (x : Address) (hx : x ∈ deltaAccountsOf T c) (hneq : cur ≠ c ∨ x ≠ caller) :
        delta w' x c = delta w x c := by
      unfold deltaAccountsOf at hx
      obtain ⟨y, hy, hpre, hx_eq⟩ := mem_filterMap_ite (List.mem_dedup.mp hx)
      have hy' : deltaPre x c ∈ T := by rw [← hx_eq, hpre]; exact hy
      have hne_pre : deltaPre x c ≠ deltaPre caller cur := by
        intro heq
        have hd32 : (deltaPre x c).drop 32 = (deltaPre caller cur).drop 32 := congrArg (·.drop 32) heq
        have ht32 : (deltaPre x c).take 32 = (deltaPre caller cur).take 32 := congrArg (·.take 32) heq
        unfold deltaPre at hd32 ht32
        rw [List.drop_left' (addrWord_length _), List.drop_left' (addrWord_length _)] at hd32
        rw [List.take_left' (addrWord_length _), List.take_left' (addrWord_length _)] at ht32
        have hce : c = cur := by
          have := congrArg (wordAt · 0) hd32
          unfold addrWord at this
          rw [← List.append_nil c.toU256.toBytes, wordAt_toBytes_append,
            ← List.append_nil cur.toU256.toBytes, wordAt_toBytes_append] at this
          rw [← toAddress_toU256 c, ← toAddress_toU256 cur, U256.toNat_inj _ _ this]
        have hxe : x = caller := by
          have := congrArg (wordAt · 0) ht32
          unfold addrWord at this
          rw [← List.append_nil x.toU256.toBytes, wordAt_toBytes_append,
            ← List.append_nil caller.toU256.toBytes, wordAt_toBytes_append] at this
          rw [← toAddress_toU256 x, ← toAddress_toU256 caller, U256.toNat_inj _ _ this]
        exact hneq.elim (fun h => h hce.symm) (fun h => h hxe)
      have hd : hashSlot (deltaPre x c) 0 ≠ hashSlot (deltaPre caller cur) 0 :=
        slot_ne_of_pre_ne apart (List.mem_append_left _ hy') (List.mem_append_left _ hwritten)
          (mem_slotOffsets (by decide)) (mem_slotOffsets (by decide)) (Or.inl hne_pre)
      have hc : hashSlot (deltaPre x c) 0 ≠ countSlot :=
        delta_ne_const apart hy' (by decide) offset_max_mem
      unfold delta
      rw [donateTStoreStep_other hs (hashSlot_lt _ _) hd hc]
    by_cases hcur : cur = c
    · subst hcur
      rw [ite_eq_left rfl]
      have hcaller_mem : caller ∈ deltaAccountsOf T cur := by
        unfold deltaAccountsOf
        rw [List.mem_dedup, List.mem_filterMap]
        refine ⟨deltaPre caller cur, hwritten, ?_⟩
        have hwa0 : wordAddr (wordAt (deltaPre caller cur) 0) = caller := by
          unfold deltaPre addrWord
          rw [wordAt_toBytes_append, wordAddr_addrWord_toNat]
        rw [ite_eq_left (congrArg (fun a => deltaPre a cur) hwa0)]
        exact congrArg some hwa0
      have hcaller_delta : delta w' caller cur = delta w caller cur + a.toInt := by
        unfold delta
        show Blanc.CL.wrapI 256 ((w'.transientStorage.getD manager Storage.empty).get (Nat.toU256 _)).toNat =
          Blanc.CL.wrapI 256 ((w.transientStorage.getD manager Storage.empty).get (Nat.toU256 _)).toNat + a.toInt
        rw [← deltaSlotU256_eq, hs.slotVal, wrapI_256_eq_toInt, wrapI_256_eq_toInt,
          hs.intAdd]
      let rest := (deltaAccountsOf T cur).erase caller
      have hperm : (deltaAccountsOf T cur).Perm (caller :: rest) :=
        List.perm_cons_erase hcaller_mem
      have hrest_map : rest.map (fun x => (delta w' x cur : ℚ)) =
          rest.map (fun x => (delta w x cur : ℚ)) :=
        List.map_congr_left fun x hx => by
          have hx' : x ∈ deltaAccountsOf T cur := List.erase_sublist.subset hx
          have hne : x ≠ caller := fun h => by
            subst h
            exact ((List.nodup_cons.mp (hperm.nodup_iff.mp (List.nodup_dedup _))).1) hx
          rw [bunchanged x hx' (Or.inr hne)]
      rw [(hperm.map _).sum_eq, (hperm.map _).sum_eq]
      simp only [List.map_cons, List.sum_cons, hrest_map, hcaller_delta, Int.cast_add]
      ring
    · rw [ite_eq_right hcur, add_zero]
      exact congrArg List.sum (List.map_congr_left fun x hx => congrArg Int.cast (bunchanged x hx (Or.inl hcur)))

theorem donateTStoreStep_deltaSum {T : List Bytes} (apart : PreApart (T ++ constantPres))
    {caller cur : Address} {a : U256} {w w' : World}
    (ha : a.toNat < 2 ^ 127)
    (hmem : 0 - a ≠ 0 → deltaPre caller cur ∈ T)
    (hs : DonateTStoreStep manager (deltaSlotU256 caller.toU256 cur.toU256) (0 - a) w w')
    (c : Address) :
    ((deltaAccountsOf T c).map fun x => (delta w' x c : ℚ)).sum =
      ((deltaAccountsOf T c).map fun x => (delta w x c : ℚ)).sum -
        (if cur = c then (a.toNat : ℚ) else 0) := by
  rw [accountDelta_signed_sum apart hmem hs c, neg_u256_toInt_of_lt ha, Int.cast_neg, Int.cast_natCast]
  split <;> ring

/-! ## Segment-level accounting assembly -/

private theorem quiet_segment_helper {F n m : Frame.Run.Node} {prev : Option Frame.Run.Node}
    {S : List Bytes} {G : Ghost}
    (hw : WordsEq (nodeWorldN n) (nodeWorldN m))
    (hpend_prev : ∀ c, 0 ≤ pendingOf c F.start.context (startSpawnN prev))
    (hpend_m : ∀ c, pendingOf c F.start.context (nodeSpawn m) = 0)
    (hopen_m : ∀ c, openedAllow c F.start.context (nodeSpawn m) = 0)
    (fresh : FreshZero S (segPreN n m) (nodeWorldN n))
    (parse : ParseZero S (S ++ segPreN n m) (nodeWorldN n))
    (rel : RelOn S (nodeWorldN n) G) :
    ∃ G', RelOn (S ++ segPreN n m) (nodeWorldN m) G' ∧ SegmentEffectStatic F S prev n m G G' :=
  quiet_segment_effect hw hpend_prev hpend_m hopen_m fresh parse rel

private theorem selBeforeDonate_ne_after :
    selBeforeDonate ≠ selAfterSwap ∧ selBeforeDonate ≠ selAfterAdd ∧ selBeforeDonate ≠ selAfterRemove := by
  decide +kernel

private theorem selAfterDonate_ne_after :
    Blanc.V4.Exec.selAfterDonate ≠ selAfterSwap ∧ Blanc.V4.Exec.selAfterDonate ≠ selAfterAdd ∧
      Blanc.V4.Exec.selAfterDonate ≠ selAfterRemove ∧ Blanc.V4.Exec.selAfterDonate ≠ selTransfer := by
  decide +kernel

private theorem pendingAmount_eq_zero_of_ne {c : Address} {e : Open}
    (h1 : calldataSelector e.sp.child.message.context.calldata ≠ selAfterSwap)
    (h2 : calldataSelector e.sp.child.message.context.calldata ≠ selAfterAdd)
    (h3 : calldataSelector e.sp.child.message.context.calldata ≠ selAfterRemove) :
    pendingAmount c e = 0 := by
  unfold pendingAmount
  by_cases hrun : RunsAs manager e.siteCtx = false
  · simp only [ite_eq_left hrun]
  · simp only [ite_eq_right hrun, ite_eq_right h1, ite_eq_right (fun h => Or.elim h h2 h3)]

private theorem pendingOf_beforeDonate (ctx : CallContext) {prev : Option Frame.Run.Node} {c : Frame.Run.Node}
    {sp : Spawn} (hprev : prev = some c) (hsp : nodeSpawn c = some sp)
    (hsel : calldataSelector sp.child.message.context.calldata = selBeforeDonate)
    (tok : Address) :
    pendingOf tok ctx (startSpawnN prev) = 0 := by
  rw [hprev]
  unfold startSpawnN pendingOf
  dsimp only [Option.bind]
  rw [hsp]
  dsimp only
  rw [pendingAmount_eq_zero_of_ne] <;> rw [hsel]
  · exact selBeforeDonate_ne_after.1
  · exact selBeforeDonate_ne_after.2.1
  · exact selBeforeDonate_ne_after.2.2

private theorem openedAllow_eq_zero_of_call_val0 {ctx : CallContext} {sp : Spawn}
    (hkind : sp.child.message.kind = .call)
    (hval : sp.child.message.context.value = 0)
    (hne : calldataSelector sp.child.message.context.calldata ≠ selTransfer)
    (tok : Address) :
    openedAllow tok ctx (some sp) = 0 := by
  unfold openedAllow
  dsimp only
  by_cases h0 : tok = 0
  · rw [ite_eq_left h0, hval, U256.toNat_zero, ite_self]
  · rw [ite_eq_right h0]
    unfold transferAmount?
    dsimp only
    rw [hkind]
    dsimp only
    rw [ite_eq_right (fun h => hne h.2.2.2.2)]
    rfl

private theorem pendingOf_and_openedAllow_afterDonate (ctx : CallContext) {m : Frame.Run.Node} {sp : Spawn}
    (hsp : nodeSpawn m = some sp) (hkind : sp.child.message.kind = .call)
    (hval : sp.child.message.context.value = 0)
    (hsel : calldataSelector sp.child.message.context.calldata = Blanc.V4.Exec.selAfterDonate) :
    (∀ tok, pendingOf tok ctx (nodeSpawn m) = 0) ∧ (∀ tok, openedAllow tok ctx (nodeSpawn m) = 0) := by
  rw [hsp]
  refine ⟨fun tok => ?_, fun tok => ?_⟩
  · unfold pendingOf
    dsimp only
    rw [pendingAmount_eq_zero_of_ne] <;> rw [hsel]
    · exact selAfterDonate_ne_after.1
    · exact selAfterDonate_ne_after.2.1
    · exact selAfterDonate_ne_after.2.2.1
  · exact openedAllow_eq_zero_of_call_val0 hkind hval (hsel ▸ selAfterDonate_ne_after.2.2.2) tok

private theorem creditStatic_zero_of_entry (F n : Frame.Run.Node) (w0 w1 : World) (tok : Address)
    (hval : F.start.context.value = 0) :
    creditStatic F none n w0 w1 tok = 0 := by
  unfold creditStatic startSpawnN
  simp only [hval, U256.toNat_zero, Nat.cast_zero, ite_self, Option.bind_none, zero_add]

private theorem creditStatic_zero_of_beforeDonate (F : Frame.Run.Node) {prev : Option Frame.Run.Node}
    (n : Frame.Run.Node) {c : Frame.Run.Node} {sp : Spawn} (w0 w1 : World) (tok : Address)
    (hprev : prev = some c) (hsp : nodeSpawn c = some sp)
    (_hval : sp.child.message.context.value = 0)
    (hsel : calldataSelector sp.child.message.context.calldata = selBeforeDonate) :
    creditStatic F prev n w0 w1 tok = 0 := by
  rw [hprev]
  unfold creditStatic startSpawnN
  dsimp only [Option.bind]
  rw [hsp]
  dsimp only
  rw [ite_eq_right (fun h => nomatch h.2.1)]
  split
  · have hneBal : calldataSelector sp.child.message.context.calldata ≠ selBalanceOf := by
      rw [hsel]; decide +kernel
    have hnotStatic : ¬ IsStaticBalanceQuery F.start.context tok sp := fun h =>
      hneBal h.1.2.2.2.1
    cases decodedWord? sp.result
    · exact zero_add 0
    · dsimp only
      rw [ite_eq_right hnotStatic]
      exact zero_add 0
  · simp only [zero_add]

private theorem donate_body_segment {F n u m_body : Frame.Run.Node} {prev : Option Frame.Run.Node}
    {S : List Bytes} {G : Ghost}
    (frame : ManagerFrame F)
    (hw_eq : WordsEq (nodeWorldN n) (nodeWorldN u))
    (hidPreT : (frameKey F).idPre ∈ S ++ segPreN n m_body)
    (hpoolPreT : poolPre (frameKey F) ∈ S ++ segPreN n m_body)
    (hd0Mem : 0 - UniswapV4.PoolManager.calldataWord F.start.context.calldata 164 ≠ 0 →
      deltaPre F.start.context.caller (frameKey F).currency0 ∈ S ++ segPreN n m_body)
    (hd1Mem : 0 - UniswapV4.PoolManager.calldataWord F.start.context.calldata 196 ≠ 0 →
      deltaPre F.start.context.caller (frameKey F).currency1 ∈ S ++ segPreN n m_body)
    (hUnlockedU : Unlocked (nodeWorldN u))
    (hpend0 : ∀ tok, pendingOf tok F.start.context (startSpawnN prev) = 0)
    (hcredit0 : ∀ tok, creditStatic F prev n (nodeWorldN n) (nodeWorldN m_body) tok = 0)
    (apart : PreApart (S ++ segPreN n m_body ++ constantPres))
    (fresh : FreshZero S (segPreN n m_body) (nodeWorldN n))
    (parse : ParseZero S (S ++ segPreN n m_body) (nodeWorldN n))
    (rel : RelOn S (nodeWorldN n) G)
    (outcome : DonateBodyAndAfterOutcome m_body F.start.context (nodeWorldN u)) :
    ∃ G', RelOn (S ++ segPreN n m_body) (nodeWorldN m_body) G' ∧
      SegmentEffectStatic F S prev n m_body G G' := by
  let T := S ++ segPreN n m_body
  let ctx := F.start.context
  let key := frameKey F
  have hkey_eq : key = calldataKey ctx.calldata 0 := rfl
  have hmgr : ctx.recipient = manager := eq_of_beq frame.runsAs
  let a₀ := UniswapV4.PoolManager.calldataWord ctx.calldata 164
  let a₁ := UniswapV4.PoolManager.calldataWord ctx.calldata 196
  obtain ⟨rel0, book0⟩ := extend_segment_book_of_words fresh parse rel hw_eq
  obtain ⟨wGrowth, wAfter157, hg, hwstate, htstore_imp, hafter⟩ := outcome.worlds
  have hd0NeCount : 0 - a₀ ≠ 0 → deltaSlotU256 ctx.caller.toU256 key.currency0.toU256 ≠ countSlotU256 := by
    intro hnz heq
    rw [deltaSlotU256_eq, countSlotU256_eq] at heq
    have e := congrArg U256.toNat heq
    rw [U256.toNat_toU256_of_lt (hashSlot_lt _ _),
      U256.toNat_toU256_of_lt (by unfold countSlot stringSlot; exact Nat.mod_lt _ (by decide))] at e
    exact delta_ne_const apart (hd0Mem hnz) (by decide) offset_max_mem e
  have hd1NeCount : 0 - a₁ ≠ 0 → deltaSlotU256 ctx.caller.toU256 key.currency1.toU256 ≠ countSlotU256 := by
    intro hnz heq
    rw [deltaSlotU256_eq, countSlotU256_eq] at heq
    have e := congrArg U256.toNat heq
    rw [U256.toNat_toU256_of_lt (hashSlot_lt _ _),
      U256.toNat_toU256_of_lt (by unfold countSlot stringSlot; exact Nat.mod_lt _ (by decide))] at e
    exact delta_ne_const apart (hd1Mem hnz) (by decide) offset_max_mem e
  obtain ⟨wMid, hstep0, hstep1⟩ := htstore_imp hd0NeCount hd1NeCount
  rw [hmgr] at hg hstep0 hstep1
  have hL_ne := outcome.L_ne
  rw [hmgr] at hL_ne
  have hmWorld : nodeWorldN m_body = wAfter157 := by
    rcases hafter.branch with ⟨_, _, hw⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hw, _⟩ <;> exact hw
  have hpending_m : (∀ tok, pendingOf tok ctx (nodeSpawn m_body) = 0) ∧
      (∀ tok, openedAllow tok ctx (nodeSpawn m_body) = 0) := by
    rcases hafter.branch with ⟨_, hn, _⟩ |
      ⟨spA, _, _, _, _, _, _, _, _, _, hspA, _, hkind, hval, hsel, _⟩
    · rw [hn]; exact ⟨fun _ => rfl, fun _ => rfl⟩
    · exact pendingOf_and_openedAllow_afterDonate ctx hspA hkind hval hsel
  have hpersistent_eq : ∀ k, sload manager (nodeWorldN m_body) k = sload manager wGrowth k := by
    intro k
    unfold sload
    rw [hmWorld, hwstate]
  let L0 := (sget (nodeWorldN u) manager (liftBase key + 3)).and mask128W
  have hg' : DonationGrowth manager (liftBase key) a₀ a₁ L0 (nodeWorldN u) wGrowth := hg
  have hL_ne' : L0 ≠ 0 := by rw [← hkey_eq] at hL_ne; exact hL_ne
  obtain ⟨G1, hrel1, hpot, hG1_other, hclaims_eq, hfees_eq⟩ :=
    donationGrowth_relOn_and_claims apart hidPreT hpoolPreT rfl hL_ne' outcome.a₀Lt outcome.a₁Lt hg' rel0
  have hrel_m : RelOn T (nodeWorldN m_body) G1 := relOn_sload hpersistent_eq hrel1
  have ht_growth : ∀ k, tload manager wGrowth k = tload manager (nodeWorldN u) k := by
    intro k; unfold tload; rw [hg.transient]
  have ht_const (s : String) (hs : s = "Unlocked" ∨ s = "Currency" ∨ s = "ReservesOf") :
      tload manager (nodeWorldN m_body) (stringSlot s) = tload manager (nodeWorldN n) (stringSlot s) := by
    rw [hmWorld,
      donateTStoreStep_const_eq apart hd1Mem hstep1 s hs,
      donateTStoreStep_const_eq apart hd0Mem hstep0 s hs,
      ht_growth, hw_eq.2]
  have hunlocked_m : Unlocked (nodeWorldN m_body) := by
    unfold Unlocked unlockedSlot
    rw [ht_const "Unlocked" (Or.inl rfl)]
    unfold Unlocked unlockedSlot at hUnlockedU
    rw [← hw_eq.2]
    exact hUnlockedU
  have hsync_m : syncedCurrency (nodeWorldN m_body) = syncedCurrency (nodeWorldN n) := by
    unfold syncedCurrency syncedCurrencySlot
    rw [ht_const "Currency" (Or.inr (Or.inl rfl))]
  have hres_m : syncedReserve (nodeWorldN m_body) = syncedReserve (nodeWorldN n) := by
    unfold syncedReserve syncedReserveSlot
    rw [ht_const "ReservesOf" (Or.inr (Or.inr rfl))]
  have hcount_m : ((deltaCount (nodeWorldN m_body) : Int) - (deltaCount (nodeWorldN n) : Int)) % 2 ^ 256 =
      ((nonzeroDeltas T (nodeWorldN m_body) : Int) - (nonzeroDeltas S (nodeWorldN n) : Int)) % 2 ^ 256 := by
    have hf : FreshIn S T (nodeWorldN n) := fun x hx hnot =>
      fresh x ((List.mem_append.mp hx).resolve_left hnot) hnot
    have hnd_ext := nonzeroDeltas_extend (fun x hx => List.mem_append_left _ hx) hf
    rw [← hnd_ext]
    have hnd_u : nonzeroDeltas T (nodeWorldN n) = nonzeroDeltas T wGrowth := by
      unfold nonzeroDeltas
      exact congrArg List.length (List.filter_congr fun x _ => by
        rw [← hw_eq.2, ← ht_growth])
    have hdc_u : deltaCount wGrowth = deltaCount (nodeWorldN n) := by
      unfold deltaCount; rw [ht_growth, hw_eq.2]
    have hc0 := donateTStoreStep_count apart hd0Mem hstep0
    have hc1 := donateTStoreStep_count apart hd1Mem hstep1
    rw [hmWorld, ← hdc_u, hnd_u]
    calc ((deltaCount wAfter157 : Int) - (deltaCount wGrowth : Int)) % 2 ^ 256
      _ = (((deltaCount wAfter157 : Int) - (deltaCount wMid : Int)) +
            ((deltaCount wMid : Int) - (deltaCount wGrowth : Int))) % 2 ^ 256 := by ring_nf
      _ = ((((deltaCount wAfter157 : Int) - (deltaCount wMid : Int)) % 2 ^ 256) +
            (((deltaCount wMid : Int) - (deltaCount wGrowth : Int)) % 2 ^ 256)) % 2 ^ 256 := Int.add_emod _ _ _
      _ = ((((nonzeroDeltas T wAfter157 : Int) - (nonzeroDeltas T wMid : Int)) % 2 ^ 256) +
            (((nonzeroDeltas T wMid : Int) - (nonzeroDeltas T wGrowth : Int)) % 2 ^ 256)) % 2 ^ 256 := by rw [hc1, hc0]
      _ = (((nonzeroDeltas T wAfter157 : Int) - (nonzeroDeltas T wMid : Int)) +
            ((nonzeroDeltas T wMid : Int) - (nonzeroDeltas T wGrowth : Int))) % 2 ^ 256 := (Int.add_emod _ _ _).symm
      _ = ((nonzeroDeltas T wAfter157 : Int) - (nonzeroDeltas T wGrowth : Int)) % 2 ^ 256 := by ring_nf
  have hunlocked_n : Unlocked (nodeWorldN n) := by
    unfold Unlocked at hUnlockedU ⊢
    rw [← hw_eq.2]
    exact hUnlockedU
  have hbook_le (c : Address) :
      book T (nodeWorldN m_body) G1 c + (pendingOf c ctx (nodeSpawn m_body) : ℚ) +
          (openedAllow c ctx (nodeSpawn m_body) : ℚ) ≤
        book S (nodeWorldN n) G c + (pendingOf c ctx (startSpawnN prev) : ℚ) +
          creditStatic F prev n (nodeWorldN n) (nodeWorldN m_body) c := by
    rw [hpending_m.1 c, hpending_m.2 c, hpend0 c, hcredit0 c, ← book0 c]
    simp only [Int.cast_zero, Nat.cast_zero, add_zero]
    have hdSum0 := donateTStoreStep_deltaSum apart outcome.a₀Lt hd0Mem hstep0 c
    have hdSum1 := donateTStoreStep_deltaSum apart outcome.a₁Lt hd1Mem hstep1 c
    have hdSumG : ((deltaAccountsOf T c).map fun x => (delta wGrowth x c : ℚ)).sum =
        ((deltaAccountsOf T c).map fun x => (delta (nodeWorldN u) x c : ℚ)).sum := by
      exact congrArg List.sum (List.map_congr_left fun x _ => by
        unfold delta; rw [ht_growth])
    have hpot_k : (((poolKeysOf T).map fun key =>
        match key.side c with | some i => (G1 key).potential i | none => (0 : ℚ)).sum) ≤
        (((poolKeysOf T).map fun key =>
          match key.side c with | some i => (extendGhost S G key).potential i | none => (0 : ℚ)).sum) +
          (if key.currency0 = c then (a₀.toNat : ℚ) else 0) +
          (if key.currency1 = c then (a₁.toNat : ℚ) else 0) := by
      have hmemKey : key ∈ poolKeysOf T := mem_poolKeysOf_iff.mpr ⟨hidPreT, hpoolPreT⟩
      let rest := (poolKeysOf T).erase key
      have hperm : (poolKeysOf T).Perm (key :: rest) := List.perm_cons_erase hmemKey
      have hrest_eq : rest.map (fun key => match key.side c with | some i => (G1 key).potential i | none => (0 : ℚ)) =
          rest.map (fun key => match key.side c with | some i => (extendGhost S G key).potential i | none => (0 : ℚ)) :=
        List.map_congr_left fun k hk => by
          have hne : k ≠ key := fun h => by
            subst h
            exact ((List.nodup_cons.mp (hperm.nodup_iff.mp (List.nodup_dedup _))).1) hk
          rw [hG1_other k hne]
      rw [(hperm.map _).sum_eq, (hperm.map _).sum_eq]
      simp only [List.map_cons, List.sum_cons, hrest_eq]
      dsimp only [T, key, a₀, a₁] at hpot ⊢
      linarith [hpot c]
    have hclaims_sum : ((claimHoldersOf T).map fun h =>
        if claimOuterPre h c ∈ T then (claimBalance (nodeWorldN m_body) c h : ℚ) else 0).sum =
        ((claimHoldersOf T).map fun h =>
          if claimOuterPre h c ∈ T then (claimBalance (nodeWorldN u) c h : ℚ) else 0).sum := by
      exact congrArg List.sum (List.map_congr_left fun h hh => by
        unfold claimBalance; simp only [hpersistent_eq]; exact hclaims_eq c h hh)
    have hfees_eq' : (if feesPre c ∈ T then (protocolFeesAccrued (nodeWorldN m_body) c : ℚ) else 0) =
        if feesPre c ∈ T then (protocolFeesAccrued (nodeWorldN u) c : ℚ) else 0 := by
      unfold protocolFeesAccrued; simp only [hpersistent_eq]; exact hfees_eq c
    have hdSum_m : ((deltaAccountsOf T c).map fun x => (delta (nodeWorldN m_body) x c : ℚ)).sum =
        ((deltaAccountsOf T c).map fun x => (delta (nodeWorldN u) x c : ℚ)).sum -
          (if key.currency0 = c then (a₀.toNat : ℚ) else 0) -
          (if key.currency1 = c then (a₁.toNat : ℚ) else 0) := by
      have hm_eq : (deltaAccountsOf T c).map (fun x => (delta (nodeWorldN m_body) x c : ℚ)) =
          (deltaAccountsOf T c).map (fun x => (delta wAfter157 x c : ℚ)) :=
        List.map_congr_left fun x _ => by unfold delta; rw [hmWorld]
      rw [hm_eq]
      dsimp only [key, a₀, a₁] at hdSum0 hdSum1 ⊢
      linarith [hdSum0, hdSum1, hdSumG]
    unfold book
    rw [hclaims_sum, hfees_eq', hdSum_m]
    dsimp only [T, key, a₀, a₁] at hclaims_sum hfees_eq' hdSum_m hpot_k ⊢
    have h_arith (A P1 P0 D d0 d1 : ℚ) (h : P1 ≤ P0 + d0 + d1) :
        A + P1 + (D - d0 - d1) ≤ A + P0 + D := by linarith
    exact h_arith _ _ _ _ _ _ hpot_k
  refine ⟨G1, hrel_m, ⟨hbook_le, fun _ _ hc => Or.inl ⟨hsync_m.symm.trans hc, hres_m⟩,
    fun h => False.elim (hunlocked_n h), fun _ h => False.elim (hunlocked_m h), fun _ _ => hunlocked_m,
    hcount_m, ?_, ?_⟩⟩
  · intro k hk hnot
    refine ⟨?_, ?_⟩
    · rw [hpersistent_eq]
      exact ((donationGrowth_persistent_frame hidPreT hpoolPreT hg').2 k hk hnot).trans (hw_eq.1 k)
    · rw [hmWorld]
      rw [donateTStoreStep_frame hd1Mem hstep1 hk hnot,
        donateTStoreStep_frame hd0Mem hstep0 hk hnot, ht_growth, hw_eq.2]
  · intro k hk hn
    rw [hpersistent_eq]
    exact ((donationGrowth_persistent_frame hidPreT hpoolPreT hg').1 k hk hn).trans (hw_eq.1 k)

private theorem quietChain_after_segment {F n m m_body : Frame.Run.Node}
    {prev : Option Frame.Run.Node} {W_after : World} {S : List Bytes} {G : Ghost}
    (code : ((nodeWorldN n).state.get manager).code.size ≠ 0)
    (start : SegStartDone F prev n) (finish : SegEndN n m)
    (hc_mem : ∀ c, prev = some c → IsCallNode c = true → c ∈ Frame.Run.spine m_body.run)
    (hafter : DonateAfterOutcome m_body W_after)
    (fresh : FreshZero S (segPreN n m) (nodeWorldN n))
    (parse : ParseZero S (S ++ segPreN n m) (nodeWorldN n))
    (rel : RelOn S (nodeWorldN n) G)
    (hnot_entry : prev ≠ none) :
    ∃ G', RelOn (S ++ segPreN n m) (nodeWorldN m) G' ∧ SegmentEffectStatic F S prev n m G G' := by
  have hm_body_call : IsCallNode m_body = true ∧
      ∃ spA nxA retNd w',
        nodeSpawn m_body = some spA ∧ m_body.parentNext = some nxA ∧
        spA.child.message.kind = .call ∧ spA.child.message.context.value = 0 ∧
        calldataSelector spA.child.message.context.calldata = Blanc.V4.Exec.selAfterDonate ∧
        m_body.start.state.world = W_after ∧ nxA.start.state.world = w' ∧
        QuietChain nxA retNd ∧ IsFinishNode retNd = true ∧ retNd.start.state.world = w' ∧
        nodeSpawn retNd = none := by
    rcases start with ⟨hp, _⟩ | ⟨c, hprev, _, hran, _⟩ | ⟨hprev, _, hdone⟩
    · exact absurd hp hnot_entry
    · have hc := hc_mem c hprev (callNode_of_ranCall hran)
      rcases hafter.branch with ⟨hf, _, _⟩ |
        ⟨spA, nxA, retNd, _, _, _, w', _, _, hcall, hspA, hnextA, hkindA, hvalA, hselA, _, hmW, _, hnxW, hqA, hf_ret, hretW, hretSp⟩
      · have hsp1 : Frame.Run.spine m_body.run = [m_body] := by
          rcases m_body with ⟨r, out, run⟩
          cases run with
          | halt => unfold Frame.Run.spine; rfl
          | _ => cases hf
        rw [hsp1, List.mem_singleton] at hc
        subst hc
        exact absurd (finishNode_not_call hf) (by rw [callNode_of_ranCall hran]; decide)
      · exact ⟨hcall, spA, nxA, retNd, w', hspA, hnextA, hkindA, hvalA, hselA, hmW, hnxW, hqA, hf_ret, hretW, hretSp⟩
    · have hc := hc_mem n hprev (callNode_of_doneCall hdone)
      rcases hafter.branch with ⟨hf, _, _⟩ |
        ⟨spA, nxA, retNd, _, _, _, w', _, _, hcall, hspA, hnextA, hkindA, hvalA, hselA, _, hmW, _, hnxW, hqA, hf_ret, hretW, hretSp⟩
      · have hsp1 : Frame.Run.spine m_body.run = [m_body] := by
          rcases m_body with ⟨r, out, run⟩
          cases run with
          | halt => unfold Frame.Run.spine; rfl
          | _ => cases hf
        rw [hsp1, List.mem_singleton] at hc
        subst hc
        exact absurd (finishNode_not_call hf) (by rw [callNode_of_doneCall hdone]; decide)
      · exact ⟨hcall, spA, nxA, retNd, w', hspA, hnextA, hkindA, hvalA, hselA, hmW, hnxW, hqA, hf_ret, hretW, hretSp⟩
  obtain ⟨_, spA, nxA, retNd, w', hspA, hnextA, hkindA, hvalA, hselA,
    _, hnxA_w, hqA, hf_ret, hret_w, hret_spawn⟩ := hm_body_call
  have hpend_ret : ∀ tok, pendingOf tok F.start.context (nodeSpawn retNd) = 0 := fun _ => by
    rw [hret_spawn]; rfl
  have hopen_ret : ∀ tok, openedAllow tok F.start.context (nodeSpawn retNd) = 0 := fun _ => by
    rw [hret_spawn]; rfl
  have hpend_after (c : Frame.Run.Node) (hc : c = m_body) (tok : Address) :
      0 ≤ pendingOf tok F.start.context (startSpawnN (some c)) := by
    subst hc
    have := (pendingOf_and_openedAllow_afterDonate F.start.context hspA hkindA hvalA hselA).1 tok
    unfold startSpawnN
    dsimp only [Option.bind]
    rw [this]
  have hc_eq (c : Frame.Run.Node) (hmem : c ∈ Frame.Run.spine m_body.run) (hc_call : IsCallNode c = true) :
      c = m_body := by
    rw [spine_of_parentNext_some hnextA, List.mem_cons] at hmem
    rcases hmem with rfl | hmem
    · rfl
    · exact False.elim (quietChain_after_noCall hqA hf_ret hmem hc_call)
  rcases start with ⟨hp, _⟩ | ⟨c, hprev, _, hran, hnext⟩ | ⟨hprev, _, hdone⟩
  · exact absurd hp hnot_entry
  · have hc_eq_m := hc_eq c (hc_mem c hprev (callNode_of_ranCall hran)) (callNode_of_ranCall hran)
    subst c
    have hn_eq : n = nxA := Option.some.inj (hnext.symm.trans hnextA)
    subst n
    have hm_eq : m = retNd := segEndN_uniq finish
      (hqA.segEndN (by simp only [hf_ret, Bool.or_true]) (fun _ => finish_not_done hf_ret))
    subst m
    have hw_eq : WordsEq (nodeWorldN nxA) (nodeWorldN retNd) := by
      have hweq : nodeWorldN nxA = nodeWorldN retNd := by
        unfold nodeWorldN; rw [hnxA_w, hret_w]
      rw [hweq]
      exact WordsEq.refl _
    exact quiet_segment_helper hw_eq (fun tok => by rw [hprev]; exact hpend_after m_body rfl tok)
      hpend_ret hopen_ret fresh parse rel
  · have hmem_m := hc_mem n hprev (callNode_of_doneCall hdone)
    have hn_eq' : n = m_body := hc_eq n hmem_m (callNode_of_doneCall hdone)
    subst n
    have hm_eq : m = retNd :=
      segEndN_uniq finish (hqA.segEndN_done hdone hnextA (by simp only [hf_ret, Bool.or_true]))
    subst m
    have hkept := parentNext_done_keeps hdone hnextA (Or.inr code)
    have hw_eq : WordsEq (nodeWorldN m_body) (nodeWorldN retNd) := by
      have hnx_ret : nodeWorldN nxA = nodeWorldN retNd := by
        unfold nodeWorldN; rw [hnxA_w, hret_w]
      rw [← hnx_ret]
      exact WordsEq.of_kept hkept
    exact quiet_segment_helper hw_eq (fun tok => by rw [hprev]; exact hpend_after m_body rfl tok)
      hpend_ret hopen_ret fresh parse rel

private theorem selDonate_eq : selDonate = 0x234266d7 := by
  decide +kernel

/-- Every finished `PoolManager.donate` frame satisfies `SegmentRulesAt F` whenever the
post-`beforeDonate` update world remains unlocked. -/
theorem segmentRulesAt_donate_of_unlocked {F : Frame.Run.Node}
    (sel : calldataSelector F.start.context.calldata = 0x234266d7)
    (hUnlockedAfterBefore : ∀ u, updateNode F selBeforeDonate = some u → Unlocked (nodeWorldN u)) :
    SegmentRulesAt F := by
  intro S prev n m G frame finished static sized start finish prior code apart fresh parse rel
  have hsel_eq : calldataSelector F.start.context.calldata = selDonate := sel.trans selDonate_eq.symm
  obtain ⟨hval_F, hUnlocked_F, _, hnoCF_F, hhash_F, ⟨nxF, hnext_F, hnoCF_nxF, hw_nxF⟩, _⟩ :=
    donate_frame_segments frame finished hsel_eq frame.noStateGas
  obtain ⟨_, _, u, m_body, hupd, hnoCF_u, hq_body, outcome, hbranch, hd0Mem, hd1Mem⟩ :=
    donate_updateNode_world_eq frame finished hsel_eq frame.noStateGas
  have hUnl_u : Unlocked (nodeWorldN u) := hUnlockedAfterBefore u hupd
  have hle_mu : (Frame.Run.spine m_body.run).length ≤ (Frame.Run.spine u.run).length :=
    quietChain_length_le hq_body
  rcases hbranch with ⟨hbc_none, hw_u, hidPre_u, hpoolPre_u⟩ |
    ⟨cB, spB, hookOutB, gasB, sgB, subB, trailB, hbc_some, hcall_cB, hsp_cB, hnext_cB,
      hkind_cB, hval_cB, hsel_cB, hw_spB, hw_cB, _, hidPre_cB, hpoolPre_cB⟩
  · have hu_next : F.parentNext = some u := by
      unfold updateNode at hupd
      rw [hbc_none] at hupd
      exact hupd
    have hq_F : QuietChain F m_body := QuietChain.step hnoCF_F hu_next hq_body
    have hseg_eq : segPreN F m_body = segPreN u m_body :=
      segPreN_quiet_step_eq hu_next hhash_F hle_mu
    have hw_Fu : WordsEq (nodeWorldN F) (nodeWorldN u) := by
      have hweq : nodeWorldN F = nodeWorldN u := by
        have hnx : u = nxF := Option.some.inj (hu_next.symm.trans hnext_F)
        rw [hnx, hw_nxF]
      rw [hweq]
      exact WordsEq.refl _
    have hafter_m : DonateAfterOutcome m_body (outcome.worlds.choose_spec.choose) :=
      (outcome.worlds.choose_spec.choose_spec).2.2.2
    rcases start with ⟨hprev, hn⟩ | ⟨c, hprev, hmem, hran, hnext⟩ | ⟨hprev, hmem, hdone⟩
    · subst prev n
      have hm_eq' : m = m_body := segEndN_uniq finish
        (hq_F.segEndN hafter_m.isCF (fun he => noCF_not_doneCall (he ▸ hnoCF_F)))
      subst m
      exact donate_body_segment frame hw_Fu
        (List.mem_append_right _ (hseg_eq ▸ hidPre_u))
        (List.mem_append_right _ (hseg_eq ▸ hpoolPre_u))
        (fun h => List.mem_append_right _ (hseg_eq ▸ hd0Mem h))
        (fun h => List.mem_append_right _ (hseg_eq ▸ hd1Mem h))
        hUnl_u (fun _ => rfl) (fun tok => creditStatic_zero_of_entry F F _ _ tok hval_F)
        apart fresh parse rel outcome
    · exact quietChain_after_segment code
        (Or.inr (Or.inl ⟨c, hprev, hmem, hran, hnext⟩)) finish
        (fun c' hpc' hc_call => quietChain_noCall_in hq_F
          ((Option.some.inj (hprev.symm.trans hpc')) ▸ hmem) hc_call)
        hafter_m fresh parse rel (by rw [hprev]; exact Option.some_ne_none _)
    · exact quietChain_after_segment code
        (Or.inr (Or.inr ⟨hprev, hmem, hdone⟩)) finish
        (fun c' hpc' hc_call => quietChain_noCall_in hq_F
          ((Option.some.inj (hprev.symm.trans hpc')) ▸ hmem) hc_call)
        hafter_m fresh parse rel (by rw [hprev]; exact Option.some_ne_none _)
  · obtain ⟨hfc, hmem_cB⟩ := firstCallNode_of_beforeCall hbc_some
    have hsegF : SegEndN F cB := firstCallNode_segEndN hfc (noCF_not_call hnoCF_F)
    have hafter_m : DonateAfterOutcome m_body (outcome.worlds.choose_spec.choose) :=
      (outcome.worlds.choose_spec.choose_spec).2.2.2
    have hc_in_cB (c : Frame.Run.Node) (hm : c ∈ Frame.Run.spine F.run) (hcc : IsCallNode c = true) :
        c ∈ Frame.Run.spine cB.run := by
      obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hm
      obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hmem_cB
      by_cases hjk : j ≤ k
      · exact spine_mem_drop F.run hj hk hjk
      · exfalso
        have hlt : k < j := by omega
        unfold firstCallNode at hfc
        obtain ⟨_, as, bs, hsp_eq, has⟩ := List.find?_eq_some_iff_append.mp hfc
        have has_len : as.length = j := by
          have hc : (Frame.Run.spine F.run)[as.length]? = some cB := by
            rw [hsp_eq, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]
          exact spine_index_unique F.run hc hj
        have hk' : k < as.length := by omega
        have hx_as : c ∈ as := by
          have h1 : (Frame.Run.spine F.run)[k]? = some as[k] := by
            rw [hsp_eq, List.getElem?_append_left hk', List.getElem?_eq_getElem hk']
          rw [← Option.some.inj (h1.symm.trans hk)]
          exact List.getElem_mem hk'
        have hb := has c hx_as
        rw [hcc] at hb; cases hb
    rcases start with ⟨hprev, hn⟩ | ⟨c, hprev, hmem, hran, hnext⟩ | ⟨hprev, hmem, hdone⟩
    · subst prev n
      have hm_eq : m = cB := segEndN_uniq finish hsegF
      subst m
      have hw_eq : WordsEq (nodeWorldN F) (nodeWorldN cB) := by
        have hweq : nodeWorldN F = nodeWorldN cB := by
          unfold nodeWorldN; exact hw_cB.symm
        rw [hweq]
        exact WordsEq.refl _
      have hpend_cB : ∀ tok, pendingOf tok F.start.context (nodeSpawn cB) = 0 := fun tok => by
        rw [hsp_cB]
        unfold pendingOf
        dsimp only
        rw [pendingAmount_eq_zero_of_ne] <;> rw [hsel_cB]
        · exact selBeforeDonate_ne_after.1
        · exact selBeforeDonate_ne_after.2.1
        · exact selBeforeDonate_ne_after.2.2
      have hopen_cB : ∀ tok, openedAllow tok F.start.context (nodeSpawn cB) = 0 := fun tok => by
        rw [hsp_cB]
        exact openedAllow_eq_zero_of_call_val0 hkind_cB hval_cB (by rw [hsel_cB]; decide +kernel) tok
      exact quiet_segment_helper hw_eq (fun _ => le_refl 0) hpend_cB hopen_cB fresh parse rel
    · have hc_cB := hc_in_cB c hmem (callNode_of_ranCall hran)
      by_cases hceq : c = cB
      · subst hceq
        have hn_eq : n = u := Option.some.inj (hnext.symm.trans hnext_cB)
        subst n
        have hm_eq : m = m_body := segEndN_uniq finish
          (hq_body.segEndN hafter_m.isCF (fun he => noCF_not_doneCall (he ▸ hnoCF_u)))
        subst m
        have hprior := priorFrameHashes_segPreN_call hmem_cB hnext_cB prior
        exact donate_body_segment frame (WordsEq.refl _)
          (List.mem_append_left _ (hprior _ hidPre_cB))
          (List.mem_append_left _ (hprior _ hpoolPre_cB))
          (fun h => List.mem_append_right _ (hd0Mem h))
          (fun h => List.mem_append_right _ (hd1Mem h))
          hUnl_u
          (pendingOf_beforeDonate F.start.context hprev hsp_cB hsel_cB)
          (fun tok => creditStatic_zero_of_beforeDonate F u (nodeWorldN u) (nodeWorldN m_body)
            tok hprev hsp_cB hval_cB hsel_cB)
          apart fresh parse rel outcome
      · have hc_in_body : c ∈ Frame.Run.spine m_body.run :=
          quietChain_noCall_in hq_body (spine_mem_of_parentNext hnext_cB hc_cB hceq) (callNode_of_ranCall hran)
        exact quietChain_after_segment code
          (Or.inr (Or.inl ⟨c, hprev, hmem, hran, hnext⟩)) finish
          (fun c' hpc' hc_call => (Option.some.inj (hprev.symm.trans hpc')) ▸ hc_in_body)
          hafter_m fresh parse rel (by rw [hprev]; exact Option.some_ne_none _)
    · have hnc_cB := hc_in_cB n hmem (callNode_of_doneCall hdone)
      by_cases hneq : n = cB
      · subst n
        have hm_eq : m = m_body := segEndN_uniq finish
          (hq_body.segEndN_done hdone hnext_cB hafter_m.isCF)
        subst m
        have hkept := parentNext_done_keeps hdone hnext_cB (Or.inr code)
        have hw_eq : WordsEq (nodeWorldN cB) (nodeWorldN u) := WordsEq.of_kept hkept
        have hprior := priorFrameHashes_segPreN_done hmem_cB hcall_cB prior
        have hseg_eq := segPreN_quiet_step_eq hnext_cB (callNode_hashedAt_none hcall_cB) hle_mu
        exact donate_body_segment frame hw_eq
          (List.mem_append_left _ (hprior _ hidPre_cB))
          (List.mem_append_left _ (hprior _ hpoolPre_cB))
          (fun h => List.mem_append_right _ (hseg_eq ▸ hd0Mem h))
          (fun h => List.mem_append_right _ (hseg_eq ▸ hd1Mem h))
          hUnl_u
          (pendingOf_beforeDonate F.start.context hprev hsp_cB hsel_cB)
          (fun tok => creditStatic_zero_of_beforeDonate F cB (nodeWorldN cB) (nodeWorldN m_body)
            tok hprev hsp_cB hval_cB hsel_cB)
          apart fresh parse rel outcome
      · have hn_in_body : n ∈ Frame.Run.spine m_body.run :=
          quietChain_noCall_in hq_body (spine_mem_of_parentNext hnext_cB hnc_cB hneq) (callNode_of_doneCall hdone)
        exact quietChain_after_segment code
          (Or.inr (Or.inr ⟨hprev, hmem, hdone⟩)) finish
          (fun c' hpc' hc_call => (Option.some.inj (hprev.symm.trans hpc')) ▸ hn_in_body)
          hafter_m fresh parse rel (by rw [hprev]; exact Option.some_ne_none _)

/-- Every finished `PoolManager.donate` frame satisfies `SegmentRulesAt F` when external calls
from `beforeDonate` preserve `Unlocked`. -/
theorem segmentRulesAt_donate_of_callsKeepUnlocked {F : Frame.Run.Node}
    (sel : calldataSelector F.start.context.calldata = 0x234266d7)
    (hKeep : ∀ sp out gas sg w' sub trail,
      beforeSpawn F selBeforeDonate = some sp →
      sp.result = .ok (.success out gas sg w' sub trail) →
      Unlocked (nodeWorldN F) → Unlocked w') :
    SegmentRulesAt F := by
  intro S prev n m G frame finished static sized
  have hsel_eq : calldataSelector F.start.context.calldata = selDonate := sel.trans selDonate_eq.symm
  obtain ⟨_, hUnlocked_F, _, _, _, _, _⟩ := donate_frame_segments frame finished hsel_eq frame.noStateGas
  obtain ⟨_, _, u0, m_body, hupd0, _, _, _, hbranch0, _, _⟩ :=
    donate_updateNode_world_eq frame finished hsel_eq frame.noStateGas
  refine segmentRulesAt_donate_of_unlocked sel (fun u hupd => ?_) S prev n m G
    frame finished static sized
  have hueq : u = u0 := Option.some.inj (hupd.symm.trans hupd0)
  subst u
  rcases hbranch0 with ⟨_, hw_u0, _, _⟩ | ⟨cB, spB, hookOutB, gasB, sgB, subB, trailB,
      hbc_some, _, hsp_cB, _, _, _, _, _, _, hresB, _, _⟩
  · rwa [hw_u0]
  · have hbsp : beforeSpawn F selBeforeDonate = some spB := by
      unfold beforeSpawn; rw [hbc_some]; exact hsp_cB
    exact hKeep spB hookOutB gasB sgB (nodeWorldN u0) subB trailB hbsp hresB hUnlocked_F

end Blanc.V4.Proof
