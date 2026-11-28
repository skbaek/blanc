import Blanc.Uniswap.V4.RetypeRef

/-!
# The retyped statements mean what the reviewed ones meant (temporary, not delivered)

Each of the five v4 statements, retyped (episode `mac-uni-retype-20261128`), is equivalent to its
reviewed form (`Blanc.V4Ref`, the verbatim copy at Blanc `20b29e5f`).

What is definitional: every layout reader on a typed key or position is the raw reader on its
projection (`PoolKey.toRef`, `Pos.toRef`: the fields' values), so `claim`, `Pos.readPre`, the
preimages, `tickInfo`, `feeGrowthInsideAt`, `pendingAmount`, `unposted` and `credits` agree with
their reference copies by `rfl` (the kernel checks each); `ManagerRooted` and `HashesApart` are
one-line abbreviations of the reviewed premises.

What needs a lemma: lists with `Nodup` against `Finset`s (the obligations' sums and the hash
premise's listed preimages, which the premise reads by membership only); `InRange` raw records
against typed ones (`keyOfRef`, `posOfRef`, injective on in-width records); `c ≠ 0` against
`Token`; `Fin 2` against `Side`; `lo < hi` with `IsTick` against `TickRange`; and `U256` addition
against `Nat` addition modulo `2^256` (`growth_iff`, using that the fee growth inside, a wrapping
subtraction, is below `2^256`).
-/

namespace Blanc.RetypeEquiv

open Jaune Blanc.Chain Blanc.V4

/-! ### Typed records and raw records -/

/-- A typed key's raw record: its fields' values. -/
def PoolKey.toRef (k : PoolKey) : V4Ref.PoolKey :=
  ⟨k.currency0, k.currency1, k.fee.val, k.tickSpacing.val, k.hooks⟩

/-- A typed position's raw record. -/
def Pos.toRef (x : Pos) : V4Ref.Pos := ⟨PoolKey.toRef x.key, x.owner, x.lo.val, x.hi.val, x.salt.toNat⟩

/-- An in-width raw key, typed. -/
def keyOfRef (k : V4Ref.PoolKey) (h : k.InRange) : PoolKey :=
  ⟨k.currency0, k.currency1, ⟨k.fee, h.1⟩, ⟨k.tickSpacing, h.2⟩, k.hooks⟩

/-- An in-width raw position, typed. -/
def posOfRef (x : V4Ref.Pos) (h : x.InRange) : Pos :=
  ⟨keyOfRef x.key h.1, x.owner, ⟨x.lo, h.2.1⟩, ⟨x.hi, h.2.2.1⟩, Nat.toU256 x.salt⟩

theorem keyOfRef_toRef (k : V4Ref.PoolKey) (h : k.InRange) : PoolKey.toRef (keyOfRef k h) = k := rfl

theorem posOfRef_toRef (x : V4Ref.Pos) (h : x.InRange) : Pos.toRef (posOfRef x h) = x := by
  obtain ⟨k, o, lo, hi, s⟩ := x
  show (⟨PoolKey.toRef (keyOfRef k h.1), o, lo, hi, (Nat.toU256 s).toNat⟩ : V4Ref.Pos) = ⟨k, o, lo, hi, s⟩
  rw [keyOfRef_toRef, U256.toNat_toU256_of_lt h.2.2.2]

theorem toRef_inRange (x : Pos) : (Pos.toRef x).InRange :=
  ⟨⟨x.key.fee.isLt, x.key.tickSpacing.2⟩, x.lo.2, x.hi.2, U256.toNat_lt _⟩

theorem keyToRef_inRange (k : PoolKey) : (PoolKey.toRef k).InRange := ⟨k.fee.isLt, k.tickSpacing.2⟩

theorem PoolKey.toRef_injective : Function.Injective PoolKey.toRef := by
  rintro ⟨a0, a1, af, ats, ah⟩ ⟨b0, b1, bf, bts, bh⟩ h
  simp only [PoolKey.toRef, V4Ref.PoolKey.mk.injEq] at h
  obtain ⟨h0, h1, hf, ht, hh⟩ := h
  subst h0 h1 hh
  rw [Fin.ext hf, Subtype.ext ht]

theorem Pos.toRef_injective : Function.Injective Pos.toRef := by
  rintro ⟨ak, ao, al, ahi, asl⟩ ⟨bk, bo, bl, bhi, bsl⟩ h
  simp only [Pos.toRef, V4Ref.Pos.mk.injEq] at h
  obtain ⟨hk, ho, hl, hh, hs⟩ := h
  subst ho
  rw [PoolKey.toRef_injective hk, Subtype.ext hl, Subtype.ext hh, U256.toNat_inj _ _ hs]

/-! ### The readers agree (definitional) -/

theorem claim_toRef (w : World) (c : Address) (x : Pos) : V4Ref.claim w c (Pos.toRef x) = claim w c x := rfl

theorem readPre_toRef (x : Pos) : V4Ref.Pos.readPre (Pos.toRef x) = x.readPre := rfl

theorem unposted_eq (hist : History) (tok : Address) (bal : World → Nat) (p q : hist.Place) (c : Address) :
    V4Ref.unposted hist tok bal p q c = unposted hist tok bal p q c := rfl

theorem credits_toRef (hist : History) (key : PoolKey) (side : Side) (p r₁ r₂ : hist.Place) :
    V4Ref.credits hist (PoolKey.toRef key) side.idx p r₁ r₂ = credits hist key side p r₁ r₂ := rfl

theorem feeGrowthInside_toRef (w : World) (key : PoolKey) (i : Fin 2) (lo hi : Int) :
    V4Ref.feeGrowthInside w (PoolKey.toRef key) i lo hi = feeGrowthInsideAt w key i lo hi := rfl

/-! ### Sides -/

/-- The side with index `i`. -/
def sideOf (i : Fin 2) : Side := if i = 0 then .token0 else .token1

theorem sideOf_idx (i : Fin 2) : (sideOf i).idx = i := by
  match i with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl
  | ⟨n + 2, h⟩ => exact absurd h (by omega)

/-! ### The hash premise reads its listed preimages by membership -/

theorem slotsApart_congr {m : Address} {consts : List Bytes} {fixed : Nat} {hist : History}
    {p q : hist.Place} {L L' : List Bytes} (h : ∀ x, x ∈ L ↔ x ∈ L') :
    SlotsApart m consts fixed hist p q L → SlotsApart m consts fixed hist p q L' := by
  unfold SlotsApart
  intro ⟨h1, h2⟩
  have hP : ∀ x, x ∈ spanPre m hist p q ++ L' ++ consts → x ∈ spanPre m hist p q ++ L ++ consts := by
    intro x hx
    simp only [List.mem_append] at hx ⊢
    rcases hx with (hx | hx) | hx
    · exact Or.inl (Or.inl hx)
    · exact Or.inl (Or.inr ((h x).2 hx))
    · exact Or.inr hx
  exact ⟨fun x hx y hy i hi j hj he => h1 x (hP x hx) y (hP y hy) i hi j hj he,
    fun x hx i hi n hn => h2 x (hP x hx) i hi n hn⟩

/-- The listed preimages agree whenever the holder lists and the position lists agree. -/
theorem listed_mem (c : Address) {H : List Address} {Fh : Finset Address} (hh : ∀ a, a ∈ H ↔ a ∈ Fh)
    {L : List V4Ref.Pos} {Fp : Finset Pos} (hp : ∀ a, a ∈ L ↔ ∃ y ∈ Fp, Pos.toRef y = a) (x : Bytes) :
    x ∈ V4Ref.listedPre c H L ↔ x ∈ listedPre c Fh Fp := by
  unfold V4Ref.listedPre listedPre
  simp only [List.mem_cons, List.mem_append, List.mem_flatMap, Finset.mem_insert, Finset.mem_union,
    Finset.mem_biUnion, Finset.mem_singleton, List.mem_toFinset, List.not_mem_nil,
    or_false, or_assoc, hh]
  apply or_congr_right
  apply or_congr_right
  constructor
  · rintro ⟨a, ha, hx⟩
    obtain ⟨y, hy, rfl⟩ := (hp a).1 ha
    exact ⟨y, hy, hx⟩
  · rintro ⟨y, hy, hx⟩
    exact ⟨Pos.toRef y, (hp _).2 ⟨y, hy, rfl⟩, hx⟩

theorem hashes_of_slots {hist : History} {p q : hist.Place} {L : List Bytes} {F : Finset Bytes}
    (h : ∀ x, x ∈ L ↔ x ∈ F) (hs : SlotsApart manager constantPres plainSlots hist p q L) :
    HashesApart hist p q F :=
  slotsApart_congr (fun x => (h x).trans Finset.mem_toList.symm) hs

theorem slots_of_hashes {hist : History} {p q : hist.Place} {L : List Bytes} {F : Finset Bytes}
    (h : ∀ x, x ∈ L ↔ x ∈ F) (hs : HashesApart hist p q F) :
    SlotsApart manager constantPres plainSlots hist p q L :=
  slotsApart_congr (fun x => Finset.mem_toList.trans (h x).symm) hs

/-! ### Lists against sets -/

/-- From sets: the lists are the sets' elements, the positions projected. -/
theorem obligations_toList (w : World) (c : Address) (Fh : Finset Address) (Fp : Finset Pos) :
    V4Ref.obligations w c Fh.toList (Fp.toList.map Pos.toRef) = obligations w c Fh Fp := by
  unfold V4Ref.obligations obligations
  rw [List.map_map, Finset.sum_map_toList]
  have : V4Ref.claim w c ∘ Pos.toRef = claim w c := rfl
  rw [this, Finset.sum_map_toList]

theorem mem_toList_map (Fp : Finset Pos) (a : V4Ref.Pos) :
    a ∈ Fp.toList.map Pos.toRef ↔ ∃ y ∈ Fp, Pos.toRef y = a := by
  simp only [List.mem_map, Finset.mem_toList]

theorem sum_pmap_claim (w : World) (c : Address) :
    ∀ (l : List V4Ref.Pos) (H : ∀ x ∈ l, x.InRange),
      ((l.pmap posOfRef H).map (claim w c)).sum = (l.map (V4Ref.claim w c)).sum
  | [], _ => rfl
  | x :: l, H => by
    simp only [List.pmap, List.map_cons, List.sum_cons]
    rw [sum_pmap_claim w c l, ← claim_toRef, posOfRef_toRef]

theorem pmap_nodup {l : List V4Ref.Pos} (H : ∀ x ∈ l, x.InRange) (hl : l.Nodup) :
    (l.pmap posOfRef H).Nodup :=
  List.Nodup.pmap (fun a ha b hb he => by rw [← posOfRef_toRef a ha, ← posOfRef_toRef b hb, he]) hl

/-- From lists: the sets are the lists' elements, the positions typed. -/
theorem obligations_toFinset (w : World) (c : Address) {H : List Address} (hH : H.Nodup)
    {L : List V4Ref.Pos} (hin : ∀ x ∈ L, x.InRange) (hL : L.Nodup) :
    obligations w c H.toFinset (L.pmap posOfRef hin).toFinset = V4Ref.obligations w c H L := by
  unfold obligations V4Ref.obligations
  rw [List.sum_toFinset _ hH, List.sum_toFinset _ (pmap_nodup hin hL), sum_pmap_claim]

theorem mem_pmap_toFinset {L : List V4Ref.Pos} (hin : ∀ x ∈ L, x.InRange) (a : V4Ref.Pos) :
    a ∈ L ↔ ∃ y ∈ (L.pmap posOfRef hin).toFinset, Pos.toRef y = a := by
  constructor
  · intro ha
    exact ⟨posOfRef a (hin a ha), List.mem_toFinset.mpr (List.mem_pmap.mpr ⟨a, ha, rfl⟩),
      posOfRef_toRef a _⟩
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨b, hb, rfl⟩ := List.mem_pmap.mp (List.mem_toFinset.mp hy)
    rw [posOfRef_toRef]
    exact hb

/-! ### `U256` against `Nat` modulo `2^256` -/

theorem feeGrowthInsideAt_lt (w : World) (k : PoolKey) (i : Fin 2) (lo hi : Int) :
    feeGrowthInsideAt w k i lo hi < 2 ^ 256 := by
  unfold feeGrowthInsideAt Blanc.CL.getFeeGrowthInside Blanc.CL.subW
  split
  · exact Blanc.CL.wrapU_lt 256 _
  · split
    · exact Blanc.CL.wrapU_lt 256 _
    · exact Blanc.CL.wrapU_lt 256 _

theorem growth_iff (F₁ F₂ S : Nat) (h₂ : F₂ < 2 ^ 256) :
    Nat.toU256 F₂ = Nat.toU256 F₁ + Nat.toU256 S ↔ F₂ = (F₁ + S) % 2 ^ 256 := by
  have key : (Nat.toU256 F₁ + Nat.toU256 S).toNat = (F₁ + S) % 2 ^ 256 := by
    rw [U256.toNat_add, U256.toNat_toU256, U256.toNat_toU256, Nat.lowBits_eq, Nat.lowBits_eq,
      Nat.lowBits_eq, ← Nat.add_mod]
  constructor
  · intro h
    have h' := congrArg U256.toNat h
    rw [key, U256.toNat_toU256_of_lt h₂] at h'
    exact h'
  · intro h
    apply U256.toNat_inj
    rw [key, U256.toNat_toU256_of_lt h₂]
    exact h

/-! ### The five equivalences -/

/-- F4 for a token. -/
theorem v4_solvent_iff : Blanc.V4.v4_solvent ↔ V4Ref.v4_solvent := by
  constructor
  · intro h hist c R hc p q hr hle hobs hlk hhon H hH L hin hL hs
    have hm := listed_mem c (fun a => (List.mem_toFinset (l := H) (a := a)).symm) (mem_pmap_toFinset hin)
    have := h hist ⟨c, hc⟩ R p q hr hle hobs hlk hhon H.toFinset (L.pmap posOfRef hin).toFinset
      (hashes_of_slots hm hs)
    rw [obligations_toFinset _ _ hH hin hL] at this
    exact this
  · intro h hist c R p q hr hle hobs hlk hhon Fh Fp hs
    have hm := listed_mem c.addr (fun a => (Finset.mem_toList (s := Fh) (a := a))) (mem_toList_map Fp)
    have := h hist c.addr R c.addr_ne_zero p q hr hle hobs hlk hhon Fh.toList (Finset.nodup_toList Fh)
      (Fp.toList.map Pos.toRef) (fun x hx => by obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx; exact toRef_inRange y)
      ((Finset.nodup_toList Fp).map Pos.toRef_injective) (slots_of_hashes hm hs)
    rw [obligations_toList] at this
    exact this

/-- F4 for native ether. -/
theorem v4_solvent_ether_iff : Blanc.V4.v4_solvent_ether ↔ V4Ref.v4_solvent_ether := by
  constructor
  · intro h hist p q hr hle hobs hlk heth H hH L hin hL hs
    have hm := listed_mem 0 (fun a => (List.mem_toFinset (l := H) (a := a)).symm) (mem_pmap_toFinset hin)
    have := h hist p q hr hle hobs hlk heth H.toFinset (L.pmap posOfRef hin).toFinset
      (hashes_of_slots hm hs)
    rw [obligations_toFinset _ _ hH hin hL] at this
    exact this
  · intro h hist p q hr hle hobs hlk heth Fh Fp hs
    have hm := listed_mem 0 (fun a => (Finset.mem_toList (s := Fh) (a := a))) (mem_toList_map Fp)
    have := h hist p q hr hle hobs hlk heth Fh.toList (Finset.nodup_toList Fh)
      (Fp.toList.map Pos.toRef) (fun x hx => by obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx; exact toRef_inRange y)
      ((Finset.nodup_toList Fp).map Pos.toRef_injective) (slots_of_hashes hm hs)
    rw [obligations_toList] at this
    exact this

theorem backedToken_iff (hist : History) {c : Address} (R : Token.Reader c) (p q : hist.Place)
    (Fh : Finset Address) (Fp : Finset Pos) (H : List Address) (L : List V4Ref.Pos)
    (hob : ∀ w, obligations w c Fh Fp = V4Ref.obligations w c H L) :
    BackedToken hist R p q Fh Fp ↔ V4Ref.BackedToken hist R p q H L := by
  simp only [BackedToken, V4Ref.BackedToken, hob, unposted_eq]

theorem backedEther_iff (hist : History) (p q : hist.Place)
    (Fh : Finset Address) (Fp : Finset Pos) (H : List Address) (L : List V4Ref.Pos)
    (hob : ∀ w, obligations w 0 Fh Fp = V4Ref.obligations w 0 H L) :
    BackedEther hist p q Fh Fp ↔ V4Ref.BackedEther hist p q H L := by
  simp only [BackedEther, V4Ref.BackedEther, hob, unposted_eq]

/-- F3 for a token. -/
theorem v4_ledger_token_iff : Blanc.V4.v4_ledger_token ↔ V4Ref.v4_ledger_token := by
  constructor
  · intro h hist c R hc p q hr hle hnm hhon H hH L hin hL hs
    have hm := listed_mem c (fun a => (List.mem_toFinset (l := H) (a := a)).symm) (mem_pmap_toFinset hin)
    exact (backedToken_iff hist R p q _ _ H L (fun w => obligations_toFinset w c hH hin hL)).1
      (h hist ⟨c, hc⟩ R p q hr hle hnm hhon H.toFinset (L.pmap posOfRef hin).toFinset (hashes_of_slots hm hs))
  · intro h hist c R p q hr hle hnm hhon Fh Fp hs
    have hm := listed_mem c.addr (fun a => (Finset.mem_toList (s := Fh) (a := a))) (mem_toList_map Fp)
    exact (backedToken_iff hist R p q Fh Fp _ _ (fun w => (obligations_toList w c.addr Fh Fp).symm)).2
      (h hist c.addr R c.addr_ne_zero p q hr hle hnm hhon Fh.toList (Finset.nodup_toList Fh)
        (Fp.toList.map Pos.toRef) (fun x hx => by obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx; exact toRef_inRange y)
        ((Finset.nodup_toList Fp).map Pos.toRef_injective) (slots_of_hashes hm hs))

/-- F3 for native ether. -/
theorem v4_ledger_ether_iff : Blanc.V4.v4_ledger_ether ↔ V4Ref.v4_ledger_ether := by
  constructor
  · intro h hist p q hr hle hnm heth H hH L hin hL hs
    have hm := listed_mem 0 (fun a => (List.mem_toFinset (l := H) (a := a)).symm) (mem_pmap_toFinset hin)
    exact (backedEther_iff hist p q _ _ H L (fun w => obligations_toFinset w 0 hH hin hL)).1
      (h hist p q hr hle hnm heth H.toFinset (L.pmap posOfRef hin).toFinset (hashes_of_slots hm hs))
  · intro h hist p q hr hle hnm heth Fh Fp hs
    have hm := listed_mem 0 (fun a => (Finset.mem_toList (s := Fh) (a := a))) (mem_toList_map Fp)
    exact (backedEther_iff hist p q Fh Fp _ _ (fun w => (obligations_toList w 0 Fh Fp).symm)).2
      (h hist p q hr hle hnm heth Fh.toList (Finset.nodup_toList Fh)
        (Fp.toList.map Pos.toRef) (fun x hx => by obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx; exact toRef_inRange y)
        ((Finset.nodup_toList Fp).map Pos.toRef_injective) (slots_of_hashes hm hs))

/-- The fee equation's filter reads the same ticks. -/
theorem credited_eq (r : TickRange) (cs : List Credit) :
    ((cs.filter fun c => decide (r.Contains c.tick)).map (·.growth)).sum =
      ((cs.filter fun c => decide ((r.lo : Int) ≤ c.tick ∧ c.tick < (r.hi : Int))).map (·.growth)).sum := by
  have : (fun c : Credit => decide (r.Contains c.tick)) =
      fun c => decide ((r.lo : Int) ≤ c.tick ∧ c.tick < (r.hi : Int)) :=
    funext fun c => decide_eq_decide.mpr Iff.rfl
  rw [this]

/-- The fee accrual's listed preimages. -/
theorem fee_listed_mem (key : PoolKey) (r : TickRange) (x : Bytes) :
    x ∈ [V4Ref.PoolKey.idPre (PoolKey.toRef key), V4Ref.poolPre (PoolKey.toRef key),
        V4Ref.tickPre (PoolKey.toRef key) r.lo, V4Ref.tickPre (PoolKey.toRef key) r.hi] ↔
      x ∈ ({key.idPre, poolPre key, tickPre key r.lo, tickPre key r.hi} : Finset Bytes) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert,
    Finset.mem_singleton]
  exact Iff.rfl

/-- F11. -/
theorem v4_fees_accrue_iff : Blanc.V4.v4_fees_accrue ↔ V4Ref.v4_fees_accrue := by
  constructor
  · intro h hist key lo hi i p r₁ r₂ hr h1 h2 o1 o2 hk hlo hhi hlt hti hs
    let r : TickRange := ⟨⟨lo, hlo⟩, ⟨hi, hhi⟩, hlt⟩
    obtain ⟨cs, hcs, heq⟩ := h hist (keyOfRef key hk) r (sideOf i) p r₁ r₂ hr h1 h2 o1 o2 hti
      (hashes_of_slots (fee_listed_mem (keyOfRef key hk) r) hs)
    refine ⟨cs, ?_, ?_⟩
    · rw [← credits_toRef, sideOf_idx] at hcs
      exact hcs
    · unfold feeGrowthInside at heq
      rw [credited_eq, growth_iff _ _ _ (feeGrowthInsideAt_lt _ _ _ _ _), sideOf_idx] at heq
      exact heq
  · intro h hist key r side p r₁ r₂ hr h1 h2 o1 o2 hti hs
    obtain ⟨cs, hcs, heq⟩ := h hist (PoolKey.toRef key) r.lo r.hi side.idx p r₁ r₂ hr h1 h2 o1 o2
      (keyToRef_inRange key) r.lo.2 r.hi.2 r.lo_lt_hi hti
      (slots_of_hashes (fee_listed_mem key r) hs)
    refine ⟨cs, ?_, ?_⟩
    · rw [credits_toRef] at hcs
      exact hcs
    · unfold feeGrowthInside
      rw [credited_eq, growth_iff _ _ _ (feeGrowthInsideAt_lt _ _ _ _ _)]
      exact heq

end Blanc.RetypeEquiv
