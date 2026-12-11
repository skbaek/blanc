import Blanc.Uniswap.V4.Usdc.FrameInterface
import Blanc.Chain.AddrWords

/-!
# USDC's seed: its whole storage at the end of block 6,307,509

Goal `blanc-uniswap-line-v1`, the USDC pre-Cancun route, history side. At the end of block
6,307,509 (`usdcSeedBlock`, the block before USDC's first mint) the proxy's storage is exactly
sixteen words (`usdcSeedWords`). Read: the words, each at its full slot number, rebuilt into a
secure trie whose root equals the `storageHash` of USDC's account proof at that block, whose chain
hashes to the block header's state root (Plans `evidence/blanc-uniswap-line-v1/
usdc-earlyseed-20261211/`, `cmp.py`). The match of the roots is what shows that nothing is left
out (`UsdcSeedAt`).

From that reading, at the end of the block:

* no allowance from the manager is recorded (`usdc_seed_no_allowance`), and v1's balances are
  within the total supply, which is zero (`usdc_seed_balances_within`), under USDC's hash premise
  for the listed preimages (`UsdcListedApart usdcSeedPres`, the tree's own form);
* USDC is well-formed for its initializers (`usdc_seed_well_formed`);
* the proxy runs FiatToken v1 and its admin is `usdcAdmin` (`usdc_seed_wired`);
* and the proposed one-reading route's read premise holds with no holders
  (`usdc_seed_storage_read`).

Every hashed slot in the list is checked against Keccak-256 of its preimage by the kernel
(`usdcSeedWords_slots`, `decide +kernel`).
-/

namespace Blanc.V4.Usdc

open Jaune Blanc.Chain Blanc.V4 Blanc.V4.Headline

/-! ## 1. The block and the accounts named in the seed -/

/-- **The seed's block**: 6,307,509, the block before USDC's first mint. The seed is read at its
end. -/
def usdcSeedBlock : Nat := 6307509

/-- FiatToken v1's implementation: the code the proxy ran at the seed. -/
def usdcV1Impl : Address := 0x0882477e7895bdc5cea7cb1552ed914ab157fe56

/-- A minter at the seed, with an allowance of 1,000 USDC (`0x5b61…`). -/
def usdcMinter5b61 : Address := 0x5b6122c109b78c6755486966148c1d70a50a47d7

/-- A minter at the seed, with an allowance of 10,000 USDC (`0x19a9…`). -/
def usdcMinter19a9 : Address := 0x19a932fc5a8320939c3575302a8705147a7f27d8

/-- A minter at the seed, with no allowance (`0xd4c1…`). -/
def usdcMinterD4c1 : Address := 0xd4c1315948125cd20c11c5e9565a3632c1710055

/-- A minter at the seed, with no allowance (`0xe7ab…`). -/
def usdcMinterE7ab : Address := 0xe7ab0dd2a069fa115c0d7878af6fd95ba0f9100a

/-! ## 2. The sixteen words -/

/-- Slot 0, `owner` (Ownable): `0xfcb1…ae3a`. -/
def usdcSeedOwner : Nat × Nat := (0, 0xfcb19e6a322b27c06842a71e8c725399f049ae3a)

/-- Slot 1, `pauser` in the low 160 bits, `paused` (byte 20) clear: `0xf8ac…4d8a`. -/
def usdcSeedPauser : Nat × Nat := (1, 0xf8ac57c67946dfb13bba4fe6bf5176232fd24d8a)

/-- Slot 2, `blacklister`: `0x063d…86b`. -/
def usdcSeedBlacklister : Nat × Nat := (2, 0x63d13783a0a2ce65b1ca00d9e897e6c8b1ec86b)

/-- Slot 4, `name`: the short string `"USD//C"` (length 6, low byte 12). -/
def usdcSeedName : Nat × Nat :=
  (4, 0x5553442f2f43000000000000000000000000000000000000000000000000000c)

/-- Slot 5, `symbol`: the short string `"USDC"` (length 4, low byte 8). -/
def usdcSeedSymbol : Nat × Nat :=
  (5, 0x5553444300000000000000000000000000000000000000000000000000000008)

/-- Slot 6, `decimals`: 6. -/
def usdcSeedDecimals : Nat × Nat := (6, 0x6)

/-- Slot 7, `currency`: the short string `"USD"` (length 3, low byte 6). -/
def usdcSeedCurrency : Nat × Nat :=
  (7, 0x5553440000000000000000000000000000000000000000000000000000000006)

/-- Slot 8, `masterMinter` (`0x166b…ab4f`) in the low 160 bits, `initialized` (byte 20) set. -/
def usdcSeedMasterMinter : Nat × Nat := (8, 0x1166bb3cdf38d4ef4e7252116e272b297cce1ab4f)

/-- The proxy's admin slot (`usdcAdminSlot`): `usdcAdmin`. -/
def usdcSeedAdmin : Nat × Nat :=
  (0x10d6a54a4754c8869d6886b5f5d7fbfa5b4522237ea5c60d11bc4e7a1ff9390b,
    0x807a96288a1a408dbc13de2b1d087d10356395d2)

/-- The proxy's implementation slot (`usdcImplSlot`): FiatToken v1 (`usdcV1Impl`). -/
def usdcSeedImpl : Nat × Nat :=
  (0x7050c9e0f4ca769c69bd3a8ef740bc37934f8e2c036e5a723fd8ee048ed3f8c3,
    0x882477e7895bdc5cea7cb1552ed914ab157fe56)

/-- `minters[0x5b61…]` (the mapping at slot 12): true. -/
def usdcSeedMinters5b61 : Nat × Nat :=
  (0xfd47eb09513781e0b09400272ec80d333acfb6955b206a9cbacdc93277083a97, 0x1)

/-- `minters[0x19a9…]` (the mapping at slot 12): true. -/
def usdcSeedMinters19a9 : Nat × Nat :=
  (0x265f023f11b71747992d6d8e56361f0399fd7772025682d91ce82e0f4c170e51, 0x1)

/-- `minters[0xd4c1…]` (the mapping at slot 12): true. -/
def usdcSeedMintersD4c1 : Nat × Nat :=
  (0x4263da591184f46846d45262491d5cef24acc324bf6f0589bfd27a0db5433629, 0x1)

/-- `minters[0xe7ab…]` (the mapping at slot 12): true. -/
def usdcSeedMintersE7ab : Nat × Nat :=
  (0x826f2c2ac168148f88d99028c670f45fd4e0c3116b7b063a5673a0293cce45f1, 0x1)

/-- `minterAllowed[0x5b61…]` (the mapping at slot 13): 10^9 base units (1,000 USDC). -/
def usdcSeedAllowed5b61 : Nat × Nat :=
  (0x32b7753947022f45f7e0688b341f991c8e85d1f23e876bc362fc31a3fd8cd013, 0x3b9aca00)

/-- `minterAllowed[0x19a9…]` (the mapping at slot 13): 10^10 base units (10,000 USDC). -/
def usdcSeedAllowed19a9 : Nat × Nat :=
  (0x34ae6b4c84a80f18bb239ec491f74c4946d9f5dc60567dd61bdc138b2b72d2f4, 0x2540be400)

/-- **USDC's whole storage at the seed**: the sixteen (slot, value) pairs, each slot its full
number. The eight plain slots 0, 1, 2, 4, 5, 6, 7 and 8, then the eight hashed ones in the order of
their preimages in `usdcSeedPres`. Slot 3 (`blacklisted`), 9 (`balances`), 10 (`allowed`) and 11
(`totalSupply_`) hold nothing. -/
def usdcSeedWords : List (Nat × Nat) :=
  [usdcSeedOwner, usdcSeedPauser, usdcSeedBlacklister, usdcSeedName, usdcSeedSymbol,
    usdcSeedDecimals, usdcSeedCurrency, usdcSeedMasterMinter, usdcSeedAdmin, usdcSeedImpl,
    usdcSeedMinters5b61, usdcSeedMinters19a9, usdcSeedMintersD4c1, usdcSeedMintersE7ab,
    usdcSeedAllowed5b61, usdcSeedAllowed19a9]

/-- **The bytes hashed for the seed's hashed slots**, in the order of `usdcSeedWords`: the proxy's
two slot names, the four `minters` entries (mapping at slot 12) and the two `minterAllowed`
entries (mapping at slot 13). -/
def usdcSeedPres : List Bytes :=
  [usdcAdminSlotName, usdcImplSlotName,
    mapPre (addrWord usdcMinter5b61) 12, mapPre (addrWord usdcMinter19a9) 12,
    mapPre (addrWord usdcMinterD4c1) 12, mapPre (addrWord usdcMinterE7ab) 12,
    mapPre (addrWord usdcMinter5b61) 13, mapPre (addrWord usdcMinter19a9) 13]

/-- **Every slot of the seed is the one its name gives**: the plain slots, then Keccak-256 of each
listed preimage (`keccakN`, equal to `hashSlot pre 0`). Checked by the kernel. -/
theorem usdcSeedWords_slots :
    usdcSeedWords.map Prod.fst = [0, 1, 2, 4, 5, 6, 7, 8] ++ usdcSeedPres.map keccakN := by
  decide +kernel

/-- The proxy's two entries are its named slots, holding v1 and `usdcAdmin`. -/
theorem usdcSeedImpl_eq : usdcSeedImpl = (usdcImplSlot, usdcV1Impl.toNat) := by decide +kernel

/-- The admin entry is the admin slot holding `usdcAdmin`. -/
theorem usdcSeedAdmin_eq : usdcSeedAdmin = (usdcAdminSlot, usdcAdmin.toNat) := by decide +kernel

/-! ## 3. The reader premise -/

/-- **USDC's whole storage at the end of block `S` is the seed's sixteen words.** Read: the
listed words, each at its full slot number, rebuilt into a secure trie whose root equals the
`storageHash` of USDC's account proof against block `S`'s state root.

1. Every storage word of USDC that is not zero is listed, at its slot and with its value.
2. Every listed word holds there. -/
def UsdcSeedAt (hist : History) (S : Nat) : Prop :=
  ∃ kIn : S < hist.runs.length,
    (∀ slot < 2 ^ 256, sload usdc (stateWorld hist.runs[S].post.state) slot ≠ 0 →
      (slot, sload usdc (stateWorld hist.runs[S].post.state) slot) ∈ usdcSeedWords) ∧
    ∀ p ∈ usdcSeedWords, sload usdc (stateWorld hist.runs[S].post.state) p.1 = p.2

/-! ## 4. Facts about the list -/

private theorem hashSlot_zero (x : Bytes) : hashSlot x 0 = keccakN x := by
  unfold hashSlot keccakN
  rw [Nat.add_zero, Nat.mod_eq_of_lt (U256.toNat_lt _)]

private theorem mapPre_length (a : Address) (b : Nat) : (mapPre (addrWord a) b).length = 64 := by
  rw [mapPre, List.length_append, addrWord_length, wordOf, U256.length_toBytes]

private theorem mapPre_wordOf {a a' : Address} {b c : Nat}
    (h : mapPre (addrWord a) b = mapPre (addrWord a') c) : wordOf b = wordOf c := by
  unfold mapPre at h
  exact (List.append_inj h (by rw [addrWord_length, addrWord_length])).2

private theorem adminName_length : usdcAdminSlotName.length = 26 := by decide +kernel

private theorem implName_length : usdcImplSlotName.length = 35 := by decide +kernel

/-- No account's balance preimage (the mapping at slot 9) is a listed preimage. -/
theorem balancePre_not_seed (a : Address) : mapPre (addrWord a) 9 ∉ usdcSeedPres := by
  have h12 : wordOf 9 ≠ wordOf 12 := by decide +kernel
  have h13 : wordOf 9 ≠ wordOf 13 := by decide +kernel
  simp only [usdcSeedPres, List.mem_cons, List.not_mem_nil, or_false, not_or]
  refine ⟨fun h => ?_, fun h => ?_, fun h => h12 (mapPre_wordOf h), fun h => h12 (mapPre_wordOf h),
    fun h => h12 (mapPre_wordOf h), fun h => h12 (mapPre_wordOf h),
    fun h => h13 (mapPre_wordOf h), fun h => h13 (mapPre_wordOf h)⟩
  · have := congrArg List.length h; rw [mapPre_length, adminName_length] at this; omega
  · have := congrArg List.length h; rw [mapPre_length, implName_length] at this; omega

/-- No allowance preimage of the manager (to any spender) is a listed preimage: its base,
Keccak-256 of the manager's word and 10, is neither 12 nor 13 (computed by the kernel). -/
theorem allowancePre_not_seed (spender : Address) : usdcAllowancePre manager spender ∉ usdcSeedPres := by
  have h12 : wordOf (hashSlot (mapPre (addrWord manager) 10) 0) ≠ wordOf 12 := by decide +kernel
  have h13 : wordOf (hashSlot (mapPre (addrWord manager) 10) 0) ≠ wordOf 13 := by decide +kernel
  unfold usdcAllowancePre
  simp only [usdcSeedPres, List.mem_cons, List.not_mem_nil, or_false, not_or]
  refine ⟨fun h => ?_, fun h => ?_, fun h => h12 (mapPre_wordOf h), fun h => h12 (mapPre_wordOf h),
    fun h => h12 (mapPre_wordOf h), fun h => h12 (mapPre_wordOf h),
    fun h => h13 (mapPre_wordOf h), fun h => h13 (mapPre_wordOf h)⟩
  · have := congrArg List.length h; rw [mapPre_length, adminName_length] at this; omega
  · have := congrArg List.length h; rw [mapPre_length, implName_length] at this; omega

/-- **A preimage kept apart from the listed ones names no listed slot.** If `q` is not listed and
`SlotsApart` holds for the listed preimages with `q`, Keccak-256 of `q` is no slot of the seed: it
is above the plain slots, and more than 8 slots from every listed hash. -/
theorem keccakN_not_seed {q : Bytes} (hq : q ∉ usdcSeedPres)
    (apart : SlotsApart usdcPlainSlots (usdcSeedPres ++ [q])) :
    keccakN q ∉ usdcSeedWords.map Prod.fst := by
  rw [usdcSeedWords_slots]
  intro hm
  have hqm : q ∈ usdcSeedPres ++ [q] := List.mem_append_right _ (List.mem_singleton_self _)
  rcases List.mem_append.1 hm with h | h
  · have hlo := (apart.2 q hqm).1
    simp only [usdcPlainSlots] at hlo
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    omega
  · obtain ⟨p, hp, hpq⟩ := List.mem_map.1 h
    have hne : p ≠ q := fun e => hq (e ▸ hp)
    have hd := apart.1 p (List.mem_append_left _ hp) q hqm hne
    rw [hpq] at hd
    rw [slotDistance, Nat.sub_self, max_self] at hd
    exact (by decide : ¬ 8 < 0) hd

/-- **Under the seed, a word kept apart from the listed ones is zero.** -/
theorem UsdcSeedAt.word_zero {hist : History} {S : Nat} (seed : UsdcSeedAt hist S)
    (kIn : S < hist.runs.length) {q : Bytes} (hq : q ∉ usdcSeedPres)
    (apart : SlotsApart usdcPlainSlots (usdcSeedPres ++ [q])) :
    sload usdc (stateWorld hist.runs[S].post.state) (hashSlot q 0) = 0 := by
  obtain ⟨_, listed, _⟩ := seed
  rw [hashSlot_zero]
  by_contra hne
  have hlt : keccakN q < 2 ^ 256 := by
    have := (apart.2 q (List.mem_append_right _ (List.mem_singleton_self _))).2
    omega
  exact keccakN_not_seed hq apart (List.mem_map.2 ⟨_, listed _ hlt hne, rfl⟩)

/-- Under the seed, a listed word holds its value. -/
private theorem UsdcSeedAt.holds {hist : History} {S : Nat} (seed : UsdcSeedAt hist S)
    (kIn : S < hist.runs.length) {p : Nat × Nat} (hp : p ∈ usdcSeedWords) :
    sload usdc (stateWorld hist.runs[S].post.state) p.1 = p.2 := by
  obtain ⟨_, _, holds⟩ := seed
  exact holds p hp

/-- **Under the seed, the total supply (slot 11) is zero.** -/
theorem usdc_seed_supply {hist : History} {S : Nat} (seed : UsdcSeedAt hist S)
    (kIn : S < hist.runs.length) : sload usdc (stateWorld hist.runs[S].post.state) 11 = 0 := by
  obtain ⟨_, listed, _⟩ := seed
  by_contra hne
  have h11 : (11 : Nat) ∉ usdcSeedWords.map Prod.fst := by decide +kernel
  exact h11 (List.mem_map.2 ⟨_, listed 11 (by decide) hne, rfl⟩)

/-! ## 5. The theorems from the seed -/

/-- **At the end of block `S` USDC records no allowance from the manager**, from the seed and
USDC's hash premise for the listed preimages (`UsdcListedApart usdcSeedPres`; only its second
half is used: each manager allowance preimage, with the eight listed ones, is `SlotsApart`). -/
theorem usdc_seed_no_allowance (hist : History) (S : Nat) (seed : UsdcSeedAt hist S)
    (apart : UsdcListedApart usdcSeedPres) : NoAllowanceAt usdcBook hist S := by
  intro kIn spender
  exact seed.word_zero kIn (allowancePre_not_seed spender) (apart.2 spender)

/-- **At the end of block `S` v1's balances are within the total supply**, which is zero: no
account holds a balance. From the seed and USDC's hash premise for the listed preimages
(`UsdcListedApart usdcSeedPres`; only its first half is used: each account's balance preimage,
with the eight listed ones, is `SlotsApart`). -/
theorem usdc_seed_balances_within (hist : History) (S : Nat) (seed : UsdcSeedAt hist S)
    (apart : UsdcListedApart usdcSeedPres) (kIn : S < hist.runs.length) :
    BalancesWithin (usdcTokenOf .v1) (stateWorld hist.runs[S].post.state)
      (sload usdc (stateWorld hist.runs[S].post.state) 11) := by
  refine ⟨∅, fun a _ => ?_, by rw [Finset.sum_empty]; exact Nat.zero_le _⟩
  exact seed.word_zero kIn (balancePre_not_seed a) (apart.1 a)

/-- **At the end of block `S` USDC is well-formed for its initializers**, from the seed alone:
`initialized` is set in slot 8, and `name`, `symbol` and `currency` are short strings. -/
theorem usdc_seed_well_formed (hist : History) (S : Nat) (seed : UsdcSeedAt hist S)
    (kIn : S < hist.runs.length) : UsdcFrameWellFormed (stateWorld hist.runs[S].post.state) := by
  have h8 := seed.holds kIn (p := usdcSeedMasterMinter) (by decide +kernel)
  have h4 := seed.holds kIn (p := usdcSeedName) (by decide +kernel)
  have h5 := seed.holds kIn (p := usdcSeedSymbol) (by decide +kernel)
  have h7 := seed.holds kIn (p := usdcSeedCurrency) (by decide +kernel)
  simp only [usdcSeedMasterMinter, usdcSeedName, usdcSeedSymbol, usdcSeedCurrency] at h8 h4 h5 h7
  unfold UsdcFrameWellFormed StringWordOk
  rw [h8, h4, h5, h7]
  decide

/-- **At the end of block `S` the proxy runs FiatToken v1 and its admin is `usdcAdmin`**
(`0x807a96288a1a408dbc13de2b1d087d10356395d2`), from the seed alone. -/
theorem usdc_seed_wired (hist : History) (S : Nat) (seed : UsdcSeedAt hist S)
    (kIn : S < hist.runs.length) :
    sload usdc (stateWorld hist.runs[S].post.state) usdcImplSlot = usdcV1Impl.toNat ∧
      sload usdc (stateWorld hist.runs[S].post.state) usdcAdminSlot = usdcAdmin.toNat := by
  have hi := seed.holds kIn (p := usdcSeedImpl) (by decide +kernel)
  have ha := seed.holds kIn (p := usdcSeedAdmin) (by decide +kernel)
  rw [usdcSeedImpl_eq] at hi
  rw [usdcSeedAdmin_eq] at ha
  exact ⟨hi, ha⟩

/-- **The seed is a reading for the proposed one-reading route** (`UsdcStorageReadAt`), with the
listed preimages `usdcSeedPres` and no holders: every word that is not zero is at a plain slot or
at a listed hash, no manager allowance preimage is listed, no balance preimage is listed, and the
empty sum is within the supply. No hash premise. -/
theorem usdc_seed_storage_read (hist : History) (S : Nat) (seed : UsdcSeedAt hist S) :
    UsdcStorageReadAt hist S usdcSeedPres ∅ := by
  obtain ⟨kIn, listed, _⟩ := seed
  refine ⟨kIn, fun slot hlt hne => ?_, allowancePre_not_seed, fun a h => absurd h (balancePre_not_seed a),
    by rw [Finset.sum_empty]; exact Nat.zero_le _⟩
  have hm : slot ∈ usdcSeedWords.map Prod.fst := List.mem_map.2 ⟨_, listed slot hlt hne, rfl⟩
  rw [usdcSeedWords_slots] at hm
  rcases List.mem_append.1 hm with h | h
  · left
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    simp only [usdcPlainSlots]
    omega
  · right
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h
    exact ⟨p, hp, rfl⟩

end Blanc.V4.Usdc
