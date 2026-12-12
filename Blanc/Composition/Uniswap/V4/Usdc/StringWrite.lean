import Blanc.Lift.SolcStringWalk
import Blanc.Lift.SolcStringWords
import Blanc.Composition.Uniswap.V4.Usdc.StoreKinds

/-! # Storage classification of the USDC name and symbol assignments -/

namespace Blanc.V4.Usdc

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.SolcStringStore Blanc.V4.Headline

variable {F x : Frame.Run.Node} {p i : Nat} {old len : U256}

/-- The compiler can clear the first word at the hash of a short string.
Any additional word is in the old string's tail. -/
theorem clearIndex (formed : StringWordOk old.toNat) (index : i < (oldCount old).toNat) :
    i = 0 ∨ i < tailWords old.toNat := by
  rw [oldCount_eq] at index
  unfold StringWordOk at formed
  unfold tailWords
  split at index <;> split <;> omega

/-- Express the old endpoint in the units used by the tail separation
lemma. For the short arm the length is decoded from just the low byte. -/
private theorem oldExtent (old : U256) :
    ∃ header : U256, (oldCount old).toNat = tailWords header.toNat := by
  rw [oldCount_eq]
  split
  · refine ⟨Nat.toU256 (old.toNat % 256 + 1), ?_⟩
    rw [U256.toNat_toU256_of_lt (by omega)]
    unfold tailWords
    split <;> omega
  · refine ⟨old, ?_⟩
    unfold tailWords
    split <;> omega

private theorem headerKind (field : p ∈ usdcStringSlots)
    (key : SStoreKey x = Nat.toU256 p) (valid : StringWordOk (SStoreVal x).toNat) :
    UsdcStoreKind F x := by
  simp only [usdcStringSlots, List.mem_cons, List.not_mem_nil, or_false] at field
  have atSlot : (SStoreKey x).toNat = p := by
    rw [key, U256.toNat_toU256_of_lt (by omega)]
  refine .plain ?_ (fun eq => by omega) (fun _ => valid)
  unfold usdcPlainSlots
  omega

private theorem atOffset (key : (SStoreKey x).toNat = p.toU256.toBytes.keccak.toNat + i) :
    (SStoreKey x).toNat = hashSlot (wordOf p) i := by
  change (SStoreKey x).toNat = (p.toU256.toBytes.keccak.toNat + i) % 2 ^ 256
  rw [← key, Nat.mod_eq_of_lt (U256.toNat_lt _)]

/-- All four store forms preserve the proxy wiring and field formats.
This also covers interrupted writes whose new tail is absent from the exit world. -/
theorem stringWrite_kind (field : p ∈ usdcStringSlots) (fits : len.toNat < 2 ^ 255)
    (write : Write p.toU256 old len x) : UsdcStoreKind F x := by
  cases write with
  | short small key data value =>
    apply headerKind field key
    rw [value]
    have low := shortValue_low data len small
    exact .inl ⟨by omega, by omega⟩
  | long large key value =>
    apply headerKind field key
    rw [value, longValue_eq len fits]
    exact stringWordOk_long _ large
  | copy large i bound key =>
    refine .tail p i (1 + (len + len)) field ?_ (atOffset key)
    rw [longValue_eq len fits]
    unfold tailWords
    split <;> omega
  | clear i bound key _ =>
    obtain ⟨header, eq⟩ := oldExtent old
    exact .tail p i header field (by rwa [← eq]) (atOffset key)

/-- The ABI bounds the length and pointer well inside a word. All deployed
string bases have room for the resulting copy loop. -/
theorem stringStores {t : Tags} {c : Cert} {mask : List Bool} {ptr : U256}
    {rest : List U256} {e : Option Frame.Run.Node}
    (entries : Entries t c) (quiet : entriesNoSStore c.prog mask = true)
    (field : p ∈ usdcStringSlots) (length : len.toNat ≤ 2 ^ 32)
    (pointer : ptr.toNat ≤ 2 ^ 32 + 36)
    (hs : SFunc.RunPrefix c x (helper t) e)
    (hst : x.start.state.stack = len :: ptr :: p.toU256 :: rest) :
    StoresToReturn (UsdcStoreKind F) x e := by
  refine stores entries quiet hs hst ?_ (by omega) fun _ => stringWrite_kind field (by omega)
  have room : p.toU256.toBytes.keccak.toNat + 2 ^ 250 ≤ 2 ^ 256 := stringTail_room field
  omega

end Blanc.V4.Usdc
