import Blanc.Composition.Lift.UniswapV4.PositionManager.MulticallData
import Blanc.Composition.Lift.UniswapV4.PositionManager.GasMulticall
import Blanc.Composition.Uniswap.V4.Proof.IntegrityRequestReach

/-!
# H-multi (row B2h): `multicall` delegates exactly its bundled calls

Goal `blanc-uniswap-line-v1`. `PosmMulticallDelegates` (`IntegrityRequestReach.lean`) says that a
frame of the position manager entered with `bundle first second` (`multicall` with the two calls'
data) spawns only children whose call data is `first` or `second`, at every point of the run (the
frame may stop partway). The walk is `MulticallData.multicallFrame`; this module reads the bundle's
layout:

* `bundle_split`: the bundle is a 132-byte head (selector, the array's offset `0x20`, its length
  `2`, the element offsets `0x40` and `0x40 + |e0|`), then `e0` and `e1` (`Lp.abiBytes`).
* `elem_of`: an element the wrapper reads at a length word whose bytes follow is those bytes.
* `bundle_elem0`, `bundle_elem1`: the wrapper's elements `0` and `1` of the bundle are `first` and
  `second`.
* `posmMulticallDelegates`: the statement, with no premise.
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.V4 Blanc.V4.Headline Blanc.Lift
open Blanc.Lift.UniswapV4.PositionManager (cert cert_check t_0000_c0)
open Blanc.Lift.UniswapV4.PositionManager.MulticallData (elem elemPtr multicallFrame)
open Blanc.Lift.UniswapV4.PositionManager.GasMulticall (bytes_window_skip bytes_window_all)

/-- A window of exactly the middle list's length, at its start. -/
theorem window_mid (A W B : Bytes) : (A ++ (W ++ B)).sliceD A.length W.length 0 = W := by
  have skip := bytes_window_skip A (W ++ B) 0 W.length 0
  rw [Nat.add_zero] at skip
  rw [skip, Blanc.Lift.bytes_window_left (Nat.le_of_eq (Nat.zero_add _)) 0, bytes_window_all]

/-- A list's window after a given prefix. -/
theorem window_after {cd : Bytes} (A W : Bytes) (h : ∃ B, cd = A ++ (W ++ B)) :
    cd.sliceD A.length W.length 0 = W := by
  obtain ⟨B, rfl⟩ := h
  exact window_mid A W B

/-- The word a `wordOf` reads back as. -/
theorem toU256_wordOf (n : Nat) : Bytes.toU256 (wordOf n) = n.toU256 := U256.toU256_toBytes _

theorem length_wordOf (n : Nat) : (wordOf n).length = 32 := U256.length_toBytes _

/-- The bundle's selector bytes. -/
def selBytes : Bytes := (wordOf selMulticall).drop 28

theorem selBytes_eq : selBytes = [0xac, 0x96, 0x50, 0xd8] := by
  rw [selBytes, show selMulticall = 0xac9650d8 by decide +kernel]
  decide

/-- **The bundle's layout**: a 132-byte head, then the two `Lp.abiBytes` elements. -/
theorem bundle_split (first second : Bytes) :
    bundle first second = selBytes ++ (wordOf 32 ++ (wordOf 2 ++ (wordOf 64 ++
      (wordOf (64 + (Lp.abiBytes first).length) ++ (Lp.abiBytes first ++ Lp.abiBytes second))))) := by
  simp only [bundle, selBytes, List.append_assoc]

theorem selBytes_length : selBytes.length = 4 := by rw [selBytes_eq]; rfl

/-- **An element as the wrapper reads it**: if the relative offset at `68 + 32 i` is `r`, the
length word at `68 + r` is `x`'s length and `x` follows it, then element `i` is `x`. -/
theorem elem_of {cd x : Bytes} {i : U256} (r : Nat) (hr : r < 2 ^ 128) (hx : x.length < 2 ^ 128)
    (hrel : Bytes.toU256 (cd.sliceD ((68 : U256) + i <<< 5).toNat 32 0) = r.toU256)
    (hlen : Bytes.toU256 (cd.sliceD (68 + r) 32 0) = x.length.toU256)
    (hdata : cd.sliceD (68 + r + 32) x.length 0 = x) : elem cd i = x := by
  have h68 : (68 : U256).toNat = 68 := rfl
  have h32 : (32 : U256).toNat = 32 := rfl
  have hr' : r.toU256.toNat = r := U256.toNat_toU256_of_lt (by omega)
  have hp : (elemPtr cd i).toNat = 68 + r := by
    rw [elemPtr, hrel, Blanc.Lift.toNat_add_small (by rw [h68, hr']; omega), h68, hr']
  rw [elem, Blanc.Lift.toNat_add_small (by rw [h32, hp]; omega), h32, hp, hlen,
    U256.toNat_toU256_of_lt (by omega), show 32 + (68 + r) = 68 + r + 32 by omega, hdata]

theorem abiBytes_length_ge (b : Bytes) : b.length + 32 ≤ (Lp.abiBytes b).length := by
  simp only [Lp.abiBytes, List.length_append, length_wordOf]
  omega

/-- The bundle with its head unfolded and its second element's length word exposed. -/
theorem bundle_split2 (first second : Bytes) :
    bundle first second = selBytes ++ (wordOf 32 ++ (wordOf 2 ++ (wordOf 64 ++
      (wordOf (64 + (Lp.abiBytes first).length) ++ (Lp.abiBytes first ++ (wordOf second.length ++
        (second ++ List.replicate ((32 - second.length % 32) % 32) 0))))))) := by
  simp only [bundle_split, Lp.abiBytes, List.append_assoc]

/-- The bundle with its first element's length word exposed. -/
theorem bundle_split1 (first second : Bytes) :
    bundle first second = selBytes ++ (wordOf 32 ++ (wordOf 2 ++ (wordOf 64 ++
      (wordOf (64 + (Lp.abiBytes first).length) ++ (wordOf first.length ++
        (first ++ (List.replicate ((32 - first.length % 32) % 32) 0 ++ Lp.abiBytes second))))))) := by
  simp only [bundle_split, Lp.abiBytes, List.append_assoc]

section

variable (first second : Bytes) (sized : (bundle first second).length < 2 ^ 128)
include sized

private theorem e0_length_lt : (Lp.abiBytes first).length + 132 < 2 ^ 128 := by
  have h := sized
  rw [bundle_split] at h
  simp only [List.length_append, selBytes_length, length_wordOf] at h
  omega

private theorem e1_length_lt : (Lp.abiBytes second).length + 132 < 2 ^ 128 := by
  have h := sized
  rw [bundle_split] at h
  simp only [List.length_append, selBytes_length, length_wordOf] at h
  omega

/-- **Element `0` of the bundle is `first`.** -/
theorem bundle_elem0 : elem (bundle first second) 0 = first := by
  have e0 := e0_length_lt first second sized
  have hf := abiBytes_length_ge first
  refine elem_of 64 (by decide) (by omega) ?_ ?_ ?_
  · have w := window_after (cd := bundle first second) (selBytes ++ (wordOf 32 ++ wordOf 2)) (wordOf 64)
      ⟨_, by simp only [bundle_split, List.append_assoc]; rfl⟩
    simp only [List.length_append, selBytes_length, length_wordOf] at w
    rw [show ((68 : U256) + (0 : U256) <<< 5).toNat = 4 + (32 + 32) by decide, w, toU256_wordOf]
  · have w := window_after (cd := bundle first second) (selBytes ++ (wordOf 32 ++ (wordOf 2 ++
      (wordOf 64 ++ wordOf (64 + (Lp.abiBytes first).length))))) (wordOf first.length)
      ⟨_, by simp only [bundle_split1, List.append_assoc]; rfl⟩
    simp only [List.length_append, selBytes_length, length_wordOf] at w
    rw [show 68 + 64 = 4 + (32 + (32 + (32 + 32))) by rfl, w, toU256_wordOf]
  · have w := window_after (cd := bundle first second) (selBytes ++ (wordOf 32 ++ (wordOf 2 ++
      (wordOf 64 ++ (wordOf (64 + (Lp.abiBytes first).length) ++ wordOf first.length))))) first
      ⟨_, by simp only [bundle_split1, List.append_assoc]; rfl⟩
    simp only [List.length_append, selBytes_length, length_wordOf] at w
    rw [show 68 + 64 + 32 = 4 + (32 + (32 + (32 + (32 + 32)))) by rfl, w]

/-- **Element `1` of the bundle is `second`.** -/
theorem bundle_elem1 : elem (bundle first second) 1 = second := by
  have e0 := e0_length_lt first second sized
  have e1 := e1_length_lt first second sized
  have hs := abiBytes_length_ge second
  refine elem_of (64 + (Lp.abiBytes first).length) (by omega) (by omega) ?_ ?_ ?_
  · have w := window_after (cd := bundle first second) (selBytes ++ (wordOf 32 ++ (wordOf 2 ++
      wordOf 64))) (wordOf (64 + (Lp.abiBytes first).length))
      ⟨_, by simp only [bundle_split, List.append_assoc]; rfl⟩
    simp only [List.length_append, selBytes_length, length_wordOf] at w
    rw [show ((68 : U256) + (1 : U256) <<< 5).toNat = 4 + (32 + (32 + 32)) by decide, w, toU256_wordOf]
  · have w := window_after (cd := bundle first second) (selBytes ++ (wordOf 32 ++ (wordOf 2 ++
      (wordOf 64 ++ (wordOf (64 + (Lp.abiBytes first).length) ++ Lp.abiBytes first)))))
      (wordOf second.length) ⟨_, by simp only [bundle_split2, List.append_assoc]; rfl⟩
    simp only [List.length_append, selBytes_length, length_wordOf] at w
    rw [show 68 + (64 + (Lp.abiBytes first).length) =
      4 + (32 + (32 + (32 + (32 + (Lp.abiBytes first).length)))) by omega, w, toU256_wordOf]
  · have w := window_after (cd := bundle first second) (selBytes ++ (wordOf 32 ++ (wordOf 2 ++
      (wordOf 64 ++ (wordOf (64 + (Lp.abiBytes first).length) ++ (Lp.abiBytes first ++
        wordOf second.length)))))) second ⟨_, by simp only [bundle_split2, List.append_assoc]; rfl⟩
    simp only [List.length_append, selBytes_length, length_wordOf] at w
    rw [show 68 + (64 + (Lp.abiBytes first).length) + 32 =
      4 + (32 + (32 + (32 + (32 + ((Lp.abiBytes first).length + 32))))) by omega, w]

end

/-- **H-multi (row B2h): `multicall` delegates exactly its bundled calls.** A frame of the position
manager entered with `bundle first second` spawns, at any point of its run, only children whose call
data is `first` or `second`. -/
theorem posmMulticallDelegates : PosmMulticallDelegates := by
  intro F frame _ sized first second hcd c s hc spawn
  obtain ⟨tree, found, spine⟩ := lift_prefix_node cert_check frame.code frame.entered.pc
  cases Option.some.inj (found.symm.trans (show cert.prog[0]? = some t_0000_c0 from rfl))
  have memory : F.start.state.memory.ByteEq Memory.empty :=
    frame.entered.memory ▸ Memory.ByteEq.refl _
  have small := sized.1
  rw [hcd] at small
  have split := bundle_split first second
  have long : 4 ≤ F.start.context.calldata.length := by
    rw [hcd, split]
    simp only [List.length_append, selBytes_length]
    omega
  have selector : Bytes.toU256 (F.start.context.calldata.sliceD 0 32 0) >>> (Bytes.toU256 [0xe0]).toNat =
      Bytes.toU256 [0xac, 0x96, 0x50, 0xd8] := by
    rw [hcd, split, ← List.append_assoc, Blanc.Lift.bytes_window_left (by
      simp only [List.length_append, selBytes_length, length_wordOf]; omega), selBytes_eq]
    decide +kernel
  have h4 : Bytes.toU256 (F.start.context.calldata.sliceD 4 32 0) = 0x20 := by
    have w := window_after (cd := bundle first second) selBytes (wordOf 32)
      ⟨_, by simp only [bundle_split]; rfl⟩
    simp only [selBytes_length, length_wordOf] at w
    rw [hcd, w, toU256_wordOf]
    decide
  have h36 : Bytes.toU256 (F.start.context.calldata.sliceD 36 32 0) = 2 := by
    have w := window_after (cd := bundle first second) (selBytes ++ wordOf 32) (wordOf 2)
      ⟨_, by simp only [bundle_split, List.append_assoc]; rfl⟩
    simp only [List.length_append, selBytes_length, length_wordOf] at w
    rw [hcd, show 36 = 4 + 32 by rfl, w, toU256_wordOf]
    decide
  have ahead := multicallFrame (S := fun _ => True)
    (C := fun _ s => s.child.message.context.calldata = first ∨ s.child.message.context.calldata = second)
    frame.noStateGas selector long sized.1 h4 h36 ?_ spine rfl frame.entered.stack memory rfl
  · exact (ahead List.suffix_rfl c hc).2 s spawn
  · intro i lt _ s' data
    rw [hcd] at data
    have hi : i = 0 ∨ i = 1 := by
      rcases (by omega : i.toNat = 0 ∨ i.toNat = 1) with h | h
      · exact Or.inl (U256.toNat_inj _ _ h)
      · exact Or.inr (U256.toNat_inj _ _ h)
    rcases hi with rfl | rfl
    · exact Or.inl (data.trans (bundle_elem0 first second small))
    · exact Or.inr (data.trans (bundle_elem1 first second small))

end Blanc.V4.Proof
