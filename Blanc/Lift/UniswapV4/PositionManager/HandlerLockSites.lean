import Blanc.Lift.UniswapV4.PositionManager.CallSites

/-! # Where the position manager reads the lock

Row B2f of goal `blanc-uniswap-line-v1`. The deployed position manager has twelve `TLOAD`
instruction starts (`tloadSites`), all of the lock word: the two `isNotLocked` checks, the
`msgSender()` view, and the nine reads inside the action handlers. A handler's read is followed by
the push of its `onlyIfApproved` call's return address, which names it: a `TLOAD` at an instruction
start followed by `PUSH2 0x41f1` is the burn's read at `0x41e7` (`burn_tload_site`). A walk that
passes the two instructions in turn learns the read's program counter from them, without tracking
program counters from the handler's entry.
-/

namespace Blanc.Lift.UniswapV4.PositionManager.HandlerLockSites

open Jaune Blanc.Lift CallSites

/-- The instruction starts of the deployed position manager that are `TLOAD`. -/
def tloadSites : List Nat :=
  [0x154e, 0x2071, 0x211e, 0x3cf8, 0x3dfb, 0x3e80, 0x3f9a, 0x4171, 0x41e7, 0x4a38, 0x4aa2, 0x4b8d]

/-- The nine `TLOAD` starts inside the action handlers (all but the two `isNotLocked` checks at
`0x154e` and `0x211e` and the `msgSender()` view at `0x2071`). -/
def handlerReads : List Nat :=
  [0x3cf8, 0x3dfb, 0x3e80, 0x3f9a, 0x4171, 0x41e7, 0x4a38, 0x4aa2, 0x4b8d]

/-- At an instruction start: a `TLOAD` byte only at one of `tloadSites`. -/
def tloadSiteAt (p : Nat) (b : UInt8) : Bool := b != 0x5c || tloadSites.contains p

theorem code_tloadSites :
    startsAllAt tloadSiteAt 0 (starts code.data.toList 0) code.data.toList = true := by
  decide +kernel

/-- The decoder yields a plain operation only from that operation's byte. -/
theorem decodeAt_plain {x imm : UInt8} {bs : Bytes} {op : PlainOp}
    (h : decodeAt x imm bs = some (.next (.plain op))) : x.toPlainOp = some op := by
  unfold decodeAt at h
  split at h
  · split at h
    · cases h
    · cases h
    · cases h
    · cases hx : x.toPlainOp with
      | none => rw [hx] at h; cases h
      | some o => rw [hx] at h; cases h; rfl
  · cases hx : x.toMessageOp <;> rw [hx] at h <;> cases h
  · cases hx : x.toJumpOp <;> rw [hx] at h <;> cases h
  · cases hx : x.toHaltOp <;> rw [hx] at h <;> cases h
  · cases h

theorem toPlainOp_tload (x : UInt8) (h : x.toPlainOp = some .tload) : x = 0x5c := by
  revert h
  refine uint8_forall (P := fun x => x.toPlainOp = some .tload → x = 0x5c) ?_ x
  decide +kernel

/-- **The census of the lock's reads**: a `TLOAD` at an instruction start of the position manager's
code is at one of `tloadSites`. -/
theorem tload_site {p : Nat} (hs : StartAt code p) (h : code.getOp p = some (.next (.plain .tload))) :
    p ∈ tloadSites := by
  have hlt : p < code.size := by
    by_contra hge
    rw [getOp_of_size_le (by omega)] at h
    cases h
  rw [getOp_eq_decodeAt hlt] at h
  have hb := toPlainOp_tload _ (decodeAt_plain h)
  have at_p := startsAllAt_at code_tloadSites hs hlt
  simp only [tloadSiteAt, hb, bne_self_eq_false, Bool.false_or, List.contains_iff_mem] at at_p
  exact at_p

/-- At `p`: the instruction after it is `PUSH ret` only if `p` is `site`. -/
def retAt (ret : List UInt8) (site p : Nat) : Bool :=
  match decT (p + 1) with
  | some (.next (.push xs _)) => xs != ret || p == site
  | _ => true

theorem burn_ret_scan : tloadSites.all (retAt [0x41, 0xf1] 0x41e7) = true := by decide +kernel

/-- **The burn's read of the lock**: a `TLOAD` at an instruction start followed by `PUSH2 0x41f1`
is at `0x41e7`. -/
theorem burn_tload_site {p : Nat} {hp : [(0x41 : UInt8), 0xf1].length ≤ 32} (hs : StartAt code p)
    (h1 : code.getOp p = some (.next (.plain .tload)))
    (h2 : code.getOp (p + 1) = some (.next (.push [0x41, 0xf1] hp))) : p = 0x41e7 := by
  have h := List.all_eq_true.mp burn_ret_scan p (tload_site hs h1)
  rw [retAt, decT_apply, h2] at h
  simpa only [bne_self_eq_false, Bool.false_or, beq_iff_eq] using h

end Blanc.Lift.UniswapV4.PositionManager.HandlerLockSites
