import Blanc.Lift.SpinePrefix
import Blanc.Lift.UniswapV4.PoolManager.Check

/-!
# The caller's posting site is visited once, last

The block `t_1857_c22` at `0x1857` (entry 22 of the certificate) calls
`_accountPoolBalanceDelta(key, callerDelta, msg.sender)` (entry `157`) and continues with
`t_1860_c22`, which returns. `callerPost_visited_once`: in any run of the manager entered at that
`JUMPDEST` with a stack entry 22's frame matches, no node after the first runs at `0x1857`:
entry 22's frame holds no return address, so the function never returns, and the closure of its
tail (the scan of `t_1857_c22` after its `JUMPDEST`, and entries `157`, `129`, `193`, `173`) never
names `0x1857` (`postClosed`, `postStart`, by kernel evaluation). This is
`Blanc/Lift/SpinePrefix.lean`'s `prefix_scan` with `Q := (· ≠ 0x1857)`; it holds of every run,
finished or not.
-/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift

/-- Entry 22's declared frame. -/
def frame22 : List AVal := [.unk, .unk, .const (Nat.toU256 0x1860), .unk, .unk, .unk, .unk]

/-- `t_1857_c22` after its `JUMPDEST`. -/
def tail22 : SFunc :=
  match t_1857_c22 with
  | .dest f => f
  | f => f

theorem t_1857_c22_eq : t_1857_c22 = .dest tail22 := rfl

theorem entry22 : cert.entries[22]? = some ⟨0x1857, frame22, 0⟩ := rfl

theorem prog22 : cert.prog[22]? = some t_1857_c22 := rfl

/-- The entries the tail of `t_1857_c22` reaches: `_accountPoolBalanceDelta` and its callees. -/
def postEntries : List Nat := [157, 129, 193, 173]

theorem postClosed : scanClosedB cert (fun p _ => p != 0x1857) postEntries = true := by decide +kernel

theorem postStart :
    scanInB (fun p _ => p != 0x1857) postEntries (treeScan cert.entries (0x1857 + 1) frame22 tail22) = true := by
  decide +kernel

/-- **The caller's posting site is visited once**: in any run entered at `0x1857` with a stack that
entry 22's frame matches, no node after the first runs at `0x1857`. -/
theorem callerPost_visited_once {nd : Frame.Run.Node} (hcode : nd.start.context.code = code)
    (hpc : nd.start.pc = 0x1857) {ρ : U256} {S base : List U256}
    (hs : nd.start.state.stack = S ++ base) (hm : FrameMatches ρ frame22 S) :
    ∀ x ∈ Frame.Run.spine nd.run, x ≠ nd → x.start.pc ≠ 0x1857 := by
  have hc := Cert.checked_of_check cert_check
  have hcheck := hc 22 _ _ entry22 prog22
  rw [t_1857_c22_eq] at hcheck
  simp only [checkNode, Bool.and_eq_true] at hcheck
  obtain ⟨hat, hrest⟩ := hcheck
  rcases hpn : nd.parentNext with _ | nx
  · rw [spine_of_parentNext_none hpn]
    intro x hx hne
    exact absurd (List.mem_singleton.mp hx) hne
  · have hop : nd.start.context.code.getOp nd.start.pc = some (.jump .jumpdest) := by
      rw [hcode, hpc]; exact getOp_of_jumpAt hat
    obtain ⟨r', hj, hpc', hst'⟩ := parentNext_jumpOp hop hpn
    obtain ⟨hpc1, -, hb⟩ := jumpdest_run hj
    have hs' : nx.start.state.stack = S ++ base := by
      rw [← hst']; exact hb.machine.stack.symm.trans hs
    have hnx : nx.start.pc = 0x1857 + 1 := by rw [← hpc', hpc1, hpc]
    have hcode' : nx.start.context.code = code := by
      rw [(parentNext_context hpn).1]; exact hcode
    have hK := scanClosed_of_scanClosedB postClosed
    have hscan := scanIn_of_scanInB postStart
    rw [← hnx] at hrest hscan
    have hall : ∀ x ∈ Frame.Run.spine nx.run, (x.start.pc != 0x1857) = true := by
      rcases prefix_scan hc hK _ nx (Nat.lt_succ_self _) hcode' 0 frame22 tail22 ρ S base hrest hs'
        hm hscan with h | ⟨hret, -⟩
      · exact fun x hx => NodeIn.pc (Q := fun p => (p != 0x1857) = true) (h x hx)
      · exact absurd hret (by decide)
    rw [spine_of_parentNext_some hpn]
    intro x hx hne
    rcases List.mem_cons.mp hx with h | h
    · exact absurd h hne
    · have := hall x h
      simpa only [bne_iff_ne, ne_eq] using this

/-- The same, for a stack written out: entry 22's frame matches any stack whose third word is the
continuation `0x1860`. -/
theorem callerPost_visited_once_of_stack {nd : Frame.Run.Node}
    (hcode : nd.start.context.code = code) (hpc : nd.start.pc = 0x1857)
    {w0 w1 w3 w4 w5 w6 : U256} {rest : List U256}
    (hs : nd.start.state.stack = w0 :: w1 :: Nat.toU256 0x1860 :: w3 :: w4 :: w5 :: w6 :: rest) :
    ∀ x ∈ Frame.Run.spine nd.run, x ≠ nd → x.start.pc ≠ 0x1857 :=
  callerPost_visited_once hcode hpc (ρ := 0) (S := [w0, w1, Nat.toU256 0x1860, w3, w4, w5, w6])
    (base := rest) hs
    (.cons trivial (.cons trivial (.cons rfl (.cons trivial (.cons trivial (.cons trivial
      (.cons trivial .nil)))))))

end Blanc.Lift.UniswapV4.PoolManager
