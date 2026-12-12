import Blanc.Composition.Uniswap.V4.Usdc.V22DomainVersion

/-! # Loading the token name above the signature in V2.2

The storage header supplies a length divided by two. Even the largest
quotient leaves room for the word rounding and the domain separator.
No bound on the stored token name is assumed. -/

namespace Blanc.V4.Usdc.Authorization.Permit22

open Jaune Blanc.Chain Blanc.Lift Blanc.V4.Headline
open Blanc.Lift.Usdc.Impl

variable {F x y : Frame.Run.Node} {m : Memory} {fork : Fork}
  {sig ptr ret u v w a b d : U256} {rest : List U256}

variable {name dest extra cur key stop len : U256}

private theorem loop (fuel : Nat)
    (hs : SFunc.RunSpine cert x t_4306_c78 (some y))
    (hst : x.start.state.stack = cur :: key :: stop :: u :: v :: name :: dest :: extra :: ret :: rest)
    (hm : x.start.state.memory.ByteEq m) (ok : Saved sig ptr m)
    (room : ptr.toNat ≤ 2 ^ 255 + 2 ^ 90) (lo : sig.toNat + 32 ≤ cur.toNat)
    (hi : stop.toNat ≤ 2 ^ 255 + 2 ^ 88) (le : cur.toNat ≤ stop.toNat)
    (enough : stop.toNat - cur.toNat < fuel) :
    LocatedReturn F (Hashed sig rest) x (some y) := by
  induction fuel generalizing x m cur key with
  | zero => omega
  | succ fuel ih =>
    have hc : x.start.context = x.start.context := rfl
    have hw : x.start.state.world = x.start.state.world := rfl
    unfold t_4306_c78 at hs
    step_spine_all
    refine cpsStep_branchTo hs hc hst hm hw ?_ ?_
    · intro nx _ hs hc hst hm hw
      unfold t_431a_c78 at hs
      generalize tailEq : t_4323_c6 = tail at hs
      step_spine_all
      subst tail
      exact versionCall hs hst hm (ok.keep _ lo) room
    intro nx g nz got run _ stack memory _
    cases Option.some.inj (got.symm.trans (show cert.prog[107]? = some t_4306_c78 from rfl))
    have lt := U256.lt_iff_toNat_lt_toNat.mp (U256.gtCheck_ne_zero_iff.mp nz)
    have add : (Bytes.toU256 [32] + cur).toNat = 32 + cur.toNat := by
      rw [U256.toNat_add, show (Bytes.toU256 [32]).toNat = 32 from rfl,
        Nat.lowBits_eq_of_lt (by omega)]
    exact ih run stack memory (ok.keep _ lo) (by omega) lt.le (by omega)

theorem Saved.scratch (ok : Saved sig ptr m) {i : Nat} (v : U256) (low : i ≤ 32) :
    Saved sig ptr (m.write i v.toBytes) := by
  have := ok.low
  refine ⟨ok.low, ok.allocated, ?_, ?_⟩
  · rw [Memory.wordAt_write_disjoint _ _ _ _ (.inl (by rw [U256.length_toBytes]; omega))]
    exact ok.length
  rw [Memory.wordAt_write_disjoint _ _ _ _ (.inl (by rw [U256.length_toBytes]; omega)), ok.free]

private theorem data (hs : SFunc.RunSpine cert x t_42dd_c78 (some y))
    (hst : x.start.state.stack = len :: key :: cur :: u :: v :: name :: dest :: extra :: ret :: rest)
    (hm : x.start.state.memory.ByteEq m) (ok : Saved sig ptr m)
    (room : ptr.toNat ≤ 2 ^ 255 + 2 ^ 90) (lo : sig.toNat + 32 ≤ cur.toNat)
    (hi : cur.toNat + len.toNat ≤ 2 ^ 255 + 2 ^ 88) :
    LocatedReturn F (Hashed sig rest) x (some y) := by
  have hc : x.start.context = x.start.context := rfl
  have hw : x.start.state.world = x.start.state.world := rfl
  unfold t_42dd_c78 at hs
  step_spine_all
  refine cpsStep_branch hs hc hst hm hw ?_ ?_
  · intro nx _ hs hc hst hm hw
    unfold t_42e5_c78 at hs
    step_spine_all
    refine LocatedReturn.callMemory hs hc hst hm hw ?_
    intro g inner n got run _ stack mem _ loc cont _
    cases Option.some.inj (got.symm.trans (show cert.prog[106]? = some t_4323_c106 from rfl))
    exact fun _ => clean cont (versionJump run stack mem (ok.keep _ lo) room loc n rfl)
  intro nx _ hs hc hst hm hw
  unfold t_42f8_c78 at hs
  generalize loopEq : t_4306_c78 = entry at hs
  step_spine_all
  subst entry
  have sum : (cur + len).toNat = cur.toNat + len.toNat := by
    rw [U256.toNat_add, Nat.lowBits_eq_of_lt (by omega)]
  exact loop (len.toNat + 1) hs hst hm (ok.scratch (i := 0) _ (by decide)) room lo
    (by omega) (by omega) (by omega)

private def next (ptr len : U256) : U256 := 32 + (ptr + 32 * ((len + 31) / 32))

private theorem capacity (room : ptr.toNat ≤ 2 ^ 66) (small : len.toNat < 2 ^ 255) :
    ptr.toNat ≤ (next ptr len).toNat ∧ (next ptr len).toNat ≤ 2 ^ 255 + 2 ^ 90 := by
  unfold next
  rw [U256.toNat_add, U256.toNat_add, U256.toNat_mul, U256.toNat_div (by decide),
    U256.toNat_add, show (32 : U256).toNat = 32 from rfl, show (31 : U256).toNat = 31 from rfl]
  rw [Nat.lowBits_eq_of_lt (show len.toNat + 31 < 2 ^ 256 by omega),
    Nat.lowBits_eq_of_lt (show 32 * ((len.toNat + 31) / 32) < 2 ^ 256 by omega),
    Nat.lowBits_eq_of_lt (show ptr.toNat + 32 * ((len.toNat + 31) / 32) < 2 ^ 256 by omega),
    Nat.lowBits_eq_of_lt (by omega)]
  omega

private theorem half (n : U256) : (n / 2).toNat < 2 ^ 255 := by
  have := U256.toNat_lt n
  rw [U256.toNat_div (by decide), show (2 : U256).toNat = 2 from rfl]
  omega

private theorem branch {flag : U256}
    (hs : SFunc.RunSpine cert x (.branchTo t_42dd_c78 6) (some y))
    (hst : x.start.state.stack = d :: flag :: len :: key :: (ptr + 32) :: len :: key ::
      ptr :: dest :: extra :: ret :: rest)
    (hm : x.start.state.memory.ByteEq ((m.write 64 (next ptr len).toBytes).write ptr.toNat len.toBytes))
    (ok : Saved sig ptr m) (room : ptr.toNat ≤ 2 ^ 66) (small : len.toNat < 2 ^ 255) :
    LocatedReturn F (Hashed sig rest) x (some y) := by
  have hc : x.start.context = x.start.context := rfl
  have hw : x.start.state.world = x.start.state.world := rfl
  obtain ⟨le, hi⟩ := capacity room small
  have saved := (ok.advance le).keep len ok.allocated
  have start : (ptr + 32).toNat = ptr.toNat + 32 := by
    rw [U256.toNat_add, show (32 : U256).toNat = 32 from rfl, Nat.lowBits_eq_of_lt (by omega)]
  have before := ok.allocated
  refine cpsStep_branchTo hs hc hst hm hw ?_ ?_
  · intro z _ run _ stack mem _
    exact data run stack mem saved hi (by omega) (by omega)
  intro z target _ entry run _ stack mem _
  cases Option.some.inj (entry.symm.trans (show cert.prog[6]? = some t_4323_c6 from rfl))
  exact versionCall run stack mem saved hi

theorem domain {g : SFunc} (got : cert.prog[78]? = some g)
    (hs : SFunc.RunSpine cert x g (some y))
    (hst : x.start.state.stack = ret :: rest)
    (hm : x.start.state.memory.ByteEq m) (ok : Saved sig ptr m)
    (room : ptr.toNat ≤ 2 ^ 66) :
    LocatedReturn F (Hashed sig rest) x (some y) := by
  have hc : x.start.context = x.start.context := rfl
  have hw : x.start.state.world = x.start.state.world := rfl
  cases Option.some.inj (got.symm.trans (show cert.prog[78]? = some t_4276_c78 from rfl))
  unfold t_4276_c78 at hs
  step_spine_all
  rw [show (Bytes.toU256 [64]).toNat = 64 from rfl, ok.free,
    show Bytes.toU256 [32] = 32 from rfl, show Bytes.toU256 [2] = 2 from rfl] at hst hm
  exact branch hs hst hm ok room (half _)

end Blanc.V4.Usdc.Authorization.Permit22
