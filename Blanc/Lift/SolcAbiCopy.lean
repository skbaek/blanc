import Blanc.Lift.PrefixExponent
import Blanc.Lift.SolcPush
import Blanc.Lift.WordBits

/-! # The Solidity ABI encoder's dynamic byte copy

The loop only writes at or above the destination. Its final partial
word is padded in place. A caller can preserve any memory invariant
closed under these writes and bound the pointer passed to its tail. -/

namespace Blanc.Lift.SolcAbiCopy

open Jaune SolcPush

theorem minusWord :
    Bytes.toU256 [255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
      255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 224] = Nat.toU256 (2 ^ 256 - 32) := by decide +kernel

/-- Solidity also subtracts one word by adding this constant. -/
theorem subWord (n : U256) (enough : 32 ≤ n.toNat) :
    (n + Nat.toU256 (2 ^ 256 - 32)).toNat = n.toNat - 32 := by
  rw [WordBits.toNat_add_lt, U256.toNat_toU256_of_lt (by decide),
    Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt]
  · omega
  · have := U256.toNat_lt n
    omega

structure Tags where
  again : UInt8 × UInt8
  last : UInt8 × UInt8
  done : UInt8 × UInt8
  loopIndex : Nat
  tailIndex : Nat
  tail : SFunc

def partialWord (t : Tags) : SFunc :=
  (.next (.plain (.dup 0)) (.next (.plain (.dup 2)) (.next (.plain .sub)
    (.next (.plain (.dup 0)) (.next (.plain .mload) (.next (byte 1)
    (.next (.plain (.dup 3)) (.next (byte 32) (.next (.plain .sub) (.next (tag (1,0))
    (.next (.plain .exp) (.next (.plain .sub) (.next (.plain .not) (.next (.plain .and)
    (.next (.plain (.dup 1)) (.next (.plain .mstore) (.next (byte 32) (.next (.plain .add)
    (.next (.plain (.swap 1)) (.next (.plain .pop) t.tail))))))))))))))))))))

def finish (t : Tags) : SFunc :=
  (.dest (.next (.plain .pop) (.next (.plain .pop) (.next (.plain .pop)
    (.next (.plain .pop) (.next (.plain (.swap 0)) (.next (.plain .pop)
    (.next (.plain (.swap 0)) (.next (.plain (.dup 1)) (.next (.plain .add)
    (.next (.plain (.swap 0)) (.next (byte 31) (.next (.plain .and)
    (.next (.plain (.dup 0)) (.next (.plain .iszero) (.next (tag t.done) (.branchTo (partialWord t) t.tailIndex)))))))))))))))))

def more (t : Tags) : SFunc :=
  (.next (.plain (.dup 1)) (.next (.plain (.dup 1)) (.next (.plain .add)
    (.next (.plain .mload) (.next (.plain (.dup 3)) (.next (.plain (.dup 2))
    (.next (.plain .add) (.next (.plain .mstore) (.next (byte 32) (.next (.plain .add)
    (.next (tag t.again) (.jump t.loopIndex))))))))))))

def loop (t : Tags) : SFunc :=
  (.dest (.next (.plain (.dup 3)) (.next (.plain (.dup 1)) (.next (.plain .lt)
    (.next (.plain .iszero) (.next (tag t.last) (.branch (more t) (finish t))))))))

structure Entries (c : Cert) (t : Tags) : Prop where
  back : c.prog[t.loopIndex]? = some (loop t)
  exit : c.prog[t.tailIndex]? = some t.tail

variable {R : Frame.Run.Node → Option Frame.Run.Node → Prop} [LoglessStep R] [SpineCut R]
  {c : Cert} {t : Tags} {ctx : CallContext} {x : Frame.Run.Node} {e : Option Frame.Run.Node}
  {m : Memory} {w : World} {P : Memory → Prop} {src dst len cur : U256} {rest : List U256}

def Stable (dst : U256) (P : Memory → Prop) : Prop :=
  ∀ m i (v : U256), P m → dst.toNat ≤ i → P (m.write i v.toBytes)

def Tail (R : Frame.Run.Node → Option Frame.Run.Node → Prop) (c : Cert) (t : Tags)
    (ctx : CallContext) (w : World) (e : Option Frame.Run.Node) (P : Memory → Prop)
    (dst len : U256) (rest : List U256) : Prop :=
  ∀ (y : Frame.Run.Node) (n : Memory) (pad stop : U256),
    SFunc.RunPrefix c y t.tail e → y.start.context = ctx →
    y.start.state.stack = pad :: stop :: rest → y.start.state.memory.ByteEq n →
    y.start.state.world = w → P n → dst.toNat + len.toNat ≤ stop.toNat →
    stop.toNat ≤ dst.toNat + len.toNat + 32 → R y e

private theorem padBounds (safe : dst.toNat + len.toNat + 32 < 2 ^ 256) :
    let base := (len + dst) - (31 &&& len)
    dst.toNat ≤ base.toNat ∧ dst.toNat + len.toNat ≤ (32 + base).toNat ∧
      (32 + base).toNat ≤ dst.toNat + len.toNat + 32 := by
  have a : (len + dst).toNat = len.toNat + dst.toNat := by
    rw [U256.toNat_add, Nat.lowBits_eq_of_lt (by omega)]
  have b : ((31 : U256) &&& len).toNat = len.toNat % 32 := by
    change (U256.and 31 len).toNat = _
    rw [U256.toNat_and, Nat.and_comm, show (31 : U256).toNat = 2 ^ 5 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  have sub := U256.toNat_sub_eq_of_le (len + dst) (31 &&& len)
    (U256.le_of_toNat_le_toNat (by rw [a, b]; omega))
  rw [a, b] at sub
  dsimp only
  rw [U256.toNat_add, show (32 : U256).toNat = 32 from rfl, sub, Nat.lowBits_eq_of_lt (by omega)]
  exact ⟨by omega, by omega, by omega⟩

private theorem done (entries : Entries c t) (stable : Stable dst P) (prior : P m)
    (safe : dst.toNat + len.toNat + 32 < 2 ^ 256)
    (hs : SFunc.RunPrefix c x (finish t) e) (hc : x.start.context = ctx)
    (hst : x.start.state.stack = cur :: src :: dst :: len :: len :: src :: dst :: rest)
    (hm : x.start.state.memory.ByteEq m) (hw : x.start.state.world = w)
    (k : Tail R c t ctx w e P dst len rest) : R x e := by
  unfold finish at hs
  step_spine_all
  refine cpsPre_branchTo hs hc hst hm hw ?_ ?_
  · intro n _ hs hc hst hm hw
    unfold partialWord at hs
    step_spine_all
    refine cpsPre_exp hs hc hst hm hw ?_
    intro n hs hc hst hm hw
    step_spine_all
    obtain ⟨off, lo, hi⟩ := padBounds safe
    exact k _ _ _ _ hs hc hst hm hw (stable _ _ _ prior off) lo hi
  intro n g _ found hs hc hst hm hw
  cases Option.some.inj (found.symm.trans entries.exit)
  have bound : (len + dst).toNat = len.toNat + dst.toNat := by
    rw [U256.toNat_add, Nat.lowBits_eq_of_lt (by omega)]
  refine k _ _ _ (len + dst) hs hc hst hm hw prior ?_ ?_ <;> omega

private theorem walk (entries : Entries c t) (stable : Stable dst P) (prior : P m)
    (safe : dst.toNat + len.toNat + 32 < 2 ^ 256) (fuel : Nat)
    (hs : SFunc.RunPrefix c x (loop t) e) (hc : x.start.context = ctx)
    (hst : x.start.state.stack = cur :: src :: dst :: len :: len :: src :: dst :: rest)
    (hm : x.start.state.memory.ByteEq m) (hw : x.start.state.world = w)
    (k : Tail R c t ctx w e P dst len rest) (left : len.toNat - cur.toNat < fuel) : R x e := by
  induction fuel generalizing cur m x with
  | zero => omega
  | succ fuel ih =>
    unfold loop at hs
    step_spine_all
    refine cpsPre_branch hs hc hst hm hw ?_ ?_
    · intro n go hs hc hst hm hw
      have lt := U256.toNat_lt_toNat (U256.ltCheck_ne_zero_iff.mp (U256.eqCheck_eq_zero_iff.mp go))
      unfold more at hs
      step_spine_all
      refine cpsPre_jump entries.back hs hc hst hm hw ?_
      intro n hs hc hst hm hw
      refine ih (stable _ _ _ prior ?_) hs hc hst hm hw ?_
      · rw [U256.toNat_add, Nat.lowBits_eq_of_lt (by omega)]
        omega
      · rw [U256.toNat_add, show (Bytes.toU256 [32]).toNat = 32 from rfl, Nat.lowBits_eq_of_lt (by omega)]
        omega
    intro n _ run context stack mem world
    exact done entries stable prior safe run context stack mem world k

theorem copy (entries : Entries c t) (stable : Stable dst P) (prior : P m)
    (safe : dst.toNat + len.toNat + 32 < 2 ^ 256)
    (hs : SFunc.RunPrefix c x (loop t) e) (hc : x.start.context = ctx)
    (hst : x.start.state.stack = 0 :: src :: dst :: len :: len :: src :: dst :: rest)
    (hm : x.start.state.memory.ByteEq m) (hw : x.start.state.world = w)
    (k : Tail R c t ctx w e P dst len rest) : R x e :=
  walk entries stable prior safe (len.toNat + 1) hs hc hst hm hw k (by omega)

end Blanc.Lift.SolcAbiCopy
