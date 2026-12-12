import Blanc.Lift.SolcCheckedMath
import Blanc.Lift.Usdc.ImplV2.Cert
import Blanc.Lift.Usdc.ImplV2_1.Cert
import Blanc.Lift.Usdc.Impl.Cert

/-! # Checked arithmetic entries of the three FiatToken V2 implementations

V2 and V2.1 build an error string and pass it to an inner subtraction.
V2.2 checks the subtraction directly and shares the credit epilogue. -/

namespace Blanc.V4.Usdc

open Jaune Blanc.Lift Blanc.Lift.SolcCheckedMath

structure Arithmetic (c : Cert) (addIndex subIndex : Nat) : Prop where
  add : ∀ {f : SFunc} {x y : Frame.Run.Node} {a b d : U256} {rest : List U256} {w : World},
    c.prog[addIndex]? = some f → SFunc.RunSpine c x f (some y) →
    x.start.state.stack = a :: b :: d :: rest → x.start.state.world = w →
    Result ((b + a).toNat = b.toNat + a.toNat) (b + a) rest w y
  sub : ∀ {f : SFunc} {x y : Frame.Run.Node} {a b d : U256} {rest : List U256} {w : World},
    c.prog[subIndex]? = some f → SFunc.RunSpine c x f (some y) →
    x.start.state.stack = a :: b :: d :: rest → x.start.state.world = w →
    Result ((b - a).toNat + a.toNat = b.toNat) (b - a) rest w y

open Blanc.Lift.Usdc.ImplV2 in
theorem v2Arithmetic : Arithmetic cert 77 78 := by
  constructor
  · intro f x y a b d rest w got
    have found : cert.prog[77]? = some t_41fd_c77 := rfl
    cases Option.some.inj (got.symm.trans found)
    exact credit_run (bytes := [0x41, 0x65]) (hb := by decide)
      (branch := .branch t_420b_c77 finish)
      ⟨t_420b_c77, by decide +kernel, .inl rfl⟩
  · intro f x y a b d rest w got
    have found : cert.prog[78]? = some t_4123_c78 := rfl
    cases Option.some.inj (got.symm.trans found)
    let mask := (List.range cert.prog.length).map fun i => i == 5 || i == 93
    have closed : entriesNoRet cert.prog mask = true := by decide +kernel
    refine debitViaMessage_run (returnTag := [0x41, 0x65]) (entryTag := [0x4b, 0xe2])
      (hr := by decide) (he := by decide) (i := 88) (g := t_4be2_c88) rfl ?_
    intro x y msg a b d rest
    exact debitMessage_run (bytes := [0x4c, 0x8b]) (hb := by decide) (fail := t_4bee_c88)
      closed (by decide +kernel)

open Blanc.Lift.Usdc.ImplV2_1 in
theorem v21Arithmetic : Arithmetic cert 75 76 := by
  constructor
  · intro f x y a b d rest w got
    have found : cert.prog[75]? = some t_3e26_c75 := rfl
    cases Option.some.inj (got.symm.trans found)
    exact credit_run (bytes := [0x3d, 0x8e]) (hb := by decide)
      (branch := .branch t_3e34_c75 finish)
      ⟨t_3e34_c75, by decide +kernel, .inl rfl⟩
  · intro f x y a b d rest w got
    have found : cert.prog[76]? = some t_3d4c_c76 := rfl
    cases Option.some.inj (got.symm.trans found)
    let mask := (List.range cert.prog.length).map fun i => i == 6 || i == 91
    have closed : entriesNoRet cert.prog mask = true := by decide +kernel
    refine debitViaMessage_run (returnTag := [0x3d, 0x8e]) (entryTag := [0x45, 0x76])
      (hr := by decide) (he := by decide) (i := 86) (g := t_4576_c86) rfl ?_
    intro x y msg a b d rest
    exact debitMessage_run (bytes := [0x46, 0x1f]) (hb := by decide) (fail := t_4582_c86)
      closed (by decide +kernel)

open Blanc.Lift.Usdc.Impl in
theorem v22Arithmetic : Arithmetic cert 98 100 := by
  constructor
  · intro f x y a b d rest w got
    have found : cert.prog[98]? = some t_43b5_c98 := rfl
    cases Option.some.inj (got.symm.trans found)
    exact credit_run (bytes := [0x44, 0x29]) (hb := by decide)
      (branch := .branchTo t_43c3_c98 7)
      ⟨t_43c3_c98, by decide +kernel, .inr ⟨7, rfl, rfl⟩⟩
  · intro f x y a b d rest w got
    have found : cert.prog[100]? = some t_4163_c100 := rfl
    cases Option.some.inj (got.symm.trans found)
    exact debit_run (bytes := [0x41, 0xd4]) (hb := by decide) (fail := t_416e_c100)
      (by decide +kernel)

end Blanc.V4.Usdc
