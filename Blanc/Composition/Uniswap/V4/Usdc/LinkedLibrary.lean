import Blanc.Lift.SpinePrefix
import Blanc.Lift.Usdc.Impl.CheckTrie
import Blanc.Composition.Uniswap.V4.Usdc.RuntimeFacts

/-!
# The target of FiatTokenV2_2's linked library calls

The two `DELEGATECALL` sites use the literal address of SignatureChecker. The certificate's
four local join entries forget this constant. The checks below refine those stack slots, validate
the same program against the deployed bytecode, and read the linked word on every entered spine.
-/

namespace Blanc.V4.Usdc

open Jaune Blanc.Chain Blanc.Lift
open Blanc.V4.Headline (usdcSignatureChecker)
open Blanc.Lift.Usdc (v22Frame_not_selfdestruct)
open Blanc.Lift.Usdc.Impl (code cert codeTrie)

private def decoder : Nat → Option Op := getOpT 15 codeTrie.bytes

private theorem decoder_eq : ∀ pc, decoder pc = code.getOp pc := getOpT_eq codeTrie

/-- The two loop heads retain the linked word at depth 13. The two call tails retain it at
depth 8. Entry indices and stack depths are zero-based. -/
private def linkedFrame (k : Nat) (e : Entry) : Entry :=
  match k with
  | 9 | 11 => { e with frame := e.frame.set 8 (.const usdcSignatureChecker.toU256) }
  | 80 | 117 => { e with frame := e.frame.set 13 (.const usdcSignatureChecker.toU256) }
  | _ => e

private def linkedCert : Cert :=
  cert.zipIdx.map fun ((e, f), k) => (linkedFrame k e, f)

private def entryIndices : List Nat := List.range linkedCert.length

private def operandsChecked (pc : Nat) (a : List AVal) : Bool :=
  match decoder pc with
  | some (.next (.message .delegatecall)) => a[1]? == some (.const usdcSignatureChecker.toU256)
  | some (.next (.message .call)) | some (.next (.message .staticcall)) => true
  | some (.next (.message _)) => false
  | _ => true

/-- Check the refined entry and scan the same abstract stack evolution at each message node. -/
private def entryChecked (k : Nat) : Bool :=
  match linkedCert[k]? with
  | some (e, f) =>
    checkNodeD decoder linkedCert.entries e.rets e.pc e.frame f &&
      scanInB operandsChecked entryIndices (treeScan linkedCert.entries e.pc e.frame f)
  | none => false

/-- Split the kernel checks into batches of comparable tree size. -/
private def batches : List (List Nat) :=
  [List.range' 0 8,
    List.range' 8 8,
    List.range' 16 14,
    List.range' 30 12,
    List.range' 42 11,
    List.range' 53 2,
    List.range' 55 7,
    List.range' 62 12,
    List.range' 74 13,
    List.range' 87 7,
    List.range' 94 7,
    List.range' 101 11,
    List.range' 112 10,
    List.range' 122 16,
    List.range' 138 13,
    List.range' 151 17,
    List.range' 168 12]

private theorem batches_cover : batches.flatten = entryIndices := by decide +kernel

private theorem entryBatch0 : (List.range' 0 8).all entryChecked = true := by
  decide +kernel

private theorem entryBatch8 : (List.range' 8 8).all entryChecked = true := by
  decide +kernel

private theorem entryBatch16 : (List.range' 16 14).all entryChecked = true := by
  decide +kernel

private theorem entryBatch30 : (List.range' 30 12).all entryChecked = true := by
  decide +kernel

private theorem entryBatch42 : (List.range' 42 11).all entryChecked = true := by
  decide +kernel

private theorem entryBatch53 : (List.range' 53 2).all entryChecked = true := by
  decide +kernel

private theorem entryBatch55 : (List.range' 55 7).all entryChecked = true := by
  decide +kernel

private theorem entryBatch62 : (List.range' 62 12).all entryChecked = true := by
  decide +kernel

private theorem entryBatch74 : (List.range' 74 13).all entryChecked = true := by
  decide +kernel

private theorem entryBatch87 : (List.range' 87 7).all entryChecked = true := by
  decide +kernel

private theorem entryBatch94 : (List.range' 94 7).all entryChecked = true := by
  decide +kernel

private theorem entryBatch101 : (List.range' 101 11).all entryChecked = true := by
  decide +kernel

private theorem entryBatch112 : (List.range' 112 10).all entryChecked = true := by
  decide +kernel

private theorem entryBatch122 : (List.range' 122 16).all entryChecked = true := by
  decide +kernel

private theorem entryBatch138 : (List.range' 138 13).all entryChecked = true := by
  decide +kernel

private theorem entryBatch151 : (List.range' 151 17).all entryChecked = true := by
  decide +kernel

private theorem entryBatch168 : (List.range' 168 12).all entryChecked = true := by
  decide +kernel

private theorem batches_checked (batch : List Nat) (h : batch ∈ batches) :
    batch.all entryChecked = true := by
  simp only [batches, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h
  · exact entryBatch0
  · exact entryBatch8
  · exact entryBatch16
  · exact entryBatch30
  · exact entryBatch42
  · exact entryBatch53
  · exact entryBatch55
  · exact entryBatch62
  · exact entryBatch74
  · exact entryBatch87
  · exact entryBatch94
  · exact entryBatch101
  · exact entryBatch112
  · exact entryBatch122
  · exact entryBatch138
  · exact entryBatch151
  · exact entryBatch168

private theorem entry_checked {e : Entry} {f : SFunc}
    (present : (e, f) ∈ linkedCert) :
    checkNode code linkedCert.entries e.rets e.pc e.frame f = true ∧
      ScanIn (fun p a => operandsChecked p a = true) entryIndices
        (treeScan linkedCert.entries e.pc e.frame f) := by
  obtain ⟨k, slot⟩ := List.mem_iff_getElem?.mp present
  have member : k ∈ entryIndices := List.mem_range.mpr (List.getElem?_eq_some_iff.mp slot).1
  rw [← batches_cover] at member
  obtain ⟨batch, covered, belongs⟩ := List.mem_flatten.mp member
  have checked := List.all_eq_true.mp (batches_checked batch covered) k belongs
  simp only [entryChecked, slot, Bool.and_eq_true] at checked
  exact ⟨checkNode_of_fast codeTrie checked.1, scanIn_of_scanInB checked.2⟩

private theorem linkedCert_checked : Cert.check code linkedCert = true := by
  refine Cert.check_of_entries (by decide +kernel) ?_
  intro pair member
  obtain ⟨e, f⟩ := pair
  exact (entry_checked member).1

private theorem linkedCert_closed :
    ScanClosed linkedCert (fun p a => operandsChecked p a = true) entryIndices := by
  intro k _ e f entry program
  exact (entry_checked (cert_pair_mem linkedCert k e f entry program)).2

private theorem linkedNodes {F : Frame.Run.Node}
    (hcode : F.start.context.code = Blanc.Lift.Usdc.Impl.code) (hpc : F.start.pc = 0) :
    ∀ x ∈ Frame.Run.spine F.run, NodeIn (fun p a => operandsChecked p a = true) x :=
  frame_spine_scan linkedCert_checked linkedCert_closed (by decide +kernel) hcode hpc

private theorem actualOpcode {F x : Frame.Run.Node} (hcode : F.start.context.code = Blanc.Lift.Usdc.Impl.code)
    (hx : x ∈ Frame.Run.spine F.run) {m : MessageOp}
    (op : x.start.getOp = some (.next (.message m))) :
    decoder x.start.pc = some (.next (.message m)) := by
  change x.start.context.code.getOp x.start.pc = some (.next (.message m)) at op
  rw [decoder_eq]
  rwa [spine_context_of_mem hx, hcode] at op

private theorem operand_of_node {x : Frame.Run.Node}
    (node : NodeIn (fun p a => operandsChecked p a = true) x)
    (op : decoder x.start.pc = some (.next (.message .delegatecall))) :
    ∃ gas rest, x.start.state.machine.stack = gas :: usdcSignatureChecker.toU256 :: rest := by
  obtain ⟨abstract, ret, concrete, base, checked, operands, relation⟩ := node
  have wordAt : abstract[1]? = some (.const usdcSignatureChecker.toU256) := by
    simpa only [operandsChecked, op, beq_iff_eq] using checked
  obtain ⟨index, value⟩ := List.getElem?_eq_some_iff.mp wordAt
  have concreteIndex : 1 < concrete.length := by rw [← relation.length]; exact index
  have agreement := List.Forall₂.get relation index concreteIndex
  change AVal.Matches ret abstract[1] concrete[1] at agreement
  rw [value] at agreement
  change concrete[1] = usdcSignatureChecker.toU256 at agreement
  have operand : x.start.state.stack[1]? = some usdcSignatureChecker.toU256 := by
    rw [operands, List.getElem?_append_left concreteIndex, List.getElem?_eq_getElem concreteIndex,
      agreement]
  rcases stack : x.start.state.stack with _ | ⟨gas, _ | ⟨target, rest⟩⟩ <;>
    rw [stack] at operand <;>
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, List.getElem?_nil,
      Option.some.injEq, reduceCtorEq] at operand
  exact ⟨gas, rest, stack.trans (by rw [operand])⟩

/-- An actual delegate instruction in an entered FiatTokenV2_2 frame takes the literal
SignatureChecker address in the target slot. This holds before child resolution. -/
theorem v22SignatureCheckerOperand {F x : Frame.Run.Node}
    (hcode : F.start.context.code = Blanc.Lift.Usdc.Impl.code) (entered : F.start.Entered)
    (hx : x ∈ Frame.Run.spine F.run)
    (op : x.start.getOp = some (.next (.message .delegatecall))) :
    ∃ gas rest, x.start.state.machine.stack = gas :: usdcSignatureChecker.toU256 :: rest :=
  operand_of_node (linkedNodes hcode entered.pc x hx) (actualOpcode hcode hx op)

/-- The target and opcode checks use only the code, independently of the fork. -/
theorem v22Ops {F x : Frame.Run.Node} (hcode : F.start.context.code = mainnetCodes.v22)
    (entered : F.start.Entered) (hx : x ∈ Frame.Run.spine F.run) :
    x.start.getOp ≠ some (.halt .selfdestruct) ∧
    ∀ m : MessageOp, x.start.getOp = some (.next (.message m)) →
      m = .call ∨ m = .staticcall ∨
        (m = .delegatecall ∧
          ∃ gas rest, x.start.state.machine.stack = gas :: usdcSignatureChecker.toU256 :: rest) := by
  have codeAtEntry : F.start.context.code = Blanc.Lift.Usdc.Impl.code := hcode
  refine ⟨v22Frame_not_selfdestruct codeAtEntry entered.pc x hx, ?_⟩
  intro m op
  have decoded := actualOpcode codeAtEntry hx op
  have node := linkedNodes codeAtEntry entered.pc x hx
  cases m with
  | call => exact Or.inl rfl
  | staticcall => exact Or.inr (Or.inl rfl)
  | delegatecall => exact Or.inr (Or.inr ⟨rfl, operand_of_node node decoded⟩)
  | create | callcode | create2 =>
    obtain ⟨_, _, _, _, checked, _, _⟩ := node
    simp only [operandsChecked, decoded, Bool.false_eq_true] at checked

theorem mainnetV22DelegatesOnly : UsdcDelegatesOnly mainnetCodes .v22 := by
  intro fork F _ _ hcode entered x hx
  obtain ⟨keep, ops⟩ := v22Ops hcode entered hx
  refine ⟨keep, fun m hm => ?_⟩
  exact (ops m hm).imp_right fun h => h.imp_right fun del => ⟨rfl, del⟩

end Blanc.V4.Usdc
