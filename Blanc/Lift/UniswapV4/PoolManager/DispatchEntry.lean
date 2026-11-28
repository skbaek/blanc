import Blanc.Lift.UniswapV4.PoolManager.SyncSettleSlice

/-! Selection of an ABI entry from the deployed manager's sequence of selector comparisons. -/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift Blanc.Chain

/-- A comparison either chooses its target or leaves the input selector for the next comparison. -/
inductive SelectorRoute (sel : U256) : SFunc → Nat → Prop where
  | hit {bytes dest : Bytes} {hb : bytes.length ≤ 32} {hd : dest.length ≤ 32} {tail : SFunc} {index : Nat}
      (eq : sel = Bytes.toU256 bytes) :
      SelectorRoute sel (.next (.plain (.dup 0)) (.next (.push bytes hb) (.next (.plain .eq)
          (.next (.push dest hd) (.branchTo tail index))))) index
  | miss {bytes dest : Bytes} {hb : bytes.length ≤ 32} {hd : dest.length ≤ 32} {tail : SFunc} {index result : Nat}
      (ne : sel ≠ Bytes.toU256 bytes) (rest : SelectorRoute sel tail result) :
      SelectorRoute sel (.next (.plain (.dup 0)) (.next (.push bytes hb) (.next (.plain .eq)
          (.next (.push dest hd) (.branchTo tail index))))) result

/-- Read a bounded number of branches directly from the certified instruction tree.
Each returned index carries its checked route. -/
def findSelector (sel : U256) : Nat → (code : SFunc) → Option {i : Nat // SelectorRoute sel code i}
  | fuel + 1, .next (.plain (.dup 0)) (.next (.push bytes hb) (.next (.plain .eq)
        (.next (.push dest hd) (.branchTo tail index)))) =>
      if eq : sel = Bytes.toU256 bytes then
        some ⟨index, .hit eq⟩
      else
        (findSelector sel fuel tail).map fun r => ⟨r.val, .miss eq r.property⟩
  | _, _ => none

/-- Following the route enters its exact certified body with the selector, memory and world intact. -/
theorem SelectorRoute.enter {sel : U256} {code : SFunc} {index : Nat} (route : SelectorRoute sel code index)
    {T : Frame.Run.Node} {ctx : CallContext} {s : Frame.State} {o : Outcome} {mem : Memory} {w : World}
    (run : SFunc.RunP (StepIn T) cert.prog ctx s code o) (stack : s.stack = [sel])
    (memory : s.memory.ByteEq mem) (world : s.world = w) :
    ∃ s' g, cert.prog[index]? = some g ∧ SFunc.RunP (StepIn T) cert.prog ctx s' g o ∧
      s'.stack = [sel] ∧ s'.memory.ByteEq mem ∧ s'.world = w := by
  induction route generalizing s with
  | hit eq =>
    apply runp_dispatch_hit eq run stack memory world
    intro s' g found body st m w'
    exact ⟨s', g, found, body, st, m, w'⟩
  | miss ne rest ih =>
    apply runp_dispatch_miss ne run stack memory world
    intro _ body st m w'
    exact ih body st m w'

/-- A computed hit identifies the actual callee reached from program entry. -/
theorem manager_dispatch_entry {sel : U256} {fuel index : Nat} {T : Frame.Run.Node}
    {ctx : CallContext} {s : Frame.State} {o : Outcome} {w : World}
    (length : 4 ≤ ctx.calldata.length ∧ ctx.calldata.length < 2 ^ 128)
    (selector : Bytes.toU256 (ctx.calldata.sliceD 0 32 0) >>> (Bytes.toU256 [0xe0]).toNat = sel)
    (first : sel ≠ Bytes.toU256 [0xfd, 0xd5, 0x8e])
    (lookup : (findSelector sel fuel c0_dispatch_head).map Subtype.val = some index)
    (run : SFunc.RunP (StepIn T) cert.prog ctx s t_0000_c0 o)
    (stack : s.stack = []) (memory : s.memory.ByteEq Memory.empty) (world : s.world = w) :
    ∃ s' g, cert.prog[index]? = some g ∧ SFunc.RunP (StepIn T) cert.prog ctx s' g o ∧
      s'.stack = [sel] ∧ s'.memory.ByteEq c0InitMem ∧ s'.world = w := by
  cases hit : findSelector sel fuel c0_dispatch_head with
  | none => rw [hit] at lookup; cases lookup
  | some r =>
    have eq : r.val = index := Option.some.inj (by simpa only [hit, Option.map_some] using lookup)
    subst index
    apply c0_to_selector length (fun eq => first (selector.symm.trans eq)) run stack memory world
    intro s' body st m w'
    rw [selector] at st
    exact r.property.enter body st m w'

end Blanc.Lift.UniswapV4.PoolManager
