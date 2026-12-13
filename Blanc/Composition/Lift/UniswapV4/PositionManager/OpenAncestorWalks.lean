import Blanc.Composition.Lift.UniswapV4.PositionManager.ShellLock
import Blanc.Composition.Lift.UniswapV4.PositionManager.ShellReadsWalk
import Blanc.Composition.Lift.UniswapV4.PositionManager.SubscribePairWalk
import Blanc.Composition.Lift.UniswapV4.PositionManager.TransferKit

/-!
# Open-ancestor helpers for the per-call subscriber invariant

Three compact bytecode facts for an **unfinished** `PositionManager` ancestor `F` paused at a
non-static spawn node `x` leading to a withdrawal call `c`:

1. **`noHash_after_nonStatic`**: in `subscribe`, `unsubscribe`, `transferFrom`,
   `safeTransferFrom`, and `safeTransferFromData`, no `KECCAK256` runs at or after any non-static
   message operation (`hashedAt? (bare y) = none` for every `y ∈ spine x.run`). Consequently, every
   hashing step of `F` already lies strictly before `x` (hence in `c.before`).
2. **`shell_spawn_entryClear`**: in `modifyLiquidities` or `modifyLiquiditiesWithoutUnlock`, any
   spawn node on `F`'s spine implies the lock's low 160 bits were zero at entry (`isNotLocked`
   precedes every spawn).
3. **`callback_spawn_fromManager`**: in `unlockCallback`, any spawn node on `F`'s spine implies
   `F.start.context.caller = poolManager` (`onlyPoolManager` precedes every spawn).
-/

namespace Blanc.Lift.UniswapV4.PositionManager.OpenAncestorWalks

open Jaune Blanc.Lift Blanc.Chain
open Blanc.Lift.UniswapV4.PositionManager
open Blanc.Lift.UniswapV4.PositionManager.ShellMasks
open Blanc.Lift.UniswapV4.PositionManager.ShellLock
open Blanc.Lift.UniswapV4.PositionManager.ShellReads
open Blanc.Lift.UniswapV4.PositionManager.ShellReadsWalk
open Blanc.Lift.UniswapV4.PositionManager.SubscribeSites (SubscribeEntry)
open Blanc.Lift.UniswapV4.PositionManager.TransferWalk (TransferEntry)
open Blanc.Lift.UniswapV4.PoolManager (SelectorRoute findSelector)

/-! ## 1. No `KECCAK256` at or after any non-static message operation -/

/-- Whether a `NextOp` is a non-static message operation. -/
def isNonStaticMsg : NextOp → Bool
  | .message .staticcall => false
  | .message _ => true
  | _ => false

/-- `SFunc` executes no `KECCAK256`, given entry mask `hm`. -/
def noHashB (hm : List Bool) : SFunc → Bool
  | .branch f g => noHashB hm f && noHashB hm g
  | .branchTo f k => noHashB hm f && hm.getD k false
  | .last _ | .ret | .undefined => true
  | .next (.plain .keccak256) _ => false
  | .next _ f => noHashB hm f
  | .dest f | .pcAt _ f => noHashB hm f
  | .jump k => hm.getD k false
  | .callNext k f => hm.getD k false && noHashB hm f

/-- `SFunc` executes no non-static message operation, given entry mask `qm`. -/
def noNonStaticB (qm : List Bool) : SFunc → Bool
  | .branch f g => noNonStaticB qm f && noNonStaticB qm g
  | .branchTo f k => noNonStaticB qm f && qm.getD k false
  | .last _ | .ret | .undefined => true
  | .next op f => !isNonStaticMsg op && noNonStaticB qm f
  | .dest f | .pcAt _ f => noNonStaticB qm f
  | .jump k => qm.getD k false
  | .callNext k f => qm.getD k false && noNonStaticB qm f

/-- Every non-static message op in `SFunc` is followed by `noHashB hm`. -/
def noHashAfterCallB (hm qm am : List Bool) : SFunc → Bool
  | .branch f g => noHashAfterCallB hm qm am f && noHashAfterCallB hm qm am g
  | .branchTo f k => noHashAfterCallB hm qm am f && am.getD k false
  | .last _ | .ret | .undefined => true
  | .next op f => if isNonStaticMsg op then noHashB hm f else noHashAfterCallB hm qm am f
  | .dest f | .pcAt _ f => noHashAfterCallB hm qm am f
  | .jump k => am.getD k false
  | .callNext k f =>
    (qm.getD k false && noHashAfterCallB hm qm am f) || (am.getD k false && noHashB hm f)

private def iterMask (step : List Bool → List Bool) : Nat → List Bool → List Bool
  | 0, m => m
  | n + 1, m => iterMask step n (step m)

private def noHashMask : List Bool :=
  iterMask (fun m => cert.prog.map (noHashB m)) 16 (List.replicate cert.prog.length true)

private def noNonStaticMask : List Bool :=
  iterMask (fun m => cert.prog.map (noNonStaticB m)) 16 (List.replicate cert.prog.length true)

private def afterCallMask : List Bool :=
  iterMask (fun m => cert.prog.map (noHashAfterCallB noHashMask noNonStaticMask m)) 16
    (List.replicate cert.prog.length true)

private def entriesOk (prog : List SFunc) (mask : List Bool) (check : SFunc → Bool) : Bool :=
  (List.zip prog mask).all fun (f, b) => !b || check f

private theorem entriesOk_get {prog : List SFunc} {mask : List Bool} {check : SFunc → Bool}
    (ok : entriesOk prog mask check = true) {k : Nat} {g : SFunc}
    (hg : prog[k]? = some g) (hm : mask.getD k false = true) : check g = true := by
  have hk : k < prog.length := by
    cases hlt : decide (k < prog.length) with
    | true => exact of_decide_eq_true hlt
    | false =>
      rw [List.getElem?_eq_none (Nat.le_of_not_lt (of_decide_eq_false hlt))] at hg
      cases hg
  have hkm : k < mask.length := by
    cases hlt : decide (k < mask.length) with
    | true => exact of_decide_eq_true hlt
    | false =>
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt (of_decide_eq_false hlt))] at hm
      cases hm
  have hzip : (prog[k], mask[k]) ∈ List.zip prog mask := by
    have hlt : k < (List.zip prog mask).length := by rw [List.length_zip]; exact Nat.lt_min.mpr ⟨hk, hkm⟩
    have := List.getElem_mem hlt
    simpa only [List.getElem_zip] using this
  have hall := List.all_eq_true.mp ok _ hzip
  have hgEq : prog[k] = g := Option.some.inj ((List.getElem?_eq_getElem hk).symm.trans hg)
  have hmEq : mask[k] = true := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkm] at hm
    exact hm
  rw [hgEq, hmEq] at hall
  simpa only [Bool.not_true, Bool.false_or] using hall

private theorem noHashMask_ok : entriesOk cert.prog noHashMask (noHashB noHashMask) = true := by
  decide +kernel

private theorem noNonStaticMask_ok :
    entriesOk cert.prog noNonStaticMask (noNonStaticB noNonStaticMask) = true := by
  decide +kernel

private theorem afterCallMask_ok :
    entriesOk cert.prog afterCallMask (noHashAfterCallB noHashMask noNonStaticMask afterCallMask) = true := by
  decide +kernel

private theorem hashedAt_none_of_op_ne {x : Frame.Run.Node}
    (hne : x.start.context.code.getOp x.start.pc ≠ some (.next (.plain .keccak256))) :
    hashedAt? (bare x) = none := by
  unfold hashedAt? bare Frame.Running.getOp
  cases hop : x.start.context.code.getOp x.start.pc with
  | none => rfl
  | some op =>
    cases op with
    | halt _ | jump _ => rfl
    | next n =>
      cases n with
      | plain p =>
        cases p <;> first | rfl | exact (hne hop).elim
      | _ => rfl

private theorem noHash_sound {nd : Frame.Run.Node} {f : SFunc} {endN : Option Frame.Run.Node}
    (run : SFunc.RunPrefix cert nd f endN) (ok : noHashB noHashMask f = true)
    (post : ∀ m, endN = some m → ∀ y ∈ Frame.Run.spine m.run, hashedAt? (bare y) = none) :
    ∀ y ∈ Frame.Run.spine nd.run, hashedAt? (bare y) = none := by
  induction run with
  | zero _ hop hpn _ _ ih =>
    intro y hy
    rw [spine_of_parentNext_some hpn, List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact hashedAt_none_of_op_ne (by rw [hop]; intro h; cases h)
    · exact ih (Bool.and_eq_true_iff.mp ok).1 post y hy
  | succ _ _ _ hop hpn _ _ ih =>
    intro y hy
    rw [spine_of_parentNext_some hpn, List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact hashedAt_none_of_op_ne (by rw [hop]; intro h; cases h)
    · exact ih (Bool.and_eq_true_iff.mp ok).2 post y hy
  | toZero _ hop hpn _ _ ih =>
    intro y hy
    rw [spine_of_parentNext_some hpn, List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact hashedAt_none_of_op_ne (by rw [hop]; intro h; cases h)
    · exact ih (Bool.and_eq_true_iff.mp ok).1 post y hy
  | toSucc _ _ _ hg hop hpn _ _ ih =>
    intro y hy
    rw [spine_of_parentNext_some hpn, List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact hashedAt_none_of_op_ne (by rw [hop]; intro h; cases h)
    · exact ih (entriesOk_get noHashMask_ok hg (Bool.and_eq_true_iff.mp ok).2) post y hy
  | last hop _ last _ =>
    intro y hy
    rw [spine_of_parentNext_none last, List.mem_singleton] at hy
    subst hy
    exact hashedAt_none_of_op_ne (by rw [hop]; intro h; cases h)
  | @next _ _ op f _ hop _ hpn _ _ ih =>
    intro y hy
    rw [spine_of_parentNext_some hpn, List.mem_cons] at hy
    have hnotK : op ≠ .plain .keccak256 := by
      intro eq; subst eq; simp only [noHashB, Bool.false_eq_true] at ok
    have ok' : noHashB noHashMask f = true := by
      cases op with
      | plain p => cases p <;> first | exact ok | exact (hnotK rfl).elim
      | _ => exact ok
    rcases hy with rfl | hy
    · exact hashedAt_none_of_op_ne (by rw [hop]; intro h; exact hnotK (Op.next.inj (Option.some.inj h)))
    · exact ih ok' post y hy
  | dest hop hpn _ _ ih =>
    intro y hy
    rw [spine_of_parentNext_some hpn, List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact hashedAt_none_of_op_ne (by rw [hop]; intro h; cases h)
    · exact ih ok post y hy
  | jump _ hg hop hpn _ _ ih =>
    intro y hy
    rw [spine_of_parentNext_some hpn, List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact hashedAt_none_of_op_ne (by rw [hop]; intro h; cases h)
    · exact ih (entriesOk_get noHashMask_ok hg ok) post y hy
  | callHalt _ hg hop hpn _ _ ih =>
    intro y hy
    rw [spine_of_parentNext_some hpn, List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact hashedAt_none_of_op_ne (by rw [hop]; intro h; cases h)
    · exact ih (entriesOk_get noHashMask_ok hg (Bool.and_eq_true_iff.mp ok).1) (fun _ h => by cases h) y hy
  | callRet _ _ hg hop hpn _ _ _ _ ihSub ihCont =>
    intro y hy
    rw [spine_of_parentNext_some hpn, List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact hashedAt_none_of_op_ne (by rw [hop]; intro h; cases h)
    · exact ihSub (entriesOk_get noHashMask_ok hg (Bool.and_eq_true_iff.mp ok).1)
        (fun m hm => by cases Option.some.inj hm; exact ihCont (Bool.and_eq_true_iff.mp ok).2 post) y hy
  | ret _ hop hpn _ =>
    intro y hy
    rw [spine_of_parentNext_some hpn, List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact hashedAt_none_of_op_ne (by rw [hop]; intro h; cases h)
    · exact post _ rfl y hy
  | pcAt hop _ hpn _ _ _ ih =>
    intro y hy
    rw [spine_of_parentNext_some hpn, List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact hashedAt_none_of_op_ne (by rw [hop]; intro h; cases Op.next.inj (Option.some.inj h))
    · exact ih ok post y hy
  | @cut _ f hop last =>
    intro y hy
    rw [spine_of_parentNext_none last, List.mem_singleton] at hy
    subst hy
    cases f with
    | next op _ =>
      have hne : op ≠ .plain .keccak256 := by
        intro eq; subst eq; simp only [noHashB, Bool.false_eq_true] at ok
      exact hashedAt_none_of_op_ne (by rw [hop]; intro h; exact hne (Op.next.inj (Option.some.inj h)))
    | pcAt _ _ =>
      exact hashedAt_none_of_op_ne (by rw [hop]; intro h; cases Op.next.inj (Option.some.inj h))
    | branch _ _ | branchTo _ _ | last _ | dest _ | jump _ | callNext _ _ | ret | undefined =>
      exact hashedAt_none_of_op_ne (by rw [hop]; intro h; cases h)

private theorem noNonStatic_sound {nd : Frame.Run.Node} {f : SFunc} {endN : Option Frame.Run.Node}
    (run : SFunc.RunPrefix cert nd f endN) (ok : noNonStaticB noNonStaticMask f = true)
    (post : ∀ m, endN = some m → ∀ x ∈ Frame.Run.spine m.run,
      ∀ op, x.start.context.code.getOp x.start.pc = some (.next op) → isNonStaticMsg op = false) :
    ∀ x ∈ Frame.Run.spine nd.run,
      ∀ op, x.start.context.code.getOp x.start.pc = some (.next op) → isNonStaticMsg op = false := by
  induction run with
  | zero _ hop hpn _ _ ih =>
    intro x hx op hget
    rw [spine_of_parentNext_some hpn, List.mem_cons] at hx
    rcases hx with rfl | hx
    · rw [hop] at hget; cases hget
    · exact ih (Bool.and_eq_true_iff.mp ok).1 post x hx op hget
  | succ _ _ _ hop hpn _ _ ih =>
    intro x hx op hget
    rw [spine_of_parentNext_some hpn, List.mem_cons] at hx
    rcases hx with rfl | hx
    · rw [hop] at hget; cases hget
    · exact ih (Bool.and_eq_true_iff.mp ok).2 post x hx op hget
  | toZero _ hop hpn _ _ ih =>
    intro x hx op hget
    rw [spine_of_parentNext_some hpn, List.mem_cons] at hx
    rcases hx with rfl | hx
    · rw [hop] at hget; cases hget
    · exact ih (Bool.and_eq_true_iff.mp ok).1 post x hx op hget
  | toSucc _ _ _ hg hop hpn _ _ ih =>
    intro x hx op hget
    rw [spine_of_parentNext_some hpn, List.mem_cons] at hx
    rcases hx with rfl | hx
    · rw [hop] at hget; cases hget
    · exact ih (entriesOk_get noNonStaticMask_ok hg (Bool.and_eq_true_iff.mp ok).2) post x hx op hget
  | last hop _ last _ =>
    intro x hx op hget
    rw [spine_of_parentNext_none last, List.mem_singleton] at hx
    subst hx; rw [hop] at hget; cases hget
  | @next _ _ op0 _ _ hop _ hpn _ _ ih =>
    intro x hx op hget
    have hns : isNonStaticMsg op0 = false := by
      have := (Bool.and_eq_true_iff.mp ok).1
      simpa only [Bool.not_eq_true'] using this
    rw [spine_of_parentNext_some hpn, List.mem_cons] at hx
    rcases hx with rfl | hx
    · rw [hop] at hget; cases Op.next.inj (Option.some.inj hget); exact hns
    · exact ih (Bool.and_eq_true_iff.mp ok).2 post x hx op hget
  | dest hop hpn _ _ ih =>
    intro x hx op hget
    rw [spine_of_parentNext_some hpn, List.mem_cons] at hx
    rcases hx with rfl | hx
    · rw [hop] at hget; cases hget
    · exact ih ok post x hx op hget
  | jump _ hg hop hpn _ _ ih =>
    intro x hx op hget
    rw [spine_of_parentNext_some hpn, List.mem_cons] at hx
    rcases hx with rfl | hx
    · rw [hop] at hget; cases hget
    · exact ih (entriesOk_get noNonStaticMask_ok hg ok) post x hx op hget
  | callHalt _ hg hop hpn _ _ ih =>
    intro x hx op hget
    rw [spine_of_parentNext_some hpn, List.mem_cons] at hx
    rcases hx with rfl | hx
    · rw [hop] at hget; cases hget
    · exact ih (entriesOk_get noNonStaticMask_ok hg (Bool.and_eq_true_iff.mp ok).1)
        (fun _ h => by cases h) x hx op hget
  | callRet _ _ hg hop hpn _ _ _ _ ihSub ihCont =>
    intro x hx op hget
    rw [spine_of_parentNext_some hpn, List.mem_cons] at hx
    rcases hx with rfl | hx
    · rw [hop] at hget; cases hget
    · exact ihSub (entriesOk_get noNonStaticMask_ok hg (Bool.and_eq_true_iff.mp ok).1)
        (fun m hm => by cases Option.some.inj hm; exact ihCont (Bool.and_eq_true_iff.mp ok).2 post)
        x hx op hget
  | ret _ hop hpn _ =>
    intro x hx op hget
    rw [spine_of_parentNext_some hpn, List.mem_cons] at hx
    rcases hx with rfl | hx
    · rw [hop] at hget; cases hget
    · exact post _ rfl x hx op hget
  | pcAt hop _ hpn _ _ _ ih =>
    intro x hx op hget
    rw [spine_of_parentNext_some hpn, List.mem_cons] at hx
    rcases hx with rfl | hx
    · rw [hop] at hget; cases Op.next.inj (Option.some.inj hget); rfl
    · exact ih ok post x hx op hget
  | @cut _ f hop last =>
    intro x hx op hget
    rw [spine_of_parentNext_none last, List.mem_singleton] at hx
    subst hx
    rw [hop] at hget
    cases f with
    | next op0 _ =>
      dsimp only [SFunc.headOp] at hget
      cases Op.next.inj (Option.some.inj hget)
      have := (Bool.and_eq_true_iff.mp ok).1
      simpa only [Bool.not_eq_true'] using this
    | pcAt _ _ =>
      dsimp only [SFunc.headOp] at hget
      cases Op.next.inj (Option.some.inj hget); rfl
    | branch _ _ | branchTo _ _ | last _ | dest _ | jump _ | callNext _ _ | ret | undefined =>
      dsimp only [SFunc.headOp] at hget; cases hget

/-- Helper for `noNonStatic_sound` on a prefix strictly before `mid`. -/
private theorem noNonStatic_before_mid {nd mid : Frame.Run.Node} {f : SFunc}
    (run : SFunc.RunPrefix cert nd f (some mid)) (ok : noNonStaticB noNonStaticMask f = true)
    {x : Frame.Run.Node} (hx : x ∈ Frame.Run.spine nd.run) (notMid : x ∉ Frame.Run.spine mid.run)
    {op : NextOp} (hget : x.start.context.code.getOp x.start.pc = some (.next op)) :
    isNonStaticMsg op = false := by
  have aux : ∀ {nd : Frame.Run.Node} {f : SFunc} {endN : Option Frame.Run.Node},
      SFunc.RunPrefix cert nd f endN → noNonStaticB noNonStaticMask f = true →
      ∀ x ∈ Frame.Run.spine nd.run, (∀ m, endN = some m → x ∉ Frame.Run.spine m.run) →
      ∀ op, x.start.context.code.getOp x.start.pc = some (.next op) → isNonStaticMsg op = false := by
    intro nd f endN run ok
    induction run with
    | zero _ hop hpn _ _ ih =>
      intro x hx notE op hget
      rw [spine_of_parentNext_some hpn, List.mem_cons] at hx
      rcases hx with rfl | hx
      · rw [hop] at hget; cases hget
      · exact ih (Bool.and_eq_true_iff.mp ok).1 x hx notE op hget
    | succ _ _ _ hop hpn _ _ ih =>
      intro x hx notE op hget
      rw [spine_of_parentNext_some hpn, List.mem_cons] at hx
      rcases hx with rfl | hx
      · rw [hop] at hget; cases hget
      · exact ih (Bool.and_eq_true_iff.mp ok).2 x hx notE op hget
    | toZero _ hop hpn _ _ ih =>
      intro x hx notE op hget
      rw [spine_of_parentNext_some hpn, List.mem_cons] at hx
      rcases hx with rfl | hx
      · rw [hop] at hget; cases hget
      · exact ih (Bool.and_eq_true_iff.mp ok).1 x hx notE op hget
    | toSucc _ _ _ hg hop hpn _ _ ih =>
      intro x hx notE op hget
      rw [spine_of_parentNext_some hpn, List.mem_cons] at hx
      rcases hx with rfl | hx
      · rw [hop] at hget; cases hget
      · exact ih (entriesOk_get noNonStaticMask_ok hg (Bool.and_eq_true_iff.mp ok).2) x hx notE op hget
    | last hop _ last _ =>
      intro x hx _ op hget
      rw [spine_of_parentNext_none last, List.mem_singleton] at hx
      subst hx; rw [hop] at hget; cases hget
    | @next _ _ op0 _ _ hop _ hpn _ _ ih =>
      intro x hx notE op hget
      rw [spine_of_parentNext_some hpn, List.mem_cons] at hx
      rcases hx with rfl | hx
      · rw [hop] at hget; cases Op.next.inj (Option.some.inj hget)
        have := (Bool.and_eq_true_iff.mp ok).1
        simpa only [Bool.not_eq_true'] using this
      · exact ih (Bool.and_eq_true_iff.mp ok).2 x hx notE op hget
    | dest hop hpn _ _ ih =>
      intro x hx notE op hget
      rw [spine_of_parentNext_some hpn, List.mem_cons] at hx
      rcases hx with rfl | hx
      · rw [hop] at hget; cases hget
      · exact ih ok x hx notE op hget
    | jump _ hg hop hpn _ _ ih =>
      intro x hx notE op hget
      rw [spine_of_parentNext_some hpn, List.mem_cons] at hx
      rcases hx with rfl | hx
      · rw [hop] at hget; cases hget
      · exact ih (entriesOk_get noNonStaticMask_ok hg ok) x hx notE op hget
    | callHalt _ hg hop hpn _ _ ih =>
      intro x hx _ op hget
      rw [spine_of_parentNext_some hpn, List.mem_cons] at hx
      rcases hx with rfl | hx
      · rw [hop] at hget; cases hget
      · exact ih (entriesOk_get noNonStaticMask_ok hg (Bool.and_eq_true_iff.mp ok).1)
          x hx (fun _ h => by cases h) op hget
    | @callRet _ _ mid _ _ _ _ _ _ _ hg hop hpn _ _ _ _ ihSub ihCont =>
      intro x hx notE op hget
      rw [spine_of_parentNext_some hpn, List.mem_cons] at hx
      rcases hx with rfl | hx
      · rw [hop] at hget; cases hget
      · by_cases xM : x ∈ Frame.Run.spine mid.run
        · exact ihCont (Bool.and_eq_true_iff.mp ok).2 x xM notE op hget
        · exact ihSub (entriesOk_get noNonStaticMask_ok hg (Bool.and_eq_true_iff.mp ok).1)
            x hx (fun m hm => by cases Option.some.inj hm; exact xM) op hget
    | ret _ hop hpn _ =>
      intro x hx notE op hget
      rw [spine_of_parentNext_some hpn, List.mem_cons] at hx
      rcases hx with rfl | hx
      · rw [hop] at hget; cases hget
      · exact (notE _ rfl hx).elim
    | pcAt hop _ hpn _ _ _ ih =>
      intro x hx notE op hget
      rw [spine_of_parentNext_some hpn, List.mem_cons] at hx
      rcases hx with rfl | hx
      · rw [hop] at hget; cases Op.next.inj (Option.some.inj hget); rfl
      · exact ih ok x hx notE op hget
    | @cut _ f hop last =>
      intro x hx _ op hget
      rw [spine_of_parentNext_none last, List.mem_singleton] at hx
      subst hx
      rw [hop] at hget
      cases f with
      | next op0 _ =>
        dsimp only [SFunc.headOp] at hget
        cases Op.next.inj (Option.some.inj hget)
        have := (Bool.and_eq_true_iff.mp ok).1
        simpa only [Bool.not_eq_true'] using this
      | pcAt _ _ =>
        dsimp only [SFunc.headOp] at hget
        cases Op.next.inj (Option.some.inj hget); rfl
      | branch _ _ | branchTo _ _ | last _ | dest _ | jump _ | callNext _ _ | ret | undefined =>
        dsimp only [SFunc.headOp] at hget; cases hget
  exact aux run ok x hx (fun m hm => by cases Option.some.inj hm; exact notMid) op hget

private theorem noHashAfterCall_sound {nd : Frame.Run.Node} {f : SFunc} {endN : Option Frame.Run.Node}
    (run : SFunc.RunPrefix cert nd f endN)
    (ok : noHashAfterCallB noHashMask noNonStaticMask afterCallMask f = true)
    (postCall : ∀ m, endN = some m → ∀ x ∈ Frame.Run.spine m.run,
      ∀ op, x.start.context.code.getOp x.start.pc = some (.next op) → isNonStaticMsg op = true →
      ∀ y ∈ Frame.Run.spine x.run, hashedAt? (bare y) = none)
    (postHash : ∀ m, endN = some m → ∀ y ∈ Frame.Run.spine m.run, hashedAt? (bare y) = none) :
    ∀ x ∈ Frame.Run.spine nd.run,
      ∀ op, x.start.context.code.getOp x.start.pc = some (.next op) → isNonStaticMsg op = true →
      ∀ y ∈ Frame.Run.spine x.run, hashedAt? (bare y) = none := by
  induction run with
  | zero _ hop hpn _ _ ih =>
    intro x hx op hget hns y hy
    rw [spine_of_parentNext_some hpn, List.mem_cons] at hx
    rcases hx with rfl | hx
    · rw [hop] at hget; cases hget
    · exact ih (Bool.and_eq_true_iff.mp ok).1 postCall postHash x hx op hget hns y hy
  | succ _ _ _ hop hpn _ _ ih =>
    intro x hx op hget hns y hy
    rw [spine_of_parentNext_some hpn, List.mem_cons] at hx
    rcases hx with rfl | hx
    · rw [hop] at hget; cases hget
    · exact ih (Bool.and_eq_true_iff.mp ok).2 postCall postHash x hx op hget hns y hy
  | toZero _ hop hpn _ _ ih =>
    intro x hx op hget hns y hy
    rw [spine_of_parentNext_some hpn, List.mem_cons] at hx
    rcases hx with rfl | hx
    · rw [hop] at hget; cases hget
    · exact ih (Bool.and_eq_true_iff.mp ok).1 postCall postHash x hx op hget hns y hy
  | toSucc _ _ _ hg hop hpn _ _ ih =>
    intro x hx op hget hns y hy
    rw [spine_of_parentNext_some hpn, List.mem_cons] at hx
    rcases hx with rfl | hx
    · rw [hop] at hget; cases hget
    · exact ih (entriesOk_get afterCallMask_ok hg (Bool.and_eq_true_iff.mp ok).2) postCall postHash
        x hx op hget hns y hy
  | last hop _ last _ =>
    intro x hx op hget _ _ _
    rw [spine_of_parentNext_none last, List.mem_singleton] at hx
    subst hx; rw [hop] at hget; cases hget
  | @next _ _ op0 _ _ hop _ hpn _ sub ih =>
    intro x hx op hget hns y hy
    rw [spine_of_parentNext_some hpn, List.mem_cons] at hx
    rcases hx with rfl | hx
    · rw [hop] at hget; cases Op.next.inj (Option.some.inj hget)
      simp only [noHashAfterCallB, hns, ite_true] at ok
      rw [spine_of_parentNext_some hpn, List.mem_cons] at hy
      rcases hy with rfl | hy
      · exact hashedAt_none_of_op_ne (by rw [hop]; intro h; cases Op.next.inj (Option.some.inj h); cases hns)
      · exact noHash_sound sub ok postHash y hy
    · by_cases h0 : isNonStaticMsg op0 = true
      · simp only [noHashAfterCallB, h0, ite_true] at ok
        exact noHash_sound sub ok postHash y (spine_mem_spine_trans hx hy)
      · have h0f : isNonStaticMsg op0 = false := Bool.eq_false_iff.mpr h0
        simp only [noHashAfterCallB, h0f, Bool.false_eq_true, ite_false] at ok
        exact ih ok postCall postHash x hx op hget hns y hy
  | dest hop hpn _ _ ih =>
    intro x hx op hget hns y hy
    rw [spine_of_parentNext_some hpn, List.mem_cons] at hx
    rcases hx with rfl | hx
    · rw [hop] at hget; cases hget
    · exact ih ok postCall postHash x hx op hget hns y hy
  | jump _ hg hop hpn _ _ ih =>
    intro x hx op hget hns y hy
    rw [spine_of_parentNext_some hpn, List.mem_cons] at hx
    rcases hx with rfl | hx
    · rw [hop] at hget; cases hget
    · exact ih (entriesOk_get afterCallMask_ok hg ok) postCall postHash x hx op hget hns y hy
  | callHalt _ hg hop hpn _ sub ih =>
    intro x hx op hget hns y hy
    rw [spine_of_parentNext_some hpn, List.mem_cons] at hx
    rcases hx with rfl | hx
    · rw [hop] at hget; cases hget
    · rcases Bool.or_eq_true_iff.mp ok with hq | ha
      · have hq1 := (Bool.and_eq_true_iff.mp hq).1
        have bad := noNonStatic_sound sub (entriesOk_get noNonStaticMask_ok hg hq1)
          (fun _ h => by cases h) x hx op hget
        rw [bad] at hns; cases hns
      · exact ih (entriesOk_get afterCallMask_ok hg (Bool.and_eq_true_iff.mp ha).1)
          (fun _ h => by cases h) (fun _ h => by cases h) x hx op hget hns y hy
  | @callRet _ _ mid _ _ _ _ _ _ _ hg hop hpn _ sub _ cont ihSub ihCont =>
    intro x hx op hget hns y hy
    rw [spine_of_parentNext_some hpn, List.mem_cons] at hx
    rcases hx with rfl | hx
    · rw [hop] at hget; cases hget
    · rcases Bool.or_eq_true_iff.mp ok with hq | ha
      · obtain ⟨hq1, hq2⟩ := Bool.and_eq_true_iff.mp hq
        by_cases xInMid : x ∈ Frame.Run.spine mid.run
        · exact ihCont hq2 postCall postHash x xInMid op hget hns y hy
        · have bad := noNonStatic_before_mid sub (entriesOk_get noNonStaticMask_ok hg hq1) hx xInMid hget
          rw [bad] at hns; cases hns
      · obtain ⟨ha1, ha2⟩ := Bool.and_eq_true_iff.mp ha
        have midNoHash : ∀ m, some mid = some m → ∀ z ∈ Frame.Run.spine m.run, hashedAt? (bare z) = none :=
          fun m hm z hz => by cases Option.some.inj hm; exact noHash_sound cont ha2 postHash z hz
        exact ihSub (entriesOk_get afterCallMask_ok hg ha1)
          (fun m hm z hz _ _ _ w hw => midNoHash m hm w (spine_mem_spine_trans hz hw))
          midNoHash x hx op hget hns y hy
  | ret _ hop hpn _ =>
    intro x hx op hget hns y hy
    rw [spine_of_parentNext_some hpn, List.mem_cons] at hx
    rcases hx with rfl | hx
    · rw [hop] at hget; cases hget
    · exact postCall _ rfl x hx op hget hns y hy
  | pcAt hop _ hpn _ _ _ ih =>
    intro x hx op hget hns y hy
    rw [spine_of_parentNext_some hpn, List.mem_cons] at hx
    rcases hx with rfl | hx
    · rw [hop] at hget; cases Op.next.inj (Option.some.inj hget); cases hns
    · exact ih ok postCall postHash x hx op hget hns y hy
  | cut hop last =>
    intro x hx op hget hns y hy
    rw [spine_of_parentNext_none last, List.mem_singleton] at hx
    subst hx
    rw [spine_of_parentNext_none last, List.mem_singleton] at hy
    subst hy
    exact hashedAt_none_of_op_ne (by rw [hget]; intro h; cases Op.next.inj (Option.some.inj h); cases hns)

/-- The five open-ancestor entries that write subscriber/info words (`subscribe`, `unsubscribe`,
`transferFrom`, `safeTransferFrom`, `safeTransferFromData`) all satisfy `afterCallMask`. -/
private theorem five_entries_afterCall :
    afterCallMask.getD 343 false = true ∧
    afterCallMask.getD 362 false = true ∧
    afterCallMask.getD 341 false = true ∧
    afterCallMask.getD 346 false = true ∧
    afterCallMask.getD 363 false = true := by
  decide +kernel

/-- Short-input path (`t_000e_c1`) has no non-static message ops. -/
private theorem short_noNonStatic : noNonStaticB noNonStaticMask t_000e_c1 = true := by
  decide +kernel

/-- No `KECCAK256` runs at or after any non-static message op in any frame routed to an entry `idx`
with `afterCallMask.getD idx false = true`. -/
private theorem noHashAfterNonStatic_of_route {F : Frame.Run.Node} {sel : U256} {idx : Nat} {g : SFunc}
    (selWord : Bytes.toU256 (F.start.context.calldata.sliceD 0 32 0) >>> (Bytes.toU256 [0xe0]).toNat = sel)
    (neFirst : sel ≠ Bytes.toU256 [0x2a, 0x3e, 0x3a])
    (found : (findSelector sel 60 t_0032_c0).map Subtype.val = some idx)
    (hg : cert.prog[idx]? = some g)
    (ham : afterCallMask.getD idx false = true)
    (hs : SFunc.RunPrefix cert F t_0000_c0 none)
    (hst : F.start.state.stack = [])
    (hm : F.start.state.memory.ByteEq Memory.empty) :
    ∀ x ∈ Frame.Run.spine F.run, ∀ op, x.start.context.code.getOp x.start.pc = some (.next op) →
      isNonStaticMsg op = true → ∀ y ∈ Frame.Run.spine x.run, hashedAt? (bare y) = none := by
  have hroute : Nonempty (SelectorRoute sel t_0032_c0 idx) := by
    obtain ⟨r, hr, heq⟩ := Option.map_eq_some_iff.mp found
    exact ⟨heq ▸ r.property⟩
  obtain ⟨route⟩ := hroute
  let R : Frame.Run.Node → Option Frame.Run.Node → Prop := fun nd _ =>
    ∀ x ∈ Frame.Run.spine nd.run, ∀ op, x.start.context.code.getOp x.start.pc = some (.next op) →
      isNonStaticMsg op = true → ∀ y ∈ Frame.Run.spine x.run, hashedAt? (bare y) = none
  have : SpineStep R := ⟨fun hop quiet _ hnext k x hx op hget hns y hy => by
    rw [spine_of_parentNext_some hnext, List.mem_cons] at hx
    rcases hx with rfl | hx
    · dsimp only [Frame.Running.getOp] at hop
      rw [hop] at hget
      cases Option.some.inj hget
      cases op with
      | message _ => cases quiet
      | _ => cases hns
    · exact k x hx op hget hns y hy⟩
  have : SpineCut R := ⟨fun hop quiet _ last x hx op hget hns _ _ => by
    rw [spine_of_parentNext_none last, List.mem_singleton] at hx
    subst hx
    dsimp only [Frame.Running.getOp] at hop
    rw [hop] at hget
    cases Option.some.inj hget
    cases op with
    | message _ => cases quiet
    | _ => cases hns⟩
  have walk : ∀ nd, nd.start.context = F.start.context → SFunc.RunPrefix cert nd t_0000_c0 none →
      nd.start.state.stack = [] → nd.start.state.memory.ByteEq Memory.empty → R nd none := by
    intro nd hc hs hst hm
    have hw : nd.start.state.world = nd.start.state.world := rfl
    dsimp only [t_0000_c0] at hs
    repeat step_spine_input
    refine cpsPre_branch (R := R) hs hc hst hm hw ?_ ?_
    · intro nx _ short _ _ _ _ x hx op hget hns _ _
      have bad := noNonStatic_sound short short_noNonStatic (fun _ h => by cases h) x hx op hget
      rw [bad] at hns; cases hns
    · intro nx _ hs hc hst hm hw
      dsimp only [t_0022_c0] at hs
      repeat step_spine_input
      rw [show (Bytes.toU256 []).toNat = 0 from rfl, selWord] at hst
      refine cpsPre_branch (R := R) hs hc hst hm hw ?_ ?_
      · intro nx _ hs hc hst hm hw
        exact route.enterPrefix (R := R) hg hs hc hst hm hw fun nx hs _ _ _ _ =>
          noHashAfterCall_sound hs (entriesOk_get afterCallMask_ok hg ham)
            (fun _ h => by cases h) (fun _ h => by cases h)
      · intro _ nonzero _ _ _ _ _
        exact (neFirst (U256.eqCheck_ne_zero_iff.mp nonzero).symm).elim
  exact walk F rfl hs hst hm

/-- **1. No `KECCAK256` runs at or after any non-static spawn in `subscribe`, `unsubscribe`,
`transferFrom`, `safeTransferFrom`, or `safeTransferFromData`.** -/
theorem noHash_after_nonStatic_subscribe (e : SubscribeEntry) {F : Frame.Run.Node}
    (selWord : Bytes.toU256 (F.start.context.calldata.sliceD 0 32 0) >>> (Bytes.toU256 [0xe0]).toNat =
      e.selector)
    (hs : SFunc.RunPrefix cert F t_0000_c0 none)
    (hst : F.start.state.stack = []) (hm : F.start.state.memory.ByteEq Memory.empty) :
    ∀ x ∈ Frame.Run.spine F.run, ∀ op, x.start.context.code.getOp x.start.pc = some (.next op) →
      isNonStaticMsg op = true → ∀ y ∈ Frame.Run.spine x.run, hashedAt? (bare y) = none := by
  cases e with
  | subscribe =>
    exact noHashAfterNonStatic_of_route selWord (by decide) (idx := 343) (by decide +kernel)
      (show cert.prog[343]? = some t_0254_c343 from rfl) five_entries_afterCall.1 hs hst hm
  | unsubscribe =>
    exact noHashAfterNonStatic_of_route selWord (by decide) (idx := 362) (by decide +kernel)
      (show cert.prog[362]? = some t_01f5_c362 from rfl) five_entries_afterCall.2.1 hs hst hm

theorem noHash_after_nonStatic_transfer (e : TransferEntry) {F : Frame.Run.Node}
    (selWord : Bytes.toU256 (F.start.context.calldata.sliceD 0 32 0) >>> (Bytes.toU256 [0xe0]).toNat =
      e.selector)
    (hs : SFunc.RunPrefix cert F t_0000_c0 none)
    (hst : F.start.state.stack = []) (hm : F.start.state.memory.ByteEq Memory.empty) :
    ∀ x ∈ Frame.Run.spine F.run, ∀ op, x.start.context.code.getOp x.start.pc = some (.next op) →
      isNonStaticMsg op = true → ∀ y ∈ Frame.Run.spine x.run, hashedAt? (bare y) = none := by
  cases e with
  | transferFrom =>
    exact noHashAfterNonStatic_of_route selWord (by decide) (idx := 341) (by decide +kernel)
      (show cert.prog[341]? = some t_025e_c341 from rfl) five_entries_afterCall.2.2.1 hs hst hm
  | safeTransferFrom =>
    exact noHashAfterNonStatic_of_route selWord (by decide) (idx := 346) (by decide +kernel)
      (show cert.prog[346]? = some t_0245_c346 from rfl) five_entries_afterCall.2.2.2.1 hs hst hm
  | safeTransferFromData =>
    exact noHashAfterNonStatic_of_route selWord (by decide) (idx := 363) (by decide +kernel)
      (show cert.prog[363]? = some t_01f0_c363 from rfl) five_entries_afterCall.2.2.2.2 hs hst hm

/-! ## 2. Request shells check `isNotLocked` before any spawn -/

private theorem finishAhead_of_const {P : Frame.Run.Node → Prop} {Q : Frame.Run.Node → Spawn → Prop}
    {nd : Frame.Run.Node} {endN : Option Frame.Run.Node}
    (hP : ∀ x, P x) (hQ : ∀ x s, Q x s) : FinishAhead P Q nd endN :=
  fun _ _ => ⟨fun _ => hP _, fun s _ => hQ _ s⟩

private def decoderQuietMask : List Bool :=
  (List.range cert.prog.length).map [157, 176].contains

private theorem decoderQuiet_checked : entriesNoFinish false cert.prog decoderQuietMask = true := by
  decide +kernel

private theorem closeQuiet {P : Frame.Run.Node → Prop} {C : Frame.Run.Node → Spawn → Prop}
    {nd : Frame.Run.Node} {f : SFunc}
    (hs : SFunc.RunPrefix cert nd f none) (quiet : f.noFinish false quietMask = true) :
    FinishAhead P C nd none :=
  hs.finishAhead_of_tree quiet_checked (fun h => by cases h) quiet (fun _ h => by cases h)

/-- **2. Either request shell (`modifyLiquidities` or `modifyLiquiditiesWithoutUnlock`) spawns
nothing unless the lock's low 160 bits were zero at entry.** -/
theorem shell_spawn_entryClear (e : Shell) {F : Frame.Run.Node} {ctx : CallContext} {W0 : World}
    (selector : Bytes.toU256 (ctx.calldata.sliceD 0 32 0) >>> (Bytes.toU256 [0xe0]).toNat = e.selector)
    (long : 4 ≤ ctx.calldata.length) (sized : ctx.calldata.length < 2 ^ 128)
    (hs : SFunc.RunPrefix cert F t_0000_c0 none) (hc : F.start.context = ctx)
    (hst : F.start.state.stack = []) (hm : F.start.state.memory.ByteEq Memory.empty)
    (hw : F.start.state.world = W0) :
    ∀ x ∈ Frame.Run.spine F.run, ∀ s, nodeSpawn x = some s →
      (lockOf W0 ctx.recipient).toNat % 2 ^ 160 = 0 := by
  let C : Frame.Run.Node → Spawn → Prop := fun _ _ => (lockOf W0 ctx.recipient).toNat % 2 ^ 160 = 0
  suffices h : FinishAhead (fun _ => True) C F none from
    fun x hx s sp => (h x hx).2 s sp
  have route : Nonempty (SelectorRoute e.selector t_0032_c0 (match e with | .withoutUnlock => 349 | .modify => 367)) := by
    cases e
    · obtain ⟨r, _, heq⟩ := Option.map_eq_some_iff.mp
        (show (findSelector (Shell.selector .withoutUnlock) 60 t_0032_c0).map Subtype.val = some 349 by decide +kernel)
      exact ⟨heq ▸ r.property⟩
    · obtain ⟨r, _, heq⟩ := Option.map_eq_some_iff.mp
        (show (findSelector (Shell.selector .modify) 60 t_0032_c0).map Subtype.val = some 367 by decide +kernel)
      exact ⟨heq ▸ r.property⟩
  obtain ⟨route⟩ := route
  dsimp only [t_0000_c0] at hs
  repeat step_spine_input
  refine cpsPre_branch (R := FinishAhead (fun _ => True) C) hs hc hst hm hw ?_ ?_
  · intro nx short _ _ _ _ _
    refine (U256.eqCheck_eq_zero_iff.mp short (U256.ltCheck_eq_zero_of_toNat_le ?_)).elim
    rw [U256.toNat_toU256_of_lt (by omega)]
    exact long
  · intro nx _ hs hc hst hm hw
    dsimp only [t_0022_c0] at hs
    repeat step_spine_input
    rw [show (Bytes.toU256 []).toNat = 0 from rfl, selector] at hst
    refine cpsPre_branch (R := FinishAhead (fun _ => True) C) hs hc hst hm hw ?_ ?_
    · intro nx _ hs hc hst hm hw
      cases e with
      | withoutUnlock =>
        exact route.enterPrefix (R := FinishAhead (fun _ => True) C)
          (show cert.prog[349]? = some t_0236_c349 from rfl) hs hc hst hm hw fun nx hs hc hst hm hw => by
          dsimp only [t_0236_c349] at hs
          step_spine_all
          refine cpsPre_jump (R := FinishAhead (fun _ => True) C)
            (show cert.prog[90]? = some t_14d7_c90 from rfl) hs hc hst hm hw ?_
          intro nx hs hc hst hm hw
          dsimp only [t_14d7_c90] at hs
          repeat step_spine_input
          refine cpsPre_branch (R := FinishAhead (fun _ => True) C) hs hc hst hm hw ?_
            (fun nx _ hs _ _ _ _ => closeQuiet hs (by decide))
          intro nx _ hs hc hst hm hw
          dsimp only [t_14e4_c90] at hs
          repeat step_spine_input
          refine cpsPre_branch (R := FinishAhead (fun _ => True) C) hs hc hst hm hw ?_
            (fun nx _ hs _ _ _ _ => closeQuiet hs (by decide))
          intro nx _ hs hc hst hm hw
          dsimp only [t_14f6_c90] at hs
          repeat step_spine_input
          simp only [Fin.isValue, Fin.val_zero, List.set_cons_zero] at hst
          refine FinishAhead.call decoderQuiet_checked (fun h => by cases h) (by decide +kernel)
            rfl rfl hs hst fun _ nx sub wnx _ hc' stack hs => ?_
          have hw := (sub.world_eq_of_entry (k := 157) world_checked (by decide +kernel) rfl).trans (wnx.trans hw)
          obtain ⟨S1, len, hst⟩ := stack
          match S1, len with
          | [x, y], _ =>
          simp only [List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero,
            List.cons_append, List.nil_append] at hst
          have hm := Memory.ByteEq.refl nx.start.state.memory
          have hc := hc'.trans hc
          dsimp only [t_1503_c90] at hs
          repeat step_spine_input
          refine cpsPre_branch (R := FinishAhead (fun _ => True) C) hs hc hst hm hw ?_
            (fun nx _ hs _ _ _ _ => closeQuiet hs (by decide))
          intro nx _ hs hc hst hm hw
          dsimp only [t_1516_c90] at hs
          repeat step_spine_input
          simp only [Fin.isValue, Fin.val_zero, List.set_cons_zero] at hst
          refine FinishAhead.call decoderQuiet_checked (fun h => by cases h) (by decide +kernel)
            rfl rfl hs hst fun _ nx sub wnx _ hc' stack hs => ?_
          have hw := (sub.world_eq_of_entry (k := 176) world_checked (by decide +kernel) rfl).trans (wnx.trans hw)
          obtain ⟨S1, len, hst⟩ := stack
          match S1, len with
          | [p, q], _ =>
          simp only [List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero,
            List.cons_append, List.nil_append] at hst
          have hm := Memory.ByteEq.refl nx.start.state.memory
          have hc := hc'.trans hc
          dsimp only [t_1523_c90] at hs
          repeat step_spine_input
          refine cpsPre_branch (R := FinishAhead (fun _ => True) C) hs hc hst hm hw ?_
            (fun nx _ hs _ _ _ _ => closeQuiet hs (by decide))
          intro nx clear _ _ _ _ _
          exact finishAhead_of_const (fun _ => trivial) (fun _ _ => low_zero_of_and clear)
      | modify =>
        exact route.enterPrefix (R := FinishAhead (fun _ => True) C)
          (show cert.prog[367]? = some t_01dc_c367 from rfl) hs hc hst hm hw fun nx hs hc hst hm hw => by
          dsimp only [t_01dc_c367] at hs
          step_spine_all
          refine cpsPre_jump (R := FinishAhead (fun _ => True) C)
            (show cert.prog[108]? = some t_20c5_c108 from rfl) hs hc hst hm hw ?_
          intro nx hs hc hst hm hw
          dsimp only [t_20c5_c108] at hs
          repeat step_spine_input
          refine cpsPre_branch (R := FinishAhead (fun _ => True) C) hs hc hst hm hw ?_
            (fun nx _ hs _ _ _ _ => closeQuiet hs (by decide))
          intro nx _ hs hc hst hm hw
          dsimp only [t_20d2_c108] at hs
          repeat step_spine_input
          refine cpsPre_branch (R := FinishAhead (fun _ => True) C) hs hc hst hm hw ?_
            (fun nx _ hs _ _ _ _ => closeQuiet hs (by decide))
          intro nx _ hs hc hst hm hw
          dsimp only [t_20e4_c108] at hs
          repeat step_spine_input
          simp only [Fin.isValue, Fin.val_zero, List.set_cons_zero] at hst
          refine FinishAhead.call quiet_checked (fun h => by cases h) (by decide +kernel)
            rfl rfl hs hst fun _ nx sub wnx _ hc' stack hs => ?_
          have hw := (sub.world_eq_of_entry (k := 157) world_checked (by decide +kernel) rfl).trans (wnx.trans hw)
          obtain ⟨S1, len, hst⟩ := stack
          match S1, len with
          | [x, y], _ =>
          simp only [List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero,
            List.cons_append, List.nil_append] at hst
          have hm := Memory.ByteEq.refl nx.start.state.memory
          have hc := hc'.trans hc
          dsimp only [t_20f1_c108] at hs
          repeat step_spine_input
          refine cpsPre_branch (R := FinishAhead (fun _ => True) C) hs hc hst hm hw ?_
            (fun nx _ hs _ _ _ _ => closeQuiet hs (by decide))
          intro nx clear _ _ _ _ _
          exact finishAhead_of_const (fun _ => trivial) (fun _ _ => low_zero_of_and clear)
    · intro _ nonzero _ _ _ _ _
      have neFirst : e.selector ≠ Bytes.toU256 [0x2a, 0x3e, 0x3a] := by cases e <;> decide
      exact (neFirst (U256.eqCheck_ne_zero_iff.mp nonzero).symm).elim

/-! ## 3. `unlockCallback` checks `onlyPoolManager` before any spawn -/

private theorem callback_spawn_arm {nd : Frame.Run.Node} {ctx : CallContext}
    (hs : SFunc.RunPrefix cert nd t_0209_c358 none) (hc : nd.start.context = ctx)
    (hctx : ctx.code = code) :
    SpineAll (fun x => ∀ s, nodeSpawn x = some s → ctx.caller = poolManager) nd := by
  have away : AwayBy (fun x => ∀ s, nodeSpawn x = some s → ctx.caller = poolManager) :=
    fun x hcode hok _ sp => by
      obtain ⟨m, hm⟩ := nodeSpawn_getOp sp
      rw [← hcode, hm] at hok
      cases hok
  have hk : SpineAll (fun _ => True) nd := fun _ _ => trivial
  dsimp only [t_0209_c358] at hs
  a_dest
  a_next
  refine SpineAll.jump hs (away.tree hs rfl ((congrArg CallContext.code hc).trans hctx))
    fun nx g _ hg hpn _ hc' hs => ?_
  cases Option.some.inj (hg.symm.trans (show cert.prog[99]? = some t_1884_c99 from rfl))
  replace hc := hc'.trans hc
  replace hk := hk.tail hpn
  clear hc' hpn hg
  dsimp only [t_1884_c99] at hs
  a_dest
  iterate 2 a_next
  a_branch
  · dsimp only [t_188a_c99] at hs
    iterate 7 a_next
    a_branch
    · dsimp only [t_1896_c99] at hs
      iterate 6 a_next
      a_branch
      · dsimp only [t_18a8_c99] at hs
        iterate 7 a_next
        a_call
        dsimp only [t_18b5_c99] at hs
        a_dest
        a_next
        have hst : nx.start.state.stack = nx.start.state.stack := rfl
        a_next
        have hst := push_eq (step_push run).1 hst
        a_next
        have hst := push_eq (step_push run).1 hst
        a_next
        have hst := push_eq (step_push run).1 hst
        a_next
        have hst := (step_binary_shift (op := .shl) rfl hst run).1
        a_next
        have hst := (step_binary (op := .sub) rfl hst run).1
        a_next
        have hst := push_eq (step_push run).1 hst
        a_next
        have hst := (step_binary (op := .and) rfl hst run).1
        a_next
        have hst := push_eq (step_caller run).1 hst
        a_next
        have hst := (step_binary (op := .sub) rfl hst run).1
        a_next
        have hst := push_eq (step_push run).1 hst
        a_branch
        · have same : ctx.caller = poolManager :=
            Address.toU256_inj ((WordBits.U256.sub_eq_zero_iff'.mp (PopBurn.branchStack hst pb).1).trans (by decide +kernel))
          exact fun _ _ _ _ => same
        · a_revert
      · a_revert
    · a_revert
  · a_revert

/-- **3. `unlockCallback` spawns nothing unless `F.start.context.caller = poolManager`.** -/
theorem callback_spawn_fromManager {F : Frame.Run.Node} {ctx : CallContext}
    (selector : Bytes.toU256 (ctx.calldata.sliceD 0 32 0) >>> (Bytes.toU256 [0xe0]).toNat =
      Bytes.toU256 [0x91, 0xdd, 0x73, 0x46])
    (long : 4 ≤ ctx.calldata.length) (sized : ctx.calldata.length < 2 ^ 128)
    (hs : SFunc.RunPrefix cert F t_0000_c0 none) (hc : F.start.context = ctx)
    (hctx : ctx.code = code) (hst : F.start.state.stack = []) :
    ∀ x ∈ Frame.Run.spine F.run, ∀ s, nodeSpawn x = some s → ctx.caller = poolManager := by
  obtain ⟨r, _, heq⟩ := Option.map_eq_some_iff.mp
    (show (findSelector (Bytes.toU256 [0x91, 0xdd, 0x73, 0x46]) 60 t_0032_c0).map Subtype.val = some 358
      by decide +kernel)
  have route : SelectorRoute (Bytes.toU256 [0x91, 0xdd, 0x73, 0x46]) t_0032_c0 358 := heq ▸ r.property
  exact dispatch_spineAllBy
    (Φ := fun x => ∀ s, nodeSpawn x = some s → ctx.caller = poolManager) (K := fun _ => True)
    (fun x hcode hok _ sp => by
      obtain ⟨m, hm⟩ := nodeSpawn_getOp sp
      rw [← hcode, hm] at hok
      cases hok)
    route (target := t_0209_c358) rfl (by decide) hs hc hctx (fun _ _ => trivial) hst
    selector long sized fun _ hs hc _ => callback_spawn_arm hs hc hctx

end Blanc.Lift.UniswapV4.PositionManager.OpenAncestorWalks
