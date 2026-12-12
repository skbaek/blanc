import Blanc.Chain.BodyStorageCarry
import Blanc.Uniswap.V4.Usdc.TraceRootCodes
import Blanc.Uniswap.V4.Usdc.TraceSettled

/-! # USDC storage at recorded roots

Initialization and wiring persist independently of the balance proof.
The same induction carries coverage whenever the creation books supply it.
-/

namespace Blanc.V4.Usdc.Trace

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.Chain.PlaceCarry Blanc.Lift
open Blanc.V4.Headline Blanc.V4.Proof ProxyWindows

variable {hist : History} {run : List Item} {freshAt readAt : Nat} {r : Address}
    {root : TopLevel.Execution} {w : World} {b : Block.Run hist.cfg}

structure Stored (hist : History) (run : List Item) (freshAt : Nat) (r : Address)
    (words : U256 → U256) : Prop where
  ready : Ready words
  balances : UsdcFromCreation hist freshAt → ∀ w, wordsOf usdc w = words → Covered hist run r w

theorem Stored.covered (h : Stored hist run freshAt r (wordsOf usdc w))
    (created : UsdcFromCreation hist freshAt) : Covered hist run r w :=
  h.balances created w rfl

theorem Stored.settled (h : Stored hist run freshAt r (wordsOf usdc root.frame.checkpoint.world))
    (code : RootCodes root) (silent : NoAdmin (rootNode root))
    (apart : UsdcSlotsApart hist run r)
    (tracked : succeeded root.settled = true → Tracks hist run (rootNode root)) :
    Stored hist run freshAt r (wordsOf usdc (settledWorld root)) := by
  have current := code.current h.ready tracked
  exact ⟨current.readyEnd silent apart, fun created _ same =>
    readsCovered (current.coveredEnd silent apart (h.covered created)) same⟩

theorem Tracks.recorded (block : b ∈ hist.runs) (mem : root ∈ b.body.executions)
    (ok : succeeded root.settled = true) : Tracks hist run (rootNode root) := by
  intro p seen
  exact List.mem_append_left _ (List.mem_flatMap_of_mem block
    (hashedBy_sub (everywhere_of_keptRoot mem ok) p seen))

theorem Tracks.earlier {landing : BlockInProgress hist} {tail : List Item}
    (mem : root ∈ landing.pre.executions ++ landing.txs.executions)
    (ok : succeeded root.settled = true) : Tracks hist (didSoFar landing ++ tail) (rootNode root) := by
  intro p seen
  apply List.mem_append_right
  refine hashedBy_sub ?_ p seen
  intro x hx
  exact mem_everywhere_append.mpr (.inl (by
    rw [didSoFar, everywhere_roots, List.mem_flatMap]
    exact ⟨root, mem, mem_everywhere_executionDid ok hx⟩))

structure Reading (hist : History) (run : List Item) (freshAt readAt : Nat) (r : Address) : Prop where
  forks : UnderManagerForks hist
  read : UsdcRead PlacePoints.proxyCode mainnetCodes.v22 mainnetCodes.lib hist freshAt readAt r
  apart : UsdcSlotsApart hist run r
  silent : ∀ i (hi : i < hist.runs.length), freshAt < i →
    ∀ root ∈ hist.runs[i].body.executions, NoAdmin (rootNode root)

def Prepared (hist : History) (run : List Item) (freshAt : Nat) (r : Address) (s : State) : Prop :=
  CodeState s ∧ Stored hist run freshAt r (wordsOf usdc (stateWorld s))

variable (h : Reading hist run freshAt readAt r)

include h in
theorem Reading.initial (i : freshAt < hist.runs.length) :
    Prepared hist run freshAt r hist.runs[freshAt].post.state :=
  ⟨CodeState.of_read h.read i, ready_iff.mpr h.read.2.2.2.2.1.choose_spec,
    fun created _ same => readsCovered (from_creation created i) same⟩

include h in
theorem Reading.block {i : Nat} (hi : i < hist.runs.length) (later : freshAt < i)
    (initial : Prepared hist run freshAt r hist.runs[i].parent.state) :
    Prepared hist run freshAt r hist.runs[i].post.state ∧
      ∀ root ∈ hist.runs[i].body.executions, Current hist run root := by
  have block := List.getElem_mem hi
  have fork := h.forks _ block
  obtain ⟨endCode, codes⟩ := CodeState.block (b := hist.runs[i]) initial.1 fork
  obtain ⟨_, post, starts⟩ := block_storage_carry hist.runs[i]
    (P := Stored hist run freshAt r) ProxyCarry.code_size_ne ProxyCarry.code_not_designator
    (codePersistsFork_of_mem fork) initial.1.proxy
    (fun root mem _ stored => stored.settled (codes root mem) (h.silent i hi later root mem)
      h.apart (Tracks.recorded block mem)) initial.2
  exact ⟨⟨endCode, post⟩, fun root mem => (codes root mem).current (starts root mem).2.ready
    (Tracks.recorded block mem)⟩

include h in
theorem Reading.after {i : Nat} (hi : i < hist.runs.length) (later : freshAt ≤ i) :
    Prepared hist run freshAt r hist.runs[i].post.state := by
  induction i, later using Nat.le_induction with
  | base => exact h.initial hi
  | succ i le ih =>
    refine (h.block hi (Nat.lt_succ_of_le le) ?_).1
    rw [← consecutive_block_boundary hist.isHistory i hi]
    exact ih (by omega)

include h in
theorem Reading.before {i : Nat} (hi : i < hist.runs.length) (later : freshAt < i) :
    Prepared hist run freshAt r hist.runs[i].parent.state := by
  cases i with
  | zero => omega
  | succ i =>
    rw [← consecutive_block_boundary hist.isHistory i hi]
    exact h.after (by omega) (by omega)

include h in
theorem Reading.now : Prepared hist run freshAt r hist.now.state := by
  have n := h.read.2.1.choose
  rw [← isHistory_last_post hist.isHistory (by omega)]
  exact h.after _ (by omega)

theorem Reading.landing {landing : BlockInProgress hist} {tail : List Item}
    (scope : Reading hist (didSoFar landing ++ tail) freshAt readAt r)
    (silent : ∀ root ∈ landing.pre.executions ++ landing.txs.executions, NoAdmin (rootNode root)) :
    Prepared hist (didSoFar landing ++ tail) freshAt r landing.state ∧
      ∀ root ∈ landing.pre.executions ++ landing.txs.executions,
        Current hist (didSoFar landing ++ tail) root := by
  have initial := scope.now
  obtain ⟨endCode, codes⟩ := CodeState.landing initial.1 landing
  obtain ⟨_, post, starts⟩ := body_storage_carry_joined
    (P := Stored hist (didSoFar landing ++ tail) freshAt r)
    ProxyCarry.code_size_ne ProxyCarry.code_not_designator
    (codePersistsFork_of_mem landing.fork_mem) initial.1.proxy landing.preRan landing.txsRan
    (fun root mem _ stored => stored.settled (codes root mem) (silent root mem)
      scope.apart (Tracks.earlier mem)) initial.2
  exact ⟨⟨endCode, post⟩, fun root mem => (codes root mem).current (starts root mem).2.ready
    (Tracks.earlier mem)⟩

end Blanc.V4.Usdc.Trace
