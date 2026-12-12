import Blanc.Lift.Usdc.Lib.Cert
import Blanc.Uniswap.V4.Application.MidBlock
import Blanc.Uniswap.V4.Application.SystemCode
import Blanc.Uniswap.V4.Exec.AcceptanceSignature

/-! # USDC at position 484266's withdrawal

The proxy, implementation and checker are read at block 21,688,329.
The balance and supply words are those at the end of 26,505,969.
For the next block the inputs distinguish the earlier transactions,
system calls and the attempted withdrawal. -/

namespace Blanc.V4.Witness.Acceptance

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Exec Blanc.V4.Headline

/-- Account and storage observations at the two block ends. -/
structure UsdcReadings (hist : History) (freshAt readAt : Nat) : Prop where
  order : freshAt ≤ readAt
  fresh : freshAt < hist.runs.length
  seen : readAt < hist.runs.length
  proxy : CodeAtBlockEnd hist freshAt usdc Blanc.Lift.Usdc.Proxy.code
  impl : CodeAtBlockEnd hist freshAt usdcImpl Blanc.Lift.Usdc.Impl.code
  lib : CodeAtBlockEnd hist freshAt usdcSignatureChecker Blanc.Lift.Usdc.Lib.code
  wiring : sload usdc (stateWorld hist.runs[freshAt].post.state) usdcImplSlot = usdcImpl.toNat
  admin : sload usdc (stateWorld hist.runs[freshAt].post.state) usdcAdminSlot = usdcAdmin.toNat
  init : sload usdc (stateWorld hist.runs[freshAt].post.state) 8 = 0x1e982615d461dd5cd06575bbea87624fda4e3de17
  version : sload usdc (stateWorld hist.runs[freshAt].post.state) 18 = 3
  pause : sload usdc (stateWorld hist.runs[readAt].post.state) 1 = 0x4914f61d25e5c567143774b76edbf4d5109a8566
  supply : sload usdc (stateWorld hist.runs[readAt].post.state) 11 = 44966988484948951
  managerWord : usdcWord (stateWorld hist.runs[readAt].post.state) manager = 35155357953296
  ownerWord : usdcWord (stateWorld hist.runs[readAt].post.state) WidenedRequest.held.owner = 53838240
  codeFresh : (hist.runs[freshAt].post.state.getCode usdcAdmin).size = 0
  nonceFresh : (hist.runs[freshAt].post.state.get usdcAdmin).nonce = 3
  codeRead : (hist.runs[readAt].post.state.getCode usdcAdmin).size = 0
  nonceRead : (hist.runs[readAt].post.state.get usdcAdmin).nonce = 3

variable {hist : History} {freshAt readAt : Nat}

theorem UsdcReadings.read (r : UsdcReadings hist freshAt readAt) :
    UsdcRead Blanc.Lift.Usdc.Proxy.code Blanc.Lift.Usdc.Impl.code Blanc.Lift.Usdc.Lib.code
      hist freshAt readAt WidenedRequest.held.owner := by
  refine ⟨r.order, r.proxy, r.impl, r.lib, ⟨r.fresh, ⟨r.wiring, r.admin⟩, ?_⟩, r.seen, ?_⟩
  · unfold UsdcInitialized
    rw [r.init, r.version]
    decide
  · unfold UsdcUsable UsdcOpen
    rw [r.pause, r.managerWord, r.ownerWord, r.supply]
    decide

/-- The five selectors observed at the proxy in the prefix and withdrawal. -/
def usdcSelectors : List Nat := [0xa9059cbb, 0x70a08231, 0x23b872dd, 0x095ea7b3, 0x01ffc9a7]

def UsdcEntries (items : List Item) : Prop :=
  ∀ made inside after, Item.call made inside after ∈ everywhere items →
    entersToken usdc made = true → calldataSelector made.message.context.calldata ∈ usdcSelectors

private theorem noPause : selPause ∉ usdcSelectors := by decide +kernel
private theorem noBlacklist : selBlacklist ∉ usdcSelectors := by decide +kernel
private theorem noMint : selMint ∉ usdcSelectors := by decide +kernel

theorem UsdcEntries.roles {items : List Item} (entries : UsdcEntries items) (recipient : Address) :
    UsdcRolesSendNothing recipient items := by
  intro made inside after h enters
  have listed := entries made inside after h enters
  exact ⟨fun eq => False.elim (noPause (eq ▸ listed)),
    fun eq => False.elim (noBlacklist (eq ▸ listed)),
    fun eq => False.elim (noMint (eq ▸ listed))⟩

/-- Admin nonce equality extends to the start of the withdrawal. The recorded
transaction recovers to the holder and carries no delegation authorizations. -/
theorem UsdcReadings.silent (r : UsdcReadings hist freshAt readAt)
    (landing : BlockInProgress hist) (execution : TopLevel.Execution)
    (last : readAt + 1 = hist.runs.length)
    (chain : landing.block.chainId = 1) (signature : signatureInputs = true)
    (observed : IsRun landing tx execution)
    (sendsNone : SendsNoneIn landing usdcAdmin)
    (noDelegation : NoDelegationBy usdcAdmin landing.earlier) :
    UsdcAdminSilent hist freshAt (ownCall execution) := by
  obtain ⟨admitted, next, ran⟩ := observed
  have fresh : PlainAtBlockEnd hist freshAt usdcAdmin :=
    ⟨r.fresh, r.codeFresh, by rw [r.nonceFresh]; decide⟩
  have plain : PlainAtBlockEnd hist readAt usdcAdmin :=
    ⟨r.seen, r.codeRead, by rw [r.nonceRead]; decide⟩
  refine usdcAdminSilent_of_reads landing (tx := tx) (admitted := admitted) (execution := execution)
    fresh last plain (fun _ _ => r.nonceRead.trans r.nonceFresh.symm) sendsNone noDelegation
    ?_ ?_ ⟨next, ran, ownCall_tried execution⟩
  · simp only [signatureInputs, Bool.and_eq_true, decide_eq_true_eq] at signature
    rw [chain, signature.2]
    intro eq
    exact (by decide : WidenedRequest.held.owner ≠ usdcAdmin) (Except.ok.inj eq)
  · intro t ht auth ha
    obtain rfl := List.mem_singleton.mp ht
    change auth ∈ ([] : List _) at ha
    exact False.elim (List.not_mem_nil ha)

theorem UsdcReadings.conduct (r : UsdcReadings hist freshAt readAt)
    (landing : BlockInProgress hist) (execution : TopLevel.Execution)
    (last : readAt + 1 = hist.runs.length)
    (chain : landing.block.chainId = 1) (signature : signatureInputs = true)
    (observed : IsRun landing tx execution)
    (sendsNone : SendsNoneIn landing usdcAdmin)
    (noDelegation : NoDelegationBy usdcAdmin landing.earlier)
    (quiet : SystemCodesQuiet hist)
    (earlier : UsdcEntries (txsDid landing)) (withdrawal : UsdcEntries [attempt execution]) :
    UsdcConduct hist freshAt readAt landing (ownCall execution) WidenedRequest.held.owner := by
  refine ⟨r.silent landing execution last chain signature observed sendsNone noDelegation, ?_,
    usdcRolesSendNothing_didSoFar landing quiet (earlier.roles _), withdrawal.roles _⟩
  rw [last, List.drop_length]
  exact fun _ h => False.elim (List.not_mem_nil h)

end Blanc.V4.Witness.Acceptance
