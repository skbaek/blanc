import Blanc.Lift.Usdc.Proxy.Lift
import Blanc.Composition.Uniswap.V4.Headline.TokenTheorems
import Blanc.Chain.DelegateSpine
import Blanc.Composition.Uniswap.V4.Usdc.ProxyWalk

/-! # USDC's upgrade windows: what the implementation slot takes, from `S*` to `F`

The statement of the window argument (P2), with its obligations. From the end of block
`proxyFrom` (`S*`, 6,307,509) to the end of block `proxyTo` (`F`, 21,688,329) the proxy's admin is
the plain account `usdcAdmin` (`0x807a…`) except inside three windows. In window `k` the admin is
upgrader contract `k`, installed by `usdcAdmin`'s `changeAdmin` at the window's first block; at the
window's last block the upgrader runs `upgradeToAndCall` to the next implementation and hands the
admin back. The conclusion (`UsdcImplTrack`): at every block end in range the implementation slot
holds `implFor` of the block (V1, V2, V2.1, V2.2 in that order), and every frame running as USDC
runs the proxy, one of the four implementations, or v2.2's `SignatureChecker`.

Obligations, as fields of `UsdcWindowPremises`:
* reader premises (account proofs at block ends, in the `CodeAtBlockEnd` style): the codes (each
  next implementation's at the end of the block before its window opens), the two proxy slots at
  each window's edges, the admin's nonces 0 at `S*` and 3 at `F`;
* `adminSends` (from the nonces, by the argument of `UsdcAdminSilent`): the admin's only frames into
  USDC in range are its three `changeAdmin` calls, one per window, at the window's first block;
* `upgraders`, `upgraderKeeps` (named, the upgrader lifts): an upgrader's calls into USDC from its
  own spine are `upgradeTo` its slot 2, `changeAdmin` its slot 3, or no admin selector; its code
  stores only to key 0 and delegates nowhere; `upgraderSlots` reads slots 1, 2 and 3 (USDC, the
  next implementation and `usdcAdmin`) before the window. For v2.2, `upgraderArrayLength`
  also reads the length at slot 5.

The proxy side is `Blanc.V4.Usdc.ProxyWalk.proxy_frame`: a proxy frame stores only on the admin's
path, to the two slots, the call's address argument; and delegates only to the slot's value.

Block numbers, addresses and transactions: Plans
`evidence/blanc-uniswap-line-v1/usdc-route-a-reader-burden-20261211.md` and Blanc `bdb29848`
`scripts/usdc-history-reference.json`.
-/

namespace Blanc.V4.Usdc.ProxyWindows

open Jaune Blanc.Chain Blanc.V4.Headline

/-! ## 1. The data -/

/-- FiatToken v1 (created at block 6,082,458). -/
def usdcImplV1 : Address := 0x0882477e7895bdC5cea7cB1552ed914aB157Fe56

/-- FiatToken v2 (created at block 10,698,532). -/
def usdcImplV2 : Address := 0xb7277a6e95992041568d9391d09d0122023778a2

/-- FiatToken v2.1 (created at block 12,254,697). v2.2 is `usdcImpl`. -/
def usdcImplV21 : Address := 0xa2327a938febf5fec13bacfb16ae10ecbc4cbdcf

/-- `S*`: the first block end of the range. -/
def proxyFrom : Nat := 6307509

/-- `F`: the last block end of the range, where the headline's reads are taken. -/
def proxyTo : Nat := 21688329

/-- **An upgrade window**: blocks `opens` to `closes`, the admin held by `upgrader`, the
implementation moving from `old` to `new`. -/
structure UsdcWindow where
  /-- The block of `usdcAdmin`'s `changeAdmin` to the upgrader. -/
  opens : Nat
  /-- The block of the upgrade, where the admin is handed back. -/
  closes : Nat
  /-- The upgrader contract. -/
  upgrader : Address
  /-- The implementation before. -/
  old : Address
  /-- The implementation after. -/
  new : Address

/-- The three windows (upgrade transactions `0xe6f0f754…`, `0xe2e40640…`, `0xae3ad89e…`). -/
def usdcWindows : List UsdcWindow :=
  [⟨10743406, 10743414, 0xed24bd79a3f2ba4325e9c553164e299c65e272fc, usdcImplV1, usdcImplV2⟩,
   ⟨12317806, 12317814, 0xd13689e8da0ed95b55100e27b7dbc95c03b5259b, usdcImplV2, usdcImplV21⟩,
   ⟨18963710, 18963716, 0x9999fa87f5a1d1c64e7c709838b92006ab0cc1ad, usdcImplV21, usdcImpl⟩]

/-- **The implementation at the end of block `n`**, by the windows. -/
def implFor (n : Nat) : Address :=
  if n < 10743414 then usdcImplV1
  else if n < 12317814 then usdcImplV2
  else if n < 18963716 then usdcImplV21
  else usdcImpl

/-- The four implementations, and the library v2.2 delegate-calls. -/
def usdcRunsAs : List Address := [usdcImplV1, usdcImplV2, usdcImplV21, usdcImpl, usdcSignatureChecker]

/-- `changeAdmin(address)`. -/
def selChangeAdminN : Nat := 0x8f283970

/-- `upgradeToAndCall(address,bytes)`. -/
def selUpgradeToAndCallN : Nat := 0x4f1ef286

/-! ## 2. Reader premises -/

/-- **The history's runs are blocks `n0`, `n0 + 1`, …** -/
def Numbered (hist : History) (n0 : Nat) : Prop :=
  ∀ j (h : j < hist.runs.length), hist.runs[j].block.header.number = n0 + j

/-- **At the end of block `j`, slot `slot` of `a` holds the address `v`'s word**, by an account
and storage proof against the block's state root. -/
def SlotAtBlockEnd (hist : History) (j : Nat) (a : Address) (slot : Nat) (v : Address) : Prop :=
  ∃ inHist : j < hist.runs.length,
    (hist.runs[j].post.state.get a).storage.get slot.toU256 = v.toU256

/-- **At the end of block `j`, `a`'s nonce is `n`.** -/
def NonceAtBlockEnd (hist : History) (j : Nat) (a : Address) (n : Nat) : Prop :=
  ∃ inHist : j < hist.runs.length, (hist.runs[j].post.state.get a).nonce.toNat = n

/-! ## 3. Frame obligations -/

/-- **Every frame started in block `j`** satisfies `P`. -/
def FramesIn (hist : History) (j : Nat) (P : Frame.Run.Node → Prop) : Prop :=
  ∀ r, hist.runs[j]? = some r → ∀ root ∈ r.body.executions, ∀ u ∈ root.run.visits,
    u.frameStart = true → P u.node

/-- **A call into USDC** selecting `sel` with first argument `a`, as the proxy's dispatcher decodes
its calldata (`ProxyWalk.selW`, `ProxyWalk.argW`: the top four bytes of the first word, and the
low 160 bits of the word after the selector). Both are read off the call's concrete calldata. -/
def CallsUsdc (ctx : CallContext) (sel : U256) (a : Address) : Prop :=
  ctx.recipient = usdc ∧ ProxyWalk.selW ctx = sel ∧ ProxyWalk.argW ctx = a.toU256

/-- **The admin's frames in range**: a frame into USDC whose caller is `usdcAdmin`, started in a
block `n` of the range, is the `changeAdmin` to window `k`'s upgrader at block `opens` of `k`.
Derived from `usdcAdmin`'s nonces (0 at `S*`, 3 at `F`) and its having no code, as in
`UsdcAdminSilent`. -/
def AdminSends (hist : History) (n0 : Nat) : Prop :=
  ∀ n, proxyFrom < n → n ≤ proxyTo → FramesIn hist (n - n0) fun F =>
    F.start.context.recipient = usdc → F.start.context.caller = usdcAdmin →
      ∃ w ∈ usdcWindows, n = w.opens ∧ CallsUsdc F.start.context ProxyWalk.selChangeAdmin w.upgrader

/-- **The admin's frame in a window is the only one**: in the opening block of each window, any two
frame starts into USDC with caller `usdcAdmin` are the same visit of the same root. With
`AdminSends` (such frames only at the windows' opening blocks) and the opening edge reads (the
admin moves to the upgrader there, which only an admin-path frame does), each window has exactly
one admin-sent frame. Derived, like `AdminSends`, from `usdcAdmin`'s nonces (0 at `S*`, 3 at `F`)
and its having no code: each transaction from a codeless sender is one root whose own frame is the
only frame with that caller (no frame runs as `usdcAdmin` with code), so the three nonce steps are
three roots, one in each window's opening block. -/
def AdminSendsOnce (hist : History) (n0 : Nat) : Prop :=
  ∀ w ∈ usdcWindows, ∀ r, hist.runs[w.opens - n0]? = some r →
    ∀ (i j : Nat) (ri rj : TopLevel.Execution), r.body.executions[i]? = some ri →
      r.body.executions[j]? = some rj →
      ∀ u ∈ ri.run.visits, ∀ v ∈ rj.run.visits, u.frameStart = true → v.frameStart = true →
        u.node.start.context.recipient = usdc → u.node.start.context.caller = usdcAdmin →
        v.node.start.context.recipient = usdc → v.node.start.context.caller = usdcAdmin →
        i = j ∧ u = v

/-- **The admin's frame in a window's opening block is its root's own frame**: in the opening block
of each window, a frame start into USDC with caller `usdcAdmin` starts where its root is entered
(the transaction's own message). Derived, like `AdminSends` and `AdminSendsOnce`, from
`usdcAdmin` having no code through the range (no frame runs as `usdcAdmin`, so only a
transaction's own message has it as caller) and its nonce readings. -/
def AdminFrameAtRoot (hist : History) (n0 : Nat) : Prop :=
  ∀ w ∈ usdcWindows, ∀ r, hist.runs[w.opens - n0]? = some r → ∀ root ∈ r.body.executions,
    ∀ u ∈ root.run.visits, u.frameStart = true → u.node.start.context.recipient = usdc →
      u.node.start.context.caller = usdcAdmin → u.node.start = root.running

/-- V2.2 copies the array at slot 5. The exact length must hold along the entire frame,
including after a nested call. Earlier versions need no bound. -/
def UpgraderArrayBound (w : UsdcWindow) (F : Frame.Run.Node) : Prop :=
  w.new = usdcImpl → ∀ z ∈ Frame.Run.spine F.run,
    (z.start.state.world.state.get F.start.context.recipient).storage.get
      (5 : Nat).toU256 = (206 : Nat).toU256

/-- **Window `w`'s upgrader conduct** (named: the upgrader lift on branch `claude/v4-upconduct`,
`Usdc/UpgraderConduct.lean`, discharges it). For every frame entered fresh that runs the upgrader's
code `codeU` as `w.upgrader` with the array bound, every `CALL` from its own spine into USDC is, with `s`
the upgrader's storage at the call site: `upgradeTo` with the address in the upgrader's slot 2,
`changeAdmin` with the address in its slot 3, or a selector the proxy does not treat as an admin
operation. (The real upgraders call `upgradeTo`, `initializeV2_x`, `transfer`, `approve` and
static reads.) Only under forks without state gas, where a call's message is read off the stack as
every historical fork does. -/
def UpgraderConduct (w : UsdcWindow) (codeU : ByteArray) : Prop :=
  ∀ F : Frame.Run.Node, F.start.Entered → F.start.context.block.rules.stateGas = none →
    F.start.context.recipient = w.upgrader →
    F.start.context.code = codeU → UpgraderArrayBound w F →
    ∀ c ∈ Frame.Run.calls F.run, c.site.node ∈ Frame.Run.spine F.run →
      c.child.message.context.recipient = usdc →
      c.site.node.start.getOp = some (.next (.message .call)) →
      let s := (c.site.node.start.state.world.state.get w.upgrader).storage
      (ProxyWalk.selW c.child.message.context = ProxyWalk.selUpgradeTo ∧
          ProxyWalk.argW c.child.message.context = s.get (2 : Nat).toU256 &&& ProxyWalk.mask160) ∨
        (ProxyWalk.selW c.child.message.context = ProxyWalk.selChangeAdmin ∧
          ProxyWalk.argW c.child.message.context = s.get (3 : Nat).toU256 &&& ProxyWalk.mask160) ∨
        (ProxyWalk.selW c.child.message.context ≠ ProxyWalk.selUpgradeTo ∧
          ProxyWalk.selW c.child.message.context ≠ ProxyWalk.selUpgradeToAndCall ∧
          ProxyWalk.selW c.child.message.context ≠ ProxyWalk.selChangeAdmin)

/-- **The upgrader's code keeps its slots 2 and 3 and delegates nowhere** (named: the upgrader
lift). On the spine of every frame entered fresh that runs `codeU`, every `SSTORE` writes key 0,
and there is no `DELEGATECALL` or `CALLCODE`. -/
def UpgraderKeeps (codeU : ByteArray) : Prop :=
  ∀ F : Frame.Run.Node, F.start.Entered → F.start.context.code = codeU →
    ∀ x ∈ Frame.Run.spine F.run,
      (Blanc.Lift.IsSStoreNode x → Blanc.Lift.SStoreKey x = 0) ∧
        x.start.getOp ≠ some (.next (.message .delegatecall)) ∧
        x.start.getOp ≠ some (.next (.message .callcode))

/-- **The upgrader self-destructs only after handing the admin back** (named: the upgrader lift).
On the spine of a fresh frame running `codeU` with the array bound, a `SELFDESTRUCT` comes after a call
made from the same spine, earlier on it, to the address in the upgrader's slot 1 (USDC, by
`upgraderSlots`) with selector `changeAdmin` and the address in the upgrader's slot 3 as argument
(both slots read from the upgrader's storage at the call site), and that call succeeded. -/
def UpgraderDiesAfterHandback (w : UsdcWindow) (codeU : ByteArray) : Prop :=
  ∀ F : Frame.Run.Node, F.start.Entered → F.start.context.block.rules.stateGas = none →
    F.start.context.code = codeU → UpgraderArrayBound w F →
    ∀ x ∈ Frame.Run.spine F.run, x.start.getOp = some (.halt .selfdestruct) →
      ∃ c ∈ Frame.Run.calls F.run, c.site.node ∈ Frame.Run.spine F.run ∧
        (∃ i j : Nat, (Frame.Run.spine F.run)[i]? = some c.site.node ∧
          (Frame.Run.spine F.run)[j]? = some x ∧ i < j) ∧
        c.child.message.context.recipient.toU256 =
          (c.site.node.start.state.world.state.get F.start.context.recipient).storage.get
            (1 : Nat).toU256 &&& ProxyWalk.mask160 ∧
        ProxyWalk.selW c.child.message.context = ProxyWalk.selChangeAdmin ∧
        ProxyWalk.argW c.child.message.context =
          (c.site.node.start.state.world.state.get F.start.context.recipient).storage.get
            (3 : Nat).toU256 &&& ProxyWalk.mask160 ∧
        Blanc.Chain.CallView.succeeded c.result = true

/-! ## 4. The premises and the conclusion -/

/-- The numbered history's window readings and upgrader facts, independent of any
inductive claim about the admin's frames. -/
structure UsdcWindowReadings (hist : History) (n0 : Nat) (codeOf : Address → ByteArray)
    (upgraderCode : UsdcWindow → ByteArray) : Prop where
  numbered : Numbered hist n0
  covers : n0 ≤ proxyFrom ∧ proxyTo - n0 < hist.runs.length
  /-- The proxy's code at `S*`. -/
  proxyCode : CodeAtBlockEnd hist (proxyFrom - n0) usdc Blanc.Lift.Usdc.Proxy.code
  /-- The implementations' codes: v1's at `S*`; each window's next implementation's at the end of
  the block before the window opens (where the upgrader's code and slots are read), and, for the
  window to v2.2, the library's there too. -/
  implCode : CodeAtBlockEnd hist (proxyFrom - n0) usdcImplV1 (codeOf usdcImplV1) ∧
    ∀ w ∈ usdcWindows, CodeAtBlockEnd hist (w.opens - 1 - n0) w.new (codeOf w.new) ∧
      (w.new = usdcImpl →
        CodeAtBlockEnd hist (w.opens - 1 - n0) usdcSignatureChecker (codeOf usdcSignatureChecker))
  /-- The proxy's slots at `S*`: admin `usdcAdmin`, implementation v1. -/
  start : SlotAtBlockEnd hist (proxyFrom - n0) usdc usdcAdminSlot usdcAdmin ∧
    SlotAtBlockEnd hist (proxyFrom - n0) usdc usdcImplSlot usdcImplV1
  /-- At each window's opening block end the admin is the upgrader and the implementation `old`;
  at its closing block end the admin is `usdcAdmin` again and the implementation `new`. -/
  edges : ∀ w ∈ usdcWindows,
    SlotAtBlockEnd hist (w.opens - n0) usdc usdcAdminSlot w.upgrader ∧
      SlotAtBlockEnd hist (w.opens - n0) usdc usdcImplSlot w.old ∧
      SlotAtBlockEnd hist (w.closes - n0) usdc usdcAdminSlot usdcAdmin ∧
      SlotAtBlockEnd hist (w.closes - n0) usdc usdcImplSlot w.new
  /-- The upgraders' codes at the end of the block before their window. -/
  upgraderCodes : ∀ w ∈ usdcWindows, CodeAtBlockEnd hist (w.opens - 1 - n0) w.upgrader (upgraderCode w)
  /-- `usdcAdmin` is plain, with nonce 0 at `S*` and 3 at `F`. -/
  adminNonces : NonceAtBlockEnd hist (proxyFrom - n0) usdcAdmin 0 ∧
    NonceAtBlockEnd hist (proxyTo - n0) usdcAdmin 3 ∧ CodeAtBlockEnd hist (proxyTo - n0) usdcAdmin .empty
  /-- Each upgrader's slots at the end of the block before its window: slot 1 USDC, slot 2 the
  next implementation, slot 3 `usdcAdmin`. -/
  upgraderSlots : ∀ w ∈ usdcWindows, SlotAtBlockEnd hist (w.opens - 1 - n0) w.upgrader 1 usdc ∧
    SlotAtBlockEnd hist (w.opens - 1 - n0) w.upgrader 2 w.new ∧
    SlotAtBlockEnd hist (w.opens - 1 - n0) w.upgrader 3 usdcAdmin
  /-- The array length in the V2.2 upgrader at the end of block 18,963,709. -/
  upgraderArrayLength : ∀ w ∈ usdcWindows, w.new = usdcImpl →
    ∃ i : w.opens - 1 - n0 < hist.runs.length,
      (hist.runs[w.opens - 1 - n0].post.state.get w.upgrader).storage.get
        (5 : Nat).toU256 = (206 : Nat).toU256
  /-- The upgraders' conduct (named: the upgrader lift). -/
  upgraders : ∀ w ∈ usdcWindows, UpgraderConduct w (upgraderCode w)
  /-- The upgraders' own storage and delegation (named: the upgrader lift). -/
  upgraderKeeps : ∀ w ∈ usdcWindows, UpgraderKeeps (upgraderCode w)
  /-- The upgraders self-destruct only after handing the admin back (named: the upgrader lift). -/
  upgraderDies : ∀ w ∈ usdcWindows, UpgraderDiesAfterHandback w (upgraderCode w)

/-- **What the window argument assumes**, for a history numbered from `n0` whose range covers
`S*` to `F`, the implementations' codes `codeOf` and the upgraders' `upgraderCode`. -/
structure UsdcWindowPremises (hist : History) (n0 : Nat) (codeOf : Address → ByteArray)
    (upgraderCode : UsdcWindow → ByteArray) : Prop extends readings : UsdcWindowReadings hist n0 codeOf upgraderCode where
  /-- The admin's frames in range (obligation: from `adminNonces`). -/
  adminSends : AdminSends hist n0
  /-- One admin-sent frame per window (obligation: from `adminNonces`, with `adminSends`). -/
  adminOnce : AdminSendsOnce hist n0

/-- **The window premises with the admin frame's root** (`AdminFrameAtRoot`), the named premise the
upgraders' phase argument adds beside `adminSends` and `adminOnce`. -/
structure UsdcWindowPremisesR (hist : History) (n0 : Nat) (codeOf : Address → ByteArray)
    (upgraderCode : UsdcWindow → ByteArray) : Prop extends UsdcWindowPremises hist n0 codeOf upgraderCode where
  /-- The admin's frame in each window's opening block is its root's own frame (obligation: from
  `adminNonces`, with `adminSends`). -/
  adminAtRoot : AdminFrameAtRoot hist n0

/-- Reattach the global admin facts once the local joint carry has proved them. -/
theorem UsdcWindowReadings.withAdmin {hist : History} {n0 : Nat} {codeOf : Address → ByteArray}
    {uc : UsdcWindow → ByteArray} (R : UsdcWindowReadings hist n0 codeOf uc)
    (sends : AdminSends hist n0) (once : AdminSendsOnce hist n0) (atRoot : AdminFrameAtRoot hist n0) :
    UsdcWindowPremisesR hist n0 codeOf uc where
  readings := R
  adminSends := sends
  adminOnce := once
  adminAtRoot := atRoot

/-- **Block `n` is inside window `w`**: strictly after its opening block and strictly before its
closing block. -/
def InsideWindow (w : UsdcWindow) (n : Nat) : Prop := w.opens < n ∧ n < w.closes

/-- **What the window argument concludes.**

1. At the end of every block `n` from `S*` to `F` the implementation slot holds `implFor n`,
   except strictly inside a window `w` (`InsideWindow`), where it holds `w.old` or `w.new`. The
   windows' edges and every block outside the windows are exact.
2. Every frame running as USDC in that range runs the proxy's code or the code of one of
   `usdcRunsAs`. -/
def UsdcImplTrack (hist : History) (n0 : Nat) (codeOf : Address → ByteArray) : Prop :=
  (∀ n, proxyFrom ≤ n → n ≤ proxyTo →
    (∀ w ∈ usdcWindows, ¬ InsideWindow w n) → SlotAtBlockEnd hist (n - n0) usdc usdcImplSlot (implFor n)) ∧
  (∀ n, ∀ w ∈ usdcWindows, InsideWindow w n →
    SlotAtBlockEnd hist (n - n0) usdc usdcImplSlot w.old ∨ SlotAtBlockEnd hist (n - n0) usdc usdcImplSlot w.new) ∧
  ∀ n, proxyFrom < n → n ≤ proxyTo → FramesIn hist (n - n0) fun F =>
    F.start.context.recipient = usdc →
      F.start.context.code = Blanc.Lift.Usdc.Proxy.code ∨ ∃ a ∈ usdcRunsAs, F.start.context.code = codeOf a

/-- **The window claim (P2)**, stated; its proof is open. -/
def UsdcWindowsClaim : Prop :=
  ∀ (hist : History), hist.ForksSatisfy HistoryFork → ∀ n0 codeOf upgraderCode,
    UsdcWindowPremises hist n0 codeOf upgraderCode → UsdcImplTrack hist n0 codeOf

/-! ## 5. Sanity -/

/-- The windows are in order, each closes after it opens, and `implFor` reads each window's `new`
from its closing block on. -/
theorem usdcWindows_ordered : ∀ w ∈ usdcWindows, w.opens < w.closes ∧ implFor (w.closes - 1) = w.old ∧
    implFor w.closes = w.new := by
  decide +kernel

end Blanc.V4.Usdc.ProxyWindows
