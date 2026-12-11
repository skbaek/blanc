import Blanc.Lift.Usdc.Proxy.Lift
import Blanc.Uniswap.V4.Headline.TokenTheorems
import Blanc.Chain.DelegateSpine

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
* reader premises (account proofs at block ends, in the `CodeAtBlockEnd` style): the codes, the
  two proxy slots at each window's edges, the admin's nonces 0 at `S*` and 3 at `F`;
* `adminSends` (from the nonces, by the argument of `UsdcAdminSilent`): the admin's only frames into
  USDC in range are its three `changeAdmin` calls, one per window, at the window's first block;
* `upgraders` (named, WSL lifts the three upgrader runtimes): an upgrader's calls into USDC only
  `upgradeToAndCall` its window's next implementation or `changeAdmin` back to `usdcAdmin`.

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

/-- **A call into USDC** selecting `sel` with first argument word `a`'s. -/
def CallsUsdc (ctx : CallContext) (sel : Nat) (a : Address) : Prop :=
  ctx.recipient = usdc ∧ calldataSelector ctx.calldata = sel ∧
    Bytes.toU256 (ctx.calldata.sliceD 4 32 0) = a.toU256

/-- **The admin's frames in range**: a frame into USDC whose caller is `usdcAdmin`, started in a
block `n` of the range, is the `changeAdmin` to window `k`'s upgrader at block `opens` of `k`.
Derived from `usdcAdmin`'s nonces (0 at `S*`, 3 at `F`) and its having no code, as in
`UsdcAdminSilent`. -/
def AdminSends (hist : History) (n0 : Nat) : Prop :=
  ∀ n, proxyFrom < n → n ≤ proxyTo → FramesIn hist (n - n0) fun F =>
    F.start.context.recipient = usdc → F.start.context.caller = usdcAdmin →
      ∃ w ∈ usdcWindows, n = w.opens ∧ CallsUsdc F.start.context selChangeAdminN w.upgrader

/-- **Window `w`'s upgrader conduct**, for its code `codeU` (named: WSL's lift of the upgrader
runtime discharges it). Every call into USDC made from a frame running as the upgrader is
`upgradeToAndCall` to `w.new` or `changeAdmin` to `usdcAdmin`. -/
def UpgraderConduct (w : UsdcWindow) (codeU : ByteArray) : Prop :=
  ∀ F : Frame.Run.Node, F.start.context.recipient = w.upgrader → F.start.context.code = codeU →
    ∀ c ∈ Frame.Run.calls F.run, c.site.node.start.context.recipient = w.upgrader →
      c.child.message.context.recipient = usdc →
      CallsUsdc c.child.message.context selUpgradeToAndCallN w.new ∨
        CallsUsdc c.child.message.context selChangeAdminN usdcAdmin

/-! ## 4. The premises and the conclusion -/

/-- **What the window argument assumes**, for a history numbered from `n0` whose range covers
`S*` to `F`, the implementations' codes `codeOf` and the upgraders' `upgraderCode`. -/
structure UsdcWindowPremises (hist : History) (n0 : Nat) (codeOf : Address → ByteArray)
    (upgraderCode : UsdcWindow → ByteArray) : Prop where
  numbered : Numbered hist n0
  covers : n0 ≤ proxyFrom ∧ proxyTo - n0 < hist.runs.length
  /-- The proxy's code at `S*`. -/
  proxyCode : CodeAtBlockEnd hist (proxyFrom - n0) usdc Blanc.Lift.Usdc.Proxy.code
  /-- Each implementation's code (and the library's) at the end of the block before it is
  installed, and at `S*` for v1. -/
  implCode : ∀ a ∈ usdcRunsAs, ∃ n, n ≤ proxyTo ∧ (a = implFor n ∨ a = usdcSignatureChecker) ∧
    CodeAtBlockEnd hist (n - n0) a (codeOf a)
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
  /-- The admin's frames in range (obligation: from `adminNonces`). -/
  adminSends : AdminSends hist n0
  /-- The upgraders' conduct (named: WSL's upgrader lifts). -/
  upgraders : ∀ w ∈ usdcWindows, UpgraderConduct w (upgraderCode w)

/-- **What the window argument concludes.**

1. At the end of every block `n` from `S*` to `F` the implementation slot holds `implFor n`.
2. Every frame running as USDC in that range runs the proxy's code or the code of one of
   `usdcRunsAs`. -/
def UsdcImplTrack (hist : History) (n0 : Nat) (codeOf : Address → ByteArray) : Prop :=
  (∀ n, proxyFrom ≤ n → n ≤ proxyTo → SlotAtBlockEnd hist (n - n0) usdc usdcImplSlot (implFor n)) ∧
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
