import Blanc.Chain.CodelessCaller
import Blanc.Composition.Uniswap.V4.Usdc.ProxyWindows

/-!
# The admin's frame into USDC is its root's own frame

Goal `blanc-uniswap-line-v1`, the USDC admin facts (part 2, item 3). A frame whose caller is a
codeless account is its root's own frame, or the root's own frame delegates
(`Blanc.Chain.root_codeless_caller`). The proxy delegates only when its caller is not the admin
word read at entry (`ProxyWalk.proxy_frame`, the `DELEGATECALL` clause of `Guard`, from
`_willFallback`). So a frame into USDC with caller `usdcAdmin`, in a root whose own frame runs the
proxy as USDC with caller the admin word, is the root's own frame.
-/

namespace Blanc.V4.Usdc.AdminRoot

open Jaune Blanc.Chain Blanc.V4.Headline Blanc.V4.Usdc.ProxyWindows Blanc.V4.Usdc.ProxyWalk

/-- **A frame into USDC whose caller is a codeless account `a` is its root's own frame**, if every
frame of the root running as `a` runs empty code, and, where the root's own frame runs as USDC, it
runs the proxy, is entered fresh, and its caller is the admin word at entry. -/
theorem usdc_codeless_caller_root {a : Address} {root : TopLevel.Execution}
    (hn : root.running.context.block.rules.stateGas = none)
    (hempty : ∀ v ∈ root.run.visits, v.node.start.context.recipient = a →
      v.node.start.context.code.size = 0)
    (hproxy : root.running.context.recipient = usdc →
      root.running.context.code = Blanc.Lift.Usdc.Proxy.code ∧ root.running.Entered ∧
        root.running.context.caller.toU256 =
          admW root.running.context root.running.state.world &&& mask160)
    {u : Frame.Run.Visit} (hu : u ∈ root.run.visits) (hfs : u.frameStart = true)
    (hrec : u.node.start.context.recipient = usdc) (hc : u.node.start.context.caller = a) :
    u = rootVisit root := by
  rcases root_codeless_caller hn hempty hu hfs hc with h | ⟨⟨x, hx, hop⟩, -, hrr⟩
  · exact h
  · obtain ⟨hcode, hent, hword⟩ := hproxy (hrr.trans hrec)
    have hg := proxy_frame (F := ⟨root.running, root.outcome, root.run⟩) hcode hent x hx
    exact absurd hword (hg.2.2.2.2 hop).1

/-- **The admin's case**: a frame into USDC with caller `usdcAdmin`, under the same premises with
`a := usdcAdmin`, is its root's own frame. -/
theorem adminFrame_root {root : TopLevel.Execution}
    (hn : root.running.context.block.rules.stateGas = none)
    (hempty : ∀ v ∈ root.run.visits, v.node.start.context.recipient = usdcAdmin →
      v.node.start.context.code.size = 0)
    (hproxy : root.running.context.recipient = usdc →
      root.running.context.code = Blanc.Lift.Usdc.Proxy.code ∧ root.running.Entered ∧
        root.running.context.caller.toU256 =
          admW root.running.context root.running.state.world &&& mask160)
    {u : Frame.Run.Visit} (hu : u ∈ root.run.visits) (hfs : u.frameStart = true)
    (hrec : u.node.start.context.recipient = usdc) (hc : u.node.start.context.caller = usdcAdmin) :
    u = rootVisit root :=
  usdc_codeless_caller_root hn hempty hproxy hu hfs hrec hc

end Blanc.V4.Usdc.AdminRoot
