import Blanc.Chain.TokenPremise
import Blanc.Chain.Root

/-!
# The token scan's open entries are the point's open call sites

Goal `blanc-uniswap-line-v1`, unit hist-c. The token premise's scan (`Blanc.Chain.scanBefore`,
`scanAt`) keeps a stack of the open call sites, read off the visits alone; a history point
records the frames open at it (`Point.openFrames`). This module ties the two, for any holder `m`,
any token, any balance reader and any start, over a history's points (`History.points`):

* **the stack** (`ScanFramesStatement`, every place): after arriving at a point, the stack's
  site contexts are, in order (innermost first), the point's open call sites
  (`Point.openSites`): at a visit whose step spawns a child, its own frame and the frames
  enclosing it; elsewhere the enclosing frames only (at a return boundary the resumed caller's
  call has just closed; outside every frame run there are none). Every entry below the top is a
  call whose child ran code; the top may be a call that finished at entry, closed at the next
  point;
* **provenance** (every place): every open or just-closed entry was opened at an earlier (or this)
  place whose point is a visit spawning exactly the entry's child, and its site context is that
  visit's frame;
* **the just-closed entries** (every **kept** place): their site contexts are among the point's
  open frames. At an unkept place this fails: a root whose last step is a call that finishes at
  entry and whose resumption then halts (`Frame.Run.callDoneEnd`) leaves that call's entry to be
  closed at the root's raw outcome, whose open frames are `[]`; that outcome is a halt or a fault,
  so the root does not commit and the place is not kept (part B's finding 2, refined: the general
  form is false at such a place, which is never kept);
* **at a rooted place** (`ScanQuietStatement`): no open or just-closed entry is sited in a frame
  running as the rooted contract (part B's `ScanQuietRootStatement`, for any contract).
-/

namespace Blanc.Chain

open Jaune

/-- **The call sites open at a point**, innermost first: at a visit whose step spawns a child,
the visit's own frame and those enclosing it (`openFrames`); at any other point, the frames
enclosing the point's own (at a return boundary, those enclosing the resumed caller; outside
every frame run, none). -/
def Point.openSites (pt : Point) : List CallContext :=
  match pt.visit.bind spawnOf with
  | some _ => pt.openFrames
  | none => pt.openFrames.tail

/-- **The scan and the open frames, at every place of a history.** For any holder `m`, token
address, balance reader and start, at every place `j`, after the scan arrives at `j`'s point:
(1) the stack's site contexts are the point's open call sites, in order; (2) every stack entry
below the top is a call whose child ran code; (3) every open or just-closed entry was opened at
a place `≤ j` whose point is a visit spawning exactly the entry's child, and its site context is
that visit's frame; (4) at a kept place, every just-closed entry's site context is one of the
point's open frames. -/
def ScanFramesStatement : Prop :=
  ∀ (m tok : Address) (bal : World → Nat) (start : Nat) (hist : History) (j : hist.Place),
    let s := scanAt m tok bal start hist.points j.val
    s.stack.map (·.siteCtx) = (hist.pt j).openSites ∧
    (∀ e ∈ s.stack.tail, e.sp.atEntry = false) ∧
    (∀ e ∈ s.stack ++ s.closed, e.site ≤ j.val ∧
      ∃ pt v, hist.points[e.site]? = some pt ∧ pt.visit = some v ∧ spawnOf v = some e.sp ∧
        e.siteCtx = v.node.start.context) ∧
    ((hist.pt j).kept = true → ∀ e ∈ s.closed, e.siteCtx ∈ (hist.pt j).openFrames)

/-- **No site of the rooted contract is open in the scan at its root.** At a place where the
contract at `a` is rooted (any code, any storage shape), for any holder, token address, balance
reader and start, no open or just-closed entry of the scan is sited in a frame running as `a`.
Part B's `Blanc.V4.Proof.ScanQuietRootStatement` is the instance `a = m = manager`, start `p`. -/
def ScanQuietStatement : Prop :=
  ∀ (a : Address) (code : ByteArray) (store : Nat → Nat → Prop) (hist : History) (p : hist.Place),
    Rooted a code store hist p → ∀ (m tok : Address) (bal : World → Nat) (start : Nat),
      ∀ e ∈ (scanAt m tok bal start hist.points p.val).stack ++
          (scanAt m tok bal start hist.points p.val).closed,
        RunsAs a e.siteCtx = false

end Blanc.Chain
