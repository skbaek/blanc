import Blanc.Chain.History
import Blanc.Chain.Slots

/-!
# The token reader and the scan's data

A **token reader** reads a token's storage as balances, looking at the persistent storage of the
accounts it names and at nothing else. The scan that the token premise runs along a history's points
keeps a stack of **open call sites** (`Open`) and the state `Scan`; the allowances on the stack are
charged and restored by the helpers below. (Moved unchanged from the Uniswap v4 ledger, goal
`blanc-uniswap-line-v1`; the scan's step `arrive` and the premise itself name the paying contract
and have not moved.)
-/

namespace Blanc.Chain

open Jaune

/-- A reading of token `tok`'s storage as balances, each below `2^256`, that looks at the
persistent storage of the accounts it names and at nothing else of the world. -/
structure Token.Reader (tok : Address) where
  reads : List Address
  bal : World → Address → Nat
  lt : ∀ w a, bal w a < 2 ^ 256
  loc : ∀ w w', (∀ a ∈ reads, ∀ k, (w.state.get a).storage.get k = (w'.state.get a).storage.get k) →
    bal w = bal w'

/-- An open call site. -/
structure Open where
  /-- The site's position. -/
  site : Nat
  /-- The call context of the frame the site runs in. -/
  siteCtx : CallContext
  sp : Spawn
  /-- The remaining allowance, when the entry is a manager transfer opened at or after the start. -/
  allow : Option Nat
  /-- The allowances of the entries below, at the site (innermost first). -/
  snapshot : List (Option Nat)

/-- The scan's state before a point: its position, the world of the point before, the open
sites (innermost first), and the entries the arrival at the last point closed. -/
structure Scan where
  pos : Nat := 0
  prev : Option World := none
  stack : List Open := []
  closed : List Open := []

/-- The reply of a call the manager decodes as one `uint256`: the call succeeded and returned at
least 32 bytes; its first word. -/
def decodedWord? : Except Fault Frame.Result → Option Nat
  | .ok (.success out ..) => if 32 ≤ out.length then some (replyWord out 0) else none
  | _ => none

/-- The allowances of a stack. -/
def allows (st : List Open) : List (Option Nat) := st.map (·.allow)

/-- The innermost open allowance. -/
def innermostAllow : List Open → Option Nat
  | [] => none
  | e :: es => match e.allow with
    | some a => some a
    | none => innermostAllow es

/-- Charge a fall to the innermost open manager transfer (rule 2). -/
def charge (f : Nat) : List Open → List Open
  | [] => []
  | e :: es => match e.allow with
    | some a => { e with allow := some (a - f) } :: es
    | none => e :: charge f es

/-- Restore the allowances of a stack to a snapshot (rule 5). -/
def restoreAllows (snap : List (Option Nat)) (st : List Open) : List Open :=
  List.zipWith (fun e a => { e with allow := a }) st snap

end Blanc.Chain
