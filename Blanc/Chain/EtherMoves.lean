import Blanc.Chain.FrameFacts

/-!
# Where an account's ether balance moves (J12)

Goal `blanc-uniswap-line-v1`, unit hist-b: the design's J12 ("the manager's ether balance changes
only by value moved at a frame entry, a value call's entry, a withdrawal or a settlement credit"),
with the complete list part A found, for any account `a`, at the levels of Jaune's runs:

* **a frame step** (`StepBalanceStatement`): no step moves a balance except `SELFDESTRUCT`, which
  moves only the donor's (the frame's storage account) and the beneficiary's. A beneficiary credit
  from another frame is how a contract is credited with no frame of its own open;
* **a frame entry** (`EnterBalanceStatement`): the message's value moves from the caller to the
  recipient (`Message.transfer`), and nothing else moves; a `CALLCODE` (or any call whose caller is
  its recipient) moves value from an account to itself, a net zero;
* the **history's other transitions** move balances only as `Blanc.Chain.txPoints` and
  `opPoints` write them, by definition: the fee debit of the sender at preparation (inside
  `TopLevel.prepare`, before the history's second point of a transaction), the refund credit to the
  sender and the priority fee to the block's coinbase (`txPoints`' `s1`, `s2`: the coinbase may be
  any address, a contract's included), the self-destruct erasures and the touched-account sweep,
  and each withdrawal's credit (`withdrawalStep`).

Each statement is stated against `ether.md`'s lemmas T, W and B (`Blanc/Chain/Ether.lean`), which
bound the total ether and so exclude a wrap in every credit listed here.
-/

namespace Blanc.Chain

open Jaune

/-- An account's balance in a world. -/
abbrev balOf (w : World) (a : Address) : U256 := (w.state.get a).balance

/-- **J12, a frame step.** A step leaves every account's balance as it was, except a
`SELFDESTRUCT`, which moves only the balances of the frame's storage account and of the
beneficiary (the word on top of the stack). -/
def StepBalanceStatement : Prop :=
  ∀ (a : Address) (r : Frame.Running) (out : Step), step r = .ok out →
    match out with
    | .next _ s => balOf s.world a = balOf r.state.world a
    | .spawn child _ _ => balOf child.checkpoint.world a = balOf r.state.world a
    | .exit e => balOf e.state.world a = balOf r.state.world a ∨
        (r.getOp = some (.halt .selfdestruct) ∧
          (a = r.context.recipient ∨ ∃ x rest, r.state.machine.stack = x :: rest ∧ a = x.toAddress))

/-- **J12, a frame entry.** Entering a frame (one that runs code, or one that finishes at entry
with success) moves the message's value from its caller to its recipient when it carries value,
and moves no other balance; when the caller is the recipient nothing moves. -/
def EnterBalanceStatement : Prop :=
  ∀ (a : Address) (f : Frame) (w : World),
    ((∃ cr, enter f = .run cr ∧ cr.state.world = w) ∨
      ∃ out gas meters sub trail, enter f = .done (.ok (.success out gas meters w sub trail))) →
    let m := f.message
    let v := if m.transfersValue then m.context.value else 0
    (a ≠ m.context.caller → a ≠ m.context.recipient → balOf w a = balOf f.enteredWorld a) ∧
    (m.context.caller = m.context.recipient → balOf w a = balOf f.enteredWorld a) ∧
    (m.context.caller ≠ m.context.recipient → a = m.context.recipient →
      balOf w a = balOf f.enteredWorld a + v) ∧
    (m.context.caller ≠ m.context.recipient → a = m.context.caller →
      balOf w a = balOf f.enteredWorld a - v)

/-- **J12, the entered world.** A frame's entered world (its checkpoint, set up at the new address
for a creation) has every balance of the checkpoint. -/
def EnteredWorldBalanceStatement : Prop :=
  ∀ (a : Address) (f : Frame), balOf f.enteredWorld a = balOf f.checkpoint.world a

end Blanc.Chain
