import Blanc.Uniswap.V4.Exec.WitnessHistory
import Blanc.Uniswap.V4.Exec.WitnessKit
import Blanc.Uniswap.V4.Instance

/-!
# The full witness, checked (episode mac-uni-witness-20261128)

On `witnessHistory?` (the manager created by mainnet's signed transaction, then a pool, a position,
claims and a swap; `WitnessHistory.lean`), the module evaluates, and fails to build unless each
holds:

* **the root, two routes**: the place at the exit of the factory's `CREATE2` visit, with each
  hypothesis of `creation_roots_manager` decided there, the lemma applied (`RootOut.byLemma`), and
  `Rooted` decided from its definition (`RootOut.direct`);
* **each statement's premises together with its conclusion** (`TokenInstance`, `EtherInstance`,
  `FeeInstance`, `LedgerTokenInstance`, `LedgerEtherInstance`: one field per premise of
  `v4_solvent`, `v4_solvent_ether`, `v4_fees_accrue`, `v4_ledger_token`, `v4_ledger_ether`, and the
  conclusion), at the places the sheet names, with the numbers printed;
* **the controls**: a burned position's claim is zero; at an unlocked after-hook entry `Locked`
  fails and the inequality fails; a lying token fails the token premise; a colliding word fails the
  hash table.

Every instance is a `Prop` structure obtained in the branch the evaluation takes: its fields are
proof terms, from the kit's checkers and their proved soundness lemmas (`WitnessKit.lean`). The
level of each fact is **evaluated** (the branch is taken by compiled evaluation); the lemmas are
proved.
-/

namespace Blanc.V4.Witness

open Jaune Blanc.Chain Blanc.V4 Blanc.V4.Exec

/-! ### The instance bundles: one field per premise, and the conclusion -/

structure TokenInstance (hist : History) (c : Token) (p q : hist.Place)
    (holders : Finset Address) (positions : Finset Pos) : Prop where
  covered : UnderManagerForks hist
  rooted : ManagerRooted hist p
  le : p ≤ q
  observed : hist.Observed q
  locked : Locked (hist.world q)
  honest : Token.HonestOn manager c hist p q
  slots : HashesApart hist p q (listedPre c.addr holders positions)
  conclusion : obligations (hist.world q) c.addr holders positions ≤ c.balance (hist.world q) manager

structure EtherInstance (hist : History) (p q : hist.Place) (holders : Finset Address) (positions : Finset Pos) :
    Prop where
  covered : UnderManagerForks hist
  rooted : ManagerRooted hist p
  le : p ≤ q
  observed : hist.Observed q
  locked : Locked (hist.world q)
  ether : hist.EtherBelowFrom p
  slots : HashesApart hist p q (listedPre 0 holders positions)
  conclusion : obligations (hist.world q) 0 holders positions ≤ etherBalance (hist.world q)

structure FeeInstance (hist : History) (key : PoolKey) (r : TickRange) (side : Side) (p r₁ r₂ : hist.Place) :
    Prop where
  covered : UnderManagerForks hist
  rooted : ManagerRooted hist p
  le₁ : p ≤ r₁
  le₂ : r₁ ≤ r₂
  observed₁ : hist.Observed r₁
  observed₂ : hist.Observed r₂
  ticks : TicksInitialisedBetween hist key r r₁ r₂
  slots : HashesApart hist p r₂ {key.idPre, poolPre key, tickPre key r.lo, tickPre key r.hi}
  conclusion : ∃ cs, credits hist key side p r₁ r₂ = .ok cs ∧
      feeGrowthInside (hist.world r₂) key side r =
        feeGrowthInside (hist.world r₁) key side r +
          Nat.toU256 ((cs.filter fun c => decide (r.Contains c.tick)).map (·.growth)).sum

structure LedgerTokenInstance (hist : History) (c : Token) (p q : hist.Place)
    (holders : Finset Address) (positions : Finset Pos) : Prop where
  covered : UnderManagerForks hist
  rooted : ManagerRooted hist p
  le : p ≤ q
  named : Named hist q
  honest : Token.HonestOn manager c hist p q
  slots : HashesApart hist p q (listedPre c.addr holders positions)
  conclusion : BackedToken hist c p q holders positions

structure LedgerEtherInstance (hist : History) (p q : hist.Place) (holders : Finset Address)
    (positions : Finset Pos) : Prop where
  covered : UnderManagerForks hist
  rooted : ManagerRooted hist p
  le : p ≤ q
  named : Named hist q
  ether : hist.EtherBelowFrom p
  slots : HashesApart hist p q (listedPre 0 holders positions)
  conclusion : BackedEther hist p q holders positions

/-! ### Each instance is its statement's premises and conclusion (review condition C1)

Each term below applies the statement constant itself to the instance's premise fields and equates
the result with the instance's conclusion field. It type-checks only while the statement's
premises are exactly the fields, in order, and its conclusion is the field's type: a premise added
to a statement, or a conclusion changed, breaks the build here. -/

theorem tokenInstance_tie (h : v4_solvent) {hist : History} {c : Token}
    {p q : hist.Place} {hs : Finset Address} {ps : Finset Pos} (i : TokenInstance hist c p q hs ps) :
    i.conclusion = h hist i.covered c p q i.rooted i.le i.observed i.locked i.honest hs ps i.slots := rfl

theorem etherInstance_tie (h : v4_solvent_ether) {hist : History} {p q : hist.Place} {hs : Finset Address}
    {ps : Finset Pos} (i : EtherInstance hist p q hs ps) :
    i.conclusion = h hist i.covered p q i.rooted i.le i.observed i.locked i.ether hs ps i.slots := rfl

theorem feeInstance_tie (h : v4_fees_accrue) {hist : History} {key : PoolKey} {r : TickRange} {k : Side}
    {p r₁ r₂ : hist.Place} (i : FeeInstance hist key r k p r₁ r₂) :
    i.conclusion = h hist i.covered key r k p r₁ r₂ i.rooted i.le₁ i.le₂ i.observed₁ i.observed₂ i.ticks i.slots := rfl

theorem ledgerTokenInstance_tie (h : v4_ledger_token) {hist : History} {c : Token}
    {p q : hist.Place} {hs : Finset Address} {ps : Finset Pos} (i : LedgerTokenInstance hist c p q hs ps) :
    i.conclusion = h hist i.covered c p q i.rooted i.le i.named i.honest hs ps i.slots := rfl

theorem ledgerEtherInstance_tie (h : v4_ledger_ether) {hist : History} {p q : hist.Place}
    {hs : Finset Address} {ps : Finset Pos} (i : LedgerEtherInstance hist p q hs ps) :
    i.conclusion = h hist i.covered p q i.rooted i.le i.named i.ether hs ps i.slots := rfl

/-! ### The root -/

/-- The exit of a call site whose child is a creation at the manager's address. -/
def isCreationExit : Point × Tag → Bool
  | (_, some (_, _, _, .exit caller)) =>
    match caller.node.head with
    | .callRan f .. => f.message.kind == .create && f.message.context.recipient == manager
    | _ => false
  | _ => false

structure RootOut (hist : History) where
  p : hist.Place
  byLemma : Rooted manager managerCode OwnerOnly hist p
  direct : Rooted manager managerCode OwnerOnly hist p
  facts : List String
  /-- The facts the sheet states, each checked (the run throws on any `false`). -/
  checks : List (String × Bool)

theorem pts_get {hist : History} {tp : List (Point × Tag)} (htp : pointsT hist = tp) {j : Nat}
    {y : Point × Tag} (hj : tp[j]? = some y) (hlt : j < hist.points.length) :
    hist.pt ⟨j, hlt⟩ = y.1 := by
  have hpts : hist.points = tp.map Prod.fst := by rw [← htp, pointsT_map]
  obtain ⟨hl, he⟩ := List.getElem?_eq_some_iff.mp hj
  rw [pt_eq hpts]
  simp only [List.getElem_map, he]

def b2s (b : Bool) : String := if b then "yes" else "NO"

/-- Print a checked fact and throw unless it holds. -/
def need (b : Bool) (what : String) : IO Unit := do
  IO.println s!"   CHECK {what}: {b2s b}"
  unless b do throw (IO.userError s!"check failed: {what}")

/-- **The root by the creation lemma, and directly.** -/
def rootOf (hist : History) (tp : List (Point × Tag)) (htp : pointsT hist = tp) : Except String (RootOut hist) := do
  have hpts : hist.points = tp.map Prod.fst := by rw [← htp, pointsT_map]
  let some j := tp.findIdx? isCreationExit | throw "no exit of a creation at the manager"
  match hj : tp[j]? with
  | some (pt, some (b, c, o, .exit caller)) =>
    have hmem : (pt, some (b, c, o, Frame.Run.Event.exit caller)) ∈ tp := List.mem_of_getElem? hj
    have hpt : pt = (eventPoint b c o (.exit caller)).1 :=
      pointsT_ok hist _ (htp ▸ hmem) b c o _ rfl
    if hlt : j < hist.points.length then
      let p : hist.Place := ⟨j, hlt⟩
      have hp : hist.pt p = pt := pts_get htp hj hlt
      match hh : caller.node.head with
      | .callRan f _ raw _ s =>
        if hk : f.message.kind = .create then
        if hr : f.message.context.recipient = manager then
        if hc : f.message.context.code = managerCreation then
        if hf : f.message.context.block.fork ∈ managerForks then
        if hs : Frame.settlementCommits f raw = true then
        if hkept : (eventPoint b c o (.exit caller)).1.kept = true then
        if he : ∀ ctx ∈ caller.enclosing, ctx.recipient ≠ manager then
        if hd : manager ∉ selfDestructsOf f.checkpoint then
        if ho : ∀ l ∈ o.tail, manager ∉ l then
        if ht : (f.checkpoint.world.transientStorage.getD manager Storage.empty).isEmpty = true then
          let byLemma := creation_roots_manager hist p b c o caller f _ raw _ s (hp.trans hpt) hh hk hr hc hf hs
            (by rw [hp, hpt]; exact hkept) he hd ho (fun k _ => tload_zero_of_empty ht k)
          if hdir : rootedB ((tp.map Prod.fst)[j]'(hpts ▸ hlt)) = true then
            let entered := match enter f with | .run _ => true | _ => false
            let kbFork := (hist.runs[b]?.map (·.fork)) == some f.message.context.block.fork
            pure ⟨p, byLemma, rooted_of_check hpts p hdir,
              [s!"place {j} of {tp.length}: the exit of the factory's CREATE2 visit, block index {b}",
               s!"caller frame: recipient {caller.node.start.context.recipient.toHex}, path {caller.path}, outer {o.length} (tail {o.tail.length})",
               s!"spawned: recipient {f.message.context.recipient.toHex}, code {f.message.context.code.size} bytes, fork {repr f.message.context.block.fork |>.pretty}",
               s!"open frames at p {pt.openFrames.map (·.recipient.toHex)}",
               s!"manager storage at p: {(pt.world.state.get manager).storage.toList.map fun (k, v) => (k.toNat, Bytes.toHex v.toBytes)}"],
              [("the caller is the factory", caller.node.start.context.recipient == factory),
               ("the caller is the transaction's root frame (path [])", caller.path.isEmpty),
               ("caller.enclosing = []", caller.enclosing.isEmpty),
               ("outer.tail = []", o.tail.isEmpty),
               ("spawned kind = create", f.message.kind == .create),
               ("spawned recipient = manager", f.message.context.recipient == manager),
               ("spawned recipient = derivedAddress (computed in Lean)", f.message.context.recipient == derivedAddress),
               ("spawned code = managerCreation", f.message.context.code == managerCreation),
               ("entry of the spawned frame is .run", entered),
               ("spawned fork ∈ managerForks", decide (f.message.context.block.fork ∈ managerForks)),
               ("spawned fork = the kept block's fork", kbFork),
               ("settlementCommits", Frame.settlementCommits f raw),
               ("installed code = managerCode", decide (pt.world.state.getCode manager = managerCode)),
               ("creator's self-destruct set at the spawn empty", (selfDestructsOf f.checkpoint).isEmpty),
               ("manager's transient storage at the spawn empty", (f.checkpoint.world.transientStorage.getD manager Storage.empty).isEmpty),
               ("place kept", pt.kept),
               ("nothing scheduled for deletion at p", pt.deleting.isEmpty)]⟩
          else throw "Rooted, decided directly, fails"
        else throw "transient storage at the spawn" else throw "outer sites" else throw "self-destruct set"
        else throw "enclosing" else throw "kept" else throw "settlement" else throw "fork"
        else throw "code" else throw "recipient" else throw "kind"
      | _ => throw "the creation's head is not callRan"
    else throw "index"
  | _ => throw "the found place is not a tagged exit"

/-! ### The premises at a place, decided -/

instance (w : World) : Decidable (Locked w) := by unfold Locked; infer_instance

def lockedAt {hist : History} {pts : List Point} (hpts : hist.points = pts) (q : hist.Place) : Except String (PLift (Locked (hist.world q))) :=
  if h : Locked (pts[q.val]'(hpts ▸ q.isLt)).world then .ok ⟨by rw [world_eq hpts]; exact h⟩
  else .error s!"not locked at {q.val}"

def observedAt {hist : History} {pts : List Point} (hpts : hist.points = pts) (q : hist.Place) : Except String (PLift (hist.Observed q)) :=
  if h : observedB (pts[q.val]'(hpts ▸ q.isLt)) = true then .ok ⟨observed_of_check hpts q h⟩
  else .error s!"not observed at {q.val}"

def slotsAt {hist : History} {pts : List Point} (hpts : hist.points = pts) (p q : hist.Place) (L : List Bytes)
    (F : Finset Bytes) (hm : ∀ x, x ∈ L ↔ x ∈ F) :
    Except String (PLift (HashesApart hist p q F)) :=
  if h : tableApartB (wordTable (spanPreOn manager pts p.val q.val ++ L ++ constantPres)) plainSlots = true then
    .ok ⟨hashesApart_of_check hm (by rw [spanPre_eq hpts]; exact h)⟩
  else .error "hash table: a collision or a plain slot"

/-- The harness token: its address is not `0`, and it keeps the balance of `a` at slot `a`. -/
def tokenT : Token := slotToken token (by decide)

def honestAt {hist : History} {pts : List Point} (hpts : hist.points = pts) (p q : hist.Place) : Except String (PLift (Token.HonestOn manager tokenT hist p q)) :=
  if h : honestLoop manager tokenT p.val q.val 0 {} pts = true then .ok ⟨honestOn_of_check hpts tokenT p q h⟩
  else .error "token premise fails"

def etherAt {hist : History} {pts : List Point} (hpts : hist.points = pts) (p : hist.Place) : Except String (PLift (hist.EtherBelowFrom p)) :=
  if h : ∀ (i : Nat) (hi : i < hist.runs.length), (pts[p.val]'(hpts ▸ p.isLt)).block ≤ i →
      totalEther (hist.runs[i].parent.state) + withdrawalTotal hist.runs[i].block.withdrawals < 2 ^ 256 then
    .ok ⟨etherBelow_of hpts p h⟩
  else .error "ether premise fails"

def lePlace {hist : History} {pts : List Point} (_hpts : hist.points = pts) (p q : hist.Place) : Except String (PLift (p ≤ q)) :=
  if h : p ≤ q then .ok ⟨h⟩ else .error "order"

def tokenInstance {hist : History} {pts : List Point} (hpts : hist.points = pts) (rt : RootOut hist) (q : hist.Place) (holder : Address) (position : Pos) :
    Except String (PLift (TokenInstance hist tokenT rt.p q {holder} {position})) := do
  let ⟨cov⟩ ← covered? hist
  let ⟨le⟩ ← lePlace hpts rt.p q
  let ⟨obs⟩ ← observedAt hpts q
  let ⟨lk⟩ ← lockedAt hpts q
  let ⟨hon⟩ ← honestAt hpts rt.p q
  let ⟨sl⟩ ← slotsAt hpts rt.p q (listedPreList token holder position) _ (mem_listedPreList token holder position)
  if hc : obligations (pts[q.val]'(hpts ▸ q.isLt)).world token {holder} {position} ≤
      tokenT.balance (pts[q.val]'(hpts ▸ q.isLt)).world manager then
    pure ⟨⟨cov, rt.byLemma, le, obs, lk, hon, sl, by rw [world_eq hpts]; exact hc⟩⟩
  else throw "token conclusion fails"

def etherInstance {hist : History} {pts : List Point} (hpts : hist.points = pts) (rt : RootOut hist) (q : hist.Place) (holder : Address) (position : Pos) :
    Except String (PLift (EtherInstance hist rt.p q {holder} {position})) := do
  let ⟨cov⟩ ← covered? hist
  let ⟨le⟩ ← lePlace hpts rt.p q
  let ⟨obs⟩ ← observedAt hpts q
  let ⟨lk⟩ ← lockedAt hpts q
  let ⟨eth⟩ ← etherAt hpts rt.p
  let ⟨sl⟩ ← slotsAt hpts rt.p q (listedPreList 0 holder position) _ (mem_listedPreList 0 holder position)
  if hc : obligations (pts[q.val]'(hpts ▸ q.isLt)).world 0 {holder} {position} ≤
      etherBalance (pts[q.val]'(hpts ▸ q.isLt)).world then
    pure ⟨⟨cov, rt.byLemma, le, obs, lk, eth, sl, by rw [world_eq hpts]; exact hc⟩⟩
  else throw "ether conclusion fails"

def feeInstance {hist : History} {pts : List Point} (hpts : hist.points = pts) (rt : RootOut hist) (key : PoolKey) (r : TickRange) (i : Side) (r₁ r₂ : hist.Place) :
    Except String (PLift (FeeInstance hist key r i rt.p r₁ r₂)) := do
  let ⟨cov⟩ ← covered? hist
  let ⟨le₁⟩ ← lePlace hpts rt.p r₁
  let ⟨le₂⟩ ← lePlace hpts r₁ r₂
  let ⟨o₁⟩ ← observedAt hpts r₁
  let ⟨o₂⟩ ← observedAt hpts r₂
  let ⟨sl⟩ ← slotsAt hpts rt.p r₂ [key.idPre, poolPre key, tickPre key r.lo, tickPre key r.hi] _
    (fun x => by
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false, Finset.mem_insert,
        Finset.mem_singleton])
  if ht : ticksB pts key r.lo r.hi r₁.val r₂.val = true then
    match hcr : creditsOn pts key i rt.p.val r₁.val r₂.val with
    | .ok cs =>
      if heq : feeGrowthInside (pts[r₂.val]'(hpts ▸ r₂.isLt)).world key i r =
          feeGrowthInside (pts[r₁.val]'(hpts ▸ r₁.isLt)).world key i r +
            Nat.toU256 ((cs.filter fun c => decide (r.Contains c.tick)).map (·.growth)).sum then
        pure ⟨⟨cov, rt.byLemma, le₁, le₂, o₁, o₂,
          ticks_of_check hpts key r r₁ r₂ ht, sl,
          ⟨cs, (credits_eq hpts key i rt.p r₁ r₂).trans hcr, by rw [world_eq hpts, world_eq hpts]; exact heq⟩⟩⟩
      else throw "fee equation fails"
    | _ => throw "credits not ok"
  else throw "ticks not initialised"

def ledgerTokenInstance {hist : History} {pts : List Point} (hpts : hist.points = pts) (rt : RootOut hist) (q : hist.Place) (holder : Address) (position : Pos) :
    Except String (PLift (LedgerTokenInstance hist tokenT rt.p q {holder} {position})) := do
  let ⟨cov⟩ ← covered? hist
  let ⟨le⟩ ← lePlace hpts rt.p q
  let ⟨hon⟩ ← honestAt hpts rt.p q
  let ⟨sl⟩ ← slotsAt hpts rt.p q (listedPreList token holder position) _ (mem_listedPreList token holder position)
  if hnm : namedB (pts[q.val]'(hpts ▸ q.isLt)) = true then
    if hc : BackedTokenOn pts tokenT rt.p.val q.val (pts[q.val]'(hpts ▸ q.isLt)).world {holder} {position} then
      pure ⟨⟨cov, rt.byLemma, le, named_of hpts q hnm, hon, sl,
        backedToken_of hpts tokenT rt.p q {holder} {position} hc⟩⟩
    else throw "token backing fails"
  else throw "not named"

def ledgerEtherInstance {hist : History} {pts : List Point} (hpts : hist.points = pts) (rt : RootOut hist) (q : hist.Place) (holder : Address) (position : Pos) :
    Except String (PLift (LedgerEtherInstance hist rt.p q {holder} {position})) := do
  let ⟨cov⟩ ← covered? hist
  let ⟨le⟩ ← lePlace hpts rt.p q
  let ⟨eth⟩ ← etherAt hpts rt.p
  let ⟨sl⟩ ← slotsAt hpts rt.p q (listedPreList 0 holder position) _ (mem_listedPreList 0 holder position)
  if hnm : namedB (pts[q.val]'(hpts ▸ q.isLt)) = true then
    if hc : BackedEtherOn pts rt.p.val q.val (pts[q.val]'(hpts ▸ q.isLt)) {holder} {position} then
      pure ⟨⟨cov, rt.byLemma, le, named_of hpts q hnm, eth, sl,
        backedEther_of hpts rt.p q {holder} {position} hc⟩⟩
    else throw "ether backing fails"
  else throw "not named"

/-! ### Finding places -/

def placeOf (hist : History) (pts : List Point) (hpts : hist.points = pts) (f : Point → Bool) :
    Except String hist.Place := do
  let some j := pts.findIdx? f | throw "place not found"
  if h : j < hist.points.length then pure ⟨j, h⟩ else throw "index"

def lastPlaceOf (hist : History) (pts : List Point) (f : Point → Bool) : Except String hist.Place := do
  let some (_, j) := ((pts.zipIdx).filter fun (pt, _) => f pt).getLast? | throw "place not found"
  if h : j < hist.points.length then pure ⟨j, h⟩ else throw "index"

def lastPlace (hist : History) : Except String hist.Place :=
  if h : 0 < hist.points.length then .ok ⟨hist.points.length - 1, by omega⟩ else .error "no points"

/-- The top-level frame entry, into `dst`, of a transaction of block index `b` whose root commits
(the swap block's first transaction fails, so its entry is not observed). -/
def isTopEntry (b : Nat) (dst : Address) (pt : Point) : Bool :=
  pt.block == b && pt.rootCommits && match pt.visit with
    | some v => v.frameStart && v.path.isEmpty && v.node.start.context.recipient == dst
    | none => false

/-- The entry of a router `transfer` of the token in block index 1 (each follows a `sync`). -/
def isTokenTransferEntry (pt : Point) : Bool :=
  pt.block == 1 && match pt.visit with
  | some v => v.frameStart && v.node.start.context.recipient == token &&
      v.node.start.context.caller == router &&
      calldataSelector v.node.start.context.calldata == selTransfer
  | none => false

/-- A manager call site of the token's `transfer` (a `take`) in block index 2. -/
def isTakeSite (pt : Point) : Bool :=
  pt.block == 2 && match pt.visit with
  | some v => RunsAs manager v.node.start.context && v.kept &&
      match spawnOf v with
      | some sp => sp.child.message.context.recipient == token &&
          calldataSelector sp.child.message.context.calldata == selTransfer
      | none => false
  | none => false

/-- Whether each transaction root of block index 2 commits. -/
def swapBlockStatus (hist : History) : List (Option Bool) :=
  match hist.runs[2]? with
  | some r => r.body.operationResults.filterMap fun op => match op with
    | .transaction run => some (run.messageResult.enteredRoot.map fun r => Frame.settlementCommits r.frame r.outcome)
    | _ => none
  | none => []

/-- A manager frame entry selecting `swap`. -/
def isSwapEntry (pt : Point) : Bool :=
  match pt.visit with
  | some v => v.frameStart && RunsAs manager v.node.start.context &&
      calldataSelector v.node.start.context.calldata == selSwap
  | none => false

/-- The entry of the hook's `afterAddLiquidity`. -/
def isAfterAddEntry (pt : Point) : Bool :=
  match pt.visit with
  | some v => v.frameStart && v.node.start.context.recipient == hookW &&
      calldataSelector v.node.start.context.calldata == selAfterAdd
  | none => false

def tipOf (b : Nat) (pt : Point) : Bool := pt.tip && pt.block == b

/-! ### Reporting -/

/-- The witness position's range, `[loW, hiW)`. -/
def rangeW : TickRange := ⟨tickIx loW, tickIx hiW, by show loW < hiW; decide⟩

def balOf (w : World) (c : Address) : Nat := if c = 0 then etherBalance w else tokenT.balance w manager

def termsAt (w : World) (c : Address) : String :=
  s!"claimBalance(router) {claimBalance w c router}, protocolFeesAccrued {protocolFeesAccrued w c}, owedToPosition {owedToPosition w c posW} (principalDown {(match posW.key.side c with | some i => Blanc.CL.principalDown i (positionLiquidity w posW) posW.lo posW.hi (sqrtPrice w posW.key) (tick w posW.key) | none => 0)}, fees {feesOwedToPosition w c posW}), obligations {obligations w c {router} {posW}}, balance {balOf w c}"

def lines (title : String) (ls : List String) : IO Unit := do
  IO.println s!"== {title}"
  for l in ls do IO.println s!"   {l}"

/-! ### The run -/

#eval show IO Unit from do
  let t0 ← IO.monoMsNow
  let hist ← IO.ofExcept (witnessHistory?.mapError IO.userError)
  let tp := pointsT hist
  have htp : pointsT hist = tp := rfl
  let pts := tp.map Prod.fst
  have hpts : hist.points = pts := (pointsT_map hist).symm
  let ex {α : Type} (e : Except String α) : IO α := IO.ofExcept (e.mapError IO.userError)
  lines "history" ([s!"{hist.runs.length} blocks, {pts.length} points, forks {hist.runs.map (repr ·.fork |>.pretty)}, covered: yes (decided)"] ++
    hist.runs.map fun kb => s!"block {kb.block.header.number}: timestamp {kb.block.header.timestamp}, {kb.block.transactions.length} tx, gas used {kb.block.header.gasUsed}, base fee {kb.block.header.baseFeePerGas.getD 0}, state root {Bytes.toHex kb.block.header.stateRoot.toBytes}")
  -- the creation transaction, as Jaune reads it
  let creationGas := (hist.runs[0]?.map (·.block.header.gasUsed)).getD 0
  lines "creation transaction" [s!"gas used in Jaune {creationGas}, mainnet's receipt {Data.receiptGasUsed} (limit {Data.txGas}); test key's address {testEOA.toHex}"]
  need ((Bytes.keccak (2 :: creationTx.toRlpItem.toBytes)).toNat == Data.txHash) "transaction hash (Jaune's encoding) = mainnet's 0x747e…8528"
  need (recoverSender 1 creationTx == .ok deployer) "sender recovered by Jaune = 0x6b93…82c1"
  need (creationGas == Data.receiptGasUsed) "creation gas used in Jaune = mainnet's receipt"
  need (derivedAddress == manager) "CREATE2 address computed in Lean from factory, salt and managerCreation = manager"
  need ((Hex.toBytes Data.factoryRuntimeHex).isSome && (Hex.toBytes Data.txInputHex).isSome &&
    (Hex.toBytes Data.blockExtraDataHex).isSome && (Hex.toBytes lyingTokenHex).isSome) "every hex literal parses"
  need (factoryRuntime.size == 2668 && Bytes.sha256 factoryRuntime.toList == 0x08f13092761361388c8c3cfea5e407a95d34e40f78a6ae73b36ddfdfec692fb3)
    "factory runtime = w1b's record (2,668 bytes, SHA-256 08f13092…2fb3)"
  -- the use transactions' signatures, for the offline cross-check
  for kb in hist.runs.drop 1 do
    for t in kb.block.transactions do
      match t with
      | .inl bs => match decodeTransaction (initBlockContext kb.fork kb.parent kb.block.header).rules (.inl bs) with
        | .ok tx =>
          IO.println s!"   signed: hash {(tx.signingHash.map (·.toNat)).getD 0} r {(Bytes.toU256 tx.r).toNat} s {(Bytes.toU256 tx.s).toNat} v {tx.v}"
          need (recoverSender 1 tx == .ok testEOA) "its sender recovered by Jaune is the test account"
        | .error _ => throw (IO.userError "decode")
      | .inr _ => pure ()
  -- step 3: the root
  let rt ← ex (rootOf hist tp htp)
  lines "root: creation_roots_manager applied, and Rooted decided directly (both hold)" rt.facts
  for (what, b) in rt.checks do need b what
  -- places
  let qTip ← ex (lastPlace hist)
  let qEntry ← ex (placeOf hist pts hpts (isTopEntry 2 router))
  let r₁ ← ex (placeOf hist pts hpts (tipOf 2))
  let qHook ← ex (placeOf hist pts hpts isAfterAddEntry)
  -- I1 controls: the rooting premise fails before the creation and once the storage has grown
  let q0 ← ex (placeOf hist pts hpts (fun pt => pt.block == 0))
  let w0 := (pts[q0.val]'(hpts ▸ q0.isLt)).world
  if hc0 : w0.state.getCode manager ≠ managerCode then
    have _notRooted0 : ¬ ManagerRooted hist q0 :=
      not_managerRooted_of_code (by rw [world_eq hpts]; exact hc0)
    lines "control (I1): before the creation" [s!"place {q0.val} (the creation block's first point): the manager's code has {w0.state.getCode manager |>.size} bytes, not managerCode; ¬ ManagerRooted (not_managerRooted_of_code)"]
  else throw (IO.userError "control: the manager has its code before its creation")
  let w₁c := (pts[r₁.val]'(hpts ▸ r₁.isLt)).world
  let grown := ((w₁c.state.get manager).storage.toList.map fun (k, _) => k.toNat).filter fun k =>
    k != ownerSlot && sload manager w₁c k != 0
  match grown with
  | k :: _ =>
    if hg : k < 2 ^ 256 ∧ k ≠ ownerSlot ∧ sload manager w₁c k ≠ 0 then
      have _notRooted1 : ¬ ManagerRooted hist r₁ :=
        not_managerRooted_of_slot hg.1 hg.2.1 (by rw [world_eq hpts]; exact hg.2.2)
      lines "control (I1): once the storage has grown" [s!"place {r₁.val} (the tip before the swap block): {grown.length} nonzero slots besides the owner's, e.g. slot {k}; ¬ ManagerRooted (not_managerRooted_of_slot)"]
    else throw (IO.userError "control: grown slot")
  | [] => throw (IO.userError "control: the storage has not grown")
  lines "places" [s!"p {rt.p.val}; q tip {qTip.val}; q entry of the committed swap tx's router frame {qEntry.val}; r₁ tip before the swap block {r₁.val}; the hook's afterAddLiquidity entry {qHook.val}"]
  -- step 4: solvency
  for q in [qTip, qEntry] do
    let w := (pts[q.val]'(hpts ▸ q.isLt)).world
    let _ ← ex (tokenInstance hpts rt q router posW)
    lines s!"v4_solvent at {q.val}: every premise and the conclusion hold" [termsAt w token,
      s!"span preimages hashed by the manager in [p, q]: {(spanPreOn manager pts rt.p.val q.val).length} ({(spanPreOn manager pts rt.p.val q.val).dedup.length} distinct), table {(wordTable (spanPreOn manager pts rt.p.val q.val ++ listedPreList token router posW ++ constantPres)).length} words"]
    let _ ← ex (etherInstance hpts rt q router posW)
    lines s!"v4_solvent_ether at {q.val}: every premise and the conclusion hold" [termsAt w 0,
      s!"ether in existence per block (parent tip): {hist.runs.map fun kb => totalEther kb.parent.state}"]
    if owedToPosition w 0 posW = 0 ∨ owedToPosition w token posW = 0 ∨ claimBalance w 0 router = 0 ∨ claimBalance w token router = 0 then
      throw (IO.userError "a claim is not positive")
  need (decide (0 < protocolFeesAccrued (pts[qTip.val]'(hpts ▸ qTip.isLt)).world 0)) "protocol fees accrued in ether at the last tip are positive"
  -- what is undone between r₁ and r₂
  let span := (pts.zipIdx).filter fun (_, j) => r₁.val ≤ j ∧ j ≤ qTip.val
  let undone := (span.filter fun (pt, _) => !pt.kept).length
  let restoring := (span.filter fun (pt, _) => pt.restored).length
  let swaps := span.filter fun (pt, _) => isSwapEntry pt
  let keptSwaps := swaps.filter fun (pt, _) => match pt.visit with | some v => v.kept && pt.rootCommits | none => false
  lines "undone places between r₁ and r₂" [
    s!"points with kept = false: {undone}; restoring transitions: {restoring}",
    s!"manager swap frames entered: {swaps.length} at {swaps.map (·.2)}; kept with a committing root: {keptSwaps.length} at {keptSwaps.map (·.2)}",
    s!"the swap block's transactions, root commits: {swapBlockStatus hist}"]
  need (decide (0 < undone)) "some point between r₁ and r₂ is undone (kept = false)"
  need (decide (0 < restoring)) "some transition between r₁ and r₂ is an undoing (restored)"
  need (swapBlockStatus hist == [some false, some true]) "the swap block's first transaction fails, its second commits"
  need (swaps.length == 3 && keptSwaps.length == 1) "three swap frames between r₁ and r₂, one kept (the failed transaction's and the swallowed one undone)"
  -- fee accrual around the swap
  let fi ← ex (feeInstance hpts rt keyW rangeW .token0 r₁ qTip)
  let _ := fi
  let w₁ := (pts[r₁.val]'(hpts ▸ r₁.isLt)).world
  let w₂ := (pts[qTip.val]'(hpts ▸ qTip.isLt)).world
  match creditsOn pts keyW .token0 rt.p.val r₁.val qTip.val with
  | .ok cs =>
    let inRange := (cs.filter fun c => decide (loW ≤ c.tick ∧ c.tick < hiW)).map (·.growth)
    lines "v4_fees_accrue between r₁ and the last tip, side 0: every premise and the conclusion hold" [
      s!"credits ok: {cs.length} step credits, ticks {cs.map (·.tick)}, growths {cs.map (·.growth)}",
      s!"growth inside at r₁ {(feeGrowthInside w₁ keyW .token0 rangeW).toNat}, at r₂ {(feeGrowthInside w₂ keyW .token0 rangeW).toNat}, sum of credits in range {inRange.sum}",
      s!"stored tick at r₁ {tick w₁ keyW}, at r₂ {tick w₂ keyW}; global growth side 0 at r₂ {feeGrowthGlobal w₂ keyW 0}"]
    need (decide (0 < inRange.sum)) "the fee growth inside is nonzero"
    need ((cs.map (·.place)).dedup.length == 1) "the credits come from one swap only (the undone ones add none)"
    need (decide (0 < protocolFee w₂ keyW)) s!"the pool's protocol fee is on ({protocolFee w₂ keyW})"
  | _ => throw (IO.userError "credits")
  -- the ledger statements at the unlocked after-hook entry
  let wH := (pts[qHook.val]'(hpts ▸ qHook.isLt)).world
  let _ ← ex (ledgerTokenInstance hpts rt qHook router posW)
  let _ ← ex (ledgerEtherInstance hpts rt qHook router posW)
  let bal := fun w => tokenT.balance w manager
  need (decide (¬ Locked wH)) "the afterAddLiquidity entry is not locked"
  lines s!"v4_ledger_token and v4_ledger_ether at the afterAddLiquidity entry {qHook.val}: every premise and the conclusion hold" [
    s!"token: obligations {obligations wH token {router} {posW}}, posted {postedDeltasOn pts rt.p.val qHook.val wH token}, unposted {unpostedOn pts token bal rt.p.val qHook.val token}, in progress {inProgressOn pts token bal rt.p.val qHook.val}, balance {bal wH}",
    s!"ether: obligations {obligations wH 0 {router} {posW}}, posted {postedDeltasOn pts rt.p.val qHook.val wH 0}, unposted {unpostedOn pts 0 etherBalance rt.p.val qHook.val 0}, in flight {etherInFlightPt (pts[qHook.val]'(hpts ▸ qHook.isLt))}, balance {etherBalance wH}"]
  -- the ledger statements at harder places: between a sync and its settle, and at a take's call site
  -- the second sync of the pool session, when the manager already holds the minted claims' tokens
  let qSync ← ex (lastPlaceOf hist pts isTokenTransferEntry)
  let qTake ← ex (placeOf hist pts hpts isTakeSite)
  for (q, name) in [(qSync, "the router's token transfer after a sync"), (qTake, "the manager's call site of a take")] do
    let w := (pts[q.val]'(hpts ▸ q.isLt)).world
    let _ ← ex (ledgerTokenInstance hpts rt q router posW)
    let _ ← ex (ledgerEtherInstance hpts rt q router posW)
    let lhsT : Int := obligations w token {router} {posW} + postedDeltasOn pts rt.p.val q.val w token +
      unpostedOn pts token bal rt.p.val q.val token + inProgressOn pts token bal rt.p.val q.val
    lines s!"v4_ledger_token and v4_ledger_ether at {q.val} ({name}): every premise and the conclusion hold" [
      s!"token: obligations {obligations w token {router} {posW}}, posted {postedDeltasOn pts rt.p.val q.val w token}, unposted {unpostedOn pts token bal rt.p.val q.val token}, in progress {inProgressOn pts token bal rt.p.val q.val}, lhs {lhsT}, balance {bal w}, synced {(syncedCurrency w).toHex}, reserve {syncedReserve w}",
      s!"ether: obligations {obligations w 0 {router} {posW}}, posted {postedDeltasOn pts rt.p.val q.val w 0}, in flight {etherInFlightPt (pts[q.val]'(hpts ▸ q.isLt))}, balance {etherBalance w}"]
  let wS := (pts[qSync.val]'(hpts ▸ qSync.isLt)).world
  let wT := (pts[qTake.val]'(hpts ▸ qTake.isLt)).world
  need (syncedCurrency wS == token) "at the sync place the token is the synced currency (the reserve conjunct is in force)"
  need (postedDeltasOn pts rt.p.val qSync.val wS token != 0) "at the sync place a token delta is posted"
  need (decide (0 < syncedReserve wS)) "at the sync place the synced reserve is positive"
  need (decide (0 < inProgressOn pts token bal rt.p.val qTake.val)) "at the take's call site a transfer is in progress"
  -- control: an unlocked after-hook entry
  let lockedThere := decide (Locked wH)
  let tokOk := decide (obligations wH token {router} {posW} ≤ bal wH)
  let ethOk := decide (obligations wH 0 {router} {posW} ≤ etherBalance wH)
  lines "control: q at the unlocked afterAddLiquidity entry" [
    s!"Locked: {b2s lockedThere}; obligations ≤ balance: token {b2s tokOk}, ether {b2s ethOk}",
    s!"shortfall token {(obligations wH token {router} {posW} : Int) - bal wH}, ether {(obligations wH 0 {router} {posW} : Int) - etherBalance wH}; unposted token {unpostedOn pts token bal rt.p.val qHook.val token}, ether {unpostedOn pts 0 etherBalance rt.p.val qHook.val 0}"]
  if lockedThere || tokOk || ethOk then throw (IO.userError "control: unlocked entry")
  -- control: a colliding word in the hash table
  let T := wordTable (spanPreOn manager pts rt.p.val qTip.val ++ listedPreList token router posW ++ constantPres)
  let T' := match T with
    | a :: b :: rest => a :: (b.1, b.2.1, a.2.2) :: rest
    | t => t
  lines "control (a check of the checker): two offsets of one preimage made equal in the table" [
    s!"table as computed apart: {b2s (tableApartB T plainSlots)}; with offset 1 of the first preimage given offset 0's word: {b2s (tableApartB T' plainSlots)}"]
  if !tableApartB T plainSlots || tableApartB T' plainSlots then throw (IO.userError "control: collision")
  let t1 ← IO.monoMsNow
  IO.println s!"== main witness checked in {t1 - t0} ms"
  -- control: the position burned before q
  let trB ← IO.ofExcept (burnedHistory?.mapError IO.userError)
  let ptsB := trB.points
  let wB := ((ptsB.getLast?.map (·.world)).getD (stateWorld .empty))
  lines "control: the position burned in a fourth block" [s!"{trB.runs.length} blocks; at the last tip: " ++ termsAt wB 0, termsAt wB token]
  if owedToPosition wB 0 posW != 0 || owedToPosition wB token posW != 0 then throw (IO.userError "control: burn")
  -- control: the lying token
  let trL ← IO.ofExcept (lyingHistory?.mapError IO.userError)
  let tpL := pointsT trL
  let ptsL := tpL.map Prod.fst
  let rtL ← ex (rootOf trL tpL rfl)
  have hptsL : trL.points = ptsL := (pointsT_map trL).symm
  let qLp ← ex (lastPlace trL)
  let qL := qLp.val
  let honest := honestLoop manager tokenT rtL.p.val qL 0 {} ptsL
  -- a "no" of the scan is a disproof of the premise (`not_honestOn_of_check`, proved)
  if hno : honestLoop manager tokenT rtL.p.val qLp.val 0 {} ptsL = false then
    have _notHonest : ¬ Token.HonestOn manager tokenT trL rtL.p qLp := not_honestOn_of_check hptsL tokenT rtL.p qLp hno
    IO.println "   ¬ Token.HonestOn manager tokenT trL p q obtained (not_honestOn_of_check)"
  else throw (IO.userError "control: lying token")
  -- the first failing arrival
  let scans := ptsL.scanl (arrive manager token (fun w => tokenT.balance w manager) rtL.p.val) {}
  let badAt := (scans.zip ptsL).zipIdx.find? fun ((s, pt), j) =>
    rtL.p.val < j && j ≤ qL && !honestArrivalB manager tokenT rtL.p.val s pt
  let detail := match badAt with
    | some ((s, pt), _) =>
      let bal := fun w => tokenT.balance w manager
      ((arrive manager token bal rtL.p.val s pt).closed.filter fun e =>
          decide (rtL.p.val ≤ e.site) && decide (IsBalanceQuery manager token e.siteCtx e.sp)).map fun e =>
        s!"balance query sited at {e.site}: decoded answer {decodedWord? e.sp.result}, the reader's balance in the entered world {bal e.sp.child.enteredWorld}"
    | none => []
  lines "control: a token that lies in balanceOf" ([s!"{trL.runs.length} blocks built; token premise over (p, last tip]: {b2s honest}; first failing arrival at place {badAt.map (·.2)}"] ++ detail)
  if honest then throw (IO.userError "control: lying token")
  IO.println s!"== all checked in {(← IO.monoMsNow) - t0} ms"

end Blanc.V4.Witness
