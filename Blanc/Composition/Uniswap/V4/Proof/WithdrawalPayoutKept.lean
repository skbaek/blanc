import Blanc.Composition.Uniswap.V4.Proof.WithdrawalPayoutKeeps
import Blanc.Composition.Uniswap.V4.Proof.WithdrawalTakeSolvencySites
import Blanc.Composition.Uniswap.V4.Proof.IntegrityInv
import Blanc.Chain.CodePersists

/-!
# The payout keeps the position, across outside calls

From where the removal returns to where the request's call returns, the code that runs is the
callback's TAKE_PAIR (each positive take posts transient words and makes one call, the transfer),
and the exits of the callback, of the manager's `unlock` and of the request, which write only
transient words. `withdrawal_payout_keeps_any` carries any state-only fact across all of it but the
transfers. Here the fact is `SamePosition t ref` and the transfers are discharged from the strict
outside-call premise: across each call the two contracts make to outside code (`¬ Lp.Ours`), the
position is the same (`SamePosition`, integrity's grain).

* `Lp.code_at_takeTransfer`: an account with code at the callback's start has it at a transfer's
  checkpoint (so it is protected there).
* `Lp.sameBooks_of_callItem`: a call enters on the two contracts' storage as at its checkpoint.
* `Lp.transferKeeps_of_reached`: a transfer recorded under `root` (`Lp.ReachedPayment`) to outside
  code keeps `SamePosition t ref`.
* `Lp.etherTokenKeepSites_of_payments`: the keep sites from the payment sites.
* `withdrawal_payout_samePosition_any`: the payout keeps the position, for any request frame whose
  call is `root`, with no premise on where the removal starts.
-/

namespace Blanc.V4.Headline

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.Lift Blanc.Lift.UniswapV4
open PoolManager.GasModify (cw)
open PositionManager.GasCallback (modifyChild NegativeModifyCallbackReceipt TakeOfPair takePairRecipient)
open PositionManager.GasToCall (managerWord)

/-- The position manager's deployed runtime is not empty. -/
theorem Posm.code_size_ne : Posm.code.size ≠ 0 := by decide +kernel

/-- **Code persists to a take's transfer.** An account with code where the callback's walk
starts has the same code at the checkpoint of the call a take spawned along the walk makes. -/
theorem Lp.code_at_takeTransfer {a : Address} {cb cut running site : Frame.Running}
    {take nested : Frame} {p p' : Pending} {pc pc' : Nat}
    (hc : (cb.state.world.state.get a).code.size ≠ 0) (path : Frame.Run.Prefix cb cut)
    (spawn : step cut = .ok (.spawn take p pc)) (entered : enter take = .run running)
    (path' : Frame.Run.Prefix running site) (spawn' : step site = .ok (.spawn nested p' pc')) :
    (nested.checkpoint.world.state.get a).code.size ≠ 0 := by
  have atPrefix : ∀ {r q : Frame.Running}, (r.state.world.state.get a).code.size ≠ 0 →
      Frame.Run.Prefix r q → (q.state.world.state.get a).code = (r.state.world.state.get a).code := by
    intro r q hr walk
    let F : Frame.Run.Node := ⟨r, _, Frame.Run.append walk (Frame.Run.canonical q)⟩
    let N : Frame.Run.Node := ⟨q, _, Frame.Run.canonical q⟩
    have inside : N ∈ Frame.Run.spine F.run :=
      (Frame.Run.Node.prefix_iff_mem_spine F N).mp ⟨walk, rfl, rfl⟩
    exact (spine_keep_code F.run hr rfl).1 N inside
  have c1 : (cut.state.world.state.get a).code.size ≠ 0 := by rw [atPrefix hc path]; exact hc
  have c2 : (running.state.world.state.get a).code.size ≠ 0 := by
    rw [(enter_code spawn c1).1 running entered]; exact c1
  have c3 : (site.state.world.state.get a).code.size ≠ 0 := by rw [atPrefix c2 path']; exact c2
  have c4 := step_code (out := .spawn nested p' pc') c3 spawn'
  rw [c4]
  exact c3

/-- **A call enters on the two contracts' storage as at its checkpoint**, when it is a plain call
and both are protected there. -/
theorem Lp.sameBooks_of_callItem {child : Frame} {made : Call} {inside : List Item}
    (item : CallItemOf child made inside) (kind : child.message.kind = .call)
    (posm : child.checkpoint.world.state.Protected Posm.addr)
    (mgr : child.checkpoint.world.state.Protected manager) :
    Proof.SameBooks child.checkpoint.world made.start := by
  rcases item with ⟨_, _, start, _⟩ | ⟨_, cr, _, _, entered, start, _, _⟩
  · rw [start]
    unfold Frame.enteredWorld
    rw [kind]
    exact ⟨fun _ => rfl, fun _ => rfl⟩
  · rw [start]
    exact Proof.SameBooks.of_storage ((enter_keeps _ child posm (.inl kind)).1 cr entered).storage
      ((enter_keeps _ child mgr (.inl kind)).1 cr entered).storage

/-- **A recorded call settled as its child did.** -/
theorem Lp.callResult_of_settles {child : Frame} {made : Call} {inside : List Item}
    {res : Frame.Result} (item : CallItemOf child made inside)
    (settles : PoolManager.GasUnlock.TakeTransferSettles child res) : made.result = .ok res := by
  rcases item with ⟨_, done, _, _⟩ | ⟨_, cr, raw, c, entered, _, result, _⟩
  · rcases settles with d | ⟨_, _, e, _, _⟩
    · rw [d] at done
      injection done with h
      exact h.symm
    · rw [e] at done
      cases done
  · rcases settles with d | ⟨running, raw', e, ⟨t⟩, s⟩
    · rw [d] at entered
      cases entered
    · rw [e] at entered
      cases entered
      have exits : raw = Except.ok raw' := by
        rw [← (Frame.run_iff _ _).mp ⟨t⟩, ← (Frame.run_iff _ _).mp ⟨c⟩]
      rw [result, exits]
      exact s

/-- **A state-only change keeps the position.** -/
theorem Lp.samePosition_of_state {t : U256} {ref w w' : World} (same : w'.state = w.state)
    (kept : SamePosition t ref w) : SamePosition t ref w' :=
  (Proof.SameBooks.of_storage (by rw [same]) (by rw [same])).samePosition kept

/-- **A transfer to outside code recorded under `root` keeps the position.** The transfer
frame `nested` is the child of a call `c` recorded among `root`'s own calls
(`Lp.ReachedPayment`), a plain call to outside code; across `c` the position is the same
(`outside`), and `c` enters on the two contracts' storage as at `nested`'s checkpoint, where both
are protected. -/
theorem Lp.transferKeeps_of_reached {root : CallMade} {nested : Frame} {c : CallMade} {t : U256}
    {ref : World} (ours : Lp.Ours root.call.message.context)
    (outside : ∀ c ∈ callsAmong (ownCalls [root.attempt]), ¬ Lp.Ours c.call.message.context →
      SamePosition t c.call.start c.after)
    (reached : Lp.ReachedPayment root nested c) (notOurs : ¬ Lp.Ours c.call.message.context)
    (kind : c.call.message.kind = .call)
    (posm : nested.checkpoint.world.state.Protected Posm.addr)
    (mgr : nested.checkpoint.world.state.Protected manager) :
    Lp.TransferKeeps (SamePosition t ref) nested := by
  intro start output gas meter w sub trail settles
  have result := Lp.callResult_of_settles reached.item settles
  have across := outside _ (payment_mem_withdrawalAttempt ours notOurs reached.seen) notOurs
  change SamePosition t c.call.start c.after at across
  rw [reached.after_success _ _ _ _ _ _ result] at across
  have entry := (Lp.sameBooks_of_callItem reached.item (reached.message ▸ kind) posm mgr).samePosition
    start
  obtain ⟨o1, p1, l1, f1, h1, s1, i1⟩ := entry
  obtain ⟨o2, p2, l2, f2, h2, s2, i2⟩ := across
  exact ⟨o2.trans o1, p2.trans p1, l2.trans l1, fun side => (f2 side).trans (f1 side), h2.trans h1,
    s2.trans s1, i2.trans i1⟩

/-- **The keep sites from the payment sites.** At a site whose take sites are payments recorded
under `root` (`Lp.EtherTokenPaymentSites`), with the recipient, the second token and (when the
first currency word is a token) the first token outside code, and the two contracts holding code
where the walk to the site starts: each transfer keeps `SamePosition t ref`. -/
theorem Lp.etherTokenKeepSites_of_payments {root : CallMade} {cb site : Frame.Running} {p : Nat}
    {before : World} {seeds : List Bytes} {B0 B : RuleBook} {r : Address} {t : U256} {ref : World}
    (sites : Lp.EtherTokenPaymentSites root site p before seeds B0 B r)
    (ours : Lp.Ours root.call.message.context)
    (outside : ∀ c ∈ callsAmong (ownCalls [root.attempt]), ¬ Lp.Ours c.call.message.context →
      SamePosition t c.call.start c.after)
    (recipientOutside : ∀ ctx : CallContext, ctx.recipient = r → ¬ Lp.Ours ctx)
    (tokenOutside : ∀ ctx : CallContext, ctx.recipient = B.token.addr → ¬ Lp.Ours ctx)
    (firstOutside : (cw site.context 0x224).and addrMask ≠ 0 →
      ∀ ctx : CallContext, ctx.recipient = B0.token.addr → ¬ Lp.Ours ctx)
    (walk : Frame.Run.Prefix cb site)
    (posmCode : (cb.state.world.state.get Posm.addr).code.size ≠ 0)
    (managerHasCode : (cb.state.world.state.get manager).code.size ≠ 0) :
    Lp.EtherTokenKeepSites site p before (SamePosition t ref) := by
  have protects : ∀ {cut take running site' nested pp qc pp' qc'},
      Nonempty (Frame.Run.Prefix site cut) → step cut = .ok (.spawn take pp qc) →
      enter take = .run running → Nonempty (Frame.Run.Prefix running site') →
      step site' = .ok (.spawn nested pp' qc') →
      nested.checkpoint.world.state.Protected Posm.addr ∧
        nested.checkpoint.world.state.Protected manager := by
    intro cut take running site' nested pp qc pp' qc' ⟨path⟩ spawn entered ⟨path'⟩ spawn'
    exact ⟨protected_of_code (Lp.code_at_takeTransfer posmCode (Frame.Run.append walk path) spawn
        entered path' spawn'),
      protected_of_code (Lp.code_at_takeTransfer managerHasCode (Frame.Run.append walk path) spawn
        entered path' spawn')⟩
  refine ⟨?_, ?_⟩
  · intro _ _ _ _ cut take path pc spawn stack world live pair
    unfold Lp.TakeNested
    intro running site' nested entered path' atCall spawn' checkpoint transfer
    obtain ⟨c, reached, role⟩ := (sites.ether cut take path pc spawn stack world live pair).2
      running site' nested entered path' atCall spawn' checkpoint transfer
    have notOurs : ¬ Lp.Ours c.call.message.context := by
      unfold Lp.firstPayment at role
      split at role
      · exact recipientOutside _ role.2.1.2
      · rename_i token
        exact firstOutside token _ role.2.1.2
    obtain ⟨posm, mgr⟩ := protects path spawn entered path' spawn'
    obtain ⟨⟨_, _, _, _, kind⟩, _⟩ := role
    exact Lp.transferKeeps_of_reached ours outside reached notOurs kind posm mgr
  · intro _ _ _ cut take path pc spawn stack live pair _
    unfold Lp.TakeNested
    intro running site' nested entered path' atCall spawn' checkpoint transfer
    obtain ⟨c, reached, role⟩ := (sites.token cut take path pc spawn stack live pair).2
      running site' nested entered path' atCall spawn' checkpoint transfer
    obtain ⟨posm, mgr⟩ := protects path spawn entered path' spawn'
    obtain ⟨⟨_, _, _, _, kind⟩, ⟨_, toToken⟩, _⟩ := role
    exact Lp.transferKeeps_of_reached ours outside reached (tokenOutside _ toToken) kind posm mgr

/-- **The payout keeps the position**, for any amount up to the position's liquidity, for any
request frame `f` whose call is `root` (`message`, `back`): the premises of
`withdrawal_payout_keeps_any` but the carry's, and `outside`, the position the same across each
call the two contracts make to outside code in what `root` tried. Where the request's only
removal returns, and where the request returns, the position is the same. No premise names where
the removal starts or which call `root` is, so this serves the request at the top level and a
bundle's removal leg alike. -/
theorem withdrawal_payout_samePosition_any {min0 min1 : Nat} {f : Frame} {root : CallMade} {s : Frame.State}
    {G : Nat} {W : World} {books : RuleBooks} {held : Holding} {ask : Ask} {S seeds : List Bytes}
    {Gh : Proof.Ghost} {K K0 g0 d0 gas depth : Nat}
    {rword : Address} (deadline : Nat)
    (message : root.call.message = f.message) (back : Lp.ReturnsBack root f.message.context s)
    (hcode : f.message.context.code = Posm.code) (hfork : f.message.context.block.fork ∈ managerForks)
    (hcd : f.message.context.calldata = Lp.withdrawalWith W held.t ask.amount deadline min0 min1 rword)
    (hlive : f.message.context.block.timestamp.toNat ≤ deadline) (hdl : deadline < 2 ^ 256)
    (hstatic : f.message.context.isStatic = false)
    (hdepth : 4 + max d0 depth ≤ f.message.context.depthLeft)
    (hrec : f.message.context.recipient = Posm.addr)
    (hlock : Lp.NoRequest W) (hlocked : Locked W)
    (hmgr : W.state.getCode manager = managerCode) (hposm : W.state.getCode Posm.addr = Posm.code)
    (hside : Lp.ApprovedOrOwner W f.message.context.caller held.t)
    (holds : 0 < Lp.liquidity W held.t)
    (hpart : ask.amount ≤ Lp.liquidity W held.t) (unsubscribed : Lp.hasSubscriber W held.t = false)
    (quiet : Lp.NoRemovalHook (Lp.poolKey W held.t))
    (minima : min0 ≤ Lp.principal W held.t ask.amount 0 ∧ min1 ≤ Lp.principal W held.t ask.amount 1)
    (hfresh : Sh W s [] Memory.empty G 0) (hwarm : Posm.addr ∈ s.accessedAddresses) (hG : G + 351900 < 2 ^ 256)
    {M : Nat} {T0 : Nat} (within : Lp.ModifyWithin W f.message.context.caller held.t ask.amount M)
    (hgas : Lp.withdrawGasFloorAt M (Lp.pairNeed (Lp.poolKey W held.t).currency0 T0 g0 gas) ≤ G)
    (related : Proof.RelOn S W Gh)
    (positionListed : ∀ pre ∈ (Lp.position W held.t).readPre, pre ∈ S)
    (owedFits : ∀ i : Fin 2, Lp.owed W held.t ask.amount i < 2 ^ 127)
    (facts : LockFactsOn S W) (preApart : Proof.PreApart (S ++ constantPres))
    (tracked0 : deltaPre Posm.addr (Lp.poolKey W held.t).currency0 ∈ S)
    (tracked1 : deltaPre Posm.addr (Lp.poolKey W held.t).currency1 ∈ S)
    (lowerBitmap : bitmapPre (Lp.poolKey W held.t)
      (PoolManager.flipWordPos (PoolManager.intW (Lp.position W held.t).lo.val)
        (PoolManager.intW (Lp.poolKey W held.t).tickSpacing.val)).toInt ∈ S)
    (upperBitmap : bitmapPre (Lp.poolKey W held.t)
      (PoolManager.flipWordPos (PoolManager.intW (Lp.position W held.t).hi.val)
        (PoolManager.intW (Lp.poolKey W held.t).tickSpacing.val)).toInt ∈ S)
    (seedsApart : Proof.PreApart (seeds ++
      [deltaPre Posm.addr held.pool.currency0, deltaPre Posm.addr books.forCurrency1.token.addr] ++ constantPres))
    (layout : ∀ b ∈ books.forCurrency1.token.reads ++ books.forCurrency1.allowanceReads,
      manager ≠ b ∧ (Lp.callbackWorld W f.message.context.caller).state.Protected b)
    (covered : TokenState (seeds ++
      [deltaPre Posm.addr held.pool.currency0, deltaPre Posm.addr books.forCurrency1.token.addr])
      books.forCurrency1.token 0 (Lp.callbackWorld W f.message.context.caller) K)
    (zero : ∀ s, books.forCurrency1.allowance (Lp.callbackWorld W f.message.context.caller)
      manager s = 0)
    (code : ((Lp.callbackWorld W f.message.context.caller).state.get
      books.forCurrency1.token.addr).code.size ≠ 0)
    (firstAt : Lp.FirstAt held.pool.currency0 books.forCurrency0
      (seeds ++ [deltaPre Posm.addr held.pool.currency0, deltaPre Posm.addr books.forCurrency1.token.addr]) 0 K0
      (Lp.callbackWorld W f.message.context.caller))
    (token : held.pool.currency1 = books.forCurrency1.token.addr)
    (pool : Lp.poolKey W held.t = held.pool) (paid : Lp.RecipientResolves (· = f.message.context.caller) rword ask.recipient)
    (apart : books.forCurrency1.token.addr ≠ manager ∧ books.forCurrency1.token.addr ≠ Posm.addr)
    (firstPays : Lp.FirstPaysOut held.pool.currency0 books.forCurrency0 books.forCurrency1 ask.recipient g0 d0
      root.attempt)
    (pays : TokenPaysOut books.forCurrency1 ask.recipient gas depth root.attempt)
    (rules : KeepsRulesInside books.forCurrency1 root.attempt)
    (payments : ∀ callback state site access after,
      Lp.NegativeRemovalSite W f.message.context G held.t ask.amount min0 min1 rword callback state
        site access →
      Lp.ActualCallback ⟨0, f.message.context, s⟩ callback state →
      (∃ delta fees charge, NegativeModifyCallbackReceipt site
        (modifyChild site.context (Lp.callbackWorld W f.message.context.caller) site.state
          (Lp.valsWith W f.message.context.caller held.t ask.amount min0 min1) site.state.machine.gasLeft access)
        delta fees after charge) →
      Lp.RemovalPaymentSiteAt T0 root W f.message.context.caller held.t ask.amount min0 min1 ask.recipient
        books.forCurrency0 books.forCurrency1 seeds site access after)
    (outside : ∀ c ∈ callsAmong (ownCalls [root.attempt]), ¬ Lp.Ours c.call.message.context →
      SamePosition held.t c.call.start c.after) :
    ∀ (removal : CallMade) (w' : World), liquidityCallsIn root.kept = [removal] →
      ReturnsTo root.call.result w' → SamePosition held.t removal.after w' := by
  have ours : Lp.Ours root.call.message.context :=
    .inr ⟨by rw [message]; exact hrec, by rw [message]; exact hcode⟩
  have hasCode : ∀ {a : Address} {C : ByteArray}, W.state.getCode a = C → C.size ≠ 0 →
      ((Lp.callbackWorld W f.message.context.caller).state.get a).code.size ≠ 0 := by
    intro a C code size
    rw [Lp.callbackWorld_state]
    change (W.state.getCode a).size ≠ 0
    rw [code]
    exact size
  intro removal w' only returned
  refine withdrawal_payout_keeps_any (carry := SamePosition held.t removal.after) deadline message
    back hcode hfork hcd hlive hdl hstatic hdepth hrec hlock hlocked hmgr hposm hside holds hpart
    unsubscribed quiet minima hfresh hwarm hG within hgas related positionListed owedFits facts preApart tracked0
    tracked1 lowerBitmap upperBitmap seedsApart layout covered zero code firstAt token pool paid apart
    firstPays pays rules payments
    (fun w _ kept => Lp.samePosition_of_state
      (takePostedWorld_state w _ _) kept)
    (fun _ _ same kept => Lp.samePosition_of_state same kept) ?_ removal w' only returned
    (Proof.samePosition_refl _ _)
  intro callback state site access after atSite actual receipt
  have sitePays := (payments callback state site access after atSite actual receipt).1.2.2.2.2
  obtain ⟨_, _, _, _, _, _, _, packet, _, _, _, fresh, ⟨walk⟩, _, context, _⟩ := atSite
  have c0 : Lp.currency W held.t 0 = held.pool.currency0 := by
    change (Lp.poolKey W held.t).currency0 = _
    rw [pool]
  have c1 : Lp.currency W held.t 1 = books.forCurrency1.token.addr := by
    change (Lp.poolKey W held.t).currency1 = _
    rw [pool, token]
  have firstBook : held.pool.currency0 ≠ 0 →
      books.forCurrency0.token.addr = held.pool.currency0 ∧
        ∀ ctx : CallContext, ctx.recipient = held.pool.currency0 → ¬ Lp.Ours ctx := by
    intro token0
    have side := firstPays
    simp only [Lp.FirstPaysOut, token0, ↓reduceIte] at side
    exact ⟨side.1, side.2.2.2⟩
  have sitePacket : site.context.calldata = Lp.callbackCalldataWith held.t ask.amount min0 min1
      (Lp.currency W held.t 0) (Lp.currency W held.t 1) rword := by
    rw [context]
    exact packet
  have world : state.world = Lp.callbackWorld W f.message.context.caller := fresh.world
  refine Lp.etherTokenKeepSites_of_payments sitePays ours outside ?_ ?_ ?_ walk ?_ ?_
  · intro ctx atRecipient mine
    rcases mine with ⟨m, _⟩ | ⟨q, _⟩
    · exact paid.1.1 (atRecipient.symm.trans m)
    · exact paid.1.2.1 (atRecipient.symm.trans q)
  · intro ctx atToken mine
    rcases mine with ⟨m, _⟩ | ⟨q, _⟩
    · exact apart.1 (atToken.symm.trans m)
    · exact apart.2 (atToken.symm.trans q)
  · intro nonzero ctx atToken
    have c0nz : held.pool.currency0 ≠ 0 := by
      obtain ⟨word0, _⟩ := withdrawalCallback_currencyWords sitePacket c0 c1
      rw [word0, and_mask160_addr] at nonzero
      exact fun zero => nonzero (by rw [zero]; rfl)
    exact (firstBook c0nz).2 ctx (atToken.trans (firstBook c0nz).1)
  · show ((state.world).state.get Posm.addr).code.size ≠ 0
    rw [world]
    exact hasCode hposm Posm.code_size_ne
  · show ((state.world).state.get manager).code.size ≠ 0
    rw [world]
    exact hasCode hmgr Blanc.V4.Proof.managerCode_size_ne

end Blanc.V4.Headline
