import Blanc.Composition.Uniswap.V4.Proof.MintCarryShell
import Blanc.Composition.Uniswap.V4.Proof.MintCarryFilingOrder
import Blanc.Composition.Uniswap.V4.Proof.MintCarryReduction
import Blanc.Composition.Uniswap.V4.Proof.HistoricalBurnMoves
import Blanc.Composition.Uniswap.V4.Proof.IntegritySpanBlocks

/-!
# Route Y, step D: the mint carry from the walks

Goal `blanc-uniswap-line-v1`, brief `v4-mac-mintcarry13-20261212`. The action rule
(`actionRule_of`) from `actionMint_of`, with its premises from the context and the named walks:
the two store orders (`MintCarryWalks.burnStoreOrder`, `filingOrder`), the record at a liquidity
call (`MintCarryWalks.callRecord`, from the frame's hashes kept apart, the manager's code on its
spine, and the manager no precompile), W-B (`burnRemovesAll`), the zero-spacing fact
(`callsZeroSpacing`). Then (a) (`request_of_rule`), the obligations, `MintInvCarried`, and
`UnmintedEmptyFrom`.
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Headline

/-- **The frame's own hashes are among what the position manager hashed in the history.** -/
theorem ownHashes_posmHashed {hist : History} {blk : Block.Run hist.cfg} (inHist : blk ∈ hist.runs)
    {A : Frame.Run.Node} (scope : ScopeFrame (blockDid blk) A)
    (recipient : A.start.context.recipient = Posm.addr) : ∀ x ∈ ownHashes A, x ∈ posmHashed hist := by
  intro x hx
  have mem := ownHashes_mem_hashedBy (acct := Posm.addr) (by unfold RunsAs; rw [recipient]; exact beq_self_eq_true _)
    (hashStepsSeen_of_listed scope.listed fun _ h => h) x hx
  exact List.mem_flatMap.mpr ⟨blk, inHist, mem⟩

/-- **The action rule from the walks**, in a block after `max freshAt posmFreshAt`
(`actionMint_of`). -/
theorem actionRule_of (walks : MintCarryWalks) {hist : History} {freshAt posmFreshAt readAt : Nat}
    {read : World} {t : U256} {p : Pos} (ctx : MintCtx hist freshAt posmFreshAt readAt read t p)
    {blk : Block.Run hist.cfg} (member : blk ∈ hist.runs.drop (max freshAt posmFreshAt + 1)) :
    ActionRule hist t p blk := by
  intro R A scopeR recipientR entryR senderR scope recipient entry finished under start
  have placedMax : ContractsInPlaceBy hist freshAt posmFreshAt (max freshAt posmFreshAt) :=
    ⟨ctx.placed.1, Nat.le_max_left _ _, Nat.le_max_right _ _⟩
  have inHist : blk ∈ hist.runs := List.mem_of_mem_drop member
  obtain ⟨runs, -, -⟩ := call_reached ctx.forks placedMax member
  have callsBack : ManagerCallsBackToUnlocker (blockDid blk) := by
    obtain ⟨j, hj, later, rfl⟩ := exists_getElem_of_mem_drop member
    exact managerCallbackStatement hist freshAt posmFreshAt readAt ctx.forks ctx.placed _
      (getElem_mem_drop hj (by omega))
  have apartM : ManagerApartIn (blockDid blk) p := by
    rw [← ctx.record]
    exact managerApart_of_block inHist ctx.apart.1
  have noCollision : NoSlotCollision hist p.readPre.toFinset := by
    rw [← ctx.record]
    exact noSlotCollision_of_positionSlotsApart ctx.apart
  have frame := scope.posmFrame recipient
  have sized := scope.facts.frameSized_core
  have ownIn := ownHashes_posmHashed inHist scope recipient
  have mgrCoded : (A.start.state.world.state.get manager).code.size ≠ 0 := by
    change (A.start.state.world.state.getCode manager).size ≠ 0
    rw [scope.facts.stored]
    exact managerCode_size_ne
  have h : ActHyps hist read t p A :=
    { act := ⟨frame, scope.posmCodedStart, mgrCoded⟩
      finished := finished
      order := walks.burnStoreOrder entry frame (allStaticProtectedKept A) sized scope.posmCodedStart
        (fun g hg => scope.facts.spineCode hg)
        (managerWord_toAddress ▸ manager_not_precompile A.start.context.block) t
      filing := filingOrder entry frame (allStaticProtectedKept A) sized t
      apart := ctx.apart.2
      ownIn := ownIn
      idBits := ctx.idBits }
  have apartOwn : PosmPreApart (ownHashes A) := h.pre fun x hx => ActHyps.mem_hashed (ownIn x hx)
  have record := walks.callRecord entry frame sized scope.posmCodedStart apartOwn
    (fun g hg => scope.facts.spineCode hg)
    (managerWord_toAddress ▸ manager_not_precompile A.start.context.block) t
  have noShellR := shell_noShell ctx member scopeR recipientR entryR senderR
  have noShell : ∀ made inside after, Item.call made inside after ∈ everywhere (did A.run) →
      succeeded made.result = true → ¬ ShellCall made.message.context :=
    fun made inside after mem kept => noShellR made inside after (under _ mem) kept
  have removes : BurnRemovesIn hist A := burnRemovesIn_of_all (burnRemovesAll hist freshAt posmFreshAt readAt ctx.forks ctx.placed)
    member runs callsBack scopeR recipientR entryR senderR scope under
  have zeroSpacing : ∀ {i : Nat} (c : RanAt A i), succeeded c.made.result = true →
      c.f.message.context.recipient = manager → p.key.tickSpacing.val = 0 →
      positionLiquidity c.state.world p = 0 := by
    intro i c _ _ zero
    exact ((callsZeroSpacing ctx.forks ctx.placed).mono (Nat.le_max_left _ _) p zero noCollision blk member
      c.made _ c.state.world (scope.item_mem c) (.inl rfl)).2.2
  exact actionMint_of ctx member h scope recipient entry runs callsBack apartM
    (mintCarryUnder ctx member runs callsBack apartM noShell) removes noCollision noShell record
    zeroSpacing start

/-- **The obligations of the mint carry from the walks**: (a) by route Y (`request_of_rule` with
`actionRule_of`), (e) by `mint_posmNext`. -/
theorem mintCarryObligations_routeY (walks : MintCarryWalks) : MintCarryObligations :=
  mintCarryObligations_of_walks walks fun _ _ _ _ _ _ _ ctx _ member _ _ _ hm shell kept start =>
    request_of_rule ctx member (actionRule_of walks ctx member) hm shell kept start

/-- **`MintInvCarried` from the walks.** -/
theorem mintInvCarried_of_walks (walks : MintCarryWalks) : MintInvCarried :=
  mintInvCarried_of_obligations (mintCarryObligations_routeY walks)

/-- **`UnmintedEmptyFrom` from the walks.** -/
theorem unmintedEmptyFrom_of_walks (walks : MintCarryWalks) : UnmintedEmptyFrom :=
  unmintedEmptyFrom_of_carried (mintInvCarried_of_walks walks)

end Blanc.V4.Proof
