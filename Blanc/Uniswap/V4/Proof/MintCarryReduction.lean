import Blanc.Uniswap.V4.Proof.MintCarryFiled
import Blanc.Uniswap.V4.Proof.MintPostState

/-!
# The mint's base case from the carried single-token invariant (route (B))

Goal `blanc-uniswap-line-v1`, briefs `v4-mac-mintcarry5-20261212` and `v4-mac-mintcarry6-20261212`.
`unmintedEmptyFrom_of_carried`: `UnmintedEmptyFrom` from `MintInvCarried`, restated for route (B).
The second case of `MintInv` (`FiledOther`) is refuted at the minting request's start: a key filed
for good under `P`'s id prefix there is still filed where the request returns (`filedAs_call`),
where `T`'s record names `P` with `P`'s id bits.

The slot arithmetic keeps the hashed preimage abstract (`hashSlot_zero_succ`): instantiating the
successor-slot rewrite at the unfolded `mapPre (wordOf ...)` preimage made the module's elaboration
peak above 12 GiB (retracted twice); with the preimage abstract it peaks under 2 GiB.
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Headline

/-! ## The filed spacing, read two ways -/

/-- The word after a hashed slot, with the preimage held abstract (rewriting under `keccakN` of a
concrete-length preimage lets the kernel try to evaluate the hash). -/
theorem hashSlot_zero_succ (pre : Bytes) : (hashSlot pre 0 + 1) % 2 ^ 256 = hashSlot pre 1 := by
  unfold hashSlot
  rw [Nat.add_zero, Nat.mod_add_mod]

/-- A tick spacing decoded from zero bits is zero. -/
theorem tickSpacing_ofBits_zero {n : Nat} (h : n = 0) :
    (TickIndex.ofInt (Blanc.CL.wrapI 24 (n : Int))).val = 0 := by
  subst h
  have z : Blanc.CL.InI 24 0 := ⟨by omega, by omega⟩
  show Blanc.CL.wrapI 24 (Blanc.CL.wrapI 24 ((0 : Nat) : Int)) = 0
  rw [Int.natCast_zero, Blanc.CL.wrapI_of_inI (by omega) z, Blanc.CL.wrapI_of_inI (by omega) z]

/-- **The tick spacing the bytecode reads, from the filed key's decoded spacing.** -/
theorem spacingBits_ne_of_filedUnder {w ref : World} {t : U256} {J : Nat}
    (ids : bits (Posm.info ref t) 56 200 = J) (sp : (filedUnder w J).tickSpacing.val ≠ 0) :
    spacingBits w ref t ≠ 0 := by
  intro h0
  apply sp
  rw [← ids]
  have slot : (hashSlot (Posm.poolKeyPre ref t) 0 + 1) % 2 ^ 256 = filedSlot ref t 1 :=
    hashSlot_zero_succ _
  have h1 : bits (sload Posm.addr w ((hashSlot (Posm.poolKeyPre ref t) 0 + 1) % 2 ^ 256)) 184 24 = 0 := by
    rw [slot]
    exact h0
  exact tickSpacing_ofBits_zero h1

/-! ## The reduction -/

/-- **The mint's base case, from the single-token invariant at the request's start** (route (B)).
At the request's start `T` has no owner, and no key other than `P`'s is filed for good under `P`'s
id prefix: such a key would still be filed where the request returns (`filedAs_call`), where `T`'s
record names `P` with `P`'s id bits (the mint's stores, `mintAtCallPosition`, kept to the return). -/
theorem unmintedEmptyFrom_of_carried (carried : MintInvCarried) : UnmintedEmptyFrom := by
  intro hist freshAt posmFreshAt readAt forks placed empty noZero entry pay key lo hi owner ask settles short
    blk member made inside after hm posm request kept nonzero A i c scope frame fin toManager sel keptC
    liqEq named apart record
  have posEq : (Addition.mint key lo hi owner).pos made.start =
      ⟨key, Posm.addr, lo, hi, nextPositionNumber made.start⟩ := rfl
  rw [posEq] at named record ⊢
  have inHist : blk ∈ hist.runs := List.mem_of_mem_drop member
  have low : (⟨0x02, mintParams key lo hi owner ask⟩ : PosmAction).code.toNat ≤ 0x02 := by
    show (0x02 : UInt8).toNat ≤ 0x02; decide
  -- the mint request's own frame, its record facts and its owner facts
  obtain ⟨B, scopeB, frameB, finB, dataB, shortB, k, d, -, selB, -, liqB, -, factsB, -, ownedAll⟩ :=
    mintRequest_frame_owner forks placed RoundCallsRequest.liquidityRoundCalls mintAfterCallQuiet settles
      entry short member hm posm request kept nonzero apart
  -- `T` has no owner where the request starts: the mint's check finds it unowned
  have unowned : Lp.owner made.start (nextPositionNumber made.start) = 0 := by
    by_contra owned
    obtain ⟨pre, y, split, none, -, g, gIn, gFree⟩ :=
      MintAtCallRequest.mintAtCallBase B pay key lo hi owner ask frameB scopeB.facts.frameSized_core
        scopeB.posmCodedStart settles dataB shortB finB d.node d.node_mem _ d.nodeSpawn selB
    rw [(factsB.1 pre y split none).1] at gFree
    exact owned ((ownedAll owned g gIn).symm.trans gFree)
  -- the record's id bits where the request returns are the key's: the mint's stores, kept
  obtain ⟨preN, yN, splitN, noneN, namesC, -, -⟩ := mintAtCallPosition pay key lo hi owner ask frameB
    scopeB.facts.frameSized_core scopeB.posmCodedStart
    (posmApart_of_block inHist B scopeB.listed frameB _ apart.2).left_part settles dataB shortB finB
    d.node d.node_mem _ d.nodeSpawn selB
  rw [(factsB.1 preN yN splitN noneN).1] at namesC
  have names : bits (Posm.info after (nextPositionNumber made.start)) 56 200 = bits key.id 56 200 :=
    (bits_idPrefix_of_div factsB.2.2.2.1.1.1).trans namesC
  -- no other key is filed for good under the key's id prefix where the request starts
  have notOther : ¬ FiledOther ⟨key, Posm.addr, lo, hi, nextPositionNumber made.start⟩ made.start := by
    rintro ⟨sp, ne⟩
    have kept' := filedAs_call forks placed apart member hm posm.1 kept
      (spacingBits_ne_of_filedUnder names sp)
    have same : filedUnder after (bits key.id 56 200) = filedUnder made.start (bits key.id 56 200) := by
      apply filedUnder_eq_of_slots
      intro j lt
      have e := kept' j lt
      unfold filedSlot Posm.poolKeyPre at e
      rwa [names] at e
    have keyAfter : filedUnder after (bits key.id 56 200) = key := by
      have k : filedUnder after (bits (Posm.info after (nextPositionNumber made.start)) 56 200) = key :=
        congrArg Pos.key record
      rwa [names] at k
    exact ne (same.symm.trans keyAfter)
  -- so the invariant makes the position empty there
  have atStart : positionLiquidity made.start ⟨key, Posm.addr, lo, hi, nextPositionNumber made.start⟩ = 0 :=
    liquidity_zero_of_mintInv (carried hist freshAt posmFreshAt readAt forks placed empty noZero after _ apart key lo
      hi record names blk member made inside after hm posm entry _ request kept nonzero) unowned notOther
  -- the position's words, from the request's start to where its liquidity call starts
  have apartM : ManagerApartIn (blockDid blk) ⟨key, Posm.addr, lo, hi, nextPositionNumber made.start⟩ := by
    rw [← record]; exact managerApart_of_block inHist apart.1
  obtain ⟨A', i', c', liq', words⟩ := request_posWords_before forks placed
    RoundCallsRequest.liquidityRoundCalls settles low entry short member hm posm request kept nonzero rfl apartM
  -- the manager's side: the before-hook leaves the position's liquidity
  obtain ⟨A'', scope'', frame'', -, data'', -, i'', c'', facts'', itemIn'', coded'', toManager'', sel'',
    kept'', -, -, liq'', -⟩ := request_spine forks placed RoundCallsRequest.liquidityRoundCalls settles low
      entry short member hm posm request kept nonzero
  have callerC : c''.made.message.context.caller = Posm.addr :=
    action_child_caller frame'' (actionEntry_of data'') c''
  -- the four views of the request's one liquidity call are one call
  have e1 := liqEq.symm.trans liq''
  have e2 := liq'.symm.trans liq''
  have e3 := liqB.symm.trans liq''
  simp only [List.cons.injEq, and_true, CallMade.mk.injEq] at e1 e2 e3
  obtain ⟨hmade, hdid, -⟩ := e1
  obtain ⟨hmade', -, -⟩ := e2
  obtain ⟨hmadeB, hdidB, -⟩ := e3
  have nP : positionNamed c''.made = ⟨key, Posm.addr, lo, hi, nextPositionNumber made.start⟩ := by
    rw [← hmade]; exact named
  have named'' : positionNamed c''.made = Lp.position after (nextPositionNumber made.start) :=
    nP.trans record.symm
  have recRead : RecordKept after (nextPositionNumber made.start) (readsPoolIn d.made (did d.child)) :=
    factsB.2.2.1.1.recordKept factsB.2.2.2.1.1
  have readRec : Lp.position (readsPoolIn c''.made (did c''.child)) (nextPositionNumber made.start) =
      Lp.position after (nextPositionNumber made.start) := by
    rw [← hmadeB, ← hdidB]; exact Lp.position_eq_of_recordKept recRead
  have untouched := request_untouched forks placed member hm posm request kept nonzero c'' scope'' toManager''
    sel'' kept'' callerC liq'' (positionNamed c''.made).key
  obtain ⟨moved, -⟩ := managerRemovalMoves hist freshAt posmFreshAt readAt forks placed blk member A'' i'' c''
    facts'' itemIn'' coded'' toManager'' sel'' kept'' after (nextPositionNumber made.start) _ apart named''
    readRec untouched
  rw [hmade, hdid, ← nP, moved, nP]
  calc positionLiquidity (nodeWorldN c''.node) ⟨key, Posm.addr, lo, hi, nextPositionNumber made.start⟩
      = positionLiquidity c''.made.start ⟨key, Posm.addr, lo, hi, nextPositionNumber made.start⟩ :=
        positionLiquidity_words _ fun k _ => ((callRan_entry_words (n := c''.node) rfl coded'').1 k).symm
    _ = positionLiquidity made.start ⟨key, Posm.addr, lo, hi, nextPositionNumber made.start⟩ := by
        rw [← hmade']
        unfold positionLiquidity
        rw [words 0 (by decide)]
    _ = 0 := atStart


end Blanc.V4.Proof
