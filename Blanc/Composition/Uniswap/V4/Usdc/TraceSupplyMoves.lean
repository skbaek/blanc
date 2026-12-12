import Blanc.Composition.Uniswap.V4.Usdc.PackedBurn
import Blanc.Composition.Uniswap.V4.Usdc.PackedFlagFrame
import Blanc.Composition.Uniswap.V4.Usdc.TraceTransferMoves

/-! # Individual writes of the USDC V2.2 supply and blacklist handlers

Only a burn by the manager can lower its balance. A mint credits a balance
and a blacklist update changes the high bit alone. These handlers leave
every manager allowance unchanged at every write.
-/

namespace Blanc.V4.Usdc.Trace

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.Lift Blanc.Lift.BinaryDispatch
open Blanc.V4.Headline

variable {hist : History} {run : List Item} {r a : Address}
    {F x : Frame.Run.Node} {before after w : World} {slot value : Nat} {fork : Fork}

private theorem sparedWord (site : StoreSite F slot value before after x)
    (written : WordStore usdc slot value before after)
    (balance : v1BalanceSlot manager ≠ slot)
    (allowance : ∀ s, hashSlot (usdcAllowancePre manager s) 0 ≠ slot) : Moving F x :=
  Movement.site (Movement.neutral
    (congrArg (· % 2 ^ 255) (written.other _ (Nat.mod_lt _ (by decide)) balance)).ge
    (fun s => (written.other _ (Nat.mod_lt _ (by decide)) (allowance s)).le)) site

variable (apart : UsdcSlotsApart hist run r) (t : Tracks hist run F)
include apart

private theorem supplyWord_moves (site : StoreSite F 11 value before after x)
    (written : WordStore usdc 11 value before after) : Moving F x :=
  sparedWord site written (balance_clear apart (.inr (.inl rfl)) (by decide))
    (fun _ => allowance_plain apart (by decide))

include t

private theorem mintBalance_moves (site : StoreSite F (v1BalanceSlot a) value before after x)
    (written : Packed.Store F a value before after)
    (increase : usdcToken.balance before a ≤ value) : Moving F x := by
  refine Movement.site (Movement.neutral ?_ fun s =>
    (balance_keeps_approval apart t written s).le) site
  by_cases eq : manager = a
  · subst a
    rwa [written.balance]
  exact (balance_keeps_manager apart t written eq).ge

theorem mint_moves (frame : UsdcFrame mainnetCodes .v22 fork F)
    (selector : word F.start.context.calldata = 0x40c10f19)
    (exit : exitWorld? F.exit = some w) : SpineSStoreP F (Moving F) := by
  obtain ⟨_, mid, post, _, supply, balance, ⟨seen, _, quota⟩, added⟩ :=
    Packed.mintResult frame rfl selector exit
  obtain ⟨ss, supplySite⟩ := supply.site
  obtain ⟨bs, balanceSite⟩ := balance.site
  obtain ⟨qs, quotaSite⟩ := quota.site
  let a := BoolFrame.account F
  let caller := F.start.context.caller
  have supplyApart : v1BalanceSlot a ≠ 11 :=
    balance_clear apart (t.balance balance.seen) (by decide)
  have quotaInput := t.seen (mapPre_length caller 13) seen
  have quotaApart : ∀ {b : Address}, watch hist run r b →
      v1BalanceSlot b ≠ hashSlot (mapPre (addrWord caller) 13) 0 :=
    base_ne_balance apart quotaInput (addrWord_length caller) (by decide) (by decide)
  have quotaPlain : hashSlot (mapPre (addrWord caller) 13) 0 ≠ 11 :=
    outside (spender := manager) apart (List.mem_append_left _ quotaInput) (by decide)
  have cover : ((Frame.Run.spine F.run).filter isSStore).Perm [ss, bs, qs] := by
    refine spine_sstores_perm ?_ ?_ (Packed.mintStoreCount frame selector)
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil, or_false,
        supplySite.ne_of_key_ne balanceSite supplyApart.symm,
        supplySite.ne_of_key_ne quotaSite quotaPlain.symm,
        balanceSite.ne_of_key_ne quotaSite (quotaApart (t.balance balance.seen)),
        not_false_eq_true, and_self]
    · intro n mem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl
      · exact ⟨supplySite.mem, supplySite.store⟩
      · exact ⟨balanceSite.mem, balanceSite.store⟩
      · exact ⟨quotaSite.mem, quotaSite.store⟩
  intro n mem st
  have kind := cover.mem_iff.mp (List.mem_filter.mpr ⟨mem, isSStore_iff.mpr st⟩)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at kind
  rcases kind with rfl | rfl | rfl
  · exact supplyWord_moves apart supplySite supply.toWordStore
  · have same : usdcToken.balance mid a = usdcToken.balance F.start.state.world a :=
      congrArg (· % 2 ^ 255) (supply.other _ (Nat.mod_lt _ (by decide)) supplyApart)
    apply mintBalance_moves apart t balanceSite balance
    rw [same, added supplyApart.symm]
    exact Nat.le_add_right _ _
  · exact sparedWord quotaSite quota.toWordStore (quotaApart (.inr (.inl rfl)))
      (fun _ => allowance_smallMapping apart t (addrWord_length caller) (by decide) seen)

theorem burn_moves (frame : UsdcFrame mainnetCodes .v22 fork F)
    (selector : word F.start.context.calldata = 0x42966c68)
    (exit : exitWorld? F.exit = some w) : SpineSStoreP F (Moving F) := by
  obtain ⟨_, _, _, supply, balance, _, _⟩ := Packed.burnResult frame rfl selector exit
  obtain ⟨ss, supplySite⟩ := supply.site
  obtain ⟨bs, balanceSite⟩ := balance.site
  have clear : v1BalanceSlot F.start.context.caller ≠ 11 :=
    balance_clear apart (t.balance balance.seen) (by decide)
  have cover : ((Frame.Run.spine F.run).filter isSStore).Perm [ss, bs] := by
    refine spine_sstores_perm ?_ ?_ (Packed.burnStoreCount frame selector)
    · simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, List.nodup_nil,
        supplySite.ne_of_key_ne balanceSite clear.symm, not_false_eq_true, and_self]
    · intro n mem
      rcases List.mem_cons.mp mem with rfl | last
      · exact ⟨supplySite.mem, supplySite.store⟩
      · cases List.mem_singleton.mp last
        exact ⟨balanceSite.mem, balanceSite.store⟩
  intro n mem st
  have kind := cover.mem_iff.mp (List.mem_filter.mpr ⟨mem, isSStore_iff.mpr st⟩)
  rcases List.mem_cons.mp kind with rfl | last
  · exact supplyWord_moves apart supplySite supply.toWordStore
  cases List.mem_singleton.mp last
  refine Movement.site ⟨fun fall => ?_, fun s grow =>
    (Nat.not_lt_of_ge (balance_keeps_approval apart t balance s).le grow).elim⟩ balanceSite
  by_cases eq : manager = F.start.context.caller
  · refine ⟨?_, .inl eq.symm⟩
    rw [selector]
    exact List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self)
  exact (Nat.not_lt_of_ge (balance_keeps_manager apart t balance eq).ge fall).elim

private theorem flag_moves (effect : Packed.Flag F a before after)
    (bound : (Frame.Run.spine F.run).countP isSStore ≤ 1) : SpineSStoreP F (Moving F) := by
  obtain ⟨seen, _, written, low⟩ := effect
  obtain ⟨x, site⟩ := written.site
  have cover : ((Frame.Run.spine F.run).filter isSStore).Perm [x] := by
    refine spine_sstores_perm (List.nodup_singleton _) ?_ bound
    intro n mem
    cases List.mem_singleton.mp mem
    exact ⟨site.mem, site.store⟩
  intro n mem st
  have single := cover.mem_iff.mp (List.mem_filter.mpr ⟨mem, isSStore_iff.mpr st⟩)
  cases List.mem_singleton.mp single
  refine Movement.site (Movement.neutral ?_ ?_) site
  · by_cases eq : manager = a
    · subst a
      exact ((congrArg (· % 2 ^ 255) written.writes).trans low).ge
    have distinct := balance_ne apart (.inr (.inl rfl)) (t.balance seen) eq
    exact (congrArg (· % 2 ^ 255) (written.other _ (Nat.mod_lt _ (by decide)) distinct)).ge
  · intro s
    exact (written.other _ (Nat.mod_lt _ (by decide))
      (allowance_smallMapping (spender := s) apart t (addrWord_length a) (by decide) seen)).le

theorem blacklist_moves (frame : UsdcFrame mainnetCodes .v22 fork F)
    (selector : word F.start.context.calldata = 0xf9f92be4)
    (exit : exitWorld? F.exit = some w) : SpineSStoreP F (Moving F) :=
  flag_moves apart t (Packed.Blacklist.blacklistResult frame rfl selector exit).2.1
    (Packed.flagStoreCount frame (.inl selector))

theorem unblacklist_moves (frame : UsdcFrame mainnetCodes .v22 fork F)
    (selector : word F.start.context.calldata = 0x1a895266)
    (exit : exitWorld? F.exit = some w) : SpineSStoreP F (Moving F) :=
  flag_moves apart t (Packed.Blacklist.unBlacklistResult frame rfl selector exit).2.1
    (Packed.flagStoreCount frame (.inr selector))

end Blanc.V4.Usdc.Trace
