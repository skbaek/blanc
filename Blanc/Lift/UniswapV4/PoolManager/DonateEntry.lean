import Blanc.Lift.UniswapV4.PoolManager.ClearDispatchSpine
import Blanc.Lift.UniswapV4.PoolManager.SwapKeyHashed

/-! The certified donation entry reads the calldata amounts and pool key before either hook. -/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift

/-- The checked key image available to donation's two consecutive hashes. -/
structure DonationKeyImage (cd : Bytes) (mem : Memory) : Prop where
  idImage : (mem.read 0xa0 0xa0).1 = (Blanc.V4.calldataKey cd 0).idPre
  hooks : mem.wordAt 0x120 = calldataWord cd 0x84
  free : mem.wordAt 0x40 = Nat.toU256 0x140

private theorem donate_entry_revert {nd : Frame.Run.Node} {O : NodeOb} {H : List Bytes}
    (hs : SFunc.RunSpine cert nd t_0330_c213 none) :
    SpineSegH O (fun _ _ => False) H nd none :=
  cpsH_quiet entriesQuietH_ok (by decide +kernel) hs (fun _ h => nomatch h)

/-- The selected certificate body decodes the exact pool key and amounts, passes both entry
guards and passes the decoded bytes argument to the hash block. -/
theorem donate_entry_decode {nd : Frame.Run.Node} {ctx : CallContext} {sel : U256}
    {O : NodeOb} {H : List Bytes} {mem : Memory}
    (hs : SFunc.RunSpine cert nd t_26fc_c213 none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = [sel]) (hm : nd.start.state.memory.ByteEq mem)
    (hfmp : mem.wordAt 0x40 = Nat.toU256 0xa0)
    (k : ∀ nx M len off, SFunc.RunSpine cert nx t_278e_c213 none → nx.start.context = ctx →
      nx.start.state.stack = [calldataWord ctx.calldata 0xc4, calldataWord ctx.calldata 0xa4,
        len, Nat.toU256 0xa0, off, sel] →
      nx.start.state.memory.ByteEq M → DonationKeyImage ctx.calldata M →
      SpineSegH O (fun _ _ => False) H nx none) :
    SpineSegH O (fun _ _ => False) H nd none := by
  dsimp only [t_26fc_c213] at hs
  step_h_all
  apply cpsH_branch hs hc hst hm
  · intro nx _ hs hc hst hm
    dsimp only [t_2702_c213] at hs
    step_h_all
    apply cpsH_branch hs hc hst hm
    · intro nx _ hs hc hst hm
      dsimp only [t_272d_c213] at hs
      step_h_all
      refine cpsH_callNext entriesQuietH_ok (by decide +kernel) hs hc hst hm
        (fun nx g mid hg hs hc hst hm => by
          rw [show cert.prog[133]? = some t_2e81_c133 from rfl] at hg
          obtain ⟨rfl⟩ := Option.some.inj hg
          exact (c133_spec (P := fun _ => True) hs hc hst hm (by rw [hfmp]; decide)).2 _ rfl)
        fun nx mid _ _ _ _ _ _ hctx hq hs => ?_
      obtain ⟨hst, hm, _, _, ha, hb, hd, he, hf⟩ := hq
      rw [hfmp] at hst hm
      obtain ⟨hw0, hw1, hw2, hw3, hw4, hfree⟩ := c133_words hm
      let M := mid.start.state.memory
      have himage : DonationKeyImage ctx.calldata M := by
        refine ⟨?_, hw4, hfree⟩
        rw [Memory.read_five_words_eq _ 0xa0 hw0 hw1 hw2 hw3 hw4]
        exact idPre_of_words ha hb hd he hf
      have hc := hctx
      have hm : mid.start.state.memory.ByteEq M := Memory.byteEq_refl _
      dsimp only [t_2735_c213] at hs
      step_h_all
      apply cpsH_branch hs hc hst hm
      · intro nx _ hs hc hst hm
        dsimp only [t_274f_c213] at hs
        step_h_all
        norm_stack hst
        refine cpsH_callNext entriesQuietH_ok (by decide +kernel) hs hc hst hm
          (fun nx g mid hg hs hc hst hm => by
            rw [show cert.prog[134]? = some t_2f4d_c134 from rfl] at hg
            obtain ⟨rfl⟩ := Option.some.inj hg
            exact (c134_spec (P := fun _ => True) hs hc hst hm).2 _ rfl)
          fun nx mid _ _ _ _ _ _ hctx hq hs => ?_
        obtain ⟨hst, hm, _⟩ := hq
        have hc := hctx
        dsimp only [t_275c_c213] at hs
        step_h_all
        norm_stack hst
        apply cpsH_branch hs hc hst hm
        · intro nx _ hs hc hst hm
          dsimp only [t_2787_c213] at hs
          step_h_all
          refine cpsH_callNext (Qk := fun _ mid => mid.start.state.memory.ByteEq M)
            entriesQuietH_ok (by decide +kernel) hs hc hst hm
            (fun nx g mid hg hs _ _ hm => ?_) (fun nx mid e he _ _ _ hstk hc hm hs => ?_)
          · exact (mem_byteEq_of_noMemWriteOnRetEntry (by decide +kernel) hg hs).trans hm
          have he' : cert.entries[135]? = some ⟨0x350f, [.ret], 0⟩ := rfl
          rw [he'] at he
          obtain ⟨rfl⟩ := Option.some.inj he
          obtain ⟨ws, hws, hst⟩ := hstk
          have hnil : ws = [] := List.length_eq_zero_iff.mp hws
          rw [hnil] at hst
          exact k mid M _ _ hs hc hst hm himage
        · intro nx _ hs _ _ _
          exact cpsH_quiet entriesQuietH_ok (by decide +kernel) hs (fun _ h => nomatch h)
      · intro nx _ hs _ _ _
        exact donate_entry_revert hs
    · intro nx _ hs _ _ _
      exact donate_entry_revert hs
  · intro nx _ hs _ _ _
    exact donate_entry_revert hs

/-- Donation hashes its decoded key and the key's pool base before any hook call. -/
theorem donate_entry_hashes {nd : Frame.Run.Node} {ctx : CallContext} {sel len off : U256}
    {O : NodeOb} {H : List Bytes} {M : Memory}
    (hs : SFunc.RunSpine cert nd t_278e_c213 none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = [calldataWord ctx.calldata 0xc4, calldataWord ctx.calldata 0xa4,
      len, Nat.toU256 0xa0, off, sel]) (hm : nd.start.state.memory.ByteEq M)
    (him : DonationKeyImage ctx.calldata M)
    (k : ∀ nx M', SFunc.RunSpine cert nx t_27a9_c213 none → nx.start.context = ctx →
      nx.start.state.stack = [Nat.toU256 0xa0, off, calldataWord ctx.calldata 0xc4,
        calldataWord ctx.calldata 0xa4, len, liftBase (Blanc.V4.calldataKey ctx.calldata 0),
        keccakBytes (Blanc.V4.calldataKey ctx.calldata 0).idPre, sel] →
      nx.start.state.memory.ByteEq M' → DonationKeyImage ctx.calldata M' →
      SpineSegH O (fun _ _ => False)
        (H ++ [(Blanc.V4.calldataKey ctx.calldata 0).idPre] ++
          [Blanc.V4.poolPre (Blanc.V4.calldataKey ctx.calldata 0)]) nx none) :
    SpineSegH O (fun _ _ => False) H nd none := by
  let key := Blanc.V4.calldataKey ctx.calldata 0
  let id := keccakBytes key.idPre
  let M' := (M.write 0 id.toBytes).write 32 (Bytes.toU256 [6]).toBytes
  have hpre : (M'.read 0 64).1 = Blanc.V4.poolPre key := by
    have h0 : M'.wordAt 0 = id := by
      unfold M'
      rw [Memory.wordAt_write_disjoint _ 0 32 _ (Or.inr (by omega)), Memory.wordAt_write_self]
    have h32 : M'.wordAt 32 = Bytes.toU256 [6] := Memory.wordAt_write_self _ _ _
    rw [Memory.read_two_words_eq _ 0 h0 h32]
    unfold Blanc.V4.poolPre Blanc.Chain.mapPre
    change id.toBytes ++ _ = Blanc.Chain.wordOf id.toNat ++ _
    rw [wordOf_toNat]
    rfl
  have hbase : keccakBytes (Blanc.V4.poolPre key) = liftBase key := by
    unfold liftBase poolSlot poolId keccakTwoWords
    rw [encode160_ofV4]
    rw [← hpre]
    exact congrArg keccakBytes (Memory.read_two_words_eq _ 0
      (by unfold M'; rw [Memory.wordAt_write_disjoint _ 0 32 _ (Or.inr (by omega)),
        Memory.wordAt_write_self]) (Memory.wordAt_write_self _ _ _))
  have keepWord (j : Nat) (hj : 64 ≤ j) : M'.wordAt j = M.wordAt j := by
    unfold M'
    have h0 : 0 + id.toBytes.length ≤ j := by rw [U256.length_toBytes]; omega
    have h32 : 32 + (Bytes.toU256 [6]).toBytes.length ≤ j := by rw [U256.length_toBytes]; omega
    rw [Memory.wordAt_write_disjoint _ j 32 _ (.inl h32),
      Memory.wordAt_write_disjoint _ j 0 _ (.inl h0)]
  have him' : DonationKeyImage ctx.calldata M' := by
    refine ⟨?_, (keepWord 0x120 (by decide)).trans him.hooks, (keepWord 0x40 (by decide)).trans him.free⟩
    unfold M'
    rw [Memory.read_eq_of_agreeOn
      (Memory.AgreeOn.trans (Memory.agreeOn_write_of_lt _ _ _ 32 _ (by rw [U256.length_toBytes]; omega))
        (Memory.agreeOn_write_of_lt _ _ _ 0 _ (by rw [U256.length_toBytes]; omega)))]
    exact him.idImage
  dsimp only [t_278e_c213] at hs
  step_h_all
  norm_stack hst
  simp only [show (Nat.toU256 0xa0).toNat = 0xa0 by decide,
    show (Bytes.toU256 [0xa0]).toNat = 0xa0 by decide, him.idImage,
    show (Bytes.toU256 []).toNat = 0 by decide, show (Bytes.toU256 [0x20]).toNat = 32 by decide,
    show (Bytes.toU256 [0x40]).toNat = 64 by decide] at hst hm ⊢
  dsimp only [M', id, key] at hpre
  rw [hpre] at hst ⊢
  rw [hbase] at hst
  refine cpsH_callNext (Qk := fun _ mid => mid.start.state.memory.ByteEq M')
    entriesQuietH_ok (by decide +kernel) hs hc hst hm
    (fun nx g mid hg hs _ _ hm => (mem_byteEq_of_noMemWriteOnRetEntry (by decide +kernel) hg hs).trans hm)
    (fun nx mid e he _ _ _ hstk hc hm hs => ?_)
  have he' : cert.entries[136]? = some ⟨0x3576, [.unk, .ret], 0⟩ := rfl
  rw [he'] at he
  obtain ⟨rfl⟩ := Option.some.inj he
  obtain ⟨ws, hws, hst⟩ := hstk
  have hnil : ws = [] := List.length_eq_zero_iff.mp hws
  rw [hnil] at hst
  exact k mid M' hs hc hst hm him'

/-- The frozen donation selector selects the checked dispatcher entry at 0x26fc. -/
theorem selDonate_eq : Blanc.V4.selDonate = 0x234266d7 := by
  decide +kernel

/-- Every call and finishing node of the selected donation has already hashed both pool preimages. -/
theorem donate_frame_hashedBefore {r : Frame.Running} {ex : Frame.Exit}
    (hcode : r.context.code = code) (hpc : r.pc = 0) (hstops : Stops ex)
    (hst0 : r.state.stack = [])
    (hsel : Blanc.Chain.calldataSelector r.context.calldata = Blanc.V4.selDonate)
    (t : Frame.Run r (.exit (.ok ex))) {pre : Bytes}
    (hp : pre = (Blanc.V4.calldataKey r.context.calldata 0).idPre ∨
      pre = Blanc.V4.poolPre (Blanc.V4.calldataKey r.context.calldata 0)) :
    SpineHist (NodeOb.hashedBefore pre) [] ⟨r, .ok ex, t⟩ := by
  obtain ⟨f, hf, hsp⟩ := lift_sound_spine cert_check (cert_law _) hcode hpc hstops t
  rw [show cert.prog[0]? = some t_0000_c0 from rfl] at hf
  obtain ⟨rfl⟩ := Option.some.inj hf
  have hs := calldataWord_shr_of_selector (hsel.trans selDonate_eq) (by decide)
  have hsel' : Nat.toU256 0x234266d7 = Bytes.toU256 [0x23, 0x42, 0x66, 0xd7] := by decide
  rw [hsel'] at hs
  refine (manager_dispatch_spine (index := 213) (fuel := 31) hs (by decide) (by decide +kernel)
    hsp rfl hst0 (Memory.byteEq_refl _) ?_).spineHist
  intro nd g hg hsp hc hst hm
  rw [show cert.prog[213]? = some t_26fc_c213 from rfl] at hg
  obtain ⟨rfl⟩ := Option.some.inj hg
  have hfp : (((r.state.memory).write 0x40 (Bytes.toU256 [0xa0]).toBytes).wordAt 0x40) =
      Nat.toU256 0xa0 := by rw [Memory.wordAt_write_self]; decide
  refine donate_entry_decode hsp hc hst hm hfp fun nd M len off hs hc hst hm hi => ?_
  refine donate_entry_hashes hs hc hst hm hi fun _ _ _ _ _ _ _ => ?_
  apply SpineSegH.hashedBefore_of_mem
  rcases hp with rfl | rfl
  · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _))
  · exact List.mem_append_right _ (List.mem_singleton_self _)

/-- The manager's actual donation segment has listed the calldata pool's base preimage by its
call or finish. -/
theorem managerFrame_donatePool_hashed {F m : Frame.Run.Node} (hF : Blanc.V4.Proof.ManagerFrame F)
    (hfin : Frame.rawFinished F.exit = true)
    (hsel : Blanc.Chain.calldataSelector F.start.context.calldata = Blanc.V4.selDonate)
    (hm : m ∈ Frame.Run.spine F.run) (hcf : (Blanc.Chain.IsCallNode m || Blanc.Chain.IsFinishNode m) = true) :
    Blanc.V4.poolPre (Blanc.V4.Proof.frameKey F) ∈ Blanc.V4.Proof.segPreN F m := by
  rcases F with ⟨r, out, t⟩
  rcases out with _ | ⟨o, s⟩ | _ | _ <;> simp only [Frame.rawFinished, Bool.false_eq_true] at hfin
  have hh := donate_frame_hashedBefore (hF.code.trans code_eq_managerCode.symm) hF.entered.pc
    (show Stops (.finished o s) from trivial) hF.entered.stack hsel t (.inr rfl)
  obtain ⟨j, hj, hp⟩ := hh.hashed_before_callOrFinish hm hcf
  have hjl : j < (Frame.Run.spine t).length := (List.getElem?_eq_some_iff.mp hj).1
  have hlen := Blanc.Chain.spine_drop_length t hj
  unfold Blanc.V4.Proof.segPreN Blanc.V4.Proof.segNodes
  change _ ∈ ((Frame.Run.spine t).take ((Frame.Run.spine t).length -
    (Frame.Run.spine m.run).length + 1)).filterMap _
  rw [hlen, show (Frame.Run.spine t).length - ((Frame.Run.spine t).length - j) + 1 = j + 1 by omega,
    List.take_add_one, List.filterMap_append]
  exact List.mem_append_left _ hp

end Blanc.Lift.UniswapV4.PoolManager
