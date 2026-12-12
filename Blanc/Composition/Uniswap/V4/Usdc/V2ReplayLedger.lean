import Blanc.Lift.LocatedWordStore
import Blanc.Lift.SpineArguments
import Blanc.Composition.Uniswap.V4.Usdc.V1SupplyLedger
import Blanc.Composition.Uniswap.V4.Usdc.V2AuthorizationFrame
import Blanc.Composition.Uniswap.V4.Usdc.PackedTransfer
import Blanc.Composition.Uniswap.V4.Usdc.V2TransferBody

/-! # Ledger effects of the two internal writes in a signed payment

Every implementation marks a nonce in the nested replay mapping and
uses its ordinary transfer helper. The two helper proofs take arbitrary
input words, with stack depth recovered from each successful run. -/

namespace Blanc.V4.Usdc.Authorization

open Jaune Blanc.Chain Blanc.Lift Blanc.V4.Headline V1Walk
open Blanc.Lift.Usdc.ImplV2 (t_4e5e_c85)

def Separated (F : Frame.Run.Node) : Prop :=
  ∀ a : Address, UsdcFrameApart F [(mapPre (addrWord a) 9, 0)]

variable {c : Cert} {v : UsdcVersion} {F x y : Frame.Run.Node}

private theorem marker {w post : World} {owner nonce : U256} {value : Nat}
    (inner : (mapPre owner.toBytes 16, 0) ∈ usdcFrameRefs F)
    (outer : (mapPre nonce.toBytes (hashSlot (mapPre owner.toBytes 16) 0), 0) ∈ usdcFrameRefs F)
    (written : WordStore usdc (hashSlot (mapPre nonce.toBytes
      (hashSlot (mapPre owner.toBytes 16) 0)) 0) value w post)
    (apart : Separated F) (prior : Ledger v w) : Ledger v post := by
  refine ledgerOfOther written (Ne.symm ((apart usdc).2 _ (List.mem_append_left _ outer) 11 (by decide))) ?_ prior
  intro b eq
  have pre := congrArg Prod.fst ((apart b).1 _ (List.mem_append_right _ List.mem_cons_self)
    _ (List.mem_append_left _ outer) eq)
  have nine := Blanc.V4.Proof.mapPre_base_eq (addrWord_length b)
    (U256.length_toBytes nonce) (by decide : 9 < 2 ^ 256) (Nat.mod_lt _ (by decide)) pre
  exact (apart b).2 _ (List.mem_append_left _ inner) 9 (by decide) nine.symm

/-- The observed nested nonce write, independent of the invariant being carried. -/
def Marked (F : Frame.Run.Node) (w post : World) : Prop :=
  ∃ owner nonce : U256, ∃ value : Nat,
    (mapPre owner.toBytes 16, 0) ∈ usdcFrameRefs F ∧
    (mapPre nonce.toBytes (hashSlot (mapPre owner.toBytes 16) 0), 0) ∈ usdcFrameRefs F ∧
    LocatedWordStore F usdc (hashSlot (mapPre nonce.toBytes
      (hashSlot (mapPre owner.toBytes 16) 0)) 0) value w post

theorem Marked.ledger {w post : World} (written : Marked F w post)
    (apart : Separated F) (prior : Ledger v w) : Ledger v post := by
  obtain ⟨_, _, _, inner, outer, effect⟩ := written
  exact marker inner outer effect.toWordStore apart prior

theorem replayMarkStack {nonce signer : U256} {rest : List U256}
    (hs : SFunc.RunSpine c x t_4e5e_c85 (some y))
    (hc : x.start.context = F.start.context) (asUsdc : F.start.context.recipient = usdc)
    (hst : x.start.state.stack = nonce :: signer :: rest)
    (loc : (⟨some F⟩ : SpineOrigin).At x) :
    y.start.state.stack = rest.tail ∧ Marked F x.start.state.world y.start.state.world := by
  let Q := fun r : Frame.Run.Node => r.start.state.stack = rest.tail ∧
    Marked F x.start.state.world r.start.state.world
  suffices h : LocatedReturn F Q x (some y) from h loc y rfl
  have hm : x.start.state.memory.ByteEq x.start.state.memory := fun _ => rfl
  have hw : x.start.state.world = x.start.state.world := rfl
  unfold t_4e5e_c85 at hs
  step_to_hash
  change Memory.ByteEq _ ((x.start.state.memory.write 0 (signer &&& encodedMask).toBytes).write 32
    (16 : U256).toBytes) at hm
  let owner := signer &&& encodedMask
  let inner := mapPre owner.toBytes 16
  refine LocatedReturn.hashPair hs hc hst hm hw
    (show _ = inner from readMapping _ owner 16) ?_
  intro nx hs hc hst hm hw ownerSeen
  step_to_hash
  let m := (x.start.state.memory.write 0 owner.toBytes).write 32 (16 : U256).toBytes
  let outer := mapPre nonce.toBytes (hashSlot inner 0)
  have key : ((m.write 0 nonce.toBytes).write 32 inner.keccak.toBytes |>.read 0 64).1 = outer := by
    unfold outer mapPre wordOf
    rw [hashSlot_zero, keccakN, toU256_toNat]
    exact readMapping _ _ _
  refine LocatedReturn.hashPair hs hc hst hm hw key ?_
  intro nx hs hc hst hm hw slotSeen
  step_spine_all
  refine LocatedReturn.storeAt hs hc hst hm hw (hashSlot_zero outer).symm ?_
  intro nx post hs hc hst hm hw written site
  rw [asUsdc] at written site
  step_spine_all
  refine LocatedReturn.logThree hs hc hst hm hw ?_
  intro nx hs hc hst hm hw
  step_spine_all
  intro _ last same
  cases Option.some.inj same
  unfold Q
  refine ⟨hs.ret_tail.1.trans (congrArg List.tail hst), ?_⟩
  rw [hs.ret_tail.2, hw]
  exact ⟨owner, nonce, _,
    (frameHashSeen (beq_iff_eq.mpr asUsdc) ownerSeen),
    (frameHashSeen (beq_iff_eq.mpr asUsdc) slotSeen), ⟨written, _, site⟩⟩

theorem replayMark (hs : SFunc.RunSpine c x t_4e5e_c85 (some y))
    (hc : x.start.context = F.start.context) (asUsdc : F.start.context.recipient = usdc)
    (loc : (⟨some F⟩ : SpineOrigin).At x) :
    Marked F x.start.state.world y.start.state.world := by
  have entry := hs
  unfold t_4e5e_c85 at entry
  obtain ⟨_, _, _, stack⟩ := entry.two_inputs
  exact (replayMarkStack hs hc asUsdc stack loc).2

theorem replay (hs : SFunc.RunSpine c x t_4e5e_c85 (some y))
    (hc : x.start.context = F.start.context) (asUsdc : F.start.context.recipient = usdc)
    (loc : (⟨some F⟩ : SpineOrigin).At x)
    (apart : Separated F) (prior : Ledger v x.start.state.world) : Ledger v y.start.state.world :=
  (replayMark hs hc asUsdc loc).ledger apart prior

def Pays (c : Cert) (v : UsdcVersion) (i : Nat) : Prop :=
  ∀ {F x y : Frame.Run.Node} {f : SFunc}, c.prog[i]? = some f →
    SFunc.RunSpine c x f (some y) → x.start.context = F.start.context →
    F.start.context.recipient = usdc → (⟨some F⟩ : SpineOrigin).At x →
    Separated F → Ledger v x.start.state.world → Ledger v y.start.state.world

private theorem raw {i : Nat} (t : RawTransfer.Tags)
    (token : usdcTokenOf v = usdcRawToken) (found : c.prog[i]? = some (RawTransfer.body t))
    (arith : Arithmetic c t.addIdx t.subIdx)
    (noSource : t.failSource.alwaysHalts = true) (noTarget : t.failTarget.alwaysHalts = true)
    (noBalance : t.failBalance.alwaysHalts = true) : Pays c v i := by
  intro F x y f got hs hc asUsdc loc apart prior
  cases Option.some.inj (got.symm.trans found)
  obtain ⟨_, _, _, _, stack⟩ := hs.three_inputs
  have effect := (RawTransfer.runWords t arith noSource noTarget noBalance hs hc asUsdc
    stack rfl loc y rfl).2
  unfold Ledger at prior ⊢
  rw [token] at prior ⊢
  exact effect.preserves apart prior

theorem v2Pays : Pays Blanc.Lift.Usdc.ImplV2.cert .v2 74 :=
  raw RawTransfer.v2 rfl rfl v2Arithmetic (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem v21Pays : Pays Blanc.Lift.Usdc.ImplV2_1.cert .v21 73 :=
  raw RawTransfer.v21 rfl rfl v21Arithmetic (by decide +kernel) (by decide +kernel) (by decide +kernel)

open Blanc.Lift.Usdc.Impl in
theorem v22Pays : Pays cert .v22 93 := by
  intro F x y f got hs hc asUsdc loc apart prior
  have entry : cert.prog[93]? = some t_3f98_c93 := rfl
  cases Option.some.inj (got.symm.trans entry)
  obtain ⟨_, _, _, _, stack⟩ := hs.three_inputs
  exact (Packed.transferWords entry hs hc asUsdc stack rfl loc).2.ledger apart prior

end Blanc.V4.Usdc.Authorization
