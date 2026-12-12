import Blanc.Composition.Lift.UniswapV4.PositionManager.HandlerFiling
import Blanc.Lift.SpineStoreWalk

/-! # The position manager's stores before it records a new token -/

namespace Blanc.Lift.UniswapV4.PositionManager.HandlerMint

open Jaune Blanc.Lift Blanc.Chain SubscribeWalk HandlerKit

/-- A balance word of a key hashed by the frame, or the token's owner word. -/
def MintWord (F : Frame.Run.Node) (t : U256) (y : Frame.Run.Node) : Prop :=
  (∃ k : U256, k.toBytes ++ (3 : U256).toBytes ∈ hashed F ∧ SStoreKey y = keccakTwoWords k 3) ∨
    SStoreKey y = keccakTwoWords t 2

/-- From the owner check through the balance update and up to the record store,
there is no child and every intervening store is one of the two mint words. -/
abbrev MintPrefix (F : Frame.Run.Node) (t : U256) := StorePath (MintWord F t)

variable {F g a nd : Frame.Run.Node} {t : U256} {S : Frame.Run.Node → Prop}
  {C : Frame.Run.Node → Spawn → Prop} {ek : Option Frame.Run.Node} {f : SFunc}

theorem MintPrefix.static (path : MintPrefix F t a nd) : StaticPrefix a nd := by
  obtain ⟨p, eq, permitted⟩ := path
  refine ⟨p, eq, fun y hy s spawn => ?_⟩
  rw [(permitted y hy).1] at spawn
  cases spawn

abbrev MintAhead (F a : Frame.Run.Node) (t : U256) (g : Frame.Run.Node)
    (S : Frame.Run.Node → Prop) (C : Frame.Run.Node → Spawn → Prop) :=
  WithStorePath (MintWord F t) a (SAhead F g S C)

/-- Preserve the prefix through a mapping hash and retain its observed preimage. -/
theorem MintAhead.mappingHash {ctx : CallContext} {mem : Memory} {W : World}
    {key base : U256} {rest : List U256}
    (run : SFunc.RunPrefix cert nd (.next (.plain .keccak256) f) ek)
    (hc : nd.start.context = ctx) (hst : nd.start.state.stack = 0 :: 64 :: rest)
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = W)
    (input : (mem.read 0 64).1 = key.toBytes ++ base.toBytes)
    (k : ∀ nx, SFunc.RunPrefix cert nx f ek → nx.start.context = ctx →
      nx.start.state.stack = keccakTwoWords key base :: rest → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = W → key.toBytes ++ base.toBytes ∈ hashed F →
      MintAhead F a t g S C nx ek) : MintAhead F a t g S C nd ek := by
  intro path
  refine SAhead.hashInput run hst hm ?_
  intro seen
  change (mem.read 0 64).1 ∈ _ at seen
  rw [input] at seen
  refine cpsPre_keccak256 (R := MintAhead F a t g S C) run hc hst hm hw ?_ path
  intro nx next cx stack memory world
  change nx.start.state.stack = keccakBytes (mem.read 0 64).1 :: rest at stack
  rw [input] at stack
  exact k nx next cx stack memory world seen

private def decodeMask : List Bool :=
  (List.range cert.prog.length).map fun i => [6, 116, 155, 226, 248, 249].contains i

private theorem decode_checked : entriesAheadQuiet cert.prog decodeMask = true := by decide +kernel

/-- On a return from the pool-key decoder its whole prefix was free of stores and calls. -/
theorem MintPrefix.decode {mid : Frame.Run.Node} (path : MintPrefix F t a nd)
    (hs : SFunc.RunPrefix cert nd t_44d0_c302 ek) (ends : ek = some mid) :
    MintPrefix F t a mid := by
  subst ek
  have loc : (⟨some nd⟩ : SpineOrigin).At nd := by
    intro root eq
    cases Option.some.inj eq
    exact List.suffix_rfl
  apply path.extend (hs.toSpine.returnAt loc nd rfl)
  exact hs.ahead_of_quiet (F := nd) (S := fun x => x ∈ Frame.Run.spine mid.run)
    (C := fun x _ => x ∈ Frame.Run.spine mid.run) decode_checked (by decide +kernel)
    (fun z same => by
      cases Option.some.inj same
      exact fun _ _ hx => ⟨fun _ => hx, fun _ _ => hx⟩) List.suffix_rfl

end Blanc.Lift.UniswapV4.PositionManager.HandlerMint
