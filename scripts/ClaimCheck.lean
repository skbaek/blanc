import Blanc.Composition.Uniswap.V4.Headline.Conduct
import Blanc.Composition.Uniswap.V4.Proof.AsAskedOwnersClosed
import Blanc.Composition.Uniswap.V4.Proof.ConductGivesKept
import Blanc.Composition.Uniswap.V4.Proof.ConductGivesKeptInside
import Blanc.Composition.Uniswap.V4.Proof.ConductGivesKeptThroughout
import Blanc.Composition.Uniswap.V4.Proof.ConductGivesUndisturbed
import Blanc.Uniswap.V4.Proof.FeesAccrueUndisturbedClosed
import Blanc.Uniswap.V4.Proof.FeesOwedProof
import Blanc.Composition.Uniswap.V4.Proof.IntegrityHeadline
import Blanc.Uniswap.V4.Proof.SolvencyByRulesCallProof
import Blanc.Uniswap.V4.Proof.SolvencyEtherProof
import Blanc.Uniswap.V4.Proof.SolvencyTokenProof
import Blanc.Composition.Uniswap.V4.Proof.WithdrawalByKey
import Blanc.Composition.Uniswap.V4.Proof.WithdrawalCallSubscribed
import Blanc.Composition.Uniswap.V4.Proof.WithdrawalPaysHeadline
import Blanc.Composition.Uniswap.V4.Proof.WithdrawalViaAlmProxy
import Blanc.Composition.Uniswap.V4.Usdc.Behaves

/-!
# Uniswap v4 statements at the deployed code and gas figures

Each example fixes the type before naming the proof. The closure audit
hashes the definitions reached by that type, including the terms supplied
for the gas figure and the three USDC code arguments.
-/

namespace Blanc.V4.Headline

open Blanc.V4

example : usdc_behaves Blanc.Lift.Usdc.Proxy.code Blanc.Lift.Usdc.Impl.code
    Blanc.Lift.Usdc.Lib.code := usdc_behaves_proved
example : usdc_sends_keep_usable Blanc.Lift.Usdc.Proxy.code Blanc.Lift.Usdc.Impl.code
    Blanc.Lift.Usdc.Lib.code := usdc_sends_keep_usable_proved
example : v4_adds_as_asked_headline := Blanc.V4.Proof.v4_adds_as_asked_owners_closed
example : v4_conduct_gives_kept := v4_conduct_gives_kept_proved
example : v4_conduct_gives_kept_inside := v4_conduct_gives_kept_inside_proved
example : v4_conduct_gives_kept_throughout := v4_conduct_gives_kept_throughout_proved
example : v4_conduct_gives_undisturbed := v4_conduct_gives_undisturbed_proved
example : v4_fees_accrue_undisturbed := v4_fees_accrue_undisturbed_native
example : v4_fees_owed_headline := v4_fees_owed_headline_native
example : v4_kept_gives_left_alone := v4_kept_gives_left_alone_proved
example : v4_position_kept_headline := v4_position_kept
example : v4_position_kept_throughout := v4_position_kept_throughout_proved
example : v4_removes_as_asked_headline := Blanc.V4.Proof.v4_removes_as_asked_closed
example : v4_solvent_by_rules_headline := v4_solvent_by_rules_headline_native
example : v4_solvent_ether_headline := v4_solvent_ether_headline_native
example : v4_solvent_given_honesty := v4_solvent_given_honesty_native
example : v4_withdrawal_pays_headline Lp.walkFigure := v4_withdrawal_pays
example : v4_withdraws_in_call_headline Lp.walkFigure := v4_withdraws_in_call
example : v4_withdraws_through_alm_proxy Lp.proxyWalkFigure := v4_withdraws_through_alm_proxy_proved

example : v4_withdrawal_by_key_headline Lp.walkFigure := v4_withdrawal_by_key

end Blanc.V4.Headline
