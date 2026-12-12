import Blanc.Lift.Usdc.Proxy.Cert

/-! # The USDC proxy's post-delegation tail -/

namespace Blanc.V4.Usdc.BalanceQuery

open Jaune Blanc.Lift Blanc.Lift.Usdc.Proxy

/-- The proxy copies all returndata and returns or reverts according to the delegate flag. -/
def proxyTail : SFunc :=
  .next (.plain .returndatasize) (.next (.push [0] (by decide)) (.next (.plain (.dup 0))
    (.next (.plain .returndatacopy) (.next (.plain (.dup 0)) (.next (.push [0] (by decide))
    (.next (.plain (.dup 1)) (.next (.plain .eq) (.next (.push [0x06, 0xa3] (by decide))
    (.branch t_069f_c23 t_06a3_c23)))))))))

end Blanc.V4.Usdc.BalanceQuery
