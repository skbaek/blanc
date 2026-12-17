# ALMProxy in the deployed-bytecode claim map

## 5.4 ALMProxy

A controller can withdraw liquidity for a position **owned by ALMProxy**.
`Blanc.V4.Headline.v4_withdraws_through_alm_proxy_proved` (`Blanc/Composition/Uniswap/V4/Proof/WithdrawalViaAlmProxy.lean:164`) proves
`Blanc.V4.Headline.v4_withdraws_through_alm_proxy` (`Blanc/Composition/Uniswap/V4/Headline/WithdrawalVia.lean:856`) with `Blanc.V4.Lp.proxyWalkFigure` (`Blanc/Composition/Uniswap/V4/Proof/AlmProxyRequest.lean:14`).
The proxy returns successfully and keeps the withdrawal made through
[PositionManager](uniswap-v4-position-manager.md). A retained inner call
must witness the payment, liquidity decrease, fee reset when liquidity
remains, and cleared subscription flag.

### Which call qualifies?

The next admitted transaction must try a direct, nonstatic, zero-value
call to the proxy at its deployed address and code. The controller role
is read at entry. The calldata is exactly `doCall(address,bytes)` targeting
PositionManager with the encoded withdrawal request. The deadline holds
and the proxy has enough gas and at least six call levels beyond the
payment depth.

Both managers must have fresh readings in the covered history. The
position held at entry must have positive liquidity and the requested
amount must fit. The pool permits no removal callback. The currency and
recipient exclusions apply as in the owner call. PoolManager must be locked
with no active frame, and PositionManager must have no pending request.
For a subscription the PoolManager fresh reading must come no later than
the PositionManager fresh reading.

### How does the result cross the proxy?

`Blanc.V4.Headline.almProxy_forward` (`Blanc/Composition/Uniswap/V4/Proof/WithdrawalViaAlmProxy.lean:37`) establishes that the proxy enters its code and attempts a
direct child call in the same starting world. The child meets the owner-call
request, gas and readiness conditions. This forwarding step does not assume
that the child succeeds.

For each matching inner request the caller must supply protection during
outside calls, the currency and payment conditions, adequate principal for
both minima, and the specified hash and zero-address conditions. For a
subscription these include the code and caller restrictions on the prefix.
The inner withdrawal result then supplies the reply needed for the proxy
to return successfully.

`Blanc.V4.requestOf_length` (`Blanc/Composition/Uniswap/V4/Proof/AlmProxyRequest.lean:22`) gives the length of the **forwarded request**. The
unsubscribed path carries the removal alone. The subscribed path bundles
unsubscribe and removal.

| Subscriber | Request bytes |
|---|---:|
| Absent | 676 |
| Present | 964 |

`Blanc.V4.Lp.almProxyFigure_bound` (`Blanc/Composition/Uniswap/V4/Proof/AlmProxyFrame.lean:44`) accounts for the proxy's work before and after
the call, a cold access and the 63/64 forwarding limit. The figure depends
on the inner withdrawal budget.

## Artifacts

`Blanc.V4.almProxy_bytes` (`Blanc/Composition/Uniswap/V4/Proof/AlmProxyCode.lean:13`) identifies the runtime in the call statement with the
lifted bytes. The certificate records the runtime at the stated address.
It supplies no creation transaction.

| Contract | Address | Runtime bytes | Keccak-256 codehash | Creation transaction | Block |
|---|---|---|---|---|---|
| ALMProxy | 0x1601843c5e9bc251a3272907010afa41fa18347e | 2,373 | 0xb1265d0c701f7f2892e7cf370fadbdc3e48cd4585acf8b89a2f9fe69f38e6331 | not recorded | — |

## Summary matrix

| Result | Scope | Required facts |
|---|---|---|
| Forwarding | Direct child call | Ready controller call, exact target and request, sufficient gas and depth |
| Withdrawal | Kept through proxy return | Forwarding conditions and all four inner request conditions |

## Disclosures and limits

The guarantee ends at proxy return. A later revert in an enclosing frame can
undo the payment. This is specific to the controller's direct call and the
named target. There is no claim about delegated calls, other targets,
administrator behavior, role persistence or transaction inclusion.
No result for Safe holders follows.

## Named premises and definitions

| Name | Declaration | Role |
|---|---|---|
| `almProxy` | `Blanc.V4.Headline.almProxy` (`Blanc/Composition/Uniswap/V4/Headline/WithdrawalVia.lean:594`) | The deployed account to which the call is sent. |
| `almProxyCode` | `Blanc.V4.Headline.almProxyCode` (`Blanc/Composition/Uniswap/V4/Headline/WithdrawalVia.lean:657`) | Runtime required at that address. |
| `AsksAlmProxy` | `Blanc.V4.Headline.AsksAlmProxy` (`Blanc/Composition/Uniswap/V4/Headline/WithdrawalVia.lean:689`) | Exact call form, calldata, deadline, gas, depth and request fit. |
| `HasControllerRole` | `Blanc.V4.Headline.HasControllerRole` (`Blanc/Composition/Uniswap/V4/Headline/WithdrawalVia.lean:672`) | The caller has a nonzero controller byte at entry. |
| `ProxyReadyAt` | `Blanc.V4.Headline.ProxyReadyAt` (`Blanc/Composition/Uniswap/V4/Headline/WithdrawalVia.lean:749`) | The proxy holds the position and the controller and manager conditions hold. |
| `ForEachRequest` | `Blanc.V4.Headline.ForEachRequest` (`Blanc/Composition/Uniswap/V4/Headline/WithdrawalVia.lean:571`) | The conditions apply to every matching attempted inner request. |
| `WithdrawnThrough` | `Blanc.V4.Headline.WithdrawnThrough` (`Blanc/Composition/Uniswap/V4/Headline/WithdrawalVia.lean:586`) | The outer result succeeds and includes the kept withdrawal. |
| `almProxyFigure` | `Blanc.V4.Lp.almProxyFigure` (`Blanc/Composition/Uniswap/V4/Proof/AlmProxyFrame.lean:38`) | Budget for the proxy frame as a function of request length and child gas. |

## Uses of the shared API

The deployed proxy lift `Blanc.Lift.AlmProxy.lift` (`Blanc/Lift/AlmProxy/Lift.lean:19`) uses
`Blanc.Lift.lift_sound_located_checked` (`Blanc/Lift/Sound.lean:1545`) at program counter zero for an execution
that stops or reverts. The controller-call proof uses the actual child
in the attempted execution, then checks retention at the proxy boundary.
