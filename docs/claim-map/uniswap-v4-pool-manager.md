# PoolManager

## Uses of the shared API

- [SolvencyLocalWithin](../../Blanc/Uniswap/V4/Proof/SolvencyLocalWithin.lean)
  proves `within_of_local_spine` for a persistent-state observation on a
  finishing local frame. Bound each edge's fall by its allotted charge.
  The sum of the spine's charges suffices for the call view, and the last
  observation agrees with the committed exit.
