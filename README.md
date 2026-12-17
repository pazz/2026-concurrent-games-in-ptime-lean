# Lean companion to the joint paper

This project formalises parts of *Approximating the Values of Concurrent Stochastic Games in Polynomial Time* by Ali Asadi, Krishnendu Chatterjee, Rasmus Ibsen-Jensen and Patrick Totzke. It is published at <https://github.com/pazz/2026-concurrent-games-in-ptime-lean>. Appendix D gives the correspondence between the paper and the declarations, omitting the common `PriceGames.` prefix.

## Verification

Run the following from this directory with Lean 4.19.0. The manifest pins mathlib v4.19.0.

```sh
lake exe cache get
lake build PriceGames
lake env lean checks/Paper.lean
lake env lean --run checks/FromAxioms.lean
```

The first command downloads the mathlib cache and can be skipped if it is already present.

[`checks/Paper.lean`](checks/Paper.lean) checks each theorem listed in Appendix D. It rejects any axiom beyond `propext`, `Classical.choice` and `Quot.sound`. It follows constants in the types and proof terms back to their defining modules and checks the files under `PriceGames/` as well. Every one of the 144 proof modules contributes to at least one of the 158 listed results.

[`checks/FromAxioms.lean`](checks/FromAxioms.lean) separately replays **all safe project declarations** and their dependencies in a fresh kernel environment with trust level zero. It checks the types of the three permitted axioms and rejects unsafe dependencies, proof holes and compiler shortcuts.

## The main theorem

Both the outer search over states and the inner search over columns use the two-guess recursion `Live` from Appendix B. The term `Rises.Unit.answer` uses integer queries and returns a natural number. At precision `a`, multiplying it by `2^(-(a+3))` gives the clipped and rounded answer. The search can use any first column and any fixed linear orders on the finite index sets.

| Statement | Lean result | Source |
| --- | --- | --- |
| Discounted value with stopping probability `2^(-M)` | `Rises.Unit.discounted` | [UnitReach.lean](PriceGames/ArbitraryActions/UnitReach.lean) |
| Limit-average value | `Rises.Unit.meanPayoff` | [UnitMean.lean](PriceGames/ArbitraryActions/UnitMean.lean) |
| Reachability value | `Rises.Unit.reachability` | [UnitReach.lean](PriceGames/ArbitraryActions/UnitReach.lean) |
| Bounds on the exponent and the precision | `Rises.exponent_width`, `Rises.precision_le` | [Parameters.lean](PriceGames/ArbitraryActions/Parameters.lean) |

The discounted error is at most `2^(-(a+1))`. The other two estimates allow another `2^(-(a+1))` for replacing the limiting objective by the discounted one. In [Mean.lean](PriceGames/MeanPayoff/Value/Mean.lean), `Mean.uniform` gives both players strategies for the limiting objective and all sufficiently long finite horizons. The identification with the discount limit and determinacy then follow for the games in the paper. Reachability uses [Hitting.lean](PriceGames/Main/Hitting.lean).

[Shapley.lean](PriceGames/Main/Discounting/Shapley.lean) defines the expected discounted payoff as a convergent series of stage expectations. Adding the discounted continuation value at time `n` gives a lower or upper bound under the corresponding stationary strategy against every history-dependent opponent. The continuation term vanishes. `Shapley.identification` identifies both strategic values with the fixed point and `RationalInput.discounted_value` applies this to the binary output.

## Polynomial bit time for Theorem 1.1

Start with [BitCost/Theorem.lean](PriceGames/BitCost/Theorem.lean). For each of the three tasks, `RationalInput.timed` takes a bit string and returns an optional bit string together with its charge. The theorems `discounted`, `meanPayoff` and `reachability` in this namespace prove `Solves`, combining the total charge, an output that decodes successfully, its length and the error at every state. The bound `RationalInput.polynomial` also covers malformed strings.

**Encoding.** The task is fixed externally. The header gives the three positive dimensions minus one, the precision `a` in unary and the stopping exponent `M` in binary. Give `M = 0` for the two tasks that compute their own exponent. Each action pair at each state has a reward and a transition vector, with a binary numerator and denominator per entry. For reachability supply the original transitions and the target indicator as the reward for every action pair. The solver reads this indicator at the first pair and makes targets absorbing. The result contains one numerator per state on the common scale `2^(-(a+3))`, using at most `n(2a+9)` bits in all.

| What to check | Where to look |
| --- | --- |
| Binary decoding, validation, product widths and comparison to ordinary input size | [Encoding.lean](PriceGames/BitCost/Encoding.lean) |
| Signed powers of two, short tests, bids and medians | [Words.lean](PriceGames/BitCost/Words.lean) |
| Market and unit-margin systems and the rescaling decision procedure | [Linear.lean](PriceGames/BitCost/Linear.lean) |
| LP and counter size conditions, request costs and plans | [Resources.lean](PriceGames/BitCost/Resources.lean) |
| Grouped experts and two-guess search, including even-sized votes | [Grouped.lean](PriceGames/BitCost/Grouped.lean) |
| Execution and charging along an adaptive branch | [Execution.lean](PriceGames/BitCost/Execution.lean) |
| Nested search using the measured matrix height, equality to `Rises.Unit.answer` and cost | [Joint.lean](PriceGames/BitCost/Joint.lean) |

**Cost model.** A plan issues scan, counting and LP requests. Its meter adds a charge per frame and sums the bills for the requests actually made. This includes every member of each batch. `RationalInput.jobs` verifies both the work bound and the size conditions on every job for any accepted input. The LP checks include the iterates of the rescaling algorithm. The counter checks include the matrices used to process runs of repeated digits. `Joint.timed_eq` identifies the computed numerators before conversion to real numbers. Both searches duplicate the first entry to break an even median tie, with no extra query.

For input length `L`, write `Z = 2^24 (L+2)`, `W = Z^25600 + 2`, and let `u` be `L+2` plus the plan meter. The sequential allowance for the solver is `(u W^9 + 1)^2 (W^2 + 1)^3`, accounting for scans of stored data and cubic arithmetic on bounded words. Including the input and output allowances, `RationalInput.time_bound` gives at most `2^34 Z^784000`, hence **O(L^784000)**. This is a loose upper bound for the specified cost model. The precision parameter is the number of accuracy bits.

## Standalone sparse search

[SparseSearch.lean](PriceGames/BitCost/SparseSearch.lean) gives a game-independent version of Theorem 2.5. The oracle receives one vector of signed words per probe and returns a Boolean per coordinate. `SparseSearch.sparse_search` accepts any implementation agreeing with the sign function on legal words. `SparseSearch.arbitrary` specialises the statement to every integer sign function. Decoding defines the meaning of a word for the specification. The procedure uses `Num.word` to send sparse lists.

For dimension `n`, exponent ceiling `J` and term budget `K`, let `s = n + K + width J` and `Z = 2^24 (s+2)`. The theorem bounds the number of probes, counting repetitions, by `Z^13000`, each vector capacity by `Z^400` and total sequential work by `2^33 Z^784000`. This includes communicating the sparse queries, reading the replies and copying the output. The oracle's internal computation is excluded. The same answer satisfies every consistent sparse hypothesis simultaneously.

## Infinite plays

[Paths.lean](PriceGames/Foundations/Paths.lean) constructs the probability measure `Plays.paths p i` from any history-dependent policy on the finite game, including the policy induced by each pair of strategies. Coordinate `t` records both actions and the next state, starting at `t = 0`. The initial state is `i`. By `Plays.cylinder`, every real function of the first `n` moves has the same expectation as under the finite law `Play.law p i n`.

`Plays.HasExpectation` proves measurability, integrability and equality to the path integral. In [PayoffIntegrals.lean](PriceGames/Main/PayoffIntegrals.lean), `Plays.discounted` integrates the discounted series and `Plays.mean` integrates the liminf of the averages along each play. For the latter, first extend the horizon of the minimum over a fixed tail, then advance the start of that tail. `Plays.hitting` gives the probability of ever visiting a target, including at time zero.

[LabelIntegrals.lean](PriceGames/BitCost/LabelIntegrals.lean) establishes the same interpretation for ranked games and for the original labels on states and transitions. The two window maxima converge separately. Their difference gives the path payoff in the iterated limit. `Plays.parity` identifies the probability that the least recurring priority is even. The signed versions integrate liminf and limsup in the original units. Since all these equalities hold for each strategy pair, they also preserve the players' guarantees.

## Proof map

| Part of the paper | Development |
| --- | --- |
| Sections 1 and 2 | [Foundations](PriceGames/Foundations) defines mixed actions, matrix values, finite histories and discounted games. |
| Section 3 and Appendix B | [Prices](PriceGames/Prices) gives the two-guess recursion. [IntegerSearch.lean](PriceGames/Prices/Recursion/IntegerSearch.lean) checks the integer interface and query sparsity. [AccountSize.lean](PriceGames/Prices/Recursion/AccountSize.lean) bounds scores and rational weights, including in copied accounts. |
| Proposals and counting in Appendix B | [Markets](PriceGames/Markets) proves stability and recovers proposals from small linear programs. [Counting](PriceGames/Counting) counts mask assignments by cell and verifies the formula for skipping long gaps. [Replay.lean](PriceGames/Prices/Recursion/Replay.lean) proves that experts in one layout and cell have equal scores at each prefix, including in child calls. Only the comparisons from earlier probes are needed. |
| Sections 4 and 5 | [GapRounding](PriceGames/Main/GapRounding) and [RobustRises.lean](PriceGames/ArbitraryActions/RobustRises.lean) construct strict bounds. [ProductTest.lean](PriceGames/Main/ProductTest.lean) proves the exact two-by-two sign test. [ArbitraryActions](PriceGames/ArbitraryActions) gives the signed linear program and the column search. |
| Section 6 and Appendix A | [Numerators.lean](PriceGames/Main/Numerators.lean) clears denominators with sparse sums. [Discounting](PriceGames/Main/Discounting) proves the determinant comparison and the discount bound used for the two limiting objectives. |
| Appendix C | [Priority](PriceGames/Priority) proves the payoff identities, the value theorem for priority games, the ordered limits, the quantitative bound for several discounts and the reduction to one discount. |

Source comments follow the current paper numbering. The sparse search theorem is Theorem 2.5, and the priority and Lean appendices are C and D.

Some internal names retain the earlier terminology. Prices are query vectors, demands are targets and the market minimises the weighted objective.

## Priority games

The development proves [Theorem 11 of Karelović and Zielonka](https://www.irif.fr/~zielonka/MyPapers/ConcurrentPriorityGames/ConcurrentPriority.pdf#page=19) for finite concurrent games with rewards in the unit interval. Ranks start at zero. For each `k`, ranks below `k` are active. Every other rank is absorbing and pays its terminal reward. The proof allows both players to use the whole history of states and action pairs.

1. [Windows.lean](PriceGames/Priority/Windows.lean) and [Expectation.lean](PriceGames/Priority/Expectation.lean) define the expected payoff using finite distributions. Write the reward at rank `i` as `(i + rᵢ) - i`. Each of the two labels is nondecreasing in the rank, so the difference of their maxima over a finite window is the reward of its highest rank. For each label, take the expected maximum, send the end of the window to infinity and then its start. Both limits are bounded and monotone. `Priority.realised` proves the pathwise identity and `Priority.limits` gives the corresponding limits of finite expectations.
2. [Strategy.lean](PriceGames/Priority/Strategy.lean) constructs continuation guarantees by induction on the number of active ranks. At a new rank, choose a continuation just below the nearest fixed point. If it exceeds the reward, the one-step inequality has positive slack. Each return can spend part of this slack, so a natural number bounds the visits at which the promise can exceed the reward before a higher rank occurs. Complementing the rewards gives the construction for Min.
3. [Value.lean](PriceGames/Priority/Value.lean) selects mixed actions that maintain the promised amounts in expectation. A counter argument gives arbitrarily late visits at which the promise is at most the path payoff. `Priority.compare` turns these two properties into an expectation bound via finite windows. The two strategy guarantees imply `Priority.Stopping.identification` for every `k` and `Priority.Stopping.determined` for the full game.
4. [Discount.lean](PriceGames/Priority/Discount.lean) supplies the quantitative approximation to the nearest fixed point recursion. `Priority.Stopping.approximate_value` combines it with determinacy to bound the error of the dyadic answer on the doubled game by `2^(-a)` against the actual priority value.

## Transition labels

[Transfer.lean](PriceGames/Priority/Transfer.lean) treats each transition as a tuple of source, two actions and successor. Supply the edge ranking (breaking ties arbitrarily) and rewards in [0,1] as in Appendix C.1. The parity, liminf and limsup identities of [Path.lean](PriceGames/Priority/Path.lean) apply to the resulting sequence of ranks.

* `extend` deletes the inserted steps before consulting an original strategy. `restrictTo` inserts the prescribed moves before consulting an expanded strategy. With these moves fixed, `law_insert` gives the distribution of entire histories at time `2t` from the original distribution at time `t`. The two payoff identities follow from the corresponding finite windows. `realised` identifies their pathwise limit and `limits` checks convergence of the expectations for every original profile.
* Lean permits both players to observe actions even when they cannot affect the successor. Simply deleting arbitrary actions could lose information. `Priority.Stopping.forced` proves that each player can fix a move at those states and still secure the bound against every opponent, because the continuation certificates depend only on states.
* `Priority.Transfer.values` equates the lower and upper values in the two games. `Priority.Transfer.common` preserves the common denominator, and `Priority.Transfer.approximate_value` gives the dyadic error bound directly for the transition-labelled input.

## Polynomial bit time for priority games

[PriorityTime.lean](PriceGames/BitCost/PriorityTime.lean) gives two algorithms in `Priority.Binary`. Theorems `state_value` and `transition_value` combine the cost, decoding and length of the output, and additive error at most `2^(-a)` at every original state. Both algorithms request one extra bit from the discounted solver and use the common scale `2^(-(a+4))`. The reply has at most `n(2a+11)` bits for `n` original states. The cost is **O(L^784000)** in the same model as for Theorem 1.1. Here `L` is the original input length, before adding any states.

* **State rankings.** `states` takes the ordinary rational table with the states in increasing rank order and the state reward repeated for each action pair. Supply the requested precision in unary and use zero for the unused exponent field.
* **Transition rankings.** `transitions` takes the original table and two extra tables of the same dimensions. The first extra table gives the rational edge rewards. The numerator slots of the second give ranks from zero to the number of edges minus one, with ties already broken. Unused fields can be set to zero over one. [EdgeInput.lean](PriceGames/BitCost/EdgeInput.lean) proves that every ordering can be encoded this way, bounds the overhead and checks the constructed table against `Priority.Transfer.expanded`. The original states retain their input numbering below the new edge states.

[Priority.lean](PriceGames/BitCost/Priority.lean) constructs shifted words for the doubled game. For a transition numerator `c`, a uniform stopping exponent `M` and a state exponent `d`, use the difference of two shifts of `c` by `M` and `M-d`. The absorbing jump uses a single shift of the original denominator. The larger denominator `N * 2^M` appears only in the correctness proof. `Priority.Costed.schedule_size` bounds the widths of all exponents, and `Priority.Costed.jobs` checks the work and size conditions for the same adaptive search as above.

`Priority.Binary.Solver.polynomial` covers all strings. Value accuracy assumes an encoding of a game satisfying the respective representation predicate. The priority interface checks that the bit string decodes and re-encodes, and assumes valid probability tables, payoffs and ranks for correctness.

## Sorting raw priorities and labels

[Unranked.lean](PriceGames/BitCost/Unranked.lean) supplies `Priority.Unranked.states` and `Priority.Unranked.transitions`. Both accept the ordinary game table followed by **one table of unsorted fields** of the same dimensions. The caller selects the objective and the type of labelling. Set the unused exponent to zero and give the requested precision in unary. For a state use slot `(i,0,0,none)`. For a transition use `(i,a,b,some j)`. Pad unused fields with `(0,1)`.

| Objective | Binary field | Increasing rank order | Reward |
| --- | --- | --- | --- |
| Least recurring priority even | Two naturals `(u,v)` representing the integer `u-v` | Decreasing priority | One for even, zero for odd |
| Liminf | `(u,v)` representing `u/v` with `0 ≤ u ≤ v` and `v > 0` | Decreasing label | The label |
| Limsup | Same rational format | Increasing label | The label |

[Sorting.lean](PriceGames/BitCost/Sorting.lean) compares signed products and breaks ties by input position. Each rank counts the items preceding it. The proof constructs the inverse lookup and proves that the ranks form a permutation, including for equal labels given as different fractions. `Unranked.state_paths` and `Unranked.edge_paths` identify the payoff on every play. For states the solver reindexes the source and destination of every transition and returns estimates in the original order. For edges it supplies the computed ranks to the existing expansion.

[SortingCost.lean](PriceGames/BitCost/SortingCost.lean) charges each ordered pair for scans, comparisons, counting and copying. `Sorting.billed_eq` identifies the resulting counts with the ranks and `Sorting.bit_time` bounds this charge by `2048 (L+2)^5` for an input of `L` bits. The sorter therefore costs **O(L^5)** in the sequential model. `Unranked.polynomial` includes this charge and retains **O(L^784000)** for the full solve in the original unranked length. `Unranked.state_value` and `Unranked.transition_value` combine this bound with the output guarantee for valid game tables and fields.

[StateNames.lean](PriceGames/BitCost/StateNames.lean) transports both players’ strategies along the state permutation, keeping both observed actions at each step. `Priority.Rename.law_eq` identifies the full finite-history laws. `Rename.realised` and `Rename.signed_realised` give the path payoffs on the original histories. Theorems `Rename.state_value` and `Rename.signed_value` give the binary guarantees directly for the original state game.

## Signed rational liminf and limsup

[Rescale.lean](PriceGames/BitCost/Rescale.lean) uses the same two tables. Give a label `p/d` with `d > 0` as `(2*|p| + sign, d)`, where `sign` is one for negative numerators and zero otherwise. For example, encode `-3/2` as `(7,2)`. All label denominators must be positive, including padding. The ordinary game table keeps its existing encoding.

For a packet of `L` bits the interval from `-2^L` to `2^L` contains every label. Map `c` to `(c + 2^L)/2^(L+1)` and request `a+L+1` bits from the unranked solver. [SignedValues.lean](PriceGames/BitCost/SignedValues.lean) proves the original path payoffs for both kinds of labels, commutes the inverse map with both limits of finite-tree expectations and transfers both players' guarantees. The argument includes constant labels.

[RationalLabels.lean](PriceGames/BitCost/RationalLabels.lean) defines `Priority.Signed.states` and `Priority.Signed.transitions`. Use `.low` for liminf and `.high` for limsup. Each returned natural `u` represents `(u - 2^(L+a+4)) * 2^(-(a+4))` in offset binary. The theorems `Signed.state_value` and `Signed.transition_value` prove error at most `2^(-a)` from the common lower and upper value at every original state.

In the sequential model `Signed.preparation` bounds the reduction by **O(L^5)**. The new packet has **O(L^2)** bits by `Signed.expansion`. Applying the unranked bound to that packet gives **O(L^1568000)** for the full algorithm by `Signed.polynomial`. The time bound covers all strings. Accuracy requires a valid game and positive label denominators.

## Scope

The charge for primitive operations and the allowances for validation, arithmetic, memory access and output are part of the model. The Lean development leaves their implementation on a bit machine, including the compiler and runtime, outside the formal proof.
