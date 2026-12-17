import PriceGames

/-! Check the results indexed by Appendix D, including their assumptions and
the project modules used by their proof terms. Run from the Lean root with
`lake env lean checks/Paper.lean`. -/
namespace PaperAudit
open Lean

/-- Follow genuine kernel dependencies, including proof bodies. A file
imported just through another import does not count as contributing. -/
private partial def walk (env : Environment) (n : Name) : StateT NameSet IO Unit := do
  if (← get).contains n then return
  let some k := env.getModuleIdxFor? n | return
  unless (`PriceGames).isPrefixOf env.header.moduleNames[k]! do return
  let some c := env.find? n | throw (IO.userError s!"Missing declaration {n}")
  modify (·.insert n)
  for d in c.getUsedConstantsAsSet do walk env d
  if let .inductInfo v := c then
    for d in v.all do walk env d

/-- Also catch files that have been left in the source tree without an import. -/
private partial def checkTree (dir : System.FilePath) (mod : Name) (used : NameSet) :
    IO Nat := do
  let mut files := 0
  for entry in ← dir.readDir do
    if ← entry.path.isDir then
      files := files + (← checkTree entry.path (mod.str entry.fileName) used)
    else if entry.path.extension == some "lean" then
      let name := mod.str (entry.fileName.dropRight 5)
      unless used.contains name do
        throw (IO.userError s!"Unused proof file {entry.path}")
      files := files + 1
  return files

private def roots : List Name := [
  -- Lemma 2.1, Proposition A.1, with the limit-average identification
  `PriceGames.Patience.rate,
  `PriceGames.Patience.small_discounts,
  `PriceGames.Mean.identification,
  `PriceGames.Mean.determined,
  `PriceGames.Rises.exponent_width,
  `PriceGames.Rises.precision_le,
  -- Theorem 2.5, first over reals and then on exactly the integer interface
  `PriceGames.Live.extremal,
  `PriceGames.Live.solves,
  `PriceGames.Live.IntegerSearch.extremal,
  `PriceGames.Live.IntegerSearch.restrict,
  -- Lemma B.3, Lemma B.5, Lemma B.6
  `PriceGames.Live.probes,
  `PriceGames.Live.pair_charge,
  `PriceGames.Live.amortize,
  `PriceGames.Live.failure,
  `PriceGames.Live.liveBudget,
  -- Appendix B, score and weight sizes
  `PriceGames.Live.Accounts.scores,
  `PriceGames.Live.Accounts.weight,
  -- Appendix B, comparisons needed for scoring at a prefix
  `PriceGames.Live.Replay.records_length,
  `PriceGames.Live.Replay.cell_replay,
  -- Lemma B.8, Lemma B.10, Lemma B.11, Lemma B.12
  `PriceGames.Bids.vertex_bound,
  `PriceGames.Live.IntegerSearch.support,
  `PriceGames.Live.IntegerSearch.terms_eq,
  `PriceGames.Market.exchange,
  `PriceGames.Market.price_stability,
  `PriceGames.Market.boxed_error,
  `PriceGames.Local.half_integral,
  `PriceGames.Local.optimum_price,
  `PriceGames.Local.via_small,
  `PriceGames.Scale.bisect_ok,
  `PriceGames.Scale.recover_from_LPs,
  -- Lemma B.13, Lemma B.14, Lemma B.15
  `PriceGames.Binary.card_code,
  `PriceGames.Gap.bin_ok,
  `PriceGames.Gap.count_masks,
  `PriceGames.Cells.table_sum,
  `PriceGames.Gap.cell_count,
  `PriceGames.Gap.weighted,
  `PriceGames.Gap.nilpotent,
  `PriceGames.Gap.jump_ok,
  -- Lemma 4.2, Lemma 4.1
  `PriceGames.Rises.Curve.robustPair,
  `PriceGames.Rises.Grid.robustLower,
  -- Section 5, exact two-by-two test and general column search
  `PriceGames.Rises.Minor.integer_sign,
  `PriceGames.Sign.Threshold.rounded_entry,
  `PriceGames.Sign.Threshold.UnitMargin.test_spec,
  `PriceGames.Rises.Unit.column_eq,
  -- Equation (11), Lemma 4.1 and Theorem 2.5 combined
  `PriceGames.Rises.Unit.scaled,
  `PriceGames.Rises.Unit.query_eq,
  `PriceGames.Rises.Unit.sandwich,
  -- Theorem 1.1, including the dyadic output and its numerator bound
  `PriceGames.Rises.Unit.answer_le,
  `PriceGames.Rises.Unit.discounted,
  `PriceGames.Rises.Unit.meanPayoff,
  `PriceGames.Rises.Unit.reachability,
  -- Appendix C.1, identities on individual infinite plays
  `PriceGames.Priority.Path.parity,
  `PriceGames.Priority.Path.liminf_eq,
  `PriceGames.Priority.Path.limsup_eq,
  `PriceGames.Priority.Path.even,
  `PriceGames.Priority.Path.transition,
  `PriceGames.Priority.Transfer.law_insert,
  `PriceGames.Priority.Transfer.realised,
  `PriceGames.Priority.Transfer.limits,
  `PriceGames.Priority.Transfer.restrict_payoff,
  `PriceGames.Priority.Transfer.extend_payoff,
  `PriceGames.Priority.Stopping.forced,
  `PriceGames.Priority.Transfer.guarantees,
  `PriceGames.Priority.Transfer.values,
  `PriceGames.Priority.Transfer.common,
  `PriceGames.Priority.Transfer.approximate_value,
  -- Theorem 11 of Karelović and Zielonka, and the estimate for the game value
  `PriceGames.Priority.decomposition,
  `PriceGames.Priority.limits,
  `PriceGames.Priority.realised,
  `PriceGames.Priority.Stopping.guarantees,
  `PriceGames.Priority.Stopping.identification,
  `PriceGames.Priority.Stopping.determined,
  `PriceGames.Priority.Stopping.approximate_value,
  -- Lemma C.1
  `PriceGames.Nearest.sol_tendsto,
  `PriceGames.Ordered.step,
  `PriceGames.Ordered.W_zero,
  `PriceGames.Ordered.W_last,
  `PriceGames.Priority.Stopping.W_zero_eq,
  -- Proposition C.2, individual steps and the combined result
  `PriceGames.Priority.Bounded.same,
  `PriceGames.Priority.Basis.propagate,
  `PriceGames.Priority.diameter,
  `PriceGames.Priority.through_limits,
  `PriceGames.Priority.schedule,
  `PriceGames.Priority.exponent_width,
  `PriceGames.Priority.schedule_width,
  `PriceGames.Priority.Stopping.several,
  -- Appendix C.4
  `PriceGames.Priority.Stopping.equation,
  `PriceGames.Priority.Stopping.unique,
  `PriceGames.Priority.Stopping.solve,
  `PriceGames.Priority.Stopping.sparse_data,
  `PriceGames.Priority.Stopping.scaled,
  `PriceGames.Priority.Stopping.approximate,
  `PriceGames.Joint.timed_eq,
  `PriceGames.RationalInput.accepts_game,
  `PriceGames.RationalInput.linear_length,
  `PriceGames.RationalInput.products,
  `PriceGames.RationalInput.power_width,
  `PriceGames.RationalInput.jobs,
  `PriceGames.RationalInput.polynomial,
  `PriceGames.RationalInput.discounted,
  `PriceGames.RationalInput.meanPayoff,
  `PriceGames.RationalInput.reachability,
  `PriceGames.Priority.Costed.represents,
  `PriceGames.Priority.Costed.schedule_size,
  `PriceGames.Priority.Costed.jobs,
  `PriceGames.Priority.Costed.correct,
  `PriceGames.Priority.EdgeInput.pack,
  `PriceGames.Priority.EdgeInput.ranks_size,
  `PriceGames.Priority.EdgeInput.linear_length,
  `PriceGames.Priority.EdgeInput.den_width,
  `PriceGames.Priority.EdgeInput.encoded,
  `PriceGames.Priority.Binary.Solver.polynomial,
  `PriceGames.Priority.Binary.state_value,
  `PriceGames.Priority.Binary.transition_value,
  `PriceGames.Priority.Sorting.bijective,
  `PriceGames.Priority.Sorting.sorted,
  `PriceGames.Priority.Sorting.stable,
  `PriceGames.Priority.Sorting.product_size,
  `PriceGames.Priority.Sorting.billed_eq,
  `PriceGames.Priority.Sorting.bit_time,
  `PriceGames.Priority.Unranked.state_paths,
  `PriceGames.Priority.Unranked.edge_paths,
  `PriceGames.Priority.Unranked.state_value,
  `PriceGames.Priority.Unranked.transition_value,
  `PriceGames.Priority.Unranked.linear_length,
  `PriceGames.Priority.Unranked.polynomial,
  `PriceGames.Priority.Signed.exact_word,
  `PriceGames.Priority.Signed.expansion,
  `PriceGames.Priority.Signed.state_realised,
  `PriceGames.Priority.Signed.edge_realised,
  `PriceGames.Priority.Signed.state_value,
  `PriceGames.Priority.Signed.transition_value,
  `PriceGames.Priority.Signed.preparation,
  `PriceGames.Priority.Signed.polynomial,
  `PriceGames.Shapley.converges,
  `PriceGames.Shapley.stationary,
  `PriceGames.Shapley.identification,
  `PriceGames.RationalInput.discounted_value,
  `PriceGames.Priority.Rename.law_eq,
  `PriceGames.Priority.Rename.payoff_eq,
  `PriceGames.Priority.Rename.values,
  `PriceGames.Priority.Rename.state_value,
  `PriceGames.Priority.Rename.signed_realised,
  `PriceGames.Priority.Rename.signed_value,
  `PriceGames.SparseSearch.records,
  `PriceGames.SparseSearch.billed,
  `PriceGames.SparseSearch.sparse_search,
  `PriceGames.SparseSearch.arbitrary,
  `PriceGames.Plays.cylinder,
  `PriceGames.Plays.discounted,
  `PriceGames.Plays.mean,
  `PriceGames.Plays.hitting,
  `PriceGames.Plays.ranked,
  `PriceGames.Plays.state,
  `PriceGames.Plays.edge,
  `PriceGames.Plays.parity,
  `PriceGames.Plays.signed_state,
  `PriceGames.Plays.signed_edge]

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  for r in roots do
    unless (env.find? r).any (·.isTheorem) do throwError "Unknown theorem {r}"
    let axioms ← collectAxioms r
    for a in axioms do
      unless [`propext,`Classical.choice,`Quot.sound].contains a do
        throwError "{r} depends on unexpected axiom {a}"
    logInfo m!"{r} uses {axioms.toList}"
  let (_,seen) ← (roots.forM (walk env)).run {}
  let mut touched : NameSet := {}
  for n in seen do
    let some k := env.getModuleIdxFor? n | throwError "Missing module for {n}"
    touched := touched.insert env.header.moduleNames[k]!
  for m in env.header.moduleNames do
    if (`PriceGames).isPrefixOf m && m != `PriceGames && !touched.contains m then
      throwError "Unused proof module {m}"
  let count ← checkTree "PriceGames" `PriceGames touched
  unless count == touched.size do
    throwError "Found {count} proof files for {touched.size} modules"
  logInfo m!"PASS  All {touched.size} proof modules contribute to the {roots.length} checked results."

end PaperAudit

#check @PriceGames.Mean.uniform
#check @PriceGames.Mean.identification
#check @PriceGames.Rises.Unit.answer
#check @PriceGames.Rises.Unit.discounted
#check @PriceGames.Rises.Unit.meanPayoff
#check @PriceGames.Rises.Unit.reachability
#check @PriceGames.Rises.exponent_width
#check @PriceGames.Priority.Stopping.equation
#check @PriceGames.Priority.Stopping.solve
#check @PriceGames.Ordered.step
#check @PriceGames.Ordered.W_last
#check @PriceGames.Priority.Stopping.approximate
#check @PriceGames.Priority.limits
#check @PriceGames.Priority.realised
#check @PriceGames.Priority.Stopping.guarantees
#check @PriceGames.Priority.Stopping.identification
#check @PriceGames.Priority.Stopping.determined
#check @PriceGames.Priority.Stopping.approximate_value
#check @PriceGames.Priority.Transfer.law_insert
#check @PriceGames.Priority.Transfer.realised
#check @PriceGames.Priority.Transfer.limits
#check @PriceGames.Priority.Transfer.restrict_payoff
#check @PriceGames.Priority.Transfer.extend_payoff
#check @PriceGames.Priority.Stopping.forced
#check @PriceGames.Priority.Transfer.guarantees
#check @PriceGames.Priority.Transfer.values
#check @PriceGames.Priority.Transfer.common
#check @PriceGames.Priority.Transfer.approximate_value

#check @PriceGames.RationalInput.Solves
#check @PriceGames.Joint.timed_eq
#check @PriceGames.RationalInput.accepts_game
#check @PriceGames.RationalInput.linear_length
#check @PriceGames.RationalInput.products
#check @PriceGames.RationalInput.power_width
#check @PriceGames.RationalInput.jobs
#check @PriceGames.RationalInput.polynomial
#check @PriceGames.RationalInput.discounted
#check @PriceGames.RationalInput.meanPayoff
#check @PriceGames.RationalInput.reachability

#check @PriceGames.Priority.Binary.Solver.Solves
#check @PriceGames.Priority.Costed.represents
#check @PriceGames.Priority.Costed.schedule_size
#check @PriceGames.Priority.Costed.jobs
#check @PriceGames.Priority.Costed.correct
#check @PriceGames.Priority.EdgeInput.pack
#check @PriceGames.Priority.EdgeInput.ranks_size
#check @PriceGames.Priority.EdgeInput.linear_length
#check @PriceGames.Priority.EdgeInput.den_width
#check @PriceGames.Priority.EdgeInput.encoded
#check @PriceGames.Priority.Binary.Solver.polynomial
#check @PriceGames.Priority.Binary.state_value
#check @PriceGames.Priority.Binary.transition_value

#check @PriceGames.Priority.Sorting.Objective.Spec
#check @PriceGames.Priority.Sorting.bijective
#check @PriceGames.Priority.Sorting.sorted
#check @PriceGames.Priority.Sorting.stable
#check @PriceGames.Priority.Sorting.product_size
#check @PriceGames.Priority.Sorting.billed_eq
#check @PriceGames.Priority.Sorting.bit_time
#check @PriceGames.Priority.Unranked.state_paths
#check @PriceGames.Priority.Unranked.edge_paths
#check @PriceGames.Priority.Unranked.state_value
#check @PriceGames.Priority.Unranked.transition_value
#check @PriceGames.Priority.Unranked.linear_length
#check @PriceGames.Priority.Unranked.polynomial
#check @PriceGames.Priority.Signed.exact_word
#check @PriceGames.Priority.Signed.expansion
#check @PriceGames.Priority.Signed.state_realised
#check @PriceGames.Priority.Signed.edge_realised
#check @PriceGames.Priority.Signed.state_value
#check @PriceGames.Priority.Signed.transition_value
#check @PriceGames.Priority.Signed.preparation
#check @PriceGames.Priority.Signed.polynomial
#check @PriceGames.Shapley.converges
#check @PriceGames.Shapley.stationary
#check @PriceGames.Shapley.identification
#check @PriceGames.RationalInput.discounted_value
#check @PriceGames.Priority.Rename.law_eq
#check @PriceGames.Priority.Rename.payoff_eq
#check @PriceGames.Priority.Rename.values
#check @PriceGames.Priority.Rename.state_value
#check @PriceGames.Priority.Rename.signed_realised
#check @PriceGames.Priority.Rename.signed_value
#check @PriceGames.SparseSearch.records
#check @PriceGames.SparseSearch.billed
#check @PriceGames.SparseSearch.sparse_search
#check @PriceGames.SparseSearch.arbitrary
#check @PriceGames.Plays.cylinder
#check @PriceGames.Plays.discounted
#check @PriceGames.Plays.mean
#check @PriceGames.Plays.hitting
#check @PriceGames.Plays.ranked
#check @PriceGames.Plays.state
#check @PriceGames.Plays.edge
#check @PriceGames.Plays.parity
#check @PriceGames.Plays.signed_state
#check @PriceGames.Plays.signed_edge
