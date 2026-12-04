# Checked discovery of reusable pure bridge lemmas

This research producer is opt-in and remains off main until it demonstrates a
substantial system-level benefit. It composes existing pure equation laws; it
does not add proof rules or automatically register a new semantic producer.

`producers.bridge_lemmas` accepts one frozen obligation with `params`, `conditions`
and a `goal` containing `from` and `to`. Include its exact `definition_context`
when it refers to source definitions or nominal declarations. These fields come
from the pure entries and shared context of `ink emit-contract-obligations`.

The producer extracts smaller differing observations under common operators,
searches intermediate expressions with existing database laws, and proposes
ordinary transitivity/congruence/use certificates. Open local binders do not
become universal assumptions. Parameter names are canonicalised to make identical
general statements reusable across differently named source functions.

Candidates are independently replayed with `ink knowledge-check CORE VIEW` before
publication. U32/U64 generalisation generates new conjectures and searches for
their own proofs; there is no cross-width proof cast. The original obligation is
then retried through the admitted intermediate lemmas, with the actual outcome
recorded in `discovery.json`. No failed or timed-out attempt establishes truth.

```sh
python3 -m producers.bridge_lemmas --compiler /path/to/ink \
  --core module.core.json --obligation obligation.json --knowledge selected-store \
  --width U32 --width U64 --output build/bridges
```

Output includes a minimal `knowledge` store, `view.json` with the checked bridge
closure, `retry.json` for the original obligation, and `discovery.json`. A consumer
must replay the closure in its own source module. The companion planner prototype
accepts `--support-view build/bridges/view.json`; this is freshly checked in the
consuming module and grants no exemption from final selection checking.

The default search uses three rewrite steps, 128 candidate expansions, a
one-second cooperative search window per subgoal and at most two million
estimated serialized search bytes. Acquisition is bounded to 1,024 laws through
64 typed queries. The default shared candidate-check limit is 32, with 30 seconds
per checker call. Search is incomplete. This is not general invariant synthesis,
state/action proof discovery, a proof of imported-language correspondence, or a
certified performance model.

## Evidence and merge decision

The companion planner's `tests/inner_advice_bridge_integration.py` uses the real
checker to discover two smaller intermediate lemmas, retry the larger original
obligation, reuse both in a different module at U32/U64, compare execution results
and reject a false lemma after canonical rehashing. This establishes functional
reuse, not broad optimisation improvement.

The fixed nine-program held-out planning run used a selected 42-law catalogue
plus installed automatic producers. Adding these two lemmas did not result in
any held-out selection using them, and did not establish a total planning-time
gain. The implementation therefore remains a research branch. The complete
methodology, samples, controlled success and negative result are retained in the
companion planner's `docs/evidence/inner-search-2026-12-04` and
`docs/inner-search-advice.md`.

Both matching development packages are needed: the producer shares the planner's
binder-aware matching and typed retrieval helpers. Its useful first extension
would be a broader family of intermediate statements that recur in real stalled
proofs, evaluated on new held-out programs rather than tuning on this run.
