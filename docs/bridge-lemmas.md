# Checked discovery of reusable bridge lemmas

This opt-in external producer improves contract proof coverage using ordinary
induction, Boolean cases and reusable equation laws. It adds no trusted proof
rule. Contract authoring runs it only after the existing tactics stall:

```sh
python3 -m producers.contract_proofs module.ink build/contracts \
  --compiler /path/to/ink --bridge-lemmas
```

`--knowledge STORE` pins an explicit discovery store for reproducible searches.
Omitting `--bridge-lemmas` preserves the existing authoring path. The producer
uses the matching helpers already available on **planner main**; it does not
require the experimental inner-search ranker.

Reuse a discovered view in another module without rerunning discovery:

```sh
python3 -m producers.contract_proofs consumer.ink build/consumer \
  --compiler /path/to/ink --bridge-view build/contracts/bridges/0/view.json
```

Importing a view rechecks its complete closure and the actual consumer contract;
the discovery receipt supplies no authority.

## Discovery and reuse

1. The compiler exports the unresolved obligation and exact typed parameters,
   premises and source-definition context in a source-bound proof session.
2. The producer extracts smaller equations from matching observations and
   asserted conjunctions. Extraction creates conjectures, never assumptions.
   Escaping lambda binders are excluded.
3. Existing normalization, arithmetic, induction and case rules, or bounded
   composition of database laws, propose ordinary proof terms. A list induction
   can split on an actual Boolean callback applied to its fresh head.
4. `knowledge-check` independently checks each candidate and its dependency
   closure. Only successful candidates enter the output store. The original
   obligation is retried using these lemmas, rewriting both sides as needed.
5. Parameter names are canonicalised. U32/U64 substitutions create **new
   conjectures with independently checked proofs**. Every consumer instantiates
   the actual parameters and freshly checks the complete closure.

The authoring fallback checks helpers against a separate, ordinary module of
primitive operations. Source-dependent lemmas that cannot be checked there are
not admitted. The original source session then replays the helper closure and
original obligation, and final contract checking rederives the source again.
It never removes an unproved contract to make its implementation available.

A standalone caller with an already checked source core can provide its full
context explicitly:

```sh
python3 -m producers.bridge_lemmas --compiler /path/to/ink \
  --core module.core.json --obligation obligation.json --knowledge selected-store \
  --width U32 --width U64 --output build/bridges
```

`obligation.json` contains `params`, `conditions`, `goal: {from, to}`, and its
`definition_context` when source definitions or nominal types occur. Use the
compiler's exported fields, not an invented replacement context. Output includes
`knowledge`, `view.json`, `retry.json` and `discovery.json`. Snapshot membership
and a previous successful receipt never replace proof replay.

## Bounds and limits

The default composition search uses three rewrite steps, 128 expansions, a
one-second cooperative window per subgoal, and two million estimated serialized
search bytes. Acquisition uses at most 64 typed queries and 1,024 laws. Inputs
are limited to 128 KB; extraction is bounded to 32 asserted equalities and 32
mismatching child equations.
There are at most 32 candidate checker calls by default, each with a 30-second
limit, plus one original-obligation retry. Failed and timed-out checks publish
no theorem. The retry performs at most 32 rewrites per side and stops cycles.
Imported views are limited to 16 MB, 256 roots and 16,384 objects before proof
construction; the ordinary checker still validates their complete contents.

Search is incomplete. The automatic fallback currently handles portable pure
primitive equations, not general state invariants, arbitrary source-dependent
induction, imported-language correspondence or arbitrary type polymorphism.
An `Int` count identity does not establish a `U64` count identity: the latter
requires a separately checked relationship. No width or sort casts confer proof.

## Evidence and merge gate

The real-checker controls in
[`tests/bridge_lemma_integration.py`](../tests/bridge_lemma_integration.py) cover
concat reassociation, map distribution, filter distribution, mathematical count
distribution and word-sum distribution. Each family discovers at U32, checks a
U64 generalisation, and reuses the frozen helper store in two distinct consumer
modules. Consumers rename parameters and return computed lists or numbers,
rather than repeating the original Boolean conjunction. Their complete
contracts are checked again in a separate compiler process.
Consumers exercise `--bridge-view` with discovery disabled and an empty
catalogue; each proof must actually reference the appropriate discovered lemma.

The full installed catalogue proves **2 of 15** source contracts through the
existing authoring path; bridge discovery and reuse prove **15 of 15**. All ten
consumer contracts previously stalled. Five false contracts, five canonically
rehashed false lemmas and the Int/U64 count mismatch are rejected. See the
[retained evidence](evidence/bridge-lemmas-2026-12-04/integration.json).

The final run uses a fresh compiler built from distribution main `c905091` and
its exact dependency pins, with 33 focused tests passing. The
[provenance](evidence/bridge-lemmas-2026-12-04/provenance.json) records the binary
hash and build inputs. The [selected replay archive](evidence/bridge-lemmas-2026-12-04/selected-replay.tar.gz)
contains exact sources, helper views and consumer proof packets; all fifteen
contracts were independently replayed after extraction to a fresh directory.

The broad historical suite is **not green in this minimal checkout**: it requires
parent-distribution compiler paths, external toolchain binaries, historical
fixtures/reports and npm dependencies that are absent here. Its complete outcome
is retained in [the unavailable-suite report](evidence/bridge-lemmas-2026-12-04/full-suite-unavailable.json)
and compressed log; it is not presented as passing validation.

These are designed proof-coverage controls, not held-out projects. They establish
useful cross-function and cross-module reuse with fresh checking, which is the
merge criterion for this opt-in producer. They do **not** establish a general
planning-time speedup. The earlier nine-program planning experiment selected no
bridges and showed no reliable time improvement; that negative result remains
valid. The bounded fallback can add seconds to a previously stalled authoring
attempt. Existing successful paths do not invoke it.

Reproduce with Python 3.10+ and planner main on `PYTHONPATH`:

```sh
python3 tests/bridge_lemma_integration.py --compiler /path/to/ink \
  --output build/bridge-evaluation --full-catalogue
```

The selected catalogue is reconstructed from example laws and the two existing
owned-fold support laws, retaining its exact snapshot identity in the report.
Full-catalogue baselines use the installed snapshot. Cold index construction is
included in wall time when necessary; timings are descriptive, not speed claims.
