"""Discover portable pure-equation bridges by composing ordinary database laws.

All output is untrusted until knowledge-check replays its complete closure.
The bounded producer searches intermediate expressions; it adds no proof rule,
range assumption, foreign-language correspondence or backend authority.
"""
import argparse
import json
from pathlib import Path
import subprocess
import time

from ink_knowledge import Store, identity, semantic_entry
from ink_planner.semantic_search import children, key, match, replace, substitute
from producers.beta_specialization15 import free_parameters, lift_use


def positions(term, path=()):
    yield path, term
    # Do not turn binder-local values into free universal parameters.
    if isinstance(term['node'], dict) and 'Lambda' in term['node']:
        return
    for index, child in enumerate(children(term)):
        yield from positions(child, path + (index,))


def canonical_goal(goal):
    """Alpha-generalise names, preserving every parameter sort and premise."""
    params = {}
    for term in [goal['goal']['from'], goal['goal']['to'],
                 *[t for c in goal['conditions'] for t in (c['from'], c['to'])]]:
        for name, sort in free_parameters(term).items():
            if name in params and params[name] != sort:
                raise ValueError('bridge parameter sort mismatch')
            if goal['params'].get(name) != sort:
                raise ValueError('bridge parameter is not in the obligation context')
            params[name] = sort
    renaming = {name: f'bridge_{i}' for i, name in enumerate(params)}
    def rename(value):
        if isinstance(value, dict):
            if set(value) == {'Free'}:
                return {'Free': renaming[value['Free']]}
            return {n: rename(v) for n, v in value.items()}
        if isinstance(value, list):
            return [rename(v) for v in value]
        return value
    return dict(goal, params={renaming[n]: s for n, s in params.items()},
                goal=rename(goal['goal']), conditions=rename(goal['conditions']))


def width_variants(goal, widths=()):
    """Width changes create new conjectures; each needs its own proof replay."""
    yield canonical_goal(goal)
    def carriers(value):
        if isinstance(value, dict):
            for child in value.values():
                yield from carriers(child)
        elif isinstance(value, list):
            for child in value:
                yield from carriers(child)
        elif value in ('U32', 'U64'):
            yield value
    found = set(carriers(goal['params']))
    if len(found) != 1:
        return
    original = next(iter(found))
    for width in dict.fromkeys(widths):
        if width not in ('U32', 'U64'):
            raise ValueError('bridge width must be U32 or U64')
        if width == original:
            continue
        def convert_sort(value):
            if isinstance(value, dict):
                return {n: convert_sort(v) for n, v in value.items()}
            if isinstance(value, list):
                return [convert_sort(v) for v in value]
            return width if value == original else value
        def convert_term(value):
            if isinstance(value, dict):
                return {n: convert_sort(v) if n == 'sort' else convert_term(v) for n, v in value.items()}
            if isinstance(value, list):
                return [convert_term(v) for v in value]
            return value
        yield canonical_goal(dict(goal, params={n: convert_sort(s) for n, s in goal['params'].items()},
                                  goal=convert_term(goal['goal']), conditions=convert_term(goal['conditions'])))


def intermediate_goals(goal):
    """Prefer smaller mismatching observations inside a common operator.

    The surrounding expression is reconstructed later by ordinary congruence.
    Lambda-local obligations are excluded rather than exporting their binders.
    """
    pending = [goal['goal']]
    smaller = []
    def closed(term, depth=0):
        node = term['node']
        if isinstance(node, dict) and 'Bound' in node:
            return node['Bound'] < depth
        return all(closed(child, depth + int(isinstance(node, dict) and 'Lambda' in node))
                   for child in children(term))
    while pending and len(smaller) < 32:
        equation = pending.pop(0)
        left, right = equation['from'], equation['to']
        a, b = left['node'], right['node']
        if not isinstance(a, dict) or not isinstance(b, dict) or 'Op' not in a or 'Op' not in b:
            continue
        if left['sort'] != right['sort'] or a['Op'][0] != b['Op'][0] or len(a['Op'][1]) != len(b['Op'][1]):
            continue
        for x, y in zip(a['Op'][1], b['Op'][1]):
            if x == y or x['sort'] != y['sort']:
                continue
            if not closed(x) or not closed(y):
                continue
            part = {'from': x, 'to': y}
            smaller.append(dict(goal, goal=part))
            pending.append(part)
    # Deepest/smallest observations first, then the complete original goal.
    yield from reversed(smaller)
    yield goal


def propose(goal, catalogue, *, depth=3, nodes=128, seconds=1.0):
    """Compose matched rewrites through at most `depth` intermediate steps.

    Only actual obligation premises can become Hypothesis nodes. Normalize
    is a proposed proof for all other conditions, not an assertion of truth.
    """
    if not 2 <= depth <= 8 or not 1 <= nodes <= 4096 or not 0 < seconds <= 30:
        raise ValueError('bridge search budget')
    if len(key(goal).encode()) > 128_000:
        raise ValueError('bridge obligation byte budget')
    deadline = time.monotonic() + seconds
    frontier = [(goal['goal']['from'], None, (), 0)]
    seen = set()
    expanded = 0
    retained_bytes = 0
    laws = catalogue['objects']
    if len(laws) > 16384:
        raise ValueError('bridge law budget')
    # Typed head retrieval is a prefilter, never an applicability verdict.
    index = {}
    from ink_planner.inner_advice import InnerAdvice
    for ident, law in laws.items():
        if law.get('types') or law.get('assumptions'):
            continue
        index.setdefault(InnerAdvice.head(law['from'], law['params']), []).append((ident, law))
    while frontier and expanded < nodes and time.monotonic() < deadline:
        body, previous, dependencies, length = frontier.pop(0)
        if length >= depth:
            continue
        for path, target in positions(body):
            head = InnerAdvice.head(target)
            rows = index.get(head, []) + index.get((head[0], '*'), [])
            for ident, law in rows:
                if expanded >= nodes or time.monotonic() >= deadline:
                    return
                expanded += 1
                args = {}
                if not match(law['from'], target, law['params'], args) or set(args) != set(law['params']):
                    continue
                replacement = substitute(law['to'], args)
                if replacement == target:
                    continue
                updated = replace(body, path, replacement)
                premises = []
                for condition in law['conditions']:
                    concrete = {n: substitute(condition[n], args) for n in ('from', 'to')}
                    premises.append({'Hypothesis': goal['conditions'].index(concrete)}
                                    if concrete in goal['conditions'] else 'Normalize')
                step = lift_use(body, path, {'Use': dict(law=ident, arguments=args, premises=premises)})
                proof = step if previous is None else {'Trans': dict(middle=body, left=previous, right=step)}
                # Different proof paths to one term must remain available.
                fingerprint = key(proof)
                if fingerprint in seen:
                    continue
                size = len(fingerprint.encode()) + len(key(updated).encode())
                if size > 128_000:
                    continue
                if retained_bytes + size > 2_000_000:
                    return
                retained_bytes += size
                seen.add(fingerprint)
                roots = tuple(sorted(set(dependencies) | {ident}))
                if length + 1 >= 2:
                    complete = proof if updated == goal['goal']['to'] else {
                        'Trans': dict(middle=updated, left=proof, right='Normalize')}
                    yield complete, roots
                frontier.append((updated, proof, roots, length + 1))


def discover(goal, catalogue, context=None, **budgets):
    """Propose canonical database objects with exact source-definition context."""
    from producers.contract_proofs import context_for, proof_semantics
    goal = canonical_goal(goal)
    for proof, dependencies in propose(goal, catalogue, **budgets):
        law = dict(schema=1, semantics=proof_semantics(proof), params=goal['params'],
                   conditions=goal['conditions'], **goal['goal'], proof=proof,
                   dependencies=list(dependencies))
        if context is not None:
            law['definition_context'] = context_for(context, goal)
        yield semantic_entry(law)


def acquire(store, goals, limit=1024):
    """Retrieve a bounded neighbourhood without materialising a knowledge store."""
    pending = [t for goal in goals for t in (goal['goal']['from'], goal['goal']['to'])]
    queries = set()
    chosen = {}
    while pending and len(chosen) < limit and len(queries) < 64:
        term = pending.pop()
        for _, target in positions(term):
            node = target['node']
            if not isinstance(node, dict) or 'Op' not in node:
                continue
            operation = node['Op'][0]
            query = (key(target['sort']), operation)
            if query in queries:
                continue
            queries.add(query)
            for semantics in ('ink-conditional-laws-v1', 'ink-general-laws-v1'):
                for ident in store.query(kind='rewrite', semantics=semantics,
                    result=target['sort'], operation=operation, limit=min(128, limit-len(chosen))):
                    if ident in chosen:
                        continue
                    obj = store.object(ident)
                    chosen[ident] = obj
                    pending.append(obj['payload']['to'])
                    if len(chosen) >= limit:
                        return chosen
            if len(queries) >= 64:
                break
    return chosen


def checked_discovery(compiler, core, goal, store, directory, *, widths=(), attempts=32, **budgets):
    """Publish only candidates independently replayed by the actual checker."""
    if not 1 <= attempts <= 256:
        raise ValueError('bridge checker-attempt budget')
    directory = Path(directory)
    directory.mkdir(parents=True, exist_ok=True)
    variants = list(width_variants(goal, widths))
    source_objects = acquire(store, variants)
    laws = {i: dict(o['payload'], dependencies=o['dependencies'])
            for i, o in source_objects.items() if o['kind'] == 'rewrite'}
    accepted = {}
    outcomes = []
    from ink_knowledge.proposal_views import ProposalViews
    for variant in variants:
        found = False
        for intermediate in intermediate_goals(variant):
            for obj in discover(intermediate, dict(objects=laws), goal.get('definition_context'), **budgets):
                if len(outcomes) >= attempts:
                    break
                ident = identity(obj)
                if ident in accepted:
                    found = True
                    break
                # ProposalViews copies only the requested closure, not the store.
                view = ProposalViews(store, {ident: obj}, directory / 'candidate-view')
                path = directory / 'candidate.json'
                path.write_text(json.dumps(view.bundle([ident]), separators=(',', ':')) + '\n')
                result = subprocess.run([str(compiler), 'knowledge-check', str(core), str(path)],
                    capture_output=True, text=True, timeout=30)
                outcomes.append(dict(candidate=ident, status='checked' if result.returncode == 0 else 'rejected',
                                     intermediate=intermediate['goal'] != variant['goal'],
                                     error=result.stderr[-1000:] if result.returncode else None))
                if result.returncode == 0:
                    accepted[ident] = obj
                    found = True
                    break
            if found or len(outcomes) >= attempts:
                break
    chosen = {}
    pending = [dep for obj in accepted.values() for dep in obj['dependencies']]
    while pending:
        ident = pending.pop()
        if ident not in chosen:
            chosen[ident] = source_objects.get(ident) or store.object(ident)
            pending.extend(chosen[ident]['dependencies'])
    published = Store.publish(directory / 'knowledge', [*chosen.values(), *accepted.values()])
    (directory / 'view.json').write_text(json.dumps(published.bundle(sorted(accepted)), separators=(',', ':')) + '\n')
    # Retry the frozen original obligation using the independently checked
    # intermediate lemmas. This is a new ordinary theorem, not a cached verdict.
    retry = 'not-attempted'
    if accepted:
        from ink_planner.semantic_search import condition_proof, selection_roots
        from producers.contract_proofs import context_for, proof_semantics
        original = canonical_goal(goal)
        catalogue = {i: dict(obj['payload'], dependencies=obj['dependencies']) for i, obj in accepted.items()}
        proof = condition_proof(original['goal'], dict(objects=catalogue))
        declaration = dict(schema=1, semantics=proof_semantics(proof), params=original['params'],
            conditions=original['conditions'], **original['goal'], proof=proof, dependencies=selection_roots([proof]))
        if goal.get('definition_context') is not None:
            declaration['definition_context'] = context_for(goal['definition_context'], original)
        obj = semantic_entry(declaration)
        ident = identity(obj)
        retry_view = ProposalViews(published, {ident: obj}, directory / 'retry-view')
        path = directory / 'retry.json'
        path.write_text(json.dumps(retry_view.bundle([ident]), separators=(',', ':')) + '\n')
        result = subprocess.run([str(compiler), 'knowledge-check', str(core), str(path)], capture_output=True, text=True, timeout=30)
        retry = 'checked' if result.returncode == 0 else 'rejected'
    receipt = dict(schema=1, source=str(core), roots=sorted(accepted), attempts=outcomes,
                   original_obligation_retry=retry,
                   scope='Checked pure-equation composition; fresh replay required in every consuming module')
    (directory / 'discovery.json').write_text(json.dumps(receipt, indent=2) + '\n')
    return published, receipt


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--compiler', type=Path, required=True)
    parser.add_argument('--core', type=Path, required=True)
    parser.add_argument('--obligation', type=Path, required=True)
    parser.add_argument('--knowledge', type=Path, required=True)
    parser.add_argument('--output', type=Path, required=True)
    parser.add_argument('--width', action='append', choices=['U32', 'U64'], default=[])
    parser.add_argument('--attempts', type=int, default=32)
    args = parser.parse_args()
    goal = json.loads(args.obligation.read_text())
    _, receipt = checked_discovery(args.compiler.resolve(), args.core.resolve(), goal,
        Store(args.knowledge), args.output, widths=args.width, attempts=args.attempts)
    print(json.dumps(receipt))


if __name__ == '__main__':
    main()
