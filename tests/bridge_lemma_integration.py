#!/usr/bin/env python3
"""Designed proof-coverage controls with the real compiler, not speed claims.

Run with ink-planner main and this package on PYTHONPATH. All generated stores
and sources live under --output; the installed knowledge store is read only.
"""
import argparse
import copy
import hashlib
import json
from pathlib import Path
import subprocess
import time

from ink_knowledge import Store, semantic_entry, identity
from producers.bridge_lemmas import retry_proof
from producers.contract_proofs import author, ProofSession
from producers.semantic_laws import examples
from ink_planner.semantic_search import selection_roots


FAMILIES = {
    'concat': ('xs,ys,zs,a,b,c',
        'xs.concat(ys).concat(zs)', 'xs.concat(ys.concat(zs))',
        'a.concat(b).concat(c)', 'a.concat(b.concat(c))'),
    'map': ('xs,ys,a,b',
        'xs.concat(ys).map(fn(v)=>v+1)',
        'xs.map(fn(v)=>v+1).concat(ys.map(fn(v)=>v+1))',
        'a.concat(b).map(fn(v)=>v+1)',
        'a.map(fn(v)=>v+1).concat(b.map(fn(v)=>v+1))'),
    'filter': ('xs,ys,a,b',
        'xs.concat(ys).filter(fn(v)=>v>0)',
        'xs.filter(fn(v)=>v>0).concat(ys.filter(fn(v)=>v>0))',
        'a.concat(b).filter(fn(v)=>v>0)',
        'a.filter(fn(v)=>v>0).concat(b.filter(fn(v)=>v>0))'),
    'count': ('xs,ys,a,b', 'count(xs.concat(ys))', 'count(xs)+count(ys)',
        'count(a.concat(b))', 'count(a)+count(b)'),
    'sum': ('xs,ys,a,b', 'sum(xs.concat(ys))', 'sum(xs)+sum(ys)',
        'sum(a.concat(b))', 'sum(a)+sum(b)'),
}


def invoke(compiler, *args, accept=True):
    result = subprocess.run([str(compiler), *map(str, args)], capture_output=True, text=True, timeout=60)
    if accept and result.returncode:
        raise AssertionError(result.stderr)
    return result


def source(path, family, width, consumer=False, false=False):
    names, left, right, other_left, other_right = FAMILIES[family]
    # Consumer parameter/function/module names and result shape differ. Helpers
    # must instantiate actual arguments; a cached source verdict cannot apply.
    params = ','.join(f'{n}:List<{width}>' for n in names.split(','))
    if consumer:
        numeric = family in ('count', 'sum')
        result = ('Int' if family == 'count' else width) if numeric else f'List<{width}>'
        expected = f'({right})+({other_right})' if numeric else f'{right}.concat({other_right})'
        if false:
            expected = '0' if numeric else '[]'
        ensures = f'result=={expected}'
        body = f'({left})+({other_left})' if numeric else f'{left}.concat({other_left})'
        function = 'assemble'
    else:
        result, ensures = 'Bool', 'result'
        body = f'{left}=={right} && {other_left}=={other_right}'
        function = 'audit'
    text = (f'module {path.stem.replace("-", "_")};spec fn {function}({params})->{result} '
            f'ensures {ensures};implementation checked for {function}{{return {body};}}\n')
    if consumer:
        # Lexical identifiers are deliberately different from discovery.
        import re
        text = re.sub(r'\b(xs|ys|zs|a|b|c)\b', lambda m: 'input_' + m[0], text)
    path.write_text(text)
    return path


def baseline(compiler, path, directory, store):
    start = time.perf_counter()
    try:
        author(compiler, path, directory, knowledge=store.root)
        status = 'checked'
    except ValueError as error:
        if not str(error).startswith('no checked proof for '):
            raise
        status = 'stalled'
    return dict(status=status, elapsed_seconds=time.perf_counter()-start)


def reuse(compiler, path, directory, bundle, helpers, *, accept=True):
    directory.mkdir(parents=True, exist_ok=True)
    start = time.perf_counter()
    if accept:
        # Exercise the public authoring import, with discovery disabled. An
        # empty discovery catalogue ensures success must use the frozen view.
        imported = directory/'imported-view.json'
        imported.write_text(json.dumps(bundle, separators=(',', ':'))+'\n')
        empty = Store.publish(directory/'empty-knowledge', [])
        evidence, _ = author(compiler, path, directory, knowledge=empty.root, bridge_view=imported)
        used = set(selection_roots([o['payload']['proof'] for o in evidence['knowledge']['objects'].values()
                                   if o['kind'] == 'rewrite'])) & set(helpers)
        assert used, 'the consumer proof must actually reference a discovered lemma'
        return dict(status='checked', source_sha256=evidence['source_sha256'],
            reused_roots=sorted(used), fresh_source=True, fresh_final_process=True,
            authoring_view_import=True, discovery_enabled=False,
            checked_obligations=len(evidence['proofs']), elapsed_seconds=time.perf_counter()-start)
    with ProofSession(str(compiler), str(path), [], export=directory/'obligations.json') as session:
        goals = session.goals
        assert goals['pure'] and not goals.get('state')
        goal = goals['pure'][0]
        answer = session.check(goal['name'], retry_proof(goal, helpers), bundle)
        assert answer['status'] == 'rejected', answer
        return dict(status='rejected', fresh_source=True, error=answer['error'][-500:])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--compiler', type=Path, required=True)
    parser.add_argument('--output', type=Path, required=True)
    parser.add_argument('--knowledge', type=Path, default=Path(__file__).resolve().parents[1])
    parser.add_argument('--full-catalogue', action='store_true', help='also check discovery baselines with the full installed store')
    parser.add_argument('--family', action='append', choices=tuple(FAMILIES), help='run only selected families')
    args = parser.parse_args()
    compiler, directory = args.compiler.resolve(), args.output.resolve()
    directory.mkdir(parents=True, exist_ok=True)
    installed = Store(args.knowledge)
    aliases = {n: installed.names['storage-observations/'+n]
               for n in ('foldl_observe_append', 'buffer_push_append')}
    closure = installed.bundle(list(aliases.values()))
    store = Store.publish(directory/'selected-knowledge',
        [*closure['objects'].values(), *[semantic_entry(l) for l in examples()]],
        {'storage-observations/'+n: i for n, i in aliases.items()})
    store.rebuild()
    report = dict(schema=1, compiler_sha256=hashlib.sha256(compiler.read_bytes()).hexdigest(),
        catalogue_snapshot=store.snapshot_id, catalogue_entries=len(store.members()),
        installed_snapshot=installed.snapshot_id, families={},
        scope='Designed contract proof-coverage controls; not held-out projects or a planning speedup')
    for family in FAMILIES:
        if args.family and family not in args.family:
            continue
        path = source(directory/(family+'-discovery.ink'), family, 'u32')
        ordinary = baseline(compiler, path, directory/(family+'-baseline'), store)
        assert ordinary['status'] == 'stalled', (family, ordinary)
        start = time.perf_counter()
        evidence, _ = author(compiler, path, directory/(family+'-discovered'),
                             bridge_lemmas=True, knowledge=store.root)
        elapsed = time.perf_counter()-start
        discovery = directory/(family+'-discovered')/'bridges'/'0'
        receipt = json.loads((discovery/'discovery.json').read_text())
        assert receipt['original_obligation_retry'] == 'checked', receipt
        learned = Store(discovery/'knowledge')
        roots = receipt['roots']
        bundle = learned.bundle(roots)
        helpers = {i: bundle['objects'][i] for i in roots}
        assert {next(iter(o['payload']['params'].values()))['Value']['List']
                for o in helpers.values()} == {'U32', 'U64'}
        record = dict(baseline=ordinary, discovered=dict(status='checked', elapsed_seconds=elapsed,
            roots=roots, checker_attempts=len(receipt['attempts'])), consumers={})
        if args.full_catalogue:
            record['full_catalogue_baseline'] = baseline(compiler, path, directory/(family+'-full-baseline'), installed)
        for width in ('u32', 'u64'):
            consumer = source(directory/(family+'-consumer-'+width+'.ink'), family, width, consumer=True)
            before = baseline(compiler, consumer, directory/(family+'-consumer-'+width+'-baseline'), store)
            assert before['status'] == 'stalled', (family, width, before)
            after = reuse(compiler, consumer, directory/(family+'-consumer-'+width), bundle, helpers)
            record['consumers'][width] = dict(baseline=before, reuse=after)
            if args.full_catalogue:
                record['consumers'][width]['full_catalogue_baseline'] = baseline(compiler, consumer,
                    directory/(family+'-consumer-'+width+'-full-baseline'), installed)
        assert set(roots) == {i for c in record['consumers'].values() for i in c['reuse']['reused_roots']}
        invalid = source(directory/(family+'-false-contract.ink'), family, 'u32', consumer=True, false=True)
        record['false_contract'] = reuse(compiler, invalid, directory/(family+'-false-contract'), bundle, helpers, accept=False)
        if family == 'count':
            word = directory/'count-word-consumer.ink'
            word.write_text((directory/'count-consumer-u32.ink').read_text().replace('->Int', '->u64'))
            record['word_count_requires_separate_lemma'] = reuse(compiler, word,
                directory/'count-word-check', bundle, helpers, accept=False)
        # Canonical rehashing and fresh authenticated membership do not make a
        # false intermediate lemma admissible.
        original = next(o for o in helpers.values() if next(iter(o['payload']['params'].values()))['Value']['List'] == 'U32')
        forged = copy.deepcopy(dict(schema=1, semantics=original['semantics'], dependencies=original['dependencies'], **original['payload']))
        forged_sort = forged['to']['sort']
        forged['to'] = dict(sort=forged_sort, node='Nil' if isinstance(forged_sort['Value'], dict)
                            and 'List' in forged_sort['Value'] else {'Word': 0})
        forged = semantic_entry(forged)
        forged_store = Store.publish(directory/(family+'-forged'), [forged])
        forged_bundle = forged_store.bundle([identity(forged)])
        consumer = directory/(family+'-consumer-u32.ink')
        record['rehashed_false_lemma'] = reuse(compiler, consumer, directory/(family+'-forged-check'),
            forged_bundle, forged_bundle['objects'], accept=False)
        report['families'][family] = record
        (directory/'integration.json').write_text(json.dumps(report, indent=2)+'\n')
        print(f'{family}: discovered at two widths, reused in two modules, false contract and forged lemma rejected', flush=True)
    count = len(report['families'])
    report['summary'] = dict(discovery_contracts=count, fresh_consumer_contracts=2*count,
        selected_catalogue_baseline_checked=0, with_bridges_checked=3*count,
        false_contracts_rejected=count, forged_lemmas_rejected=count)
    if args.full_catalogue:
        rows = [row for family in report['families'].values()
                for row in [family, *family['consumers'].values()]]
        report['summary']['full_catalogue_baseline_checked'] = sum(
            row['full_catalogue_baseline']['status'] == 'checked' for row in rows)
    empty = Store.publish(directory/'empty-knowledge', [])
    minimal_source = source(directory/'empty-store-discovery.ink', 'concat', 'u32')
    minimal, _ = author(compiler, minimal_source, directory/'empty-store-discovered',
                        bridge_lemmas=True, knowledge=empty.root)
    report['empty_store_control'] = dict(status='checked', proof_count=len(minimal['proofs']),
        scope='Primitive helpers need neither a preexisting theorem nor optional owned-fold supports')
    (directory/'integration.json').write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps(report['summary']))


if __name__ == '__main__':
    main()
