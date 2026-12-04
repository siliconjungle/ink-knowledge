import unittest
from producers.bridge_lemmas import canonical_goal, width_variants, intermediate_goals, propose, discover, retry_proof
from producers.semantic_laws import examples
from ink_knowledge import semantic_entry, identity


class BridgeLemmas(unittest.TestCase):
    def fixture(self):
        law = next(l for l in examples() if l['params'] == {'xs': {'Value': {'List': 'U32'}}})
        single = law['from']
        double = dict(single, node={'Op': [single['node']['Op'][0], [single, single['node']['Op'][1][1]]]})
        goal = dict(params=law['params'], conditions=[], goal={'from': double, 'to': law['to']})
        return goal, {identity(semantic_entry(law)): law}

    def test_discovers_composition_instead_of_asserting_intermediate(self):
        goal, objects = self.fixture()
        rows = list(discover(goal, dict(objects=objects)))
        self.assertTrue(rows)
        self.assertEqual(rows[0]['payload']['conditions'], [])
        self.assertEqual(set(rows[0]['dependencies']), set(objects))
        self.assertIn('Trans', rows[0]['payload']['proof'])

    def test_alpha_generalisation_reuses_across_parameter_names(self):
        goal, objects = self.fixture()
        import json
        other = json.loads(json.dumps(goal).replace('"xs"', '"another_input"'))
        first = next(discover(goal, dict(objects=objects)))
        second = next(discover(other, dict(objects=objects)))
        self.assertEqual(identity(first), identity(second))

    def test_width_changes_are_new_unproved_conjectures(self):
        goal, _ = self.fixture()
        variants = list(width_variants(goal, ['U32', 'U64']))
        self.assertEqual(len(variants), 2)
        self.assertNotEqual(variants[0]['params'], variants[1]['params'])
        self.assertEqual(variants[1]['params'], {'bridge_0': {'Value': {'List': 'U64'}}})

    def test_unbound_context_and_invalid_budgets_reject(self):
        goal, objects = self.fixture()
        with self.assertRaises(ValueError):
            canonical_goal(dict(goal, params={}))
        for options in [dict(depth=1), dict(nodes=0), dict(seconds=0)]:
            with self.assertRaises(ValueError):
                list(propose(goal, dict(objects=objects), **options))

    def test_budget_exhaustion_never_manufactures_a_lemma(self):
        goal, objects = self.fixture()
        self.assertEqual(list(propose(goal, dict(objects=objects), nodes=1)), [])

    def test_extracts_a_smaller_intermediate_under_a_common_observation(self):
        goal, _ = self.fixture()
        observe = lambda t: dict(sort={'Value': 'U32'}, node={'Op': ['call:count', [t]]})
        outer = dict(goal, goal={n: observe(t) for n, t in goal['goal'].items()})
        extracted = list(intermediate_goals(outer))
        self.assertEqual(extracted[0]['goal'], goal['goal'])
        self.assertEqual(extracted[-1]['goal'], outer['goal'])

    def test_asserted_equalities_are_conjectures_with_the_exact_premises(self):
        goal, _ = self.fixture()
        boolean = {'Value': 'Bool'}
        yes = dict(sort=boolean, node={'Bool': True})
        equality = dict(sort=boolean, node={'Op': ['binary:==', list(goal['goal'].values())]})
        both = dict(sort=boolean, node={'Op': ['binary:&&', [equality, equality]]})
        premise = {'from': yes, 'to': yes}
        outer = dict(goal, conditions=[premise], goal={'from': both, 'to': yes})
        parts = list(intermediate_goals(outer))
        self.assertEqual(parts[0]['goal'], goal['goal'])
        self.assertEqual(parts[0]['conditions'], [premise])
        self.assertNotIn('proof', parts[0])
        disjunction = dict(both, node={'Op': ['binary:||', [equality, equality]]})
        self.assertEqual(list(intermediate_goals(dict(outer, goal={'from': disjunction, 'to': yes}))),
                         [dict(outer, goal={'from': disjunction, 'to': yes})])

    def test_inductive_candidates_are_ordinary_proofs_and_are_opt_in(self):
        goal, objects = self.fixture()
        rows = list(discover(goal, dict(objects=objects), induction=True))
        self.assertEqual(rows[0]['payload']['proof'], 'Normalize')
        self.assertTrue(any('Induction' in r['payload']['proof'] for r in rows if isinstance(r['payload']['proof'], dict)))
        self.assertTrue(all(r['dependencies'] == [] for r in rows if r['payload']['proof'] == 'Normalize'))

    def test_retry_can_use_equal_size_helpers_and_stops_on_cycles(self):
        goal, _ = self.fixture()
        a, b = goal['goal']['from'], goal['goal']['to']
        first = {'payload': dict(params=goal['params'], conditions=[], **{'from': a, 'to': b})}
        reverse = {'payload': dict(params=goal['params'], conditions=[], **{'from': b, 'to': a})}
        proof = retry_proof(goal, {'first': first, 'reverse': reverse})
        self.assertIn('Trans', proof)
        self.assertEqual(proof['Trans']['middle'], b)
        self.assertEqual(proof['Trans']['left']['Use']['law'], 'first')

    def test_invalid_width_is_rejected_even_without_a_word_parameter(self):
        goal = dict(params={}, conditions=[], goal={'from': dict(sort={'Value':'Bool'}, node={'Bool':True}),
                                                  'to': dict(sort={'Value':'Bool'}, node={'Bool':True})})
        with self.assertRaises(ValueError):
            list(width_variants(goal, ['U128']))

    def test_timeout_does_not_publish_a_lemma_or_retry_an_unproved_fact(self):
        import subprocess
        import tempfile
        from unittest.mock import patch
        from ink_knowledge import Store
        from producers.bridge_lemmas import checked_discovery
        goal, _ = self.fixture()
        with tempfile.TemporaryDirectory() as directory:
            from pathlib import Path
            path = Path(directory)
            empty = Store.publish(path/'empty', [])
            with patch('producers.bridge_lemmas.subprocess.run', side_effect=subprocess.TimeoutExpired('ink', 30)):
                _, receipt = checked_discovery('ink', 'core', goal, empty, path/'output', attempts=1)
            self.assertEqual(receipt['roots'], [])
            self.assertEqual(receipt['attempts'][0]['status'], 'timed-out')
            self.assertEqual(receipt['original_obligation_retry'], 'not-attempted')

    def test_unused_source_definitions_do_not_pin_a_portable_helper(self):
        goal, objects = self.fixture()
        context = dict(schema=1, definitions={'unused': {'definition': {'callees': []}}}, records={}, enums={})
        goal = dict(goal, definition_context=context)
        helper = next(discover(goal, dict(objects=objects), context))
        self.assertEqual(helper['payload']['definition_context']['definitions'], {})

    def test_explicit_store_can_omit_optional_owned_fold_supports(self):
        from types import SimpleNamespace
        from producers.owned_fold_contracts import proposals
        self.assertEqual(list(proposals({}, SimpleNamespace(names={}), {})), [])

    def test_import_view_is_bounded_before_proof_construction(self):
        import json
        import tempfile
        from pathlib import Path
        from producers.contract_proofs import load_bridge_view
        from ink_knowledge.store import MAX_ENTRY_BYTES
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory)/'view.json'
            with path.open('wb') as stream:stream.truncate(MAX_ENTRY_BYTES+1)
            with self.assertRaisesRegex(ValueError, 'byte budget'):load_bridge_view(path)
            path.write_text(json.dumps(dict(roots=['x']*257, objects={})))
            with self.assertRaisesRegex(ValueError, 'entry budget'):load_bridge_view(path)
            path.write_text('[]')
            with self.assertRaisesRegex(ValueError, 'roots and objects'):load_bridge_view(path)


if __name__ == '__main__':
    unittest.main()
