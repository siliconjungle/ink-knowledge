import unittest
from producers.bridge_lemmas import canonical_goal, width_variants, intermediate_goals, propose, discover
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


if __name__ == '__main__':
    unittest.main()
