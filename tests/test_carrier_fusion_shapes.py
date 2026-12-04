import unittest
from producers.carrier_fusion import specialize
from producers.semantic_laws import value, var, op, lam, bound


class CarrierFusionShapes(unittest.TestCase):
    def test_operation_shaped_scalar_intermediate_is_declined(self):
        scalar = value('U32')
        callback = lam(scalar, bound(scalar, 0))
        malformed = op(scalar, 'method:map', var(scalar, 'x'), callback)
        outer = op(value({'List': 'U32'}), 'method:map', malformed, callback)
        self.assertEqual(specialize(dict(functions={'bad': outer})), [])

    def test_valid_closed_list_fusion_remains_available(self):
        scalar = value('U32')
        sequence = value({'List': 'U32'})
        callback = lam(scalar, bound(scalar, 0))
        mapped = op(sequence, 'method:map', var(sequence, 'xs'), callback)
        outer = op(sequence, 'method:map', mapped, callback)
        self.assertEqual(len(specialize(dict(functions={'good': outer}))), 1)


if __name__ == '__main__':
    unittest.main()
