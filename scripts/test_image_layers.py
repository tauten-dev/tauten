"""Negative controls for the manifest comparisons in the image rehearsal."""
import unittest

from image_layers import check_prefix, compare


class Sharing(unittest.TestCase):
    def test_base_identity(self):
        check_prefix('id', 'id', ['a', 'b'], ['a', 'b', 'cli'])
        for label, layers in [(None, ['a', 'b']), ('other', ['a', 'b']),
                              ('id', ['b', 'a']), ('id', ['a'])]:
            with self.subTest(label=label, layers=layers), self.assertRaises(ValueError):
                check_prefix('id', label, ['a', 'b'], layers)

    def test_four_shared_layers(self):
        lite = ['ubuntu', 'deps', 'kani', 'java', 'rust', 'cli']
        other = [*lite[:-1], 'changed']
        full = ['proofs', *lite[-4:]]
        compare(lite, other, full)
        for i in range(len(lite) - 1):
            with self.subTest(layer=i), self.assertRaises(ValueError):
                compare(lite, [*other[:i], 'rebuilt', *other[i+1:]], full)
        with self.assertRaises(ValueError):
            compare(lite, lite, full)
        with self.assertRaises(ValueError):
            compare(lite, other, ['proofs', 'rebuilt', *lite[-3:]])


if __name__ == '__main__':
    unittest.main()
