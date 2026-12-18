"""Negative controls for the manifest comparisons in the image rehearsal."""
import unittest

from image_layers import compare


class Sharing(unittest.TestCase):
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
