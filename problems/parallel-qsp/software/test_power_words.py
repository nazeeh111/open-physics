"""Check word expansions, finite price bounds and corrupted witnesses."""

import unittest
from collections import defaultdict
from fractions import Fraction as Q

from power_exact import expansion, lists, price, terminal
from power_exact_check import check, exceptional, validate_terminal
from power_words import capped_runs, check_words, stopped, trials


class WordPrices(unittest.TestCase):
    def test_threshold(self):
        self.assertEqual(capped_runs(1), (5976180,) * 2)
        self.assertEqual(capped_runs(2), (73780,) * 2)
        self.assertEqual(capped_runs(3, 10), (475423,) * 2)
        self.assertLess(capped_runs(3, 12)[0], capped_runs(3, 12)[1])
        self.assertEqual(capped_runs(5), (81010,) * 2)
        self.assertEqual(capped_runs(13), (73784,) * 2)
        self.assertEqual(capped_runs(15), (73781,) * 2)
        self.assertEqual(capped_runs(10**60 + 1), (73781,) * 2)
        for p in range(7, 62, 2):
            self.assertEqual(capped_runs(p), (trials(price(p)),) * 2)
            self.assertGreater(price(p), price(p + 2))
            self.assertGreater(price(p + 2), 1)

    def test_small_identities(self):
        for m, p in ((2, 7), (4, 7), (2, 9), (2, 11)):
            support = defaultdict(Q)
            for left, right, value in lists(m, p):
                self.assertLessEqual(max(sum(left), sum(right)), m * p // 2)
                support[tuple(sorted(left + right))] += value
            terms = [[list(word), str(c)] for word, c in support.items() if c]
            mass, depth, _ = check_words(m, p, terms)
            self.assertEqual(mass, price(p))
            self.assertEqual(depth, m * p // 2)
            bound = check_words(m, p, stopped(m, p))[0]
            self.assertGreaterEqual(bound, mass)

    def test_finite_proof(self):
        self.assertEqual(exceptional(), 2361)
        data, d = terminal()
        validate_terminal(data, d)
        data[next(iter(data))] += 1
        with self.assertRaisesRegex(ValueError, "terminal value"):
            validate_terminal(data, d)
        for p in [7, 9, 15]:
            data, d = expansion(p)
            self.assertEqual(check(p, data, d), price(p))
            key = next(iter(data))
            data[key] += 1
            with self.assertRaisesRegex(ValueError, "power identity"):
                check(p, data, d)
            data[key] -= 1
            data[p // 2, 2, ()] = 1
            with self.assertRaisesRegex(ValueError, "cap"):
                check(p, data, d)
        for p in (1, 5, 10, False):
            with self.assertRaises(ValueError):
                expansion(p)

    def test_terminal_denominator_and_output(self):
        for d in (0, False, -1):
            with self.assertRaises(ValueError):
                validate_terminal({}, d)
        from power_exact_check import validate_words

        data, d = expansion(15)
        rows = list(lists(2, 15))
        validate_words(15, data, d, rows)
        left, right, c = rows[-1]
        with self.assertRaises(ValueError):
            validate_words(15, data, d, [*rows[:-1], (left, right, c + 1)])
        with self.assertRaises(ValueError):
            validate_words(15, data, d, [*rows[:-1], (left + (1,), right, c)])
        with self.assertRaises(ValueError):
            validate_words(15, data, d, rows[:-1])
