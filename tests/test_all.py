"""Quick tests (about a minute): python3 -m unittest discover -s tests"""
import os
import random
import sys
import unittest

sys.path.insert(0, os.path.join(os.path.dirname(__file__), "..", "code"))
from picobot import (all_bare_shapes, all_mazes_with_loops, all_perfect_mazes, corner, detour,
                     random_perfect_maze, read, route, run)
from two_mazes import falling, take_turns

HERE = os.path.dirname(__file__)


class Model(unittest.TestCase):
    def test_counts(self):
        self.assertEqual([len(all_perfect_mazes(n)) for n in (1, 2, 3)], [1, 4, 192])
        self.assertEqual([len(all_bare_shapes(k)) for k in (1, 2, 3)], [1, 7, 101])
        self.assertEqual(len(all_mazes_with_loops(2)), 5)

    def test_bump(self):
        shape = read(["..", "#."])
        self.assertEqual(run(shape, (0, 0), "S"), (0, 0))          # a wall
        self.assertEqual(run(shape, (0, 0), "W"), (0, 0))          # the edge
        self.assertEqual(run(shape, (0, 0), "ES"), (1, 1))
        self.assertEqual(run(shape, (1, 1), "SESE"), (1, 1))       # S and E never move the corner

    def test_route_is_followed_without_bumps(self):
        rng = random.Random(1)
        for _ in range(30):
            maze = random_perfect_maze(6, rng)
            cell = rng.choice(sorted(maze))
            nw, way = route(maze, cell)
            self.assertEqual(run(maze, cell, way), corner(maze))
            self.assertEqual(nw, sum(c in "NW" for c in way))
            home = corner(maze)
            self.assertEqual(len(way), (home[0] - cell[0]) + (home[1] - cell[1]) + 2 * nw)   # length = distance + 2 nu


class Displacement(unittest.TestCase):
    def test_lemma(self):
        """Knocked off the corner by j letters from N and W, a Picobot needs at most j - 1 to get back."""
        rng = random.Random(2)
        for _ in range(300):
            maze = random_perfect_maze(rng.choice((3, 4, 5)), rng)
            program = "".join(rng.choice("NNWWSE") for _ in range(rng.randrange(1, 25)))
            end = run(maze, corner(maze), program)
            if end != corner(maze):
                self.assertLessEqual(detour(maze, end), sum(c in "NW" for c in program) - 1)


class TwoMazes(unittest.TestCase):
    def test_take_turns(self):
        rng = random.Random(3)
        most = 0
        for _ in range(200):
            n = rng.choice((2, 3, 5, 8))
            one, two = random_perfect_maze(n, rng), random_perfect_maze(n, rng)
            a, b = rng.choice(sorted(one)), rng.choice(sorted(two))
            program, counts = take_turns(one, a, two, b)
            self.assertEqual(run(one, a, program), corner(one))
            self.assertEqual(run(two, b, program), corner(two))
            self.assertTrue(falling(counts), counts)
            most = max(most, len(counts))
        self.assertGreaterEqual(most, 3)                            # some pairs really do need several rounds

    def test_every_pair_of_small_mazes(self):
        mazes = all_perfect_mazes(2)
        for one in mazes:
            for two in mazes:
                for a in one:
                    for b in two:
                        program, _ = take_turns(one, a, two, b)
                        self.assertEqual((run(one, a, program), run(two, b, program)), (corner(one), corner(two)))

    def test_not_a_corner(self):
        """Two shapes with the same middle destination that move in step and never both arrive."""
        left, right = read([".."]), read([".."])                    # {t+W, t} and {t, t+E}, drawn in their own frames
        # In a common frame: left = cells 0,1 with t = 1; right = cells 1,2 with t = 1.
        a, b = 0, 1                                                 # left Picobot on t+W, right Picobot on t
        rng = random.Random(4)
        for _ in range(2000):
            letter = rng.choice("NEWS")
            a = min(1, a + 1) if letter == "E" else max(0, a - 1) if letter == "W" else a
            b = min(2, b + 1) if letter == "E" else max(1, b - 1) if letter == "W" else b
            self.assertEqual(b, a + 1)                              # always one apart, so never both on t = 1


def program_from(name):
    with open(os.path.join(HERE, "..", "data", name)) as f:
        return f.read().strip()


class Universal(unittest.TestCase):
    def setUp(self):
        self.mazes = all_perfect_mazes(3)

    def universal(self, program):
        return all(run(m, cell, program) == corner(m) for m in self.mazes for cell in m)

    def test_both_programs(self):
        self.assertEqual(sum(len(m) for m in self.mazes), 3264)
        long, short = program_from("universal-3x3.txt"), program_from("universal-3x3-short.txt")
        self.assertEqual((len(long), len(short)), (372, 138))
        self.assertTrue(self.universal(long))
        self.assertTrue(self.universal(short))

    def test_the_101(self):
        """Tamsin's program: every start in every maze, with loops allowed too, and no letter to spare."""
        best = program_from("universal-3x3-101.txt")
        self.assertEqual(len(best), 101)
        self.assertTrue(self.universal(best))
        for m in all_mazes_with_loops(3):
            for cell in m:
                self.assertEqual(run(m, cell, best), corner(m))
        for i in range(len(best)):
            self.assertFalse(self.universal(best[:i] + best[i + 1:]), i)

    def test_the_78(self):
        """Weights Melissa's program: every start, loops allowed too, no letter to spare; and her own witness file."""
        best = program_from("universal-3x3-78.txt")
        self.assertEqual(len(best), 78)
        self.assertTrue(self.universal(best))
        for m in all_mazes_with_loops(3):
            for cell in m:
                self.assertEqual(run(m, cell, best), corner(m))
        for i in range(len(best)):
            self.assertFalse(self.universal(best[:i] + best[i + 1:]), i)
        with open(os.path.join(HERE, "..", "annealing", "witness78")) as f:
            self.assertEqual(f.read().strip(), best)
        with open(os.path.join(HERE, "..", "annealing", "seed")) as f:
            self.assertEqual(f.read().strip(), program_from("universal-3x3-101.txt"))     # her starting point is Tamsin's

    def test_the_short_one_has_no_letter_to_spare(self):
        """Deleting any one letter of the 138 breaks it for some cell of some maze."""
        short = program_from("universal-3x3-short.txt")
        for i in range(len(short)):
            self.assertFalse(self.universal(short[:i] + short[i + 1:]), i)

    def test_a_wrong_letter_is_noticed(self):
        short = program_from("universal-3x3-short.txt")
        for i in (0, 40, 137):
            other = "N" if short[i] != "N" else "S"
            self.assertFalse(self.universal(short[:i] + other + short[i + 1:]), i)


class Derandomize(unittest.TestCase):
    """The random proof turned into a construction (needs numpy; skipped without it)."""

    def setUp(self):
        try:
            import numpy  # noqa: F401
        except ImportError:
            self.skipTest("numpy not installed")
        from derandomize import SCHEDULES, build
        from exhaustive import tables
        import numpy as np
        self.mazes = all_perfect_mazes(2)
        self.T, cols, self.home = tables(self.mazes)
        self.who = np.array([i for i, m in enumerate(self.mazes) for _ in m])
        self.start = np.array([r * cols + c for m in self.mazes for (r, c) in sorted(m)], np.uint8)
        self.cols, self.build, self.schedule = cols, build, SCHEDULES[("mazes", 2)]

    def test_guaranteed_and_true(self):
        expected, program, at = self.build(self.T, self.home, self.who, self.start, self.schedule)
        self.assertLess(expected, 1.0)                              # the guarantee applies
        self.assertEqual(len(program), sum(n for _, n in self.schedule))
        for m in self.mazes:                                        # and it is true, checked with the plain model
            for cell in m:
                self.assertEqual(run(m, cell, program), corner(m))

    def test_the_worst_letter_instead_fails(self):
        _, program, at = self.build(self.T, self.home, self.who, self.start, self.schedule, choose=min)
        self.assertTrue(any(run(m, cell, program) != corner(m) for m in self.mazes for cell in m))


class Balance(unittest.TestCase):
    """The balance identity, and a control: with the wrong weights it must visibly fail."""

    def setUp(self):
        try:
            import numpy  # noqa: F401
        except ImportError:
            self.skipTest("numpy not installed")

    def test_balance_and_a_wrong_weight(self):
        import numpy as np
        from balance import chain
        for shape in all_bare_shapes(3)[::7]:
            P, weight, home = chain(shape, 5.0)
            flow = weight[:, None] * P
            self.assertLess(float(np.abs(flow - flow.T).max()), 1e-12)
            if len(shape) > 1:
                _, wrong, _ = chain(shape, 6.0)                     # weights for a different bias
                bad = wrong[:, None] * P
                self.assertGreater(float(np.abs(bad - bad.T).max()), 1e-6)


class LowerBound(unittest.TestCase):
    def test_four_picobots_need_42(self):
        from lower_bound import shortest_together, the_four
        mazes, starts = the_four()
        every = set(all_perfect_mazes(3))
        self.assertTrue(all(m in every for m in mazes) and len(set(mazes)) == 4)
        fewest, program, _ = shortest_together(mazes, starts)
        self.assertEqual(fewest, 42)
        self.assertTrue(all(run(m, s, program) == corner(m) for m, s in zip(mazes, starts)))
        self.assertLess(shortest_together(mazes[1:], starts[1:])[0], 42)     # all four are needed
        best = program_from("universal-3x3-101.txt")
        self.assertTrue(all(run(m, s, best) == corner(m) for m, s in zip(mazes, starts)))


if __name__ == "__main__":
    unittest.main()
