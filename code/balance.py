"""balance.py: the two facts the proof rests on, checked by arithmetic.

Draw letters independently: S and E with probability p each, N and W with
probability q each, p = rho * q. For a shape, weigh a cell at grid distance d
from the corner by rho ** -d.

Fact 1 (balance). weight(y) * P(y -> z) = weight(z) * P(z -> y) for all cells,
whatever the shape's walls. Checked here to rounding error.

Fact 2 (the corner is sticky). A Picobot that starts on the corner is away
from it, at any later time, with probability at most the total weight of the
other cells. Checked here at every time up to 400.

usage: python3 balance.py [K] [HOW_MANY] [SEED]    random shapes in a K x K square

Exits with an error if either fact fails (imbalance above 1e-12, or the ratio above 1).
"""
import random
import sys

import numpy as np

from picobot import STEP, all_bare_shapes, corner


def chain(shape, rho):
    cells = sorted(shape)
    index = {cell: i for i, cell in enumerate(cells)}
    q = 1 / (2 * (rho + 1))
    p = rho * q
    P = np.zeros((len(cells), len(cells)))
    for cell in cells:
        for letter, (dr, dc) in STEP.items():
            there = (cell[0] + dr, cell[1] + dc)
            P[index[cell], index[there if there in shape else cell]] += p if letter in "SE" else q
    home = corner(shape)
    weight = np.array([rho ** -float((home[0] - r) + (home[1] - c)) for r, c in cells])
    return P, weight, index[home]


if __name__ == "__main__":
    k = int(sys.argv[1]) if len(sys.argv) > 1 else 4
    many = int(sys.argv[2]) if len(sys.argv) > 2 else 300
    rng = random.Random(int(sys.argv[3]) if len(sys.argv) > 3 else 1)
    shapes = rng.sample(all_bare_shapes(k), many)
    for rho in (3.0, 10.0, 50.0):
        worst_balance, worst_ratio = 0.0, 0.0
        for shape in shapes:
            P, weight, home = chain(shape, rho)
            flow = weight[:, None] * P
            worst_balance = max(worst_balance, float(np.abs(flow - flow.T).max()))
            bound = weight.sum() - weight[home]
            where = np.zeros(len(weight))
            where[home] = 1.0
            for _ in range(400):
                where = where @ P
                if bound > 0:
                    worst_ratio = max(worst_ratio, (1 - where[home]) / bound)
        print(f"rho = {rho:>4}: {many} shapes; largest imbalance {worst_balance:.1e}; "
              f"largest (chance of being away) / (bound) = {worst_ratio:.3f}, which must not exceed 1")
        if worst_balance > 1e-12 or worst_ratio > 1 + 1e-9:
            sys.exit(f"FAILED at rho = {rho}: imbalance {worst_balance:.3e}, ratio {worst_ratio:.6f}")
