"""derandomize.py: build the program the random proof only promises.

The proof in the paper draws the letters at random and shows that, at some
length, the expected number of Picobots away from home is less than one. This
turns that into a construction, by the method of conditional expectations (the
suggestion is Tamsin's):

    Fix the letters one at a time. With a prefix fixed, the expected number
    away, over the random letters still to come, is the average of what it
    would be after each choice of next letter. So some next letter does not
    raise it. Choose that one. When no letters are left the expectation is a
    whole number, it is still below one, and so it is zero.

Each Picobot's chance of ending at home is computed in its own shape, by
working backwards from the end; no product of mazes is ever built. The bias
towards S and E may change along the program (a list of phases), which the
argument allows because the letters are still independent.

usage: python3 derandomize.py mazes 2 [OUT]     guaranteed: 67,200 letters for the four mazes on 2 x 2 rooms
       python3 derandomize.py loops 2           guaranteed
       python3 derandomize.py mazes 3 --demo    NOT guaranteed, and it fails: shown for honesty

Without --demo the run must succeed: it exits with an error unless the
starting expectation is below one AND the finished program, replayed, leaves
nobody away. With --demo it only reports. The expectation is computed in
floating point; the certificate for a particular program is the replay.

Needs numpy. The answer is checked at the end by simply running the program.
"""
import sys
import time

import numpy as np

from exhaustive import LETTERS, tables
from picobot import all_bare_shapes, all_mazes_with_loops, all_perfect_mazes

# For each family: phases of (rho, number of letters). Found by trying; any
# schedule whose starting expectation is below one will do.
SCHEDULES = {
    # guaranteed: the starting expectation is below one (0.44, 0.57)
    ("mazes", 2): [(3, 200), (10, 1000), (30, 6000), (100, 60000)],
    ("loops", 2): [(3, 200), (10, 1000), (30, 6000), (100, 60000)],
    # NOT guaranteed: the expectation starts far above one, and the rule then fails (137 left away).
    # A guaranteed schedule for this family would be astronomically long.
    ("mazes", 3): [(3, 400), (30, 1000), (300, 2500), (3000, 4000)],
}


def letter_chances(rho):
    q = 1.0 / (2 * (rho + 1))
    return [q, rho * q, q, rho * q]                     # N E W S


def home_chances(T, home, chances_from_end, keep_every):
    """H[k][shape, cell]: chance of ending at home after the LAST k letters, starting from that cell.
    Returns the checkpoints H[0], H[keep_every], H[2 keep_every], ... and the final H[L]."""
    count, cells = T.shape[1], T.shape[2]
    rows = np.arange(count)[:, None]
    H = np.zeros((count, cells))
    H[:, home] = 1.0
    kept = [H.copy()]
    for k, chances in enumerate(chances_from_end, start=1):
        H = sum(c * H[rows, T[li]] for li, c in enumerate(chances))
        if k % keep_every == 0:
            kept.append(H.copy())
    return kept, H


def build(T, home, who, start, schedule, keep_every=1000, choose=max):
    """-> (expected number away before any letter is fixed, the program, where everyone ends).
    choose=max is the rule; choose=min is the same machinery picking the worst letter, for tests."""
    per_letter = [letter_chances(rho) for rho, n in schedule for _ in range(n)]     # position 0 .. L-1
    L = len(per_letter)
    from_end = per_letter[::-1]                         # from_end[k-1] is the letter k places from the end
    kept, H_all = home_chances(T, home, from_end, keep_every)
    expected = float((1.0 - H_all[who, start]).sum())
    rows = np.arange(T.shape[1])[:, None]
    at = start.copy()
    program = []
    k_now = L                                           # letters still to come
    block = {}                                          # H[k] for the block of k being used
    while k_now > 0:
        need = k_now - 1                                # after this letter, `need` letters remain
        if need not in block:
            base = (need // keep_every) * keep_every
            H = kept[base // keep_every].copy()
            block = {base: H}
            for k in range(base + 1, min(base + keep_every, L) + 1):
                H = sum(c * H[rows, T[li]] for li, c in enumerate(from_end[k - 1]))
                block[k] = H
        Hn = block[need]
        best = choose(range(4), key=lambda li: float(Hn[who, T[li][who, at]].sum()))
        at = T[best][who, at]
        program.append(LETTERS[best])
        k_now -= 1
    return expected, "".join(program), at


if __name__ == "__main__":
    kind, size = sys.argv[1], int(sys.argv[2])
    shapes = {"mazes": all_perfect_mazes, "loops": all_mazes_with_loops, "bare": all_bare_shapes}[kind](size)
    T, cols, home = tables(shapes)
    who = np.array([si for si, shape in enumerate(shapes) for _ in shape])
    start = np.array([r * cols + c for shape in shapes for (r, c) in sorted(shape)], np.uint8)
    schedule = SCHEDULES[(kind, size)]
    began = time.time()
    expected, program, at = build(T, home, who, start, schedule)
    away = int((at != home).sum())
    print(f"{kind} {size}: {len(shapes)} shapes, {len(start)} Picobots; schedule {schedule}")
    print(f"expected number away before any letter is fixed: {expected:.4f}" + ("" if expected < 1 else "   (NOT below one: no guarantee)"))
    print(f"program built: {len(program)} letters; Picobots away from home when it ends: {away}   ({time.time() - began:.1f} s)")
    demo = "--demo" in sys.argv
    out = [a for a in sys.argv[3:] if a != "--demo"]
    if not demo and (expected >= 1 or away != 0):
        sys.exit("FAILED: this run was required to meet the guarantee and bring everyone home")
    if away == 0 and out:
        with open(out[0], "w") as f:
            f.write(program + "\n")
