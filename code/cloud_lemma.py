"""cloud_lemma.py: a lemma that would have given a constructive proof, and is false.

The *cloud* of a program w is where w leaves the Picobot that started on the
corner, in every maze of the family at once. The lemma said: a cloud made by a
program with j letters from N and W can always be sent home by a program with
at most j of them. It holds in every family of bare shapes we could search. It
fails for the 192 perfect mazes on 3 x 3 rooms:

    w = NNWWWWSSSSEEEE   (6 letters from N and W; a best way home for a real Picobot)

This program checks both halves of that: a 19-letter program with 7 such
letters does send the cloud home, and NO program with 6 or fewer does. The
second half looks at every cloud reachable with at most 6 (about 2.2 million).

usage: python3 cloud_lemma.py        (a minute or two; needs numpy)
"""
import collections

import numpy as np

from exhaustive import LETTERS, tables
from picobot import all_perfect_mazes

W = "NNWWWWSSSSEEEE"
HOMING = "SSNWWSNNEEEESWWSSEE"

if __name__ == "__main__":
    shapes = all_perfect_mazes(3)
    T, cols, home = tables(shapes)
    b = np.arange(len(shapes))

    def apply(ghosts, program):
        for letter in program:
            ghosts = T[LETTERS.index(letter)][b, ghosts]
        return ghosts

    cloud = apply(np.full(len(shapes), home, np.uint8), W)
    where = collections.Counter(divmod(int(v), cols) for v in cloud)
    print(f"the cloud of {W}: " + ", ".join(f"{n} mazes at {cell}" for cell, n in sorted(where.items())))
    assert (apply(cloud, HOMING) == home).all()
    print(f"{HOMING} sends it home, with {sum(c in 'NW' for c in HOMING)} letters from N and W")
    budget = sum(c in "NW" for c in W)
    all_home = np.full(len(shapes), home, np.uint8).tobytes()
    cost = {cloud.tobytes(): 0}
    queue = collections.deque([cloud.tobytes()])
    looked = 0
    reached = None
    while queue:
        packed = queue.popleft()
        spent = cost[packed]
        looked += 1
        if packed == all_home:
            reached = spent
            break
        ghosts = np.frombuffer(packed, np.uint8)
        for li, letter in enumerate(LETTERS):
            moved = T[li][b, ghosts].tobytes()
            total = spent + (letter in "NW")
            if total <= budget and total < cost.get(moved, 99):
                cost[moved] = total
                (queue.append if letter in "NW" else queue.appendleft)(moved)
    print(f"clouds reachable with at most {budget} letters from N and W: {len(cost):,} (looked at {looked:,}); "
          + ("NONE of them is all-home: the lemma is false." if reached is None else f"all-home reached with {reached}: the lemma survives?!"))
