"""lower_bound.py: four Picobots that already need 42 moves.

Any program for all 192 perfect mazes on 3 x 3 rooms must, in particular, bring
these four Picobots home together: each is in a different one of the 192 mazes.
A breadth-first search over where the four of them are finds the fewest letters
that do it. So no universal program for the 192 can be shorter than that.

The four mazes and starts were found by Tamsin. 'S' is the start, 'G' the
corner, '#' a wall.

usage: python3 lower_bound.py        (a second or two; plain Python)
"""
import collections

from picobot import all_perfect_mazes, corner, read, run, step

FOUR = [
    ["....." , ".###.", ".#S#.", ".#.#.", "...#G"],
    ["....." , ".###.", ".#S..", ".####", "....G"],
    ["S#...", ".#.#.", ".#.#.", ".#.#.", "...#G"],
    ["S....", "####.", ".....", ".####", "....G"],
]


def shortest_together(mazes, starts):
    """-> (fewest letters taking every start to its corner at once, one such program, positions looked at)"""
    goal = tuple(corner(m) for m in mazes)
    back = {tuple(starts): None}
    queue = collections.deque([tuple(starts)])
    while queue:
        at = queue.popleft()
        if at == goal:
            letters = []
            while back[at]:
                at, letter = back[at]
                letters.append(letter)
            return len(letters), "".join(reversed(letters)), len(back)
        for letter in "NEWS":
            there = tuple(step(m, cell, letter) for m, cell in zip(mazes, at))
            if there not in back:
                back[there] = (at, letter)
                queue.append(there)
    return None, None, len(back)


def the_four():
    mazes = [read(rows) for rows in FOUR]
    starts = [next((r, c) for r, row in enumerate(rows) for c, ch in enumerate(row) if ch == "S") for rows in FOUR]
    return mazes, starts


if __name__ == "__main__":
    mazes, starts = the_four()
    every = set(all_perfect_mazes(3))
    assert all(m in every for m in mazes) and len(set(mazes)) == 4, "these must be four different perfect mazes"
    fewest, program, looked = shortest_together(mazes, starts)
    assert all(run(m, s, program) == corner(m) for m, s in zip(mazes, starts))
    print(f"four of the 192 mazes, starts {starts}: the fewest letters that bring all four home together is {fewest}")
    print(f"  one such program: {program}   ({looked:,} positions looked at)")
