"""shortest_small.py: the SHORTEST program for a whole small family, by plain search.

usage: python3 shortest_small.py mazes 2 | bare 2 | bare 3 | loops 2

Breadth-first over where every Picobot (one on every cell of every shape) is.
Exact, and only feasible for the smallest families.
"""
import collections
import sys

from picobot import all_bare_shapes, all_mazes_with_loops, all_perfect_mazes, corner, draw, step

if __name__ == "__main__":
    kind, size = sys.argv[1], int(sys.argv[2])
    limit = int(sys.argv[3]) if len(sys.argv) > 3 else 3_000_000
    shapes = {"mazes": all_perfect_mazes, "loops": all_mazes_with_loops, "bare": all_bare_shapes}[kind](size)
    robots = [(shape, cell) for shape in shapes for cell in sorted(shape)]
    start = tuple(cell for _, cell in robots)
    goal = tuple(corner(shape) for shape, _ in robots)
    back = {start: None}
    queue = collections.deque([start])
    while queue and goal not in back and len(back) < limit:
        at = queue.popleft()
        for letter in "NEWS":
            there = tuple(step(shape, cell, letter) for (shape, _), cell in zip(robots, at))
            if there not in back:
                back[there] = (at, letter)
                queue.append(there)
    if goal not in back:
        print(f"{kind} {size}: not found within {limit:,} positions"); sys.exit(1)
    letters, at = [], goal
    while back[at]:
        at, letter = back[at]
        letters.append(letter)
    program = "".join(reversed(letters))
    print(f"{kind} {size}: {len(shapes)} shapes, {len(robots)} Picobots; a shortest program for all of them has "
          f"{len(program)} letters: {program}   ({len(back):,} positions looked at)")
    if len(shapes) <= 8:
        rows = [draw(s) for s in shapes]
        for r in range(len(rows[0])):
            print("    " + "   ".join(row[r] for row in rows))
