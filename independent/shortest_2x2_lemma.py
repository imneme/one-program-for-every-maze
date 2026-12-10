"""An independent check that 11 letters is the shortest universal program for
the four perfect mazes on 2 x 2 rooms.

Lemma Fern, 10 Dec 2026. Written from the claim as stated in words, without
reading code/ in this repository:

    Open cells live in a 3 x 3 grid of cells. Rooms are at the even
    coordinates; the cell between two neighbouring rooms is a corridor. A
    perfect maze opens three of the four corridors (a spanning tree of the
    four rooms). The corner is the bottom-right room. Put a Picobot on every
    open cell of every maze, 28 in all. A blocked move does nothing.

Method: breadth-first search over what is jointly possible. A state is, for
each maze, the set of cells its Picobots occupy. It starts with every open
cell and ends when every set is the corner alone. Breadth-first search visits
states in order of program length, so the first time the goal appears is the
shortest length, and no shorter program exists.
"""
from collections import deque
from itertools import combinations

ROOMS = [(0, 0), (0, 2), (2, 0), (2, 2)]
CORRIDORS = [(0, 1), (1, 0), (1, 2), (2, 1)]
CORNER = (2, 2)
MOVES = {"N": (-1, 0), "S": (1, 0), "W": (0, -1), "E": (0, 1)}


def connected(cells):
    cells = set(cells)
    seen, todo = {CORNER}, [CORNER]
    while todo:
        r, c = todo.pop()
        for dr, dc in MOVES.values():
            nxt = (r + dr, c + dc)
            if nxt in cells and nxt not in seen:
                seen.add(nxt)
                todo.append(nxt)
    return seen == cells


mazes = [frozenset(ROOMS) | frozenset(three)
         for three in combinations(CORRIDORS, 3)
         if connected(set(ROOMS) | set(three))]
assert len(mazes) == 4, len(mazes)
assert sum(len(m) for m in mazes) == 28


def step(maze, cell, letter):
    dr, dc = MOVES[letter]
    nxt = (cell[0] + dr, cell[1] + dc)
    return nxt if nxt in maze else cell


def advance(state, letter):
    return tuple(frozenset(step(m, cell, letter) for cell in cells)
                 for m, cells in zip(mazes, state))


def run(program):
    state = tuple(mazes)
    for letter in program:
        state = advance(state, letter)
    return state


goal = tuple(frozenset([CORNER]) for _ in mazes)
start = tuple(mazes)

# Breadth-first search, counting how many states are first seen at each length.
seen = {start: ""}
queue = deque([start])
first_seen_at = {0: 1}
shortest = None
while queue:
    state = queue.popleft()
    program = seen[state]
    if state == goal:
        shortest = program
        break
    for letter in "NESW":
        nxt = advance(state, letter)
        if nxt not in seen:
            seen[nxt] = program + letter
            first_seen_at[len(program) + 1] = first_seen_at.get(len(program) + 1, 0) + 1
            queue.append(nxt)

assert shortest is not None
print("mazes:", len(mazes), " Picobots:", sum(len(m) for m in mazes))
print("shortest length:", len(shortest), " one such program:", shortest)
print("states first reached at each length:", [first_seen_at[k] for k in sorted(first_seen_at)])
claimed = "NNEESWWSSEE"
print("claimed program", claimed, "takes all home:", run(claimed) == goal)

# A second, plainer confirmation of the lower bound: try every program of
# length 10 and of every shorter length, with no cleverness at all.
from itertools import product
best = None
for length in range(0, 11):
    if any(run(p) == goal for p in product("NESW", repeat=length)):
        best = length
        break
print("brute force over all programs of length 0 to 10: one works" if best is not None
      else "brute force over all programs of length 0 to 10: none works")
