"""picobot.py: the model, and nothing else.

A cell is (row, column); rows grow to the south and columns to the east.
A *shape* is a frozenset of cells. Its *corner* is the cell with the largest
row and the largest column, and a shape is only a shape if that cell is in it
(so no cell lies south or east of the corner).

A Picobot on a cell obeys one letter at a time, N, E, W or S. If the cell it is
told to move to is in the shape it moves there; otherwise it bumps and stays.
A *program* is a string of letters, with no conditions at all.
"""
import heapq
import itertools
import random

STEP = {"N": (-1, 0), "E": (0, 1), "W": (0, -1), "S": (1, 0)}


def corner(shape):
    """The south-east corner cell; raises if the shape does not contain it."""
    c = (max(r for r, _ in shape), max(c for _, c in shape))
    if c not in shape:
        raise ValueError("not a shape: its south-east corner cell is missing")
    return c


def step(shape, cell, letter):
    dr, dc = STEP[letter]
    target = (cell[0] + dr, cell[1] + dc)
    return target if target in shape else cell


def run(shape, cell, program):
    """Where a Picobot starting on `cell` is after obeying `program`."""
    for letter in program:
        cell = step(shape, cell, letter)
    return cell


def route(shape, cell):
    """A way home with the fewest N/W letters, and among those the fewest letters.

    Returns (number of N/W letters, the program), or None if the corner cannot
    be reached from `cell`. The Picobot never bumps on this program.
    """
    home = corner(shape)
    best = {cell: (0, 0)}
    back = {}
    heap = [(0, 0, cell)]
    while heap:
        nw, length, here = heapq.heappop(heap)
        if best[here] < (nw, length):
            continue
        if here == home:
            letters = []
            while here in back:
                here, letter = back[here]
                letters.append(letter)
            return nw, "".join(reversed(letters))
        for letter in "SENW":
            there = step(shape, here, letter)
            if there == here:
                continue
            cost = (nw + (letter in "NW"), length + 1)
            if cost < best.get(there, (1 << 60, 0)):
                best[there] = cost
                back[there] = (here, letter)
                heapq.heappush(heap, (cost[0], cost[1], there))
    return None


def detour(shape, cell):
    """The fewest N/W steps on any way home (nu in the paper)."""
    found = route(shape, cell)
    return None if found is None else found[0]


# ---- families of shapes -------------------------------------------------

def maze_from_passages(n, passages):
    """Open cells of a maze on n x n rooms. Rooms sit on even coordinates and
    a passage between two neighbouring rooms is the cell between them."""
    cells = {(2 * r, 2 * c) for r in range(n) for c in range(n)}
    for (r1, c1), (r2, c2) in passages:
        cells.add((r1 + r2, c1 + c2))
    return frozenset(cells)


def room_edges(n):
    return ([((r, c), (r, c + 1)) for r in range(n) for c in range(n - 1)] +
            [((r, c), (r + 1, c)) for r in range(n - 1) for c in range(n)])


def all_perfect_mazes(n):
    """Every perfect maze on n x n rooms: every spanning tree of the grid of
    rooms. 4 of them for n = 2, 192 for n = 3, 100,352 for n = 4."""
    edges = room_edges(n)
    out = []
    for pick in itertools.combinations(edges, n * n - 1):
        parent = {}

        def find(v):
            while parent.setdefault(v, v) != v:
                parent[v] = parent[parent[v]]
                v = parent[v]
            return v

        for a, b in pick:
            a, b = find(a), find(b)
            if a == b:
                break
            parent[a] = b
        else:
            out.append(maze_from_passages(n, pick))
    return out


def all_mazes_with_loops(n):
    """Every maze on n x n rooms in which all rooms are joined, loops allowed:
    5 for n = 2, 431 for n = 3. (The perfect mazes are the ones with no loop.)"""
    edges = room_edges(n)
    out = []
    for mask in range(1 << len(edges)):
        pick = [e for i, e in enumerate(edges) if mask >> i & 1]
        if len(pick) < n * n - 1:
            continue
        near = {}
        for a, b in pick:
            near.setdefault(a, []).append(b)
            near.setdefault(b, []).append(a)
        seen = {(0, 0)}
        stack = [(0, 0)]
        while stack:
            for v in near.get(stack.pop(), ()):
                if v not in seen:
                    seen.add(v)
                    stack.append(v)
        if len(seen) == n * n:
            out.append(maze_from_passages(n, pick))
    return out


def random_perfect_maze(n, rng=random):
    """A random perfect maze on n x n rooms (a random spanning tree)."""
    edges = room_edges(n)
    rng.shuffle(edges)
    parent = {}

    def find(v):
        while parent.setdefault(v, v) != v:
            parent[v] = parent[parent[v]]
            v = parent[v]
        return v

    pick = []
    for a, b in edges:
        if find(a) != find(b):
            parent[find(a)] = find(b)
            pick.append((a, b))
    return maze_from_passages(n, pick)


def all_bare_shapes(k):
    """Every connected set of cells in a k x k square that contains the
    south-east cell: 7 for k = 2, 101 for k = 3, 5,293 for k = 4."""
    home = (k - 1, k - 1)
    out = []
    for mask in range(1 << (k * k)):
        if not mask >> (k * k - 1) & 1:
            continue
        cells = {(i // k, i % k) for i in range(k * k) if mask >> i & 1}
        seen = {home}
        stack = [home]
        while stack:
            r, c = stack.pop()
            for dr, dc in STEP.values():
                v = (r + dr, c + dc)
                if v in cells and v not in seen:
                    seen.add(v)
                    stack.append(v)
        if len(seen) == len(cells):
            out.append(frozenset(cells))
    return out


def draw(shape, marks=None):
    """The shape as lines of text: '.' open, '#' not, and any marks given."""
    marks = marks or {}
    home = corner(shape)
    return ["".join(marks.get((r, c), "." if (r, c) in shape else "#")
                    for c in range(home[1] + 1)) for r in range(home[0] + 1)]


def read(lines):
    """A shape from text drawn like draw(): every character but '#' is open."""
    return frozenset((r, c) for r, line in enumerate(lines)
                     for c, ch in enumerate(line) if ch != "#")
