"""exhaustive.py: is it true for EVERY member of a small family at once?

For each shape X in the family and each cell x of X, search for a program that
takes x to the corner in X and takes the corner back to the corner in every
shape of the family. (By the three equivalent forms in the paper, that is the
theorem for the family: any number of its members, any starts.)

usage: python3 exhaustive.py mazes N       every perfect maze on N x N rooms (N = 2, 3)
       python3 exhaustive.py loops N       every maze on N x N rooms, loops allowed
       python3 exhaustive.py bare K        every connected shape in a K x K square (K = 2, 3, 4)
  add  --universal FILE   to also build one program for every cell of every shape and save it

The search is A*. Its estimate of the moves still needed is exact for every
pair (this shape, one other), computed first, and the search takes the worst
pair. Needs numpy.
"""
import heapq
import sys
import time

import numpy as np

from picobot import STEP, all_bare_shapes, all_mazes_with_loops, all_perfect_mazes, corner

LETTERS = "NEWS"
FAR = 255


def tables(shapes):
    """T[letter, shape, cell] -> cell, with cells numbered row * width + column."""
    rows = max(corner(s)[0] for s in shapes) + 1
    cols = max(corner(s)[1] for s in shapes) + 1
    T = np.zeros((4, len(shapes), rows * cols), np.uint8)
    T[:] = np.arange(rows * cols, dtype=np.uint8)[None, None, :]
    for li, letter in enumerate(LETTERS):
        dr, dc = STEP[letter]
        for si, shape in enumerate(shapes):
            for (r, c) in shape:
                if (r + dr, c + dc) in shape:
                    T[li, si, r * cols + c] = (r + dr) * cols + (c + dc)
    return T, cols, (rows - 1) * cols + (cols - 1)


def pair_distances(T, si, home):
    """D[b, x, y]: fewest letters taking x home in shape si and y home in shape b, together."""
    count, cells = T.shape[1], T.shape[2]
    D = np.full((count, cells, cells), FAR, np.uint8)
    D[:, home, home] = 0
    b = np.arange(count)[:, None, None]
    while True:
        best = D.copy()
        for li in range(4):
            via = D[b, T[li, si][None, :, None], T[li][:, None, :]]
            best = np.minimum(best, np.where(via < FAR - 1, via + 1, FAR).astype(np.uint8))
        if (best == D).all():
            return D
        D = best


def corner_fixing_program(T, D, si, x, home, limit=2_000_000):
    """A shortest program taking x home in shape si and the corner home everywhere; None if the search gives up."""
    count = T.shape[1]
    b = np.arange(count)
    ghosts = np.full(count, home, np.uint8)
    start = (x, ghosts.tobytes())
    best = {start: 0}
    back = {}
    heap = [(int(D[b, x, ghosts].max()), 0, x, start[1])]
    looked = 0
    while heap:
        estimate, done, here, packed = heapq.heappop(heap)
        if best[(here, packed)] < done:
            continue
        if estimate == done:
            letters = []
            key = (here, packed)
            while key in back:
                key, letter = back[key]
                letters.append(letter)
            return "".join(reversed(letters))
        looked += 1
        if looked > limit:
            return None
        ghosts = np.frombuffer(packed, np.uint8)
        for li, letter in enumerate(LETTERS):
            there = int(T[li, si][here])
            moved = T[li][b, ghosts]
            key = (there, moved.tobytes())
            if key == (here, packed):
                continue
            if done + 1 < best.get(key, 1 << 30):
                left = int(D[b, there, moved].max())
                if left >= FAR:
                    continue
                best[key] = done + 1
                back[key] = ((here, packed), letter)
                heapq.heappush(heap, (done + 1 + left, done + 1, there, key[1]))
    return "impossible"


def main():
    kind, size = sys.argv[1], int(sys.argv[2])
    save = sys.argv[sys.argv.index("--universal") + 1] if "--universal" in sys.argv else None
    shapes = {"mazes": all_perfect_mazes, "loops": all_mazes_with_loops, "bare": all_bare_shapes}[kind](size)
    T, cols, home = tables(shapes)
    began = time.time()
    programs = {}
    longest, unresolved, impossible = "", 0, 0
    for si, shape in enumerate(shapes):
        D = pair_distances(T, si, home)
        for (r, c) in sorted(shape):
            found = corner_fixing_program(T, D, si, r * cols + c, home)
            if found is None:
                unresolved += 1
            elif found == "impossible":
                impossible += 1
                print("IMPOSSIBLE:", sorted(shape), (r, c), flush=True)
            else:
                programs[(si, r * cols + c)] = found
                if len(found) > len(longest):
                    longest = found
    cells = sum(len(s) for s in shapes)
    print(f"{kind} {size}: {len(shapes)} shapes, {cells} cells; home {len(programs)}, unresolved {unresolved}, "
          f"impossible {impossible}; longest shortest program {len(longest)} ({longest}); {time.time() - began:.0f} s")
    if save and not unresolved and not impossible:
        # one program for everything: keep appending the shortest program that brings one more Picobot home
        who = np.array([si for si, shape in enumerate(shapes) for _ in shape])
        at = np.array([r * cols + c for shape in shapes for (r, c) in sorted(shape)], np.uint8)
        whole = ""
        while (at != home).any():
            away = np.flatnonzero(at != home)
            i = min(away, key=lambda j: len(programs[(int(who[j]), int(at[j]))]))
            piece = programs[(int(who[i]), int(at[i]))]
            for letter in piece:
                at = T[LETTERS.index(letter)][who, at]
            whole += piece
        open(save, "w").write(whole + "\n")
        print(f"one program for every cell of every shape: {len(whole)} letters, saved to {save}")


if __name__ == "__main__":
    main()
