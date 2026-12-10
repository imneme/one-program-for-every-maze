"""shorten.py: delete letters from a universal program for as long as it stays universal.

usage: python3 shorten.py [N] [IN] [OUT]    default: 3, ../data/universal-3x3.txt, ../data/universal-3x3-short.txt

Passes over the program, trying to delete each letter (and then each pair of
neighbouring letters); a deletion is kept if every cell of every perfect maze
on N x N rooms still ends on the corner. The result is not claimed shortest.
"""
import os
import sys

import numpy as np

from exhaustive import LETTERS, tables
from picobot import all_perfect_mazes

if __name__ == "__main__":
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 3
    here = os.path.dirname(os.path.abspath(__file__))
    src = sys.argv[2] if len(sys.argv) > 2 else os.path.join(here, "..", "data", "universal-3x3.txt")
    dst = sys.argv[3] if len(sys.argv) > 3 else os.path.join(here, "..", "data", "universal-3x3-short.txt")
    shapes = all_perfect_mazes(n)
    T, cols, home = tables(shapes)
    who = np.array([si for si, shape in enumerate(shapes) for _ in shape])
    start = np.array([r * cols + c for shape in shapes for (r, c) in sorted(shape)], np.uint8)

    def works(program):
        at = start
        for letter in program:
            at = T[LETTERS.index(letter)][who, at]
        return bool((at == home).all())

    with open(src) as f:
        program = f.read().strip()
    assert works(program)
    print(f"start: {len(program)} letters", flush=True)
    changed = True
    while changed:
        changed = False
        for width in (2, 1):
            i = 0
            while i + width <= len(program):
                shorter = program[:i] + program[i + width:]
                if works(shorter):
                    program = shorter
                    changed = True
                else:
                    i += 1
        print(f"  after a pass: {len(program)} letters", flush=True)
    with open(dst, "w") as f:
        f.write(program + "\n")
    print(f"kept {len(program)} letters ({sum(c in 'NW' for c in program)} of them N or W): {dst}")
