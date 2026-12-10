"""check_universal.py: check a program against EVERY perfect maze of a size.

usage: python3 check_universal.py [N] [FILE]     default: 3 and ../data/universal-3x3.txt

For each of the perfect mazes on N x N rooms, and each open cell of it, run the
program from that cell and see whether it ends on the corner.
"""
import os
import sys

from picobot import all_perfect_mazes, corner, run


def misses(mazes, program):
    return [(m, cell) for m in mazes for cell in sorted(m) if run(m, cell, program) != corner(m)]


if __name__ == "__main__":
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 3
    path = sys.argv[2] if len(sys.argv) > 2 else os.path.join(os.path.dirname(__file__), "..", "data", "universal-3x3.txt")
    program = open(path).read().strip()
    mazes = all_perfect_mazes(n)
    cells = sum(len(m) for m in mazes)
    bad = misses(mazes, program)
    print(f"{len(program)} letters ({sum(c in 'NW' for c in program)} of them N or W), "
          f"{len(mazes)} mazes, {cells} starting cells, {len(bad)} misses")
    sys.exit(1 if bad else 0)
