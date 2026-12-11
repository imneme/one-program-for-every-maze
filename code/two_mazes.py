"""two_mazes.py: one program for any two mazes, built by taking turns.

Take one Picobot home by a way with the fewest N/W letters. The other one is
moved by the same letters. Then take the other one home the same way, and so
on. Each round, the Picobot that was standing on the corner has been knocked
off it by a program with j letters from N and W, and so (the displacement
lemma) can get home with at most j - 1 of them. The counts fall every round,
so it stops, and when it stops both are home.

usage: python3 two_mazes.py                     a demonstration on two random 12 x 12 mazes
       python3 two_mazes.py N SEED              the same on N x N rooms
       python3 two_mazes.py --trials COUNT N SEED   how many rounds COUNT random pairs need

The paper's example is `two_mazes.py 8 160`, and its trial is
`two_mazes.py --trials 2000 8 0`.
"""
import random
import sys

from picobot import corner, random_perfect_maze, route, run


def take_turns(first, start1, second, start2):
    """-> (the program, the N/W count of each round's way home)."""
    shapes = (first, second)
    at = [start1, start2]
    program, counts = "", []
    turn = 0
    while at[0] != corner(first) or at[1] != corner(second):
        if at[turn] == corner(shapes[turn]):
            turn = 1 - turn
        found = route(shapes[turn], at[turn])
        if found is None:
            raise ValueError("a Picobot cannot reach its corner at all")
        nw, way = found
        at = [run(shapes[i], at[i], way) for i in (0, 1)]
        program += way
        counts.append(nw)
        turn = 1 - turn
    return program, counts


def falling(counts):
    """After the first round, every count is strictly less than the one before."""
    return all(b < a for a, b in zip(counts[1:], counts[2:]))


def trials(count, n, seed):
    """Rounds needed by `count` random pairs of n x n-room mazes -> {rounds: how many pairs}."""
    rng = random.Random(seed)
    tally = {}
    for _ in range(count):
        one, two = random_perfect_maze(n, rng), random_perfect_maze(n, rng)
        a, b = rng.choice(sorted(one)), rng.choice(sorted(two))
        program, counts = take_turns(one, a, two, b)
        assert run(one, a, program) == corner(one) and run(two, b, program) == corner(two) and falling(counts)
        tally[len(counts)] = tally.get(len(counts), 0) + 1
    return dict(sorted(tally.items()))


if __name__ == "__main__":
    if len(sys.argv) > 1 and sys.argv[1] == "--trials":
        count, n, seed = (int(v) for v in sys.argv[2:5])
        print(f"{count} random pairs of mazes on {n} x {n} rooms (seed {seed}); rounds needed: {trials(count, n, seed)}")
        sys.exit(0)
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 12
    seed = int(sys.argv[2]) if len(sys.argv) > 2 else 5
    rng = random.Random(seed)
    one, two = random_perfect_maze(n, rng), random_perfect_maze(n, rng)
    a, b = rng.choice(sorted(one)), rng.choice(sorted(two))
    program, counts = take_turns(one, a, two, b)
    assert run(one, a, program) == corner(one) and run(two, b, program) == corner(two)
    print(f"two random perfect mazes on {n} x {n} rooms, Picobots on {a} and {b}")
    print(f"rounds: {len(counts)};  N/W letters in each round's way home: {counts}")
    print(f"one program of {len(program)} letters takes both home:")
    print(program if len(program) <= 400 else program[:200] + " ... " + program[-100:])
