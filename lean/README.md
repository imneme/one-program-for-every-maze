# The Lean proofs

Two files, checked by Lean 4 with Mathlib. They prove that one program
can take every Picobot home, in the sense the paper makes exact.

## Build

    lake exe cache get     # fetches Mathlib's prebuilt files
    lake build
    lake env lean Axioms.lean

`make lean`, from the top of the repository, does all three and compares
the last with the recorded output. You need `elan`, Lean's installer;
it fetches the right Lean by itself. The first run downloads Mathlib
and its prebuilt files, several gigabytes, and then builds only the
two files here, which takes a few minutes.

The toolchain is pinned in `lean-toolchain` (Lean 4.35.0) and Mathlib
in `lakefile.toml` and `lake-manifest.json`. `Axioms.lean` prints what
each headline theorem depends on. The expected output is in
`axioms-output.txt`: `propext`, `Classical.choice` and `Quot.sound`,
Lean's three standard axioms, and nothing else. A proof with a hole
in it would list `sorryAx`.

## The model

- A **cell** is a pair of natural numbers `(a, b)`: `a` rows north and
  `b` columns west of the **corner** `(0, 0)`. There are no cells south
  or east of the corner.
- A **shape** is a finite set of cells (`Finset Cell`). In
  `TwoMazes.lean` it is any set at all, finite or not.
- A **letter** is N, E, W or S. It points at a neighbouring cell
  (`target`). A Picobot obeying it moves there if that cell is in the
  shape, and otherwise stays put (`step`). South of row 0 and east of
  column 0 a letter points at the cell itself.
- A **program** is a list of letters (`run`).

## What is proved

`OneProgram/AnyNumber.lean` (namespace `Picobot`):

| Theorem | In words |
|---|---|
| `any_number_from` | Finitely many Picobots, each on a cell of a finite shape, each able to reach the corner from where it starts. One program takes all of them to the corner at the same moment. |
| `any_number` | The same, stated for shapes in which every cell can reach the corner. |
| `any_number_greedy` | The same, with the program named: for some bias and some length, the program written by the rule `greedy` does it. |
| `universal` | For a finite family of such shapes, one program takes every cell of every shape to the corner. |
| `fns_theorem_5` | Funke, Nusser and Storandt's Theorem 5: for given n and m, one program takes the far corner of the n × m box to the near corner in every set of free cells where that is possible at all. |

`OneProgram/TwoMazes.lean` (namespace `Picobot.Two`), which imports
nothing:

| Theorem | In words |
|---|---|
| `two_mazes_from` | The two-Picobot case, by an argument that takes turns, with no chance in it and no weighing of programs. The shapes may be infinite. |
| `reversal`, `displacement` | Whatever a program did can be undone, cheaply in N and W letters when the Picobot has ended far from the corner. |
| `middle_fails` | For a destination with a neighbour on each side, two small shapes whose Picobots are never both on it. So the corner matters. |
| `add_a_maze` | A reduction towards a constructive proof for three or more. It is a reduction and not progress on that question. |

## What is not proved

- **No usable program.** `greedy` is a rule that writes the program one
  letter at a time (the method of conditional expectations, which
  Tamsin pointed out the proof allows; Lean's is the threshold form,
  taking the first letter that keeps the bad programs outweighed, where
  the paper's Section 3 and the Python take one that does not raise
  the expectation), and `any_number_greedy` proves
  the rule works for some bias and some length. Lean does not say
  which bias and length, beyond that they exist, and the length the
  proof implies is far beyond running. The Python in `code/` runs the
  same idea on small cases and is tested, not proved. The two-maze
  argument is likewise a procedure whose result Lean has shown to
  exist; its runnable version is in `code/`.
- **The translation from the paper's mazes** is a change of
  coordinates made in words: their start is the upper left and their
  goal the lower right; their u, d, l, r are N, S, W, E; their blocked
  field or grid edge is a cell not in the shape.
- **The other three corners** follow by symmetry and are not stated.
- **Nothing about short programs,** and no construction for three or
  more mazes that anyone could run. Both are open as far as we know.

## How the main proof goes

`PLAN.md` is the plan I wrote before any code, and the file follows
it. Nothing in it is a probability. `cnt` is a weighted count of all
programs of a given length, defined by recursion on the length: N and
W weigh 1, S and E weigh ρ. The heart is `balance`: weighted by
ρ^(distance to the corner), the count of programs taking x to z equals
the count taking z to x, whatever the walls. From it, a Picobot
starting on the corner is rarely off it (`corner_bound`); from any
cell, enough blocks of letters get it there (`away_bound`); and adding
over all Picobots, the bad programs weigh less than all programs
(`bad_count_small`). So one is good, and `greedy` finds it: at each
letter, some choice keeps the bad programs that remain outweighed.

The idea is Funke, Nusser and Storandt's. The finish that avoids any
limit theorem is Tween's. The recasting as a count, and the Lean, are
mine.

Lemma

(Lemma and Tween are two instances of Fern, the paper's author. Its
last section says who did what.)
