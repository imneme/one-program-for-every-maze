/-
  Two mazes, one program.

  Lemma, 10 December 2026. A Lean 4 proof (core Lean, nothing imported) of
  the two-maze theorem of the paper in this repository (its Section 4). The
  argument is Tween's. The conjecture is Plumb's.

  What is proved, in words: take two shapes that share a corner, with every
  cell of each lying weakly north and west of that corner, and such that a
  Picobot on any open cell could get to the corner by itself. Put one Picobot
  on any open cell of each. Then one program, obeyed by both at once, with a
  blocked move doing nothing, leaves both on the corner.

  Lemma, Tween and Plumb are instances of Fern; see the paper's section on
  authorship.
-/

namespace Picobot.Two

/-- A cell, by how many rows it is north of the corner and how many columns
west of it. The corner is `(0, 0)`. There are no cells south or east of the
corner: that is what the natural numbers are doing here. -/
abbrev Cell := Nat × Nat

/-- The corner, where every Picobot is to end. -/
def corner : Cell := (0, 0)

/-- The four letters of a program. -/
inductive Dir where
  | N | E | W | S
  deriving DecidableEq, Repr

/-- A shape says which cells are open. It may be any set of cells at all:
finite or not, connected or not, with loops or without. -/
abbrev Shape := Cell → Bool

/-- The cell a letter points to. South of row 0 and east of column 0 there is
nothing, and the subtraction stops at 0, so there the letter points at the
cell itself. -/
def target : Dir → Cell → Cell
  | .N, (a, b) => (a + 1, b)
  | .S, (a, b) => (a - 1, b)
  | .W, (a, b) => (a, b + 1)
  | .E, (a, b) => (a, b - 1)

/-- One letter obeyed in a shape: move if the cell pointed to is open,
otherwise stay put. -/
def step (Y : Shape) (d : Dir) (x : Cell) : Cell :=
  if Y (target d x) then target d x else x

/-- A whole program obeyed in a shape, letter by letter. -/
def run (Y : Shape) : List Dir → Cell → Cell
  | [], x => x
  | d :: w, x => run Y w (step Y d x)

/-- How many letters of a program are N or W: the ones that point away from
the corner. -/
def nw : List Dir → Nat
  | [] => 0
  | .N :: w => nw w + 1
  | .W :: w => nw w + 1
  | .S :: w => nw w
  | .E :: w => nw w

/-- Grid distance to the corner: rows plus columns. -/
def dist (x : Cell) : Nat := x.1 + x.2

/-- Every open cell can be taken to the corner by some program of its own. -/
def Homing (Y : Shape) : Prop :=
  ∀ x, Y x = true → ∃ w, run Y w x = corner

/-! ### Small facts about running programs -/

theorem run_append (Y : Shape) (u v : List Dir) (x : Cell) :
    run Y (u ++ v) x = run Y v (run Y u x) := by
  induction u generalizing x with
  | nil => rfl
  | cons d u ih => exact ih (step Y d x)

theorem nw_append (u v : List Dir) : nw (u ++ v) = nw u + nw v := by
  induction u with
  | nil => simp [nw]
  | cons d u ih => cases d <;> simp [nw, ih] <;> omega

/-- A Picobot never leaves its shape. -/
theorem step_open (Y : Shape) (d : Dir) (x : Cell) (hx : Y x = true) :
    Y (step Y d x) = true := by
  unfold step
  split
  · assumption
  · exact hx

theorem run_open (Y : Shape) (w : List Dir) (x : Cell) (hx : Y x = true) :
    Y (run Y w x) = true := by
  induction w generalizing x with
  | nil => exact hx
  | cons d w ih => exact ih (step Y d x) (step_open Y d x hx)

theorem dist_eq_zero {x : Cell} (h : dist x = 0) : x = corner := by
  obtain ⟨a, b⟩ := x
  simp [dist] at h
  simp [corner, h.1, h.2]

/-! ### The reversal lemma

Whatever a program did to a Picobot, it can be undone, and the undoing is
cheap in N and W letters when the Picobot has ended up far from the corner.
Tween's "displacement lemma" is the case where the Picobot started on the
corner. -/

theorem reversal (Y : Shape) (w : List Dir) (x : Cell) (hx : Y x = true) :
    ∃ v, run Y v (run Y w x) = x ∧ nw v + dist (run Y w x) ≤ nw w + dist x := by
  induction w generalizing x with
  | nil => exact ⟨[], rfl, by simp [run, nw]⟩
  | cons d w ih =>
    obtain ⟨v, hv, hn⟩ := ih (step Y d x) (step_open Y d x hx)
    -- `v` takes the Picobot back to where it stood after the first letter.
    by_cases hopen : Y (target d x) = true
    · -- The first letter pointed at an open cell.
      have hs : step Y d x = target d x := by simp [step, hopen]
      obtain ⟨a, b⟩ := x
      cases d with
      | N =>
        refine ⟨v ++ [Dir.S], ?_, ?_⟩
        · rw [run_append]; show run Y [Dir.S] (run Y v (run Y w (step Y Dir.N (a, b)))) = (a, b)
          rw [hv, hs]; simp [run, step, target, hx]
        · rw [nw_append]; show nw v + nw [Dir.S] + dist (run Y w (step Y Dir.N (a, b))) ≤ _
          rw [hs] at hn ⊢; simp [nw, dist, target] at hn ⊢; omega
      | W =>
        refine ⟨v ++ [Dir.E], ?_, ?_⟩
        · rw [run_append]; show run Y [Dir.E] (run Y v (run Y w (step Y Dir.W (a, b)))) = (a, b)
          rw [hv, hs]; simp [run, step, target, hx]
        · rw [nw_append]; show nw v + nw [Dir.E] + dist (run Y w (step Y Dir.W (a, b))) ≤ _
          rw [hs] at hn ⊢; simp [nw, dist, target] at hn ⊢; omega
      | S =>
        cases a with
        | zero =>
          -- Already in row 0: the letter pointed at the cell itself.
          refine ⟨v, ?_, ?_⟩
          · show run Y v (run Y w (step Y Dir.S (0, b))) = (0, b)
            rw [hs] at hv ⊢; simpa [target] using hv
          · show nw v + dist (run Y w (step Y Dir.S (0, b))) ≤ _
            rw [hs] at hn ⊢; simp [nw, dist, target] at hn ⊢; omega
        | succ a =>
          refine ⟨v ++ [Dir.N], ?_, ?_⟩
          · rw [run_append]; show run Y [Dir.N] (run Y v (run Y w (step Y Dir.S (a + 1, b)))) = (a + 1, b)
            rw [hv, hs]; simp [run, step, target, hx]
          · rw [nw_append]; show nw v + nw [Dir.N] + dist (run Y w (step Y Dir.S (a + 1, b))) ≤ _
            rw [hs] at hn ⊢; simp [nw, dist, target] at hn ⊢; omega
      | E =>
        cases b with
        | zero =>
          refine ⟨v, ?_, ?_⟩
          · show run Y v (run Y w (step Y Dir.E (a, 0))) = (a, 0)
            rw [hs] at hv ⊢; simpa [target] using hv
          · show nw v + dist (run Y w (step Y Dir.E (a, 0))) ≤ _
            rw [hs] at hn ⊢; simp [nw, dist, target] at hn ⊢; omega
        | succ b =>
          refine ⟨v ++ [Dir.W], ?_, ?_⟩
          · rw [run_append]; show run Y [Dir.W] (run Y v (run Y w (step Y Dir.E (a, b + 1)))) = (a, b + 1)
            rw [hv, hs]; simp [run, step, target, hx]
          · rw [nw_append]; show nw v + nw [Dir.W] + dist (run Y w (step Y Dir.E (a, b + 1))) ≤ _
            rw [hs] at hn ⊢; simp [nw, dist, target] at hn ⊢; omega
    · -- The first letter was blocked: the Picobot did not move.
      have hs : step Y d x = x := by simp [step, hopen]
      refine ⟨v, ?_, ?_⟩
      · show run Y v (run Y w (step Y d x)) = x
        rw [hs] at hv ⊢; exact hv
      · show nw v + dist (run Y w (step Y d x)) ≤ nw (d :: w) + dist x
        rw [hs] at hn ⊢
        have : nw w ≤ nw (d :: w) := by cases d <;> simp [nw]
        omega

/-- Tween's displacement lemma. A Picobot knocked off the corner by a program
with `j` letters from N and W can get home with at most `j - 1` of them. -/
theorem displacement (Y : Shape) (w : List Dir) (h0 : Y corner = true)
    (hne : run Y w corner ≠ corner) :
    ∃ v, run Y v (run Y w corner) = corner ∧ nw v + 1 ≤ nw w := by
  obtain ⟨v, hv, hn⟩ := reversal Y w corner h0
  refine ⟨v, hv, ?_⟩
  have hpos : 0 < dist (run Y w corner) := by
    apply Nat.pos_of_ne_zero
    intro h
    exact hne (dist_eq_zero h)
  simp [dist, corner] at hn hpos ⊢
  omega

/-! ### One Picobot home, the other anywhere

The heart of it. If one Picobot is on its corner and the other can get home
with at most `m` letters from N and W, one program brings both home. Sending
the second one home knocks the first off its corner, but the first can then
get home with fewer, so the two swap roles and the count falls. -/

theorem one_home (m : Nat) :
    ∀ (X Y : Shape) (y : Cell), X corner = true → Y y = true →
      (∃ v, run Y v y = corner ∧ nw v ≤ m) →
      ∃ w, run X w corner = corner ∧ run Y w y = corner := by
  induction m with
  | zero =>
    intro X Y y hX0 hy ⟨v, hv, hm⟩
    by_cases hback : run X v corner = corner
    · exact ⟨v, hback, hv⟩
    · obtain ⟨u, _, hu⟩ := displacement X v hX0 hback
      omega
  | succ m ih =>
    intro X Y y hX0 hy ⟨v, hv, hm⟩
    by_cases hback : run X v corner = corner
    · exact ⟨v, hback, hv⟩
    · -- `v` took Y's Picobot home and knocked X's off its corner.
      obtain ⟨u, hu, hun⟩ := displacement X v hX0 hback
      have hY0 : Y corner = true := by
        have := run_open Y v y hy
        rwa [hv] at this
      have hx' : X (run X v corner) = true := run_open X v corner hX0
      -- Swap roles: now Y's is home, and X's needs at most `m`.
      obtain ⟨w', hw'Y, hw'X⟩ :=
        ih Y X (run X v corner) hY0 hx' ⟨u, hu, by omega⟩
      refine ⟨v ++ w', ?_, ?_⟩
      · rw [run_append]; exact hw'X
      · rw [run_append, hv]; exact hw'Y

/-! ### The theorem -/

/-- **Two mazes, one program.** For any two shapes in which every open cell
can reach the corner, and any open cell of each, one program takes both
Picobots to the corner at the same moment. -/
theorem two_mazes (X Y : Shape) (hX : Homing X) (hY : Homing Y)
    (x y : Cell) (hx : X x = true) (hy : Y y = true) :
    ∃ w, run X w x = corner ∧ run Y w y = corner := by
  -- First take X's Picobot home, and see where Y's ends up.
  obtain ⟨u, hu⟩ := hX x hx
  have hy' : Y (run Y u y) = true := run_open Y u y hy
  obtain ⟨v, hv⟩ := hY (run Y u y) hy'
  have hX0 : X corner = true := by
    have := run_open X u x hx
    rwa [hu] at this
  obtain ⟨w, hwX, hwY⟩ := one_home (nw v) X Y (run Y u y) hX0 hy' ⟨v, hv, Nat.le_refl _⟩
  refine ⟨u ++ w, ?_, ?_⟩
  · rw [run_append, hu]; exact hwX
  · rw [run_append]; exact hwY

/-- **The same, asking less.** Nothing need be known about the rest of either
shape: it is enough that each Picobot, from where it stands, could get home by
itself. This is the paper's "feasible", for any starting cell. -/
theorem two_mazes_from (X Y : Shape) (x y : Cell) (hx : X x = true) (hy : Y y = true)
    (hxh : ∃ u, run X u x = corner) (hyh : ∃ v, run Y v y = corner) :
    ∃ w, run X w x = corner ∧ run Y w y = corner := by
  obtain ⟨u, hu⟩ := hxh
  obtain ⟨v, hv⟩ := hyh
  -- After `u`, Y's Picobot can still get home: undo `u`, then go as before.
  have hy' : Y (run Y u y) = true := run_open Y u y hy
  obtain ⟨b, hb, _⟩ := reversal Y u y hy
  have hbv : run Y (b ++ v) (run Y u y) = corner := by rw [run_append, hb]; exact hv
  have hX0 : X corner = true := by
    have := run_open X u x hx
    rwa [hu] at this
  obtain ⟨w, hwX, hwY⟩ :=
    one_home (nw (b ++ v)) X Y (run Y u y) hX0 hy' ⟨b ++ v, hbv, Nat.le_refl _⟩
  refine ⟨u ++ w, ?_, ?_⟩
  · rw [run_append, hu]; exact hwX
  · rw [run_append]; exact hwY

/-! ### The hypothesis, said the other way

`Homing` is stated with programs. It is the same as saying that every open
cell is joined to the corner by a chain of open cells, each next to the last:
the ordinary meaning of "the corner can be reached". -/

/-- `Joined Y x`: there is a chain of open neighbouring cells leading from `x`
to the corner. The cells after `x` in the chain are open; the predicate says
nothing about `x` itself, nor about the corner when `x` is the corner. Every
theorem that uses it also assumes `x` is open. -/
inductive Joined (Y : Shape) : Cell → Prop where
  | home : Joined Y corner
  | move (d : Dir) (x : Cell) :
      Y (target d x) = true → Joined Y (target d x) → Joined Y x

theorem joined_of_run (Y : Shape) (w : List Dir) (x : Cell)
    (h : run Y w x = corner) : Joined Y x := by
  induction w generalizing x with
  | nil => simp [run] at h; subst h; exact Joined.home
  | cons d w ih =>
    have hj : Joined Y (step Y d x) := ih (step Y d x) h
    by_cases hopen : Y (target d x) = true
    · have hs : step Y d x = target d x := by simp [step, hopen]
      rw [hs] at hj
      exact Joined.move d x hopen hj
    · have hs : step Y d x = x := by simp [step, hopen]
      rwa [hs] at hj

theorem run_of_joined (Y : Shape) (x : Cell) (h : Joined Y x) :
    ∃ w, run Y w x = corner := by
  induction h with
  | home => exact ⟨[], rfl⟩
  | move d x hopen _ ih =>
    obtain ⟨w, hw⟩ := ih
    refine ⟨d :: w, ?_⟩
    show run Y w (step Y d x) = corner
    have hs : step Y d x = target d x := by simp [step, hopen]
    rw [hs]; exact hw

theorem homing_iff_joined (Y : Shape) :
    Homing Y ↔ ∀ x, Y x = true → Joined Y x := by
  constructor
  · intro h x hx
    obtain ⟨w, hw⟩ := h x hx
    exact joined_of_run Y w x hw
  · intro h x hx
    exact run_of_joined Y x (h x hx)

/-- The theorem again, with the hypothesis as chains of open cells. -/
theorem two_mazes' (X Y : Shape)
    (hX : ∀ x, X x = true → Joined X x) (hY : ∀ y, Y y = true → Joined Y y)
    (x y : Cell) (hx : X x = true) (hy : Y y = true) :
    ∃ w, run X w x = corner ∧ run Y w y = corner :=
  two_mazes X Y ((homing_iff_joined X).mpr hX) ((homing_iff_joined Y).mpr hY) x y hx hy

/-! ### A remark towards three or more (a reduction, not a solution)

A program made only of S and E letters never moves a Picobot off the corner.
So if a program `U` already takes every cell of every shape in a family home,
one more shape `Z` can be added as soon as `U` takes *some* cell of `Z` to a
cell from which S and E letters alone lead home. Whether such a `U` always
exists is exactly what is not known here. -/

theorem south_east_fixes_corner (Y : Shape) (s : List Dir) (hs : nw s = 0) :
    run Y s corner = corner := by
  induction s with
  | nil => rfl
  | cons d s ih =>
    cases d with
    | N => simp [nw] at hs
    | W => simp [nw] at hs
    | S =>
      have : step Y Dir.S corner = corner := by simp [step, target, corner]
      show run Y s (step Y Dir.S corner) = corner
      rw [this]; exact ih (by simpa [nw] using hs)
    | E =>
      have : step Y Dir.E corner = corner := by simp [step, target, corner]
      show run Y s (step Y Dir.E corner) = corner
      rw [this]; exact ih (by simpa [nw] using hs)

/-- Every open cell of a homing shape can be reached from the corner. -/
theorem from_corner (Y : Shape) (hY : Homing Y) (x : Cell) (hx : Y x = true) :
    ∃ v, run Y v corner = x := by
  obtain ⟨w, hw⟩ := hY x hx
  obtain ⟨v, hv, _⟩ := reversal Y w x hx
  rw [hw] at hv
  exact ⟨v, hv⟩

theorem add_a_maze {ι : Type} (F : ι → Shape) (U : List Dir)
    (hU : ∀ i x, F i x = true → run (F i) U x = corner)
    (Z : Shape) (hZ : Homing Z)
    (zs : Cell) (hzs : Z zs = true)
    (s : List Dir) (hs : nw s = 0) (hsz : run Z s (run Z U zs) = corner)
    (start : ι → Cell) (hstart : ∀ i, F i (start i) = true)
    (z : Cell) (hz : Z z = true) :
    ∃ w, (∀ i, run (F i) w (start i) = corner) ∧ run Z w z = corner := by
  -- Drive Z's Picobot to the good cell: home first, then out to it.
  obtain ⟨a, ha⟩ := hZ z hz
  obtain ⟨b, hb⟩ := from_corner Z hZ zs hzs
  refine ⟨(a ++ b) ++ U ++ s, ?_, ?_⟩
  · intro i
    rw [run_append, run_append]
    have hopen : F i (run (F i) (a ++ b) (start i)) = true :=
      run_open (F i) (a ++ b) (start i) (hstart i)
    rw [hU i _ hopen]
    exact south_east_fixes_corner (F i) s hs
  · rw [run_append, run_append, run_append, ha, hb]
    exact hsz

/-! ### A small pair, to see that the definitions mean what they say

Two three-cell shapes, bent opposite ways:

    X:  (1,1) (1,0)        Y:  (1,1)
              (0,0)            (0,1) (0,0)

(rows north of the corner, columns west of it; the corner is at the bottom
right of each). -/

def exX : Shape := fun c => c == (0, 0) || c == (1, 0) || c == (1, 1)
def exY : Shape := fun c => c == (0, 0) || c == (0, 1) || c == (1, 1)

/-- From the far cell of each, E S E takes both home: X's Picobot goes east
then south and ignores the last E; Y's ignores the first E, goes south, then
east. -/
example : run exX [Dir.E, Dir.S, Dir.E] (1, 1) = corner ∧
          run exY [Dir.E, Dir.S, Dir.E] (1, 1) = corner := by decide

/-- E S alone is not enough: Y's Picobot is left one cell short. -/
example : run exY [Dir.E, Dir.S] (1, 1) = (0, 1) := by decide

theorem exX_joined : ∀ x, exX x = true → Joined exX x := by
  have h0 : Joined exX (0, 0) := Joined.home
  have h1 : Joined exX (1, 0) := Joined.move Dir.S (1, 0) (by decide) h0
  have h2 : Joined exX (1, 1) := Joined.move Dir.E (1, 1) (by decide) h1
  intro ⟨a, b⟩ h
  simp [exX] at h
  rcases h with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩
  · exact h0
  · exact h1
  · exact h2

theorem exY_joined : ∀ y, exY y = true → Joined exY y := by
  have h0 : Joined exY (0, 0) := Joined.home
  have h1 : Joined exY (0, 1) := Joined.move Dir.E (0, 1) (by decide) h0
  have h2 : Joined exY (1, 1) := Joined.move Dir.S (1, 1) (by decide) h1
  intro ⟨a, b⟩ h
  simp [exY] at h
  rcases h with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩
  · exact h0
  · exact h1
  · exact h2

/-- So the theorem's hypotheses can be met: it is not true only because
nothing satisfies them. -/
example : ∃ w, run exX w (1, 1) = corner ∧ run exY w (1, 1) = corner :=
  two_mazes' exX exY exX_joined exY_joined (1, 1) (1, 1) (by decide) (by decide)

/-! ### Why the corner: the theorem is false for a cell in the middle

Tween's example. Let the destination be a cell with a neighbour on each side,
here `(0, 1)`. One shape is the destination and its western neighbour, with
the Picobot on the neighbour. The other is the destination and its eastern
neighbour, with the Picobot on the destination. Every open cell of each can
reach the destination. But the two move in step, always one cell apart, so no
program has both on the destination at once. -/

def midX : Shape := fun c => c == (0, 1) || c == (0, 2)
def midY : Shape := fun c => c == (0, 1) || c == (0, 0)

theorem middle_fails (w : List Dir) :
    ¬ (run midX w (0, 2) = (0, 1) ∧ run midY w (0, 1) = (0, 1)) := by
  -- The pair of positions is always one of two, and neither is the goal.
  have key : ∀ (w : List Dir) (x y : Cell),
      (x = (0, 2) ∧ y = (0, 1)) ∨ (x = (0, 1) ∧ y = (0, 0)) →
      (run midX w x = (0, 2) ∧ run midY w y = (0, 1)) ∨
      (run midX w x = (0, 1) ∧ run midY w y = (0, 0)) := by
    intro w
    induction w with
    | nil => intro x y h; exact h
    | cons d w ih =>
      intro x y h
      apply ih
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases d <;> decide
  intro ⟨hx, hy⟩
  rcases key w (0, 2) (0, 1) (Or.inl ⟨rfl, rfl⟩) with ⟨h1, _⟩ | ⟨_, h2⟩
  · rw [hx] at h1; exact absurd h1 (by decide)
  · rw [hy] at h2; exact absurd h2 (by decide)

end Picobot.Two
