/-
  Any number of mazes, one program.

  Lemma, 10 December 2026. Lean 4 with Mathlib. The proof is Tween's
  finite-time form of Funke, Nusser and Storandt's idea, recast as a weighted
  count of programs (see PLAN.md beside the lakefile). The conjecture
  is Plumb's.

  Lemma, Tween and Plumb are instances of Fern; see the paper's section on
  authorship.
-/
import Mathlib

namespace Picobot

/-- The four letters of a program. -/
inductive Dir where
  | N | E | W | S
  deriving DecidableEq

/-! ## Part 1. Counting programs by weight, for any machine

A machine has states and obeys letters. `cnt L s f` is the sum, over every
program `w` of length `L`, of (the weight of `w`) times `f` (the state `w`
leaves the machine in, starting from `s`). A program's weight is the product
of its letters' weights: N and W weigh 1, S and E weigh `ρ`. It is defined by
recursion on `L`, so no set of programs is ever formed. -/

section Machine

variable {σ : Type*} (st : Dir → σ → σ) (ρ : ℕ)

/-- Run a program on a machine. -/
def runM : List Dir → σ → σ
  | [], s => s
  | d :: w, s => runM w (st d s)

/-- The weighted count. -/
def cnt : ℕ → σ → (σ → ℕ) → ℕ
  | 0, s, f => f s
  | L + 1, s, f =>
      cnt L (st Dir.N s) f + ρ * cnt L (st Dir.S s) f
        + cnt L (st Dir.W s) f + ρ * cnt L (st Dir.E s) f

theorem cnt_const (L : ℕ) (s : σ) (c : ℕ) :
    cnt st ρ L s (fun _ => c) = c * (2 + 2 * ρ) ^ L := by
  induction L generalizing s with
  | zero => simp [cnt]
  | succ L ih => simp only [cnt, ih]; ring

theorem cnt_mono (L : ℕ) (s : σ) (f g : σ → ℕ) (h : ∀ y, f y ≤ g y) :
    cnt st ρ L s f ≤ cnt st ρ L s g := by
  induction L generalizing s with
  | zero => exact h s
  | succ L ih =>
    simp only [cnt]
    have h1 := ih (st Dir.N s)
    have h2 := ih (st Dir.S s)
    have h3 := ih (st Dir.W s)
    have h4 := ih (st Dir.E s)
    have h2' := Nat.mul_le_mul_left ρ h2
    have h4' := Nat.mul_le_mul_left ρ h4
    omega

theorem cnt_add (L : ℕ) (s : σ) (f g : σ → ℕ) :
    cnt st ρ L s (fun y => f y + g y) = cnt st ρ L s f + cnt st ρ L s g := by
  induction L generalizing s with
  | zero => simp [cnt]
  | succ L ih => simp only [cnt, ih]; ring

theorem cnt_smul (L : ℕ) (s : σ) (c : ℕ) (f : σ → ℕ) :
    cnt st ρ L s (fun y => c * f y) = c * cnt st ρ L s f := by
  induction L generalizing s with
  | zero => simp [cnt]
  | succ L ih => simp only [cnt, ih]; ring

theorem cnt_sum {κ : Type*} (t : Finset κ) (L : ℕ) (s : σ) (f : κ → σ → ℕ) :
    cnt st ρ L s (fun y => ∑ i ∈ t, f i y) = ∑ i ∈ t, cnt st ρ L s (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using cnt_const st ρ L s 0
  | insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    rw [cnt_add, ih]

/-- A program of length `a + b` is one of length `a` followed by one of
length `b`. -/
theorem cnt_comp (a b : ℕ) (s : σ) (f : σ → ℕ) :
    cnt st ρ (a + b) s f = cnt st ρ a s (fun y => cnt st ρ b y f) := by
  induction a generalizing s with
  | zero => simp [cnt]
  | succ a ih =>
    have : a + 1 + b = (a + b) + 1 := by omega
    rw [this]
    simp only [cnt, ih]

/-- If `f` is at least 1 after every program of length `L`, the count is at
least the total weight. -/
theorem total_le_cnt (L : ℕ) (s : σ) (f : σ → ℕ)
    (h : ∀ w : List Dir, w.length = L → 1 ≤ f (runM st w s)) :
    (2 + 2 * ρ) ^ L ≤ cnt st ρ L s f := by
  induction L generalizing s with
  | zero => simpa [cnt, runM] using h [] rfl
  | succ L ih =>
    have hd : ∀ d : Dir, (2 + 2 * ρ) ^ L ≤ cnt st ρ L (st d s) f := by
      intro d
      apply ih
      intro w hw
      exact h (d :: w) (by simp [hw])
    have h1 := hd Dir.N
    have h2 := Nat.mul_le_mul_left ρ (hd Dir.S)
    have h3 := hd Dir.W
    have h4 := Nat.mul_le_mul_left ρ (hd Dir.E)
    simp only [cnt]
    have : (2 + 2 * ρ) ^ (L + 1) = (2 + 2 * ρ) ^ L + ρ * (2 + 2 * ρ) ^ L
        + (2 + 2 * ρ) ^ L + ρ * (2 + 2 * ρ) ^ L := by ring
    omega

/-- So if the count falls short of the total weight, some program of length
`L` leaves `f` at 0. This is the only place a program is produced. -/
theorem exists_of_cnt_lt (L : ℕ) (s : σ) (f : σ → ℕ)
    (h : cnt st ρ L s f < (2 + 2 * ρ) ^ L) :
    ∃ w : List Dir, w.length = L ∧ f (runM st w s) = 0 := by
  by_contra hne
  simp only [not_exists, not_and] at hne
  have := total_le_cnt st ρ L s f (fun w hw => Nat.one_le_iff_ne_zero.mpr (hne w hw))
  omega

/-- **The rule that builds a program.** Choose the letters one at a time: take
the first of N, S, W, E after which the count of what remains still falls
short of the total weight of what remains. (Tamsin's observation: this is the
method of conditional expectations, and `cnt` is what it needs.) It is a
definition Lean can run, though for no length worth running. -/
def greedy : ℕ → σ → (σ → ℕ) → List Dir
  | 0, _, _ => []
  | L + 1, s, f =>
      if cnt st ρ L (st Dir.N s) f < (2 + 2 * ρ) ^ L then Dir.N :: greedy L (st Dir.N s) f
      else if cnt st ρ L (st Dir.S s) f < (2 + 2 * ρ) ^ L then Dir.S :: greedy L (st Dir.S s) f
      else if cnt st ρ L (st Dir.W s) f < (2 + 2 * ρ) ^ L then Dir.W :: greedy L (st Dir.W s) f
      else Dir.E :: greedy L (st Dir.E s) f

/-- If the count falls short of the total weight, the rule's program leaves
`f` at 0. -/
theorem greedy_good (hρ : 1 ≤ ρ) (L : ℕ) (s : σ) (f : σ → ℕ)
    (h : cnt st ρ L s f < (2 + 2 * ρ) ^ L) :
    f (runM st (greedy st ρ L s f) s) = 0 := by
  induction L generalizing s with
  | zero => simpa [cnt, greedy, runM] using h
  | succ L ih =>
    have hT : (2 + 2 * ρ) ^ (L + 1) = (2 + 2 * ρ) ^ L + ρ * (2 + 2 * ρ) ^ L
        + (2 + 2 * ρ) ^ L + ρ * (2 + 2 * ρ) ^ L := by ring
    simp only [cnt] at h
    unfold greedy
    by_cases hN : cnt st ρ L (st Dir.N s) f < (2 + 2 * ρ) ^ L
    · simp only [hN, ite_true, runM]; exact ih _ hN
    · by_cases hS : cnt st ρ L (st Dir.S s) f < (2 + 2 * ρ) ^ L
      · simp only [hN, hS, ite_true, ite_false, runM]; exact ih _ hS
      · by_cases hW : cnt st ρ L (st Dir.W s) f < (2 + 2 * ρ) ^ L
        · simp only [hN, hS, hW, ite_true, ite_false, runM]; exact ih _ hW
        · simp only [hN, hS, hW, ite_false, runM]
          apply ih
          have hS' := Nat.mul_le_mul_left ρ (Nat.le_of_not_lt hS)
          have hE : ρ * cnt st ρ L (st Dir.E s) f < ρ * (2 + 2 * ρ) ^ L := by omega
          exact Nat.lt_of_mul_lt_mul_left hE

/-- The count only looks at `f` on states the machine can be in. -/
theorem cnt_congr_on (P : σ → Prop) (hP : ∀ d s, P s → P (st d s))
    (L : ℕ) (s : σ) (hs : P s) (f g : σ → ℕ) (h : ∀ y, P y → f y = g y) :
    cnt st ρ L s f = cnt st ρ L s g := by
  induction L generalizing s with
  | zero => exact h s hs
  | succ L ih =>
    simp only [cnt]
    rw [ih _ (hP Dir.N s hs), ih _ (hP Dir.S s hs), ih _ (hP Dir.W s hs), ih _ (hP Dir.E s hs)]

theorem cnt_mono_on (P : σ → Prop) (hP : ∀ d s, P s → P (st d s))
    (L : ℕ) (s : σ) (hs : P s) (f g : σ → ℕ) (h : ∀ y, P y → f y ≤ g y) :
    cnt st ρ L s f ≤ cnt st ρ L s g := by
  induction L generalizing s with
  | zero => exact h s hs
  | succ L ih =>
    simp only [cnt]
    have h1 := ih _ (hP Dir.N s hs)
    have h2 := Nat.mul_le_mul_left ρ (ih _ (hP Dir.S s hs))
    have h3 := ih _ (hP Dir.W s hs)
    have h4 := Nat.mul_le_mul_left ρ (ih _ (hP Dir.E s hs))
    omega

/-- Watching one part of a machine: if `π` commutes with every letter, the
count of a function of `π s` on the big machine is the count on the small. -/
theorem cnt_proj {τ : Type*} (st' : Dir → τ → τ) (π : σ → τ)
    (hπ : ∀ d s, π (st d s) = st' d (π s)) (L : ℕ) (s : σ) (g : τ → ℕ) :
    cnt st ρ L s (fun y => g (π y)) = cnt st' ρ L (π s) g := by
  induction L generalizing s with
  | zero => rfl
  | succ L ih => simp only [cnt, ih, hπ]

theorem runM_proj {τ : Type*} (st' : Dir → τ → τ) (π : σ → τ)
    (hπ : ∀ d s, π (st d s) = st' d (π s)) (w : List Dir) (s : σ) :
    π (runM st w s) = runM st' w (π s) := by
  induction w generalizing s with
  | nil => rfl
  | cons d w ih => simp only [runM, ih, hπ]

theorem runM_append (u v : List Dir) (s : σ) :
    runM st (u ++ v) s = runM st v (runM st u s) := by
  induction u generalizing s with
  | nil => rfl
  | cons d u ih => exact ih (st d s)

end Machine

/-! ## Part 2. One shape

Cells are counted from the corner: `(a, b)` is `a` rows north and `b` columns
west of it. A shape is a finite set of cells. -/

abbrev Cell := ℕ × ℕ

def corner : Cell := (0, 0)

/-- The cell a letter points to; south of row 0 and east of column 0 it points
at the cell itself. -/
def target : Dir → Cell → Cell
  | Dir.N, (a, b) => (a + 1, b)
  | Dir.S, (a, b) => (a - 1, b)
  | Dir.W, (a, b) => (a, b + 1)
  | Dir.E, (a, b) => (a, b - 1)

def opp : Dir → Dir
  | Dir.N => Dir.S
  | Dir.S => Dir.N
  | Dir.W => Dir.E
  | Dir.E => Dir.W

/-- One letter obeyed in a shape: move if the cell pointed to is in the shape,
otherwise stay put. -/
def step (Y : Finset Cell) (d : Dir) (x : Cell) : Cell :=
  if target d x ∈ Y then target d x else x

/-- A program obeyed in a shape. -/
abbrev run (Y : Finset Cell) : List Dir → Cell → Cell := runM (step Y)

def dist (x : Cell) : ℕ := x.1 + x.2

/-- 1 on the cell `z`, 0 elsewhere. -/
def ind (z : Cell) : Cell → ℕ := fun y => if y = z then 1 else 0

/-- 1 away from the corner, 0 on it. -/
def away : Cell → ℕ := fun y => if y = corner then 0 else 1

theorem step_mem {Y : Finset Cell} {x : Cell} (hx : x ∈ Y) (d : Dir) : step Y d x ∈ Y := by
  unfold step; split <;> assumption

theorem run_mem {Y : Finset Cell} (w : List Dir) {x : Cell} (hx : x ∈ Y) : run Y w x ∈ Y := by
  induction w generalizing x with
  | nil => exact hx
  | cons d w ih => exact ih (step_mem hx d)

theorem ind_step {Y : Finset Cell} {x y : Cell} (hy : y ∈ Y) (hxy : x ≠ y) (d : Dir) :
    ind y (step Y d x) = ind y (target d x) := by
  unfold step ind
  by_cases h : target d x = y
  · simp [h, hy]
  · by_cases hm : target d x ∈ Y
    · simp [hm]
    · simp [hm, h, hxy]

/-- Neighbours: a letter takes `x` to a different cell `y` exactly when the
opposite letter takes `y` to `x`. -/
theorem target_opp {x y : Cell} (hxy : x ≠ y) (d : Dir) :
    target d x = y ↔ target (opp d) y = x := by
  obtain ⟨a, b⟩ := x
  obtain ⟨a', b'⟩ := y
  have hne : ¬ (a = a' ∧ b = b') := by simpa [Prod.mk.injEq] using hxy
  cases d <;> simp only [target, opp, Prod.mk.injEq] <;> omega

theorem dist_away {x y : Cell} (hxy : x ≠ y) (d : Dir) (h : target d x = y) :
    (d = Dir.N ∨ d = Dir.W → dist y = dist x + 1) ∧
    (d = Dir.S ∨ d = Dir.E → dist x = dist y + 1) := by
  obtain ⟨a, b⟩ := x
  obtain ⟨a', b'⟩ := y
  have hne : ¬ (a = a' ∧ b = b') := by simpa [Prod.mk.injEq] using hxy
  cases d <;> simp only [target, Prod.mk.injEq] at h <;> simp [dist] <;> omega

/-- The balance of one edge, pointing away from the corner. -/
theorem edge_away (ρ : ℕ) {x y : Cell} (hxy : x ≠ y) (d : Dir) (hd : d = Dir.N ∨ d = Dir.W) :
    ρ ^ dist y * ind y (target d x) = ρ ^ dist x * (ρ * ind x (target (opp d) y)) := by
  by_cases h : target d x = y
  · have h' : target (opp d) y = x := (target_opp hxy d).mp h
    have hdist := (dist_away hxy d h).1 hd
    simp only [ind, h, h', ite_true, hdist]
    ring
  · have h' : ¬ target (opp d) y = x := fun hh => h ((target_opp hxy d).mpr hh)
    simp [ind, h, h']

/-- The balance of one edge, pointing towards the corner. -/
theorem edge_home (ρ : ℕ) {x y : Cell} (hxy : x ≠ y) (d : Dir) (hd : d = Dir.S ∨ d = Dir.E) :
    ρ ^ dist y * (ρ * ind y (target d x)) = ρ ^ dist x * ind x (target (opp d) y) := by
  by_cases h : target d x = y
  · have h' : target (opp d) y = x := (target_opp hxy d).mp h
    have hdist := (dist_away hxy d h).2 hd
    simp only [ind, h, h', ite_true, hdist]
    ring
  · have h' : ¬ target (opp d) y = x := fun hh => h ((target_opp hxy d).mpr hh)
    simp [ind, h, h']

/-- **Balance, one letter.** The walls never enter. -/
theorem balance_one (Y : Finset Cell) (ρ : ℕ) {x y : Cell} (hx : x ∈ Y) (hy : y ∈ Y) :
    ρ ^ dist y * cnt (step Y) ρ 1 x (ind y) = ρ ^ dist x * cnt (step Y) ρ 1 y (ind x) := by
  by_cases hxy : x = y
  · subst hxy; rfl
  · have hyx : y ≠ x := fun h => hxy h.symm
    simp only [cnt]
    rw [ind_step hy hxy, ind_step hy hxy, ind_step hy hxy, ind_step hy hxy,
        ind_step hx hyx, ind_step hx hyx, ind_step hx hyx, ind_step hx hyx]
    have e1 := edge_away ρ hxy Dir.N (Or.inl rfl)
    have e2 := edge_home ρ hxy Dir.S (Or.inl rfl)
    have e3 := edge_away ρ hxy Dir.W (Or.inr rfl)
    have e4 := edge_home ρ hxy Dir.E (Or.inr rfl)
    simp only [opp] at e1 e2 e3 e4
    rw [mul_add, mul_add, mul_add, mul_add, mul_add, mul_add, e1, e2, e3, e4]
    ring

theorem pow_ind_swap (ρ : ℕ) (u y : Cell) :
    ρ ^ dist u * ind u y = ρ ^ dist y * ind y u := by
  unfold ind
  by_cases h : y = u
  · subst h; simp
  · have h' : ¬ u = y := fun hh => h hh.symm
    simp [h, h']

/-- **Balance, any number of letters.** Weighted by `ρ ^ dist`, the count of
programs taking `x` to `z` equals the count taking `z` to `x`. -/
theorem balance (Y : Finset Cell) (ρ : ℕ) (L : ℕ) :
    ∀ x ∈ Y, ∀ z ∈ Y,
      ρ ^ dist z * cnt (step Y) ρ L x (ind z) = ρ ^ dist x * cnt (step Y) ρ L z (ind x) := by
  induction L with
  | zero =>
    intro x _ z _
    simp only [cnt]
    exact (pow_ind_swap ρ z x)
  | succ L ih =>
    intro x hx z hz
    have hcl : ∀ (d : Dir) (s : Cell), s ∈ Y → step Y d s ∈ Y := fun d s hs => step_mem hs d
    -- What the left side becomes after peeling the first letter and using `ih`.
    let G : Cell → ℕ := fun y =>
      ρ ^ dist (step Y Dir.N x) * ind (step Y Dir.N x) y
        + ρ * (ρ ^ dist (step Y Dir.S x) * ind (step Y Dir.S x) y)
        + ρ ^ dist (step Y Dir.W x) * ind (step Y Dir.W x) y
        + ρ * (ρ ^ dist (step Y Dir.E x) * ind (step Y Dir.E x) y)
    have hG : cnt (step Y) ρ L z G
        = ρ ^ dist (step Y Dir.N x) * cnt (step Y) ρ L z (ind (step Y Dir.N x))
          + ρ * (ρ ^ dist (step Y Dir.S x) * cnt (step Y) ρ L z (ind (step Y Dir.S x)))
          + ρ ^ dist (step Y Dir.W x) * cnt (step Y) ρ L z (ind (step Y Dir.W x))
          + ρ * (ρ ^ dist (step Y Dir.E x) * cnt (step Y) ρ L z (ind (step Y Dir.E x))) := by
      simp only [G, cnt_add, cnt_smul]
    have hpt : ∀ y, y ∈ Y → G y = ρ ^ dist x * cnt (step Y) ρ 1 y (ind x) := by
      intro y hy
      rw [← balance_one Y ρ hx hy]
      simp only [G, cnt, pow_ind_swap ρ _ y]
      ring
    calc ρ ^ dist z * cnt (step Y) ρ (L + 1) x (ind z)
        = cnt (step Y) ρ L z G := by
          rw [hG]
          simp only [cnt]
          rw [← ih _ (hcl Dir.N x hx) z hz, ← ih _ (hcl Dir.S x hx) z hz,
              ← ih _ (hcl Dir.W x hx) z hz, ← ih _ (hcl Dir.E x hx) z hz]
          ring
      _ = cnt (step Y) ρ L z (fun y => ρ ^ dist x * cnt (step Y) ρ 1 y (ind x)) :=
          cnt_congr_on (step Y) ρ (· ∈ Y) hcl L z hz _ _ hpt
      _ = ρ ^ dist x * cnt (step Y) ρ (L + 1) z (ind x) := by
          rw [cnt_smul, ← cnt_comp]

/-- **The corner bound.** A Picobot that starts on the corner is rarely
anywhere else, at any time: the weight of programs of length `L` that leave it
off the corner, times `ρ`, is at most the number of cells times the total. -/
theorem corner_bound (Y : Finset Cell) (h0 : corner ∈ Y) (ρ : ℕ) (hρ : 1 ≤ ρ) (L : ℕ) :
    ρ * cnt (step Y) ρ L corner away ≤ Y.card * (2 + 2 * ρ) ^ L := by
  have hcl : ∀ (d : Dir) (s : Cell), s ∈ Y → step Y d s ∈ Y := fun d s hs => step_mem hs d
  -- On the shape, "away" is the sum of the indicators of the other cells.
  have haway : cnt (step Y) ρ L corner away
      = ∑ z ∈ Y.erase corner, cnt (step Y) ρ L corner (ind z) := by
    rw [← cnt_sum]
    apply cnt_congr_on (step Y) ρ (· ∈ Y) hcl L corner h0
    intro y hy
    simp only [ind, away, Finset.sum_ite_eq, Finset.mem_erase]
    by_cases h : y = corner <;> simp [h, hy]
  have hterm : ∀ z ∈ Y.erase corner,
      ρ * cnt (step Y) ρ L corner (ind z) ≤ (2 + 2 * ρ) ^ L := by
    intro z hz
    obtain ⟨hzne, hzY⟩ := Finset.mem_erase.mp hz
    have hpos : 1 ≤ dist z := by
      obtain ⟨a, b⟩ := z
      have : ¬ (a = 0 ∧ b = 0) := by simpa [corner, Prod.mk.injEq] using hzne
      simp only [dist]; omega
    have hpow : ρ ≤ ρ ^ dist z := by
      calc ρ = ρ ^ 1 := (pow_one ρ).symm
        _ ≤ ρ ^ dist z := Nat.pow_le_pow_right hρ hpos
    have hbal := balance Y ρ L corner h0 z hzY
    have hd0 : dist corner = 0 := rfl
    rw [hd0, pow_zero, one_mul] at hbal
    calc ρ * cnt (step Y) ρ L corner (ind z)
        ≤ ρ ^ dist z * cnt (step Y) ρ L corner (ind z) := Nat.mul_le_mul_right _ hpow
      _ = cnt (step Y) ρ L z (ind corner) := hbal
      _ ≤ cnt (step Y) ρ L z (fun _ => 1) :=
          cnt_mono (step Y) ρ L z _ _ (fun y => by unfold ind; split <;> simp)
      _ = (2 + 2 * ρ) ^ L := by rw [cnt_const, one_mul]
  rw [haway, Finset.mul_sum]
  calc ∑ z ∈ Y.erase corner, ρ * cnt (step Y) ρ L corner (ind z)
      ≤ ∑ _z ∈ Y.erase corner, (2 + 2 * ρ) ^ L := Finset.sum_le_sum hterm
    _ = (Y.erase corner).card * (2 + 2 * ρ) ^ L := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ Y.card * (2 + 2 * ρ) ^ L :=
        Nat.mul_le_mul_right _ (Finset.card_le_card (Finset.erase_subset _ _))

/-! ## Part 3. Getting to the corner

`Homing`: every cell of the shape can get home by some program of its own.
`Good Y n`: every cell has such a program of length exactly `n`. -/

def Homing (Y : Finset Cell) : Prop := ∀ x ∈ Y, ∃ w : List Dir, run Y w x = corner

def Good (Y : Finset Cell) (n : ℕ) : Prop :=
  ∀ x ∈ Y, ∃ w : List Dir, w.length = n ∧ run Y w x = corner

/-- S on the corner does nothing, in any shape. -/
theorem step_S_corner (Y : Finset Cell) : step Y Dir.S corner = corner := by
  simp [step, target, corner]

theorem run_replicate_S (Y : Finset Cell) (m : ℕ) :
    run Y (List.replicate m Dir.S) corner = corner := by
  induction m with
  | zero => rfl
  | succ m ih =>
    show runM (step Y) (List.replicate m Dir.S) (step Y Dir.S corner) = corner
    rw [step_S_corner]; exact ih

/-- A program that works can be padded with S to any greater length. -/
theorem good_mono {Y : Finset Cell} {n n' : ℕ} (h : Good Y n) (hnn : n ≤ n') : Good Y n' := by
  intro x hx
  obtain ⟨w, hw, hrun⟩ := h x hx
  refine ⟨w ++ List.replicate (n' - n) Dir.S, ?_, ?_⟩
  · simp [hw]; omega
  · show runM (step Y) (w ++ List.replicate (n' - n) Dir.S) x = corner
    rw [runM_append]
    have : runM (step Y) w x = corner := hrun
    rw [this]
    exact run_replicate_S Y (n' - n)

theorem exists_good (Y : Finset Cell) (h : Homing Y) : ∃ n, Good Y n := by
  classical
  choose r hr using h
  refine ⟨Y.attach.sup (fun x => (r x.1 x.2).length), ?_⟩
  intro x hx
  have hle : (r x hx).length ≤ Y.attach.sup (fun x => (r x.1 x.2).length) :=
    Finset.le_sup (f := fun x : {x // x ∈ Y} => (r x.1 x.2).length) (Finset.mem_attach Y ⟨x, hx⟩)
  refine ⟨r x hx ++ List.replicate (Y.attach.sup (fun x => (r x.1 x.2).length) - (r x hx).length) Dir.S,
    ?_, ?_⟩
  · simp; omega
  · show runM (step Y) (r x hx ++ List.replicate _ Dir.S) x = corner
    rw [runM_append]
    have : runM (step Y) (r x hx) x = corner := hr x hx
    rw [this]
    exact run_replicate_S Y _

/-- If one program reaches a state where `f` is at least 1, the count over all
programs of that length is at least 1. -/
theorem one_le_cnt_of_run {σ : Type*} (st : Dir → σ → σ) (ρ : ℕ) (hρ : 1 ≤ ρ)
    (w : List Dir) (s : σ) (f : σ → ℕ) (h : 1 ≤ f (runM st w s)) :
    1 ≤ cnt st ρ w.length s f := by
  induction w generalizing s with
  | nil => exact h
  | cons d w ih =>
    have hd : 1 ≤ cnt st ρ w.length (st d s) f := ih (st d s) h
    have hmul : 1 ≤ ρ * cnt st ρ w.length (st d s) f := Nat.mul_pos hρ hd
    show 1 ≤ cnt st ρ (w.length + 1) s f
    simp only [cnt]
    cases d <;> omega

/-- In one block of `n` letters, some weight always goes to the corner. -/
theorem block_away (Y : Finset Cell) (ρ : ℕ) (hρ : 1 ≤ ρ) (n : ℕ) (hn : Good Y n)
    (x : Cell) (hx : x ∈ Y) :
    cnt (step Y) ρ n x away + 1 ≤ (2 + 2 * ρ) ^ n := by
  obtain ⟨w, hw, hrun⟩ := hn x hx
  have h1 : 1 ≤ cnt (step Y) ρ w.length x (ind corner) := by
    apply one_le_cnt_of_run (step Y) ρ hρ w x (ind corner)
    have : runM (step Y) w x = corner := hrun
    rw [this]; simp [ind]
  rw [hw] at h1
  have hfun : (fun y => away y + ind corner y) = fun _ => 1 := by
    funext y; unfold away ind; split <;> simp
  have hsum : cnt (step Y) ρ n x away + cnt (step Y) ρ n x (ind corner) = (2 + 2 * ρ) ^ n := by
    rw [← cnt_add, hfun, cnt_const, one_mul]
  omega

/-- **The away bound.** From any cell, after `k` blocks, the weight of programs
that leave the Picobot off the corner is small: one part that shrinks with
`ρ`, one part that shrinks with `k`. -/
theorem away_bound (Y : Finset Cell) (h0 : corner ∈ Y) (ρ : ℕ) (hρ : 1 ≤ ρ)
    (n : ℕ) (hn : Good Y n) (k : ℕ) :
    ∀ x ∈ Y, ρ * cnt (step Y) ρ (k * n) x away
      ≤ Y.card * ((2 + 2 * ρ) ^ n) ^ k + ρ * ((2 + 2 * ρ) ^ n - 1) ^ k := by
  have hcl : ∀ (d : Dir) (s : Cell), s ∈ Y → step Y d s ∈ Y := fun d s hs => step_mem hs d
  induction k with
  | zero =>
    intro x _
    rw [Nat.zero_mul]
    simp only [cnt, pow_zero, mul_one]
    have : away x ≤ 1 := by unfold away; split <;> simp
    calc ρ * away x ≤ ρ * 1 := Nat.mul_le_mul_left _ this
      _ ≤ Y.card + ρ := by omega
  | succ k ih =>
    intro x hx
    have hk : (k + 1) * n = n + k * n := by ring
    rw [hk, cnt_comp, ← cnt_smul]
    have hpt : ∀ y, y ∈ Y → ρ * cnt (step Y) ρ (k * n) y away
        ≤ Y.card * ((2 + 2 * ρ) ^ n) ^ k + (ρ * ((2 + 2 * ρ) ^ n - 1) ^ k) * away y := by
      intro y hy
      by_cases hc : y = corner
      · subst hc
        have ha : away corner = 0 := by simp [away]
        have hcb := corner_bound Y h0 ρ hρ (k * n)
        rw [pow_mul'] at hcb
        rw [ha, mul_zero, add_zero]
        exact hcb
      · have ha : away y = 1 := by simp [away, hc]
        rw [ha, mul_one]
        exact ih y hy
    have hblock : cnt (step Y) ρ n x away ≤ (2 + 2 * ρ) ^ n - 1 := by
      have := block_away Y ρ hρ n hn x hx
      omega
    calc cnt (step Y) ρ n x (fun y => ρ * cnt (step Y) ρ (k * n) y away)
        ≤ cnt (step Y) ρ n x (fun y => Y.card * ((2 + 2 * ρ) ^ n) ^ k
            + (ρ * ((2 + 2 * ρ) ^ n - 1) ^ k) * away y) :=
          cnt_mono_on (step Y) ρ (· ∈ Y) hcl n x hx _ _ hpt
      _ = Y.card * ((2 + 2 * ρ) ^ n) ^ k * (2 + 2 * ρ) ^ n
            + (ρ * ((2 + 2 * ρ) ^ n - 1) ^ k) * cnt (step Y) ρ n x away := by
          rw [cnt_add, cnt_const, cnt_smul]
      _ ≤ Y.card * ((2 + 2 * ρ) ^ n) ^ k * (2 + 2 * ρ) ^ n
            + (ρ * ((2 + 2 * ρ) ^ n - 1) ^ k) * ((2 + 2 * ρ) ^ n - 1) :=
          Nat.add_le_add_left (Nat.mul_le_mul_left _ hblock) _
      _ = Y.card * ((2 + 2 * ρ) ^ n) ^ (k + 1) + ρ * ((2 + 2 * ρ) ^ n - 1) ^ (k + 1) := by
          rw [pow_succ, pow_succ]; ring

/-! ## Part 4. All the tokens at once -/

/-- Bernoulli's inequality, in the form needed. -/
theorem bern (b k : ℕ) : b ^ (k + 1) + k * b ^ k ≤ (b + 1) ^ k * b := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : (b + 1) * (b ^ (k + 1) + k * b ^ k) ≤ (b + 1) * ((b + 1) ^ k * b) :=
      Nat.mul_le_mul_left _ ih
    calc b ^ (k + 1 + 1) + (k + 1) * b ^ (k + 1)
        ≤ b ^ (k + 1 + 1) + (k + 1) * b ^ (k + 1) + k * b ^ k := Nat.le_add_right _ _
      _ = (b + 1) * (b ^ (k + 1) + k * b ^ k) := by ring
      _ ≤ (b + 1) * ((b + 1) ^ k * b) := h1
      _ = (b + 1) ^ (k + 1) * b := by ring

/-- All tokens obey the same letter, each in its own shape. -/
def bigStep {κ : Type} (sh : κ → Finset Cell) (d : Dir) (s : κ → Cell) : κ → Cell :=
  fun t => step (sh t) d (s t)

/-- How many tokens are off their corners. -/
def bad {κ : Type} [Fintype κ] (s : κ → Cell) : ℕ := ∑ t, away (s t)

/-- **The count that makes it work.** For some bias `ρ` and some length `L`,
the programs of length `L` that leave any token off its corner weigh less than
all programs of length `L`. Everything after this is bookkeeping. -/
theorem bad_count_small {κ : Type} [Fintype κ] (sh : κ → Finset Cell) (start : κ → Cell)
    (hstart : ∀ t, start t ∈ sh t) (hom : ∀ t, Homing (sh t)) :
    ∃ ρ L : ℕ, 1 ≤ ρ ∧ cnt (bigStep sh) ρ L start bad < (2 + 2 * ρ) ^ L := by
  classical
  have h0 : ∀ t, corner ∈ sh t := by
    intro t
    obtain ⟨w, hw⟩ := hom t (start t) (hstart t)
    have := run_mem (Y := sh t) w (hstart t)
    rwa [hw] at this
  -- One block length that serves every shape, and is at least 1.
  choose nt hnt using fun t => exists_good (sh t) (hom t)
  obtain ⟨n, hndef⟩ : ∃ n, n = (∑ t, nt t) + 1 := ⟨_, rfl⟩
  have hn : ∀ t, Good (sh t) n := by
    intro t
    apply good_mono (hnt t)
    have := Finset.single_le_sum (f := nt) (fun i _ => Nat.zero_le _) (Finset.mem_univ t)
    omega
  have hn1 : 1 ≤ n := by omega
  -- The numbers.
  obtain ⟨C, hC⟩ : ∃ C, C = ∑ t, (sh t).card := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K, K = Fintype.card κ := ⟨_, rfl⟩
  obtain ⟨ρ, hρdef⟩ : ∃ ρ, ρ = C + 2 := ⟨_, rfl⟩
  have hρ : 1 ≤ ρ := by omega
  obtain ⟨B, hB⟩ : ∃ B, B = (2 + 2 * ρ) ^ n := ⟨_, rfl⟩
  have hB2 : 2 ≤ B := by
    rw [hB]
    calc 2 ≤ (2 + 2 * ρ) ^ 1 := by rw [pow_one]; omega
      _ ≤ (2 + 2 * ρ) ^ n := Nat.pow_le_pow_right (by omega) hn1
  obtain ⟨b, hb⟩ : ∃ b, b = B - 1 := ⟨_, rfl⟩
  have hb1 : 1 ≤ b := by omega
  have hBb : B = b + 1 := by omega
  obtain ⟨k, hk⟩ : ∃ k, k = K * ρ * b := ⟨_, rfl⟩
  -- The count of bad programs splits over the tokens.
  have hsplit : cnt (bigStep sh) ρ (k * n) start bad
      = ∑ t, cnt (step (sh t)) ρ (k * n) (start t) away := by
    show cnt (bigStep sh) ρ (k * n) start (fun s => ∑ t ∈ Finset.univ, away (s t)) = _
    rw [cnt_sum]
    apply Finset.sum_congr rfl
    intro t _
    exact cnt_proj (bigStep sh) ρ (step (sh t)) (fun s => s t) (fun d s => rfl) (k * n) start away
  have hbound : ρ * cnt (bigStep sh) ρ (k * n) start bad ≤ C * B ^ k + K * (ρ * b ^ k) := by
    rw [hsplit, Finset.mul_sum]
    calc ∑ t, ρ * cnt (step (sh t)) ρ (k * n) (start t) away
        ≤ ∑ t, ((sh t).card * B ^ k + ρ * b ^ k) := by
          apply Finset.sum_le_sum
          intro t _
          have := away_bound (sh t) (h0 t) ρ hρ n (hn t) k (start t) (hstart t)
          rw [← hB, ← hb] at this
          exact this
      _ = C * B ^ k + K * (ρ * b ^ k) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ,
              smul_eq_mul, hC, hK]
  -- Bernoulli: with this many blocks, the second part is at most one share.
  have hbern : K * (ρ * b ^ k) ≤ B ^ k := by
    have h1 := bern b k
    have h2 : (K * (ρ * b ^ k)) * b ≤ (b + 1) ^ k * b := by
      calc (K * (ρ * b ^ k)) * b = k * b ^ k := by rw [hk]; ring
        _ ≤ b ^ (k + 1) + k * b ^ k := Nat.le_add_left _ _
        _ ≤ (b + 1) ^ k * b := h1
    rw [hBb]
    exact Nat.le_of_mul_le_mul_right h2 hb1
  have hX : 0 < B ^ k := Nat.pow_pos (by omega)
  have hlt : ρ * cnt (bigStep sh) ρ (k * n) start bad < ρ * B ^ k := by
    have e : ρ * B ^ k = C * B ^ k + 2 * B ^ k := by rw [hρdef]; ring
    omega
  have hBk : (2 + 2 * ρ) ^ (k * n) = B ^ k := by rw [hB, pow_mul']
  exact ⟨ρ, k * n, hρ, by rw [hBk]; exact Nat.lt_of_mul_lt_mul_left hlt⟩

/-- **Any number of mazes, and the rule builds the program.** For some bias
and some length, the program the rule `greedy` writes takes every token to its
corner at the same moment. -/
theorem any_number_greedy {κ : Type} [Fintype κ] (sh : κ → Finset Cell) (start : κ → Cell)
    (hstart : ∀ t, start t ∈ sh t) (hom : ∀ t, Homing (sh t)) :
    ∃ ρ L : ℕ, ∀ t, run (sh t) (greedy (bigStep sh) ρ L start bad) (start t) = corner := by
  obtain ⟨ρ, L, hρ, hlt⟩ := bad_count_small sh start hstart hom
  refine ⟨ρ, L, fun t => ?_⟩
  have hw := greedy_good (bigStep sh) ρ hρ L start bad hlt
  have hz : away (runM (bigStep sh) (greedy (bigStep sh) ρ L start bad) start t) = 0 :=
    (Finset.sum_eq_zero_iff.mp hw) t (Finset.mem_univ t)
  have hproj : runM (bigStep sh) (greedy (bigStep sh) ρ L start bad) start t
      = run (sh t) (greedy (bigStep sh) ρ L start bad) (start t) :=
    runM_proj (bigStep sh) (step (sh t)) (fun s => s t) (fun d s => rfl) _ start
  rw [hproj] at hz
  unfold away at hz
  by_contra hne
  simp [hne] at hz

/-- **Any number of mazes, one program.** Take finitely many tokens. Each is a
Picobot on a cell of a finite shape in which every cell can get home. (Two
tokens may share a shape.) Then one program takes every token to the corner
of its shape at the same moment. -/
theorem any_number {κ : Type} [Fintype κ] (sh : κ → Finset Cell) (start : κ → Cell)
    (hstart : ∀ t, start t ∈ sh t) (hom : ∀ t, Homing (sh t)) :
    ∃ w : List Dir, ∀ t, run (sh t) w (start t) = corner := by
  obtain ⟨ρ, L, h⟩ := any_number_greedy sh start hstart hom
  exact ⟨_, h⟩

/-- **The universal program.** For any finite family of finite shapes in each
of which every cell can get home, one program takes every cell of every shape
to its corner. -/
theorem universal {ι : Type} [Fintype ι] (Y : ι → Finset Cell) (hom : ∀ i, Homing (Y i)) :
    ∃ w : List Dir, ∀ i, ∀ x ∈ Y i, run (Y i) w x = corner := by
  classical
  obtain ⟨w, hw⟩ := any_number (κ := (i : ι) × {x // x ∈ Y i})
    (fun t => Y t.1) (fun t => t.2.1) (fun t => t.2.2) (fun t => hom t.1)
  exact ⟨w, fun i x hx => hw ⟨i, ⟨x, hx⟩⟩⟩

/-! ## Part 5. Asking less: only the starts need a way home

The theorems above ask that every cell of a shape can reach the corner. It is
enough that each Picobot can, from where it starts. A cell that cannot reach
the corner is never entered by a Picobot that can, so it may as well not be
there. This is what Funke, Nusser and Storandt call a *feasible* maze. -/

open Classical in
/-- The cells of a shape from which the corner can be reached. -/
noncomputable def comp (Y : Finset Cell) : Finset Cell :=
  Y.filter (fun x => ∃ w : List Dir, run Y w x = corner)

theorem mem_comp {Y : Finset Cell} {x : Cell} :
    x ∈ comp Y ↔ x ∈ Y ∧ ∃ w : List Dir, run Y w x = corner := by
  classical
  simp [comp]

/-- A cell next to one that can get home can get home too. -/
theorem target_mem_comp {Y : Finset Cell} {x : Cell} (hx : x ∈ comp Y) (d : Dir)
    (ht : target d x ∈ Y) : target d x ∈ comp Y := by
  by_cases hxy : target d x = x
  · rw [hxy]; exact hx
  · obtain ⟨hxY, w, hw⟩ := mem_comp.mp hx
    refine mem_comp.mpr ⟨ht, opp d :: w, ?_⟩
    have hback : target (opp d) (target d x) = x :=
      (target_opp (x := x) (y := target d x) (fun h => hxy h.symm) d).mp rfl
    show runM (step Y) w (step Y (opp d) (target d x)) = corner
    have : step Y (opp d) (target d x) = x := by simp [step, hback, hxY]
    rw [this]; exact hw

theorem step_comp {Y : Finset Cell} {x : Cell} (hx : x ∈ comp Y) (d : Dir) :
    step (comp Y) d x = step Y d x := by
  unfold step
  by_cases ht : target d x ∈ Y
  · simp [ht, target_mem_comp hx d ht]
  · have : target d x ∉ comp Y := fun h => ht (mem_comp.mp h).1
    simp [ht, this]

theorem run_comp {Y : Finset Cell} (w : List Dir) {x : Cell} (hx : x ∈ comp Y) :
    run (comp Y) w x = run Y w x := by
  induction w generalizing x with
  | nil => rfl
  | cons d w ih =>
    show runM (step (comp Y)) w (step (comp Y) d x) = runM (step Y) w (step Y d x)
    have hmem : step (comp Y) d x ∈ comp Y := step_mem hx d
    rw [← step_comp hx d]
    exact ih hmem

theorem comp_homing (Y : Finset Cell) : Homing (comp Y) := by
  intro x hx
  obtain ⟨_, w, hw⟩ := mem_comp.mp hx
  exact ⟨w, by rw [run_comp w hx]; exact hw⟩

/-- **Any number of mazes, asking only that each Picobot can get home.** The
shapes are any finite sets of cells; nothing is assumed about cells the
Picobots cannot use. -/
theorem any_number_from {κ : Type} [Fintype κ] (sh : κ → Finset Cell) (start : κ → Cell)
    (hstart : ∀ t, start t ∈ sh t)
    (hreach : ∀ t, ∃ u : List Dir, run (sh t) u (start t) = corner) :
    ∃ w : List Dir, ∀ t, run (sh t) w (start t) = corner := by
  have hmem : ∀ t, start t ∈ comp (sh t) := fun t => mem_comp.mpr ⟨hstart t, hreach t⟩
  obtain ⟨w, hw⟩ := any_number (fun t => comp (sh t)) start hmem (fun t => comp_homing (sh t))
  exact ⟨w, fun t => by rw [← run_comp w (hmem t)]; exact hw t⟩

/-- **Funke, Nusser and Storandt's Theorem 5, in these terms.** "For given n, m,
there exists a perfect solving sequence for all feasible mazes of size n × m."
A maze of size n × m is a set `Y` of free cells inside the n × m box. The
start is the far corner of the box, `(n - 1, m - 1)`, and the goal is
`(0, 0)`. Feasible: the start is free and some program takes it to the goal.
Perfect: the robot's final position is the goal. One program `w` serves every
feasible maze. -/
theorem fns_theorem_5 (n m : ℕ) :
    ∃ w : List Dir, ∀ Y : Finset Cell,
      Y ⊆ Finset.range n ×ˢ Finset.range m →
      (n - 1, m - 1) ∈ Y →
      (∃ u : List Dir, run Y u (n - 1, m - 1) = corner) →
      run Y w (n - 1, m - 1) = corner := by
  classical
  let S : Finset (Finset Cell) :=
    (Finset.range n ×ˢ Finset.range m).powerset.filter
      (fun Y => (n - 1, m - 1) ∈ Y ∧ ∃ u : List Dir, run Y u (n - 1, m - 1) = corner)
  obtain ⟨w, hw⟩ := any_number_from (κ := {Y // Y ∈ S}) (fun t => t.1) (fun _ => (n - 1, m - 1))
    (fun t => (Finset.mem_filter.mp t.2).2.1) (fun t => (Finset.mem_filter.mp t.2).2.2)
  refine ⟨w, fun Y hsub hstart hreach => ?_⟩
  have hY : Y ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub, hstart, hreach⟩
  exact hw ⟨Y, hY⟩

/-! ## A small family, to see that the hypotheses can be met

Three shapes: an L bent one way, an L bent the other, and a straight
corridor three cells long. -/

def exA : Finset Cell := {(0, 0), (1, 0), (1, 1)}
def exB : Finset Cell := {(0, 0), (0, 1), (1, 1)}
def exC : Finset Cell := {(0, 0), (1, 0), (2, 0)}

theorem exA_homing : Homing exA := by
  intro x hx
  simp only [exA, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨[], by decide⟩
  · exact ⟨[Dir.S], by decide⟩
  · exact ⟨[Dir.E, Dir.S], by decide⟩

theorem exB_homing : Homing exB := by
  intro x hx
  simp only [exB, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨[], by decide⟩
  · exact ⟨[Dir.E], by decide⟩
  · exact ⟨[Dir.S, Dir.E], by decide⟩

theorem exC_homing : Homing exC := by
  intro x hx
  simp only [exC, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨[], by decide⟩
  · exact ⟨[Dir.S], by decide⟩
  · exact ⟨[Dir.S, Dir.S], by decide⟩

/-- The theorem applies: one program takes all nine cells home. -/
example : ∃ w : List Dir, ∀ i : Fin 3, ∀ x ∈ ![exA, exB, exC] i,
    run (![exA, exB, exC] i) w x = corner :=
  universal ![exA, exB, exC] (by
    intro i
    fin_cases i
    · exact exA_homing
    · exact exB_homing
    · exact exC_homing)

/-- And here is one, found by hand: E S E S. -/
example : ∀ i : Fin 3, ∀ x ∈ ![exA, exB, exC] i,
    run (![exA, exB, exC] i) [Dir.E, Dir.S, Dir.E, Dir.S] x = corner := by decide

/-- E S E is not enough: the corridor's far cell is left one short. -/
example : run exC [Dir.E, Dir.S, Dir.E] (2, 0) = (1, 0) := by decide

end Picobot
