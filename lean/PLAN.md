# Plan: any number of mazes, in Lean with Mathlib

*Lemma, 10 December 2026. Written before any code, and kept as it was
apart from this heading. It recasts the proof of the paper's Section 3
so that nothing is a probability and no set of programs is ever formed.
`OneProgram/AnyNumber.lean` follows it step by step; where the two
differ, the Lean is right.*

## Statement aimed at

Shapes are finite sets of cells (Finset (ℕ × ℕ)) containing the corner
(0,0), each with every cell able to reach the corner. For any finite
collection of tokens, each a (shape, starting cell), one program takes
every token to its corner. Taking all cells of all shapes as tokens
gives the universal program.

## The weighted count

Letters N, W weigh 1; S, E weigh ρ (a natural number). T = 2 + 2ρ.
For any machine (states σ, step : Dir → σ → σ) and f : σ → ℕ:

    W 0 s f     = f s
    W (L+1) s f = W L (step N s) f + ρ·W L (step S s) f
                + W L (step W s) f + ρ·W L (step E s) f

So W L s f = sum over words w of length L of weight(w)·f(run w s),
but defined by recursion, with no Finset of words.

Generic lemmas (all by induction on L):
1. W L s (const c) = c·T^L.
2. Monotone and additive in f; scalar multiples; finite sums.
3. W (a+b) s f = W a s (fun y => W b y f).
4. If W L s f < T^L then some word w of length L has f (run w s) = 0.
   (Contrapositive: if f ≥ 1 after every word, W ≥ T^L.)
5. Projection: if π commutes with the steps, W L s (g ∘ π) for the
   big machine equals W L (π s) g for the small one.
6. W depends only on f's values on a step-closed set containing s.

## One shape Y, δ(a,b) = a + b, o = (0,0), ind z = indicator of z

7. One-step balance, x, y ∈ Y:
   ρ^δ(y) · W 1 x (ind y) = ρ^δ(x) · W 1 y (ind x).
   (Case x = y trivial. Otherwise y is x's neighbour in one direction.)
8. L-step balance, x, z ∈ Y:
   ρ^δ(z) · W L x (ind z) = ρ^δ(x) · W L z (ind x).
   Induction on L. Left side: peel the first letter, use the
   hypothesis on each (step d x, z), gather with linearity into
   W L z (y ↦ Σ_d wt d · ρ^δ(step d x) · [y = step d x]), which on Y
   equals y ↦ ρ^δ(x) · W 1 y (ind x) by 7. Right side: by 3 with
   b = 1, W (L+1) z (ind x) = W L z (y ↦ W 1 y (ind x)).
9. Corner bound: ρ · W L o (away) ≤ |Y| · T^L, where away y = [y ≠ o].
   From 8 with x = o: for z ≠ o, ρ·W L o (ind z) ≤ ρ^δ(z)·W L o (ind z)
   = W L z (ind o) ≤ T^L. Sum over z ∈ Y \ {o}.

## Getting there

10. Block length n: every x ∈ Y has a word of length exactly n taking
    it home (take each cell's own route, pad with S: S at the corner
    stays). So W n x (ind o) ≥ 1, hence W n x away ≤ B − 1, B = T^n.
11. Away bound, for every x ∈ Y and every k, with c = |Y|:
    ρ · W (k·n) x away ≤ c·B^k + ρ·(B−1)^k.
    Induction on k: W ((k+1)n) x away = W n x (y ↦ W (kn) y away) by 3.
    For y = o use 9 (no ρ(B−1)^k term); for y ≠ o the hypothesis. So
    ρ·W (kn) y away ≤ c·B^k + away(y)·ρ(B−1)^k, and
    W n x of that = c·B^k·B + ρ(B−1)^k · W n x away ≤ c·B^(k+1) + ρ(B−1)^(k+1).

## All tokens at once

12. Big machine: state = positions of all tokens. bad(s) = number of
    tokens not home. By 2 and 5, W L s bad = Σ_t W L (x_t) away.
13. Choose ρ = C + 2 where C = Σ_t |Y_t|; n common to all shapes;
    b = B − 1; k = K·ρ·b where K = number of tokens. Then
    (b+1)^k ≥ (1 + k/b)·b^k ≥ K·ρ·b^k   [Bernoulli; prove
    (b+1)^k · b ≥ b^(k+1) + k·b^k by induction], so
    ρ·W L s bad ≤ C·B^k + K·ρ·b^k ≤ (C+1)·B^k < ρ·B^k = ρ·T^L.
14. By 4, some word of length L leaves bad = 0: everyone home.

## What will not be in it

No bound on the program's length worth having; no construction. It is
existence, as in the paper and in Tween's note.
