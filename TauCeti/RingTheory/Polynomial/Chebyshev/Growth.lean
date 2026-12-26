/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Mathlib.Algebra.Order.Ring.Defs
import scripts.DocRoles

set_option doc.verso true

/-!
# Growth of the rescaled Chebyshev polynomials of the second kind from $`2` on

Mathlib's rescaled Chebyshev polynomials of the second kind {name}`Polynomial.Chebyshev.S` $`R` $`n`
take the value $`n + 1` at $`2` ({name}`Polynomial.Chebyshev.S_eval_two`). This file shows that at
every point $`t \ge 2` of an ordered commutative ring they grow at least as fast: the values
$`S_n(t)`, $`n \ge 0`, increase by at least $`1` at each step, so $`n + 1 \le S_n(t)`. In particular
$`1 \le S_n(t)`, the map $`n \mapsto S_n(t)` is monotone (strictly so in a nontrivial ring), and
$`0 \le S_{n-1}(t)` for all $`n \ge 0`.

The values $`S_n(t)` are the coefficients of the powers of a product of two reflections whose Cartan
product is $`t + 2`. For $`t \ge 2` the product is a shear or a hyperbolic transformation, and the
growth proved here shows that it has infinite order. The file also records the value $`S_3(1) = -1`,
which rules out the order $`3` for Cartan product $`3`, and the value of $`S_n` at the image of an
integer, which transports the growth bound from $`\mathbb{Z}` to any ring.

## Main results

* {forward}`Polynomial.Chebyshev.S_eval_add_one_le`: $`S_n(t) + 1 \le S_{n+1}(t)` for $`t \ge 2` and
  $`n \ge 0`.
* {forward}`Polynomial.Chebyshev.natCast_add_one_le_S_eval`: $`n + 1 \le S_n(t)` for $`t \ge 2` and
  $`n \ge 0`.
* {forward}`Polynomial.Chebyshev.one_le_S_eval`,
  {forward}`Polynomial.Chebyshev.nonneg_S_eval_sub_one`: $`1 \le S_n(t)` and $`0 \le S_{n-1}(t)` for
  $`t \ge 2` and $`n \ge 0`.
* {forward}`Polynomial.Chebyshev.monotone_S_eval`,
  {forward}`Polynomial.Chebyshev.strictMono_S_eval`: $`n \mapsto S_n(t)` is monotone, and strictly
  monotone in a nontrivial ring, for $`t \ge 2`.
* {forward}`Polynomial.Chebyshev.S_three_eval_one`: $`S_3(1) = -1`.
* {forward}`Polynomial.Chebyshev.S_eval_intCast`: $`S_n` over $`R` at the image of an integer $`c`
  is the image of $`S_n` over $`\mathbb{Z}` at $`c`.
-/

public section

namespace Polynomial.Chebyshev

/-- $`S_3(1) = -1`: at $`t = 1` the values $`S_n(t)` run through $`1, 1, 0, -1`. -/
theorem S_three_eval_one (R : Type*) [CommRing R] : (S R 3).eval (1 : R) = -1 := by
  have h : S R (3 : ℤ) = X * S R 2 - S R 1 := by simpa using S_add_two R (1 : ℤ)
  simp [h, S_one, S_two]

/-- The value of $`S_n` over {lean}`R` at the image of an integer {lean}`c` is the image of its
value over $`\mathbb{Z}` at {lean}`c`. -/
theorem S_eval_intCast (R : Type*) [CommRing R] (n c : ℤ) :
    (S R n).eval (c : R) = (((S ℤ n).eval c : ℤ) : R) := by
  rw [← map_S (Int.castRingHom R), eval_intCast_map, eq_intCast, Int.cast_id]

variable {R : Type*} [CommRing R] [PartialOrder R] [IsOrderedRing R] {t : R}

/-- Positivity and the unit step at once, so that the induction can use the positivity of
$`S_n(t)`. -/
private theorem one_le_S_eval_and_step (ht : 2 ≤ t) :
    ∀ n : ℕ, 1 ≤ (S R n).eval t ∧ (S R n).eval t + 1 ≤ (S R (n + 1 : ℕ)).eval t
  | 0 => by
    refine ⟨by simp, ?_⟩
    simpa [one_add_one_eq_two] using ht
  | n + 1 => by
    obtain ⟨h1, hstep⟩ := one_le_S_eval_and_step ht n
    have h1' : 1 ≤ (S R (n + 1 : ℕ)).eval t :=
      le_trans h1 (le_trans (le_add_of_nonneg_right zero_le_one) hstep)
    have hnonneg : 0 ≤ (S R (n + 1 : ℕ)).eval t := le_trans zero_le_one h1'
    have hrec : (S R (n + 2 : ℕ)).eval t =
        t * (S R (n + 1 : ℕ)).eval t - (S R n).eval t := by
      have hcast : ((n + 2 : ℕ) : ℤ) = (n : ℤ) + 2 := by push_cast; ring
      have hcast1 : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by push_cast; ring
      rw [hcast, S_add_two, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, hcast1]
    -- `Sₙ₊₂(t) = t Sₙ₊₁(t) - Sₙ(t) ≥ 2 Sₙ₊₁(t) - Sₙ(t)`, since `Sₙ₊₁(t) ≥ 0`.
    have hmul : 2 * (S R (n + 1 : ℕ)).eval t ≤ t * (S R (n + 1 : ℕ)).eval t :=
      mul_le_mul_of_nonneg_right ht hnonneg
    have hstep' : (S R (n + 1 : ℕ)).eval t + 1 ≤ (S R (n + 2 : ℕ)).eval t := by
      rw [hrec]
      have hsub : (S R (n + 1 : ℕ)).eval t + 1 ≤
          2 * (S R (n + 1 : ℕ)).eval t - (S R n).eval t := by
        rw [two_mul, add_sub_assoc]
        exact add_le_add_right (le_sub_iff_add_le'.mpr hstep) _
      exact le_trans hsub (sub_le_sub_right hmul _)
    exact ⟨h1', hstep'⟩

/-- At a point $`t \ge 2` the values $`S_n(t)` increase by at least $`1` at each step. -/
theorem S_eval_add_one_le (ht : 2 ≤ t) (n : ℕ) :
    (S R n).eval t + 1 ≤ (S R (n + 1)).eval t := by
  simpa using (one_le_S_eval_and_step ht n).2

/-- At a point $`t \ge 2` the value $`S_n(t)` is at least its value $`n + 1` at $`2`. -/
theorem natCast_add_one_le_S_eval (ht : 2 ≤ t) : ∀ n : ℕ, (n + 1 : R) ≤ (S R n).eval t
  | 0 => by simp
  | n + 1 => by
    have ih := natCast_add_one_le_S_eval ht n
    push_cast
    exact le_trans (add_le_add_left ih 1) (S_eval_add_one_le ht n)

/-- At a point $`t \ge 2` every value $`S_n(t)`, $`n \ge 0`, is at least $`1`. -/
theorem one_le_S_eval (ht : 2 ≤ t) (n : ℕ) : 1 ≤ (S R n).eval t :=
  (one_le_S_eval_and_step ht n).1

/-- At a point $`t \ge 2`, $`n \mapsto S_n(t)` is monotone on $`\mathbb{N}`. -/
theorem monotone_S_eval (ht : 2 ≤ t) : Monotone fun n : ℕ ↦ (S R n).eval t :=
  monotone_nat_of_le_succ fun n ↦
    le_trans (le_add_of_nonneg_right zero_le_one) (one_le_S_eval_and_step ht n).2

/-- At a point $`t \ge 2` of a nontrivial ordered commutative ring, $`n \mapsto S_n(t)` is strictly
monotone on $`\mathbb{N}`. -/
theorem strictMono_S_eval [Nontrivial R] (ht : 2 ≤ t) : StrictMono fun n : ℕ ↦ (S R n).eval t :=
  strictMono_nat_of_lt_succ fun n ↦
    lt_of_lt_of_le (lt_add_of_pos_right _ zero_lt_one) (one_le_S_eval_and_step ht n).2

/-- At a point $`t \ge 2` every value $`S_{n-1}(t)`, $`n \ge 0`, is nonnegative: it vanishes at
$`n = 0` and is at least $`1` for $`n \ge 1`. -/
theorem nonneg_S_eval_sub_one (ht : 2 ≤ t) : ∀ n : ℕ, 0 ≤ (S R ((n : ℤ) - 1)).eval t
  | 0 => by simp
  | n + 1 => by
    simpa [Nat.cast_add, add_sub_cancel_right] using le_trans zero_le_one (one_le_S_eval ht n)

end Polynomial.Chebyshev
