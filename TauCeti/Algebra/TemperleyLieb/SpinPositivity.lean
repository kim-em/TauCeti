/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TemperleyLieb.MarkovTrace
public import TauCeti.Algebra.TemperleyLieb.Star
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Tactic.LinearCombination
import scripts.DocRoles

set_option doc.verso true

/-!
# Positivity of the Markov trace for loop values at least two

For a real loop value $`\delta`, the analytic adjoint and a Markov trace $`\operatorname{tr}` give
the Hermitian forms $`(x, y) \mapsto \operatorname{tr}(n, x^\star y)` on the Temperley–Lieb
algebras. This file proves that these forms are positive semidefinite on every number of strands
when $`\delta \ge 2`. This is the half of the sufficiency direction of Jones's positivity theorem
covering the continuous part $`[2, \infty)` of the admissible loop parameters; the discrete series
$`2 \cos (\pi / m)` is not treated here.

The proof uses the spin model of {name}`TauCeti.TemperleyLieb.markovTrace`. Write
$`\delta = r + r^{-1}` with $`r > 0` and take $`q = -r`, so that $`\delta = -(q + q^{-1})`. In the
spin model the cup vector is the cap covector scaled by $`-q = r`, so each generator acts by the
real symmetric matrix $`r \cdot \operatorname{cap}^T \operatorname{cap}`, and the spin
representation is a star representation into matrices with the conjugate transpose. The weights of
the spin configurations are products of $`r` and $`r^{-1}`, hence positive. So the trace of
$`x^\star x` is the weighted sum $`\sum_s w_s \sum_t |A(t, s)|^2` over the entries of the matrix
$`A` of $`x`, which is nonnegative. By uniqueness of the Markov trace the same holds for every
Markov trace.

The general statements are over a commutative star-ordered ring $`R` that is an ordered ring, such
as $`\mathbb{R}` or $`\mathbb{C}` with its partial order {name}`Complex.partialOrder` (scoped in the
namespace ComplexOrder), for a unit $`q` with $`0 \le -q`.

## Main results

* {forward}`TauCeti.TemperleyLieb.conjTranspose_spinGenerator`: for self-adjoint $`q`, the generator
  matrices of the spin model are self-adjoint.
* {forward}`TauCeti.TemperleyLieb.spinRep_star`: for self-adjoint $`q`, the spin representation
  carries the analytic adjoint to the conjugate transpose.
* {forward}`TauCeti.TemperleyLieb.markovTrace_star_mul_self_nonneg`: for $`0 \le -q`, the spin-model
  trace of $`x^\star x` is nonnegative.
* {forward}`TauCeti.TemperleyLieb.IsMarkovTrace.map_star_mul_self_nonneg`: the same for every Markov
  trace at the loop value $`-(q + q^{-1})`.
* {forward}`TauCeti.TemperleyLieb.IsMarkovTrace.map_star_mul_self_nonneg_of_two_le`: over
  $`\mathbb{C}`, for real $`\delta \ge 2` the Hermitian forms of a Markov trace are positive
  semidefinite on every number of strands.

## References

* V. F. R. Jones, _Index for subfactors_, Invent. Math. 72 (1983), 1–25.
* D. Penneys, _Unitary Quantum Symmetries Lite_, Part I, Chapter 4, Theorem 4.3.17.
* L. H. Kauffman, _State models and the Jones polynomial_, Topology 26 (1987), 395–407.
-/

public section

open Matrix

namespace TauCeti.TemperleyLieb

variable {R : Type*} [CommRing R] [StarRing R] {q : Rˣ} {n : ℕ}

section Star

/-- For self-adjoint {lean}`q`, the cap covector of the spin model has self-adjoint entries. -/
@[simp] theorem star_spinCap (hq : IsSelfAdjoint (q : R)) (x y : Bool) :
    star (spinCap q x y) = spinCap q x y := by
  cases x <;> cases y <;> simp [(Ring.inverse_unit q ▸ hq.ringInverse).star_eq]

/-- For self-adjoint {lean}`q`, the generator matrices of the spin model are self-adjoint: each is
$`-q` times the matrix $`\operatorname{cap}^T \operatorname{cap}` on the two strands it caps. -/
@[simp] theorem conjTranspose_spinGenerator (hq : IsSelfAdjoint (q : R)) (j k : Fin n) :
    (spinGenerator q j k)ᴴ = spinGenerator q j k := by
  ext s t
  rw [conjTranspose_apply, spinGenerator_apply, spinGenerator_apply]
  simp only [eq_comm (a := s _)]
  split_ifs
  · rw [star_mul, star_spinCap hq, spinCup_eq_neg_mul_spinCap, star_mul, star_spinCap hq,
      star_neg, hq.star_eq, spinCup_eq_neg_mul_spinCap]
    ring
  · exact star_zero R

/-- For self-adjoint {lean}`q`, the spin representation carries the analytic adjoint of the
Temperley–Lieb algebra to the conjugate transpose of matrices. -/
@[simp] theorem spinRep_star {δ : R} [Fact (IsSelfAdjoint δ)] (hq : IsSelfAdjoint (q : R))
    (hδ : δ = -((q : R) + ((q⁻¹ : Rˣ) : R))) (x : TemperleyLieb R δ n) :
    spinRep q hδ (star x) = (spinRep q hδ x)ᴴ := by
  refine (map_star_iff.mpr fun i ↦ ?_) x
  rw [spinRep_e, IsSelfAdjoint, star_eq_conjTranspose, conjTranspose_spinGenerator hq]

end Star

section Order

variable [PartialOrder R] [StarOrderedRing R] [IsOrderedRing R]

/-- For $`0 \le -q`, the weight of every spin configuration is nonnegative: it is a product of the
single-spin weights $`-q` and $`-q^{-1}`, both nonnegative. -/
theorem spinWeight_nonneg (hq : 0 ≤ -(q : R)) (s : Fin n → Bool) : 0 ≤ spinWeight q s := by
  have hsa : IsSelfAdjoint (q : R) := by simpa using hq.isSelfAdjoint.neg
  have hinv : 0 ≤ -((q⁻¹ : Rˣ) : R) := by
    have h := (Ring.inverse_unit q ▸ hsa.ringInverse).conjugate_nonneg hq
    rwa [mul_neg, Units.inv_mul, neg_mul, one_mul] at h
  rw [spinWeight_def]
  refine Finset.prod_nonneg fun l _ ↦ ?_
  cases s l
  · simpa using hinv
  · simpa using hq

/-- *Positivity of the spin-model trace.* For a unit {lean}`q` with $`0 \le -q`, the Markov trace
{name}`TauCeti.TemperleyLieb.markovTrace` at the loop value $`\delta = -(q + q^{-1})` is nonnegative
on every element of the form $`x^\star x`. -/
theorem markovTrace_star_mul_self_nonneg {δ : R} [Fact (IsSelfAdjoint δ)] (hq : 0 ≤ -(q : R))
    (hδ : δ = -((q : R) + ((q⁻¹ : Rˣ) : R))) (x : TemperleyLieb R δ n) :
    0 ≤ markovTrace q hδ (star x * x) := by
  have hsa : IsSelfAdjoint (q : R) := by simpa using hq.isSelfAdjoint.neg
  -- The trace of `D * Aᴴ * A` is the trace of `A * D * Aᴴ`, with `D` a nonnegative diagonal.
  rw [markovTrace_apply, map_mul, spinRep_star hsa, ← mul_assoc, trace_mul_comm, ← mul_assoc]
  exact ((posSemidef_diagonal_iff.2 (spinWeight_nonneg hq)).mul_mul_conjTranspose_same
    _).trace_nonneg

/-- *Positivity of a Markov trace.* For a unit {lean}`q` with $`0 \le -q`, every Markov trace at the
loop value $`\delta = -(q + q^{-1})` is nonnegative on every element of the form $`x^\star x`. -/
theorem IsMarkovTrace.map_star_mul_self_nonneg {δ : R} [Fact (IsSelfAdjoint δ)]
    {tr : ∀ n : ℕ, TemperleyLieb R δ n →ₗ[R] R} (htr : IsMarkovTrace R δ tr) (hq : 0 ≤ -(q : R))
    (hδ : δ = -((q : R) + ((q⁻¹ : Rˣ) : R))) (x : TemperleyLieb R δ n) :
    0 ≤ tr n (star x * x) := by
  rw [htr.eq_markovTrace q hδ]
  exact markovTrace_star_mul_self_nonneg hq hδ x

end Order

open scoped ComplexOrder

/-- *Positivity for loop values at least two.* For a real loop value $`\delta \ge 2`, the Hermitian
forms $`(x, y) \mapsto \operatorname{tr}(n, x^\star y)` of a Markov trace on the complex
Temperley–Lieb algebras are positive semidefinite on every number of strands. -/
theorem IsMarkovTrace.map_star_mul_self_nonneg_of_two_le {δ : ℝ}
    {tr : ∀ n : ℕ, TemperleyLieb ℂ (δ : ℂ) n →ₗ[ℂ] ℂ} (htr : IsMarkovTrace ℂ (δ : ℂ) tr)
    (hδ : 2 ≤ δ) (x : TemperleyLieb ℂ (δ : ℂ) n) : 0 ≤ tr n (star x * x) := by
  -- Write `δ = r + r⁻¹` with `r = (δ + √(δ ^ 2 - 4)) / 2 > 0`, and take `q = -r`.
  set r : ℝ := (δ + √(δ ^ 2 - 4)) / 2 with hr_def
  have hr : 0 < r := by positivity
  have hrinv : r⁻¹ = δ - r := by
    refine inv_eq_of_mul_eq_one_right ?_
    have hsq := Real.sq_sqrt (show 0 ≤ δ ^ 2 - 4 by nlinarith)
    rw [hr_def]
    linear_combination -hsq / 4
  let q : ℂˣ := Units.mk0 (-(r : ℂ)) (by simpa using hr.ne')
  refine htr.map_star_mul_self_nonneg (q := q) (by simpa [q] using hr.le) ?_ x
  simp only [q, Units.val_inv_eq_inv_val, Units.val_mk0, inv_neg, neg_add, neg_neg,
    ← Complex.ofReal_inv, hrinv, Complex.ofReal_sub]
  ring

end TauCeti.TemperleyLieb
