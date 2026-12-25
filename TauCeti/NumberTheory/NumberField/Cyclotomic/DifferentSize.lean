/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.NumberTheory.NumberField.CMField
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Analysis.Real.Sqrt
import TauCeti.Analysis.Complex.NormSq
import TauCeti.NumberTheory.NumberField.CMField.Basic
import TauCeti.NumberTheory.NumberField.InfinitePlace.Basic
import TauCeti.RingTheory.Polynomial.Cyclotomic.Expand
import scripts.DocRoles

set_option doc.verso true

/-!
# Archimedean sizes of cyclotomic different generators

In a quadratic cyclotomic compositum the absolute different can have a generator of the form
$`u \cdot \Phi'(\zeta) \cdot \eta`, with $`u` a root of unity and $`\eta` the quadratic different
generator. When the level grows without introducing new prime factors, the size of this expression
at each complex embedding is the tower factor times $`\sqrt{|}\eta^2|`, up to a multiplicative error
controlled by the base cyclotomic polynomial alone.

The factorization of the size follows the source's corresponding lemma in
[grh/src/New/Derivatives/Field/ChosenPlaces.lean](https://github.com/lsernau/grh-lean/blob/72fead1/grh/src/New/Derivatives/Field/ChosenPlaces.lean)
of lsernau/grh-lean at commit 72fead1, using
{name}`TauCeti.exists_pos_norm_eval_derivative_cyclotomic_mul` for the cyclotomic factor.

The factorization only uses the size of the correction $`u`: at a complex embedding $`\sigma` with
$`\|\sigma u\| = 1` the size is $`A \cdot m \cdot \|\sigma b\|`
({forward}`RingHom.exists_pos_norm_apply_cyclotomic_different_eq_of_norm_eq`), and likewise at an
infinite place $`v` with $`v(u) = 1` it is $`A \cdot m \cdot v b`
({forward}`NumberField.InfinitePlace.exists_pos_apply_cyclotomic_different_generator_of_apply_eq`).
In a CM field this is the case for a correction $`u` with $`u \cdot \operatorname{conj}(u) = 1`, and
a square root $`b` of $`-d` has size $`\sqrt{d}`.
-/

public section

open Polynomial

namespace RingHom

/-- At a complex embedding {lean}`σ` with {lean}`‖σ u‖ = 1`, the norm of
$`u \cdot \Phi'_{n\cdot m}(\zeta) \cdot b` is $`A \cdot m \cdot \|\sigma b\|`. The positive factor
$`A` has absolute logarithm at most $`\sum |\log \|\Phi'_n(w)\||` over the primitive {lean}`n`th
roots of unity. Here every prime divisor of {lean}`m` divides {lean}`n`, and the image of {lean}`ζ`
is primitive of order $`n\cdot m`. -/
theorem exists_pos_norm_apply_cyclotomic_different_eq_of_norm_eq {E : Type*} [Ring E]
    (σ : E →+* ℂ) {n m : ℕ} {u ζ b : E} (hn : n ≠ 0)
    (hsupport : m.primeFactors ⊆ n.primeFactors) (hζ : IsPrimitiveRoot (σ ζ) (n * m))
    (hu : ‖σ u‖ = 1) :
    ∃ A : ℝ, 0 < A ∧
      ‖σ (u * (cyclotomic (n * m) E).derivative.eval ζ * b)‖ = A * m * ‖σ b‖ ∧
      |Real.log A| ≤ ∑ w ∈ primitiveRoots n ℂ,
        |Real.log ‖(cyclotomic n ℂ).derivative.eval w‖| := by
  obtain rfl | hm := eq_or_ne m 0
  · exact ⟨1, one_pos, by simp, by simp [Finset.sum_nonneg]⟩
  obtain ⟨A, hA, hder, hlog⟩ := TauCeti.exists_pos_norm_eval_derivative_cyclotomic_mul
    (mul_ne_zero hn hm) hsupport hζ
  refine ⟨A, hA, ?_, hlog⟩
  have hmap : σ ((cyclotomic (n * m) E).derivative.eval ζ) =
      (cyclotomic (n * m) ℂ).derivative.eval (σ ζ) := by
    rw [← eval_map_apply, ← derivative_map, map_cyclotomic]
  simp only [map_mul, norm_mul, hu, one_mul, hmap, hder, mul_comm (m : ℝ) A]

/-- At a complex embedding, the norm of $`u \cdot \Phi'_{n\cdot m}(\zeta) \cdot \eta`, with
{lean}`u` a root of unity and $`\eta^2 = D`, is $`A \cdot m \cdot \sqrt{|}D|`. The positive factor
$`A` has absolute logarithm at most $`\sum |\log \|\Phi'_n(w)\||` over the primitive {lean}`n`th
roots of unity. Here every prime divisor of {lean}`m` divides {lean}`n`, and the image of {lean}`ζ`
is primitive of order $`n\cdot m`. -/
theorem exists_pos_norm_apply_cyclotomic_different_eq {E : Type*} [Ring E] (σ : E →+* ℂ)
    {n m : ℕ} {D : ℤ} {u ζ η : E} (hn : n ≠ 0) (hsupport : m.primeFactors ⊆ n.primeFactors)
    (hu : IsOfFinOrder u) (hζ : IsPrimitiveRoot (σ ζ) (n * m)) (hη : η ^ 2 = (D : E)) :
    ∃ A : ℝ, 0 < A ∧
      ‖σ (u * (cyclotomic (n * m) E).derivative.eval ζ * η)‖ = A * m * √|(D : ℝ)| ∧
      |Real.log A| ≤ ∑ w ∈ primitiveRoots n ℂ,
        |Real.log ‖(cyclotomic n ℂ).derivative.eval w‖| := by
  rw [← σ.norm_apply_eq_sqrt_abs_of_sq_eq_intCast hη]
  exact σ.exists_pos_norm_apply_cyclotomic_different_eq_of_norm_eq hn hsupport hζ
    (σ.toMonoidHom.isOfFinOrder hu).norm_eq_one

end RingHom

open NumberField.IsCMField

namespace NumberField.InfinitePlace

/-- At an infinite place {lean}`v` with {lean}`v u = 1`, the product of {lean}`u`, a cyclotomic
derivative at a primitive root of order $`n \cdot m`, and {lean}`b` has size
$`A \cdot m \cdot v(b)`. If {lean}`m` introduces no new primes, the logarithmic size of $`A` is
bounded by the sum of absolute logarithms of the derivative sizes at level {lean}`n`. -/
theorem exists_pos_apply_cyclotomic_different_generator_of_apply_eq {E : Type*} [Field E]
    (v : InfinitePlace E) {n m : ℕ} {ζ u b : E} (hn : n ≠ 0)
    (hprimes : m.primeFactors ⊆ n.primeFactors) (hζ : IsPrimitiveRoot ζ (n * m))
    (hu : v u = 1) :
    ∃ A : ℝ, 0 < A ∧
      v (u * (cyclotomic (n * m) E).derivative.eval ζ * b) = A * m * v b ∧
      |Real.log A| ≤ ∑ w ∈ primitiveRoots n ℂ, |Real.log ‖(cyclotomic n ℂ).derivative.eval w‖| := by
  simpa only [norm_embedding_eq] using
    v.embedding.exists_pos_norm_apply_cyclotomic_different_eq_of_norm_eq (b := b) hn hprimes
      (hζ.map_of_injective v.embedding.injective) ((v.norm_embedding_eq u).trans hu)

/-- At an infinite place of a CM field, the product of a norm-one correction, a cyclotomic
derivative at a primitive root of order $`n \cdot m`, and a square root of $`-d` has size
$`A \cdot m \cdot \sqrt{d}`. If {lean}`m` introduces no new primes, the logarithmic size of $`A` is
bounded by the sum of absolute logarithms of the derivative sizes at level {lean}`n`. -/
theorem exists_pos_apply_cyclotomic_different_generator {E : Type*} [Field E] [CharZero E]
    [IsCMField E] [Algebra.IsIntegral ℚ E] (v : InfinitePlace E) {n m d : ℕ} {ζ u b : E}
    (hn : n ≠ 0) (hprimes : m.primeFactors ⊆ n.primeFactors)
    (hζ : IsPrimitiveRoot ζ (n * m)) (hu : u * complexConj E u = 1) (hb : b ^ 2 = -(d : E)) :
    ∃ A : ℝ, 0 < A ∧
      v (u * (cyclotomic (n * m) E).derivative.eval ζ * b) = A * m * √(d : ℝ) ∧
      |Real.log A| ≤ ∑ w ∈ primitiveRoots n ℂ,
        |Real.log ‖(cyclotomic n ℂ).derivative.eval w‖| := by
  rw [← v.apply_eq_sqrt_of_sq_eq_neg_natCast hb]
  exact v.exists_pos_apply_cyclotomic_different_generator_of_apply_eq hn hprimes hζ
    (v.apply_eq_one_of_mul_complexConj_eq_one hu)

end NumberField.InfinitePlace
