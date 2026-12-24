/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Manifold
import TauCeti.Geometry.Symplectic.Floer.Manifold.Integral
import TauCeti.Algebra.BigOperators.Finset.WeightedVariance
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Geometry.Manifold.Algebra.Structures
import TauCeti.Geometry.Symplectic.Hamiltonian.Manifold.Naturality
import scripts.DocRoles

set_option doc.verso true

/-!
# Convex combinations of Hamiltonian perturbation data

Floer-theoretic constructions do not depend on the choice of Hamiltonian perturbation data
$`K = K_s ds + K_t dt`. The comparison between two choices $`K^0`, $`K^1` with the same ends uses
the path $`(1 - \lambda) K^0 + \lambda K^1`, and comparisons between several choices use families
parametrized by a simplex, $`\sum \lambda_i K^i` with $`\lambda_i \ge 0` and $`\sum \lambda_i = 1`.
Patching local data by a partition of unity $`\beta_i` on the domain produces the same kind of
combination with domain-dependent weights. Since the energy identity turns curvature bounds into
energy bounds, compactness for such a family needs a bound on the curvature of the combination that
is uniform in the weights.

The target is a manifold $`M` with a smooth two-form $`\omega`, such as a closed symplectic
manifold, and the Hamiltonian vector fields and Poisson brackets are the intrinsic ones of
{module}`TauCeti.Geometry.Symplectic.Hamiltonian.Manifold` and
{module}`TauCeti.Geometry.Symplectic.Hamiltonian.Manifold.PoissonBracket`. The curvature
$`R_K = \partial_s K_t - \partial_t K_s - \{K_s, K_t\}`
({name}`TauCeti.SmoothTwoForm.hamiltonianCurvature`) is linear in $`K` up to the quadratic Poisson
bracket term. If the weights $`\beta_i` sum to $`1` at the domain point, the defect of this
quadratic term is a variance:

$`R_{\sum \beta_i K^i} = \sum \beta_i R_{K^i} + \frac{1}{2} \sum_i \sum_j \beta_i \beta_j \{K^i_s - K^j_s, K^i_t - K^j_t\}`
$`\quad + \sum ((\partial_s \beta_i) K^i_t - (\partial_t \beta_i) K^i_s)`

({forward (full := TauCeti.SmoothTwoForm.hamiltonianCurvature_sum_mul)}`SmoothTwoForm.hamiltonianCurvature_sum_mul`).
The middle term only involves the differences of the data, so it vanishes wherever the data agree,
and the last term vanishes for constant weights. Consequently:

* for constant weights in the standard simplex, $`|R_{\sum \lambda_i K^i}|` is at most
  $`M_0 + P / 2` whenever $`M_0` bounds every $`|R_{K^i}|` and $`P` bounds every
  $`|\{K^i_s - K^j_s, K^i_t - K^j_t\}|`
  ({forward (full := TauCeti.SmoothTwoForm.abs_hamiltonianCurvature_sum_const_mul_le)}`SmoothTwoForm.abs_hamiltonianCurvature_sum_const_mul_le`),
  and the same holds after integration along a map
  ({forward (full := TauCeti.SmoothTwoForm.integral_abs_hamiltonianCurvature_sum_const_mul_le)}`SmoothTwoForm.integral_abs_hamiltonianCurvature_sum_const_mul_le`)
  and, for a nondegenerate form, for the difference between the Floer energy over a rectangle and
  its topological part
  ({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.abs_integral_floerEnergyDensity_sum_const_mul_sub_le)}`SmoothTwoForm.IsNondegenerate.abs_integral_floerEnergyDensity_sum_const_mul_sub_le`);
* where all the data agree near a point, so does every combination with weights summing to $`1`, and
  its curvature is the common curvature
  ({forward (full := TauCeti.SmoothTwoForm.hamiltonianCurvature_sum_mul_of_eventuallyEq)}`SmoothTwoForm.hamiltonianCurvature_sum_mul_of_eventuallyEq`).
  On cylindrical ends where the data all equal $`H_t dt`, the curvature of every member of the
  family therefore vanishes.

For two data,
{forward (full := TauCeti.SmoothTwoForm.hamiltonianCurvature_one_sub_mul_add_mul)}`SmoothTwoForm.hamiltonianCurvature_one_sub_mul_add_mul`
is the formula for $`(1 - \beta) K^0 + \beta K^1`, with cross term
$`(\beta - \beta^2) \{K^1_s - K^0_s, K^1_t - K^0_t\}`. The case $`K^0 = 0` is the cutoff formula
{name (scope := "TauCeti.Geometry.Symplectic.Floer.Cutoff")}`TauCeti.SymplecticForm.hamiltonianCurvature_mul`
for a vector space target, which holds without the target differentiability needed here to expand
the Poisson bracket of a sum.

A symplectic vector space $`(V, \omega)` is the case of the constant form
{name}`TauCeti.SymplecticForm.constSmooth`; the corresponding {name}`TauCeti.SymplecticForm`
statements are derived from the manifold ones. For a vector space target the energy estimate needs
no integrability hypotheses
({forward (full := TauCeti.SymplecticForm.abs_integral_floerEnergyDensity_sum_const_mul_sub_le)}`SymplecticForm.abs_integral_floerEnergyDensity_sum_const_mul_sub_le`),
since the energy identity {name}`TauCeti.SymplecticForm.integral_floerEnergyDensity` provides them.

These are statements about the perturbation data and the energy identity; no moduli space,
compactness theorem or transversality is asserted.

## Main results

* {forward (full := TauCeti.SmoothTwoForm.hamiltonianCurvature_sum_mul)}`SmoothTwoForm.hamiltonianCurvature_sum_mul`:
  the curvature of $`\sum \beta_i K^i` with weights summing to $`1`.
* {forward (full := TauCeti.SmoothTwoForm.hamiltonianCurvature_one_sub_mul_add_mul)}`SmoothTwoForm.hamiltonianCurvature_one_sub_mul_add_mul`:
  the case of two data.
* {forward (full := TauCeti.SmoothTwoForm.abs_hamiltonianCurvature_sum_const_mul_le)}`SmoothTwoForm.abs_hamiltonianCurvature_sum_const_mul_le`:
  the pointwise bound, uniform over the simplex of constant weights.
* {forward (full := TauCeti.SmoothTwoForm.integral_abs_hamiltonianCurvature_sum_const_mul_le)}`SmoothTwoForm.integral_abs_hamiltonianCurvature_sum_const_mul_le`,
  {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.abs_integral_floerEnergyDensity_sum_const_mul_sub_le)}`SmoothTwoForm.IsNondegenerate.abs_integral_floerEnergyDensity_sum_const_mul_sub_le`:
  the integrated curvature and energy bounds, uniform over the simplex.
* {forward (full := TauCeti.SmoothTwoForm.hamiltonianCurvature_sum_mul_of_eventuallyEq)}`SmoothTwoForm.hamiltonianCurvature_sum_mul_of_eventuallyEq`:
  where the data agree, the combination has their common curvature.
* {forward (full := TauCeti.SymplecticForm.hamiltonianCurvature_sum_mul)}`SymplecticForm.hamiltonianCurvature_sum_mul`
  and the other {name}`TauCeti.SymplecticForm` statements: the same for a symplectic vector space.

## References

* D. McDuff and D. Salamon, _J-holomorphic curves and symplectic topology_, Section 8.1, on the
  curvature of Hamiltonian perturbations and the resulting energy bounds.
* P. Seidel, _Fukaya categories and Picard–Lefschetz theory_, Section 9, on the contractibility
  of the spaces of perturbation data and the families comparing different choices.
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped Manifold

/-! ### Manifold targets -/

namespace TauCeti.SmoothTwoForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (⊤ : ℕ∞) M] {ι : Type*} {s : Finset ι} {Ks Kt : ι → ℝ × ℝ → M → ℝ}

/-- *Curvature of a convex combination of perturbation data.* Let $`\beta_i` be weights on the
domain summing to $`1` at {lean}`z`. For a smooth two-form {lean}`ω` on a manifold, the curvature of
the combination $`\sum \beta_i K^i` of the perturbations $`K^i = K^i_s ds + K^i_t dt` is

$`\sum \beta_i R_{K^i} + \frac{1}{2} \sum_i \sum_j \beta_i \beta_j \{K^i_s - K^j_s, K^i_t - K^j_t\} + \sum ((\partial_s \beta_i) K^i_t - (\partial_t \beta_i) K^i_s)`.

The weights and data are assumed differentiable in the domain variable at {lean}`z`, and the data in
the target variable at {lean}`x`. -/
theorem hamiltonianCurvature_sum_mul (ω : SmoothTwoForm I M) {β : ι → ℝ × ℝ → ℝ} {z : ℝ × ℝ}
    {x : M} (hβ : ∀ i ∈ s, DifferentiableAt ℝ (β i) z)
    (hKs : ∀ i ∈ s, DifferentiableAt ℝ (fun w ↦ Ks i w x) z)
    (hKt : ∀ i ∈ s, DifferentiableAt ℝ (fun w ↦ Kt i w x) z)
    (hKs' : ∀ i ∈ s, MDifferentiableAt I 𝓘(ℝ) (Ks i z) x)
    (hKt' : ∀ i ∈ s, MDifferentiableAt I 𝓘(ℝ) (Kt i z) x) (hsum : ∑ i ∈ s, β i z = 1) :
    ω.hamiltonianCurvature (fun w y ↦ ∑ i ∈ s, β i w * Ks i w y)
        (fun w y ↦ ∑ i ∈ s, β i w * Kt i w y) z x =
      ∑ i ∈ s, β i z * ω.hamiltonianCurvature (Ks i) (Kt i) z x +
        (∑ i ∈ s, ∑ j ∈ s, β i z * β j z *
          ω.poissonBracket (Ks i z - Ks j z) (Kt i z - Kt j z) x) / 2 +
        ∑ i ∈ s, (fderiv ℝ (β i) z stdComplexLineReal * Kt i z x -
          fderiv ℝ (β i) z stdComplexLineImag * Ks i z x) := by
  -- The Poisson bracket terms, in terms of `Bᵢⱼ = {Kⁱ_s, Kʲ_t}`: the bracket of the combination is
  -- `∑ᵢ ∑ⱼ βᵢ βⱼ Bᵢⱼ`, and its defect from `∑ βᵢ Bᵢᵢ` is the variance term.
  have hvar := Finset.sum_sum_mul_smul_sub_sub_add_eq s hsum
    (fun i j ↦ ω.poissonBracket (Ks i z) (Kt j z) x)
  simp only [smul_eq_mul] at hvar
  have hmul {f : M → ℝ} (hf : MDifferentiableAt I 𝓘(ℝ) f x) (c : ℝ) :
      MDifferentiableAt I 𝓘(ℝ) (fun y ↦ c * f y) x := by
    simpa only [Pi.smul_def, smul_eq_mul] using hf.const_smul c
  have hsmul (c : ℝ) (f : M → ℝ) : (fun y ↦ c * f y) = c • f := by
    simp only [Pi.smul_def, smul_eq_mul]
  have hcomb : ω.poissonBracket (fun y ↦ ∑ i ∈ s, β i z * Ks i z y)
      (fun y ↦ ∑ i ∈ s, β i z * Kt i z y) x =
        ∑ i ∈ s, ∑ j ∈ s, β i z * β j z * ω.poissonBracket (Ks i z) (Kt j z) x := by
    rw [poissonBracket_fun_sum_left (F := fun i y ↦ β i z * Ks i z y)
      fun i hi ↦ hmul (hKs' i hi) _]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hsmul (β i z) (Ks i z),
      poissonBracket_const_smul_left, smul_eq_mul, poissonBracket_fun_sum_right
      (G := fun j y ↦ β j z * Kt j z y) fun j hj ↦ hmul (hKt' j hj) _, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hsmul (β j z) (Kt j z),
      poissonBracket_const_smul_right, smul_eq_mul]
    ring
  have hbracket : ∑ i ∈ s, ∑ j ∈ s, β i z * β j z *
      ω.poissonBracket (Ks i z - Ks j z) (Kt i z - Kt j z) x =
        ∑ i ∈ s, ∑ j ∈ s, β i z * β j z *
          (ω.poissonBracket (Ks i z) (Kt i z) x - ω.poissonBracket (Ks i z) (Kt j z) x -
            ω.poissonBracket (Ks j z) (Kt i z) x + ω.poissonBracket (Ks j z) (Kt j z) x) :=
    Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ by
      rw [poissonBracket_sub_left (hKs' i hi) (hKs' j hj),
        poissonBracket_sub_right (hKt' i hi) (hKt' j hj),
        poissonBracket_sub_right (hKt' i hi) (hKt' j hj)]
      ring
  -- The derivative of each component of the combination, by the product rule.
  have hderiv (K : ι → ℝ × ℝ → M → ℝ) (hK : ∀ i ∈ s, DifferentiableAt ℝ (fun w ↦ K i w x) z)
      (v : ℝ × ℝ) :
      fderiv ℝ (fun w ↦ ∑ i ∈ s, β i w * K i w x) z v =
        ∑ i ∈ s, (β i z * fderiv ℝ (fun w ↦ K i w x) z v + fderiv ℝ (β i) z v * K i z x) := by
    rw [fderiv_fun_sum (A := fun i w ↦ β i w * K i w x) fun i hi ↦ (hβ i hi).mul (hK i hi)]
    simp only [sum_apply]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [fderiv_fun_mul (hβ i hi) (hK i hi)]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  rw [hamiltonianCurvature_def, hderiv Ks hKs, hderiv Kt hKt, hcomb, hbracket, hvar]
  simp only [hamiltonianCurvature_def, mul_sub, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  ring

/-- *Curvature of an interpolation between two perturbation data.* For a smooth two-form on a
manifold and a weight {lean}`β` on the domain, the curvature of $`(1 - \beta) K^0 + \beta K^1` is

$`(1 - \beta) R_{K^0} + \beta R_{K^1} + (\beta - \beta^2) \{K^1_s - K^0_s, K^1_t - K^0_t\}`

plus the terms $`(\partial_s \beta) (K^1_t - K^0_t) - (\partial_t \beta) (K^1_s - K^0_s)` from the
derivative of {lean}`β`. -/
theorem hamiltonianCurvature_one_sub_mul_add_mul (ω : SmoothTwoForm I M)
    {Ks₀ Kt₀ Ks₁ Kt₁ : ℝ × ℝ → M → ℝ} {β : ℝ × ℝ → ℝ} {z : ℝ × ℝ} {x : M}
    (hβ : DifferentiableAt ℝ β z) (hKs₀ : DifferentiableAt ℝ (fun w ↦ Ks₀ w x) z)
    (hKt₀ : DifferentiableAt ℝ (fun w ↦ Kt₀ w x) z)
    (hKs₁ : DifferentiableAt ℝ (fun w ↦ Ks₁ w x) z)
    (hKt₁ : DifferentiableAt ℝ (fun w ↦ Kt₁ w x) z)
    (hKs₀' : MDifferentiableAt I 𝓘(ℝ) (Ks₀ z) x) (hKt₀' : MDifferentiableAt I 𝓘(ℝ) (Kt₀ z) x)
    (hKs₁' : MDifferentiableAt I 𝓘(ℝ) (Ks₁ z) x) (hKt₁' : MDifferentiableAt I 𝓘(ℝ) (Kt₁ z) x) :
    ω.hamiltonianCurvature (fun w y ↦ (1 - β w) * Ks₀ w y + β w * Ks₁ w y)
        (fun w y ↦ (1 - β w) * Kt₀ w y + β w * Kt₁ w y) z x =
      (1 - β z) * ω.hamiltonianCurvature Ks₀ Kt₀ z x + β z * ω.hamiltonianCurvature Ks₁ Kt₁ z x +
        (β z - β z ^ 2) * ω.poissonBracket (Ks₁ z - Ks₀ z) (Kt₁ z - Kt₀ z) x +
        fderiv ℝ β z stdComplexLineReal * (Kt₁ z x - Kt₀ z x) -
        fderiv ℝ β z stdComplexLineImag * (Ks₁ z x - Ks₀ z x) := by
  have h := ω.hamiltonianCurvature_sum_mul (s := Finset.univ) (β := ![fun w ↦ 1 - β w, β])
    (Ks := ![Ks₀, Ks₁]) (Kt := ![Kt₀, Kt₁]) (z := z) (x := x)
    (by simp [Fin.forall_fin_two, hβ])
    (by simp [Fin.forall_fin_two, hKs₀, hKs₁]) (by simp [Fin.forall_fin_two, hKt₀, hKt₁])
    (by simp [Fin.forall_fin_two, hKs₀', hKs₁']) (by simp [Fin.forall_fin_two, hKt₀', hKt₁'])
    (by simp)
  have hneg : Ks₀ z - Ks₁ z = -(Ks₁ z - Ks₀ z) ∧ Kt₀ z - Kt₁ z = -(Kt₁ z - Kt₀ z) :=
    ⟨(neg_sub _ _).symm, (neg_sub _ _).symm⟩
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, sub_self,
    poissonBracket_self, hneg.1, hneg.2, poissonBracket_neg_left, poissonBracket_neg_right,
    neg_neg, fderiv_const_sub, neg_apply] at h
  rw [h]
  ring

/-- *Curvature of a convex combination with constant weights.* For a smooth two-form on a
manifold and constant weights $`c_i` with $`\sum c_i = 1`, the curvature of $`\sum c_i K^i` is
$`\sum c_i R_{K^i} + \frac{1}{2} \sum_i \sum_j c_i c_j \{K^i_s - K^j_s, K^i_t - K^j_t\}`. -/
theorem hamiltonianCurvature_sum_const_mul (ω : SmoothTwoForm I M) (c : ι → ℝ) {z : ℝ × ℝ}
    {x : M} (hKs : ∀ i ∈ s, DifferentiableAt ℝ (fun w ↦ Ks i w x) z)
    (hKt : ∀ i ∈ s, DifferentiableAt ℝ (fun w ↦ Kt i w x) z)
    (hKs' : ∀ i ∈ s, MDifferentiableAt I 𝓘(ℝ) (Ks i z) x)
    (hKt' : ∀ i ∈ s, MDifferentiableAt I 𝓘(ℝ) (Kt i z) x) (hc : ∑ i ∈ s, c i = 1) :
    ω.hamiltonianCurvature (fun w y ↦ ∑ i ∈ s, c i * Ks i w y)
        (fun w y ↦ ∑ i ∈ s, c i * Kt i w y) z x =
      ∑ i ∈ s, c i * ω.hamiltonianCurvature (Ks i) (Kt i) z x +
        (∑ i ∈ s, ∑ j ∈ s, c i * c j *
          ω.poissonBracket (Ks i z - Ks j z) (Kt i z - Kt j z) x) / 2 := by
  simpa using ω.hamiltonianCurvature_sum_mul (β := fun i _ ↦ c i)
    (fun _ _ ↦ differentiableAt_const _) hKs hKt hKs' hKt' hc

/-- *Uniform pointwise curvature bound over the simplex.* For a smooth two-form on a manifold, let
{lean}`M₀` bound the curvatures $`|R_{K^i}|` and {lean}`P` bound the Poisson brackets
$`|\{K^i_s - K^j_s, K^i_t - K^j_t\}|` of the differences at $`(z, x)`. Then for all nonnegative
constant weights $`c_i` with $`\sum c_i = 1`, the curvature of $`\sum c_i K^i` is bounded by
$`M_0 + P / 2`. -/
theorem abs_hamiltonianCurvature_sum_const_mul_le (ω : SmoothTwoForm I M) {c : ι → ℝ}
    (hc₀ : ∀ i ∈ s, 0 ≤ c i) (hc : ∑ i ∈ s, c i = 1) {z : ℝ × ℝ} {x : M}
    (hKs : ∀ i ∈ s, DifferentiableAt ℝ (fun w ↦ Ks i w x) z)
    (hKt : ∀ i ∈ s, DifferentiableAt ℝ (fun w ↦ Kt i w x) z)
    (hKs' : ∀ i ∈ s, MDifferentiableAt I 𝓘(ℝ) (Ks i z) x)
    (hKt' : ∀ i ∈ s, MDifferentiableAt I 𝓘(ℝ) (Kt i z) x) {M₀ P : ℝ}
    (hM : ∀ i ∈ s, |ω.hamiltonianCurvature (Ks i) (Kt i) z x| ≤ M₀)
    (hP : ∀ i ∈ s, ∀ j ∈ s, |ω.poissonBracket (Ks i z - Ks j z) (Kt i z - Kt j z) x| ≤ P) :
    |ω.hamiltonianCurvature (fun w y ↦ ∑ i ∈ s, c i * Ks i w y)
        (fun w y ↦ ∑ i ∈ s, c i * Kt i w y) z x| ≤ M₀ + P / 2 := by
  rw [ω.hamiltonianCurvature_sum_const_mul c hKs hKt hKs' hKt' hc]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · -- The convex combination of the curvatures.
    calc |∑ i ∈ s, c i * ω.hamiltonianCurvature (Ks i) (Kt i) z x|
        ≤ ∑ i ∈ s, c i * M₀ := (Finset.abs_sum_le_sum_abs _ _).trans <|
          Finset.sum_le_sum fun i hi ↦ by
            rw [abs_mul, abs_of_nonneg (hc₀ i hi)]
            exact mul_le_mul_of_nonneg_left (hM i hi) (hc₀ i hi)
      _ = M₀ := by rw [← Finset.sum_mul, hc, one_mul]
  · -- The variance term.
    rw [abs_div, abs_two]
    gcongr
    calc |∑ i ∈ s, ∑ j ∈ s, c i * c j *
          ω.poissonBracket (Ks i z - Ks j z) (Kt i z - Kt j z) x|
        ≤ ∑ i ∈ s, ∑ j ∈ s, c i * c j * P :=
          (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun i hi ↦
            (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun j hj ↦ by
              rw [abs_mul, abs_of_nonneg (mul_nonneg (hc₀ i hi) (hc₀ j hj))]
              exact mul_le_mul_of_nonneg_left (hP i hi j hj) (mul_nonneg (hc₀ i hi) (hc₀ j hj))
      _ = P := by
          simp only [← Finset.sum_mul, ← Finset.mul_sum, hc, mul_one, one_mul]

/-- *Uniform integrated curvature bound over the simplex.* For a smooth two-form on a manifold, let
the data be differentiable in the domain variable at the points $`z` of a measurable set {lean}`D`
of the domain, and in the target variable at $`u(z)`. Let {lean}`M₀` and {lean}`P` bound the
curvatures $`|R_{K^i}|` and the Poisson brackets of the differences
$`|\{K^i_s - K^j_s, K^i_t - K^j_t\}|` along the map {lean}`u` over {lean}`D`. Then for all
nonnegative constant weights $`c_i` with $`\sum c_i = 1`, the integrated curvature of
$`\sum c_i K^i` along {lean}`u` over {lean}`D` is at most $`\int (M_0 + P / 2)`. -/
theorem integral_abs_hamiltonianCurvature_sum_const_mul_le (ω : SmoothTwoForm I M) {c : ι → ℝ}
    (hc₀ : ∀ i ∈ s, 0 ≤ c i) (hc : ∑ i ∈ s, c i = 1) (u : ℝ × ℝ → M) {D : Set (ℝ × ℝ)}
    (hD : MeasurableSet D)
    (hKs : ∀ z ∈ D, ∀ i ∈ s, DifferentiableAt ℝ (fun w ↦ Ks i w (u z)) z)
    (hKt : ∀ z ∈ D, ∀ i ∈ s, DifferentiableAt ℝ (fun w ↦ Kt i w (u z)) z)
    (hKs' : ∀ z ∈ D, ∀ i ∈ s, MDifferentiableAt I 𝓘(ℝ) (Ks i z) (u z))
    (hKt' : ∀ z ∈ D, ∀ i ∈ s, MDifferentiableAt I 𝓘(ℝ) (Kt i z) (u z))
    {M₀ P : ℝ × ℝ → ℝ}
    (hM : ∀ z ∈ D, ∀ i ∈ s, |ω.hamiltonianCurvature (Ks i) (Kt i) z (u z)| ≤ M₀ z)
    (hP : ∀ z ∈ D, ∀ i ∈ s, ∀ j ∈ s,
      |ω.poissonBracket (Ks i z - Ks j z) (Kt i z - Kt j z) (u z)| ≤ P z)
    (hMi : IntegrableOn M₀ D) (hPi : IntegrableOn P D) :
    ∫ z in D, |ω.hamiltonianCurvature (fun w y ↦ ∑ i ∈ s, c i * Ks i w y)
        (fun w y ↦ ∑ i ∈ s, c i * Kt i w y) z (u z)| ≤ ∫ z in D, (M₀ z + P z / 2) :=
  integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _) (hMi.add (hPi.div_const 2))
    (ae_restrict_of_forall_mem hD fun z hz ↦
      ω.abs_hamiltonianCurvature_sum_const_mul_le hc₀ hc (hKs z hz) (hKt z hz) (hKs' z hz)
        (hKt' z hz) (hM z hz) (hP z hz))

/-- *Uniform energy estimate over the simplex.* For a nondegenerate two-form on a finite-dimensional
manifold, let the map {lean}`u` and the data $`K^i` be $`C^1` over an open neighbourhood {lean}`U`
of the rectangle $`[a_1, b_1] \times [a_2, b_2]`, and let {lean}`M₀` and {lean}`P` bound the
curvatures $`|R_{K^i}|` and the Poisson brackets of the differences
$`|\{K^i_s - K^j_s, K^i_t - K^j_t\}|` along {lean}`u` over the rectangle. Let $`K = \sum c_i K^i`
for nonnegative constant weights $`c_i` with $`\sum c_i = 1`, and suppose that the energy density of
{lean}`u` for $`K` and the curvature $`R_K(u)` are integrable over the rectangle. Then the Floer
energy of {lean}`u` over the rectangle for $`K` differs from its symplectic area $`\int u^* \omega`
plus the boundary integral of the pulled-back one-form $`K(u)` by at most $`\int (M_0 + P / 2)` over
the rectangle. -/
theorem IsNondegenerate.abs_integral_floerEnergyDensity_sum_const_mul_sub_le
    [FiniteDimensional ℝ E] {ω : SmoothTwoForm I M} (hω : ω.IsNondegenerate) {c : ι → ℝ}
    (hc₀ : ∀ i ∈ s, 0 ≤ c i) (hc : ∑ i ∈ s, c i = 1) {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {u : ℝ × ℝ → M} (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u U)
    (hKs : ∀ i ∈ s, ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry (Ks i)) (U ×ˢ univ))
    (hKt : ∀ i ∈ s, ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry (Kt i)) (U ×ˢ univ))
    {a b : ℝ × ℝ} (hab : a ≤ b) (habU : Icc a b ⊆ U)
    (hE : IntegrableOn (ω.floerEnergyDensity (fun w y ↦ ∑ i ∈ s, c i * Ks i w y)
      (fun w y ↦ ∑ i ∈ s, c i * Kt i w y) u) (Icc a b))
    (hR : IntegrableOn (fun z ↦ ω.hamiltonianCurvature (fun w y ↦ ∑ i ∈ s, c i * Ks i w y)
      (fun w y ↦ ∑ i ∈ s, c i * Kt i w y) z (u z)) (Icc a b))
    {M₀ P : ℝ × ℝ → ℝ}
    (hM : ∀ z ∈ Icc a b, ∀ i ∈ s, |ω.hamiltonianCurvature (Ks i) (Kt i) z (u z)| ≤ M₀ z)
    (hP : ∀ z ∈ Icc a b, ∀ i ∈ s, ∀ j ∈ s,
      |ω.poissonBracket (Ks i z - Ks j z) (Kt i z - Kt j z) (u z)| ≤ P z)
    (hMi : IntegrableOn M₀ (Icc a b)) (hPi : IntegrableOn P (Icc a b)) :
    |(∫ z in Icc a b, ω.floerEnergyDensity (fun w y ↦ ∑ i ∈ s, c i * Ks i w y)
        (fun w y ↦ ∑ i ∈ s, c i * Kt i w y) u z) -
      ((∫ z in Icc a b, (SmoothBundleForm.eval₂ ω (u z)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)) +
        ((∫ σ in a.1..b.1, ∑ i ∈ s, c i * Ks i (σ, a.2) (u (σ, a.2))) +
          (∫ τ in a.2..b.2, ∑ i ∈ s, c i * Kt i (b.1, τ) (u (b.1, τ))) -
          (∫ σ in a.1..b.1, ∑ i ∈ s, c i * Ks i (σ, b.2) (u (σ, b.2))) -
          ∫ τ in a.2..b.2, ∑ i ∈ s, c i * Kt i (a.1, τ) (u (a.1, τ))))| ≤
      ∫ z in Icc a b, (M₀ z + P z / 2) := by
  have hcomb {K : ι → ℝ × ℝ → M → ℝ}
      (hK : ∀ i ∈ s, ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry (K i)) (U ×ˢ univ)) :
      ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry fun w y ↦ ∑ i ∈ s, c i * K i w y)
        (U ×ˢ univ) :=
    contMDiffOn_finsetSum fun i hi ↦ contMDiffOn_const.mul (hK i hi)
  have hdiff {K : ℝ × ℝ → M → ℝ}
      (hK : ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry K) (U ×ˢ univ)) {z : ℝ × ℝ}
      (hz : z ∈ Icc a b) : MDifferentiableAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) (uncurry K) (z, u z) :=
    (hK.contMDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨habU hz, mem_univ _⟩)).mdifferentiableAt
      one_ne_zero
  -- Joint differentiability gives differentiability in each variable separately.
  have hleft {K : ℝ × ℝ → M → ℝ}
      (hK : ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry K) (U ×ˢ univ)) {z : ℝ × ℝ}
      (hz : z ∈ Icc a b) : DifferentiableAt ℝ (fun w ↦ K w (u z)) z :=
    mdifferentiableAt_iff_differentiableAt.1
      ((hdiff hK hz).comp z (mdifferentiableAt_id.prodMk mdifferentiableAt_const))
  have hright {K : ℝ × ℝ → M → ℝ}
      (hK : ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry K) (U ×ˢ univ)) {z : ℝ × ℝ}
      (hz : z ∈ Icc a b) : MDifferentiableAt I 𝓘(ℝ) (K z) (u z) :=
    (hdiff hK hz).comp (u z) (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
  rw [hω.integral_floerEnergyDensity hU hu (hcomb hKs) (hcomb hKt) hab habU hE hR,
    sub_sub_cancel_left, abs_neg]
  exact abs_integral_le_integral_abs.trans
    (ω.integral_abs_hamiltonianCurvature_sum_const_mul_le hc₀ hc u measurableSet_Icc
      (fun z hz i hi ↦ hleft (hKs i hi) hz) (fun z hz i hi ↦ hleft (hKt i hi) hz)
      (fun z hz i hi ↦ hright (hKs i hi) hz) (fun z hz i hi ↦ hright (hKt i hi) hz) hM hP hMi hPi)

/-- *Combinations of agreeing data.* For a smooth two-form on a manifold, if the data $`K^i` all
agree with $`K^0` near {lean}`z` and the weights $`\beta_i` sum to $`1` near {lean}`z`, then
$`\sum \beta_i K^i` has the curvature of $`K^0` at {lean}`z`. In particular every member of a family
of data with common cylindrical ends $`H_t dt` has zero curvature there
({name}`TauCeti.SmoothTwoForm.hamiltonianCurvature_cylindrical`). No differentiability is assumed.
-/
theorem hamiltonianCurvature_sum_mul_of_eventuallyEq (ω : SmoothTwoForm I M)
    {β : ι → ℝ × ℝ → ℝ} {Ks₀ Kt₀ : ℝ × ℝ → M → ℝ} {z : ℝ × ℝ}
    (hs : ∀ i ∈ s, Ks i =ᶠ[𝓝 z] Ks₀) (ht : ∀ i ∈ s, Kt i =ᶠ[𝓝 z] Kt₀)
    (hsum : ∀ᶠ w in 𝓝 z, ∑ i ∈ s, β i w = 1) :
    ω.hamiltonianCurvature (fun w y ↦ ∑ i ∈ s, β i w * Ks i w y)
        (fun w y ↦ ∑ i ∈ s, β i w * Kt i w y) z =
      ω.hamiltonianCurvature Ks₀ Kt₀ z := by
  have key {K : ι → ℝ × ℝ → M → ℝ} {K₀ : ℝ × ℝ → M → ℝ} (hK : ∀ i ∈ s, K i =ᶠ[𝓝 z] K₀) :
      (fun w y ↦ ∑ i ∈ s, β i w * K i w y) =ᶠ[𝓝 z] K₀ := by
    filter_upwards [(eventually_all_finset s).2 hK, hsum] with w hw hw₁
    funext y
    rw [Finset.sum_congr rfl fun i hi ↦ by rw [hw i hi], ← Finset.sum_mul, hw₁, one_mul]
  exact ω.hamiltonianCurvature_congr_of_eventuallyEq (key hs) (key ht)

end TauCeti.SmoothTwoForm

/-! ### Symplectic vector spaces

The statements for a symplectic vector space are the case of the constant form
{name}`TauCeti.SymplecticForm.constSmooth`. -/

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ι : Type*} {s : Finset ι} {Ks Kt : ι → ℝ × ℝ → V → ℝ}

/-- *Curvature of a convex combination of perturbation data.* Let $`\beta_i` be weights on the
domain summing to $`1` at {lean}`z`. The curvature of the combination $`\sum \beta_i K^i` of the
perturbations $`K^i = K^i_s ds + K^i_t dt` is

$`\sum \beta_i R_{K^i} + \frac{1}{2} \sum_i \sum_j \beta_i \beta_j \{K^i_s - K^j_s, K^i_t - K^j_t\} + \sum ((\partial_s \beta_i) K^i_t - (\partial_t \beta_i) K^i_s)`.

The weights and data are assumed differentiable in the domain variable at {lean}`z`, and the data in
the target variable at {lean}`x`. -/
theorem hamiltonianCurvature_sum_mul (ω : SymplecticForm V) {β : ι → ℝ × ℝ → ℝ} {z : ℝ × ℝ}
    {x : V} (hβ : ∀ i ∈ s, DifferentiableAt ℝ (β i) z)
    (hKs : ∀ i ∈ s, DifferentiableAt ℝ (fun w ↦ Ks i w x) z)
    (hKt : ∀ i ∈ s, DifferentiableAt ℝ (fun w ↦ Kt i w x) z)
    (hKs' : ∀ i ∈ s, DifferentiableAt ℝ (Ks i z) x)
    (hKt' : ∀ i ∈ s, DifferentiableAt ℝ (Kt i z) x) (hsum : ∑ i ∈ s, β i z = 1) :
    ω.hamiltonianCurvature (fun w y ↦ ∑ i ∈ s, β i w * Ks i w y)
        (fun w y ↦ ∑ i ∈ s, β i w * Kt i w y) z x =
      ∑ i ∈ s, β i z * ω.hamiltonianCurvature (Ks i) (Kt i) z x +
        (∑ i ∈ s, ∑ j ∈ s, β i z * β j z *
          ω.poissonBracket (Ks i z - Ks j z) (Kt i z - Kt j z) x) / 2 +
        ∑ i ∈ s, (fderiv ℝ (β i) z stdComplexLineReal * Kt i z x -
          fderiv ℝ (β i) z stdComplexLineImag * Ks i z x) := by
  simpa only [hamiltonianCurvature_constSmooth, poissonBracket_constSmooth] using
    ω.constSmooth.hamiltonianCurvature_sum_mul hβ hKs hKt
      (fun i hi ↦ (hKs' i hi).mdifferentiableAt) (fun i hi ↦ (hKt' i hi).mdifferentiableAt) hsum

/-- *Curvature of an interpolation between two perturbation data.* For a weight {lean}`β` on the
domain, the curvature of $`(1 - \beta) K^0 + \beta K^1` is

$`(1 - \beta) R_{K^0} + \beta R_{K^1} + (\beta - \beta^2) \{K^1_s - K^0_s, K^1_t - K^0_t\}`

plus the terms $`(\partial_s \beta) (K^1_t - K^0_t) - (\partial_t \beta) (K^1_s - K^0_s)` from the
derivative of {lean}`β`.

For $`K^0 = 0` this is
{name (scope := "TauCeti.Geometry.Symplectic.Floer.Cutoff")}`TauCeti.SymplecticForm.hamiltonianCurvature_mul`.
-/
theorem hamiltonianCurvature_one_sub_mul_add_mul (ω : SymplecticForm V)
    {Ks₀ Kt₀ Ks₁ Kt₁ : ℝ × ℝ → V → ℝ} {β : ℝ × ℝ → ℝ} {z : ℝ × ℝ} {x : V}
    (hβ : DifferentiableAt ℝ β z) (hKs₀ : DifferentiableAt ℝ (fun w ↦ Ks₀ w x) z)
    (hKt₀ : DifferentiableAt ℝ (fun w ↦ Kt₀ w x) z)
    (hKs₁ : DifferentiableAt ℝ (fun w ↦ Ks₁ w x) z)
    (hKt₁ : DifferentiableAt ℝ (fun w ↦ Kt₁ w x) z) (hKs₀' : DifferentiableAt ℝ (Ks₀ z) x)
    (hKt₀' : DifferentiableAt ℝ (Kt₀ z) x) (hKs₁' : DifferentiableAt ℝ (Ks₁ z) x)
    (hKt₁' : DifferentiableAt ℝ (Kt₁ z) x) :
    ω.hamiltonianCurvature (fun w y ↦ (1 - β w) * Ks₀ w y + β w * Ks₁ w y)
        (fun w y ↦ (1 - β w) * Kt₀ w y + β w * Kt₁ w y) z x =
      (1 - β z) * ω.hamiltonianCurvature Ks₀ Kt₀ z x + β z * ω.hamiltonianCurvature Ks₁ Kt₁ z x +
        (β z - β z ^ 2) * ω.poissonBracket (Ks₁ z - Ks₀ z) (Kt₁ z - Kt₀ z) x +
        fderiv ℝ β z stdComplexLineReal * (Kt₁ z x - Kt₀ z x) -
        fderiv ℝ β z stdComplexLineImag * (Ks₁ z x - Ks₀ z x) := by
  simpa only [hamiltonianCurvature_constSmooth, poissonBracket_constSmooth] using
    ω.constSmooth.hamiltonianCurvature_one_sub_mul_add_mul hβ hKs₀ hKt₀ hKs₁ hKt₁
      hKs₀'.mdifferentiableAt hKt₀'.mdifferentiableAt hKs₁'.mdifferentiableAt
      hKt₁'.mdifferentiableAt

/-- *Curvature of a convex combination with constant weights.* For constant weights $`c_i` with
$`\sum c_i = 1`, the curvature of $`\sum c_i K^i` is
$`\sum c_i R_{K^i} + \frac{1}{2} \sum_i \sum_j c_i c_j \{K^i_s - K^j_s, K^i_t - K^j_t\}`. -/
theorem hamiltonianCurvature_sum_const_mul (ω : SymplecticForm V) (c : ι → ℝ) {z : ℝ × ℝ}
    {x : V} (hKs : ∀ i ∈ s, DifferentiableAt ℝ (fun w ↦ Ks i w x) z)
    (hKt : ∀ i ∈ s, DifferentiableAt ℝ (fun w ↦ Kt i w x) z)
    (hKs' : ∀ i ∈ s, DifferentiableAt ℝ (Ks i z) x)
    (hKt' : ∀ i ∈ s, DifferentiableAt ℝ (Kt i z) x) (hc : ∑ i ∈ s, c i = 1) :
    ω.hamiltonianCurvature (fun w y ↦ ∑ i ∈ s, c i * Ks i w y)
        (fun w y ↦ ∑ i ∈ s, c i * Kt i w y) z x =
      ∑ i ∈ s, c i * ω.hamiltonianCurvature (Ks i) (Kt i) z x +
        (∑ i ∈ s, ∑ j ∈ s, c i * c j *
          ω.poissonBracket (Ks i z - Ks j z) (Kt i z - Kt j z) x) / 2 := by
  simpa only [hamiltonianCurvature_constSmooth, poissonBracket_constSmooth] using
    ω.constSmooth.hamiltonianCurvature_sum_const_mul c hKs hKt
      (fun i hi ↦ (hKs' i hi).mdifferentiableAt) (fun i hi ↦ (hKt' i hi).mdifferentiableAt) hc

/-- *Uniform pointwise curvature bound over the simplex.* Let {lean}`M` bound the curvatures
$`|R_{K^i}|` and {lean}`P` bound the Poisson brackets $`|\{K^i_s - K^j_s, K^i_t - K^j_t\}|` of the
differences at $`(z, x)`. Then for all nonnegative constant weights $`c_i` with $`\sum c_i = 1`, the
curvature of $`\sum c_i K^i` is bounded by $`M + P / 2`. -/
theorem abs_hamiltonianCurvature_sum_const_mul_le (ω : SymplecticForm V) {c : ι → ℝ}
    (hc₀ : ∀ i ∈ s, 0 ≤ c i) (hc : ∑ i ∈ s, c i = 1) {z : ℝ × ℝ} {x : V}
    (hKs : ∀ i ∈ s, DifferentiableAt ℝ (fun w ↦ Ks i w x) z)
    (hKt : ∀ i ∈ s, DifferentiableAt ℝ (fun w ↦ Kt i w x) z)
    (hKs' : ∀ i ∈ s, DifferentiableAt ℝ (Ks i z) x)
    (hKt' : ∀ i ∈ s, DifferentiableAt ℝ (Kt i z) x) {M P : ℝ}
    (hM : ∀ i ∈ s, |ω.hamiltonianCurvature (Ks i) (Kt i) z x| ≤ M)
    (hP : ∀ i ∈ s, ∀ j ∈ s, |ω.poissonBracket (Ks i z - Ks j z) (Kt i z - Kt j z) x| ≤ P) :
    |ω.hamiltonianCurvature (fun w y ↦ ∑ i ∈ s, c i * Ks i w y)
        (fun w y ↦ ∑ i ∈ s, c i * Kt i w y) z x| ≤ M + P / 2 := by
  simpa only [hamiltonianCurvature_constSmooth] using
    ω.constSmooth.abs_hamiltonianCurvature_sum_const_mul_le hc₀ hc hKs hKt
      (fun i hi ↦ (hKs' i hi).mdifferentiableAt) (fun i hi ↦ (hKt' i hi).mdifferentiableAt)
      (by simpa only [hamiltonianCurvature_constSmooth] using hM)
      (by simpa only [poissonBracket_constSmooth] using hP)

/-- *Uniform integrated curvature bound over the simplex.* Let the data be differentiable in the
domain variable at the points $`z` of a measurable set {lean}`D` of the domain, and in the target
variable at $`u(z)`. Let {lean}`M` and {lean}`P` bound the curvatures $`|R_{K^i}|` and the Poisson
brackets of the differences $`|\{K^i_s - K^j_s, K^i_t - K^j_t\}|` along the map {lean}`u` over
{lean}`D`. Then for all nonnegative constant weights $`c_i` with $`\sum c_i = 1`, the integrated
curvature of $`\sum c_i K^i` along {lean}`u` over {lean}`D` is at most $`\int (M + P / 2)`. -/
theorem integral_abs_hamiltonianCurvature_sum_const_mul_le (ω : SymplecticForm V) {c : ι → ℝ}
    (hc₀ : ∀ i ∈ s, 0 ≤ c i) (hc : ∑ i ∈ s, c i = 1) (u : ℝ × ℝ → V) {D : Set (ℝ × ℝ)}
    (hD : MeasurableSet D)
    (hKs : ∀ z ∈ D, ∀ i ∈ s, DifferentiableAt ℝ (fun w ↦ Ks i w (u z)) z)
    (hKt : ∀ z ∈ D, ∀ i ∈ s, DifferentiableAt ℝ (fun w ↦ Kt i w (u z)) z)
    (hKs' : ∀ z ∈ D, ∀ i ∈ s, DifferentiableAt ℝ (Ks i z) (u z))
    (hKt' : ∀ z ∈ D, ∀ i ∈ s, DifferentiableAt ℝ (Kt i z) (u z))
    {M P : ℝ × ℝ → ℝ}
    (hM : ∀ z ∈ D, ∀ i ∈ s, |ω.hamiltonianCurvature (Ks i) (Kt i) z (u z)| ≤ M z)
    (hP : ∀ z ∈ D, ∀ i ∈ s, ∀ j ∈ s,
      |ω.poissonBracket (Ks i z - Ks j z) (Kt i z - Kt j z) (u z)| ≤ P z)
    (hMi : IntegrableOn M D) (hPi : IntegrableOn P D) :
    ∫ z in D, |ω.hamiltonianCurvature (fun w y ↦ ∑ i ∈ s, c i * Ks i w y)
        (fun w y ↦ ∑ i ∈ s, c i * Kt i w y) z (u z)| ≤ ∫ z in D, (M z + P z / 2) := by
  simpa only [hamiltonianCurvature_constSmooth] using
    ω.constSmooth.integral_abs_hamiltonianCurvature_sum_const_mul_le hc₀ hc u hD hKs hKt
      (fun z hz i hi ↦ (hKs' z hz i hi).mdifferentiableAt)
      (fun z hz i hi ↦ (hKt' z hz i hi).mdifferentiableAt)
      (by simpa only [hamiltonianCurvature_constSmooth] using hM)
      (by simpa only [poissonBracket_constSmooth] using hP) hMi hPi

/-- *Uniform energy estimate over the simplex.* Let the map {lean}`u` and the data $`K^i` be $`C^1`
over an open neighbourhood {lean}`U` of the rectangle $`[a_1, b_1] \times [a_2, b_2]`, and let
{lean}`M` and {lean}`P` bound the curvatures $`|R_{K^i}|` and the Poisson brackets of the
differences $`|\{K^i_s - K^j_s, K^i_t - K^j_t\}|` along {lean}`u` over the rectangle. Then for all
nonnegative constant weights $`c_i` with $`\sum c_i = 1`, the Floer energy of {lean}`u` over the
rectangle for the perturbation $`K = \sum c_i K^i` differs from its symplectic area plus the
boundary integral of the pulled-back one-form $`K(u)` by at most $`\int (M + P / 2)` over the
rectangle. -/
theorem abs_integral_floerEnergyDensity_sum_const_mul_sub_le (ω : SymplecticForm V)
    {c : ι → ℝ} (hc₀ : ∀ i ∈ s, 0 ≤ c i) (hc : ∑ i ∈ s, c i = 1) {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) {u : ℝ × ℝ → V} (hu : ContDiffOn ℝ 1 u U)
    (hKs : ∀ i ∈ s, ContDiffOn ℝ 1 (uncurry (Ks i)) (U ×ˢ univ))
    (hKt : ∀ i ∈ s, ContDiffOn ℝ 1 (uncurry (Kt i)) (U ×ˢ univ)) {a b : ℝ × ℝ} (hab : a ≤ b)
    (habU : Icc a b ⊆ U) {M P : ℝ × ℝ → ℝ}
    (hM : ∀ z ∈ Icc a b, ∀ i ∈ s, |ω.hamiltonianCurvature (Ks i) (Kt i) z (u z)| ≤ M z)
    (hP : ∀ z ∈ Icc a b, ∀ i ∈ s, ∀ j ∈ s,
      |ω.poissonBracket (Ks i z - Ks j z) (Kt i z - Kt j z) (u z)| ≤ P z)
    (hMi : IntegrableOn M (Icc a b)) (hPi : IntegrableOn P (Icc a b)) :
    |(∫ z in Icc a b, ω.floerEnergyDensity (fun w y ↦ ∑ i ∈ s, c i * Ks i w y)
        (fun w y ↦ ∑ i ∈ s, c i * Kt i w y) u z) -
      ((∫ z in Icc a b,
          ω (fderiv ℝ u z stdComplexLineReal) (fderiv ℝ u z stdComplexLineImag)) +
        ((∫ σ in a.1..b.1, ∑ i ∈ s, c i * Ks i (σ, a.2) (u (σ, a.2))) +
          (∫ τ in a.2..b.2, ∑ i ∈ s, c i * Kt i (b.1, τ) (u (b.1, τ))) -
          (∫ σ in a.1..b.1, ∑ i ∈ s, c i * Ks i (σ, b.2) (u (σ, b.2))) -
          ∫ τ in a.2..b.2, ∑ i ∈ s, c i * Kt i (a.1, τ) (u (a.1, τ))))| ≤
      ∫ z in Icc a b, (M z + P z / 2) := by
  have hcomb {K : ι → ℝ × ℝ → V → ℝ} (hK : ∀ i ∈ s, ContDiffOn ℝ 1 (uncurry (K i)) (U ×ˢ univ)) :
      ContDiffOn ℝ 1 (uncurry fun w y ↦ ∑ i ∈ s, c i * K i w y) (U ×ˢ univ) :=
    ContDiffOn.sum fun i hi ↦ contDiffOn_const.mul (hK i hi)
  have hdiff {K : ℝ × ℝ → V → ℝ} (hK : ContDiffOn ℝ 1 (uncurry K) (U ×ˢ univ)) {z : ℝ × ℝ}
      (hz : z ∈ Icc a b) : DifferentiableAt ℝ (uncurry K) (z, u z) :=
    (hK.differentiableOn one_ne_zero _ ⟨habU hz, mem_univ _⟩).differentiableAt
      ((hU.prod isOpen_univ).mem_nhds ⟨habU hz, mem_univ _⟩)
  -- Joint differentiability gives differentiability in each variable separately.
  have hleft {K : ℝ × ℝ → V → ℝ} (hK : ContDiffOn ℝ 1 (uncurry K) (U ×ˢ univ)) {z : ℝ × ℝ}
      (hz : z ∈ Icc a b) : DifferentiableAt ℝ (fun w ↦ K w (u z)) z := by
    have h := (hdiff hK hz).hasFDerivAt.comp z (hasFDerivAt_prodMk_left (𝕜 := ℝ) z (u z))
    exact h.differentiableAt
  have hright {K : ℝ × ℝ → V → ℝ} (hK : ContDiffOn ℝ 1 (uncurry K) (U ×ˢ univ)) {z : ℝ × ℝ}
      (hz : z ∈ Icc a b) : DifferentiableAt ℝ (K z) (u z) := by
    have h := (hdiff hK hz).hasFDerivAt.comp (u z) (hasFDerivAt_prodMk_right (𝕜 := ℝ) z (u z))
    exact h.differentiableAt
  rw [ω.integral_floerEnergyDensity hU hu (hcomb hKs) (hcomb hKt) hab habU, sub_sub_cancel_left,
    abs_neg]
  exact abs_integral_le_integral_abs.trans
    (ω.integral_abs_hamiltonianCurvature_sum_const_mul_le hc₀ hc u measurableSet_Icc
      (fun z hz i hi ↦ hleft (hKs i hi) hz) (fun z hz i hi ↦ hleft (hKt i hi) hz)
      (fun z hz i hi ↦ hright (hKs i hi) hz) (fun z hz i hi ↦ hright (hKt i hi) hz) hM hP hMi hPi)

/-- *Combinations of agreeing data.* If the data $`K^i` all agree with $`K^0` near {lean}`z` and the
weights $`\beta_i` sum to $`1` near {lean}`z`, then $`\sum \beta_i K^i` has the curvature of $`K^0`
at {lean}`z`. In particular every member of a family of data with common cylindrical ends $`H_t dt`
has zero curvature there ({name}`TauCeti.SymplecticForm.hamiltonianCurvature_cylindrical`). No
differentiability is assumed. -/
theorem hamiltonianCurvature_sum_mul_of_eventuallyEq (ω : SymplecticForm V)
    {β : ι → ℝ × ℝ → ℝ} {Ks₀ Kt₀ : ℝ × ℝ → V → ℝ} {z : ℝ × ℝ}
    (hs : ∀ i ∈ s, Ks i =ᶠ[𝓝 z] Ks₀) (ht : ∀ i ∈ s, Kt i =ᶠ[𝓝 z] Kt₀)
    (hsum : ∀ᶠ w in 𝓝 z, ∑ i ∈ s, β i w = 1) :
    ω.hamiltonianCurvature (fun w y ↦ ∑ i ∈ s, β i w * Ks i w y)
        (fun w y ↦ ∑ i ∈ s, β i w * Kt i w y) z =
      ω.hamiltonianCurvature Ks₀ Kt₀ z := by
  funext x
  simpa only [hamiltonianCurvature_constSmooth] using
    congrFun (ω.constSmooth.hamiltonianCurvature_sum_mul_of_eventuallyEq hs ht hsum) x

end TauCeti.SymplecticForm
