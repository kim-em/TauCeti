/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.FullyNonlinear.AdmissiblePair
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Normed.Group.Basic
import TauCeti.Examples.Analysis.Matrix.SpectralGradient
import scripts.DocRoles

set_option doc.verso true

/-!
# Checks for admissible pairs

Three pairs $`(f, \Gamma)` that test the definition of an admissible pair
({name}`TauCeti.IsAdmissiblePair`).

* The Monge–Ampère pair $`((\prod_i \mu_i)^{1/n}, \Gamma_n)` has
  $`\partial_j f(\mu) = n^{-1} (\prod_i \mu_i)^{1/n} / \mu_j`
  ({name}`TauCeti.fderiv_prod_rpow_apply_single`), so the product of its partial derivatives is
  $`n^{-n}` identically, not only bounded below by it. For $`n = 2` the partials at $`(4, 1)` are
  $`1/4` and $`1` ({name}`TauCeti.SpectralGradientExamples.fderiv_geomMean_four_one`), with product
  $`1/4 = 2^{-2}`.
* $`f(\lambda) = \sigma_1(\lambda) - \varepsilon|\lambda|` on $`\Gamma_1`, with $`|\varepsilon| < 1`
  and the Euclidean norm $`|\lambda|`, is an admissible pair, since
  $`\partial_j f = 1 - \varepsilon \lambda_j / |\lambda| > 0`. For $`0 < \delta < \varepsilon < 1`
  its value at $`(1, -1 + \delta) \in \Gamma_1` is negative, so an admissible pair need not be
  positive off $`\Gamma_n`.
* $`f(\lambda) = \max_j \lambda_j` is symmetric and positively homogeneous of degree one, but in
  dimension at least two it is not differentiable at $`e = (1, \ldots, 1)`, so it is no admissible
  pair on $`\Gamma_n`.

## Main declarations

* {forward}`TauCeti.Examples.AdmissiblePair.prod_fderiv_prod_rpow_apply_single`: the product of the
  partial derivatives of the Monge–Ampère function is $`n^{-n}` on $`\Gamma_n`.
* {forward}`TauCeti.Examples.AdmissiblePair.isAdmissiblePair_sumSubMulSqrt`: the pair
  $`(\sigma_1 - \varepsilon|\lambda|, \Gamma_1)`.
* {forward}`TauCeti.Examples.AdmissiblePair.sumSubMulSqrt_neg`: its negative value at
  $`(1, -1 + \delta)`.
* {forward}`TauCeti.Examples.AdmissiblePair.not_isAdmissiblePair_sup'`: $`\max_j \lambda_j` is not
  an admissible pair on $`\Gamma_n`.

## References

* B. Guo, D. H. Phong and F. Tong, _On L∞ estimates for complex Monge–Ampère equations_,
  Ann. of Math. 198 (2023), §1, for the Monge–Ampère pair and its structural constant $`n^{-n}`.
* G. Székelyhidi, _Fully non-linear elliptic equations on compact Hermitian manifolds_,
  J. Differential Geom. 109 (2018), §2, for admissible cones and pairs.
-/

public section

noncomputable section

open Finset

namespace TauCeti.Examples.AdmissiblePair

variable {ι : Type*} [Fintype ι]

section DecidableEq

variable [DecidableEq ι]

/-! ### The Monge–Ampère pair -/

/-- The product of the partial derivatives of the Monge–Ampère function is $`n^{-n}` at every point
of $`\Gamma_n`, so $`n^{-n}` is its best structural constant. -/
theorem prod_fderiv_prod_rpow_apply_single {μ : ι → ℝ} (hμ : ∀ i, 0 < μ i) :
    ∏ j, fderiv ℝ (fun ν : ι → ℝ ↦ (∏ i, ν i) ^ (Fintype.card ι : ℝ)⁻¹) μ (Pi.single j 1) =
      (Fintype.card ι : ℝ)⁻¹ ^ Fintype.card ι := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  have hP : 0 < ∏ i, μ i := prod_pos fun i _ ↦ hμ i
  simp_rw [fderiv_prod_rpow_apply_single hμ, div_eq_mul_inv, prod_mul_distrib, prod_const,
    prod_inv_distrib, card_univ]
  rw [Real.rpow_inv_natCast_pow hP.le Fintype.card_ne_zero, mul_assoc, mul_inv_cancel₀ hP.ne',
    mul_one]

/-! ### The pair $`\sigma_1 - \varepsilon|\lambda|` on $`\Gamma_1` -/

/-- $`\sigma_1(\mu) - \varepsilon|\mu|`, with the Euclidean norm $`|\mu| = \sqrt{\Sigma_i \mu_i^2}`.
-/
def sumSubMulSqrt (ε : ℝ) (μ : ι → ℝ) : ℝ :=
  ∑ i, μ i - ε * √(∑ i, μ i ^ 2)

omit [DecidableEq ι] in
theorem sumSubMulSqrt_def (ε : ℝ) (μ : ι → ℝ) :
    sumSubMulSqrt ε μ = ∑ i, μ i - ε * √(∑ i, μ i ^ 2) :=
  (rfl)

/-- The partial derivatives
$`\partial_j (\sigma_1 - \varepsilon|\mu|) = 1 - \varepsilon \mu_j / |\mu|` away from $`0`. -/
theorem fderiv_sumSubMulSqrt_apply_single (ε : ℝ) {μ : ι → ℝ} (hμ : μ ≠ 0) (j : ι) :
    fderiv ℝ (sumSubMulSqrt ε) μ (Pi.single j 1) = 1 - ε * (μ j / √(∑ i, μ i ^ 2)) := by
  have hpos : 0 < ∑ i, μ i ^ 2 := by simpa using TauCeti.sum_norm_sq_pos hμ
  have hi : ∀ i, HasFDerivAt (fun ν : ι → ℝ ↦ ν i)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i) μ := fun i ↦ hasFDerivAt_apply i μ
  have hsq : HasFDerivAt (fun ν : ι → ℝ ↦ ∑ i, ν i ^ 2) _ μ :=
    HasFDerivAt.fun_sum fun i _ ↦ (hi i).pow 2
  have hsum : HasFDerivAt (fun ν : ι → ℝ ↦ ∑ i, ν i) _ μ :=
    HasFDerivAt.fun_sum fun i _ ↦ hi i
  have hf : HasFDerivAt (sumSubMulSqrt ε) _ μ := hsum.sub ((hsq.sqrt hpos.ne').const_smul ε)
  rw [hf.fderiv]
  simp [Pi.single_apply, field]

/-- For $`|\varepsilon| < 1`, the pair $`(\sigma_1 - \varepsilon|\lambda|, \Gamma_1)` is an
admissible pair: the partial derivatives $`1 - \varepsilon \lambda_j / |\lambda|` are positive since
$`|\lambda_j| \le |\lambda|`. -/
theorem isAdmissiblePair_sumSubMulSqrt [Nonempty ι] {ε : ℝ} (hε : |ε| < 1) :
    IsAdmissiblePair {μ : ι → ℝ | 0 < ∑ i, μ i} (sumSubMulSqrt ε) where
  isAdmissibleCone := isAdmissibleCone_setOf_sum_pos
  contDiffOn := by
    intro μ hμ
    have hpos : 0 < ∑ i, μ i ^ 2 := by
      simpa using TauCeti.sum_norm_sq_pos (v := μ) (by rintro rfl; simp at hμ)
    have hne : ∑ i, μ i ^ 2 ≠ 0 := hpos.ne'
    refine ContDiffAt.contDiffWithinAt ?_
    unfold sumSubMulSqrt
    exact (by fun_prop : ContDiff ℝ 1 fun ν : ι → ℝ ↦ ∑ i, ν i).contDiffAt.sub
      (contDiffAt_const.mul ((by fun_prop : ContDiff ℝ 1 fun ν : ι → ℝ ↦ ∑ i, ν i ^ 2)
        |>.contDiffAt.sqrt hne))
  apply_comp_perm σ μ _ := by
    simp only [sumSubMulSqrt, Function.comp_apply]
    rw [Equiv.sum_comp σ μ, Equiv.sum_comp σ fun i ↦ μ i ^ 2]
  apply_smul {t} ht μ _ := by
    simp only [sumSubMulSqrt, Pi.smul_apply, smul_eq_mul, mul_pow, ← mul_sum]
    rw [Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht.le]
    ring
  fderiv_single_pos {μ} hμ j := by
    have hμ0 : μ ≠ 0 := by
      rintro rfl
      simp at hμ
    rw [fderiv_sumSubMulSqrt_apply_single ε hμ0]
    have hs : 0 < √(∑ i, μ i ^ 2) := Real.sqrt_pos.2 (by simpa using TauCeti.sum_norm_sq_pos hμ0)
    have hj : |μ j| ≤ √(∑ i, μ i ^ 2) :=
      Real.abs_le_sqrt (single_le_sum (fun i _ ↦ sq_nonneg (μ i)) (mem_univ j))
    have hq : |μ j / √(∑ i, μ i ^ 2)| ≤ 1 := by
      rw [abs_div, abs_of_pos hs]
      exact div_le_one_of_le₀ hj hs.le
    have : ε * (μ j / √(∑ i, μ i ^ 2)) < 1 := by
      calc ε * (μ j / √(∑ i, μ i ^ 2)) ≤ |ε * (μ j / √(∑ i, μ i ^ 2))| := le_abs_self _
        _ = |ε| * |μ j / √(∑ i, μ i ^ 2)| := abs_mul _ _
        _ ≤ |ε| * 1 := by gcongr
        _ < 1 := by rwa [mul_one]
    linarith

/-- The point $`(1, -1 + \delta)` lies in $`\Gamma_1 \subset \mathbb{R}^2` for $`\delta > 0`, and
for $`0 < \delta < \varepsilon` the function $`\sigma_1 - \varepsilon|\lambda|` is negative there:
$`\delta - \varepsilon \sqrt{1 + (1 - \delta)^2} < 0`. When also $`\varepsilon < 1`, it is an
admissible pair on $`\Gamma_1` ({name}`isAdmissiblePair_sumSubMulSqrt`). -/
theorem sumSubMulSqrt_neg {ε δ : ℝ} (hδ : 0 < δ) (hδε : δ < ε) :
    (![1, -1 + δ] : Fin 2 → ℝ) ∈ {μ : Fin 2 → ℝ | 0 < ∑ i, μ i} ∧
      sumSubMulSqrt ε (![1, -1 + δ] : Fin 2 → ℝ) < 0 := by
  refine ⟨by simp [Fin.sum_univ_two, hδ], ?_⟩
  simp only [sumSubMulSqrt, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  have h1 : 1 ≤ √(1 ^ 2 + (-1 + δ) ^ 2) :=
    Real.one_le_sqrt.2 (by nlinarith [sq_nonneg (-1 + δ)])
  nlinarith

end DecidableEq

/-! ### $`\max_j \lambda_j` is not an admissible pair -/

/-- $`\max_j \lambda_j` is invariant under permutations of the coordinates. -/
theorem sup'_comp_perm [Nonempty ι] (σ : Equiv.Perm ι) (μ : ι → ℝ) :
    univ.sup' univ_nonempty (μ ∘ σ) = univ.sup' univ_nonempty μ :=
  le_antisymm (sup'_le _ _ fun i _ ↦ le_sup' μ (mem_univ (σ i)))
    (sup'_le _ _ fun i _ ↦ le_sup'_of_le (μ ∘ σ) (mem_univ (σ.symm i)) (by simp))

/-- $`\max_j \lambda_j` is positively homogeneous of degree one. -/
theorem sup'_smul [Nonempty ι] {t : ℝ} (ht : 0 ≤ t) (μ : ι → ℝ) :
    univ.sup' univ_nonempty (t • μ) = t * univ.sup' univ_nonempty μ :=
  (mul₀_sup' ht μ univ univ_nonempty).symm

/-- In dimension at least two, $`\max_j \lambda_j` is not differentiable at $`e = (1, \ldots, 1)`:
along the line $`e + t e_a` it is $`1 + \max(t, 0)`. -/
theorem not_differentiableAt_sup' [Nontrivial ι] :
    ¬ DifferentiableAt ℝ (fun μ : ι → ℝ ↦ univ.sup' univ_nonempty μ) fun _ ↦ 1 := by
  classical
  intro h
  obtain ⟨a, b, hab⟩ := exists_pair_ne ι
  set L : ℝ → ι → ℝ := fun t ↦ (fun _ ↦ 1) + t • Pi.single a 1
  have hL : ∀ t, univ.sup' univ_nonempty (L t) = 1 + max t 0 := fun t ↦ by
    refine le_antisymm (sup'_le _ _ fun i _ ↦ ?_) ?_
    · by_cases hi : i = a
      · subst hi
        simp [L]
      · simp [L, hi]
    · rw [← max_add_add_left, add_zero]
      refine max_le ?_ ?_
      · exact le_sup'_of_le (L t) (mem_univ a) (by simp [L])
      · exact le_sup'_of_le (L t) (mem_univ b) (by simp [L, hab.symm])
  have hdL : DifferentiableAt ℝ L 0 := by fun_prop
  refine TauCeti.SpectralGradientExamples.not_differentiableAt_one_add_max_zero ?_
  have hcomp : DifferentiableAt ℝ (fun t ↦ univ.sup' univ_nonempty (L t)) 0 :=
    DifferentiableAt.comp (f := L) (g := fun μ : ι → ℝ ↦ univ.sup' univ_nonempty μ) 0
      (by simpa [L] using h) hdL
  simpa only [hL] using hcomp

/-- In dimension at least two, $`(\max_j \lambda_j, \Gamma_n)` is not an admissible pair, although
$`\max_j \lambda_j` is symmetric ({name}`sup'_comp_perm`) and positively homogeneous
({name}`sup'_smul`): it is not differentiable at $`e \in \Gamma_n`. -/
theorem not_isAdmissiblePair_sup' [DecidableEq ι] [Nontrivial ι] :
    ¬ IsAdmissiblePair {μ : ι → ℝ | ∀ i, 0 < μ i} fun μ ↦ univ.sup' univ_nonempty μ :=
  fun h ↦ not_differentiableAt_sup' (h.differentiableAt (μ := fun _ ↦ 1) fun _ ↦ one_pos)

end TauCeti.Examples.AdmissiblePair
