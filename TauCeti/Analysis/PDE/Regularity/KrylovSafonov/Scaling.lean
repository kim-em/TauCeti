/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Regularity.KrylovSafonov.Harnack
public import TauCeti.Analysis.PDE.Regularity.KrylovSafonov.Holder
import TauCeti.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.PDE.MaximumPrinciple.NonDivergence.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import scripts.DocRoles

set_option doc.verso true

/-!
# The form of the Krylov–Safonov estimates is forced

Let $`a` be uniformly elliptic on $`B(x_0, 2 r) \subseteq \mathbb{R}^n` with constants
$`\lambda \le \Lambda`, and let $`u` be a $`C^2` solution of
$`\sum_{i,j} a^{ij} \partial_i \partial_j u = f` there, with $`f \in L^n(B(x_0, 2 r))`. The interior
Hölder estimate of Krylov and Safonov
({name}`TauCeti.PDE.exists_holderOnWith_of_sum_mul_fderiv_fderiv_eq`) says that $`u` is
$`\alpha`-Hölder on $`B(x_0, r)` with constant

$`C r^{-\alpha} \left(\sup_{B(x_0, 2 r)} |u| + r \|f\|_{L^n(B(x_0, 2 r))} / \lambda\right)`,

and their Harnack inequality ({name}`TauCeti.PDE.exists_le_mul_add_of_sum_mul_fderiv_fderiv_eq`)
says that a nonnegative solution satisfies
$`u(x) \le C \left(u(y) + r \|f\|_{L^n(B(x_0, 2 r))} / \lambda\right)` for $`x, y \in B(x_0, r)`.
This file shows that the shape of both bounds is forced, in every dimension $`n \ge 1` and for every
pair of ellipticity constants $`0 < \lambda \le \Lambda`.

* *The Hölder estimate is quantitative in $`\sup |u|`.* On a fixed ball, no bound on the Hölder
  constant of the bounded solutions of the homogeneous equation
  $`\sum_{i,j} a^{ij} \partial_i \partial_j u = 0` holds
  ({forward}`TauCeti.PDE.not_exists_forall_holderOnWith_of_sum_mul_fderiv_fderiv_eq_zero`). So the
  Hölder constant cannot be bounded in terms of the data $`f`, $`\lambda` and $`r` alone. The
  witnesses are the multiples $`t x_i` of a coordinate function: the map $`u \mapsto t u` scales
  both the Hölder constant and $`\sup |u|` by $`|t|`, and leaves the homogeneous equation unchanged.
* *The power of $`r` in the Hölder estimate is forced.* For $`\beta \ne \alpha` there is no constant
  $`C` such that every such solution is $`\alpha`-Hölder on $`B(x_0, r)` with constant
  $`C r^{-\beta} \left(\sup |u| + r \|f\|_n / \lambda\right)`
  ({forward}`TauCeti.PDE.not_exists_forall_holderOnWith_of_sum_mul_fderiv_fderiv_eq`). The witness
  is the coordinate function $`x_i` on balls about $`0`, for which the Hölder bound reads
  $`1 \le 2 C r^{\alpha - \beta}`.
* *The Harnack inequality needs the datum.* On a fixed ball, no constant $`C` gives
  $`u(x) \le C u(y)` for all nonnegative solutions
  ({forward}`TauCeti.PDE.not_exists_forall_le_mul_of_sum_mul_fderiv_fderiv_eq`). The witness is
  $`\|x - x_0\|^2`, which vanishes at $`x_0` and solves the equation for $`a = \lambda I` and the
  constant datum $`f = 2 n \lambda`.
* *The power of $`r` in the Harnack inequality is forced.* For $`\gamma \ne 1` there is no constant
  $`C` with $`u(x) \le C \left(u(y) + r^{\gamma} \|f\|_n / \lambda\right)` for all nonnegative
  solutions ({forward}`TauCeti.PDE.not_exists_forall_le_mul_add_of_sum_mul_fderiv_fderiv_eq`). For
  $`\|x\|^2` on balls about $`0` its $`L^n` datum norm is $`4 n \lambda r |B(0, 1)|^{1/n}`, and
  comparing the values $`r^2/4` and $`0` gives $`1 \le 16 n |B(0, 1)|^{1/n} C r^{\gamma - 1}`.

All witnesses are smooth solutions with constant coefficients, so the same obstructions apply to
every class of solutions containing them.

## References

* D. Gilbarg and N. S. Trudinger, _Elliptic Partial Differential Equations of Second Order_,
  Section 9.7, Corollaries 9.24 and 9.25.
-/

public section

noncomputable section

open Metric MeasureTheory Set
open scoped ENNReal NNReal

namespace TauCeti

namespace PDE

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {lam Lam : ℝ}

/-- For the isotropic coefficients $`c I`, the operator $`\sum_{i,j} a^{ij} \partial_i \partial_j`
applied to $`\|x - x_0\|^2` is the constant $`2 n c`. -/
private theorem sum_smul_one_mul_fderiv_fderiv_norm_sub_sq (c : ℝ) (x₀ x : EuclideanSpace ℝ ι) :
    ∑ i, ∑ j, (c • (1 : Matrix ι ι ℝ)) i j *
        fderiv ℝ (fderiv ℝ fun y : EuclideanSpace ℝ ι ↦ ‖y - x₀‖ ^ 2) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
      2 * Fintype.card ι * c := by
  simp_rw [sub_eq_add_neg]
  rw [fderiv_fderiv_comp_add_right (fun z : EuclideanSpace ℝ ι ↦ ‖z‖ ^ 2)]
  have h := sum_mul_fderiv_fderiv_add_fderiv_norm_sq (A := c • (1 : Matrix ι ι ℝ)) (x := x + -x₀)
    (v := 0)
  simp only [map_zero, add_zero, inner_zero_right, mul_zero, Matrix.trace_smul, Matrix.trace_one,
    smul_eq_mul] at h
  rw [h]
  ring

/-- The vector $`(r/2) e_i` has norm $`r/2`. -/
private theorem norm_single_half {r : ℝ} (hr : 0 < r) (i : ι) :
    ‖EuclideanSpace.single i (r / 2)‖ = r / 2 := by
  rw [PiLp.norm_single, Real.norm_of_nonneg (by positivity)]

/-- The test points $`x_0 \pm (r/2) e_i` lie in $`B(x_0, r)`, at distance {lean}`r` from each other.
-/
private theorem add_sub_single_half_mem_ball (x₀ : EuclideanSpace ℝ ι) {r : ℝ} (hr : 0 < r)
    (i : ι) :
    x₀ + EuclideanSpace.single i (r / 2) ∈ ball x₀ r ∧
      x₀ - EuclideanSpace.single i (r / 2) ∈ ball x₀ r ∧
      dist (x₀ + EuclideanSpace.single i (r / 2)) (x₀ - EuclideanSpace.single i (r / 2)) = r := by
  have he := norm_single_half hr i
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, he]
    linarith
  · rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, he]
    linarith
  · rw [dist_eq_norm, add_sub_sub_cancel, ← two_smul ℝ, norm_smul, he, Real.norm_two]
    ring

/-- *The Krylov–Safonov Hölder estimate is quantitative in $`\sup |u|`.* Let $`n \ge 1` be the
dimension, $`0 < \lambda \le \Lambda`, $`r > 0` and $`\alpha \ge 0`. There is no constant $`K` such
that every bounded $`C^2` solution $`u` of the homogeneous equation
$`\sum_{i,j} a^{ij} \partial_i \partial_j u = 0` in $`B(x_0, 2 r)`, for any coefficient field $`a`
uniformly elliptic there with constants $`\lambda, \Lambda`, is {lean}`α`-Hölder on $`B(x_0, r)`
with constant $`K`.

So the Hölder constant in {name}`TauCeti.PDE.exists_holderOnWith_of_sum_mul_fderiv_fderiv_eq` cannot
be bounded by the data $`f`, $`\lambda` and {lean}`r` alone: for $`f = 0` any such bound is a fixed
$`K`. The multiples $`t x_i` of a coordinate function, solutions for $`a = \lambda I`, have Hölder
constants on $`B(x_0, r)` that grow with $`|t|`. -/
theorem not_exists_forall_holderOnWith_of_sum_mul_fderiv_fderiv_eq_zero [Nonempty ι]
    (hlam : 0 < lam) (hlamLam : lam ≤ Lam) (x₀ : EuclideanSpace ℝ ι) {r : ℝ} (hr : 0 < r)
    (α : ℝ≥0) :
    ¬ ∃ K : ℝ≥0, ∀ ⦃a : EuclideanSpace ℝ ι → Matrix ι ι ℝ⦄ ⦃u : EuclideanSpace ℝ ι → ℝ⦄,
      UniformlyEllipticOn (ball x₀ (2 * r)) a lam Lam →
      ContDiffOn ℝ 2 u (ball x₀ (2 * r)) → (∃ M, ∀ x ∈ ball x₀ (2 * r), |u x| ≤ M) →
      (∀ x ∈ ball x₀ (2 * r), ∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ u) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) = 0) →
      HolderOnWith K α u (ball x₀ r) := by
  rintro ⟨K, hK⟩
  obtain ⟨i⟩ := ‹Nonempty ι›
  -- The slope `t` makes `t r` exceed the Hölder bound `K r ^ α` at distance `r`.
  set t : ℝ := K * r ^ (α : ℝ) / r + 1 with ht
  have ht0 : 0 ≤ t := by positivity
  set ℓ : EuclideanSpace ℝ ι →L[ℝ] ℝ := t • EuclideanSpace.proj i
  have hℓ (y : EuclideanSpace ℝ ι) : ℓ y = t * y i := by simp [ℓ]
  have hhol := hK (a := fun _ ↦ lam • (1 : Matrix ι ι ℝ)) (u := ℓ)
    (uniformlyEllipticOn_const_smul_one _ hlam le_rfl hlamLam) ℓ.contDiff.contDiffOn
    ⟨t * (‖x₀‖ + 2 * r), fun y hy ↦ by
      rw [hℓ, abs_mul, abs_of_nonneg ht0]
      refine mul_le_mul_of_nonneg_left ?_ ht0
      calc |y i| ≤ ‖y‖ := EuclideanSpace.abs_apply_le_norm y i
        _ ≤ ‖x₀‖ + 2 * r := by
          have := norm_le_norm_add_norm_sub' y x₀
          rw [← dist_eq_norm] at this
          linarith [mem_ball.1 hy]⟩
    (fun x _ ↦ by simp [ℓ.fderiv_fderiv])
  -- The values at `x₀ ± (r/2) eᵢ`, at distance `r`, differ by `t r`.
  obtain ⟨hmem, hmem', hd⟩ := add_sub_single_half_mem_ball x₀ hr i
  set e : EuclideanSpace ℝ ι := EuclideanSpace.single i (r / 2)
  have hval : dist (ℓ (x₀ + e)) (ℓ (x₀ - e)) = t * r := by
    rw [hℓ, hℓ]
    simp only [e, PiLp.add_apply, PiLp.sub_apply, PiLp.single_apply, ite_true, Real.dist_eq]
    rw [show t * (x₀ i + r / 2) - t * (x₀ i - r / 2) = t * r by ring,
      abs_of_nonneg (by positivity)]
  have h := hhol.dist_le hmem hmem'
  rw [hval, hd] at h
  have htr : t * r = K * r ^ (α : ℝ) + r := by
    rw [ht]
    field_simp
  linarith

/-- *The power of $`r` in the Krylov–Safonov Hölder estimate is forced.* Let $`n \ge 1` be the
dimension, $`0 < \lambda \le \Lambda`, $`\alpha \ge 0` and $`\beta \ne \alpha`. There is no constant
$`C` such that for every $`r > 0`, every coefficient field $`a` uniformly elliptic on $`B(x_0, 2 r)`
with constants $`\lambda, \Lambda` and every $`C^2` solution $`u` of
$`\sum_{i,j} a^{ij} \partial_i \partial_j u = f` there with $`|u| \le M` and
$`f \in L^n(B(x_0, 2 r))`, the function $`u` is {lean}`α`-Hölder on $`B(x_0, r)` with constant
$`C r^{-\beta} \left(M + r \|f\|_{L^n(B(x_0, 2 r))} / \lambda\right)`.

With $`\beta = \alpha` such a constant exists for the Krylov–Safonov exponent {lean}`α`, by
{name}`TauCeti.PDE.exists_holderOnWith_of_sum_mul_fderiv_fderiv_eq`. The coordinate function $`x_i`,
a solution of the homogeneous equation for $`a = \lambda I`, violates every bound with
$`\beta \ne \alpha` for a suitable radius. -/
theorem not_exists_forall_holderOnWith_of_sum_mul_fderiv_fderiv_eq [Nonempty ι]
    (hlam : 0 < lam) (hlamLam : lam ≤ Lam) {α : ℝ≥0} {β : ℝ} (hβ : β ≠ α) :
    ¬ ∃ C : ℝ, ∀ ⦃r M : ℝ⦄ ⦃x₀ : EuclideanSpace ℝ ι⦄ ⦃a : EuclideanSpace ℝ ι → Matrix ι ι ℝ⦄
      ⦃u f : EuclideanSpace ℝ ι → ℝ⦄, 0 < r →
      UniformlyEllipticOn (ball x₀ (2 * r)) a lam Lam →
      ContDiffOn ℝ 2 u (ball x₀ (2 * r)) → (∀ x ∈ ball x₀ (2 * r), |u x| ≤ M) →
      (∀ x ∈ ball x₀ (2 * r), ∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ u) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) = f x) →
      MemLp f (Fintype.card ι) (volume.restrict (ball x₀ (2 * r))) →
      HolderOnWith (C * r ^ (-β) * (M + r * (eLpNorm f (Fintype.card ι)
        (volume.restrict (ball x₀ (2 * r)))).toReal / lam)).toNNReal α u (ball x₀ r) := by
  rintro ⟨C, hC⟩
  obtain ⟨i⟩ := ‹Nonempty ι›
  obtain ⟨r, hr, hlt⟩ := Real.exists_pos_mul_rpow_lt (2 * max C 0) one_pos
    (sub_ne_zero.2 hβ.symm : (α : ℝ) - β ≠ 0)
  set ℓ : EuclideanSpace ℝ ι →L[ℝ] ℝ := EuclideanSpace.proj i
  have hℓ (y : EuclideanSpace ℝ ι) : ℓ y = y i := by simp [ℓ]
  have hhol := hC (r := r) (M := 2 * r) (x₀ := 0) (a := fun _ ↦ lam • (1 : Matrix ι ι ℝ))
    (u := ℓ) (f := 0) hr (uniformlyEllipticOn_const_smul_one _ hlam le_rfl hlamLam)
    ℓ.contDiff.contDiffOn
    (fun y hy ↦ by
      rw [hℓ]
      calc |y i| ≤ ‖y‖ := EuclideanSpace.abs_apply_le_norm y i
        _ ≤ 2 * r := (mem_ball_zero_iff.1 hy).le)
    (fun x _ ↦ by simp [ℓ.fderiv_fderiv]) MemLp.zero
  rw [eLpNorm_zero, ENNReal.toReal_zero, mul_zero, zero_div, add_zero] at hhol
  -- The values at `± (r/2) eᵢ` differ by `r`, at distance `r`.
  obtain ⟨hmem, hmem', hd⟩ := add_sub_single_half_mem_ball 0 hr i
  set e : EuclideanSpace ℝ ι := EuclideanSpace.single i (r / 2)
  have hval : dist (ℓ (0 + e)) (ℓ (0 - e)) = r := by
    simp [hℓ, e, Real.dist_eq, abs_of_pos hr]
  have h := hhol.dist_le hmem hmem'
  rw [hval, hd, Real.coe_toNNReal'] at h
  -- The bound reads `r ≤ 2 max C 0 r ^ (α - β) r < r`.
  have hpow : r ^ (-β) * (2 * r) * r ^ (α : ℝ) = 2 * (r ^ ((α : ℝ) - β) * r) := by
    rw [Real.rpow_sub hr, Real.rpow_neg hr.le]
    field_simp
  have hbound : max (C * r ^ (-β) * (2 * r)) 0 * r ^ (α : ℝ) ≤
      2 * max C 0 * r ^ ((α : ℝ) - β) * r := by
    rcases le_total C 0 with hC0 | hC0
    · rw [max_eq_right (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hC0
        (by positivity)) (by positivity)), zero_mul]
      positivity
    · rw [max_eq_left (by positivity), max_eq_left hC0, mul_assoc C, mul_assoc C, hpow]
      exact le_of_eq (by ring)
  nlinarith [h.trans hbound, mul_lt_mul_of_pos_right hlt hr]

/-- *The Krylov–Safonov Harnack inequality needs the datum.* Let $`n \ge 1` be the dimension,
$`0 < \lambda \le \Lambda` and $`r > 0`. There is no constant $`C` such that every nonnegative
$`C^2` solution $`u` of $`\sum_{i,j} a^{ij} \partial_i \partial_j u = f` in $`B(x_0, 2 r)`, for any
coefficient field $`a` uniformly elliptic there with constants $`\lambda, \Lambda` and any
$`f \in L^n(B(x_0, 2 r))`, satisfies $`u(x) \le C u(y)` for all $`x, y \in B(x_0, r)`.

So the term $`r \|f\|_n / \lambda` in
{name}`TauCeti.PDE.exists_le_mul_add_of_sum_mul_fderiv_fderiv_eq` cannot be dropped. The witness is
$`\|x - x_0\|^2`, a solution for $`a = \lambda I` and $`f = 2 n \lambda`, which vanishes at
{lean}`x₀` and nowhere else. -/
theorem not_exists_forall_le_mul_of_sum_mul_fderiv_fderiv_eq [Nonempty ι]
    (hlam : 0 < lam) (hlamLam : lam ≤ Lam) (x₀ : EuclideanSpace ℝ ι) {r : ℝ} (hr : 0 < r) :
    ¬ ∃ C : ℝ, ∀ ⦃a : EuclideanSpace ℝ ι → Matrix ι ι ℝ⦄ ⦃u f : EuclideanSpace ℝ ι → ℝ⦄,
      UniformlyEllipticOn (ball x₀ (2 * r)) a lam Lam →
      ContDiffOn ℝ 2 u (ball x₀ (2 * r)) → (∀ x ∈ ball x₀ (2 * r), 0 ≤ u x) →
      (∀ x ∈ ball x₀ (2 * r), ∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ u) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) = f x) →
      MemLp f (Fintype.card ι) (volume.restrict (ball x₀ (2 * r))) →
      ∀ x ∈ ball x₀ r, ∀ y ∈ ball x₀ r, u x ≤ C * u y := by
  rintro ⟨C, hC⟩
  obtain ⟨i⟩ := ‹Nonempty ι›
  have : IsFiniteMeasure (volume.restrict (ball x₀ (2 * r))) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  obtain ⟨hmem, -, -⟩ := add_sub_single_half_mem_ball x₀ hr i
  have he := norm_single_half hr i
  set e : EuclideanSpace ℝ ι := EuclideanSpace.single i (r / 2)
  have h := hC (a := fun _ ↦ lam • (1 : Matrix ι ι ℝ)) (u := fun y ↦ ‖y - x₀‖ ^ 2)
    (f := fun _ ↦ 2 * Fintype.card ι * lam)
    (uniformlyEllipticOn_const_smul_one _ hlam le_rfl hlamLam)
    ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).contDiffOn
    (fun _ _ ↦ by positivity) (fun x _ ↦ sum_smul_one_mul_fderiv_fderiv_norm_sub_sq lam x₀ x)
    (memLp_const _) (x₀ + e) hmem x₀ (mem_ball_self hr)
  -- The value `r² / 4 > 0` at `x₀ + (r/2) eᵢ` is not bounded by `C` times the value `0` at `x₀`.
  rw [add_sub_cancel_left, he, sub_self, norm_zero] at h
  nlinarith

/-- *The power of $`r` in the Krylov–Safonov Harnack inequality is forced.* Let $`n \ge 1` be the
dimension, $`0 < \lambda \le \Lambda` and $`\gamma \ne 1`. There is no constant $`C` such that for
every $`r > 0`, every coefficient field $`a` uniformly elliptic on $`B(x_0, 2 r)` with constants
$`\lambda, \Lambda` and every nonnegative $`C^2` solution $`u` of
$`\sum_{i,j} a^{ij} \partial_i \partial_j u = f` there with $`f \in L^n(B(x_0, 2 r))`,
$`u(x) \le C \left(u(y) + r^{\gamma} \|f\|_{L^n(B(x_0, 2 r))} / \lambda\right)` for all
$`x, y \in B(x_0, r)`.

With $`\gamma = 1` such a constant exists, by
{name}`TauCeti.PDE.exists_le_mul_add_of_sum_mul_fderiv_fderiv_eq`. The function $`\|x\|^2`, a
solution for $`a = \lambda I` and $`f = 2 n \lambda`, violates every bound with $`\gamma \ne 1` for
a suitable radius. -/
theorem not_exists_forall_le_mul_add_of_sum_mul_fderiv_fderiv_eq [Nonempty ι]
    (hlam : 0 < lam) (hlamLam : lam ≤ Lam) {γ : ℝ} (hγ : γ ≠ 1) :
    ¬ ∃ C : ℝ, ∀ ⦃r : ℝ⦄ ⦃x₀ : EuclideanSpace ℝ ι⦄ ⦃a : EuclideanSpace ℝ ι → Matrix ι ι ℝ⦄
      ⦃u f : EuclideanSpace ℝ ι → ℝ⦄, 0 < r →
      UniformlyEllipticOn (ball x₀ (2 * r)) a lam Lam →
      ContDiffOn ℝ 2 u (ball x₀ (2 * r)) → (∀ x ∈ ball x₀ (2 * r), 0 ≤ u x) →
      (∀ x ∈ ball x₀ (2 * r), ∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ u) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) = f x) →
      MemLp f (Fintype.card ι) (volume.restrict (ball x₀ (2 * r))) →
      ∀ x ∈ ball x₀ r, ∀ y ∈ ball x₀ r, u x ≤ C * (u y + r ^ γ * (eLpNorm f (Fintype.card ι)
        (volume.restrict (ball x₀ (2 * r)))).toReal / lam) := by
  rintro ⟨C, hC⟩
  obtain ⟨i⟩ := ‹Nonempty ι›
  set n : ℕ := Fintype.card ι
  have hn : n ≠ 0 := Fintype.card_ne_zero
  set V : ℝ := volume.real (ball (0 : EuclideanSpace ℝ ι) 1) ^ (n : ℝ)⁻¹
  obtain ⟨r, hr, hlt⟩ := Real.exists_pos_mul_rpow_lt (16 * n * V * max C 0) one_pos
    (sub_ne_zero.2 hγ)
  have : IsFiniteMeasure (volume.restrict (ball (0 : EuclideanSpace ℝ ι) (2 * r))) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  obtain ⟨hmem, -, -⟩ := add_sub_single_half_mem_ball 0 hr i
  have he := norm_single_half hr i
  set e : EuclideanSpace ℝ ι := EuclideanSpace.single i (r / 2)
  rw [zero_add] at hmem
  have h := hC (r := r) (x₀ := 0) (a := fun _ ↦ lam • (1 : Matrix ι ι ℝ))
    (u := fun y ↦ ‖y - 0‖ ^ 2) (f := fun _ ↦ 2 * n * lam) hr
    (uniformlyEllipticOn_const_smul_one _ hlam le_rfl hlamLam)
    ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).contDiffOn
    (fun _ _ ↦ by positivity) (fun x _ ↦ sum_smul_one_mul_fderiv_fderiv_norm_sub_sq lam 0 x)
    (memLp_const _) e hmem 0 (mem_ball_self hr)
  -- The `Lⁿ` norm of the datum on `B(0, 2 r)` is `2 n λ (2 r) |B(0, 1)|^(1/n)`.
  have hf : (eLpNorm (fun _ : EuclideanSpace ℝ ι ↦ 2 * n * lam) n
      (volume.restrict (ball (0 : EuclideanSpace ℝ ι) (2 * r)))).toReal =
        2 * n * lam * (2 * r * V) := by
    rw [Measure.toReal_eLpNorm_const_ball volume _ (by exact_mod_cast hn) 0 (by positivity),
      finrank_euclideanSpace, ENNReal.toReal_natCast, Real.norm_of_nonneg (by positivity),
      Real.mul_rpow (by positivity) measureReal_nonneg, one_div,
      Real.pow_rpow_inv_natCast (by positivity) hn]
  rw [sub_zero, he, sub_zero, norm_zero, hf] at h
  -- The bound reads `r² ≤ 16 n |B(0, 1)|^(1/n) max C 0 r ^ (γ - 1) r² < r²`.
  have hpow : r ^ γ = r ^ (γ - 1) * r := by
    rw [Real.rpow_sub_one hr.ne']
    field_simp
  have hbound : C * ((0 : ℝ) ^ 2 + r ^ γ * (2 * n * lam * (2 * r * V)) / lam) ≤
      16 * n * V * max C 0 * r ^ (γ - 1) * r ^ 2 / 4 := by
    calc C * ((0 : ℝ) ^ 2 + r ^ γ * (2 * n * lam * (2 * r * V)) / lam)
        ≤ max C 0 * ((0 : ℝ) ^ 2 + r ^ γ * (2 * n * lam * (2 * r * V)) / lam) :=
          mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity)
      _ = 16 * n * V * max C 0 * r ^ (γ - 1) * r ^ 2 / 4 := by
          rw [hpow]
          field_simp
          ring
  nlinarith [h.trans hbound, mul_lt_mul_of_pos_right hlt (by positivity : (0 : ℝ) < r ^ 2)]

end PDE

end TauCeti
