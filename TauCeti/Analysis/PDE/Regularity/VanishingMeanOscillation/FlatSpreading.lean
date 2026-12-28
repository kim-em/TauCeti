/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Regularity.Boundary.ConstantCoefficientDecay
public import TauCeti.MeasureTheory.Integral.MaximalFunction
import TauCeti.MeasureTheory.Integral.Average.Comparison
import TauCeti.MeasureTheory.Integral.MaximalFunction.Localization

set_option doc.verso true

/-!
# Spreading of the level sets of a maximal function near a flat-boundary solution

Let $`H = \{z \mid c_0 < \langle z, \nu \rangle\}` be a half-space, let $`A` be a constant matrix
with $`\lambda \|\xi\|^2 \le \xi^T A \xi` and $`|\zeta^T A \xi| \le \Lambda \|\zeta\| \|\xi\|`,
$`\lambda > 0`, and let $`v \in H^1(B(x_0, R))` vanish outside $`H` and solve
$`-\operatorname{div}(A \nabla v) = 0` weakly on $`B(x_0, R) \cap H`. Let $`F \in L^2(B(x_0, R))`
be a vector field close to $`\nabla v`: $`⨍_{B(x_0, R)} \|F - \nabla v\|^2 \le \eta t` with
$`\eta \le 1`, and let $`f = M(\|F\|^2)` be the centred maximal function
({name}`TauCeti.maximalFunction`). This file proves that the level sets of $`f` spread at every
ball $`B(x, r)` with $`\operatorname{dist}(x, x_0) + r \le R / 4`
({forward}`TauCeti.PDE.exists_volume_lt_maximalFunction_inter_ball_le_of_forall_energyFormH1_inf_eq_zero`):
there is $`N > 1`, depending only on the dimension, $`\lambda` and $`\Lambda`, such that if
$`f(y) \le t` at some $`y \in B(x, r)`, then

$`|\{f > N t\} \cap B(x, r)| \le 8^d \eta |B(x_0, R / 2)|`,

where $`d` is the dimension. The position of the hyperplane relative to $`B(x, r)` is arbitrary:
the ball may meet it, lie above it, or lie below it.

This is the step at the balls near the boundary in the Byun–Wang proof of the global $`W^{1,p}`
estimate on Reifenberg-flat domains, for $`F = 1_\Omega \nabla u` with $`u` a solution on the
domain $`\Omega`. Near a frontier point the domain is trapped between two hyperplanes, and
$`1_\Omega \nabla u` is close in $`L^2` to the gradient of such a $`v`, the solution of a frozen
problem on a flat half-ball. With this closeness as input, the present statement is the boundary
counterpart of the interior spreading
{name (scope := "TauCeti.Analysis.PDE.Regularity.VanishingMeanOscillation.Spreading")}`TauCeti.PDE.exists_forall_volume_lt_maximalFunction_inter_ball_lt`,
and both feed the covering argument
{name (scope := "TauCeti.MeasureTheory.Covering.LevelSetDecay")}`TauCeti.setLIntegral_rpow_le_of_forall_ball`.

## The argument

* *The frozen solution.* For $`z \in B(x, r)` and $`\rho < r`, the ball $`B(z, \rho)` has its
  centre in $`B(x_0, R / 4)` and radius at most $`R / 4`, so the decay estimate at a flat boundary
  ({name}`TauCeti.PDE.exists_setAverage_ball_norm_gradient_sq_le_of_forall_energyFormH1_inf_eq_zero`)
  bounds $`⨍_{B(z, \rho)} \|\nabla v\|^2` by a constant times $`⨍_{B(x_0, R)} \|\nabla v\|^2`.
  Since $`y \in B(x_0, R)`, the average of $`\|F\|^2` over $`B(x_0, R)` is at most $`2^d t`, and
  so that of $`\|\nabla v\|^2` is at most $`2 (2^d + \eta) t \le 2 (2^d + 1) t`
  ({name}`TauCeti.setAverage_norm_sq_le_of_maximalFunction_le`).
* *Small and large balls.* Splitting $`F = (F - \nabla v) + \nabla v` on the small balls and using
  $`f(y) \le t` on the large ones ({name}`TauCeti.setOf_lt_maximalFunction_inter_ball_subset`),
  every point of $`\{f > N t\} \cap B(x, r)` has $`M(1_{B(x_0, R)} \|F - \nabla v\|^2) > t`.
* *The maximal inequality.* The weak type $`(1, 1)` inequality
  ({name}`TauCeti.measure_lt_maximalFunction_indicator_ball_le`) bounds the measure of that set by
  $`8^d \eta |B(x_0, R / 2)|`.

## References

* L. A. Caffarelli, I. Peral, _On $`W^{1,p}` estimates for elliptic equations in divergence form_,
  Comm. Pure Appl. Math. *51* (1998), 1–21.
* S.-S. Byun, L. Wang, _Elliptic equations with BMO coefficients in Reifenberg domains_, Comm. Pure
  Appl. Math. *57* (2004), 1283–1310, the proof of Theorem 1.5.
-/

public section

open InnerProductSpace MeasureTheory Metric Module Set TopologicalSpace
open scoped ENNReal InnerProductSpace Matrix

namespace TauCeti

namespace PDE

variable {ι : Type*} [Fintype ι]

/-- *Spreading of the level sets of a maximal function near a flat-boundary solution.* For
$`\lambda > 0` and $`\Lambda` there is $`N > 1` with the following property. Let
$`H = \{z \mid c_0 < \langle z, \nu \rangle\}`, $`\nu \ne 0`, let $`A` be a constant matrix with
$`\lambda \|\xi\|^2 \le \xi^T A \xi` and $`|\zeta^T A \xi| \le \Lambda \|\zeta\| \|\xi\|`, and let
$`v \in H^1(B(x_0, R))` vanish outside $`H` and solve $`-\operatorname{div}(A \nabla v) = 0` weakly
on $`B(x_0, R) \cap H`. Let $`F \in L^2(B(x_0, R))` satisfy
$`⨍_{B(x_0, R)} \|F - \nabla v\|^2 \le \eta t` with $`\eta \le 1`, let $`f = M(\|F\|^2)`, and let
$`\operatorname{dist} x x_0 + r \le R / 4`. If some $`y \in B(x, r)` has $`f(y) \le t`, then

$`|\{f > N t\} \cap B(x, r)| \le 8^d \eta |B(x_0, R / 2)|`

in dimension $`d`. -/
theorem exists_volume_lt_maximalFunction_inter_ball_le_of_forall_energyFormH1_inf_eq_zero
    [DecidableEq ι] {lam Lam : ℝ} (hlam : 0 < lam) :
    ∃ N : ℝ≥0∞, 1 < N ∧ N ≠ ∞ ∧ ∀ {H : Opens (EuclideanSpace ℝ ι)} {A : Matrix ι ι ℝ}
      {ν x₀ x y : EuclideanSpace ℝ ι} {c₀ R r η : ℝ}
      {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
      {v : W1p volume (⟨ball x₀ R, isOpen_ball⟩ : Opens (EuclideanSpace ℝ ι)) 2} {t : ℝ≥0∞},
      (∀ ξ : EuclideanSpace ℝ ι, lam * ‖ξ‖ ^ 2 ≤ A.toQuadraticForm' ξ) →
      (∀ ζ ξ : EuclideanSpace ℝ ι, |ζ ⬝ᵥ (A *ᵥ ξ)| ≤ Lam * ‖ζ‖ * ‖ξ‖) → ν ≠ 0 →
      (∀ z, z ∈ H ↔ c₀ < ⟪z, ν⟫_ℝ) →
      (∀ᵐ z ∂volume.restrict (ball x₀ R), z ∉ H → W1p.value v z = 0) →
      (∀ w : W1p0 volume ((⟨ball x₀ R, isOpen_ball⟩ : Opens (EuclideanSpace ℝ ι)) ⊓ H) 2,
        energyFormH1 (fun _ => A) 0 0 (W1p.restrictL inf_le_left v)
          (w : W1p volume ((⟨ball x₀ R, isOpen_ball⟩ : Opens (EuclideanSpace ℝ ι)) ⊓ H) 2) = 0) →
      MemLp F 2 (volume.restrict (ball x₀ R)) → dist x x₀ + r ≤ R / 4 → y ∈ ball x r →
      maximalFunction volume (fun z => ‖F z‖ₑ ^ (2 : ℝ)) y ≤ t → η ≤ 1 →
      ⨍ z in ball x₀ R, ‖F z - W1p.gradient v z‖ ^ 2 ≤ η * t.toReal →
      volume ({z | N * t < maximalFunction volume (fun z => ‖F z‖ₑ ^ (2 : ℝ)) z} ∩ ball x r) ≤
        ENNReal.ofReal (8 ^ Fintype.card ι * η) * volume (ball x₀ (R / 2)) := by
  obtain ⟨C, hC, hdec⟩ :=
    exists_setAverage_ball_norm_gradient_sq_le_of_forall_energyFormH1_inf_eq_zero (ι := ι)
      (Lam := Lam) hlam
  set D := ENNReal.ofReal (C * (2 * (2 ^ Fintype.card ι + 1)))
  refine ⟨4 ^ Fintype.card ι + 2 * (1 + D), ?_, by finiteness, ?_⟩
  · calc (1 : ℝ≥0∞) < 2 := by norm_num
      _ ≤ 2 * (1 + D) := le_mul_of_one_le_right' le_self_add
      _ ≤ _ := le_add_self
  intro H A ν x₀ x y c₀ R r η F v t hA hA' hν hH hv0 hv hF hxr hy hFy hη1 hcomp
  rcases eq_or_ne t ∞ with rfl | ht
  · -- At `t = ∞` the superlevel set is empty.
    rw [ENNReal.mul_top (by positivity)]
    simp
  have hr : 0 < r := pos_of_mem_ball hy
  have hrR : r ≤ R / 4 := by linarith [dist_nonneg (x := x) (y := x₀)]
  have hball2 : ball x (2 * r) ⊆ ball x₀ R := ball_subset_ball' (by linarith)
  have hyR : y ∈ ball x₀ R := hball2 (ball_subset_ball (by linarith) hy)
  have hgv : MemLp (fun z => W1p.gradient v z) 2 (volume.restrict (ball x₀ R)) := Lp.memLp _
  have hvavg := setAverage_norm_sq_le_of_maximalFunction_le volume (η := 1) (subset_univ _) hyR
    ht hF hgv (by simpa only [indicator_univ] using hFy) (hcomp.trans (by gcongr))
  rw [finrank_euclideanSpace] at hvavg
  -- On the balls `B(z, ρ)`, `z ∈ B(x, r)`, `ρ < r`, the decay estimate controls `‖∇v‖²`.
  have hsmall : ∀ z ∈ ball x r, ∀ ρ, 0 < ρ → ρ < r →
      ∫⁻ w in ball z ρ, ‖W1p.gradient v w‖ₑ ^ (2 : ℝ) ≤ volume (ball z ρ) * (D * t) := by
    intro z hz ρ hρ hρr
    have hz4 : z ∈ ball x₀ (R / 4) :=
      mem_ball.2 (by linarith [dist_triangle z x x₀, mem_ball.1 hz])
    have hsub : ball z ρ ⊆ ball x₀ R := ball_subset_ball' (by linarith [mem_ball.1 hz4])
    have hzρ := (hdec (U := ⟨ball x₀ R, isOpen_ball⟩) hA hA' hν hH subset_rfl hv0 hv hz4 hρ
      (hρr.le.trans hrR)).trans (mul_le_mul_of_nonneg_left hvavg hC.le)
    refine (setLIntegral_enorm_rpow_le_of_setAverage_le zero_le_two measure_ball_lt_top.ne
      (by simpa only [Real.rpow_two] using
        IntegrableOn.mono_set (hgv.integrable_norm_pow two_ne_zero) hsub)
      (by simpa only [Real.rpow_two] using hzρ)).trans_eq ?_
    rw [← mul_assoc C, ENNReal.ofReal_mul' ENNReal.toReal_nonneg, ENNReal.ofReal_toReal ht]
  -- Where `f > N t`, the maximal function of the comparison error exceeds `t`.
  have hS := setOf_lt_maximalFunction_inter_ball_subset volume
    (g := fun z => W1p.gradient v z) one_le_two hball2 (Lp.aestronglyMeasurable _) hy hFy hsmall
  rw [finrank_euclideanSpace, show (2 : ℝ≥0∞) ^ ((2 : ℝ) - 1) = 2 by norm_num,
    show 4 ^ Fintype.card ι * t + 2 * (t + D * t) = (4 ^ Fintype.card ι + 2 * (1 + D)) * t by
      ring] at hS
  -- The maximal inequality bounds the measure of that set.
  have hdiff : IntegrableOn (fun z => ‖F z - W1p.gradient v z‖ ^ 2) (ball x₀ R) :=
    (hF.sub hgv).integrable_norm_pow two_ne_zero
  have hlev := measure_lt_maximalFunction_indicator_ball_le volume (x := x₀) (r := R / 2)
    (g := fun z => F z - W1p.gradient v z) zero_le_two ht
    (by simpa only [show 2 * (R / 2) = R by ring, Real.rpow_two] using hdiff)
    (by simpa only [show 2 * (R / 2) = R by ring, Real.rpow_two] using hcomp)
  rw [show 2 * (R / 2) = R by ring, finrank_euclideanSpace] at hlev
  exact (measure_mono hS).trans hlev

end PDE

end TauCeti
