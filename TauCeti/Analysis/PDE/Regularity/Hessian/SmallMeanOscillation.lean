/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Ellipticity.Basic
public import TauCeti.Analysis.Sobolev.Wkp.Basic
import TauCeti.Analysis.Matrix.Contraction.LpNorm
import TauCeti.Analysis.PDE.Ellipticity.Contraction
import TauCeti.Analysis.PDE.Ellipticity.Perturbation
import TauCeti.Analysis.PDE.Regularity.Hessian.OneBall
import TauCeti.Analysis.PDE.Regularity.SharpFunctionMethod
import TauCeti.MeasureTheory.Function.Lp.Restriction
import scripts.DocRoles

set_option doc.verso true

/-!
# The $`W^{2,p}` estimate for coefficients of small mean oscillation

Let $`a` be a measurable coefficient matrix on $`\mathbb{R}^{n+1}`, neither symmetric nor continuous
in general, and let $`u \in W^{2,s}(\mathbb{R}^{n+1})`, $`1 < s`, be a strong solution of the
non-divergence-form equation

$`\sum_{i,j} a_{ij} \partial_i \partial_j u = f` almost everywhere.

Suppose that $`a` is bounded by $`\Lambda` and has small mean oscillation at every scale: on every
ball $`B` there is a constant matrix $`A`, uniformly elliptic with constants
$`0 < \lambda \le \Lambda`, whose mean deviation $`\frac{1}{|B|}\int_B \|a - A\|` from $`a` is at
most $`\delta`. Both norms are operator norms of the attached bilinear forms
{name}`TauCeti.PDE.matrixBilinearForm`, as in the divergence-form estimate
{name (scope := "TauCeti.Analysis.PDE.Regularity.SmallMeanOscillation")}`TauCeti.PDE.exists_eLpNorm_gradient_le_of_forall_energyFormH1_eq_of_setAverage_le`.
This file proves the a priori estimate

$`\|D^2u\|_{L^p} \le C \|f\|_{L^p}`, $`1 < p < \infty`,

for every such $`u` whose weak Hessian $`D^2u` lies in $`L^p`, with $`C` and the threshold $`\delta`
depending only on $`n`, $`p`, $`s`, $`\lambda` and $`\Lambda`
({forward}`TauCeti.PDE.exists_eLpNorm_iteratedGradient_le_of_sum_mul_inner_eq_of_setAverage_le`).
For $`u \in W^{2,p}(\mathbb{R}^{n+1})` take $`s = p`. Only the mean oscillation of $`a` is
controlled, not its modulus of continuity, so coefficients with jumps are allowed as long as the
jumps are small in mean. Coefficients of vanishing mean oscillation have small mean oscillation on
small balls only; the passage from small balls to all scales, by localization, is not treated here.
The membership $`D^2u \in L^p` is the a priori integrability that the Fefferman–Stein inequality
requires.

## The argument

The proof is Krylov's sharp function method with mean oscillation in $`L^{\gamma}` for an exponent
$`1 < \gamma < p` with $`\gamma \le s`
({name}`TauCeti.PDE.exists_eLpNorm_le_of_forall_setAverage_norm_sub_rpow_le`), applied to the
operator-valued field $`D^2u`. Taking $`\gamma` close to $`1` is what reaches $`p \le 2`.

* *One ball.* Let $`x \in B_{\rho} = \operatorname{ball}(c, \rho)` and $`r = \kappa \rho` with
  $`\kappa \ge 1`, and freeze the coefficients on $`B_r` at the matrix $`A` given by the hypothesis,
  so that $`\sum_{i,j} A_{ij} \partial_i \partial_j u = F` on $`B_r` with
  $`|F| \le |f| + (n + 1) \|a - A\| \|D^2u\|`. Split $`u = w + h` on $`B_r`, where
  $`w \in W^{2,\gamma}(B_r)` solves the Dirichlet problem
  $`\sum_{i,j} A_{ij} \partial_i \partial_j w = F` with
  $`\|D^2w\|_{L^{\gamma}(B_r)} \le C \|F\|_{L^{\gamma}(B_r)}`, $`C` uniform in the ball and in $`A`
  ({name (scope := "TauCeti.Analysis.PDE.Regularity.Hessian.Dirichlet.Ball")}`TauCeti.exists_forall_exists_sum_mul_inner_iteratedGradient_eq_and_norm_le_of_ball`),
  and $`h` solves the homogeneous constant-coefficient equation, so that the mean oscillation of
  $`D^2h` in $`L^{\gamma}` decays like $`\kappa^{-\gamma}` (in the TauCeti.PDE namespace,
  {name (scope := "TauCeti.Analysis.PDE.Regularity.Hessian.Oscillation.Decay")}`TauCeti.PDE.setAverage_ball_norm_iteratedGradient_sub_setAverage_rpow_le_of_sum_mul_inner_eq_zero`).
  This is the estimate on one ball for constant coefficients
  ({name}`TauCeti.PDE.exists_setAverage_ball_norm_iteratedGradient_sub_setAverage_rpow_le_add`, in
  {module}`TauCeti.Analysis.PDE.Regularity.Hessian.OneBall`). With Hölder's inequality for the
  coefficient term ({name}`TauCeti.PDE.setAverage_norm_contraction_rpow_le`) this bounds the
  $`L^{\gamma}` mean oscillation of $`D^2u` on $`B_{\rho}` by
  $`\kappa^{-\gamma} \frac{1}{|B_r|}\int_{B_r} \|D^2u\|^{\gamma} + \kappa^{n + 1} \left(\frac{1}{|B_r|}\int_{B_r} |f|^{\gamma} + \delta^{1/q'} \left(\frac{1}{|B_r|}\int_{B_r} \|D^2u\|^{\gamma q}\right)^{1/q}\right)`,
  up to constants, for Hölder conjugate exponents $`q, q'`.
* *Sharp function and absorption.* These bounds on all balls give the estimate: the Fefferman–Stein
  inequality and the maximal inequality bound $`\int \|D^2u\|^p` by
  $`(c_1 \kappa^{-p} + c_3 \delta^{p/(\gamma q')}) \int \|D^2u\|^p + c_2 \int |f|^p`. Choosing first
  $`\kappa` large and then $`\delta` small, the first term is absorbed, since $`\int \|D^2u\|^p` is
  finite.

The argument is the same as for the divergence-form estimate in
{module -checked}`TauCeti.Analysis.PDE.Regularity.SmallMeanOscillation`, with the Hessian in place
of the gradient and a Dirichlet problem on balls in place of the energy comparison, which only works
in $`L^2`.

## Main declarations

* {forward}`TauCeti.PDE.exists_eLpNorm_iteratedGradient_le_of_sum_mul_inner_eq_of_setAverage_le`:
  the $`W^{2,p}` estimate for coefficients of small mean oscillation, $`1 < p < \infty`.
* {forward}`TauCeti.PDE.exists_eLpNorm_iteratedGradient_le_of_sum_mul_inner_eq_of_setAverage_le_of_le_mul`:
  the same estimate normalized by the ellipticity constant,
  $`\|D^2u\|_{L^p} \le C \|f\|_{L^p} / \lambda`, with $`C` and $`\delta` depending on $`\lambda` and
  $`\Lambda` only through a bound for $`\Lambda / \lambda`, and the mean deviation measured relative
  to $`\lambda`. Dividing $`a` and $`f` by $`\lambda` changes no solution, so it is the estimate at
  the ellipticity constants $`1` and $`\Lambda / \lambda`.

## References

* N. V. Krylov, _Parabolic and elliptic equations with VMO coefficients_, Comm. Partial
  Differential Equations *32* (2007), 453–475, Theorem 2.6 (the $`W^{2,p}` estimate for
  non-divergence-form equations with coefficients of vanishing mean oscillation).
* N. V. Krylov, _Lectures on Elliptic and Parabolic Equations in Sobolev Spaces_, Graduate
  Studies in Mathematics *96*, AMS, 2008 (the sharp function method).
* H. Dong, D. Kim, *On the $`L_p`-solvability of higher order parabolic and elliptic systems with
  BMO coefficients*, Arch. Ration. Mech. Anal. *199* (2011), 889–941 (mean oscillation estimates
  of the frozen problem in $`L^{\gamma}`, $`\gamma > 1`, by splitting on balls).
* C. Fefferman, E. M. Stein, _$`H^p` spaces of several variables_, Acta Math. *129* (1972),
  137–193.
-/

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal InnerProductSpace Topology

namespace TauCeti

namespace PDE

variable {n : ℕ}

/-- *The $`W^{2,p}` estimate for coefficients of small mean oscillation.* Let $`1 < p < \infty`,
$`1 < s` and $`0 < \lambda \le \Lambda`. There are constants $`C` and $`\delta > 0`, depending only
on {lean}`n`, {lean}`p`, {lean}`s`, $`\lambda` and $`\Lambda`, with the following property. Let $`a`
be a measurable coefficient matrix on $`\mathbb{R}^{n+1}` bounded by $`\Lambda`, such that on every
ball $`B` some constant matrix $`A`, uniformly elliptic with constants $`\lambda, \Lambda`, has mean
deviation $`\frac{1}{|B|}\int_B \|a - A\| \le \delta` from $`a`; both norms are operator norms of
the attached bilinear forms. Let $`u \in W^{2,s}(\mathbb{R}^{n+1})` solve
$`\sum_{i,j} a_{ij} \partial_i \partial_j u = f` almost everywhere, with $`f \in L^p`, and let the
weak Hessian $`D^2u` lie in $`L^p`. Then

$`\|D^2u\|_{L^p} \le C \|f\|_{L^p}`.

Neither continuity nor symmetry of $`a` is assumed. For $`u \in W^{2,p}(\mathbb{R}^{n+1})` take
$`s = p`. -/
theorem exists_eLpNorm_iteratedGradient_le_of_sum_mul_inner_eq_of_setAverage_le {p s : ℝ≥0∞}
    [Fact (1 ≤ s)] (hp : 1 < p) (hp_top : p ≠ ∞) (hs : 1 < s) (lam Lam : ℝ) :
    ∃ C : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧
      ∀ {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ},
        AEStronglyMeasurable a volume → (∀ x, ‖matrixBilinearForm (a x)‖ ≤ Lam) →
        (∀ (c : EuclideanSpace ℝ (Fin (n + 1))) (r : ℝ), 0 < r →
          ∃ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
            UniformlyEllipticOn (ball c r) (fun _ => A) lam Lam ∧
              ⨍ x in ball c r, ‖matrixBilinearForm (a x) - matrixBilinearForm A‖ ≤ δ) →
        ∀ (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ⊤ s 2)
          (f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ),
          (∀ᵐ x, ∑ i, ∑ j, a x i j *
            ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ =
              f x) →
          MemLp (Wkp.iteratedGradient 1 u : EuclideanSpace ℝ (Fin (n + 1)) →
            EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) p volume →
          MemLp f p volume →
          eLpNorm (Wkp.iteratedGradient 1 u : EuclideanSpace ℝ (Fin (n + 1)) →
            EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) p volume ≤
            C * eLpNorm f p volume := by
  -- Without `0 < λ` no matrix is uniformly elliptic, and the hypothesis on `a` cannot hold.
  rcases le_or_gt lam 0 with hlam | hlam
  · refine ⟨0, 1, one_pos, fun {a} _ _ hosc => ?_⟩
    obtain ⟨A, hA, -⟩ := hosc 0 1 one_pos
    exact absurd hA.pos (not_lt.2 hlam)
  -- An exponent `1 < γ` with `γ < p` and `γ ≤ s`, for the mean oscillation in `L^γ`.
  obtain ⟨γ, -, h1γ, hγps⟩ := ENNReal.lt_iff_exists_real_btwn.1 (lt_min hp hs)
  have hγ : 1 < γ := ENNReal.one_lt_ofReal.1 h1γ
  have hγp : ENNReal.ofReal γ < p := hγps.trans_le (min_le_left _ _)
  have hγs : ENNReal.ofReal γ ≤ s := hγps.le.trans (min_le_right _ _)
  -- The mean oscillation estimate on one ball for constant coefficients.
  obtain ⟨C₁, hC₁, hone⟩ :=
    exists_setAverage_ball_norm_iteratedGradient_sub_setAverage_rpow_le_add (n := n) (Lam := Lam)
      hlam hγ
  -- Krylov's sharp function method with mean oscillation in `L^γ`.
  obtain ⟨C, δ, hδ, h⟩ := exists_eLpNorm_le_of_forall_setAverage_norm_sub_rpow_le (n := n)
    (E := EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) (F := ℝ)
    hγ.le hγp hp_top C₁ (C₁ * 2 ^ (γ - 1)) (C₁ * 2 ^ (γ - 1) * (n + 1) ^ γ) (2 * Lam)
  refine ⟨C, δ, hδ, fun {a} ha hbd hosc u f hu hgp hfp =>
    h hgp hfp fun q q' hq hqp c ρ κ hρ hκ => ?_⟩
  have hκρ : 0 < κ * ρ := mul_pos (zero_lt_one.trans_le hκ) hρ
  have hγp' : ENNReal.ofReal γ ≤ p :=
    (ENNReal.ofReal_le_ofReal (le_mul_of_one_le_right (zero_lt_one.trans hγ).le hq.lt.le)).trans
      hqp
  -- Freeze the coefficients on `B_{κρ}` at `A`, with `‖a - A‖ ≤ 2Λ` there.
  obtain ⟨A, hA, hδA⟩ := hosc c (κ * ρ) hκρ
  have hLam : 0 ≤ Lam := (norm_nonneg (matrixBilinearForm (a c))).trans (hbd c)
  have : IsFiniteMeasure (volume.restrict (ball c (κ * ρ))) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have hF := setAverage_norm_contraction_rpow_le measurableSet_ball measure_ball_lt_top.ne
    ha.restrict (K := 2 * Lam)
    (fun x _ => hA.norm_matrixBilinearForm_sub_le_two_mul (mem_ball_self hκρ) (hbd x))
    (ae_restrict_of_ae hu) hγ.le hq ((hgp.restrict _).mono_exponent hqp)
    ((hfp.restrict _).mono_exponent hγp') (by positivity) hδA
  have hone' := hone u 0 hγs hρ hκ (subset_univ _) hA
  simp only [sub_zero] at hone'
  refine hone'.trans ?_
  calc _ ≤ C₁ / κ ^ γ * (⨍ y in ball c (κ * ρ), ‖Wkp.iteratedGradient 1 u y‖ ^ γ) +
        C₁ * κ ^ (n + 1) * (2 ^ (γ - 1) * ((⨍ x in ball c (κ * ρ), ‖f x‖ ^ γ) + (n + 1) ^ γ *
          (((2 * Lam) ^ (γ * q' - 1) * δ) ^ q'⁻¹ *
            (⨍ x in ball c (κ * ρ), ‖Wkp.iteratedGradient 1 u x‖ ^ (γ * q)) ^ q⁻¹))) := by
        gcongr
    _ = _ := by ring

/-- *The $`W^{2,p}` estimate for coefficients of small mean oscillation, normalized by the
ellipticity constant.* Let $`1 < p < \infty`, $`1 < s` and fix {lean}`ratio`. There are constants
$`C` and $`\delta > 0`, depending only on {lean}`n`, {lean}`p`, {lean}`s` and {lean}`ratio`, with
the following property. Let $`a` be a measurable coefficient matrix on $`\mathbb{R}^{n+1}` bounded
by $`\Lambda`, with $`\Lambda \le \operatorname{ratio} \cdot \lambda`, such that on every ball $`B`
some constant matrix $`A`, uniformly elliptic with constants $`\lambda, \Lambda`, has mean deviation
$`\frac{1}{|B|}\int_B \|a - A\| \le \delta \lambda` from $`a`. Let
$`u \in W^{2,s}(\mathbb{R}^{n+1})` solve $`\sum_{i,j} a_{ij} \partial_i \partial_j u = f` almost
everywhere, with the weak Hessian $`D^2u` in $`L^p` (so $`f \in L^p`, as $`a` is bounded). Then

$`\|D^2u\|_{L^p} \le C \|f\|_{L^p} / \lambda`.

Compare {name}`TauCeti.PDE.exists_eLpNorm_iteratedGradient_le_of_sum_mul_inner_eq_of_setAverage_le`,
whose constant and threshold depend on $`\lambda` and $`\Lambda` separately. -/
theorem exists_eLpNorm_iteratedGradient_le_of_sum_mul_inner_eq_of_setAverage_le_of_le_mul
    {p s : ℝ≥0∞} [Fact (1 ≤ s)] (hp : 1 < p) (hp_top : p ≠ ∞) (hs : 1 < s) (ratio : ℝ) :
    ∃ C : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧
      ∀ {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
        {lam Lam : ℝ},
        AEStronglyMeasurable a volume → (∀ x, ‖matrixBilinearForm (a x)‖ ≤ Lam) →
        Lam ≤ ratio * lam →
        (∀ (c : EuclideanSpace ℝ (Fin (n + 1))) (r : ℝ), 0 < r →
          ∃ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
            UniformlyEllipticOn (ball c r) (fun _ => A) lam Lam ∧
              ⨍ x in ball c r, ‖matrixBilinearForm (a x) - matrixBilinearForm A‖ ≤ δ * lam) →
        ∀ (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ⊤ s 2)
          (f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ),
          (∀ᵐ x, ∑ i, ∑ j, a x i j *
            ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ =
              f x) →
          MemLp (Wkp.iteratedGradient 1 u : EuclideanSpace ℝ (Fin (n + 1)) →
            EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) p volume →
          eLpNorm (Wkp.iteratedGradient 1 u : EuclideanSpace ℝ (Fin (n + 1)) →
            EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) p volume ≤
            C * (ENNReal.ofReal lam⁻¹ * eLpNorm f p volume) := by
  obtain ⟨C, δ, hδ, h⟩ :=
    exists_eLpNorm_iteratedGradient_le_of_sum_mul_inner_eq_of_setAverage_le (n := n) hp hp_top hs
      1 ratio
  refine ⟨C, δ, hδ, fun {a lam Lam} ham hbd hratio hosc u f hu hgp => ?_⟩
  obtain ⟨A, hA, -⟩ := hosc 0 1 one_pos
  have hlam := hA.pos
  -- `f ∈ Lᵖ`, since `|∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu| ≤ (n + 1) Λ ‖D²u‖`.
  have hfp : MemLp f p volume :=
    (hgp.of_le_mul (ham.matrix_contraction hgp.aestronglyMeasurable) (.of_forall fun x => by
      rw [Real.norm_eq_abs]
      exact (Matrix.abs_contraction_le_mul_norm_matrixBilinearForm_mul_norm _ _).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hbd x) (Nat.cast_nonneg _))
          (norm_nonneg _)))).ae_eq
      (by filter_upwards [hu] with x hx; rw [Matrix.contraction_apply, hx])
  -- The estimate at the constants `1, ratio`, applied to `λ⁻¹ a` and `λ⁻¹ f`.
  have key := h (ham.const_smul lam⁻¹) (norm_matrixBilinearForm_inv_smul_le hlam hratio hbd)
    (fun c r hr => (hosc c r hr).imp' (lam⁻¹ • ·) fun _ =>
      uniformlyEllipticOn_inv_smul_and_setAverage_le_of_le_mul hratio)
    u (lam⁻¹ • f) (hu.mono fun x hx => by
      simp only [Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, hx])
    hgp (hfp.const_smul lam⁻¹)
  rwa [eLpNorm_const_smul, Real.eNorm_of_nonneg (inv_nonneg.2 hlam.le)] at key

end PDE

end TauCeti
