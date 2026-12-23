/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Regularity.Hessian.SmallMeanOscillation
public import TauCeti.MeasureTheory.Function.BoundedMeanOscillation
import TauCeti.MeasureTheory.Function.BoundedMeanOscillation.Cutoff
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Matrix.Contraction.LpNorm
import TauCeti.Analysis.Matrix.EuclideanLin.Measurable
import TauCeti.Analysis.PDE.Ellipticity.Integral
import TauCeti.Analysis.SpecificLimits.Absorption
import TauCeti.Analysis.Sobolev.Wkp.Interpolation
import TauCeti.Analysis.PDE.Regularity.Hessian.Interior
import TauCeti.Analysis.Sobolev.Wkp.Leibniz
import TauCeti.Analysis.Sobolev.Wkp.Extension
import TauCeti.MeasureTheory.Function.EssSup.Basic
import TauCeti.MeasureTheory.Function.LpSeminorm.LpNorm
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.LpSeminorm.AddMeasure
import TauCeti.MeasureTheory.Function.LpSeminorm.Ball
import scripts.DocRoles

set_option doc.verso true

/-!
# Interior and whole-space $`W^{2,p}` estimates for coefficients of vanishing mean oscillation

Let $`a` be a coefficient matrix on $`\mathbb{R}^{n+1}`, neither symmetric nor continuous in
general, and let $`u \in W^{2,p}(\Omega)` be a strong solution of the non-divergence-form equation

$`\sum_{ij} a_{ij} \partial_i \partial_j u = f` almost everywhere on a ball
$`B_R = B(x_0, R) \subseteq \Omega`.

Suppose that $`a` is uniformly elliptic with constants $`0 < \lambda \le \Lambda` on $`B(x_0, 2R)`
and that its VMO modulus at the scale $`16R` is at most $`\delta`: on every ball of radius at most
$`16R`, $`a` deviates in mean from its average by at most $`\delta`, in the operator norm of
$`a(x)` acting on Euclidean space ({name}`Matrix.toEuclideanCLM`; this is also the norm of the
attached bilinear form,
{name}`TauCeti.PDE.norm_matrixBilinearForm_eq_norm_toEuclideanCLM`). This file proves the interior
estimate

$`(R - r)^2 \|D^2 u\|_{L^p(B_r)} \le C (R^2 \|f\|_{L^p(B_R)} + \|u\|_{L^p(B_R)})`,
$`1 < p < \infty`, $`r < R`,

with $`C` and the threshold $`\delta` depending only on $`n`, $`p`, $`\lambda` and $`\Lambda`
({forward}`TauCeti.PDE.exists_mul_lpNorm_iteratedGradient_ball_le_of_vmoModulus_le`). For
coefficients of vanishing mean oscillation the threshold is reached below some radius $`r_0`, and
on every ball of radius $`R \le r_0`
$`\|D^2 u\|_{L^p(B_{R/2})} \le C (\|f\|_{L^p(B_R)} + R^{-2} \|u\|_{L^p(B_R)})`
({forward}`TauCeti.PDE.exists_lpNorm_iteratedGradient_ball_le_of_memVMO`).

The interior estimate allows bounded lower-order terms: if $`\|b\| \le \beta` and $`|c| \le \gamma`
on $`B_R` and $`\sum_{ij} a_{ij} \partial_i \partial_j u + \langle b, \nabla u \rangle + c u = f`
there, then

$`(R - r)^2 \|D^2 u\|_{L^p(B_r)} \le C (R^2 \|f\|_{L^p(B_R)} + (1 + \beta R + \gamma R^2)^2 \|u\|_{L^p(B_R)})`

with the same dependence of $`C` and $`\delta`, by
{forward}`TauCeti.PDE.exists_mul_lpNorm_iteratedGradient_ball_le_of_sum_mul_inner_add_inner_add_mul_eq_of_vmoModulus_le`.
The lower-order coefficients enter only through the dimensionless $`\beta R` and $`\gamma R^2`, so
the estimate is invariant under the rescaling $`u \mapsto u(x_0 + R\,\cdot)`; the estimate for the
principal part is its case $`b = 0`, $`c = 0`.

Averaging the $`p`-th powers of the interior estimates over all centres turns them into the
estimate on the whole space ({name}`TauCeti.lpNorm_le_of_ae_lpNorm_restrict_ball_le_add`): for
$`a` uniformly elliptic on $`\mathbb{R}^{n+1}` and every radius $`r_0 > 0` with
$`\eta_a(16 r_0) \le \delta`, every $`u \in W^{2,p}(\mathbb{R}^{n+1})` satisfies

$`\|D^2 u\|_{L^p} \le C (\|\sum_{ij} a_{ij} \partial_i \partial_j u\|_{L^p} + r_0^{-2} \|u\|_{L^p})`

with $`C` and $`\delta` depending only on $`n`, $`p`, $`\lambda` and $`\Lambda`
({forward}`TauCeti.PDE.exists_norm_iteratedGradient_le_of_sum_mul_inner_eq_of_vmoModulus_le`). So
the estimate depends on the coefficients only through $`\lambda`, $`\Lambda` and their VMO
modulus; a field of vanishing mean oscillation admits such a radius
({forward}`TauCeti.PDE.exists_norm_iteratedGradient_le_of_sum_mul_inner_eq_of_memVMO`). Bounded
lower-order terms $`\langle b, \nabla u \rangle + c u` are then absorbed by the interpolation
inequality for the gradient with step proportional to $`r_0`, so that the constant depends on
$`b` and $`c` only through the dimensionless bounds $`r_0 \|b\|_\infty` and
$`r_0^2 \|c\|_\infty`
({forward}`TauCeti.PDE.exists_norm_iteratedGradient_le_of_sum_mul_inner_add_inner_add_mul_eq_of_vmoModulus_le`;
for coefficients of vanishing mean oscillation,
{forward}`TauCeti.PDE.exists_norm_iteratedGradient_le_of_sum_mul_inner_add_inner_add_mul_eq_of_memVMO`).
These give the Hessian part of the a priori estimate in Krylov's whole-space theorem. Its
zero-order shift $`\lambda u`, $`\lambda \ge \lambda_0`, which removes $`\|u\|_{L^p}` from the
right side, is proved in
{module -checked}`TauCeti.Analysis.PDE.Regularity.Hessian.ZeroOrderShift`
({name (scope := "TauCeti.Analysis.PDE.Regularity.Hessian.ZeroOrderShift")}`TauCeti.PDE.exists_mul_norm_add_sqrt_mul_norm_add_norm_le_of_sum_mul_inner_sub_mul_eq_of_memVMO`).

## The argument

* _Extension of the coefficients._ The VMO modulus controls the mean oscillation of $`a` on small
  balls only, while the whole-space estimate
  {name}`TauCeti.PDE.exists_eLpNorm_iteratedGradient_le_of_sum_mul_inner_eq_of_setAverage_le`
  needs small mean oscillation at every scale. The field $`\psi a + (1 - \psi) a_{B(x_0, 2R)}`,
  for the ramp $`\psi` from $`1` on $`B(x_0, R)` to $`0` off $`B(x_0, 2R)`, agrees with $`a` on
  $`B_R`, is uniformly elliptic everywhere, since the uniformly elliptic operators form a closed
  convex set, and has BMO seminorm at most $`(2 + 20 \cdot 8^{n+1}) \delta`
  ({name}`MeasureTheory.LocallyIntegrable.exists_forall_mem_and_bmoSeminorm_le_and_eqOn`). On
  every ball it is therefore close in mean to its average, which is uniformly elliptic
  ({forward}`TauCeti.PDE.exists_eqOn_ball_and_forall_setAverage_matrixBilinearForm_sub_le`).
* _Localization._ For a cutoff $`\zeta` between $`B_s` and $`B_t`, $`t \le R`, the product
  $`\zeta u` lies in $`W^{2,p}_0(B_t)`, and its Hessian is $`\zeta D^2 u + T` with the Leibniz
  remainder $`T = \nabla\zeta \otimes \nabla u + \nabla u \otimes \nabla\zeta + u D^2\zeta`. Its
  extension by zero lies in $`W^{2,p}(\mathbb{R}^{n+1})` and is a whole-space solution with the
  extended coefficients and right side $`\zeta f + \sum_{ij} a_{ij} T_{ij}`, so the whole-space
  estimate for coefficients of small mean oscillation, which holds for every $`1 < p < \infty`,
  bounds $`D^2 u` on $`B_s` by $`f` and $`\nabla u` on $`B_t` and by $`u` on $`B_R`.
* _Absorption._ As for the estimate with coefficients of small oscillation
  ({name}`TauCeti.PDE.exists_mul_lpNorm_iteratedGradient_ball_le_of_sum_mul_inner_add_inner_add_mul_eq`),
  the lower-order terms are moved to the right side
  ({name}`TauCeti.PDE.ae_sum_mul_inner_eq_sub_and_memLp_and_lpNorm_le_of_sum_mul_inner_add_inner_add_mul_eq`),
  where $`\|b\|_{L^\infty} \|\nabla u\|_{L^p(B_t)}` and $`\|c\|_{L^\infty} \|u\|_{L^p(B_R)}` join
  the terms in $`\nabla u` and $`u` with coefficients of size $`\beta R` and $`\gamma R^2`
  ({name}`TauCeti.le_add_mul_of_le_add_of_le_add_mul_add_mul`), and the interpolation inequality
  between concentric balls ({name}`TauCeti.Wkp.exists_lpNorm_gradient_ball_le`) and the weighted
  seminorms of {name}`TauCeti.sq_mul_le_of_forall_le` remove the gradient term.

## References

* N. V. Krylov, _Parabolic and elliptic equations with VMO coefficients_, Comm. Partial
  Differential Equations *32* (2007), 453–475, Theorem 2.6 (the whole-space $`W^{2,p}` estimate
  for coefficients of vanishing mean oscillation; the interior estimate follows by a cutoff).
* F. Chiarenza, M. Frasca, P. Longo, _Interior $`W^{2,p}` estimates for non divergence elliptic
  equations with discontinuous coefficients_, Ricerche Mat. *40* (1991), 149–168.
* D. Gilbarg, N. S. Trudinger, _Elliptic Partial Differential Equations of Second Order_,
  Theorem 9.11 and its proof (the weighted interior seminorms).
-/

public section

noncomputable section

namespace TauCeti

namespace PDE

open MeasureTheory TopologicalSpace Metric Module Set
open scoped ENNReal NNReal InnerProductSpace Gradient ContDiff Matrix

section Coefficient

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- *Extension of a coefficient field from a ball.* Let {lean}`a` be uniformly elliptic with the
constants $`\lambda, \Lambda` on $`B(x_0, 2 R)`, with VMO modulus $`\eta(16 R) \le \delta` as a
function with values in the operators on $`\mathbb{R}^n`. Then {lean}`a` agrees on $`B(x_0, R)` with
a measurable coefficient field $`a'`, uniformly elliptic with the constants $`\lambda, \Lambda`
everywhere, whose mean deviation from some constant matrix, uniformly elliptic with the same
constants, is at most $`(2 + 20 \cdot 8^n) \delta` on every ball, of any radius, in the operator
norm of the attached bilinear forms. -/
theorem exists_eqOn_ball_and_forall_setAverage_matrixBilinearForm_sub_le {lam Lam δ R : ℝ}
    (hδ : 0 ≤ δ) (hR : 0 < R) {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {x₀ : EuclideanSpace ℝ ι}
    (hloc : LocallyIntegrable (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume)
    (hell : UniformlyEllipticOn (ball x₀ (2 * R)) a lam Lam)
    (hη : vmoModulus (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume (16 * R) ≤
      ENNReal.ofReal δ) :
    ∃ a' : EuclideanSpace ℝ ι → Matrix ι ι ℝ, AEStronglyMeasurable a' volume ∧
      UniformlyEllipticOn univ a' lam Lam ∧ EqOn a' a (ball x₀ R) ∧
      ∀ (c : EuclideanSpace ℝ ι) (r : ℝ), 0 < r → ∃ A : Matrix ι ι ℝ,
        UniformlyEllipticOn (ball c r) (fun _ => A) lam Lam ∧
          ⨍ x in ball c r, ‖matrixBilinearForm (a' x) - matrixBilinearForm A‖ ≤
            (2 + 20 * 8 ^ finrank ℝ (EuclideanSpace ℝ ι)) * δ := by
  obtain ⟨β, hβloc, hβK, hbmo, hβb⟩ :=
    hloc.exists_forall_mem_and_bmoSeminorm_le_and_eqOn (E := EuclideanSpace ℝ ι)
      (F := EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) (μ := volume)
      (S := ellipticCLMSet lam Lam) (convex_ellipticCLMSet lam Lam)
      (isClosed_ellipticCLMSet lam Lam) hR fun x hx =>
        (toEuclideanCLM_mem_ellipticCLMSet_iff _).2 ((uniformlyEllipticOn_iff.1 hell).2.2 hx)
  set a' : EuclideanSpace ℝ ι → Matrix ι ι ℝ := fun x => (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (β x)
  have he (x : EuclideanSpace ℝ ι) : Matrix.toEuclideanCLM (𝕜 := ℝ) (a' x) = β x :=
    StarAlgEquiv.apply_symm_apply _ _
  have ha' : AEStronglyMeasurable a' volume :=
    Matrix.aestronglyMeasurable_toEuclideanCLM_iff.1
      (hβloc.aestronglyMeasurable.congr (ae_of_all _ fun x => (he x).symm))
  have hell' : UniformlyEllipticOn univ a' lam Lam :=
    uniformlyEllipticOn_of_forall_toEuclideanCLM_mem hell.pos hell.le fun x _ => by
      rw [he]
      exact hβK x
  refine ⟨a', ha', hell', fun x hx => ?_, fun c r hr => ?_⟩
  · simp only [a', hβb hx, StarAlgEquiv.symm_apply_apply]
  -- On a ball, freeze at the average of `β`, whose mean oscillation is at most its BMO seminorm.
  have hD : (2 + 20 * 8 ^ finrank ℝ (EuclideanSpace ℝ ι) : ℝ≥0∞) * ENNReal.ofReal δ =
      ENNReal.ofReal ((2 + 20 * 8 ^ finrank ℝ (EuclideanSpace ℝ ι)) * δ) := by
    rw [ENNReal.ofReal_mul (by positivity)]
    norm_cast
  refine (hell'.mono_set (subset_univ _)).exists_uniformlyEllipticOn_const_and_setAverage_le
    measurableSet_ball ha'.restrict (measure_ball_pos volume c hr).ne' measure_ball_lt_top.ne
    (by positivity) ?_
  simpa only [he, hD] using
    (setLAverage_enorm_sub_setAverage_le_bmoSeminorm β volume c r).trans
    (hbmo.trans (mul_le_mul_of_nonneg_left hη zero_le))

end Coefficient

section Estimate

variable {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- *The small mean oscillation estimate for functions vanishing on the boundary.* The whole-space
estimate {name}`exists_eLpNorm_iteratedGradient_le_of_sum_mul_inner_eq_of_setAverage_le`, applied to
the extension by zero of $`w \in W^{2,p}_0(U)`, bounds $`\|D^2w\|_{L^p(U)}` by the $`L^p(U)` norm of
$`\sum_{ij} a_{ij} \partial_i \partial_j w`. -/
private theorem exists_lpNorm_iteratedGradient_le_of_mem_wkp0Submodule (hp : 1 < p)
    (hp_top : p ≠ ⊤) (lam Lam : ℝ) :
    ∃ C : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧
      ∀ {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ},
        AEStronglyMeasurable a volume → UniformlyEllipticOn univ a lam Lam →
        (∀ (c : EuclideanSpace ℝ (Fin (n + 1))) (r : ℝ), 0 < r →
          ∃ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
            UniformlyEllipticOn (ball c r) (fun _ => A) lam Lam ∧
              ⨍ x in ball c r, ‖matrixBilinearForm (a x) - matrixBilinearForm A‖ ≤ δ) →
      ∀ {U : Opens (EuclideanSpace ℝ (Fin (n + 1)))},
      ∀ w ∈ wkp0Submodule (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) U p 2,
      ∀ {F : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}, MemLp F p (volume.restrict U) →
        (∀ᵐ x ∂volume.restrict U,
          Matrix.contraction (a x) (Wkp.iteratedGradient 1 w x) = F x) →
        lpNorm (Wkp.iteratedGradient 1 w) p (volume.restrict U) ≤
          C * lpNorm F p (volume.restrict U) := by
  obtain ⟨C, δ, hδ, hCZ⟩ :=
    exists_eLpNorm_iteratedGradient_le_of_sum_mul_inner_eq_of_setAverage_le (n := n) (s := p) hp
      hp_top hp lam Lam
  refine ⟨C, δ, hδ, fun {a} ha haΛ hosc {U} w hw0 {F} hF heq => ?_⟩
  have hUm : MeasurableSet (U : Set (EuclideanSpace ℝ (Fin (n + 1)))) := U.isOpen.measurableSet
  set W : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ⊤ p 2 :=
    (Wkp0.extendByZeroₗᵢ (le_top : U ≤ ⊤) 2 ⟨w, hw0⟩).val
  have hW : ∀ᵐ x, Wkp.iteratedGradient 1 W x =
      (U : Set _).indicator (Wkp.iteratedGradient 1 w : EuclideanSpace ℝ (Fin (n + 1)) →
        EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) x := by
    simpa only [Filter.EventuallyEq, Opens.coe_top, Measure.restrict_univ] using
      Wkp0.iteratedGradient_extendByZeroₗᵢ_ae_eq_indicator le_top 1 ⟨w, hw0⟩
  have hWeq : ∀ᵐ x, ∑ i, ∑ j, a x i j *
      ⟪Wkp.iteratedGradient 1 W x (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ =
        (U : Set _).indicator F x := by
    filter_upwards [ae_contraction_iteratedGradient_extendByZeroₗᵢ_eq_indicator (w := ⟨w, hw0⟩)
      heq] with x hx
    rw [← hx, Matrix.contraction_apply]
  have hkey := hCZ ha (fun x => haΛ.opNorm_matrixBilinearForm_le (mem_univ x)) hosc W _ hWeq
    (Lp.memLp_of_restrict_coe_opens_top _)
    ((memLp_indicator_iff_restrict hUm.nullMeasurableSet).2 hF)
  have e1 : eLpNorm (Wkp.iteratedGradient 1 W : EuclideanSpace ℝ (Fin (n + 1)) →
      EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) p volume =
      eLpNorm (Wkp.iteratedGradient 1 w : EuclideanSpace ℝ (Fin (n + 1)) →
        EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) p
        (volume.restrict U) := by
    rw [eLpNorm_congr_ae hW]
    exact eLpNorm_indicator_eq_eLpNorm_restrict
      (ε := EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
      hUm.nullMeasurableSet
  rw [e1, eLpNorm_indicator_eq_eLpNorm_restrict (f := F) hUm.nullMeasurableSet] at hkey
  rw [← toReal_eLpNorm, ← toReal_eLpNorm, ← ENNReal.coe_toReal, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hF.eLpNorm_ne_top) hkey

/-- *The localized estimate for coefficients of small mean oscillation.* For $`1 < p < \infty`, a
coefficient field $`a` of small mean oscillation at every scale, an open set $`U \subseteq \Omega`
of finite measure, a smooth cutoff $`\zeta` with compact support in $`U` and
$`\|\nabla\zeta\| \le M_1`, $`\|D^2\zeta\| \le M_2`, every $`u \in W^{2,p}(\Omega)` with
$`\sum_{ij} a_{ij} \partial_i \partial_j u = f` on $`U` satisfies
$`\|\zeta D^2u\| \le C \|\zeta f\| + (C (n + 1)^2 \Lambda + 1) (2 M_1 \|\nabla u\| + M_2 \|u\|)` in
$`L^p(U)`. -/
private theorem exists_lpNorm_smul_iteratedGradient_le (hp : 1 < p) (hp_top : p ≠ ⊤)
    (lam Lam : ℝ) :
    ∃ C : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧
      ∀ {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ},
        AEStronglyMeasurable a volume → UniformlyEllipticOn univ a lam Lam →
        (∀ (c : EuclideanSpace ℝ (Fin (n + 1))) (r : ℝ), 0 < r →
          ∃ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
            UniformlyEllipticOn (ball c r) (fun _ => A) lam Lam ∧
              ⨍ x in ball c r, ‖matrixBilinearForm (a x) - matrixBilinearForm A‖ ≤ δ) →
      ∀ {Omega U : Opens (EuclideanSpace ℝ (Fin (n + 1)))}, U ≤ Omega →
        volume (U : Set (EuclideanSpace ℝ (Fin (n + 1)))) ≠ ⊤ →
      ∀ {ζ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {M₁ M₂ : ℝ}, ContDiff ℝ ∞ ζ →
        HasCompactSupport ζ → tsupport ζ ⊆ U → (∀ x, ‖∇ ζ x‖ ≤ M₁) →
        (∀ x, ‖fderiv ℝ (∇ ζ) x‖ ≤ M₂) →
      ∀ (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) Omega p 2)
        {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}, MemLp f p (volume.restrict U) →
        (∀ᵐ x ∂volume.restrict U,
          Matrix.contraction (a x) (Wkp.iteratedGradient 1 u x) = f x) →
        lpNorm (fun x => ζ x • Wkp.iteratedGradient 1 u x) p (volume.restrict U) ≤
          C * lpNorm (fun x => ζ x * f x) p (volume.restrict U) +
            (C * ((n + 1 : ℕ) : ℝ) ^ 2 * Lam + 1) *
              (2 * M₁ * lpNorm (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)) p
                (volume.restrict U) + M₂ * lpNorm (Wkp.value 2 u) p (volume.restrict U)) := by
  obtain ⟨C, δ, hδ, hW0⟩ := exists_lpNorm_iteratedGradient_le_of_mem_wkp0Submodule (n := n) hp
    hp_top lam Lam
  refine ⟨C, δ, hδ, fun {a} ha haΛ hosc {Omega U} hU hUfin {ζ M₁ M₂} hζ hcpt hζU hM₁ hM₂ u f hf
    heq => ?_⟩
  obtain ⟨w, hw0, hDw⟩ := Wkp.exists_mem_wkp0Submodule_iteratedGradient_ae_eq (q := p) le_rfl
    hp_top hU hUfin hζ hcpt hζU u
  set T := fun x => leibnizRemainder ζ (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) x)
    (Wkp.value 2 u x) x
  have hζ_top := hζ.continuous.memLp_top_of_hasCompactSupport hcpt
    (volume.restrict (U : Set (EuclideanSpace ℝ (Fin (n + 1)))))
  have hζH : MemLp (fun x => ζ x • Wkp.iteratedGradient 1 u x) p (volume.restrict U) :=
    hζ_top.smul ((Lp.memLp _).mono_measure (Measure.restrict_mono hU le_rfl))
  have hTm : AEStronglyMeasurable T (volume.restrict U) := by
    refine ((Lp.aestronglyMeasurable (Wkp.iteratedGradient 1 w)).sub
      hζH.aestronglyMeasurable).congr ?_
    filter_upwards [hDw] with x hx
    simp only [Pi.sub_apply, hx, add_sub_cancel_left, T]
  obtain ⟨hTU, hTle⟩ := Wkp.memLp_leibnizRemainder_and_lpNorm_le hU hM₁ hM₂ u hTm
  obtain ⟨hE, hEle⟩ := Matrix.memLp_contraction_and_lpNorm_le ha.restrict
    (ae_of_all _ fun x i j => haΛ.abs_apply_le (mem_univ x) i j) hTU
  have hζf : MemLp (fun x => ζ x * f x) p (volume.restrict U) := hζ_top.smul hf
  -- The equation `∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼ(ζ u) = ζ f + ∑ᵢⱼ aᵢⱼ Tᵢⱼ` and the estimate for `ζ u`.
  have hkey := hW0 ha haΛ hosc w hw0 (hζf.add hE) (by
      filter_upwards [hDw, heq] with x h1 h2
      rw [h1, map_add, map_smul, h2, smul_eq_mul, Pi.add_apply])
  have hsub : lpNorm (fun x => ζ x • Wkp.iteratedGradient 1 u x) p (volume.restrict U) =
      lpNorm (fun x => Wkp.iteratedGradient 1 w x - T x) p (volume.restrict U) :=
    lpNorm_congr_ae (hDw.mono fun x h => by dsimp only; rw [h, add_sub_cancel_right])
  rw [hsub]
  have h1 := lpNorm_sub_le (g := T) (Lp.memLp (Wkp.iteratedGradient 1 w)) Fact.out
  have h2 := lpNorm_add_le (g := fun x => Matrix.contraction (a x) (T x)) hζf Fact.out
  have hC : (0 : ℝ) ≤ C := C.val_nonneg
  calc _ ≤ _ := h1
    _ ≤ C * (lpNorm (fun x => ζ x * f x) p (volume.restrict U) +
          ((n + 1 : ℕ) : ℝ) ^ 2 * Lam * lpNorm T p (volume.restrict U)) +
          lpNorm T p (volume.restrict U) := by
        gcongr
        exact hkey.trans (mul_le_mul_of_nonneg_left (h2.trans (by gcongr)) hC)
    _ = C * lpNorm (fun x => ζ x * f x) p (volume.restrict U) +
          (C * ((n + 1 : ℕ) : ℝ) ^ 2 * Lam + 1) * lpNorm T p (volume.restrict U) := by ring
    _ ≤ _ := by
        have hΛ : 0 ≤ Lam := haΛ.upper_nonneg
        gcongr

/-- *The localized estimate between concentric balls.* For $`0 < s < t \le R`, the localized
estimate {name}`exists_lpNorm_smul_iteratedGradient_le`, for the coefficients extended from $`B_R`
by {name}`exists_eqOn_ball_and_forall_setAverage_matrixBilinearForm_sub_le` and a cutoff between
$`B_s` and $`B_t`, bounds $`D^2u` on $`B_s` by $`f` and $`\nabla u` on $`B_t` and by $`u` on $`B_R`.
-/
private theorem exists_lpNorm_iteratedGradient_ball_le_of_lt (hp : 1 < p) (hp_top : p ≠ ⊤)
    (lam Lam : ℝ) :
    ∃ C : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧ ∃ c : ℝ, 0 ≤ c ∧
      ∀ {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
        {x₀ : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ},
        LocallyIntegrable (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume →
        UniformlyEllipticOn (ball x₀ (2 * R)) a lam Lam →
        vmoModulus (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume (16 * R) ≤
          ENNReal.ofReal δ →
      ∀ {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}, ball x₀ R ⊆ Omega →
      ∀ (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) Omega p 2)
        {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}, MemLp f p (volume.restrict (ball x₀ R)) →
        (∀ᵐ x ∂(volume.restrict (ball x₀ R)),
          Matrix.contraction (a x) (Wkp.iteratedGradient 1 u x) = f x) →
      ∀ {s t : ℝ}, 0 < s → s < t → t ≤ R →
        lpNorm (Wkp.iteratedGradient 1 u) p (volume.restrict (ball x₀ s)) ≤
          C * lpNorm f p (volume.restrict (ball x₀ t)) +
            (C * ((n + 1 : ℕ) : ℝ) ^ 2 * Lam + 1) * (c / (t - s) *
              lpNorm (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)) p
                (volume.restrict (ball x₀ t)) +
              c / (t - s) ^ 2 * lpNorm (Wkp.value 2 u) p (volume.restrict (ball x₀ R))) := by
  obtain ⟨C, δ, hδ, hloc'⟩ := exists_lpNorm_smul_iteratedGradient_le (n := n) hp hp_top lam Lam
  obtain ⟨c, hc0, hcut⟩ :=
    exists_forall_contDiff_cutoff_closedBall (E := EuclideanSpace ℝ (Fin (n + 1)))
  have hD : (0 : ℝ) < 2 + 20 * 8 ^ finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) := by positivity
  refine ⟨C, δ / (2 + 20 * 8 ^ finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))), div_pos hδ hD, 4 * c,
    by positivity, fun {a x₀ R} hloc hell hη {Omega} hR u f hf heq s t hs hst htR => ?_⟩
  obtain ⟨a', ha'm, ha'Λ, ha'a, ha'osc⟩ :=
    exists_eqOn_ball_and_forall_setAverage_matrixBilinearForm_sub_le (div_pos hδ hD).le
      (hs.trans (hst.trans_le htR)) hloc hell hη
  obtain ⟨ζ, hζ, hζr, hζ1, hζts, hζg, hζh⟩ := hcut x₀ hs.le (show s < (s + t) / 2 by linarith)
  have hζc : HasCompactSupport ζ :=
    (isCompact_closedBall x₀ _).of_isClosed_subset (isClosed_tsupport ζ) hζts
  set U : Opens (EuclideanSpace ℝ (Fin (n + 1))) := ⟨ball x₀ t, isOpen_ball⟩
  have hUR : (U : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ ball x₀ R := ball_subset_ball htR
  have hres : volume.restrict (U : Set (EuclideanSpace ℝ (Fin (n + 1)))) ≤
      volume.restrict (ball x₀ R) := Measure.restrict_mono hUR le_rfl
  have key := hloc' ha'm ha'Λ (fun c r hr => (ha'osc c r hr).imp fun A hA =>
      ⟨hA.1, hA.2.trans_eq (by field_simp)⟩) (Omega := Omega) (U := U)
    (fun x hx => hR (hUR hx)) measure_ball_lt_top.ne hζ hζc
    (hζts.trans (closedBall_subset_ball (by linarith))) hζg hζh u (hf.mono_measure hres) (by
      filter_upwards [ae_restrict_mem (measurableSet_ball (x := x₀) (ε := t)),
        ae_restrict_of_ae_restrict_of_subset hUR heq] with x hx h
      rw [ha'a (hUR hx)]
      exact h)
  -- `ζ = 1` on `B_s`, `|ζ| ≤ 1`, and `B_t ⊆ B_R`.
  have hlow : lpNorm (Wkp.iteratedGradient 1 u) p (volume.restrict (ball x₀ s)) ≤
      lpNorm (fun x => ζ x • Wkp.iteratedGradient 1 u x) p (volume.restrict U) := by
    have hae : (Wkp.iteratedGradient 1 u : EuclideanSpace ℝ (Fin (n + 1)) → _)
        =ᵐ[volume.restrict (ball x₀ s)] fun x => ζ x • Wkp.iteratedGradient 1 u x := by
      filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
      rw [hζ1 (ball_subset_closedBall hx), Pi.one_apply, one_smul]
    rw [lpNorm_congr_ae hae]
    refine lpNorm_mono_measure ?_ (Measure.restrict_mono (ball_subset_ball hst.le) le_rfl)
    exact (hζ.continuous.memLp_top_of_hasCompactSupport hζc _).smul
      ((Lp.memLp _).mono_measure (Measure.restrict_mono (hUR.trans hR) le_rfl))
  have hΛ : 0 ≤ Lam := hell.upper_nonneg
  have hm : (s + t) / 2 - s = (t - s) / 2 := by ring
  have hts : t - s ≠ 0 := sub_ne_zero.2 hst.ne'
  rw [show 2 * (c / ((s + t) / 2 - s)) = 4 * c / (t - s) by rw [hm]; field_simp; ring,
    show c / ((s + t) / 2 - s) ^ 2 = 4 * c / (t - s) ^ 2 by rw [hm]; field_simp; ring] at key
  refine hlow.trans (key.trans ?_)
  gcongr
  · refine (lpNorm_smul_le_mul_lpNorm_of_ae_le (ψ := ζ) (hf.mono_measure hres) (c := 1)
      (ae_of_all _ fun x => ?_)).trans ?_
    · rw [Real.norm_eq_abs]
      exact abs_le.2 ⟨by linarith [(hζr ⟨x, rfl⟩).1], (hζr ⟨x, rfl⟩).2⟩
    · exact (one_mul _).le
  · exact le_rfl
  · exact lpNorm_restrict_mono_set (Lp.memLp _) hR hUR

/-- The bookkeeping of constants in
{forward}`exists_mul_lpNorm_iteratedGradient_ball_le_of_sum_mul_inner_add_inner_add_mul_eq_of_vmoModulus_le`:
the bound of {name}`TauCeti.sq_mul_le_of_forall_le` is at most a constant times $`R^2 X + Z`. -/
private theorem add_mul_le_mul_add {C C₂ K R X Z : ℝ} (hC : 0 ≤ C) (hC₂ : 0 ≤ C₂) (hX : 0 ≤ X)
    (hZ : 0 ≤ Z) :
    2 * (R ^ 2 * (C * X)) + C₂ * K ^ 2 * Z ≤ (2 * C + C₂ * K ^ 2) * (R ^ 2 * X + Z) := by
  have h : 0 ≤ 2 * C * Z + C₂ * K ^ 2 * (R ^ 2 * X) := by positivity
  linarith [show (2 * C + C₂ * K ^ 2) * (R ^ 2 * X + Z) =
    2 * (R ^ 2 * (C * X)) + C₂ * K ^ 2 * Z + (2 * C * Z + C₂ * K ^ 2 * (R ^ 2 * X)) by ring]

/-- The bookkeeping of constants in
{forward}`exists_mul_lpNorm_iteratedGradient_ball_le_of_sum_mul_inner_add_inner_add_mul_eq_of_vmoModulus_le`:
the coefficient {lean}`K + C * w` of the lower-order terms is at most {lean}`(K + C) * (1 + w)`. -/
private theorem le_mul_add_mul_sq_of_le {C C₂ K R w F z X : ℝ} (hC : 0 ≤ C) (hC₂ : 0 ≤ C₂)
    (hK : 0 ≤ K) (hw : 0 ≤ w) (hF : 0 ≤ F) (hz : 0 ≤ z)
    (hX : X ≤ 2 * (R ^ 2 * (C * F)) + C₂ * (K + C * w) ^ 2 * z) :
    X ≤ (2 * C + C₂ * (K + C) ^ 2) * (R ^ 2 * F + (1 + w) ^ 2 * z) := by
  have hle : K + C * w ≤ (K + C) * (1 + w) := by nlinarith [mul_nonneg hK hw]
  have hsq : (K + C * w) ^ 2 ≤ (K + C) ^ 2 * (1 + w) ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hle 2
  have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hC₂) hz
  refine hX.trans (le_trans ?_ (add_mul_le_mul_add hC hC₂ hF (mul_nonneg (sq_nonneg _) hz)))
  linarith

/-- *The step between concentric balls with lower-order terms.* For an equation
$`\sum_{ij} a_{ij} \partial_i \partial_j u + \langle b, \nabla u \rangle + c u = f` on $`B_R`, the
lower-order terms are moved to the right side of
{name}`exists_lpNorm_iteratedGradient_ball_le_of_lt`. On $`B_t` they are bounded by
$`\beta \|\nabla u\|_{B_t}` and $`\gamma \|u\|_{B_R}`, and since $`t - s \le R` they join the terms
in $`\nabla u` and $`u`, whose coefficient grows by $`C (\beta R + \gamma R^2)`. -/
private theorem exists_lpNorm_iteratedGradient_ball_le_of_lt_of_sum_mul_inner_add_inner_add_mul_eq
    (hp : 1 < p) (hp_top : p ≠ ⊤) (lam Lam : ℝ) :
    ∃ C : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧ ∃ cA : ℝ, 0 ≤ cA ∧
      ∀ {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
        {b : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
        {c : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {x₀ : EuclideanSpace ℝ (Fin (n + 1))}
        {R β γ : ℝ},
        LocallyIntegrable (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume →
        UniformlyEllipticOn (ball x₀ (2 * R)) a lam Lam →
        vmoModulus (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume (16 * R) ≤
          ENNReal.ofReal δ →
        AEStronglyMeasurable b (volume.restrict (ball x₀ R)) →
        (∀ᵐ x, x ∈ ball x₀ R → ‖b x‖ ≤ β) →
        AEStronglyMeasurable c (volume.restrict (ball x₀ R)) →
        (∀ᵐ x, x ∈ ball x₀ R → |c x| ≤ γ) →
      ∀ {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}, ball x₀ R ⊆ Omega →
      ∀ (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) Omega p 2)
        (f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ),
        (∀ᵐ x ∂(volume.restrict (ball x₀ R)),
          ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
            EuclideanSpace.single j 1⟫_ℝ +
            ⟪b x, Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) x⟫_ℝ +
            c x * Wkp.value 2 u x = f x) →
      ∀ {s t : ℝ}, 0 < s → s < t → t ≤ R →
        lpNorm (Wkp.iteratedGradient 1 u) p (volume.restrict (ball x₀ s)) ≤
          C * lpNorm f p (volume.restrict (ball x₀ R)) +
            (C * ((n + 1 : ℕ) : ℝ) ^ 2 * Lam + 1 + C * (β * R + γ * R ^ 2)) *
              ((cA + 1) / (t - s) *
                lpNorm (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)) p
                  (volume.restrict (ball x₀ t)) +
                (cA + 1) / (t - s) ^ 2 *
                  lpNorm (Wkp.value 2 u) p (volume.restrict (ball x₀ R))) := by
  obtain ⟨C, δ, hδ, cA, hcA, hstep⟩ :=
    exists_lpNorm_iteratedGradient_ball_le_of_lt (n := n) hp hp_top lam Lam
  refine ⟨C, δ, hδ, cA, hcA, fun {a b c x₀ R β γ} hloc hell hη hb hbβ hc hcγ {Omega} hR u f heq
    {s t} hs hst htR => ?_⟩
  have hR0 : 0 < R := hs.trans (hst.trans_le htR)
  have hpos := (measure_ball_pos volume x₀ hR0).ne'
  have hβ := nonneg_of_ae_restrict_norm_le hpos ((ae_restrict_iff' measurableSet_ball).2 hbβ)
  have hγ := nonneg_of_ae_restrict_abs_le hpos ((ae_restrict_iff' measurableSet_ball).2 hcγ)
  -- Moving the lower-order terms `L = ⟪b, ∇u⟫ + c u` to the right side gives
  -- `∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu = f - L`, with `‖f - L‖_{B_t} ≤ ‖f‖_{B_R} + β ‖∇u‖_{B_t} + γ ‖u‖_{B_R}`.
  obtain ⟨heq', hgm, hgt⟩ :=
    ae_sum_mul_inner_eq_sub_and_memLp_and_lpNorm_le_of_sum_mul_inner_add_inner_add_mul_eq hR u
      (Matrix.aestronglyMeasurable_toEuclideanCLM_iff.1 hloc.aestronglyMeasurable).restrict
      (ae_of_all _ fun x hx i j => hell.abs_apply_le (ball_subset_ball (by linarith) hx) i j)
      hb hbβ hc hcγ heq
  have hK : 0 ≤ C * ((n + 1 : ℕ) : ℝ) ^ 2 * Lam + 1 := by
    have := hell.upper_nonneg
    positivity
  exact le_add_mul_of_le_add_of_le_add_mul_add_mul C.val_nonneg hK hcA hβ hγ lpNorm_nonneg
    lpNorm_nonneg hs hst htR
    (hstep hloc hell hη hR u hgm (heq'.mono fun x hx => by rw [Matrix.contraction_apply, hx]) hs
      hst htR) (hgt htR)

/-- *The interior Calderón–Zygmund estimate with lower-order terms for coefficients of vanishing
mean oscillation.* Let $`1 < p < \infty` and $`0 < \lambda \le \Lambda`. There are constants $`C`
and $`\delta > 0`, depending only on {lean}`n`, {lean}`p`, $`\lambda` and $`\Lambda`, with the
following property. Let $`a` be a coefficient matrix on $`\mathbb{R}^{n+1}`, neither symmetric nor
continuous in general, whose operators $`a(x)` are locally integrable, uniformly elliptic with the
constants $`\lambda, \Lambda` on $`B(x_0, 2 R)`, and of VMO modulus $`\eta_a(16 R) \le \delta`, and
let $`b` and $`c` be measurable lower-order coefficients with $`\|b(x)\| \le \beta` and
$`|c(x)| \le \gamma` for almost every $`x \in B_R = B(x_0, R)`. Let $`r < R` with
$`B_R \subseteq \Omega`. Then every $`u \in W^{2,p}(\Omega)` with
$`\sum_{ij} a_{ij} \partial_i \partial_j u + \langle b, \nabla u \rangle + c u = f` almost
everywhere on $`B_R` satisfies

$`(R - r)^2 \|D^2u\|_{L^p(B_r)} \le C (R^2 \|f\|_{L^p(B_R)} + (1 + \beta R + \gamma R^2)^2 \|u\|_{L^p(B_R)})`,

where $`D^2u` is the weak Hessian {name}`TauCeti.Wkp.iteratedGradient` of order $`1` of $`u` and
$`\nabla u` the weak gradient {name}`TauCeti.Wkp.iteratedGradient` of order $`0` applied to
{name}`TauCeti.Wkp.lowerOrder` of order $`1` of $`u`. The lower-order coefficients enter only
through the dimensionless quantities $`\beta R` and $`\gamma R^2`, so the estimate is invariant
under the rescaling $`u \mapsto u(x_0 + R \cdot)`, and the right side involves only $`f` and $`u`,
not the gradient of $`u`. No boundary condition on $`u` is imposed, and $`f` is not assumed to be in
$`L^p`: the equation and the bounds on the coefficients force it. -/
theorem
  exists_mul_lpNorm_iteratedGradient_ball_le_of_sum_mul_inner_add_inner_add_mul_eq_of_vmoModulus_le
    (hp : 1 < p) (hp_top : p ≠ ⊤) (lam Lam : ℝ) :
    ∃ C : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧
      ∀ {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
        {b : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
        {c : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {x₀ : EuclideanSpace ℝ (Fin (n + 1))}
        {R β γ : ℝ},
        LocallyIntegrable (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume →
        UniformlyEllipticOn (ball x₀ (2 * R)) a lam Lam →
        vmoModulus (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume (16 * R) ≤
          ENNReal.ofReal δ →
        AEStronglyMeasurable b (volume.restrict (ball x₀ R)) →
        (∀ᵐ x, x ∈ ball x₀ R → ‖b x‖ ≤ β) →
        AEStronglyMeasurable c (volume.restrict (ball x₀ R)) →
        (∀ᵐ x, x ∈ ball x₀ R → |c x| ≤ γ) →
      ∀ {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}, ball x₀ R ⊆ Omega →
      ∀ (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) Omega p 2)
        (f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ),
        (∀ᵐ x ∂(volume.restrict (ball x₀ R)),
          ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
            EuclideanSpace.single j 1⟫_ℝ +
            ⟪b x, Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) x⟫_ℝ +
            c x * Wkp.value 2 u x = f x) →
      ∀ {r : ℝ}, r < R →
        (R - r) ^ 2 * lpNorm (Wkp.iteratedGradient 1 u) p (volume.restrict (ball x₀ r)) ≤
          C * (R ^ 2 * lpNorm f p (volume.restrict (ball x₀ R)) +
            (1 + β * R + γ * R ^ 2) ^ 2 *
              lpNorm (Wkp.value 2 u) p (volume.restrict (ball x₀ R))) := by
  obtain ⟨C, δ, hδ, cA, hcA, hstep⟩ :=
    exists_lpNorm_iteratedGradient_ball_le_of_lt_of_sum_mul_inner_add_inner_add_mul_eq (n := n) hp
      hp_top lam Lam
  obtain ⟨cB, hcB, hinterp⟩ :=
    Wkp.exists_lpNorm_gradient_ball_le (E := EuclideanSpace ℝ (Fin (n + 1))) (mu := volume) hp_top
  -- The constants: `C`, `cA` from the step between concentric balls, `cB` from interpolation.
  set N : ℝ := ((n + 1 : ℕ) : ℝ) ^ 2 with hN
  set K : ℝ := C * N * max Lam 0 + 1 with hK
  set C₂ : ℝ := 8 * (cA + 1) + 256 * (cA + 1) ^ 2 * N + 16 * (cA + 1) * N * (4 * cB + 1)
    with hC₂def
  refine ⟨Real.toNNReal (2 * C + C₂ * (K + C) ^ 2), δ, hδ,
    fun {a b c x₀ R β γ} hloc hell hη hb hbβ hc hcγ {Omega} hR u f heq {r} hrR => ?_⟩
  have hK1 : 1 ≤ K := le_add_of_nonneg_left (by rw [hN]; positivity)
  have hC₂ : 0 ≤ C₂ := by rw [hC₂def, hN]; positivity
  have hKΛ : C * N * Lam + 1 = K := by rw [hK, max_eq_left hell.upper_nonneg]
  have hCfin : ((2 * C + C₂ * (K + C) ^ 2).toNNReal : ℝ) = 2 * C + C₂ * (K + C) ^ 2 :=
    Real.coe_toNNReal _ (add_nonneg (by positivity) (mul_nonneg hC₂ (sq_nonneg _)))
  have hF0 : 0 ≤ lpNorm f p (volume.restrict (ball x₀ R)) := lpNorm_nonneg
  have hz0 : 0 ≤ lpNorm (Wkp.value 2 u) p (volume.restrict (ball x₀ R)) := lpNorm_nonneg
  -- For `r ≤ 0` the ball `B_r` is empty and the left side vanishes.
  rcases le_or_gt r 0 with hr | hr
  · rw [ball_eq_empty.2 hr, Measure.restrict_empty, lpNorm_measure_zero, mul_zero, hCfin]
    exact mul_nonneg (add_nonneg (by positivity) (mul_nonneg hC₂ (sq_nonneg _)))
      (add_nonneg (mul_nonneg (sq_nonneg R) hF0) (mul_nonneg (sq_nonneg _) hz0))
  have hR0 : 0 < R := hr.trans hrR
  have hpos := (measure_ball_pos volume x₀ hR0).ne'
  have hβ := nonneg_of_ae_restrict_norm_le hpos ((ae_restrict_iff' measurableSet_ball).2 hbβ)
  have hγ := nonneg_of_ae_restrict_abs_le hpos ((ae_restrict_iff' measurableSet_ball).2 hcγ)
  have hw : 0 ≤ β * R + γ * R ^ 2 := by positivity
  -- Absorption: the weighted interior seminorms of `D²u`, `∇u` and `u`
  -- (`TauCeti.sq_mul_le_of_forall_le`) bound `(R - r)² ‖D²u‖_{B_r}`.
  have hΦ := sq_mul_le_of_forall_le
    (k := fun σ => lpNorm (Wkp.iteratedGradient 1 u) p (volume.restrict (ball x₀ σ)))
    (h := fun σ => lpNorm (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)) p
      (volume.restrict (ball x₀ σ)))
    (y := fun σ => lpNorm (Wkp.value 2 u) p (volume.restrict (ball x₀ σ))) hR0
    (mul_nonneg C.val_nonneg hF0)
    (by linarith [mul_nonneg (NNReal.coe_nonneg C) hw] : 1 ≤ K + C * (β * R + γ * R ^ 2))
    (by linarith : 0 ≤ cA + 1) hcB
    (by positivity : (0 : ℝ) ≤ N) (fun _ => lpNorm_nonneg) (fun _ => lpNorm_nonneg)
    (fun σ hσ => lpNorm_restrict_mono_set (Lp.memLp _) hR (ball_subset_ball hσ.2.le))
    (fun σ hσ => lpNorm_restrict_mono_set (Lp.memLp _) hR (ball_subset_ball hσ.2.le))
    (fun σ hσ => lpNorm_restrict_mono_set (Lp.memLp _) hR (ball_subset_ball hσ.2.le))
    (fun {s t} hs hst htR => by
      have h := hstep hloc hell hη hb hbβ hc hcγ hR u f heq hs hst htR
      rwa [hKΛ] at h)
    (fun {s t} hs hst htR {ε} hε => by
      simpa only [finrank_euclideanSpace_fin] using
        hinterp u hs hst ((ball_subset_ball htR).trans hR) hε)
    hr hrR
  -- Bookkeeping: the coefficient `K + C (β R + γ R²)` is at most `(K + C) (1 + β R + γ R²)`.
  rw [hCfin, show 1 + β * R + γ * R ^ 2 = 1 + (β * R + γ * R ^ 2) by ring]
  exact le_mul_add_mul_sq_of_le C.val_nonneg hC₂ (by linarith) hw hF0 hz0 hΦ

/-- *The interior Calderón–Zygmund estimate for coefficients of vanishing mean oscillation.* Let
$`1 < p < \infty` and $`0 < \lambda \le \Lambda`. There are constants $`C` and $`\delta > 0`,
depending only on {lean}`n`, {lean}`p`, $`\lambda` and $`\Lambda`, with the following property. Let
$`a` be a coefficient matrix on $`\mathbb{R}^{n+1}`, neither symmetric nor continuous in general,
whose operators $`a(x)` are locally integrable, uniformly elliptic with the constants
$`\lambda, \Lambda` on $`B(x_0, 2 R)`, and of VMO modulus $`\eta_a(16 R) \le \delta`: on every ball
of radius at most $`16 R`, $`a` deviates in mean from its average by at most $`\delta` in operator
norm. Let $`r < R` with $`B(x_0, R) \subseteq \Omega`. Then every $`u \in W^{2,p}(\Omega)` with
$`\sum_{ij} a_{ij} \partial_i \partial_j u = f` almost everywhere on $`B_R = B(x_0, R)` satisfies

$`(R - r)^2 \|D^2u\|_{L^p(B_r)} \le C (R^2 \|f\|_{L^p(B_R)} + \|u\|_{L^p(B_R)})`,

where $`D^2u` is the weak Hessian {name}`TauCeti.Wkp.iteratedGradient` of order $`1` of $`u`. No
boundary condition on $`u` is imposed, and $`f` is not assumed to be in $`L^p`: the equation and the
bound on $`a` force it. This is the case $`b = 0`, $`c = 0` of
{name}`exists_mul_lpNorm_iteratedGradient_ball_le_of_sum_mul_inner_add_inner_add_mul_eq_of_vmoModulus_le`.
For coefficients of vanishing mean oscillation the smallness holds below a radius $`r_0` depending
on $`a`, see {forward}`TauCeti.PDE.exists_lpNorm_iteratedGradient_ball_le_of_memVMO`. -/
theorem exists_mul_lpNorm_iteratedGradient_ball_le_of_vmoModulus_le (hp : 1 < p)
    (hp_top : p ≠ ⊤) (lam Lam : ℝ) :
    ∃ C : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧
      ∀ {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
        {x₀ : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ},
        LocallyIntegrable (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume →
        UniformlyEllipticOn (ball x₀ (2 * R)) a lam Lam →
        vmoModulus (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume (16 * R) ≤
          ENNReal.ofReal δ →
      ∀ {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}, ball x₀ R ⊆ Omega →
      ∀ (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) Omega p 2)
        (f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ),
        (∀ᵐ x ∂(volume.restrict (ball x₀ R)),
          ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
            EuclideanSpace.single j 1⟫_ℝ = f x) →
      ∀ {r : ℝ}, r < R →
        (R - r) ^ 2 * lpNorm (Wkp.iteratedGradient 1 u) p (volume.restrict (ball x₀ r)) ≤
          C * (R ^ 2 * lpNorm f p (volume.restrict (ball x₀ R)) +
            lpNorm (Wkp.value 2 u) p (volume.restrict (ball x₀ R))) :=
  exists_mul_lpNorm_iteratedGradient_ball_le_of_sum_mul_inner_add_inner_add_mul_eq_of_vmoModulus_le
      (n := n) hp hp_top lam Lam |>.elim fun C ⟨δ, hδ, hmain⟩ =>
    ⟨C, δ, hδ, fun {a x₀ R} hloc hell hη {Omega} hR u f heq {r} hrR => by
      simpa using hmain (b := 0) (c := 0) (β := 0) (γ := 0) hloc hell hη aestronglyMeasurable_const
        (ae_of_all _ fun _ _ => by simp) aestronglyMeasurable_const (ae_of_all _ fun _ _ => by simp)
        hR u f (heq.mono fun x hx => by simpa using hx) hrR⟩

/-- *The interior estimate on the half ball, explicit in the VMO modulus.* The case $`r = R / 2` of
{name}`TauCeti.PDE.exists_mul_lpNorm_iteratedGradient_ball_le_of_vmoModulus_le`, divided by
$`(R / 2)^2`: for $`R > 0` with $`\eta_a(16 R) \le \delta`,

$`\|D^2u\|_{L^p(B_{R/2})} \le C (\|f\|_{L^p(B_R)} + R^{-2} \|u\|_{L^p(B_R)})`. -/
private theorem exists_lpNorm_iteratedGradient_ball_half_le_of_vmoModulus_le (hp : 1 < p)
    (hp_top : p ≠ ⊤) (lam Lam : ℝ) :
    ∃ C : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧
      ∀ {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
        {x₀ : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ},
        LocallyIntegrable (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume →
        UniformlyEllipticOn (ball x₀ (2 * R)) a lam Lam →
        vmoModulus (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume (16 * R) ≤
          ENNReal.ofReal δ → 0 < R →
      ∀ {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}, ball x₀ R ⊆ Omega →
      ∀ (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) Omega p 2)
        (f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ),
        (∀ᵐ x ∂(volume.restrict (ball x₀ R)),
          ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
            EuclideanSpace.single j 1⟫_ℝ = f x) →
        lpNorm (Wkp.iteratedGradient 1 u) p (volume.restrict (ball x₀ (R / 2))) ≤
          C * (lpNorm f p (volume.restrict (ball x₀ R)) +
            (R ^ 2)⁻¹ * lpNorm (Wkp.value 2 u) p (volume.restrict (ball x₀ R))) := by
  obtain ⟨C, δ, hδ, hmain⟩ :=
    exists_mul_lpNorm_iteratedGradient_ball_le_of_vmoModulus_le (n := n) hp hp_top lam Lam
  refine ⟨4 * C, δ, hδ, fun {a x₀ R} hloc hell hη hR0 {Omega} hR u f heq => ?_⟩
  have h := hmain hloc hell hη hR u f heq (show R / 2 < R by linarith)
  rw [show R - R / 2 = R / 2 by ring] at h
  calc lpNorm (Wkp.iteratedGradient 1 u) p (volume.restrict (ball x₀ (R / 2)))
      = 4 / R ^ 2 * ((R / 2) ^ 2 *
          lpNorm (Wkp.iteratedGradient 1 u) p (volume.restrict (ball x₀ (R / 2)))) := by
        field_simp
        ring
    _ ≤ 4 / R ^ 2 * (C * (R ^ 2 * lpNorm f p (volume.restrict (ball x₀ R)) +
          lpNorm (Wkp.value 2 u) p (volume.restrict (ball x₀ R)))) := by gcongr
    _ = _ := by
        push_cast
        field_simp

/-- *The interior Calderón–Zygmund estimate for coefficients of vanishing mean oscillation, below a
radius $`r_0`.* Let $`1 < p < \infty` and $`0 < \lambda \le \Lambda`. There is a constant $`C`,
depending only on {lean}`n`, {lean}`p`, $`\lambda` and $`\Lambda`, with the following property. Let
$`a` be a coefficient matrix on $`\mathbb{R}^{n+1}`, uniformly elliptic with the constants
$`\lambda, \Lambda`, whose operators $`a(x)` have vanishing mean oscillation. Then there is a radius
$`r_0 > 0` such that for every ball $`B_R = B(x_0, R) \subseteq \Omega` with $`R \le r_0`, every
$`u \in W^{2,p}(\Omega)` with $`\sum_{ij} a_{ij} \partial_i \partial_j u = f` almost everywhere on
$`B_R` satisfies

$`\|D^2u\|_{L^p(B_{R/2})} \le C (\|f\|_{L^p(B_R)} + R^{-2} \|u\|_{L^p(B_R)})`.

For the explicit dependence of the admissible radii on the VMO modulus of $`a`, see
{name}`TauCeti.PDE.exists_mul_lpNorm_iteratedGradient_ball_le_of_vmoModulus_le`. -/
theorem exists_lpNorm_iteratedGradient_ball_le_of_memVMO (hp : 1 < p) (hp_top : p ≠ ⊤)
    (lam Lam : ℝ) :
    ∃ C : ℝ≥0, ∀ {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ},
      MemVMO (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume →
      UniformlyEllipticOn univ a lam Lam →
      ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ {x₀ : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ}, R ≤ r₀ →
      ∀ {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}, ball x₀ R ⊆ Omega →
      ∀ (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) Omega p 2)
        (f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ),
        (∀ᵐ x ∂(volume.restrict (ball x₀ R)),
          ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
            EuclideanSpace.single j 1⟫_ℝ = f x) →
        lpNorm (Wkp.iteratedGradient 1 u) p (volume.restrict (ball x₀ (R / 2))) ≤
          C * (lpNorm f p (volume.restrict (ball x₀ R)) +
            (R ^ 2)⁻¹ * lpNorm (Wkp.value 2 u) p (volume.restrict (ball x₀ R))) := by
  obtain ⟨C, δ, hδ, hmain⟩ :=
    exists_lpNorm_iteratedGradient_ball_half_le_of_vmoModulus_le (n := n) hp hp_top lam Lam
  refine ⟨C, fun {a} hvmo hell => ?_⟩
  obtain ⟨hbmo, hlim⟩ := memVMO_iff_tendsto.1 hvmo
  -- The VMO modulus is below `δ` on `(0, r₁)`.
  obtain ⟨r₁, hr₁, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1
    (hlim.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hδ)))
  have hr₁' : 0 < r₁ := hr₁
  refine ⟨r₁ / 32, by positivity, fun {x₀ R} hRr {Omega} hR u f heq => ?_⟩
  rcases le_or_gt R 0 with hR0 | hR0
  · rw [ball_eq_empty.2 (by linarith), Measure.restrict_empty, lpNorm_measure_zero]
    exact mul_nonneg C.val_nonneg (add_nonneg lpNorm_nonneg
      (mul_nonneg (inv_nonneg.2 (sq_nonneg R)) lpNorm_nonneg))
  have hη : vmoModulus (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume (16 * R) ≤
      ENNReal.ofReal δ := (hsub ⟨by positivity, by linarith⟩).le
  exact hmain hbmo.locallyIntegrable (hell.mono_set (subset_univ _)) hη hR0 hR u f heq

/-! # The estimate on the whole space -/

/-- *The Calderón–Zygmund estimate in $`W^{2,p}(\mathbb{R}^{n+1})`, explicit in the VMO modulus.*
Let $`1 < p < \infty` and $`0 < \lambda \le \Lambda`. There are constants $`C` and $`\delta > 0`,
depending only on {lean}`n`, {lean}`p`, $`\lambda` and $`\Lambda`, with the following property. Let
$`a` be a coefficient matrix on $`\mathbb{R}^{n+1}`, neither symmetric nor continuous in general,
whose operators $`a(x)` are locally integrable and uniformly elliptic with the constants
$`\lambda, \Lambda`, and let $`r_0 > 0` be a radius at which the VMO modulus satisfies
$`\eta_a(16 r_0) \le \delta`. Then every $`u \in W^{2,p}(\mathbb{R}^{n+1})` with
$`\sum_{ij} a_{ij} \partial_i \partial_j u = f \in L^p(\mathbb{R}^{n+1})` almost everywhere
satisfies

$`\|D^2u\|_{L^p} \le C (\|f\|_{L^p} + r_0^{-2} \|u\|_{L^p})`.

So the coefficient field enters only through $`\lambda`, $`\Lambda` and its VMO modulus. A field of
vanishing mean oscillation admits such a radius
({forward}`TauCeti.PDE.exists_norm_iteratedGradient_le_of_sum_mul_inner_eq_of_memVMO`), and a
constant one admits every radius ({name}`TauCeti.vmoModulus_const`). -/
theorem exists_norm_iteratedGradient_le_of_sum_mul_inner_eq_of_vmoModulus_le (hp : 1 < p)
    (hp_top : p ≠ ⊤) (lam Lam : ℝ) :
    ∃ C : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧
      ∀ {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {r₀ : ℝ},
        LocallyIntegrable (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume →
        UniformlyEllipticOn univ a lam Lam → 0 < r₀ →
        vmoModulus (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume (16 * r₀) ≤
          ENNReal.ofReal δ →
      ∀ (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ⊤ p 2)
        (f : Lp ℝ p ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
          (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))))),
        (∀ᵐ x, ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
          EuclideanSpace.single j 1⟫_ℝ = f x) →
        ‖Wkp.iteratedGradient 1 u‖ ≤ C * (‖f‖ + (r₀ ^ 2)⁻¹ * ‖Wkp.value 2 u‖) := by
  obtain ⟨C, δ, hδ, hmain⟩ :=
    exists_lpNorm_iteratedGradient_ball_half_le_of_vmoModulus_le (n := n) hp hp_top lam Lam
  refine ⟨2 ^ (n + 2) * C, δ, hδ, fun {a r₀} hloc hell hr₀ hη u f heq => ?_⟩
  -- The interior estimate on `B(y, r₀)`, at every centre `y`.
  have hlocal : ∀ y, lpNorm (Wkp.iteratedGradient 1 u) p (volume.restrict (ball y (r₀ / 2))) ≤
      C * lpNorm f p (volume.restrict (ball y (2 * (r₀ / 2)))) +
        C * (r₀ ^ 2)⁻¹ *
          lpNorm (Wkp.value 2 u) p (volume.restrict (ball y (2 * (r₀ / 2)))) := fun y => by
    rw [show 2 * (r₀ / 2) = r₀ by ring]
    exact (hmain (x₀ := y) hloc (hell.mono_set (subset_univ _)) hη hr₀ (fun x _ => trivial) u f
      (ae_restrict_of_ae heq)).trans_eq (by ring)
  have hglobal := lpNorm_le_of_ae_lpNorm_restrict_ball_le_add (Fact.out : 1 ≤ p) hp_top
    (Lp.memLp_of_restrict_coe_opens_top _) (Lp.memLp_of_restrict_coe_opens_top f)
    (Lp.memLp_of_restrict_coe_opens_top _) (by positivity) (by positivity) (half_pos hr₀)
    (Filter.Eventually.of_forall hlocal)
  rw [finrank_euclideanSpace_fin, ← Lp.norm_eq_lpNorm_of_restrict_coe_opens_top,
    ← Lp.norm_eq_lpNorm_of_restrict_coe_opens_top,
    ← Lp.norm_eq_lpNorm_of_restrict_coe_opens_top] at hglobal
  refine hglobal.trans_eq ?_
  push_cast
  ring

/-- *The Calderón–Zygmund estimate in $`W^{2,p}(\mathbb{R}^{n+1})` for coefficients of vanishing
mean oscillation.* Let $`1 < p < \infty` and $`0 < \lambda \le \Lambda`. There is a constant $`C`,
depending only on {lean}`n`, {lean}`p`, $`\lambda` and $`\Lambda`, with the following property. Let
$`a` be a coefficient matrix on $`\mathbb{R}^{n+1}`, uniformly elliptic with the constants
$`\lambda, \Lambda`, whose operators $`a(x)` have vanishing mean oscillation. Then there is a radius
$`r_0 > 0` such that every $`u \in W^{2,p}(\mathbb{R}^{n+1})` with
$`\sum_{ij} a_{ij} \partial_i \partial_j u = f \in L^p(\mathbb{R}^{n+1})` almost everywhere
satisfies

$`\|D^2u\|_{L^p} \le C (\|f\|_{L^p} + r_0^{-2} \|u\|_{L^p})`.

There is such a radius $`r_0`; any radius with $`\eta_a(16 r_0) \le \delta` works in
{name}`TauCeti.PDE.exists_norm_iteratedGradient_le_of_sum_mul_inner_eq_of_vmoModulus_le`, which
states the estimate for a given $`r_0`. -/
theorem exists_norm_iteratedGradient_le_of_sum_mul_inner_eq_of_memVMO (hp : 1 < p)
    (hp_top : p ≠ ⊤) (lam Lam : ℝ) :
    ∃ C : ℝ≥0, ∀ {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ},
      MemVMO (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume →
      UniformlyEllipticOn univ a lam Lam →
      ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ⊤ p 2)
        (f : Lp ℝ p ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
          (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))))),
        (∀ᵐ x, ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
          EuclideanSpace.single j 1⟫_ℝ = f x) →
        ‖Wkp.iteratedGradient 1 u‖ ≤ C * (‖f‖ + (r₀ ^ 2)⁻¹ * ‖Wkp.value 2 u‖) := by
  obtain ⟨C, δ, hδ, hC⟩ :=
    exists_norm_iteratedGradient_le_of_sum_mul_inner_eq_of_vmoModulus_le (n := n) hp hp_top lam Lam
  refine ⟨C, fun {a} hvmo hell => ?_⟩
  obtain ⟨r₀, hr₀, hη⟩ := hvmo.exists_vmoModulus_mul_le (ENNReal.ofReal_pos.2 hδ)
    (by norm_num : (0 : ℝ) < 16)
  exact ⟨r₀, hr₀, hC hvmo.memBMO.locallyIntegrable hell hr₀ hη⟩

/-- *The Calderón–Zygmund estimate in $`W^{2,p}(\mathbb{R}^{n+1})` with lower-order terms, explicit
in the VMO modulus.* Let $`1 < p < \infty` and $`0 < \lambda \le \Lambda`. There is $`\delta > 0`,
depending only on {lean}`n`, {lean}`p`, $`\lambda` and $`\Lambda`, and for all bounds $`B, G \ge 0`
a constant $`C`, depending only on {lean}`n`, {lean}`p`, $`\lambda`, $`\Lambda`, $`B` and $`G`, with
the following property. Let $`a` be a coefficient matrix on $`\mathbb{R}^{n+1}`, neither symmetric
nor continuous in general, whose operators $`a(x)` are locally integrable and uniformly elliptic
with the constants $`\lambda, \Lambda`, let $`r_0 > 0` be a radius at which the VMO modulus
satisfies $`\eta_a(16 r_0) \le \delta`, and let $`b`, $`c` be measurable with $`r_0 \|b\| \le B` and
$`r_0^2 |c| \le G` almost everywhere. Then every $`u \in W^{2,p}(\mathbb{R}^{n+1})` with
$`\sum_{ij} a_{ij} \partial_i \partial_j u + \langle b, \nabla u \rangle + c u = f \in L^p(\mathbb{R}^{n+1})`
almost everywhere satisfies

$`\|D^2u\|_{L^p} \le C (\|f\|_{L^p} + r_0^{-2} \|u\|_{L^p})`.

So the coefficients enter only through $`\lambda`, $`\Lambda`, the VMO modulus of $`a` and the
dimensionless bounds $`r_0 \|b\|_{\infty}` and $`r_0^2 \|c\|_{\infty}`. The theorem generalises
{name}`TauCeti.PDE.exists_norm_iteratedGradient_le_of_sum_mul_inner_eq_of_vmoModulus_le`: with
$`b = 0` and $`c = 0` it recovers that estimate with a larger constant. -/
theorem exists_norm_iteratedGradient_le_of_sum_mul_inner_add_inner_add_mul_eq_of_vmoModulus_le
    (hp : 1 < p) (hp_top : p ≠ ⊤) (lam Lam : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ B G : ℝ≥0, ∃ C : ℝ≥0,
      ∀ {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
        {b : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
        {c : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {r₀ : ℝ},
        LocallyIntegrable (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume →
        UniformlyEllipticOn univ a lam Lam → 0 < r₀ →
        vmoModulus (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume (16 * r₀) ≤
          ENNReal.ofReal δ →
        AEStronglyMeasurable b volume → (∀ᵐ x, r₀ * ‖b x‖ ≤ B) →
        AEStronglyMeasurable c volume → (∀ᵐ x, r₀ ^ 2 * |c x| ≤ G) →
      ∀ (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ⊤ p 2)
        (f : Lp ℝ p ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
          (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))))),
        (∀ᵐ x, ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
            EuclideanSpace.single j 1⟫_ℝ +
          ⟪b x, Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) x⟫_ℝ + c x * Wkp.value 2 u x = f x) →
        ‖Wkp.iteratedGradient 1 u‖ ≤ C * (‖f‖ + (r₀ ^ 2)⁻¹ * ‖Wkp.value 2 u‖) := by
  obtain ⟨C₀, δ, hδ, hC₀⟩ :=
    exists_norm_iteratedGradient_le_of_sum_mul_inner_eq_of_vmoModulus_le (n := n) hp hp_top lam Lam
  refine ⟨δ, hδ, fun B G => ?_⟩
  -- The interpolation inequality is applied with the step `r₀ ε`, where `C₀ B ε ≤ 1 / 2`.
  set ε : ℝ := (2 * C₀ * B + 1)⁻¹ with hε_def
  have hε : 0 < ε := by positivity
  have hCε : (C₀ : ℝ) * B * ε ≤ 1 / 2 := by
    rw [hε_def, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    linarith [mul_nonneg C₀.coe_nonneg B.coe_nonneg]
  set K : ℝ := B * (((n + 1 : ℕ) : ℝ) ^ 2 / ε) + G + 1
  have hK : 0 ≤ K := by positivity
  refine ⟨(2 * C₀ * (1 + K)).toNNReal,
    fun {a b c r₀} hloc hell hr₀ hη hb hbB hc hcG u f heq => ?_⟩
  rw [Real.coe_toNNReal _ (by positivity)]
  have hr₀2 : 0 < r₀ ^ 2 := by positivity
  -- Move the lower-order terms to the right side, with `‖b‖ ≤ r₀⁻¹ B` and `|c| ≤ r₀⁻² G`.
  obtain ⟨g, hg, hgf⟩ := Lp.exists_ae_eq_norm_le_of_add_inner_add_mul_ae_eq hb.restrict
    (ae_restrict_of_ae (hbB.mono fun _ hx => (le_inv_mul_iff₀ hr₀).2 hx)) hc.restrict
    (ae_restrict_of_ae (hcG.mono fun _ hx => (Real.norm_eq_abs _).trans_le
      ((le_inv_mul_iff₀ hr₀2).2 hx))) _ (Wkp.value 2 u) f (ae_restrict_of_ae heq)
  set D := ‖Wkp.iteratedGradient 1 u‖
  set U := ‖Wkp.value 2 u‖
  set V := ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖
  have hf : 0 ≤ ‖f‖ := norm_nonneg _
  -- The gradient term, by the interpolation inequality with step `r₀ ε`.
  have hV : r₀⁻¹ * B * V ≤ B * ε * D + B * (((n + 1 : ℕ) : ℝ) ^ 2 / ε) * (r₀ ^ 2)⁻¹ * U := by
    have hinterp := Wkp.norm_iteratedGradient_lowerOrder_le hp_top u (mul_pos hr₀ hε)
    rw [finrank_euclideanSpace_fin] at hinterp
    calc r₀⁻¹ * B * V ≤ r₀⁻¹ * B * (r₀ * ε * D + ((n + 1 : ℕ) : ℝ) ^ 2 / (r₀ * ε) * U) := by
          gcongr
      _ = _ := by field_simp
  -- Absorb the Hessian term `C₀ B ε D ≤ D / 2`.
  have hCBD : (C₀ : ℝ) * (B * ε * D) ≤ D / 2 := by
    have := mul_le_mul_of_nonneg_right hCε (norm_nonneg (Wkp.iteratedGradient 1 u))
    linarith
  have hD : D ≤ C₀ * (‖f‖ + K * ((r₀ ^ 2)⁻¹ * U)) + D / 2 := by
    calc D ≤ C₀ * (‖g‖ + (r₀ ^ 2)⁻¹ * U) :=
          hC₀ hloc hell hr₀ hη u g (hg.filter_mono Measure.ae_le_ae_restrict_coe_opens_top)
      _ ≤ C₀ * ((‖f‖ + (B * ε * D + B * (((n + 1 : ℕ) : ℝ) ^ 2 / ε) * (r₀ ^ 2)⁻¹ * U) +
          (r₀ ^ 2)⁻¹ * G * U) + (r₀ ^ 2)⁻¹ * U) := by
        gcongr
        exact hgf.trans (by gcongr)
      _ = C₀ * (‖f‖ + K * ((r₀ ^ 2)⁻¹ * U)) + C₀ * (B * ε * D) := by ring
      _ ≤ _ := by gcongr
  have hρU : 0 ≤ (r₀ ^ 2)⁻¹ * U := by positivity
  calc D ≤ 2 * C₀ * (‖f‖ + K * ((r₀ ^ 2)⁻¹ * U)) := by linarith
    _ ≤ 2 * C₀ * (1 + K) * (‖f‖ + (r₀ ^ 2)⁻¹ * U) := by
      rw [mul_assoc (2 * (C₀ : ℝ))]
      gcongr
      nlinarith [mul_nonneg hK hf]

/-- *The Calderón–Zygmund estimate in $`W^{2,p}(\mathbb{R}^{n+1})` for coefficients of vanishing
mean oscillation, with lower-order terms.* Let $`1 < p < \infty`, let {lean}`a` be a coefficient
matrix on $`\mathbb{R}^{n+1}`, uniformly elliptic with constants $`\lambda, \Lambda`, whose
operators $`a(x)` have vanishing mean oscillation, and let {lean}`b`, {lean}`c` be measurable with
$`\|b\| \le \beta` and $`|c| \le \gamma` almost everywhere. Then there is a constant $`C` such that
every $`u \in W^{2,p}(\mathbb{R}^{n+1})` with
$`\sum_{ij} a_{ij} \partial_i \partial_j u + \langle b, \nabla u \rangle + c u = f \in L^p(\mathbb{R}^{n+1})`
almost everywhere satisfies

$`\|D^2u\|_{L^p} \le C (\|f\|_{L^p} + \|u\|_{L^p})`.

The constant $`C` depends on {lean}`a` through a radius $`r_0` below which its mean oscillation is
small; the estimate in terms of the VMO modulus and $`r_0` is, in the TauCeti.PDE namespace,
{name}`exists_norm_iteratedGradient_le_of_sum_mul_inner_add_inner_add_mul_eq_of_vmoModulus_le`. -/
theorem exists_norm_iteratedGradient_le_of_sum_mul_inner_add_inner_add_mul_eq_of_memVMO
    (hp : 1 < p) (hp_top : p ≠ ⊤) {lam Lam : ℝ}
    {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hvmo : MemVMO (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume)
    (hell : UniformlyEllipticOn univ a lam Lam)
    {b : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    {c : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {β γ : ℝ} (hb : AEStronglyMeasurable b volume)
    (hbβ : ∀ᵐ x, ‖b x‖ ≤ β) (hc : AEStronglyMeasurable c volume) (hcγ : ∀ᵐ x, |c x| ≤ γ) :
    ∃ C : ℝ, ∀ (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ⊤ p 2)
      (f : Lp ℝ p ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
        (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))))),
      (∀ᵐ x, ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
          EuclideanSpace.single j 1⟫_ℝ +
        ⟪b x, Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) x⟫_ℝ + c x * Wkp.value 2 u x = f x) →
      ‖Wkp.iteratedGradient 1 u‖ ≤ C * (‖f‖ + ‖Wkp.value 2 u‖) := by
  obtain ⟨δ, hδ, hC⟩ :=
    exists_norm_iteratedGradient_le_of_sum_mul_inner_add_inner_add_mul_eq_of_vmoModulus_le
      (n := n) hp hp_top lam Lam
  obtain ⟨r₀, hr₀, hη⟩ := hvmo.exists_vmoModulus_mul_le (ENNReal.ofReal_pos.2 hδ)
    (by norm_num : (0 : ℝ) < 16)
  obtain ⟨C, hC⟩ := hC (r₀ * β).toNNReal (r₀ ^ 2 * γ).toNNReal
  refine ⟨C * max 1 (r₀ ^ 2)⁻¹, fun u f heq => ?_⟩
  refine (hC hvmo.memBMO.locallyIntegrable hell hr₀ hη hb (hbβ.mono fun _ hx => ?_) hc
    (hcγ.mono fun _ hx => ?_) u f heq).trans ?_
  · exact (mul_le_mul_of_nonneg_left hx hr₀.le).trans (Real.le_coe_toNNReal _)
  · exact (mul_le_mul_of_nonneg_left hx (by positivity)).trans (Real.le_coe_toNNReal _)
  · rw [mul_assoc]
    gcongr
    rw [mul_add]
    exact add_le_add (le_mul_of_one_le_left (norm_nonneg _) (le_max_left _ _))
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

end Estimate

end PDE

end TauCeti
