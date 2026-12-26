/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import TauCeti.Probability.OrnsteinUhlenbeck.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.MeanValue.PolynomialGrowth
import TauCeti.Analysis.SpecialFunctions.Pow.Bounds
import TauCeti.Probability.Distributions.Gaussian.Integrable
import scripts.DocRoles

set_option doc.verso true

/-!
# The gradient commutes with the Ornstein–Uhlenbeck semigroup

Let $`f` be a differentiable function on {forward_lean}`EuclideanSpace ℝ ι` whose derivative grows
at most polynomially, $`\|Df(x)\| \le C (1 + \|x\|)^m`. Then for every real time $`t` the function
$`P_t f` is differentiable, and its derivative is the average of $`Df` against the kernel, scaled by
$`e^{-t}`:

  $`D(P_t f)(x) = e^{-t} \int Df \, d(\operatorname{ouKernel}(t, x))`,
  $`\nabla (P_t f)(x) = e^{-t} \int \nabla f \, d(\operatorname{ouKernel}(t, x))`.

In coordinates, every directional derivative commutes with the semigroup up to the factor $`e^{-t}`:
$`D(P_t f)(x)(v) = e^{-t} P_t(Df(\cdot)(v))(x)`. For $`t \ge 0` this is the identity
$`\nabla P_t f = e^{-t} P_t \nabla f`, in which $`e^{-t}` damps the gradient; it is the source of
the gradient bounds behind the decay of variance and of entropy. For $`t < 0` the factor $`e^{-t}`
exceeds $`1`, and the identity is the chain rule for $`x \mapsto f (e^{-t} \cdot x)`.

The growth hypothesis makes $`f`, $`Df` and $`\nabla f` integrable against every kernel law
$`\operatorname{ouKernel}(t, x)`, so the integrals above are genuine averages.

## Main statements

* {forward}`TauCeti.Probability.hasFDerivAt_integral_ouKernel`: for $`g` differentiable with values
  in a separable Banach space and $`Dg` of polynomial growth,
  $`x \mapsto \int g \, d(\operatorname{ouKernel}(t, x))` has derivative
  $`e^{-t} \int Dg \, d(\operatorname{ouKernel}(t, x))`.
* {forward}`TauCeti.Probability.hasFDerivAt_ouSemigroup`: $`P_t f` has derivative
  $`e^{-t} \int Df \, d(\operatorname{ouKernel}(t, x))` at every $`x`.
* {forward}`TauCeti.Probability.differentiable_ouSemigroup`: $`P_t f` is differentiable.
* {forward}`TauCeti.Probability.fderiv_ouSemigroup`:
  $`D(P_t f)(x) = e^{-t} \int Df \, d(\operatorname{ouKernel}(t, x))`.
* {forward}`TauCeti.Probability.hasGradientAt_ouSemigroup`,
  {forward}`TauCeti.Probability.gradient_ouSemigroup`:
  $`\nabla (P_t f)(x) = e^{-t} \int \nabla f \, d(\operatorname{ouKernel}(t, x))`.
* {forward}`TauCeti.Probability.fderiv_ouSemigroup_apply`:
  $`D(P_t f)(x)(v) = e^{-t} P_t(Df(\cdot)(v))(x)`.

## References

* R. van Handel, _Probability in High Dimension_, APC 550 lecture notes, Princeton University
  (2016), proof of Theorem 2.25.
-/

public section

open MeasureTheory ProbabilityTheory Metric
open scoped Gradient RealInnerProductSpace

namespace TauCeti.Probability

variable {ι : Type*} [Fintype ι]

/-- *Differentiation under the Ornstein–Uhlenbeck kernel.* If {lean}`g` is differentiable, with
values in a separable Banach space, and $`\|Dg(x)\| \le C (1 + \|x\|)^m` for every {lean}`x`, then
for every real time {lean}`t` the function $`x \mapsto \int g \, d(\operatorname{ouKernel}(t, x))`
has derivative $`e^{-t} \int Dg \, d(\operatorname{ouKernel}(t, x))` at {lean}`x`. Allowing vector
values lets this apply to $`Df` as well as to $`f`. -/
theorem hasFDerivAt_integral_ouKernel {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] [SecondCountableTopology F] {g : EuclideanSpace ℝ ι → F}
    (hg : Differentiable ℝ g) {C : ℝ} {m : ℕ} (hg' : ∀ x, ‖fderiv ℝ g x‖ ≤ C * (1 + ‖x‖) ^ m)
    (t : ℝ) (x : EuclideanSpace ℝ ι) :
    HasFDerivAt (fun x ↦ ∫ y, g y ∂ouKernel t x)
      (Real.exp (-t) • ∫ y, fderiv ℝ g y ∂ouKernel t x) x := by
  set γ := stdGaussian (EuclideanSpace ℝ ι)
  set ρ := Real.exp (-t)
  set σ := √(1 - Real.exp (-2 * t))
  have hρ : 0 ≤ ρ := (Real.exp_pos _).le
  set K := 1 + ρ * (‖x‖ + 1) + σ
  -- Mehler's substitution `z ↦ ρ • x + σ • z` has the Gaussian law `ouKernel t x`.
  have hφ : HasGaussianLaw (fun z ↦ ρ • x + σ • z) γ := by
    have : IsGaussian (γ.map fun z ↦ ρ • x + σ • z) := ouKernel_apply_eq_map t x ▸ inferInstance
    exact IsGaussian.hasGaussianLaw (by fun_prop)
  -- Near `x`, the substitution `z ↦ ρ • y + σ • z` grows at most linearly in `z`, uniformly in
  -- `y`, so the polynomial bound on `Dg` along it becomes one in `z`.
  have hbound (z y : EuclideanSpace ℝ ι) (hy : y ∈ ball x 1) :
      ‖ρ • fderiv ℝ g (ρ • y + σ • z)‖ ≤ ρ * (C * (K ^ m * (1 + ‖z‖) ^ m)) := by
    have hC : 0 ≤ C := by simpa using (norm_nonneg _).trans (hg' 0)
    have hy' : ‖y‖ ≤ ‖x‖ + 1 := by
      rw [mem_ball, dist_eq_norm] at hy
      linarith [norm_le_norm_add_norm_sub' y x]
    rw [norm_smul, Real.norm_of_nonneg hρ, ← mul_pow]
    refine mul_le_mul_of_nonneg_left ((hg' _).trans ?_) hρ
    gcongr
    exact one_add_norm_smul_add_smul_le (Real.norm_of_nonneg hρ).le
      (Real.norm_of_nonneg (Real.sqrt_nonneg _)).le hy' z
  have h := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := γ)
    (F := fun y z ↦ g (ρ • y + σ • z)) (F' := fun y z ↦ ρ • fderiv ℝ g (ρ • y + σ • z))
    (bound := fun z ↦ ρ * (C * (K ^ m * (1 + ‖z‖) ^ m))) (ball_mem_nhds x one_pos)
    (.of_forall fun y ↦ (hg.continuous.comp (by fun_prop)).aestronglyMeasurable)
    (memLp_one_iff_integrable.1 (hφ.memLp_comp_of_norm_le (g := g)
      (hg.continuous.comp (by fun_prop)).aestronglyMeasurable
      (hg.norm_le_mul_one_add_norm_pow_succ hg') ENNReal.one_ne_top))
    (((measurable_fderiv ℝ g).comp (by fun_prop)).const_smul ρ).aestronglyMeasurable
    (.of_forall hbound)
    ((((IsGaussian.integrable_one_add_norm_pow m).const_mul _).const_mul _).const_mul _)
    (.of_forall fun z y _ ↦ by
      have h := (hg (ρ • y + σ • z)).hasFDerivAt.comp y
        (((hasFDerivAt_id y).const_smul ρ).add_const (σ • z))
      rwa [ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id] at h)
  have hfun : (fun y ↦ ∫ z, g (ρ • y + σ • z) ∂γ) = fun y ↦ ∫ y', g y' ∂ouKernel t y :=
    funext fun y ↦ (integral_ouKernel_eq_integral_stdGaussian t g y).symm
  rwa [hfun, integral_smul, ← integral_ouKernel_eq_integral_stdGaussian] at h

/-- *The derivative of the Ornstein–Uhlenbeck semigroup.* If {lean}`f` is differentiable and
$`\|Df(x)\| \le C (1 + \|x\|)^m` for every {lean}`x`, then for every real time {lean}`t` the
function $`P_t f` has derivative $`e^{-t} \int Df \, d(\operatorname{ouKernel}(t, x))` at {lean}`x`.
-/
theorem hasFDerivAt_ouSemigroup {f : EuclideanSpace ℝ ι → ℝ} (hf : Differentiable ℝ f)
    {C : ℝ} {m : ℕ} (hf' : ∀ x, ‖fderiv ℝ f x‖ ≤ C * (1 + ‖x‖) ^ m) (t : ℝ)
    (x : EuclideanSpace ℝ ι) :
    HasFDerivAt (ouSemigroup t f) (Real.exp (-t) • ∫ y, fderiv ℝ f y ∂ouKernel t x) x := by
  rw [show ouSemigroup t f = fun x ↦ ∫ y, f y ∂ouKernel t x from funext (ouSemigroup_def t f)]
  exact hasFDerivAt_integral_ouKernel hf hf' t x

/-- If {lean}`f` is differentiable with derivative of at most polynomial growth, then $`P_t f` is
differentiable for every real time {lean}`t`. -/
theorem differentiable_ouSemigroup {f : EuclideanSpace ℝ ι → ℝ} (hf : Differentiable ℝ f)
    {C : ℝ} {m : ℕ} (hf' : ∀ x, ‖fderiv ℝ f x‖ ≤ C * (1 + ‖x‖) ^ m) (t : ℝ) :
    Differentiable ℝ (ouSemigroup t f) :=
  fun x ↦ (hasFDerivAt_ouSemigroup hf hf' t x).differentiableAt

/-- *The derivative commutes with the Ornstein–Uhlenbeck semigroup.* If {lean}`f` is differentiable
and $`\|Df(x)\| \le C (1 + \|x\|)^m` for every {lean}`x`, then for every real time {lean}`t`,
$`D(P_t f)(x) = e^{-t} \int Df \, d(\operatorname{ouKernel}(t, x))` as continuous linear maps. -/
theorem fderiv_ouSemigroup {f : EuclideanSpace ℝ ι → ℝ} (hf : Differentiable ℝ f)
    {C : ℝ} {m : ℕ} (hf' : ∀ x, ‖fderiv ℝ f x‖ ≤ C * (1 + ‖x‖) ^ m) (t : ℝ)
    (x : EuclideanSpace ℝ ι) :
    fderiv ℝ (ouSemigroup t f) x = Real.exp (-t) • ∫ y, fderiv ℝ f y ∂ouKernel t x :=
  (hasFDerivAt_ouSemigroup hf hf' t x).fderiv

/-- *The gradient of the Ornstein–Uhlenbeck semigroup.* If {lean}`f` is differentiable and
$`\|Df(x)\| \le C (1 + \|x\|)^m` for every {lean}`x`, then for every real time {lean}`t` the
function $`P_t f` has gradient $`e^{-t} \int \nabla f \, d(\operatorname{ouKernel}(t, x))` at
{lean}`x`. -/
theorem hasGradientAt_ouSemigroup {f : EuclideanSpace ℝ ι → ℝ} (hf : Differentiable ℝ f)
    {C : ℝ} {m : ℕ} (hf' : ∀ x, ‖fderiv ℝ f x‖ ≤ C * (1 + ‖x‖) ^ m) (t : ℝ)
    (x : EuclideanSpace ℝ ι) :
    HasGradientAt (ouSemigroup t f) (Real.exp (-t) • ∫ y, ∇ f y ∂ouKernel t x) x := by
  -- `∇ f` has polynomial growth, so it is integrable for the Gaussian law `ouKernel t x`.
  have hint : Integrable (∇ f) (ouKernel t x) :=
    memLp_one_iff_integrable.1 (IsGaussian.hasGaussianLaw_id.memLp_comp_of_norm_le
      (g := ∇ f) (measurable_gradient f).aestronglyMeasurable
      (fun y ↦ (norm_gradient_eq_norm_fderiv f y).trans_le (hf' y)) ENNReal.one_ne_top)
  -- Over `ℝ`, the Riesz map `toDual` agrees with `innerSL`, which commutes with the integral.
  have hdual (v : EuclideanSpace ℝ ι) : InnerProductSpace.toDual ℝ _ v = innerSL ℝ v := by
    ext; simp only [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply]
  rw [hasGradientAt_iff_hasFDerivAt, hdual, map_smul, ← (innerSL ℝ).integral_comp_comm hint]
  simp_rw [← hdual, toDual_gradient]
  exact hasFDerivAt_ouSemigroup hf hf' t x

/-- *The gradient commutes with the Ornstein–Uhlenbeck semigroup.* If {lean}`f` is differentiable
and $`\|Df(x)\| \le C (1 + \|x\|)^m` for every {lean}`x`, then for every real time {lean}`t`,
$`\nabla (P_t f)(x) = e^{-t} \int \nabla f \, d(\operatorname{ouKernel}(t, x))`. -/
theorem gradient_ouSemigroup {f : EuclideanSpace ℝ ι → ℝ} (hf : Differentiable ℝ f)
    {C : ℝ} {m : ℕ} (hf' : ∀ x, ‖fderiv ℝ f x‖ ≤ C * (1 + ‖x‖) ^ m) (t : ℝ)
    (x : EuclideanSpace ℝ ι) :
    ∇ (ouSemigroup t f) x = Real.exp (-t) • ∫ y, ∇ f y ∂ouKernel t x :=
  (hasGradientAt_ouSemigroup hf hf' t x).gradient

/-- *Directional derivatives commute with the Ornstein–Uhlenbeck semigroup.* If {lean}`f` is
differentiable and $`\|Df(x)\| \le C (1 + \|x\|)^m` for every {lean}`x`, then for every real time
{lean}`t` and every direction {lean}`v`, $`D(P_t f)(x)(v) = e^{-t} P_t(Df(\cdot)(v))(x)`. -/
theorem fderiv_ouSemigroup_apply {f : EuclideanSpace ℝ ι → ℝ} (hf : Differentiable ℝ f)
    {C : ℝ} {m : ℕ} (hf' : ∀ x, ‖fderiv ℝ f x‖ ≤ C * (1 + ‖x‖) ^ m) (t : ℝ)
    (x v : EuclideanSpace ℝ ι) :
    fderiv ℝ (ouSemigroup t f) x v =
      Real.exp (-t) * ouSemigroup t (fun y ↦ fderiv ℝ f y v) x := by
  -- `Df` has polynomial growth, so it is integrable for the Gaussian law `ouKernel t x`.
  have hint : Integrable (fderiv ℝ f) (ouKernel t x) :=
    memLp_one_iff_integrable.1 (IsGaussian.hasGaussianLaw_id.memLp_comp_of_norm_le
      (g := fderiv ℝ f) (measurable_fderiv ℝ f).aestronglyMeasurable hf' ENNReal.one_ne_top)
  rw [fderiv_ouSemigroup hf hf' t x, smul_apply,
    ContinuousLinearMap.integral_apply hint, ouSemigroup_def, smul_eq_mul]

end TauCeti.Probability
