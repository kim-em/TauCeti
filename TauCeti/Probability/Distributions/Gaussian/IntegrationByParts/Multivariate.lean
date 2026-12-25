/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
public import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Basic
public import TauCeti.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import TauCeti.Analysis.Calculus.LineDeriv.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Gaussian.Independence
import TauCeti.Probability.Distributions.Gaussian.MixedMoments
import scripts.DocRoles

set_option doc.verso true

/-!
# Multivariate Gaussian integration by parts

If $`X` is a Gaussian random vector, $`L` a continuous linear functional and $`f` a differentiable
test function, then $`\mathbb{E}[(L X - \mathbb{E}[L X]) \cdot f X] = \mathbb{E}[f' X c]`, where
$`c` is the covariance vector of $`L`: the vector with $`L' c = \operatorname{cov}[L' X, L X]` for
every continuous linear functional $`L'`. In coordinates this is the identity
$`\mathbb{E}[(X k - \mathbb{E}[X k]) \cdot f X] = \sum_l \operatorname{cov}[X k, X l] \cdot \mathbb{E}[\partial_l f X]`
of Anderson, Guionnet and Zeitouni, used to differentiate expectations of functions of Gaussian
matrices and, for a covariance $`v \cdot 1`, as Stein's identity in estimation theory.

The covariance may be singular. In the functional form the only integrability hypotheses are those
of the two sides. The coordinate forms for a general covariance assume integrability of the centered
side and of every partial derivative $`\partial_l f X`; the isotropic forms for $`N(\theta, v I)`
assume integrability of the centered side and of the $`i`-th partial derivative only. For
independent Gaussian coordinates with possibly different variances, differentiability along the
selected coordinate suffices, with the same two integrability conditions.

## Main results

* {forward}`ProbabilityTheory.HasGaussianLaw.integral_dual_sub_smul_eq_integral_fderiv`: integration
  by parts along a continuous linear functional, for a Gaussian random vector in a separable Banach
  space and a test function with values in a Banach space.
* {forward}`ProbabilityTheory.HasGaussianLaw.integral_repr_sub_smul_eq_sum_covariance_smul_integral_fderiv`:
  the coordinate form with respect to a finite basis.
* {forward}`ProbabilityTheory.HasGaussianLaw.integral_sub_smul_eq_sum_covariance_smul_integral_fderiv`:
  the coordinate form for a jointly Gaussian finite family of real random variables.
* {forward}`TauCeti.Probability.integral_sub_smul_eq_sum_smul_integral_fderiv_multivariateGaussian`:
  the coordinate form for $`\operatorname{multivariateGaussian}(m, S)`.
* {forward}`TauCeti.Probability.integral_apply_sub_smul_eq_smul_integral_lineDeriv_pi_gaussianReal`:
  integration by parts for the product {name (full := MeasureTheory.Measure.pi)}`Measure.pi` of
  the laws {name (full := ProbabilityTheory.gaussianReal)}`gaussianReal` $`(m_j, v_j)`, assuming
  {name}`LineDifferentiableAt` everywhere along the basis vector {name}`Pi.single` $`i\ 1` and
  integrability of the centered product and that directional derivative.
* {forward}`TauCeti.Probability.integral_sub_mul_eq_mul_integral_fderiv_multivariateGaussian`:
  Stein's identity $`E[(X_i - \theta_i) f(X)] = v E[\partial_i f(X)]` for $`X \sim N(\theta, v I)`,
  $`v \ge 0`, and a differentiable real $`f` such that $`(x_i - \theta_i) f` and the partial
  derivative $`\partial_i f` are integrable.
* {forward}`TauCeti.Probability.gaussian_integration_by_parts`: the same identity
  $`E[(X_i - \theta_i) g_i(X)] = v E[\partial_i g_i(X)]` for the coordinates of a differentiable
  $`L^2` vector field $`g` whose diagonal partial derivative $`\partial_i g_i` is integrable; the
  integrability of $`(x_i - \theta_i) g_i(x)` is
  {name}`TauCeti.Probability.integrable_sub_mul_apply_of_memLp` from
  {module}`TauCeti.Probability.Distributions.Gaussian.Multivariate`.
* {forward}`TauCeti.Probability.integral_fderiv_sub_eq_mul_integral_laplacian_multivariateGaussian`:
  Stein's identity in Laplacian form, $`E[Df(X) (X - \theta)] = v E[\Delta f(X)]` for
  $`X \sim N(\theta, v I)`, the sum over the coordinates of Stein's identity applied to the partial
  derivatives $`\partial_i f`.

## Implementation notes

When $`L c \ne 0`, put $`u = (L c)^{-1} \cdot c`. Then $`X = (X - L X \cdot u) + L X \cdot u`, and
the two summands are uncorrelated, hence independent since they are jointly Gaussian. Conditionally
on the first summand, the identity is the one-dimensional Gaussian integration by parts in the real
variable $`L X`, and Fubini's theorem on the product law reassembles it. When $`L c = 0` the
variable $`L X` is almost surely constant and $`c = 0`, so both sides vanish.

The isotropic identities are the functional form for the coordinate functional $`x \mapsto x i`,
whose covariance vector under $`N(\theta, v I)` is $`v \cdot e_i`. Only the derivative along $`e_i`
enters, which is why they need no integrability of the other partial derivatives. The basis form and
the isotropic forms share the computation of that covariance vector,
{forward}`ProbabilityTheory.HasGaussianLaw.apply_sum_covariance_smul_eq_covariance`.

## References

* G. W. Anderson, A. Guionnet, O. Zeitouni, _An Introduction to Random Matrices_, Lemma 2.4.5.
* C. Stein, _Estimation of the mean of a multivariate normal distribution_, Ann. Statist. 9
  (1981), Lemma 2.
* M. J. Schervish, _Theory of Statistics_, Springer, 1995, Lemmas 3.51–3.52, pp. 163–164.

The isotropic Stein identities are adapted from the lean-CKSD project
({url}`https://github.com/bjbraams/lean-CKSD`), file
[CKSD/Inference/Gaussian.lean](https://github.com/bjbraams/lean-CKSD/blob/main/CKSD/Inference/Gaussian.lean).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace ProbabilityTheory.HasGaussianLaw

variable {Ω E F : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {X : Ω → E}

/-- The nondegenerate case of {forward}`integral_dual_sub_smul_eq_integral_fderiv`. -/
private theorem integral_dual_sub_smul_eq_integral_fderiv_of_ne_zero [CompleteSpace E]
    [SecondCountableTopology E]
    (hX : HasGaussianLaw X P) (L : StrongDual ℝ E) {c : E}
    (hc : ∀ L' : StrongDual ℝ E, L' c = cov[fun ω ↦ L' (X ω), fun ω ↦ L (X ω); P])
    (hLc : L c ≠ 0) (f : E → F) (hf : Differentiable ℝ f)
    (hxf : Integrable (fun ω ↦ (L (X ω) - ∫ ω', L (X ω') ∂P) • f (X ω)) P)
    (hdf : Integrable (fun ω ↦ fderiv ℝ f (X ω) c) P) :
    ∫ ω, (L (X ω) - ∫ ω', L (X ω') ∂P) • f (X ω) ∂P = ∫ ω, fderiv ℝ f (X ω) c ∂P := by
  have := hX.isProbabilityMeasure
  set a := ∫ ω, L (X ω) ∂P
  set u : E := (L c)⁻¹ • c with hu
  have hcu : c = L c • u := by rw [hu, smul_smul, mul_inv_cancel₀ hLc, one_smul]
  -- The law of `L X` is `gaussianReal a v` with `v = L c`.
  set v : ℝ≥0 := Var[fun ω ↦ L (X ω); P].toNNReal
  have hv : (v : ℝ) = L c := by
    rw [Real.coe_toNNReal _ (variance_nonneg _ _), ← covariance_self (by fun_prop), ← hc]
  have hlaw : P.map (fun ω ↦ L (X ω)) = gaussianReal a v := (hX.map_fun L).map_eq_gaussianReal
  -- The joint law of the two independent summands of `X = (X - L X • u) + L X • u` is a product.
  set φ : Ω → E × ℝ := fun ω ↦ (X ω - L (X ω) • u, L (X ω))
  have hφ : AEMeasurable φ P := by fun_prop
  have hprod : P.map φ = (P.map fun ω ↦ X ω - L (X ω) • u).prod (gaussianReal a v) := by
    rw [← hlaw]
    exact (indepFun_iff_map_prod_eq_prod_map_map (by fun_prop) (by fun_prop)).1
      (hX.indepFun_sub_smul_of_covariance L hc hLc)
  -- The test function along the line through `y` in direction `u`, and its derivative.
  set g : E → ℝ → F := fun y s ↦ f (y + s • u)
  have hg : Continuous (Function.uncurry g) := hf.continuous.comp (by fun_prop)
  have hderiv (y : E) (s : ℝ) : deriv (g y) s = fderiv ℝ f (y + s • u) u := by
    have h := ((hasDerivAt_id s).smul_const u).const_add y
    simpa [g, Function.comp_def] using ((hf _).hasFDerivAt.comp_hasDerivAt s h).deriv
  set H₁ : E × ℝ → F := fun p ↦ (p.2 - a) • g p.1 p.2
  set H₂ : E × ℝ → F := fun p ↦ L c • deriv (g p.1) p.2
  have hH₁ : AEStronglyMeasurable H₁ (P.map φ) :=
    ((continuous_snd.sub continuous_const).smul hg).aestronglyMeasurable
  have hH₂ : AEStronglyMeasurable H₂ (P.map φ) :=
    ((stronglyMeasurable_deriv_with_param hg).const_smul _).aestronglyMeasurable
  have hφ₁ (ω : Ω) : H₁ (φ ω) = (L (X ω) - a) • f (X ω) := by simp [H₁, g, φ]
  have hφ₂ (ω : Ω) : H₂ (φ ω) = fderiv ℝ f (X ω) c := by
    simp only [H₂, φ, hderiv, sub_add_cancel]
    rw [← map_smul, ← hcu]
  -- Transport both sides to the product law.
  have hi₁ : Integrable H₁ (P.map φ) := by
    rw [integrable_map_measure hH₁ hφ, Function.comp_def]
    simpa only [hφ₁] using hxf
  have hi₂ : Integrable H₂ (P.map φ) := by
    rw [integrable_map_measure hH₂ hφ, Function.comp_def]
    simpa only [hφ₂] using hdf
  simp only [← hφ₁, ← hφ₂]
  rw [← integral_map hφ hH₁, ← integral_map hφ hH₂, hprod]
  rw [hprod] at hi₁ hi₂
  rw [integral_smul, ← hv]
  exact TauCeti.Probability.integral_prod_gaussianReal_sub_smul_eq_smul_integral_deriv a v g
    (fun y s ↦ (hf _).comp s ((differentiableAt_id.smul_const u).const_add y)) hi₁
    ((integrable_smul_iff hLc _).1 hi₂)

/-- *Multivariate Gaussian integration by parts.* Let {lean}`X` be a Gaussian random vector,
{lean}`L` a continuous linear functional and {lean}`c` the covariance vector of {lean}`L`,
characterized by $`L' c = \operatorname{cov}[L' X, L X]` for every continuous linear functional
$`L'`. For a differentiable test function {lean}`f` such that both sides are integrable,
$`\mathbb{E}[(L X - \mathbb{E}[L X]) \cdot f X] = \mathbb{E}[f' X c]`. The covariance of {lean}`X`
may be singular. -/
theorem integral_dual_sub_smul_eq_integral_fderiv [CompleteSpace E] [SecondCountableTopology E]
    (hX : HasGaussianLaw X P) (L : StrongDual ℝ E) {c : E}
    (hc : ∀ L' : StrongDual ℝ E, L' c = cov[fun ω ↦ L' (X ω), fun ω ↦ L (X ω); P])
    (f : E → F) (hf : Differentiable ℝ f)
    (hxf : Integrable (fun ω ↦ (L (X ω) - ∫ ω', L (X ω') ∂P) • f (X ω)) P)
    (hdf : Integrable (fun ω ↦ fderiv ℝ f (X ω) c) P) :
    ∫ ω, (L (X ω) - ∫ ω', L (X ω') ∂P) • f (X ω) ∂P = ∫ ω, fderiv ℝ f (X ω) c ∂P := by
  rcases ne_or_eq (L c) 0 with hLc | hLc
  · exact integral_dual_sub_smul_eq_integral_fderiv_of_ne_zero hX L hc hLc f hf hxf hdf
  -- If `L c = 0`, then `L X` is almost surely constant and `c = 0`.
  have := hX.isProbabilityMeasure
  have hvar : Var[fun ω ↦ L (X ω); P] = 0 := by
    rw [← covariance_self (by fun_prop), ← hc, hLc]
  have hae := ae_eq_integral_of_variance_eq_zero (hX.map_fun L).memLp_two hvar
  have hc0 : c = 0 := by
    refine SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ) fun L' ↦ ?_
    rw [hc, covariance]
    refine integral_eq_zero_of_ae (hae.mono fun ω hω ↦ ?_)
    simp [hω]
  rw [hc0, integral_eq_zero_of_ae (hae.mono fun ω hω ↦ by simp [hω])]
  simp

/-- The covariance vector of the {lean}`k`-th coordinate of a Gaussian random vector {lean}`X` in a
finite basis {lean}`b` is $`\sum_l \operatorname{cov}[X l, X k] \cdot b l`: every continuous linear
functional {lean}`L'` takes it to $`\operatorname{cov}[L' X, X k]`. -/
theorem apply_sum_covariance_smul_eq_covariance {ι : Type*} [Fintype ι]
    (hX : HasGaussianLaw X P) (b : Module.Basis ι ℝ E) (k : ι) (L' : StrongDual ℝ E) :
    L' (∑ l, cov[fun ω ↦ b.repr (X ω) l, fun ω ↦ b.repr (X ω) k; P] • b l) =
      cov[fun ω ↦ L' (X ω), fun ω ↦ b.repr (X ω) k; P] := by
  have := hX.isProbabilityMeasure
  have : FiniteDimensional ℝ E := b.finiteDimensional_of_finite
  have hmem (l : ι) : MemLp (fun ω ↦ b.repr (X ω) l) 2 P :=
    (hX.map_fun (LinearMap.toContinuousLinearMap (b.coord l))).memLp_two
  have hL' : (fun ω ↦ L' (X ω)) = fun ω ↦ ∑ l, b.repr (X ω) l * L' (b l) := by
    ext ω
    conv_lhs => rw [← b.sum_repr (X ω)]
    simp only [map_sum, map_smul, smul_eq_mul]
  simp only [hL', map_sum, map_smul, smul_eq_mul]
  rw [covariance_fun_sum_left (fun l ↦ (hmem l).mul_const _) (hmem k)]
  simp only [covariance_mul_const_left]

/-- *Multivariate Gaussian integration by parts in a basis.* If {lean}`X` is a Gaussian random
vector and {lean}`b` a finite basis, then for a differentiable test function {lean}`f` such that
$`(X k - \mathbb{E}[X k]) \cdot f X` and each $`\partial_l f X` are integrable,
$`\mathbb{E}[(X k - \mathbb{E}[X k]) \cdot f X] = \sum_l \operatorname{cov}[X k, X l] \cdot \mathbb{E}[\partial_l f X]`,
where $`X k` is the {lean}`k`-th coordinate of {lean}`X` and $`\partial_l f` the derivative of
{lean}`f` in the direction of $`b l`. The covariance may be singular. -/
theorem integral_repr_sub_smul_eq_sum_covariance_smul_integral_fderiv {ι : Type*} [Fintype ι]
    (hX : HasGaussianLaw X P) (b : Module.Basis ι ℝ E) (f : E → F) (hf : Differentiable ℝ f)
    (k : ι) (hxf : Integrable (fun ω ↦ (b.repr (X ω) k - ∫ ω', b.repr (X ω') k ∂P) • f (X ω)) P)
    (hdf : ∀ l, Integrable (fun ω ↦ fderiv ℝ f (X ω) (b l)) P) :
    ∫ ω, (b.repr (X ω) k - ∫ ω', b.repr (X ω') k ∂P) • f (X ω) ∂P =
      ∑ l, cov[fun ω ↦ b.repr (X ω) k, fun ω ↦ b.repr (X ω) l; P] •
        ∫ ω, fderiv ℝ f (X ω) (b l) ∂P := by
  have := hX.isProbabilityMeasure
  have : FiniteDimensional ℝ E := b.finiteDimensional_of_finite
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have : SecondCountableTopology E := inferInstance
  let C (l : ι) : StrongDual ℝ E := LinearMap.toContinuousLinearMap (b.coord l)
  have hC (l : ι) (x : E) : C l x = b.repr x l := by simp [C]
  set c : E := ∑ l, cov[fun ω ↦ b.repr (X ω) l, fun ω ↦ b.repr (X ω) k; P] • b l
  have hc (L' : StrongDual ℝ E) :
      L' c = cov[fun ω ↦ L' (X ω), fun ω ↦ C k (X ω); P] := by
    simpa only [hC] using hX.apply_sum_covariance_smul_eq_covariance b k L'
  have hdc : Integrable (fun ω ↦ fderiv ℝ f (X ω) c) P := by
    simp only [c, map_sum, map_smul]
    exact integrable_finsetSum _ fun l _ ↦ (hdf l).smul _
  have h := integral_dual_sub_smul_eq_integral_fderiv hX (C k) hc f hf hxf hdc
  simp only [hC] at h
  rw [h]
  simp only [c, map_sum, map_smul]
  rw [integral_finsetSum]
  · simp [integral_smul, covariance_comm]
  · exact fun l _ ↦ (hdf l).smul _

/-- *Multivariate Gaussian integration by parts in coordinates.* If the finite family of real random
variables $`X \omega k` is jointly Gaussian, then for a differentiable test function {lean}`f` such
that $`(X k - \mathbb{E}[X k]) \cdot f X` and each $`\partial_l f X` are integrable,
$`\mathbb{E}[(X k - \mathbb{E}[X k]) \cdot f X] = \sum_l \operatorname{cov}[X k, X l] \cdot \mathbb{E}[\partial_l f X]`.
The covariance may be singular. -/
theorem integral_sub_smul_eq_sum_covariance_smul_integral_fderiv {ι : Type*} [Fintype ι]
    [DecidableEq ι] {X : Ω → ι → ℝ} (hX : HasGaussianLaw X P) (f : (ι → ℝ) → F)
    (hf : Differentiable ℝ f) (k : ι)
    (hxf : Integrable (fun ω ↦ (X ω k - ∫ ω', X ω' k ∂P) • f (X ω)) P)
    (hdf : ∀ l, Integrable (fun ω ↦ fderiv ℝ f (X ω) (Pi.single l 1)) P) :
    ∫ ω, (X ω k - ∫ ω', X ω' k ∂P) • f (X ω) ∂P =
      ∑ l, cov[fun ω ↦ X ω k, fun ω ↦ X ω l; P] •
        ∫ ω, fderiv ℝ f (X ω) (Pi.single l 1) ∂P := by
  simpa using hX.integral_repr_sub_smul_eq_sum_covariance_smul_integral_fderiv
    (Pi.basisFun ℝ ι) f hf k (by simpa using hxf) (by simpa using hdf)

end ProbabilityTheory.HasGaussianLaw

namespace TauCeti.Probability

/-- Gaussian integration by parts in one coordinate of a product of real Gaussian laws.
The test function only needs to be differentiable along that coordinate, with integrable
partial derivative and integrable centered product. -/
theorem integral_apply_sub_smul_eq_smul_integral_lineDeriv_pi_gaussianReal {ι E : Type*}
    [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : ι → ℝ) (v : ι → ℝ≥0) {f : (ι → ℝ) → E} (i : ι)
    (hf : ∀ x, LineDifferentiableAt ℝ f x (Pi.single i 1))
    (hxf : Integrable (fun x ↦ (x i - m i) • f x) (Measure.pi fun j ↦ gaussianReal (m j) (v j)))
    (hdf : Integrable (fun x ↦ lineDeriv ℝ f x (Pi.single i 1))
      (Measure.pi fun j ↦ gaussianReal (m j) (v j))) :
    (∫ x, (x i - m i) • f x ∂(Measure.pi fun j ↦ gaussianReal (m j) (v j))) =
      (v i : ℝ) • ∫ x, lineDeriv ℝ f x (Pi.single i 1)
        ∂(Measure.pi fun j ↦ gaussianReal (m j) (v j)) := by
  by_cases hE : CompleteSpace E; swap
  · simp [integral_of_not_completeSpace hE]
  let μ j := gaussianReal (m j) (v j)
  let update (p : (ι → ℝ) × ℝ) := Function.update p.1 i p.2
  have hmp : MeasurePreserving update ((Measure.pi μ).prod (μ i)) (Measure.pi μ) :=
    measurePreserving_update_prod_pi μ i
  have hd (x : ι → ℝ) (t : ℝ) :
      HasDerivAt (fun y ↦ f (Function.update x i y))
        (lineDeriv ℝ f (Function.update x i t) (Pi.single i 1)) t := by
    simpa only [Function.update_self, Function.update_idem] using
      (hf (Function.update x i t)).hasLineDerivAt.hasDerivAt_update
  have hh := integral_prod_gaussianReal_sub_smul_eq_smul_integral_deriv
    (ν := Measure.pi μ) (m i) (v i) (fun x t ↦ f (Function.update x i t))
    (fun x t ↦ (hd x t).differentiableAt)
    (by simpa [update, Function.comp_def] using hmp.integrable_comp_of_integrable hxf)
    (by simpa only [(hd _ _).deriv, update, Function.comp_def] using
      hmp.integrable_comp_of_integrable hdf)
  rw [← hmp.hasLaw.integral_comp hxf.aestronglyMeasurable,
    ← hmp.hasLaw.integral_comp hdf.aestronglyMeasurable]
  simpa [update, Function.comp_def, (hd _ _).deriv] using hh

/-- *Gaussian integration by parts for a multivariate Gaussian.* For a positive-semidefinite
covariance matrix {lean}`S` and a differentiable test function {lean}`f` such that
$`(x i - m i) \cdot f x` and every partial derivative $`\partial_j f` are integrable under
$`N(m, S)`,
$`\int (x i - m i) \cdot f x \, \partial N(m, S) = \sum_j S i j \cdot \int \partial_j f x \, \partial N(m, S)`.
Under these hypotheses, for $`S = v \cdot 1` this gives Stein's identity
$`\mathbb{E}[(X i - m i) \cdot f X] = v \cdot \mathbb{E}[\partial_i f X]`. -/
theorem integral_sub_smul_eq_sum_smul_integral_fderiv_multivariateGaussian {ι F : Type*}
    [Fintype ι] [DecidableEq ι] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (f : EuclideanSpace ℝ ι → F) (hf : Differentiable ℝ f) (i : ι)
    (hxf : Integrable (fun x ↦ (x i - m i) • f x) (multivariateGaussian m S))
    (hdf : ∀ j, Integrable (fun x ↦ fderiv ℝ f x (EuclideanSpace.single j 1))
      (multivariateGaussian m S)) :
    ∫ x, (x i - m i) • f x ∂multivariateGaussian m S =
      ∑ j, S i j • ∫ x, fderiv ℝ f x (EuclideanSpace.single j 1) ∂multivariateGaussian m S := by
  have hX := IsGaussian.hasGaussianLaw_id (μ := multivariateGaussian m S)
  have h := hX.integral_repr_sub_smul_eq_sum_covariance_smul_integral_fderiv
    (EuclideanSpace.basisFun ι ℝ).toBasis f hf i (by simpa using hxf) (by simpa using hdf)
  simpa [covariance_eval_multivariateGaussian hS] using h

open scoped RealInnerProductSpace in
/-- *Gaussian integration by parts along a direction.* For a standard Gaussian vector $`X`, a
vector {lean}`v` and a differentiable {lean}`F` such that both sides are integrable,
$`E[\langle v, X \rangle F(X)] = E[F'(X) v]`. -/
theorem integral_inner_smul_stdGaussian {E V : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (v : E) {F : E → V} (hF : Differentiable ℝ F)
    (h₁ : Integrable (fun x ↦ ⟪v, x⟫ • F x) (stdGaussian E))
    (h₂ : Integrable (fun x ↦ fderiv ℝ F x v) (stdGaussian E)) :
    ∫ x, ⟪v, x⟫ • F x ∂stdGaussian E = ∫ x, fderiv ℝ F x v ∂stdGaussian E := by
  by_cases hV : CompleteSpace V
  swap
  · rw [integral_of_not_completeSpace hV, integral_of_not_completeSpace hV]
  have hc (L : StrongDual ℝ E) : L v =
      cov[fun x ↦ L (id x), fun x ↦ innerSL ℝ v (id x); stdGaussian E] := by
    obtain ⟨u, rfl⟩ := (InnerProductSpace.toDual ℝ E).surjective L
    simp [InnerProductSpace.toDual_apply_apply]
  have h := IsGaussian.hasGaussianLaw_id.integral_dual_sub_smul_eq_integral_fderiv
    (innerSL ℝ v) hc F hF (by simpa using h₁) h₂
  simpa using h

section Isotropic

open _root_.Real InnerProductSpace Laplacian
open scoped RealInnerProductSpace

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- *Stein's identity* for a real function under $`N(\theta, v I)`, $`v \ge 0`: for a differentiable
{lean}`f` such that $`(x_i - \theta_i) f` and the partial derivative $`\partial_i f` are integrable,
$`E[(X_i - \theta_i) f(X)] = v E[\partial_i f(X)]`. -/
theorem integral_sub_mul_eq_mul_integral_fderiv_multivariateGaussian {v : ℝ} (hv : 0 ≤ v)
    {θ : EuclideanSpace ℝ ι} {f : EuclideanSpace ℝ ι → ℝ} (hf : Differentiable ℝ f) (i : ι)
    (hxf : Integrable (fun x ↦ (x i - θ i) * f x)
      (multivariateGaussian θ (v • (1 : Matrix ι ι ℝ))))
    (hdf : Integrable (fun x ↦ fderiv ℝ f x (EuclideanSpace.single i 1))
      (multivariateGaussian θ (v • (1 : Matrix ι ι ℝ)))) :
    ∫ x, (x i - θ i) * f x ∂multivariateGaussian θ (v • (1 : Matrix ι ι ℝ)) =
      v * ∫ x, fderiv ℝ f x (EuclideanSpace.single i 1)
        ∂multivariateGaussian θ (v • (1 : Matrix ι ι ℝ)) := by
  set P := multivariateGaussian θ (v • (1 : Matrix ι ι ℝ))
  have hS : (v • (1 : Matrix ι ι ℝ)).PosSemidef := Matrix.PosSemidef.one.smul hv
  have hmean : ∫ x, x i ∂P = θ i := by
    simp [P]
  -- The covariance vector of the coordinate functional `x ↦ x i` is `v • eᵢ`.
  have hc (L' : StrongDual ℝ (EuclideanSpace ℝ ι)) :
      L' (v • EuclideanSpace.single i 1) =
        cov[fun x ↦ L' x, fun x ↦ EuclideanSpace.proj (𝕜 := ℝ) i x; P] := by
    have h := IsGaussian.hasGaussianLaw_id.apply_sum_covariance_smul_eq_covariance (P := P)
      (EuclideanSpace.basisFun ι ℝ).toBasis i L'
    simpa [P, covariance_eval_multivariateGaussian hS, Matrix.one_apply] using h
  have h := IsGaussian.hasGaussianLaw_id.integral_dual_sub_smul_eq_integral_fderiv
    (EuclideanSpace.proj i) hc f hf (by simpa [hmean] using hxf)
    (by simpa using hdf.const_mul v)
  simpa [hmean, integral_const_mul] using h

/-- *Stein's identity* for $`X \sim N(\theta, v I)`, $`v \ge 0`, and a differentiable vector field
$`g \in L^2` whose {lean}`i`-th diagonal partial derivative $`\partial_i g_i` is integrable:
$`E[(X_i - \theta_i) g_i(X)] = v E[\partial_i g_i(X)]`. -/
theorem gaussian_integration_by_parts {v : ℝ} (hv : 0 ≤ v) {θ : EuclideanSpace ℝ ι}
    {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hg : Differentiable ℝ g)
    (hg2 : MemLp g 2 (multivariateGaussian θ (v • (1 : Matrix ι ι ℝ)))) (i : ι)
    (hdi : Integrable (fun x ↦ fderiv ℝ g x (EuclideanSpace.single i 1) i)
      (multivariateGaussian θ (v • (1 : Matrix ι ι ℝ)))) :
    ∫ x, (x i - θ i) * g x i ∂multivariateGaussian θ (v • (1 : Matrix ι ι ℝ)) =
      v * ∫ x, fderiv ℝ g x (EuclideanSpace.single i 1) i
        ∂multivariateGaussian θ (v • (1 : Matrix ι ι ℝ)) := by
  have hd (x : EuclideanSpace ℝ ι) : fderiv ℝ (fun y ↦ g y i) x (EuclideanSpace.single i 1) =
      fderiv ℝ g x (EuclideanSpace.single i 1) i := by
    have h := (PiLp.hasFDerivAt_apply 2 (g x) i).comp x (hg x).hasFDerivAt
    rw [Function.comp_def] at h
    rw [h.fderiv, ContinuousLinearMap.comp_apply, PiLp.proj_apply]
  simp_rw [← hd] at hdi ⊢
  exact integral_sub_mul_eq_mul_integral_fderiv_multivariateGaussian hv
    ((differentiable_piLp 2).1 hg i) i
    (integrable_sub_mul_apply_of_memLp hg2 θ i) hdi

/-- *Stein's identity in Laplacian form* for $`X \sim N(\theta, v I)`, $`v \ge 0`: for a function
{lean}`f` with differentiable derivative such that $`\|x - \theta\| \|Df(x)\|` and $`\|D^2f(x)\|`
are integrable, $`E[Df(X) (X - \theta)] = v E[\Delta f(X)]`. -/
theorem integral_fderiv_sub_eq_mul_integral_laplacian_multivariateGaussian {v : ℝ} (hv : 0 ≤ v)
    {θ : EuclideanSpace ℝ ι} {f : EuclideanSpace ℝ ι → ℝ} (hf' : Differentiable ℝ (fderiv ℝ f))
    (hxf : Integrable (fun x ↦ ‖x - θ‖ * ‖fderiv ℝ f x‖)
      (multivariateGaussian θ (v • (1 : Matrix ι ι ℝ))))
    (hdf : Integrable (fun x ↦ ‖iteratedFDeriv ℝ 2 f x‖)
      (multivariateGaussian θ (v • (1 : Matrix ι ι ℝ)))) :
    ∫ x, fderiv ℝ f x (x - θ) ∂multivariateGaussian θ (v • (1 : Matrix ι ι ℝ)) =
      v * ∫ x, Δ f x ∂multivariateGaussian θ (v • (1 : Matrix ι ι ℝ)) := by
  set P := multivariateGaussian θ (v • (1 : Matrix ι ι ℝ))
  set b := EuclideanSpace.basisFun ι ℝ
  have hb (i : ι) : b i = EuclideanSpace.single i 1 := EuclideanSpace.basisFun_apply ι ℝ i
  -- The partial derivatives `∂ᵢ f` and their derivatives along `eᵢ`, which sum to `Δ f`.
  have hdi (i : ι) : Differentiable ℝ (fun x ↦ fderiv ℝ f x (b i)) :=
    fun x ↦ (hf' x).clm_apply (differentiableAt_const _)
  have hd2 (i : ι) (x : EuclideanSpace ℝ ι) :
      fderiv ℝ (fun y ↦ fderiv ℝ f y (b i)) x (b i) = iteratedFDeriv ℝ 2 f x ![b i, b i] := by
    rw [iteratedFDeriv_two_apply, fderiv_clm_apply (hf' x) (differentiableAt_const _)]
    simp
  have hA (i : ι) : Integrable (fun x ↦ (x i - θ i) * fderiv ℝ f x (b i)) P := by
    refine hxf.mono' (((continuous_apply i).comp (PiLp.continuous_ofLp 2 _) |>.sub
      continuous_const).mul (hdi i).continuous).aestronglyMeasurable (.of_forall fun x ↦ ?_)
    rw [norm_mul]
    gcongr
    · simpa using PiLp.norm_apply_le (x - θ) i
    · exact ((fderiv ℝ f x).le_opNorm _).trans (by simp)
  have hB (i : ι) : Integrable (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ f y (b i)) x (b i)) P := by
    refine hdf.mono' (measurable_fderiv_apply_const ℝ _ (b i)).aestronglyMeasurable
      (.of_forall fun x ↦ ?_)
    rw [hd2]
    exact ((iteratedFDeriv ℝ 2 f x).le_opNorm _).trans (by simp [Fin.prod_univ_two])
  have hlhs (x : EuclideanSpace ℝ ι) :
      fderiv ℝ f x (x - θ) = ∑ i, (x i - θ i) * fderiv ℝ f x (b i) := by
    conv_lhs => rw [← b.sum_repr (x - θ)]
    simp [b]
  simp_rw [hlhs, laplacian_eq_sum_fderiv_fderiv_apply b (hf' _)]
  rw [integral_finsetSum _ fun i _ ↦ hA i, integral_finsetSum _ fun i _ ↦ hB i, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h := integral_sub_mul_eq_mul_integral_fderiv_multivariateGaussian hv (hdi i) i (hA i)
    (by simpa only [hb] using hB i)
  simpa only [hb] using h

end Isotropic

end TauCeti.Probability
