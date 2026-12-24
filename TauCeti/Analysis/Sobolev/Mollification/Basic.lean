/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import TauCeti.Analysis.Convolution.Jensen
import TauCeti.Analysis.Convolution.Basic
import TauCeti.Analysis.Distribution.TestFunction.Translation
import scripts.DocRoles

set_option doc.verso true

/-!
# Mollification of weakly differentiable functions

This file proves the identity at the heart of mollification in Sobolev spaces. If $`u'` is the
weak derivative of $`u` in the direction $`v` on an open domain and $`\rho` is smooth with compact
support, then

$`D_v (u \star \rho) = u' \star \rho`

at every point $`x` for which $`x - \operatorname{tsupport}(\rho)` lies in the domain. The convolved
function (and, for the Fréchet form, its weak derivative field) is assumed locally integrable on the
whole space; zero extensions of domain $`L^p` functions satisfy this assumption. No weak derivative
identity outside the domain is required.

The derivative identities hold for functions with values in an arbitrary real Banach space and
for any s-finite, left-invariant measure on a real normed space, such as an additive Haar measure.
The Jensen corollary below also assumes that the measure is negation-invariant and that the space
is second countable, as holds for an additive Haar measure on a finite-dimensional space.

This identity applies successively to the derivative fields of a Sobolev function, and is the
analytic input to local smooth approximation and Meyers--Serrin density. Combined with Jensen's
inequality for convolution ({name}`ConvexOn.lintegral_ofReal_map_norm_convolution_le`), it shows
that mollifying by a probability kernel does not increase a convex integral $`\int \Phi(\|Du\|)` of
the gradient, which is the form in which superlinear bounds from de la Vallée Poussin's criterion
pass to mollifications.

## Main statements

* {forward}`TauCeti.HasWeakLineDerivOn.hasLineDerivAt_convolution_right`: convolution by a smooth,
  compactly supported scalar kernel turns a local weak directional derivative into the
  corresponding classical directional derivative.
* {forward}`TauCeti.HasWeakFDerivOn.hasFDerivAt_convolution_right`: the Fréchet form, identifying
  the derivative with the convolution of the weak derivative field.
* {forward}`TauCeti.HasWeakLineDerivOn.convolution_eq_apply_fderiv_convolution`: mollification
  commutes with a weak derivative taken through a continuous linear map.
* {forward}`TauCeti.HasWeakLineDerivOn.lineDeriv_convolution_right` and
  {forward}`TauCeti.HasWeakFDerivOn.fderiv_convolution_right`: the corresponding derivative
  equations.
* {forward}`TauCeti.HasWeakFDerivOn.fderiv_convolution_left`: the Fréchet equation with the kernel
  on the left, $`D (\rho \star u) = \rho \star U`, and
  {forward}`TauCeti.HasWeakFDerivOn.fderiv_convolution_left_sub`, which compares the mollification
  of another function $`f` with it: $`D (\rho \star (f - u)) = D (\rho \star f) - \rho \star U`.
  Both need a negation-invariant measure.
* {forward}`TauCeti.HasWeakFDerivOn.lintegral_ofReal_map_norm_fderiv_convolution_le`: for a
  whole-space weak derivative and a smooth compactly supported probability kernel $`\rho`, Jensen's
  bound $`\int \Phi(\|D(u \star \rho)\|) \le \int \Phi(\|U\|)` for every $`\Phi` convex and monotone
  on $`[0, \infty)`, for a negation-invariant measure on a second-countable space.

## References

L. C. Evans, _Partial Differential Equations_, Section 5.3.1, Theorem 1; L. C. Evans and
R. F. Gariepy, _Measure Theory and Fine Properties of Functions_, Section 4.1.1.
-/

public section

namespace TauCeti

open MeasureTheory TopologicalSpace ContinuousLinearMap
open scoped ContDiff Convolution Distributions

variable {E F : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {mu : Measure E} [mu.IsAddLeftInvariant] [SFinite mu] {Omega : Opens E}

/-- *A weak derivative commutes with convolution by a smooth compactly supported kernel.* If
{lean}`u'` is the weak derivative of {lean}`u` in the direction {lean}`v` on {lean}`Omega`, then the
convolution of {lean}`u` with {lean}`rho` has directional derivative $`(u' \star \rho)(x)` in the
direction {lean}`v` at every point {lean}`x` whose translated kernel support
$`x - \operatorname{tsupport}(\rho)` is contained in {lean}`Omega`. -/
theorem HasWeakLineDerivOn.hasLineDerivAt_convolution_right {u u' : E → F} {v : E}
    (h : HasWeakLineDerivOn mu Omega u u' v) (hu : LocallyIntegrable u mu)
    (rho : E → ℝ) (hrho : ContDiff ℝ ∞ rho)
    (hrho_cpt : HasCompactSupport rho) (x : E)
    (hx : ∀ y ∈ tsupport rho, x - y ∈ Omega) :
    HasLineDerivAt ℝ (u ⋆[(lsmul ℝ ℝ).flip, mu] rho) ((u' ⋆[(lsmul ℝ ℝ).flip, mu] rho) x) x v := by
  have hweak := h.integral_lineDeriv_smul_eq_neg_integral_smul
    (reflectTranslateTestFunction rho x hrho hrho_cpt hx)
  simp only [lineDeriv_reflectTranslateTestFunction, reflectTranslateTestFunction_apply, neg_smul,
    integral_neg, neg_inj] at hweak
  convert (hrho_cpt.hasFDerivAt_convolution_right (lsmul ℝ ℝ).flip hu
    (hrho.of_le (by simp)) x).hasLineDerivAt v using 1
  rw [convolution_precompR_apply (lsmul ℝ ℝ).flip hu (hrho_cpt.fderiv ℝ)
    (hrho.continuous_fderiv (by simp)) x v]
  simpa only [convolution_def, flip_apply, lsmul_apply] using hweak.symm

/-- The directional derivative of a convolution with a smooth compactly supported kernel is the
convolution of the weak directional derivative with that kernel. -/
theorem HasWeakLineDerivOn.lineDeriv_convolution_right {u u' : E → F} {v : E}
    (h : HasWeakLineDerivOn mu Omega u u' v) (hu : LocallyIntegrable u mu)
    (rho : E → ℝ) (hrho : ContDiff ℝ ∞ rho)
    (hrho_cpt : HasCompactSupport rho) (x : E)
    (hx : ∀ y ∈ tsupport rho, x - y ∈ Omega) :
    lineDeriv ℝ (u ⋆[(lsmul ℝ ℝ).flip, mu] rho) x v = (u' ⋆[(lsmul ℝ ℝ).flip, mu] rho) x :=
  (h.hasLineDerivAt_convolution_right hu rho hrho hrho_cpt x hx).lineDeriv

/-- *Mollification commutes with a weak derivative taken through a continuous linear map.* Let
{lean}`U` be locally integrable, let {lean}`fun y ↦ L (U y)` have weak derivative {lean}`U'` on
{lean}`Omega`, and let {lean}`rho` be a smooth compactly supported kernel with
$`x - \operatorname{tsupport}(\rho) \subseteq \Omega`. Then the mollification $`g = \rho \star U`
satisfies $`(\rho \star U')(x) = L(\partial_v g(x))`. -/
theorem HasWeakLineDerivOn.convolution_eq_apply_fderiv_convolution [mu.IsNegInvariant]
    [CompleteSpace F] {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    {L : F →L[ℝ] G} {U : E → F} {U' : E → G} {v : E}
    (hind : HasWeakLineDerivOn mu Omega (fun y ↦ L (U y)) U' v) (hU : LocallyIntegrable U mu)
    {rho : E → ℝ} (hrho : ContDiff ℝ ∞ rho) (hrho_cpt : HasCompactSupport rho) {x : E}
    (hx : ∀ y ∈ tsupport rho, x - y ∈ Omega) :
    (rho ⋆[lsmul ℝ ℝ, mu] U') x = L (fderiv ℝ (rho ⋆[lsmul ℝ ℝ, mu] U) x v) := by
  set g := rho ⋆[lsmul ℝ ℝ, mu] U with hg_def
  have hgd : HasFDerivAt g (fderiv ℝ g x) x :=
    ((hrho_cpt.contDiff_convolution_left _ (hrho.of_le (by simp)) hU :
      ContDiff ℝ 1 g).differentiable one_ne_zero x).hasFDerivAt
  -- `L ∘ g` is the mollification of `L ∘ U`, so its derivative is the mollification of `U'`.
  have hLg : (fun y ↦ L (g y)) = (fun y ↦ L (U y)) ⋆[(lsmul ℝ ℝ).flip, mu] rho := by
    ext1 y
    rw [convolution_flip, hg_def,
      L.convolution_lsmul_comp_comm (hrho_cpt.convolutionExists_left _ hrho.continuous hU y)]
  have h₁ : HasLineDerivAt ℝ (fun y ↦ L (g y)) ((U' ⋆[(lsmul ℝ ℝ).flip, mu] rho) x) x v := by
    rw [hLg]
    exact hind.hasLineDerivAt_convolution_right
      (fun y ↦ L.integrableAtFilter_comp (hU y)) rho hrho hrho_cpt x hx
  rw [← convolution_flip]
  exact h₁.unique ((L.hasFDerivAt.comp x hgd).hasLineDerivAt v)

/-- *The Fréchet derivative of a mollification is the mollification of the weak derivative.* If
{lean}`U` is a weak derivative field of {lean}`u` on {lean}`Omega` and both are locally integrable
on the whole space, the convolution of {lean}`u` with a smooth compactly supported scalar kernel
{lean}`rho` has derivative $`(U \star \rho)(x)` at every point {lean}`x` whose translated kernel
support $`x - \operatorname{tsupport}(\rho)` lies in {lean}`Omega`. -/
theorem HasWeakFDerivOn.hasFDerivAt_convolution_right {u : E → F} {U : E → E →L[ℝ] F}
    (h : HasWeakFDerivOn mu Omega u U) (hu : LocallyIntegrable u mu)
    (hU : LocallyIntegrable U mu) (rho : E → ℝ)
    (hrho : ContDiff ℝ ∞ rho) (hrho_cpt : HasCompactSupport rho) (x : E)
    (hx : ∀ y ∈ tsupport rho, x - y ∈ Omega) :
    HasFDerivAt (u ⋆[(lsmul ℝ ℝ).flip, mu] rho) ((U ⋆[(lsmul ℝ ℝ).flip, mu] rho) x) x := by
  have hd := hrho_cpt.hasFDerivAt_convolution_right (lsmul ℝ ℝ).flip hu (hrho.of_le (by simp)) x
  refine hd.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  refine ((hd.hasLineDerivAt v).unique ((h.hasWeakLineDerivOn v).hasLineDerivAt_convolution_right
    hu rho hrho hrho_cpt x hx)).trans ?_
  have hInt := (hrho_cpt.convolutionExists_right (lsmul ℝ ℝ).flip hU hrho.continuous x).integrable
  simp only [convolution_def]
  rw [ContinuousLinearMap.integral_apply hInt]
  simp only [flip_apply, lsmul_apply, smul_apply]

/-- The Fréchet derivative of a convolution with a smooth compactly supported kernel is the
convolution of the weak Fréchet derivative field with that kernel. -/
theorem HasWeakFDerivOn.fderiv_convolution_right {u : E → F} {U : E → E →L[ℝ] F}
    (h : HasWeakFDerivOn mu Omega u U) (hu : LocallyIntegrable u mu)
    (hU : LocallyIntegrable U mu) (rho : E → ℝ)
    (hrho : ContDiff ℝ ∞ rho) (hrho_cpt : HasCompactSupport rho) (x : E)
    (hx : ∀ y ∈ tsupport rho, x - y ∈ Omega) :
    fderiv ℝ (u ⋆[(lsmul ℝ ℝ).flip, mu] rho) x = (U ⋆[(lsmul ℝ ℝ).flip, mu] rho) x :=
  (h.hasFDerivAt_convolution_right hu hU rho hrho hrho_cpt x hx).fderiv

/-- *The derivative of a mollification, with the kernel on the left.* This is
{name}`TauCeti.HasWeakFDerivOn.fderiv_convolution_right` for $`\rho \star u` instead of
$`u \star \rho`. -/
theorem HasWeakFDerivOn.fderiv_convolution_left [mu.IsNegInvariant] {u : E → F}
    {U : E → E →L[ℝ] F} (h : HasWeakFDerivOn mu Omega u U) (hu : LocallyIntegrable u mu)
    (hU : LocallyIntegrable U mu) (rho : E → ℝ)
    (hrho : ContDiff ℝ ∞ rho) (hrho_cpt : HasCompactSupport rho) (x : E)
    (hx : ∀ y ∈ tsupport rho, x - y ∈ Omega) :
    fderiv ℝ (rho ⋆[lsmul ℝ ℝ, mu] u) x = (rho ⋆[lsmul ℝ ℝ, mu] U) x := by
  rw [← convolution_flip, h.fderiv_convolution_right hu hU rho hrho hrho_cpt x hx,
    convolution_flip]

/-- *The derivative of the mollification of a difference.* If {lean}`U` is a weak derivative field
of {lean}`u` on {lean}`Omega`, then $`D (\rho \star (f - u)) = D (\rho \star f) - \rho \star U` at
every point {lean}`x` whose translated kernel support $`x - \operatorname{tsupport}(\rho)` lies in
{lean}`Omega`. The function {lean}`f` is only locally integrable. So a bound on the derivative of
$`\rho \star (f - u)` compares the derivative of $`\rho \star f` with the mollified weak derivative
of {lean}`u`. -/
theorem HasWeakFDerivOn.fderiv_convolution_left_sub [mu.IsNegInvariant] {u f : E → F}
    {U : E → E →L[ℝ] F} (h : HasWeakFDerivOn mu Omega u U) (hu : LocallyIntegrable u mu)
    (hU : LocallyIntegrable U mu) (hf : LocallyIntegrable f mu) (rho : E → ℝ)
    (hrho : ContDiff ℝ ∞ rho) (hrho_cpt : HasCompactSupport rho) (x : E)
    (hx : ∀ y ∈ tsupport rho, x - y ∈ Omega) :
    fderiv ℝ (rho ⋆[lsmul ℝ ℝ, mu] (f - u)) x =
      fderiv ℝ (rho ⋆[lsmul ℝ ℝ, mu] f) x - (rho ⋆[lsmul ℝ ℝ, mu] U) x := by
  have hd {g : E → F} (hg : LocallyIntegrable g mu) :
      DifferentiableAt ℝ (rho ⋆[lsmul ℝ ℝ, mu] g) x :=
    (hrho_cpt.hasFDerivAt_convolution_left _ (hrho.of_le (by simp)) hg x).differentiableAt
  rw [(hrho_cpt.convolutionExists_left _ hrho.continuous hf).distrib_sub
    (hrho_cpt.convolutionExists_left _ hrho.continuous hu), fderiv_sub (hd hf) (hd hu),
    h.fderiv_convolution_left hu hU rho hrho hrho_cpt x hx]

/-- *Jensen's bound for the gradient of a mollification.* If {lean}`U` is a weak derivative field of
{lean}`u` on the whole space and {lean}`rho` is a smooth compactly supported probability kernel,
then $`\int \Phi(\|D(u \star \rho)\|) \le \int \Phi(\|U\|)` for every {lean}`Φ` convex and monotone
on $`[0, \infty)`, in extended nonnegative form. -/
theorem HasWeakFDerivOn.lintegral_ofReal_map_norm_fderiv_convolution_le
    [SecondCountableTopology E] [mu.IsNegInvariant] {u : E → F} {U : E → E →L[ℝ] F}
    (h : HasWeakFDerivOn mu ⊤ u U)
    (hu : LocallyIntegrable u mu) (hU : LocallyIntegrable U mu) {Φ : ℝ → ℝ}
    (hΦ : ConvexOn ℝ (Set.Ici 0) Φ) (hΦm : MonotoneOn Φ (Set.Ici 0)) {rho : E → ℝ}
    (hrho : ContDiff ℝ ∞ rho) (hrho_cpt : HasCompactSupport rho) (hrho0 : 0 ≤ᵐ[mu] rho)
    (hrho1 : ∫ x, rho x ∂mu = 1) :
    ∫⁻ x, ENNReal.ofReal (Φ ‖fderiv ℝ (u ⋆[(lsmul ℝ ℝ).flip, mu] rho) x‖) ∂mu ≤
      ∫⁻ x, ENNReal.ofReal (Φ ‖U x‖) ∂mu := by
  have hfderiv : fderiv ℝ (u ⋆[(lsmul ℝ ℝ).flip, mu] rho) = rho ⋆[lsmul ℝ ℝ, mu] U := by
    ext1 x
    rw [convolution_flip, h.fderiv_convolution_left hu hU rho hrho hrho_cpt x fun _ _ => trivial]
  rw [hfderiv]
  exact hΦ.lintegral_ofReal_map_norm_convolution_le hΦm hrho0 hrho1 hU.aestronglyMeasurable

end TauCeti
