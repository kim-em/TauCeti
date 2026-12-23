/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Analysis.Complex.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Reparametrization invariance of the contour integral

A contour integral $`\int_a^b \operatorname{deriv}(\gamma)(t) \cdot f(\gamma(t))\,dt` is unchanged
when the curve $`\gamma` is precomposed with a $`C^1` change of parameter $`\varphi`, the parameter
interval $`[[a, b]]` being replaced by $`[[\varphi a, \varphi b]]`. This file proves that
invariance, together with the chain rule for the reparametrized curve that it rests on.

The proof is the interval-integral change-of-variables formula
{name}`intervalIntegral.integral_deriv_smul_comp'` applied to the contour integrand
$`g(u) = \operatorname{deriv}(\gamma, u) \cdot f(\gamma(u))`, together with the chain rule
$`\operatorname{deriv}(\gamma \circ \varphi, t) = \varphi'(t) \cdot \operatorname{deriv}(\gamma, \varphi(t))`.

Three design points are worth flagging.

* Regularity is asked for as *ambient* pointwise derivatives, not as continuous differentiability
  on a set: $`\varphi` satisfies {name}`HasDerivAt` with derivative $`\varphi'(t)` at each
  $`t \in [[a, b]]` and $`\gamma` satisfies the predicate
  {name}`DifferentiableAt` over $`\mathbb{R}` on the image, both two-sided in the ambient sense
  rather than merely within the set. This matches the global $`\operatorname{deriv}(\gamma)`
  appearing in the contour integrand, which the chain rule identifying
  $`\operatorname{deriv}(\gamma \circ \varphi)` needs pointwise. "$`C^1`" in the docstrings below is
  shorthand for exactly this data.
* The regularity hypotheses are placed on the *image* $`\varphi '' [[a, b]]`, not on
  $`[[\varphi a, \varphi b]]`. This is the honest domain: $`\varphi` is not assumed monotone, so the
  composite curve may sweep past the endpoints $`\varphi a`, $`\varphi b` and back. The intermediate
  value theorem ({name}`intermediate_value_uIcc`) supplies
  $`[[\varphi a, \varphi b]] \subseteq \varphi '' [[a, b]]`, so the hypotheses on the image also
  cover the reparametrized interval, and no monotonicity is needed anywhere.
* The curve $`\gamma` is asked to be $`C^1` with no breakpoints; piecewise-$`C^1` curves and the
  on-curve principal-value case are not treated here.

The chain-rule statements hold for a curve in any real normed space; the integral statement takes
a complex curve and an integrand $`f` with values in any complex normed space.

## Main results

* {forward}`TauCeti.Contour.eqOn_deriv_comp_reparam` — the chain rule for a reparametrized curve on
  $`[[a, b]]`, in the {name}`deriv` form used by the contour integrand.
* {forward}`TauCeti.Contour.continuousOn_deriv_comp_reparam` — continuity of
  $`\operatorname{deriv}(\gamma \circ \varphi)` on $`[[a, b]]`, the regularity every consumer of the
  reparametrized contour integrand needs for integrability.
* {forward}`TauCeti.Contour.integral_deriv_smul_comp_reparam` — reparametrization invariance of the
  contour integral $`\int_a^b \operatorname{deriv}(\gamma)(t) \cdot f(\gamma(t))\,dt`.

The winding-number consequences live in
{module -checked}`TauCeti.Analysis.Contour.Winding.Number.Reparam`.

## Provenance

This is routine API around the contour integrand; no formal source is vendored. The
change-of-variables input {name}`intervalIntegral.integral_deriv_smul_comp'` is Mathlib's.
-/

public section

noncomputable section

namespace TauCeti.Contour

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {φ φ' : ℝ → ℝ} {a b : ℝ}

/-- On $`[[a, b]]`, the derivative of the reparametrized curve is {lean}`φ' • (deriv γ ∘ φ)`. This
is the set-level chain rule, packaged for {name}`ContinuousOn` and integral congruences. Here
{lean}`φ` has an ambient derivative $`\varphi' t` at each $`t \in [[a, b]]` and {lean}`γ` is
ambient-differentiable on the swept image. -/
theorem eqOn_deriv_comp_reparam {γ : ℝ → F} (hφ : ∀ t ∈ Set.uIcc a b, HasDerivAt φ (φ' t) t)
    (hγ : ∀ u ∈ φ '' Set.uIcc a b, DifferentiableAt ℝ γ u) :
    Set.EqOn (deriv (γ ∘ φ)) (fun t => φ' t • deriv γ (φ t)) (Set.uIcc a b) :=
  fun t ht => ((hγ (φ t) ⟨t, ht, rfl⟩).hasDerivAt.scomp t (hφ t ht)).deriv

/-- Continuity of the derivative of the reparametrized curve on $`[[a, b]]`, the regularity every
consumer of the reparametrized contour integrand needs for integrability. As elsewhere, {lean}`φ`
has an ambient derivative $`\varphi' t` at each $`t \in [[a, b]]` with {lean}`φ'` continuous there,
and {lean}`γ` is ambient-differentiable with continuous derivative on the swept image
$`\varphi '' [[a, b]]`. -/
theorem continuousOn_deriv_comp_reparam {γ : ℝ → F}
    (hφ : ∀ t ∈ Set.uIcc a b, HasDerivAt φ (φ' t) t) (hφ' : ContinuousOn φ' (Set.uIcc a b))
    (hγ : ∀ u ∈ φ '' Set.uIcc a b, DifferentiableAt ℝ γ u)
    (hγ' : ContinuousOn (deriv γ) (φ '' Set.uIcc a b)) :
    ContinuousOn (deriv (γ ∘ φ)) (Set.uIcc a b) :=
  (hφ'.smul (hγ'.comp (HasDerivAt.continuousOn hφ) (Set.mapsTo_image φ _))).congr
    (eqOn_deriv_comp_reparam hφ hγ)

/-- *Reparametrization invariance of the contour integral.* If {lean}`φ` has an ambient derivative
$`\varphi' t` at each $`t \in [[a, b]]` with {lean}`φ'` continuous there, {lean}`γ` is
ambient-differentiable with continuous derivative on the swept image $`\varphi '' [[a, b]]`, and
{lean}`f` is continuous on the image of the curve, then integrating {lean}`f` along the
reparametrized curve $`\gamma \circ \varphi` over $`[[a, b]]` gives the same value as integrating
along {lean}`γ` over {lean}`[[φ a, φ b]]`. -/
theorem integral_deriv_smul_comp_reparam {γ : ℝ → ℂ} {f : ℂ → E}
    (hφ : ∀ t ∈ Set.uIcc a b, HasDerivAt φ (φ' t) t) (hφ' : ContinuousOn φ' (Set.uIcc a b))
    (hγ : ∀ u ∈ φ '' Set.uIcc a b, DifferentiableAt ℝ γ u)
    (hγ' : ContinuousOn (deriv γ) (φ '' Set.uIcc a b))
    (hf : ContinuousOn f (γ '' (φ '' Set.uIcc a b))) :
    ∫ t in a..b, deriv (γ ∘ φ) t • f ((γ ∘ φ) t) = ∫ u in φ a..φ b, deriv γ u • f (γ u) := by
  have hγcont : ContinuousOn γ (φ '' Set.uIcc a b) :=
    continuousOn_of_forall_continuousAt fun u hu => (hγ u hu).continuousAt
  refine (intervalIntegral.integral_congr fun t ht => ?_).trans
    (intervalIntegral.integral_deriv_smul_comp' hφ hφ'
      (hγ'.smul (hf.comp hγcont (Set.mapsTo_image γ _))))
  simp only [Function.comp_apply, eqOn_deriv_comp_reparam hφ hγ ht, smul_assoc]

end TauCeti.Contour

end
