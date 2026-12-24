/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.IntegralCurve.Basic
public import TauCeti.Geometry.Contact.Reeb
import Mathlib.Geometry.Manifold.IntegralCurve.Transform
import TauCeti.Geometry.Manifold.IntegralCurve.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Reeb orbits under a locally constant change of contact form

The Reeb vector field depends on the contact form, not only on the contact structure
$`\xi = \ker \alpha`. Multiplying a contact form by a locally constant function $`c`, such as a
nonzero constant on each connected component, divides its Reeb field by $`c`
({name}`TauCeti.SmoothForm.IsContactForm.reebVectorField_eq_inv_smul_of_isLocallyConstant`). So the
integral curves of $`R_{c \alpha}` are those of $`R_{\alpha}` run at the speed $`1 / c`, backwards
where $`c < 0`
({forward}`TauCeti.SmoothForm.IsContactForm.isMIntegralCurve_comp_mul_reebVectorField_of_eq_smul`):
such a rescaling keeps $`\xi`, and keeps the closed Reeb orbits as subsets of the manifold.
Conversely, an integral curve $`\gamma` of $`R_{c \alpha}` along which $`c` is nonzero, run at the
speed $`c(\gamma 0)`, is an integral curve of $`R_{\alpha}`, even when $`c` vanishes elsewhere
({forward}`TauCeti.SmoothForm.IsContactForm.isMIntegralCurve_comp_mul_of_eq_smul_of_isLocallyConstant`).

On a compact manifold, a rescaling of this kind turns any form with the kernel of a
nowhere-vanishing form $`\alpha` into $`f \alpha` with $`f` above any given bound
({name (scope := "TauCeti.Geometry.Contact.Transition")}`TauCeti.SmoothForm.exists_isLocallyConstant_smul_eq_smul`).
This is how Barraud, Damian, Humilière and Oancea, in their proof of Corollary E, reduce the
existence of closed Reeb orbits for every contact form defining the contact structure of the
boundary of a Liouville domain to the contact forms $`f \alpha` with $`f > 1`, which a graph in the
symplectization realizes as the restriction of the ambient Liouville form.

## Main results

* {forward}`TauCeti.SmoothForm.IsContactForm.isMIntegralCurve_comp_mul_reebVectorField_of_eq_smul`:
  for $`\beta = c \alpha` with $`c` locally constant, $`t \mapsto \gamma(t / c(\gamma 0))` is an
  integral curve of $`R_{\beta}` when $`\gamma` is one of $`R_{\alpha}`.
* {forward}`TauCeti.SmoothForm.IsContactForm.isMIntegralCurve_comp_mul_of_eq_smul_of_isLocallyConstant`:
  conversely, $`t \mapsto \gamma(t c(\gamma 0))` is an integral curve of $`R_{\alpha}` when
  $`\gamma` is one of $`R_{\beta}` and $`c(\gamma 0) \ne 0`.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, proof of Corollary E.
* H. Geiges, _An Introduction to Contact Topology_, Cambridge University Press, 2008,
  Section 1.1.
-/

public section

open scoped ContDiff Manifold

namespace TauCeti.SmoothForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] {c : M → ℝ}

section IntegralCurve

variable [IsManifold I 2 M] {α β : SmoothForm I M ℝ 1}

/-- *Reeb orbits under a locally constant rescaling.* Let {lean}`α` be a contact form and
$`\beta = c \alpha` for a locally constant function {lean}`c`. If {lean}`γ` is an integral curve of
the Reeb field $`R_{\alpha}`, then {lean}`γ` run at the speed $`1 / c(\gamma 0)`,
$`t \mapsto \gamma(t / c(\gamma 0))`, is an integral curve of $`R_{\beta}`; it runs backwards when
$`c(\gamma 0) < 0`. In particular, when {lean}`c` vanishes nowhere, every closed Reeb orbit of
{lean}`α` is, as a subset, a closed Reeb orbit of {lean}`β`. -/
theorem IsContactForm.isMIntegralCurve_comp_mul_reebVectorField_of_eq_smul
    [FiniteDimensional ℝ E] (hα : α.IsContactForm) (hc : IsLocallyConstant c)
    (hβ : ∀ y, β.val y = c y • α.val y) {γ : ℝ → M} (hγ : IsMIntegralCurve γ α.reebVectorField) :
    IsMIntegralCurve (γ ∘ (· * (c (γ 0))⁻¹)) β.reebVectorField := by
  -- The locally constant `c` is constant along the connected curve `γ`.
  have hcγ (t : ℝ) : c (γ t) = c (γ 0) :=
    (hc.comp_continuous hγ.continuous).apply_eq_of_preconnectedSpace t 0
  refine (isMIntegralCurve_congr_vectorField fun t ↦ ?_).1 (hγ.comp_mul (c (γ 0))⁻¹)
  rw [Pi.smul_apply, Function.comp_apply,
    hα.reebVectorField_eq_inv_smul_of_isLocallyConstant hc hβ, hcγ (t * (c (γ 0))⁻¹)]

/-- *Reeb orbits of a locally constant rescaling.* Let {lean}`α` be a contact form and
$`\beta = c \alpha` for a locally constant function {lean}`c`. Along an integral curve {lean}`γ` of
$`R_{\beta}`, {lean}`c` takes the constant value $`c_0 = c (\gamma 0)`, and
$`R_{\beta} = R_{\alpha} / c_0` there, so if $`c_0 \ne 0`, then $`t \mapsto \gamma(t c_0)` is an
integral curve of $`R_{\alpha}`. Unlike
{name (full := TauCeti.SmoothForm.IsContactForm.isMIntegralCurve_comp_mul_reebVectorField_of_eq_smul)}`isMIntegralCurve_comp_mul_reebVectorField_of_eq_smul`
applied to {lean}`β`, this does not need {lean}`β` to be a contact form, so {lean}`c` may vanish
away from {lean}`γ`. -/
theorem IsContactForm.isMIntegralCurve_comp_mul_of_eq_smul_of_isLocallyConstant
    [FiniteDimensional ℝ E] (hα : α.IsContactForm) (hc : IsLocallyConstant c)
    (hβ : ∀ y, β.val y = c y • α.val y) {γ : ℝ → M} (hγ : IsMIntegralCurve γ β.reebVectorField)
    (hc₀ : c (γ 0) ≠ 0) :
    IsMIntegralCurve (γ ∘ (· * c (γ 0))) α.reebVectorField := by
  -- `c` is constant along the connected curve.
  have hcγ (t : ℝ) : c (γ t) = c (γ 0) :=
    (hc.comp_continuous hγ.continuous).apply_eq_of_preconnectedSpace t 0
  refine (isMIntegralCurve_congr_vectorField fun t ↦ ?_).1 (hγ.comp_mul (c (γ 0)))
  rw [Pi.smul_apply, Function.comp_apply,
    hα.reebVectorField_eq_inv_smul_of_isLocallyConstant hc hβ, hcγ (t * c (γ 0)),
    smul_inv_smul₀ hc₀]

end IntegralCurve

end TauCeti.SmoothForm
