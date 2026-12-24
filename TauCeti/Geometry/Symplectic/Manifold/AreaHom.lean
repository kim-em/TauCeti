/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.SmoothSingular.Area
public import TauCeti.Geometry.Symplectic.Manifold.ComassBound
import scripts.DocRoles

set_option doc.verso true

/-!
# The area homomorphism of a closed two-form

For a closed two-form $`\sigma` on a manifold $`X` the *area homomorphism*
$`\operatorname{areaHom}(\sigma) : H_2(X; \mathbb{Z}) \to \mathbb{R}` takes a class to the integral
of $`\sigma` over it, for the fundamental classes of complex curves with their complex orientation:
on the class $`u_*[C]` of a smooth map from a compact connected Riemann surface it is
$`\int_C u^* \sigma`. In Tau Ceti's conventions this is minus the period
$`\operatorname{closedFormHomologyPeriod}(\sigma)` of the de Rham class of $`\sigma`, because that
period is minus the integral on the complex fundamental class
({name}`TauCeti.closedFormHomologyPeriod_singularHomologyMap_intFundamentalClass_eq_neg_integralTopForm`).
Its image need not be discrete.

If $`\sigma` tames a smooth almost complex structure $`J`, a nonconstant $`J`-holomorphic map from a
compact connected Riemann surface has positive area
({forward}`TauCeti.areaHom_mapFundamentalClass_pos`), by the pointwise positivity of
$`\sigma(v, J v)`.

The homomorphism itself is defined, for closed two-forms on any manifold, in
{module}`TauCeti.Geometry.Manifold.SmoothSingular.Area`; this file specializes it to complex curves.

## Main results

* {forward}`TauCeti.areaHom_mapFundamentalClass_eq_integralTopForm`: the area of a curve class
  $`u_*[C]` is $`\int_C u^* \sigma`.
* {forward}`TauCeti.areaHom_mapFundamentalClass_pos`: nonconstant pseudoholomorphic curves have
  positive area.

## References

* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, 2nd ed., AMS Colloquium
  Publications 52 (2012), Lemma 2.2.1 (energy and area).
-/

public section

noncomputable section

open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace TauCeti

variable {E H X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X]
  [IsManifold I ∞ X] [T2Space X] [SigmaCompactSpace X]

/-- *The area of a curve class is the integral of the form.* For a smooth map {lean}`u` from a
compact connected Riemann surface {lean}`C`, the area of the class $`u_*[C]` of the complex
orientation is $`\int_C u^* \sigma`, over {lean}`C` with its complex orientation. -/
theorem areaHom_mapFundamentalClass_eq_integralTopForm (σ : closedForms I X 2) {C : Type}
    [TopologicalSpace C] [T2Space C] [ChartedSpace ℂ C] [IsManifold 𝓘(ℂ) ∞ C] [CompactSpace C]
    [ConnectedSpace C] {u : C → X} (hu : ContMDiff 𝓘(ℝ, ℂ) I ∞ u) :
    areaHom σ ((complexHomologicalOrientation C).mapFundamentalClass
      Complex.finrank_real_complex ⟨u, hu.continuous⟩) =
      integralTopForm ((complexManifoldOrientation ℂ C).reindex
        (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex)))
        (mpullback 𝓘(ℝ, ℂ) I u σ.val.val) := by
  rw [areaHom_apply, uliftIntHomologyIso_hom_mapFundamentalClass_eq_singularHomologyMap,
    complexHomologicalOrientation_def,
    closedFormHomologyPeriod_singularHomologyMap_intFundamentalClass_eq_neg_integralTopForm
      Complex.finrank_real_complex _ hu σ, neg_neg]

open SmoothAlmostComplexStructure in
/-- *Nonconstant pseudoholomorphic curves have positive area.* If the closed two-form {lean}`σ`
tames {lean}`J`, then for every nonconstant smooth {lean}`J`-holomorphic map {lean}`u` from a
compact connected Riemann surface {lean}`C`, the area of the class $`u_*[C]` of the complex
orientation is positive. -/
theorem areaHom_mapFundamentalClass_pos {σ : closedForms I X 2}
    {J : SmoothAlmostComplexStructure I X} (hσ : SmoothTwoForm.Tames σ.val J) {C : Type}
    [TopologicalSpace C] [T2Space C] [ChartedSpace ℂ C] [IsManifold 𝓘(ℂ) ∞ C] [CompactSpace C]
    [ConnectedSpace C] {u : C → X} (hu : ContMDiff 𝓘(ℝ, ℂ) I ∞ u)
    (hhol : IsPseudoholomorphic (ofComplexManifold ℂ C) J u) (hnc : ∃ c c', u c ≠ u c') :
    0 < areaHom σ ((complexHomologicalOrientation C).mapFundamentalClass
      Complex.finrank_real_complex ⟨u, hu.continuous⟩) := by
  have h := (isCurveClass_neg_mapFundamentalClass hu hhol hnc).closedFormHomologyPeriod_pos hσ
  -- The curve class is minus the class of `u`, and the period of `σ` on it is the area.
  rw [areaHom_apply]
  exact h.trans_eq (map_neg (closedFormHomologyPeriod σ) _)

end TauCeti
