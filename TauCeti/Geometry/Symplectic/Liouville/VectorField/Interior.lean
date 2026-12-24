/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Interior
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
public import TauCeti.Geometry.Manifold.IntegralCurve.Interior
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import scripts.DocRoles

set_option doc.verso true

/-!
# Liouville fields on the interior of a manifold with corners

The Liouville field $`Z` of a one-form $`\alpha`, $`\iota_Z d\alpha = \alpha`, on a manifold with
corners $`M` restricts to the interior of $`M`: the restriction of $`Z` to the interior is the
Liouville field of the restriction of $`\alpha`
({forward}`TauCeti.interior_restrictInterior_mextDeriv_mpullback`). This is how a Liouville domain
with boundary is studied through its interior, a manifold without boundary; see
{name (scope := "TauCeti.Geometry.Symplectic.Liouville.VectorField.Basic")}`TauCeti.isLiouvilleVectorField_mextDeriv_of_interior_eq`
for the Liouville vector field of $`d\alpha` determined by the Liouville field of $`\alpha`.

## Main results

* {forward}`TauCeti.interior_restrictInterior_mextDeriv_mpullback`: the restriction of the Liouville
  field of $`\alpha` to the interior is the Liouville field of the restriction of $`\alpha`.

## References

* K. Cieliebak, Y. Eliashberg, _From Stein to Weinstein and Back_, AMS Colloquium Publications 59,
  2012, Section 11.1 (Liouville domains).
-/

public section

open scoped Manifold ContDiff

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {Z : (x : M) → TangentSpace I x} {α : SmoothForm I M ℝ 1}

/-- *The Liouville field restricts to the interior.* If {lean}`Z` is the Liouville field of
{lean}`α`, $`\iota_Z d\alpha = \alpha`, on a manifold with corners {lean}`M`, then the restriction
of {lean}`Z` to the interior of {lean}`M` is the Liouville field of the restriction of {lean}`α`. -/
theorem interior_restrictInterior_mextDeriv_mpullback
    (hZα : RoughForm.interior Z (mextDeriv α.val) = α.val) :
    RoughForm.interior (I.restrictInterior Z)
        (mextDeriv (SmoothForm.mpullback Subtype.val I.contMDiff_subtypeVal_interior α).val) =
      (SmoothForm.mpullback Subtype.val I.contMDiff_subtypeVal_interior α).val := by
  have hα : IsSmoothBundleForm (I := I) (F := ℝ) (V := Bundle.Trivial M ℝ) 1 α.val :=
    (isSmoothBundleForm_def 1 α.val).mpr (α.contMDiff.of_le (by simp))
  rw [SmoothForm.coe_mpullback, ← mpullback_mextDeriv (I.contMDiff_subtypeVal_interior (n := 2)) hα,
    ← mpullback_interior _ _ Z _ fun x ↦ by
      rw [ModelWithCorners.mfderiv_subtypeVal_interior, ModelWithCorners.restrictInterior_apply]
      -- Both tangent spaces are by definition `E`, on which `ContinuousLinearMap.id ℝ E` is the
      -- identity.
      rfl,
    hZα]

end TauCeti
