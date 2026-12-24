/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.AddCircle
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Fiberwise
import scripts.DocRoles

set_option doc.verso true

/-!
# Examples: fibre translation by $`d\theta` on the cotangent bundle of a circle

On a circle $`\mathbb{R} / p\mathbb{Z}`, such as $`\mathbb{R} / 2\pi\mathbb{Z}`, every covector at
$`\theta` is a multiple $`a \, d\theta` of the time form $`d\theta` ({name}`AddCircle.timeForm`), so
the cotangent bundle is the cylinder of pairs $`(\theta, a)`, the pair standing for the covector
$`a \, d\theta` at $`\theta`. This file computes the fibre translation $`\tau` by $`d\theta` on this
cylinder and shows that it is a symplectomorphism of $`T^*(\mathbb{R} / p\mathbb{Z})` which is not a
cotangent lift. Unqualified names below are in the namespace
TauCeti.Examples.CotangentCircleTranslation.

* *The translation is $`(\theta, a) \mapsto (\theta, a + 1)`.* It adds $`d\theta` to every covector,
  so it sends the covector $`a \, d\theta` at $`\theta` to $`(a + 1) \, d\theta` at $`\theta`
  ({forward (full := TauCeti.Examples.CotangentCircleTranslation.vectorBundleTranslateDiffeomorph_timeForm_mk)}`vectorBundleTranslateDiffeomorph_timeForm_mk`).
* *It is a symplectomorphism.* It preserves the canonical symplectic form $`\omega = -d\lambda`,
  since $`d\theta` is closed
  ({forward (full := TauCeti.Examples.CotangentCircleTranslation.mpullback_vectorBundleTranslateDiffeomorph_timeForm_symplecticForm)}`mpullback_vectorBundleTranslateDiffeomorph_timeForm_symplecticForm`).
* *It is not a cotangent lift.* It does not preserve the Liouville form $`\lambda`, since $`d\theta`
  is not zero
  ({forward (full := TauCeti.Examples.CotangentCircleTranslation.mpullback_vectorBundleTranslateDiffeomorph_timeForm_liouvilleForm_ne)}`mpullback_vectorBundleTranslateDiffeomorph_timeForm_liouvilleForm_ne`).
  Cotangent lifts of diffeomorphisms preserve $`\lambda`
  ({name}`Diffeomorph.mpullback_cotangent_liouvilleForm`), so the translation is the cotangent lift
  of no diffeomorphism of the circle
  ({forward (full := TauCeti.Examples.CotangentCircleTranslation.cotangent_ne_vectorBundleTranslateDiffeomorph_timeForm)}`cotangent_ne_vectorBundleTranslateDiffeomorph_timeForm`).
  By {name}`IsLocalDiffeomorph.cotangent_ne_vectorBundleTranslateDiffeomorph` it is not even the
  cotangent map of a local diffeomorphism of the circle.

## References

* A. Cannas da Silva, _Lectures on Symplectic Geometry_, Lecture Notes in Mathematics 1764,
  Springer, 2001, Section 2.
* D. McDuff, D. Salamon, _Introduction to Symplectic Topology_, 3rd ed., Oxford, 2017,
  Section 3.2.
-/

public section

noncomputable section

open Bundle TauCeti TauCeti.CotangentBundle
open scoped Manifold ContDiff

namespace TauCeti.Examples.CotangentCircleTranslation

variable (p : ℝ) [Fact (0 < p)]

/-- *Fibre translation by $`d\theta` is $`(\theta, a) \mapsto (\theta, a + 1)`.* On the circle
$`\mathbb{R} / p\mathbb{Z}`, translating the fibres of the cotangent bundle by the time form
$`d\theta` sends the covector $`a \, d\theta` at {lean}`θ`, where $`d\theta` is the identity of
$`\mathbb{R}` in the chart, to the covector $`(a + 1) \, d\theta` at {lean}`θ`. -/
theorem vectorBundleTranslateDiffeomorph_timeForm_mk (θ : AddCircle p) (a : ℝ) :
    vectorBundleTranslateDiffeomorph (SmoothForm.degreeOneEquiv (AddCircle.timeForm p))
        (SmoothForm.degreeOneEquiv (AddCircle.timeForm p)).contMDiff
        (TotalSpace.mk' (ℝ →L[ℝ] ℝ) θ (a • ContinuousLinearMap.id ℝ ℝ)) =
      TotalSpace.mk' (ℝ →L[ℝ] ℝ) θ ((a + 1) • ContinuousLinearMap.id ℝ ℝ) := by
  simp only [vectorBundleTranslateDiffeomorph_apply, AddCircle.degreeOneEquiv_timeForm, add_smul,
    one_smul]
  -- The two sides differ only in the addition used: on the fibre `T_θ*` on the left, on `ℝ →L[ℝ] ℝ`
  -- on the right. The fibre is `ℝ →L[ℝ] ℝ` by definition of the tangent space of `ℝ / pℤ`.
  rfl

/-- *Fibre translation by $`d\theta` is symplectic.* On the circle $`\mathbb{R} / p\mathbb{Z}`,
translating the fibres of the cotangent bundle by the closed form $`d\theta` preserves the canonical
symplectic form. -/
theorem mpullback_vectorBundleTranslateDiffeomorph_timeForm_symplecticForm :
    SmoothForm.mpullback _
        (vectorBundleTranslateDiffeomorph (SmoothForm.degreeOneEquiv (AddCircle.timeForm p))
          (SmoothForm.degreeOneEquiv (AddCircle.timeForm p)).contMDiff).contMDiff
        (symplecticForm 𝓘(ℝ) (AddCircle p)) =
      symplecticForm 𝓘(ℝ) (AddCircle p) :=
  (mpullback_vectorBundleTranslateDiffeomorph_symplecticForm_eq_self_iff _).2
    (AddCircle.isClosed_timeForm p)

/-- *Fibre translation by $`d\theta` does not preserve $`\lambda`.* On the circle
$`\mathbb{R} / p\mathbb{Z}`, translating the fibres of the cotangent bundle by the nonzero form
$`d\theta` does not preserve the Liouville form. -/
theorem mpullback_vectorBundleTranslateDiffeomorph_timeForm_liouvilleForm_ne :
    SmoothForm.mpullback _
        (vectorBundleTranslateDiffeomorph (SmoothForm.degreeOneEquiv (AddCircle.timeForm p))
          (SmoothForm.degreeOneEquiv (AddCircle.timeForm p)).contMDiff).contMDiff
        (liouvilleForm 𝓘(ℝ) (AddCircle p)) ≠
      liouvilleForm 𝓘(ℝ) (AddCircle p) :=
  (mpullback_vectorBundleTranslateDiffeomorph_liouvilleForm_eq_self_iff _).not.2
    (AddCircle.timeForm_ne_zero p)

/-- *Fibre translation by $`d\theta` is not a cotangent lift.* On the circle
$`\mathbb{R} / p\mathbb{Z}`, translating the fibres of the cotangent bundle by $`d\theta` is not the
cotangent lift of any diffeomorphism of the circle. -/
theorem cotangent_ne_vectorBundleTranslateDiffeomorph_timeForm
    (h : AddCircle p ≃ₘ⟮𝓘(ℝ), 𝓘(ℝ)⟯ AddCircle p) :
    h.cotangent ≠
      vectorBundleTranslateDiffeomorph (SmoothForm.degreeOneEquiv (AddCircle.timeForm p))
        (SmoothForm.degreeOneEquiv (AddCircle.timeForm p)).contMDiff :=
  h.cotangent_ne_vectorBundleTranslateDiffeomorph (AddCircle.timeForm_ne_zero p)

end TauCeti.Examples.CotangentCircleTranslation
