/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Symplectic
public import TauCeti.Topology.ComplexProjectiveSpace.Conjugation
import Mathlib.Analysis.Normed.Affine.MazurUlam
import TauCeti.Geometry.Diffeomorphism.Sphere
import TauCeti.Geometry.Manifold.Submersion.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Complex conjugation of $`\mathbb{CP}^n` reverses the Fubini–Study form

Complex conjugation $`[x] \mapsto [\overline{x}]` of $`\mathbb{CP}^n`
({name}`TauCeti.ComplexProjectiveSpace.conjugation`) is the descent of coordinatewise conjugation of
the unit sphere, a real linear isometry of $`\mathbb{C}^{n+1}`.

* *Smoothness.* On the unit sphere $`S^{2n+1}` conjugation is the restriction of a real linear
  isometry, hence smooth, and the Hopf projection $`\operatorname{mk} : S^{2n+1} \to \mathbb{CP}^n`
  is a surjective submersion intertwining the two maps. So conjugation is a smooth involution of
  $`\mathbb{CP}^n` ({forward}`TauCeti.ComplexProjectiveSpace.contMDiff_conjugation`,
  {name}`TauCeti.ComplexProjectiveSpace.conjugation_conjugation`).
* *The Fubini–Study form changes sign.* Conjugation reverses the Hermitian inner product,
  $`\langle \overline{x}, \overline{y} \rangle_{\mathbb{C}} = \overline{\langle x, y \rangle_{\mathbb{C}}}`,
  so it multiplies the symplectic form
  $`\operatorname{Im} \langle \cdot, \cdot \rangle_{\mathbb{C}}` of $`\mathbb{C}^{n+1}` by $`-1`.
  The Fubini–Study form is characterized by its pullback
  $`\pi^{-1} \operatorname{Im} \langle \cdot, \cdot \rangle_{\mathbb{C}}` to the sphere
  ({name}`TauCeti.ComplexProjectiveSpace.eq_fubiniStudyForm_iff`), so conjugation pulls it back to
  its negative: $`\operatorname{conjugation}^* \omega_{FS} = -\omega_{FS}`
  ({forward}`TauCeti.ComplexProjectiveSpace.mpullback_conjugation_fubiniStudyForm`). Conjugation is
  an antisymplectic involution of $`(\mathbb{CP}^n, \omega_{FS})`, unlike the unitary maps, which
  preserve $`\omega_{FS}`
  ({name (scope := "TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Unitary")}`TauCeti.ComplexProjectiveSpace.mpullback_smul_fubiniStudyForm`).

This is how conjugation enters the comparison of the coadjoint orbit of rank-two projectors of
$`U(3)` with the Plücker pullback of the Fubini–Study form, in
{module -checked}`TauCeti.Geometry.Symplectic.Coadjoint.ComplexProjectiveSpace.Plucker`.

## Main results

* {forward}`TauCeti.ComplexProjectiveSpace.contMDiff_conjugation`: conjugation of $`\mathbb{CP}^n`
  is smooth.
* {forward}`TauCeti.ComplexProjectiveSpace.mpullback_conjugation_fubiniStudyForm`: it pulls the
  Fubini–Study form back to its negative.
-/

public section

noncomputable section

open Metric
open scoped ContDiff Manifold InnerProductSpace

namespace TauCeti.ComplexProjectiveSpace

variable {n : ℕ}

variable (n) in
/-- Coordinatewise conjugation of $`\mathbb{C}^{n+1}`, the conjugation of the standard orthonormal
basis, read as a real linear isometry so that it acts on the unit sphere. -/
private def realConj : EuclideanSpace ℂ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin (n + 1)) :=
  (EuclideanSpace.basisFun (Fin (n + 1)) ℂ).conjugation.toIsometryEquiv.toRealLinearIsometryEquiv

private theorem realConj_apply (x : EuclideanSpace ℂ (Fin (n + 1))) :
    realConj n x = (EuclideanSpace.basisFun (Fin (n + 1)) ℂ).conjugation x := by
  simp [realConj]

/-- Conjugation lifts along the Hopf projection to the action of {name}`realConj` on the sphere. -/
private theorem conjugation_mk_eq_mk_smul (x : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :
    conjugation n (mk n x) = mk n (realConj n • x) := by
  rw [conjugation_mk]
  exact congrArg (mk n) (Subtype.ext (by rw [LinearIsometryEquiv.coe_smul_unitSphere,
    realConj_apply]))

/-- *Conjugation of $`\mathbb{CP}^n` is smooth*: it lifts along the surjective submersion {name}`mk`
to the restriction of a real linear isometry to the sphere. -/
theorem contMDiff_conjugation {r : ℕ∞ω} :
    ContMDiff 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) r (conjugation n) :=
  ((isSubmersion_mk r).contMDiff_comp_iff (mk_surjective n) le_rfl).1 <|
    ((contMDiff_mk r).comp (contMDiff_const_smul (realConj n))).congr fun x ↦
      conjugation_mk_eq_mk_smul x

/-- *Conjugation reverses the Fubini–Study form*:
$`\operatorname{conjugation}^* \omega_{FS} = -\omega_{FS}`, so conjugation is an antisymplectic
involution of $`(\mathbb{CP}^n, \omega_{FS})`. It reverses the Hermitian inner product of
$`\mathbb{C}^{n+1}`, so it multiplies the restriction of
$`\operatorname{Im} \langle \cdot, \cdot \rangle_{\mathbb{C}}` to the sphere, which is $`\pi` times
the pullback of $`\omega_{FS}`, by $`-1`. -/
@[simp]
theorem mpullback_conjugation_fubiniStudyForm :
    SmoothForm.mpullback (conjugation n) contMDiff_conjugation (fubiniStudyForm n) =
      -fubiniStudyForm n := by
  have hL (u w : EuclideanSpace ℂ (Fin (n + 1))) :
      (⟪realConj n u, realConj n w⟫_ℂ).im = -1 * (⟪u, w⟫_ℂ).im := by
    rw [realConj_apply, realConj_apply, OrthonormalBasis.inner_conjugation_conjugation,
      Complex.conj_im, neg_one_mul]
  refine neg_eq_iff_eq_neg.1 (eq_fubiniStudyForm_iff.2 ?_)
  rw [map_neg, SmoothForm.mpullback_mpullback_of_comp_eq (contMDiff_mk ∞) contMDiff_conjugation
      (contMDiff_const_smul (realConj n)) (contMDiff_mk ∞) (funext conjugation_mk_eq_mk_smul),
    mpullback_mk_fubiniStudyForm, map_smul,
    mpullback_mpullback_coe_sphere_of_im_inner_map_map_eq_mul _
      ((realConj n).toContinuousLinearEquiv : EuclideanSpace ℂ (Fin (n + 1)) →L[ℝ] _) (-1) hL
      (LinearIsometryEquiv.coe_smul_unitSphere _)]
  module

end TauCeti.ComplexProjectiveSpace
