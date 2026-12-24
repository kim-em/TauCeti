/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Plane.XDy
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Magnetic
public import TauCeti.Geometry.Symplectic.Cotangent.Fiberwise
public import TauCeti.Topology.Algebra.Module.Alternating.TopDegree
import scripts.DocRoles

set_option doc.verso true

/-!
# Examples: the magnetic fibre translation on $`T\cdot\mathbb{R}` and $`T\cdot\mathbb{R}^2`

The fibre translation $`\Psi_{\sigma}(q, p) = (q, p - \sigma_q)` of a cotangent space by a one-form
$`\sigma` pulls the canonical symplectic form $`\omega = -d(p dq)` back to the magnetic form
$`\omega + \pi^*d\sigma`
({name}`TauCeti.strongDualCotangentSymplecticForm_fderiv_cotangentFiberTranslate` in the linear
model, {name}`TauCeti.CotangentBundle.mpullback_vectorBundleTranslateDiffeomorph_neg_symplecticForm`
on the cotangent bundle of a manifold). This file tests that identity in the two lowest dimensions.

* *On $`T\cdot\mathbb{R}` the magnetic term vanishes.* Every one-form $`\sigma = f(q) dq` on the
  line is closed, since there are no nonzero two-forms on $`\mathbb{R}`. The translation pulls
  $`p dq` back to $`(p - f(q)) dq`
  ({forward (full := TauCeti.Examples.MagneticTranslation.cotangentLiouvilleForm_cotangentFiberTranslate_real_apply)}`cotangentLiouvilleForm_cotangentFiberTranslate_real_apply`)
  and preserves $`\omega`
  ({forward (full := TauCeti.Examples.MagneticTranslation.strongDualCotangentSymplecticForm_fderiv_cotangentFiberTranslate_real)}`strongDualCotangentSymplecticForm_fderiv_cotangentFiberTranslate_real`).
  On the cotangent bundle of the line every exact magnetic form is the canonical one
  ({forward (full := TauCeti.Examples.MagneticTranslation.CotangentBundle.magneticSymplecticForm_real)}`CotangentBundle.magneticSymplecticForm_real`).
  So $`T\cdot\mathbb{R}` cannot detect the sign of the magnetic term.
* *On $`T\cdot\mathbb{R}^2` with $`\sigma = x dy` it does not.* Here $`d\sigma = dx \land dy`, and
  the translation pulls $`\omega` back to $`\omega + dx \land dy`, read on the base components of
  the two tangent vectors
  ({forward (full := TauCeti.Examples.MagneticTranslation.strongDualCotangentSymplecticForm_fderiv_cotangentFiberTranslate_realPlaneXDy)}`strongDualCotangentSymplecticForm_fderiv_cotangentFiberTranslate_realPlaneXDy`).
  On the horizontal coordinate vectors $`\partial_x` and $`\partial_y`, where $`\omega` vanishes,
  the pulled-back form takes the value $`+1`
  ({forward (full := TauCeti.Examples.MagneticTranslation.strongDualCotangentSymplecticForm_fderiv_cotangentFiberTranslate_realPlaneXDy_horizontal)}`strongDualCotangentSymplecticForm_fderiv_cotangentFiberTranslate_realPlaneXDy_horizontal`),
  which fixes the sign: the translation $`p \mapsto p - \sigma_q` pulls $`\omega` back to
  $`\omega + \pi^*d\sigma`, not to $`\omega - \pi^*d\sigma`. So the translation is not a
  symplectomorphism of $`\omega`
  ({forward (full := TauCeti.Examples.MagneticTranslation.not_forall_strongDualCotangentSymplecticForm_fderiv_cotangentFiberTranslate_realPlaneXDy)}`not_forall_strongDualCotangentSymplecticForm_fderiv_cotangentFiberTranslate_realPlaneXDy`).
  On the cotangent bundle of the plane, the smooth one-form $`x dy`
  ({name}`TauCeti.Prod.realPlaneXDyForm`) is not closed
  ({name}`TauCeti.Prod.not_isClosed_realPlaneXDyForm`), so its exact magnetic form differs from the
  canonical one
  ({forward (full := TauCeti.Examples.MagneticTranslation.CotangentBundle.magneticSymplecticForm_realPlaneXDyForm_ne)}`CotangentBundle.magneticSymplecticForm_realPlaneXDyForm_ne`),
  and the fibre translation by $`-x dy` does not preserve the canonical form
  ({forward (full := TauCeti.Examples.MagneticTranslation.CotangentBundle.mpullback_vectorBundleTranslateDiffeomorph_neg_realPlaneXDyForm_ne)}`CotangentBundle.mpullback_vectorBundleTranslateDiffeomorph_neg_realPlaneXDyForm_ne`).

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953: the exact magnetic cotangent bundles of
  Corollary D and the fibre translation $`\Psi_{\sigma}(q, p) = (q, p + \sigma_q)` relating them, in
  the opposite sign convention $`\omega = d(p dq)`.
-/

public section

noncomputable section

open scoped Manifold ContDiff

namespace TauCeti.Examples.MagneticTranslation

/-! ### The cotangent space of the line -/

/-- *On $`T\cdot\mathbb{R}` the translation by $`f dq` pulls $`p dq` back to $`(p - f) dq`.* Writing
$`f(q) = \sigma_q(1)` for the coefficient of the one-form $`\sigma = f dq` and $`p` $`=`
{lean}`x.2 1` for the momentum of the point {lean}`x`, the pulled-back Liouville form at {lean}`x`
takes a tangent vector $`(\delta q, \delta p)` to $`(p - f(q)) \delta q`. -/
theorem cotangentLiouvilleForm_cotangentFiberTranslate_real_apply
    {σ : ℝ → ℝ [⋀^Fin 1]→L[ℝ] ℝ} {x : ℝ × StrongDual ℝ ℝ} (hσ : DifferentiableAt ℝ σ x.1)
    (v : Fin 1 → ℝ × StrongDual ℝ ℝ) :
    (cotangentLiouvilleForm (cotangentFiberTranslate σ x)).compContinuousLinearMap
        (fderiv ℝ (cotangentFiberTranslate σ) x) v =
      (x.2 1 - σ x.1 ![1]) * (v 0).1 := by
  rw [cotangentLiouvilleForm_cotangentFiberTranslate hσ]
  have hσv : σ x.1 (Prod.fst ∘ v) = (v 0).1 * σ x.1 ![1] := by
    have h := (σ x.1).map_smul_univ (fun _ ↦ (v 0).1) ![1]
    simp only [Finset.univ_unique, Finset.prod_singleton, smul_eq_mul] at h
    rw [← h]
    congr 1
    funext i
    fin_cases i
    simp
  have hpv : x.2 (v 0).1 = (v 0).1 * x.2 1 := by
    rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  simp only [_root_.sub_apply, cotangentLiouvilleForm_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply, ContinuousLinearMap.coe_fst']
  rw [hσv, hpv]
  ring

/-- *On $`T\cdot\mathbb{R}` every fibre translation preserves the canonical symplectic form*, since
the magnetic term $`\pi^*d\sigma` vanishes: there are no nonzero two-forms on the line. -/
theorem strongDualCotangentSymplecticForm_fderiv_cotangentFiberTranslate_real
    {σ : ℝ → ℝ [⋀^Fin 1]→L[ℝ] ℝ} {x : ℝ × StrongDual ℝ ℝ} (hσ : DifferentiableAt ℝ σ x.1)
    (v w : ℝ × StrongDual ℝ ℝ) :
    strongDualCotangentSymplecticForm (fderiv ℝ (cotangentFiberTranslate σ) x v)
        (fderiv ℝ (cotangentFiberTranslate σ) x w) =
      strongDualCotangentSymplecticForm v w :=
  strongDualCotangentSymplecticForm_fderiv_cotangentFiberTranslate_of_extDeriv_eq_zero hσ
    (ContinuousAlternatingMap.eq_zero_of_finrank_lt _ (by simp)) v w

/-! ### The cotangent space of the plane and $`\sigma = x dy` -/

/-- *The translation by $`x dy` pulls $`\omega` back to $`\omega + dx \land dy`.* On tangent vectors
{lean}`v` and {lean}`w` of $`T\cdot\mathbb{R}^2`, with base components {lean}`v.1` $`= (a, b)` and
{lean}`w.1` $`= (c, d)`, the pulled-back form is $`\omega(v, w) + (a d - b c)`. -/
theorem strongDualCotangentSymplecticForm_fderiv_cotangentFiberTranslate_realPlaneXDy
    (x : (ℝ × ℝ) × StrongDual ℝ (ℝ × ℝ)) (v w : (ℝ × ℝ) × StrongDual ℝ (ℝ × ℝ)) :
    strongDualCotangentSymplecticForm (fderiv ℝ (cotangentFiberTranslate Prod.realPlaneXDy) x v)
        (fderiv ℝ (cotangentFiberTranslate Prod.realPlaneXDy) x w) =
      strongDualCotangentSymplecticForm v w + (v.1.1 * w.1.2 - v.1.2 * w.1.1) := by
  rw [strongDualCotangentSymplecticForm_fderiv_cotangentFiberTranslate
      (Prod.contDiff_realPlaneXDy (n := 1)).differentiable_one.differentiableAt,
    Prod.extDeriv_realPlaneXDy, ContinuousAlternatingMap.wedge_apply_one_one]
  simp only [Prod.realPlaneDx_apply, Prod.realPlaneDy_apply, Matrix.cons_val_zero]
  ring

/-- *The sign of the magnetic term.* On the horizontal coordinate vectors $`\partial_x` and
$`\partial_y` of $`T\cdot\mathbb{R}^2`, the form pulled back by the translation by $`x dy` takes the
value $`+1`, which is $`\omega(\partial_x, \partial_y) + d\sigma(\partial_x, \partial_y) = 0 + 1`.
-/
theorem strongDualCotangentSymplecticForm_fderiv_cotangentFiberTranslate_realPlaneXDy_horizontal
    (x : (ℝ × ℝ) × StrongDual ℝ (ℝ × ℝ)) :
    strongDualCotangentSymplecticForm
        (fderiv ℝ (cotangentFiberTranslate Prod.realPlaneXDy) x ((1, 0), 0))
        (fderiv ℝ (cotangentFiberTranslate Prod.realPlaneXDy) x ((0, 1), 0)) = 1 := by
  rw [strongDualCotangentSymplecticForm_fderiv_cotangentFiberTranslate_realPlaneXDy]
  simp

/-- *The translation by $`x dy` is not a symplectomorphism* of the canonical form of
$`T\cdot\mathbb{R}^2` at any point: the one-form $`x dy` is not closed. -/
theorem not_forall_strongDualCotangentSymplecticForm_fderiv_cotangentFiberTranslate_realPlaneXDy
    (x : (ℝ × ℝ) × StrongDual ℝ (ℝ × ℝ)) :
    ¬∀ v w, strongDualCotangentSymplecticForm
        (fderiv ℝ (cotangentFiberTranslate Prod.realPlaneXDy) x v)
        (fderiv ℝ (cotangentFiberTranslate Prod.realPlaneXDy) x w) =
      strongDualCotangentSymplecticForm v w := fun h ↦ by
  have h' := h ((1, 0), 0) ((0, 1), 0)
  rw [strongDualCotangentSymplecticForm_fderiv_cotangentFiberTranslate_realPlaneXDy_horizontal]
    at h'
  simp at h'

/-! ### The cotangent bundles of the line and the plane -/

namespace CotangentBundle

open TauCeti.CotangentBundle

/-- *On $`T\cdot\mathbb{R}` every exact magnetic form is the canonical one*: one-forms on a
one-dimensional manifold are closed. -/
theorem magneticSymplecticForm_real (σ : SmoothForm 𝓘(ℝ) ℝ ℝ 1) :
    magneticSymplecticForm σ = symplecticForm 𝓘(ℝ) ℝ :=
  (magneticSymplecticForm_eq_symplecticForm_iff σ).2
    (SmoothForm.isClosed_of_finrank_le (by simp) σ)

/-- On $`T\cdot\mathbb{R}` the fibre translation by any one-form preserves the canonical symplectic
form. -/
theorem mpullback_vectorBundleTranslateDiffeomorph_neg_real (σ : SmoothForm 𝓘(ℝ) ℝ ℝ 1) :
    SmoothForm.mpullback _
        (vectorBundleTranslateDiffeomorph (SmoothForm.degreeOneEquiv (-σ))
          (SmoothForm.degreeOneEquiv (-σ)).contMDiff).contMDiff (symplecticForm 𝓘(ℝ) ℝ) =
      symplecticForm 𝓘(ℝ) ℝ := by
  rw [mpullback_vectorBundleTranslateDiffeomorph_neg_symplecticForm, magneticSymplecticForm_real]

/-- On $`T\cdot\mathbb{R}^2` the exact magnetic form of $`x dy` is not the canonical symplectic
form.
-/
theorem magneticSymplecticForm_realPlaneXDyForm_ne :
    magneticSymplecticForm Prod.realPlaneXDyForm ≠ symplecticForm 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) :=
  fun h ↦ Prod.not_isClosed_realPlaneXDyForm
    ((magneticSymplecticForm_eq_symplecticForm_iff Prod.realPlaneXDyForm).1 h)

/-- On $`T\cdot\mathbb{R}^2` the fibre translation $`p \mapsto p - x dy` does not preserve the
canonical symplectic form: it pulls it back to the magnetic form $`\omega + dx \land dy`. -/
theorem mpullback_vectorBundleTranslateDiffeomorph_neg_realPlaneXDyForm_ne :
    SmoothForm.mpullback _
        (vectorBundleTranslateDiffeomorph (SmoothForm.degreeOneEquiv (-Prod.realPlaneXDyForm))
          (SmoothForm.degreeOneEquiv (-Prod.realPlaneXDyForm)).contMDiff).contMDiff
          (symplecticForm 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) ≠
      symplecticForm 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) := by
  rw [mpullback_vectorBundleTranslateDiffeomorph_neg_symplecticForm]
  exact magneticSymplecticForm_realPlaneXDyForm_ne

end CotangentBundle

end TauCeti.Examples.MagneticTranslation
