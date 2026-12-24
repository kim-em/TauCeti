/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Euler
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Liouville
public import TauCeti.Geometry.Symplectic.Liouville.Flow.Basic
public import TauCeti.Geometry.Symplectic.Liouville.VectorField.Basic
import TauCeti.Topology.FiberBundle.Separation
import scripts.DocRoles

set_option doc.verso true

/-!
# The Liouville vector field of a cotangent bundle

The cotangent bundle $`T^*M` ({name}`TauCeti.CotangentBundle` of $`I` and $`M`) carries the
Liouville form $`\lambda = p\, dq` and the canonical symplectic form $`\omega = -d\lambda`. Its
fibres are vector spaces, and the Euler vector field of the bundle
({name}`TauCeti.vectorBundleEulerField`) is the radial field $`Z = p\, \partial_p`: in the bundle
chart at a covector with coordinates $`(q, p)` it is $`(0, p)`.

This file proves that $`Z` is the Liouville vector field of the primitive $`-\lambda` of $`\omega`:
contracting $`\omega` with $`Z` gives $`\iota_Z \omega = -\lambda`
({forward}`TauCeti.CotangentBundle.symplecticForm_interior_vectorBundleEulerField`), and therefore
$`L_Z \omega = \omega` by Cartan's formula
({forward}`TauCeti.CotangentBundle.isLiouvilleVectorField_vectorBundleEulerField`). This is the
global form of {name}`TauCeti.isLiouvilleVectorField_cotangentLiouvilleField` on the linear
cotangent space, and the sign convention is the same: with $`\omega = -d\lambda`, the Liouville
primitive is $`-\lambda` and its Liouville field is $`p\, \partial_p`. Since $`Z` is vertical,
$`\lambda` vanishes on it
({forward}`TauCeti.CotangentBundle.liouvilleForm_interior_vectorBundleEulerField`). The flow of $`Z`
is the fibre dilation by $`e^t` ({name}`TauCeti.isMIntegralCurve_vectorBundleEulerField`), under
which $`\omega` scales by $`e^t`
({name (scope := "TauCeti.Geometry.Symplectic.Cotangent.Bundle.Fiberwise")}`TauCeti.CotangentBundle.mpullback_vectorBundleScalarDiffeomorph_symplecticForm`).

A diffeomorphism $`\psi : T\cdot M \to T\cdot N` with $`\psi^*\lambda_N = \lambda_M` also preserves
$`\omega`, so it carries the radial field of $`T\cdot M` to that of $`T\cdot N`
({forward}`Diffeomorph.mfderiv_apply_vectorBundleEulerField_of_mpullback_liouvilleForm`). Hence it
commutes with their flows: $`\psi` sends $`c p` to $`c \psi(p)` for every $`c > 0`
({forward}`Diffeomorph.apply_mk_smul_of_mpullback_liouvilleForm`). This positive homogeneity is the
first step in identifying such a $`\psi` with the cotangent lift of a diffeomorphism of the bases,
which is done in {module -checked}`TauCeti.Geometry.Symplectic.Cotangent.Bundle.Classification`.

## Main results

* {forward}`TauCeti.CotangentBundle.liouvilleForm_interior_vectorBundleEulerField`:
  $`\iota_Z \lambda = 0`.
* {forward}`TauCeti.CotangentBundle.symplecticForm_interior_vectorBundleEulerField`:
  $`\iota_Z \omega = -\lambda`.
* {forward}`TauCeti.CotangentBundle.isLiouvilleVectorField_vectorBundleEulerField`:
  $`L_Z \omega = \omega`.
* {forward}`Diffeomorph.mfderiv_apply_vectorBundleEulerField_of_mpullback_liouvilleForm`: a
  diffeomorphism of cotangent bundles preserving the Liouville forms preserves the radial fields.
* {forward}`Diffeomorph.apply_mk_smul_of_mpullback_liouvilleForm`: such a diffeomorphism commutes
  with the positive fibre dilations.

## References

* D. McDuff, D. Salamon, _Introduction to Symplectic Topology_, 3rd ed., Oxford, 2017,
  Chapter 3 (cotangent bundles, Liouville vector fields and hypersurfaces of contact type).
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §1.2.
-/

public section

noncomputable section

open Bundle
open scoped Manifold ContDiff

namespace TauCeti

namespace CotangentBundle

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The radial field $`p\, \partial_p` is vertical, so the Liouville form vanishes on it:
$`\iota_Z \lambda = 0`. -/
@[simp]
theorem liouvilleForm_interior_vectorBundleEulerField [IsManifold I 2 M] :
    RoughForm.interior (vectorBundleEulerField I) (liouvilleForm I M).val = 0 := by
  funext z
  ext v
  simp [RoughForm.interior_apply, liouvilleForm_apply]

variable [IsManifold I ∞ M]

/-- *The radial field $`p\, \partial_p` is the Liouville field of $`-\lambda`.* Contracting the
canonical symplectic form $`\omega = -d\lambda` of the cotangent bundle with its Euler vector field
gives minus the Liouville form: $`\iota_Z \omega = -\lambda`. -/
theorem symplecticForm_interior_vectorBundleEulerField :
    RoughForm.interior (vectorBundleEulerField I) (symplecticForm I M).val =
      -(liouvilleForm I M).val := by
  funext z
  ext v
  -- Read both sides in the chart at `z`, where the Euler field is `(0, p)`.
  have hl := inChartAt_liouvilleForm z (mem_extChartAt_target z)
  rw [RoughForm.inChartAt_extChartAt_self] at hl
  -- This is the linear identity `ι_{p ∂_p} ω = -λ` at the chart point.
  have h := strongDualCotangentSymplecticForm_cotangentLiouvilleField
    (extChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z z) (v 0)
  -- `symplecticForm_apply` is stated on `Fin 2`, so `simp` cannot use it at `Fin (1 + 1)`.
  rw [RoughForm.interior_apply, symplecticForm_apply]
  -- A family `v` indexed by `Fin 1` is the constant family at `v 0`.
  simp only [Pi.neg_apply, hl, vectorBundleEulerField_eq_trivializationAt,
    ← Manifold.extChartAt_totalSpace_apply_snd (IB := I), cotangentLiouvilleField_apply,
    show (fun _ ↦ v 0) = v from (eq_const_of_subsingleton v 0).symm] at h ⊢
  -- The two sides now agree up to definitional unfolding: `Bundle.Trivial _ ℝ z` is `ℝ`.
  exact h

/-- $`\iota_Z \omega = -\lambda` for the radial field $`Z = p\, \partial_p`, with the right side
read as the underlying form of the smooth form $`-\lambda`: the form in which Liouville domains and
their completions take their primitive. -/
theorem symplecticForm_interior_vectorBundleEulerField_eq_coe_neg :
    RoughForm.interior (vectorBundleEulerField I) (symplecticForm I M).val =
      (-liouvilleForm I M).val := by
  rw [NegMemClass.coe_neg, symplecticForm_interior_vectorBundleEulerField]

/-- *The radial field $`p\, \partial_p` is a Liouville vector field* of the canonical symplectic
form of the cotangent bundle: $`L_Z \omega = \omega`, for the Euler vector field $`Z` of
$`T\cdot M`. -/
theorem isLiouvilleVectorField_vectorBundleEulerField :
    IsLiouvilleVectorField (symplecticForm I M).val (vectorBundleEulerField I) := by
  have h := isLiouvilleVectorField_mextDeriv_of_interior_eq
    ((-liouvilleForm I M).isSmoothForm.of_le (by simp))
    ((contMDiff_vectorBundleEulerField (m := 1)).mdifferentiable one_ne_zero)
    (by rw [mextDeriv_neg_liouvilleForm, symplecticForm_interior_vectorBundleEulerField_eq_coe_neg])
  rwa [mextDeriv_neg_liouvilleForm] at h

/-! ### Diffeomorphisms preserving the Liouville form -/

section Symmetry

variable {F H' : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H']
  {J : ModelWithCorners ℝ F H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold J ∞ N]

/-- *Liouville-preserving diffeomorphisms preserve the radial field.* A diffeomorphism
$`\psi : T\cdot M \to T\cdot N` pulling the Liouville form $`\lambda_N` back to $`\lambda_M` carries
the radial field $`p\, \partial_p` of $`T\cdot M` to that of $`T\cdot N`. It preserves
$`\omega = -d\lambda` as well, and the radial fields are the vector fields $`Z` with
$`\iota_Z \omega = -\lambda`. -/
theorem _root_.Diffeomorph.mfderiv_apply_vectorBundleEulerField_of_mpullback_liouvilleForm
    (ψ : CotangentBundle I M ≃ₘ⟮I.prod 𝓘(ℝ, E →L[ℝ] ℝ), J.prod 𝓘(ℝ, F →L[ℝ] ℝ)⟯
      CotangentBundle J N)
    (hψ : SmoothForm.mpullback ψ ψ.contMDiff (liouvilleForm J N) = liouvilleForm I M)
    (z : CotangentBundle I M) :
    mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (J.prod 𝓘(ℝ, F →L[ℝ] ℝ)) ψ z (vectorBundleEulerField I z) =
      vectorBundleEulerField J (ψ z) := by
  have hω : SmoothForm.mpullback ψ ψ.contMDiff (symplecticForm J N) = symplecticForm I M := by
    rw [symplecticForm_eq_neg_mextDerivₗ, symplecticForm_eq_neg_mextDerivₗ, map_neg,
      ← SmoothForm.mextDerivₗ_mpullback, hψ]
  have hliouville : mpullback _ _ ψ (-(liouvilleForm J N).val) = -(liouvilleForm I M).val := by
    rw [← NegMemClass.coe_neg, ← SmoothForm.coe_mpullback ψ ψ.contMDiff, map_neg, hψ,
      NegMemClass.coe_neg]
  exact ψ.isLocalDiffeomorph.mfderiv_apply_eq_of_interior_eq
    isSymplectic_symplecticForm.isNondegenerate hω hliouville
    symplecticForm_interior_vectorBundleEulerField symplecticForm_interior_vectorBundleEulerField z

variable [T2Space N] [J.Boundaryless]

/-- *Liouville-preserving diffeomorphisms commute with positive fibre dilations.* Let
$`\psi : T\cdot M \to T\cdot N` be a diffeomorphism pulling the Liouville form $`\lambda_N` back to
$`\lambda_M`. If {lean}`ψ` sends the covector $`p` at $`x` to the covector $`q` at $`y`, then it
sends $`c p` to $`c q` for every $`c > 0`. The dilations by $`e^t` are the flow of the radial
fields, which {lean}`ψ` preserves. -/
theorem _root_.Diffeomorph.apply_mk_smul_of_mpullback_liouvilleForm
    (ψ : CotangentBundle I M ≃ₘ⟮I.prod 𝓘(ℝ, E →L[ℝ] ℝ), J.prod 𝓘(ℝ, F →L[ℝ] ℝ)⟯
      CotangentBundle J N)
    (hψ : SmoothForm.mpullback ψ ψ.contMDiff (liouvilleForm J N) = liouvilleForm I M)
    (z : CotangentBundle I M) {c : ℝ} (hc : 0 < c) :
    ψ ⟨z.proj, c • z.snd⟩ = ⟨(ψ z).proj, c • (ψ z).snd⟩ := by
  -- `ψ` maps the dilation curve `t ↦ e^t z` to an integral curve of the radial field of `T*N`
  -- through `ψ z`, which is the dilation curve `t ↦ e^t ψ z` by uniqueness.
  have hcurve := isMIntegralCurve_iff_isMIntegralCurveOn.2
    (((isMIntegralCurve_vectorBundleEulerField (I := I) z).isMIntegralCurveOn Set.univ
      ).map_of_mfderiv_eq (fun _ _ ↦ ψ.mdifferentiable (by simp) _)
      fun _ _ ↦ ψ.mfderiv_apply_vectorBundleEulerField_of_mpullback_liouvilleForm hψ _)
  have h := isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (t₀ := 0)
    (contMDiff_vectorBundleEulerField (m := 1)) hcurve
    (isMIntegralCurve_vectorBundleEulerField (I := J) (ψ z)) (by simp)
  simpa [Real.exp_log hc] using congrFun h (Real.log c)

end Symmetry

end CotangentBundle

end TauCeti
