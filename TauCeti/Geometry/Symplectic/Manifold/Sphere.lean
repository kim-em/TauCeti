/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Orientation.Sphere.Basic
public import TauCeti.Geometry.Symplectic.Manifold.Orientation
public import TauCeti.Geometry.Symplectic.Manifold.Rescale
public import TauCeti.Geometry.Symplectic.Manifold.TwoForm
public import Mathlib.LinearAlgebra.CrossProduct
import TauCeti.Analysis.InnerProductSpace.Euclidean.CrossProduct
import TauCeti.Geometry.Symplectic.Manifold.Surface
import scripts.DocRoles

set_option doc.verso true

/-!
# The volume form of a two-sphere is symplectic

Let $`E` be an oriented real inner product space of dimension three. The volume form
$`\operatorname{vol}(u, \cdot, \cdot)` of its unit sphere ({name}`Orientation.sphereVolumeForm`) is
a nowhere-vanishing two-form on a surface, so it is closed and nondegenerate
({name}`TauCeti.SmoothTwoForm.isSymplectic_iff_forall_ne_zero_of_finrank_eq_two`): the two-sphere is
a symplectic manifold.

For the unit sphere $`S^2 \subset \mathbb{R}^3` with the standard orientation of $`\mathbb{R}^3`,
this volume form is the *area form* $`\sigma_x(v, w) = x \cdot (v \times w)`
({forward}`TauCeti.sphereAreaForm`). The symplectic orientation of $`\sigma` is the outward-normal
orientation of $`S^2` ({forward}`TauCeti.orientation_sphereAreaForm`). Since rescaling an area form
by a constant keeps or reverses its orientation according to the sign of the constant
({name}`TauCeti.SmoothTwoForm.IsNondegenerate.orientation_smul_of_pos`,
{name}`TauCeti.SmoothTwoForm.IsNondegenerate.orientation_smul_of_neg`), the symplectic orientation
of $`r \sigma`, $`r \ne 0`, is the outward-normal orientation of $`S^2` when $`r > 0` and its
opposite when $`r < 0`. Hence a smooth map onto $`S^2` pulling $`r \sigma` back to a nondegenerate
two-form $`\tau` preserves or reverses orientation, from the symplectic orientation of $`\tau` to
the outward-normal orientation, according to the sign of $`r`.

## Main definitions

* {forward}`TauCeti.sphereAreaForm`: the area form $`\sigma_x(v, w) = x \cdot (v \times w)` of
  $`S^2`.

## Main results

* {forward}`Orientation.isSymplectic_sphereVolumeForm`: the volume form of a two-sphere is
  symplectic.
* {forward}`TauCeti.sphereAreaForm_eq_sphereVolumeForm`: the area form of $`S^2` is the volume form
  of the unit sphere for the standard orientation of $`\mathbb{R}^3`.
* {forward}`TauCeti.eval₂_sphereAreaForm`: the area form of $`S^2` is the triple product.
* {forward}`TauCeti.isSymplectic_sphereAreaForm`: the area form of $`S^2` is symplectic.
* {forward}`TauCeti.orientation_sphereAreaForm`: the symplectic orientation of $`\sigma` is the
  outward-normal orientation of $`S^2`.
* {forward}`TauCeti.orientation_smul_sphereAreaForm_of_pos`,
  {forward}`TauCeti.orientation_smul_sphereAreaForm_of_neg`: the symplectic orientation of
  $`r \sigma` on $`S^2`.
* {forward}`TauCeti.SmoothTwoForm.IsNondegenerate.isOrientationPreservingAt_orientation_sphereOrientation`,
  {forward}`TauCeti.SmoothTwoForm.IsNondegenerate.isOrientationReversingAt_orientation_sphereOrientation`:
  a smooth map onto $`S^2` pulling $`r \sigma` back to a nondegenerate form $`\tau` preserves
  ($`r > 0`) or reverses ($`r < 0`) orientation from the symplectic orientation of $`\tau` to that
  of $`S^2`.
* {forward}`TauCeti.isSmoothForm_sphereAreaForm` and {forward}`TauCeti.mextDeriv_sphereAreaForm`:
  the area form of $`S^2` is continuously differentiable and closed, as the integral over spheres
  requires.

## References

* D. McDuff, D. Salamon, _Introduction to Symplectic Topology_, third edition, Oxford University
  Press, 2017, Section 3.1 (area forms on surfaces).
-/

public section

noncomputable section

open Metric Module Matrix WithLp
open scoped Manifold ContDiff EuclideanSpace

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (finrank ℝ E = 2 + 1)]

/-- *The volume form of a two-sphere is symplectic.* On the unit sphere of an oriented
three-dimensional real inner product space, the volume form $`\operatorname{vol}(u, \cdot, \cdot)`
is a nowhere-vanishing two-form on a surface, hence closed and nondegenerate. -/
theorem _root_.Orientation.isSymplectic_sphereVolumeForm (o : Orientation ℝ E (Fin (2 + 1))) :
    SmoothTwoForm.IsSymplectic o.sphereVolumeForm :=
  (SmoothTwoForm.isSymplectic_iff_forall_ne_zero_of_finrank_eq_two finrank_euclideanSpace_fin).2
    o.sphereVolumeForm_apply_ne_zero

/-! ### The area form of the unit sphere of $`\mathbb{R}^3` -/

/-- Euclidean three-space. -/
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- The unit sphere of `ℝ³`. -/
local notation "S²" => sphere (0 : ℝ³) 1

/-- The outward-normal orientation of the unit sphere of `ℝ³`, for the standard orientation. -/
local notation "o_S²" =>
  Orientation.sphereOrientation
    (Module.Basis.orientation (OrthonormalBasis.toBasis (EuclideanSpace.basisFun (Fin 3) ℝ)))

/-- The inclusion of the unit sphere into `ℝ³`. -/
local notation "ι" => ((↑) : S² → ℝ³)

/-- The *area form of the unit two-sphere* $`S^2 \subset \mathbb{R}^3`,
$`\sigma_x(v, w) = x \cdot (v \times w)` ({forward}`TauCeti.eval₂_sphereAreaForm`): the volume form
of the sphere for the outward normal and the standard orientation of $`\mathbb{R}^3`. It is
symplectic ({forward}`TauCeti.isSymplectic_sphereAreaForm`). -/
def sphereAreaForm : SmoothTwoForm (𝓡 2) S² :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation.sphereVolumeForm

/-- The area form of $`S^2` is the volume form of the unit sphere for the standard orientation of
$`\mathbb{R}^3`. -/
theorem sphereAreaForm_eq_sphereVolumeForm :
    sphereAreaForm = (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation.sphereVolumeForm :=
  (rfl)

/-- The area form of $`S^2` evaluates tangent vectors $`v, w` at {lean}`x`, read in $`\mathbb{R}^3`,
as the triple product $`x \cdot (v \times w)`. -/
theorem eval₂_sphereAreaForm (x : S²) (v w : TangentSpace (𝓡 2) x) :
    SmoothBundleForm.eval₂ sphereAreaForm x v w =
      ofLp (x : ℝ³) ⬝ᵥ ofLp (mvfderiv (𝓡 2) ι x v) ⨯₃ ofLp (mvfderiv (𝓡 2) ι x w) := by
  rw [SmoothBundleForm.eval₂_apply, sphereAreaForm, Orientation.sphereVolumeForm_apply,
    ← EuclideanSpace.volumeForm_basisFun_orientation_three]
  congr 1
  ext i : 1
  fin_cases i <;> rfl

/-- The area form of $`S^2` is symplectic. -/
theorem isSymplectic_sphereAreaForm : sphereAreaForm.IsSymplectic :=
  Orientation.isSymplectic_sphereVolumeForm _

/-- The area form of $`S^2` is continuously differentiable, the regularity at which it is integrated
over spheres
({name (scope := "TauCeti.Geometry.Manifold.DifferentialForm.Integration.Sphere")}`TauCeti.sphereIntegral`).
-/
theorem isSmoothForm_sphereAreaForm : IsSmoothForm (𝓡 2) 1 sphereAreaForm.val :=
  sphereAreaForm.isSmoothForm.of_le (by simp)

/-- The area form of $`S^2` is closed: its manifold exterior derivative vanishes. -/
theorem mextDeriv_sphereAreaForm : mextDeriv sphereAreaForm.val = 0 :=
  (SmoothForm.isClosed_def _).1 isSymplectic_sphereAreaForm.isClosed

/-! ### The symplectic orientation of $`r \sigma` -/

/-- *The symplectic orientation of the area form of $`S^2`* is the outward-normal orientation of
$`S^2`. -/
theorem orientation_sphereAreaForm :
    isSymplectic_sphereAreaForm.isNondegenerate.orientation finrank_euclideanSpace_fin = o_S² := by
  simp only [SmoothTwoForm.IsNondegenerate.orientation_eq_ofTopForm,
    Orientation.sphereOrientation_def, sphereAreaForm_eq_sphereVolumeForm]

/-- *The symplectic orientation of $`r \sigma` for $`r > 0`* is the outward-normal orientation of
$`S^2`. -/
theorem orientation_smul_sphereAreaForm_of_pos {r : ℝ} (hr : 0 < r) :
    (isSymplectic_sphereAreaForm.isNondegenerate.smul r hr.ne').orientation
      finrank_euclideanSpace_fin = o_S² := by
  rw [isSymplectic_sphereAreaForm.isNondegenerate.orientation_smul_of_pos _ hr,
    orientation_sphereAreaForm]

/-- *The symplectic orientation of $`r \sigma` for $`r < 0`* is the opposite of the outward-normal
orientation of $`S^2`. -/
theorem orientation_smul_sphereAreaForm_of_neg {r : ℝ} (hr : r < 0) :
    (isSymplectic_sphereAreaForm.isNondegenerate.smul r hr.ne).orientation
      finrank_euclideanSpace_fin = -o_S² := by
  rw [isSymplectic_sphereAreaForm.isNondegenerate.orientation_smul_of_neg _ hr,
    orientation_sphereAreaForm]

/-! ### Symplectic maps onto $`(S^2, r \sigma)` -/

namespace SmoothTwoForm.IsNondegenerate

variable {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold I ∞ N] {τ : SmoothTwoForm I N} (hτ : τ.IsNondegenerate) (h2 : finrank ℝ E = 2)
  {r : ℝ}

/-- A smooth map {lean}`Φ` onto $`S^2` pulling $`r \sigma`, $`r > 0`, back to a nondegenerate
two-form {lean}`τ` carries the symplectic orientation of {lean}`τ` to the outward-normal orientation
of $`S^2`. -/
theorem isOrientationPreservingAt_orientation_sphereOrientation {Φ : N → S²}
    (hΦ : ContMDiff I (𝓡 2) ∞ Φ) (hr : 0 < r)
    (h : SmoothForm.mpullback Φ hΦ (r • sphereAreaForm) = τ) (x : N) :
    Manifold.Orientation.IsOrientationPreservingAt (hτ.orientation h2) o_S² Φ x := by
  rw [← orientation_smul_sphereAreaForm_of_pos hr]
  exact hτ.isOrientationPreservingAt_orientation h2 _ finrank_euclideanSpace_fin hΦ h x

/-- A smooth map {lean}`Φ` onto $`S^2` pulling $`r \sigma`, $`r < 0`, back to a nondegenerate
two-form {lean}`τ` reverses orientation from the symplectic orientation of {lean}`τ` to the
outward-normal orientation of $`S^2`. -/
theorem isOrientationReversingAt_orientation_sphereOrientation {Φ : N → S²}
    (hΦ : ContMDiff I (𝓡 2) ∞ Φ) (hr : r < 0)
    (h : SmoothForm.mpullback Φ hΦ (r • sphereAreaForm) = τ) (x : N) :
    Manifold.Orientation.IsOrientationReversingAt (hτ.orientation h2) o_S² Φ x := by
  rw [← Manifold.Orientation.isOrientationPreservingAt_neg_right,
    ← orientation_smul_sphereAreaForm_of_neg hr]
  exact hτ.isOrientationPreservingAt_orientation h2 _ finrank_euclideanSpace_fin hΦ h x

end SmoothTwoForm.IsNondegenerate

end TauCeti
