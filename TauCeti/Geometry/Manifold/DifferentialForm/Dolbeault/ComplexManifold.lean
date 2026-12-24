/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
public import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.Basic
import TauCeti.Analysis.Calculus.FDeriv.AlmostComplexType
import TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars
import scripts.DocRoles

set_option doc.verso true

/-!
# The Dolbeault operators on a complex manifold

Let $`M` be a complex manifold modelled on $`\mathcal{I}(\mathbb{C}, E)`, regarded as a real
manifold modelled on $`\mathcal{I}(\mathbb{R}, E)` with the same charts, and let
$`J = \operatorname{ofComplexManifold}(E, M)` be its almost complex structure, multiplication by
$`i` on every tangent space. On an arbitrary almost complex manifold the exterior derivative of a
form of type $`(p,q)` has components of the four types $`(p+2,q-1)`, $`(p+1,q)`, $`(p,q+1)` and
$`(p-1,q+2)`. On a complex manifold the outer two vanish, so that $`d = \partial + \bar{\partial}`
on complex-valued smooth forms of every degree. Taking the components of $`d^2 = 0` of the three
possible types, as in
{name}`TauCeti.SmoothAlmostComplexStructure.del_del_eq_zero_of_mextDerivₗ_eq_del_add_delBar` and its
companions, then gives

* $`\partial^2 = 0`,
* $`\bar{\partial}^2 = 0`,
* $`\partial \bar{\partial} + \bar{\partial} \partial = 0`,

so that $`\bar{\partial}` is the differential of the Dolbeault complexes of a complex manifold.

The vanishing is checked in the holomorphic chart at each point. There the tangent coordinates are
related by the derivatives of holomorphic coordinate changes, which are complex linear, so the
coordinate expression of a form of type $`(p,q)` has type $`(p,q)` for the constant structure given
by multiplication by $`i`, and so do its derivatives. The pointwise statement
{name}`ContinuousAlternatingMap.typeProjection_alternatizeUncurryFin_eq_zero_of_forall_isOfType`
then shows that the alternation of the derivative, the exterior derivative, has components of the
types $`(p+1,q)` and $`(p,q+1)` only. No finite-dimensionality of $`E` is needed.

## Main declarations

* {forward}`TauCeti.SmoothForm.IsOfType.typeProjection_mextDerivₗ_eq_zero_ofComplexManifold`: on a
  complex manifold, the exterior derivative of a form of type $`(p,q)` has components of the types
  $`(p+1,q)` and $`(p,q+1)` only.
* {forward}`TauCeti.SmoothAlmostComplexStructure.mextDerivₗ_eq_del_add_delBar_ofComplexManifold`:
  $`d = \partial + \bar{\partial}` on a complex manifold.
* {forward}`TauCeti.SmoothAlmostComplexStructure.del_del_ofComplexManifold`,
  {forward}`TauCeti.SmoothAlmostComplexStructure.delBar_delBar_ofComplexManifold`,
  {forward}`TauCeti.SmoothAlmostComplexStructure.del_delBar_add_delBar_del_ofComplexManifold`:
  $`\partial^2 = 0`, $`\bar{\partial}^2 = 0` and
  $`\partial \bar{\partial} + \bar{\partial} \partial = 0` on a complex manifold.
* {forward}`TauCeti.SmoothAlmostComplexStructure.delBarType_delBarType_ofComplexManifold`:
  $`\bar{\partial}^2 = 0` on forms of type $`(p,q)`.

## References

* Daniel Huybrechts, _Complex Geometry: An Introduction_, Universitext, Springer, 2005,
  Sections 1.3 and 2.6.
-/

public section

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology TauCeti.ComplexManifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {k : ℕ}

open SmoothAlmostComplexStructure

namespace SmoothForm

variable {φ : SmoothForm 𝓘(ℝ, E) M F k} {p q P Q : ℕ}

/-- In the chart at {lean}`x`, the coordinate expression of a form of type $`(p,q)` has type
$`(p,q)` for multiplication by $`i`. -/
private theorem IsOfType.inChartAt_isOfType (hφ : φ.IsOfType (ofComplexManifold E M) p q) (x : M)
    {z : E} (hz : z ∈ (extChartAt 𝓘(ℝ, E) x).target) :
    (RoughForm.inChartAt φ.val x z).IsOfType (Complex.I • ContinuousLinearMap.id ℝ E) p q := by
  have h := hφ.apply ((extChartAt 𝓘(ℝ, E) x).symm z)
  rw [toEndomorphism_ofComplexManifold] at h
  have heq : RoughForm.inChartAt φ.val x z =
      (φ.val ((extChartAt 𝓘(ℝ, E) x).symm z)).compContinuousLinearMap
        (mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x).symm (range 𝓘(ℝ, E)) z) := by
    ext v
    rw [RoughForm.inChartAt_apply]
    exact (ContinuousAlternatingMap.compContinuousLinearMap_apply _ _ _).symm
  rw [heq]
  exact h.compContinuousLinearMap fun w ↦
    (mfderivWithin_extChartAt_symm_smul ℝ (𝕜' := ℂ) hz Complex.I w).symm

/-- *$`d` has two bidegrees on a complex manifold.* The exterior derivative of a smooth form of
type $`(p,q)` on a complex manifold has no component of type $`(P,Q)` other than $`(p+1,q)` and
$`(p,q+1)`. -/
theorem IsOfType.typeProjection_mextDerivₗ_eq_zero_ofComplexManifold
    (hφ : φ.IsOfType (ofComplexManifold E M) p q) (h₁ : (P, Q) ≠ (p + 1, q))
    (h₂ : (P, Q) ≠ (p, q + 1)) :
    (ofComplexManifold E M).typeProjection P Q (mextDerivₗ 𝓘(ℝ, E) k φ) = 0 :=
  Subtype.ext <| funext fun x ↦ by
    -- In the chart at `x`, the almost complex structure is the constant structure `L`, and the
    -- coordinate expression `f` of `φ` has type `(p,q)` for `L`, so every derivative of `f` has
    -- type `(p,q)` for `L`.
    set L : E →L[ℝ] E := Complex.I • ContinuousLinearMap.id ℝ E
    set f := RoughForm.inChartAt φ.val x
    have hL (v : E) : L (L v) = -v := by
      simp [L, smul_smul]
    have hη (v : E) :
        (fderivWithin ℝ f (range 𝓘(ℝ, E)) (extChartAt 𝓘(ℝ, E) x x) v).IsOfType L p q :=
      ContinuousAlternatingMap.isOfType_fderivWithin
        (𝓘(ℝ, E).uniqueDiffOn.uniqueDiffWithinAt (mem_range_self _)) (mem_range_self _)
        (Filter.mem_of_superset (extChartAt_target_mem_nhdsWithin x)
          fun _ hz ↦ hφ.inChartAt_isOfType x hz) v
    simp only [coe_typeProjection, mextDerivₗ_apply, ZeroMemClass.coe_zero, Pi.zero_apply]
    rw [mextDeriv_def, extDerivWithin, toEndomorphism_ofComplexManifold]
    exact ContinuousAlternatingMap.typeProjection_alternatizeUncurryFin_eq_zero_of_forall_isOfType
      (J := L) hL hη h₁ h₂

/-- On a smooth form of type $`(p,q)` on a complex manifold, $`d = \partial + \bar{\partial}`. -/
private theorem IsOfType.mextDerivₗ_eq_del_add_delBar_ofComplexManifold
    (hφ : φ.IsOfType (ofComplexManifold E M) p q) :
    mextDerivₗ 𝓘(ℝ, E) k φ = (ofComplexManifold E M).del φ + (ofComplexManifold E M).delBar φ := by
  rw [hφ.mextDerivₗ_eq_add_del_add_delBar_add,
    hφ.typeProjection_mextDerivₗ_eq_zero_ofComplexManifold (by grind) (by grind),
    hφ.typeProjection_mextDerivₗ_eq_zero_ofComplexManifold (by grind) (by grind)]
  abel

end SmoothForm

namespace SmoothAlmostComplexStructure

/-- *$`d = \partial + \bar{\partial}` on a complex manifold.* On the complex-valued smooth forms of
every degree on a complex manifold, the exterior derivative is the sum of $`\partial` and
$`\bar{\partial}`. -/
theorem mextDerivₗ_eq_del_add_delBar_ofComplexManifold (φ : SmoothForm 𝓘(ℝ, E) M F k) :
    mextDerivₗ 𝓘(ℝ, E) k φ = (ofComplexManifold E M).del φ + (ofComplexManifold E M).delBar φ :=
  (ofComplexManifold E M).map_eq_of_forall_isOfType
    (g := (ofComplexManifold E M).del + (ofComplexManifold E M).delBar)
    (fun _ _ _ _ hψ ↦ hψ.mextDerivₗ_eq_del_add_delBar_ofComplexManifold) φ

/-- *$`\partial^2 = 0` on a complex manifold.* -/
@[simp]
theorem del_del_ofComplexManifold (φ : SmoothForm 𝓘(ℝ, E) M F k) :
    (ofComplexManifold E M).del ((ofComplexManifold E M).del φ) = 0 :=
  del_del_eq_zero_of_mextDerivₗ_eq_del_add_delBar mextDerivₗ_eq_del_add_delBar_ofComplexManifold
    mextDerivₗ_eq_del_add_delBar_ofComplexManifold φ

/-- *$`\bar{\partial}^2 = 0` on a complex manifold.* This is the identity making the forms of types
$`(p,\cdot)` with the operator $`\bar{\partial}` the Dolbeault complex. -/
@[simp]
theorem delBar_delBar_ofComplexManifold (φ : SmoothForm 𝓘(ℝ, E) M F k) :
    (ofComplexManifold E M).delBar ((ofComplexManifold E M).delBar φ) = 0 :=
  delBar_delBar_eq_zero_of_mextDerivₗ_eq_del_add_delBar
    mextDerivₗ_eq_del_add_delBar_ofComplexManifold mextDerivₗ_eq_del_add_delBar_ofComplexManifold φ

/-- $`\bar{\partial}^2 = 0` on the forms of type $`(p,q)` of a complex manifold. -/
@[simp]
theorem delBarType_delBarType_ofComplexManifold (p q : ℕ)
    (φ : (ofComplexManifold E M).typeForms (F := F) p q) :
    (ofComplexManifold E M).delBarType p (q + 1) ((ofComplexManifold E M).delBarType p q φ) = 0 :=
  Subtype.ext <| by
    rw [coe_delBarType, coe_delBarType, delBar_delBar_ofComplexManifold, Submodule.coe_zero]

/-- *$`\partial` and $`\bar{\partial}` anticommute on a complex manifold*:
$`\partial \bar{\partial} \varphi + \bar{\partial} \partial \varphi = 0`. -/
theorem del_delBar_add_delBar_del_ofComplexManifold (φ : SmoothForm 𝓘(ℝ, E) M F k) :
    (ofComplexManifold E M).del ((ofComplexManifold E M).delBar φ) +
      (ofComplexManifold E M).delBar ((ofComplexManifold E M).del φ) = 0 :=
  del_delBar_add_delBar_del_of_mextDerivₗ_eq_del_add_delBar
    mextDerivₗ_eq_del_add_delBar_ofComplexManifold mextDerivₗ_eq_del_add_delBar_ofComplexManifold φ

/-- On a complex manifold, $`\bar{\partial} \partial \varphi = -\partial \bar{\partial} \varphi`. -/
theorem delBar_del_ofComplexManifold (φ : SmoothForm 𝓘(ℝ, E) M F k) :
    (ofComplexManifold E M).delBar ((ofComplexManifold E M).del φ) =
      -(ofComplexManifold E M).del ((ofComplexManifold E M).delBar φ) :=
  delBar_del_of_mextDerivₗ_eq_del_add_delBar mextDerivₗ_eq_del_add_delBar_ofComplexManifold
    mextDerivₗ_eq_del_add_delBar_ofComplexManifold φ

end SmoothAlmostComplexStructure

end TauCeti
