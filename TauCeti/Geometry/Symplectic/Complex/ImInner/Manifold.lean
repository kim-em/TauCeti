/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Complex.ImInner.Basic
public import TauCeti.Geometry.Symplectic.Lagrangian.Exact
public import TauCeti.Geometry.Symplectic.Liouville.Radial.Basic
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.LinearAlgebra.BilinearForm.Isometry
import scripts.DocRoles

set_option doc.verso true

/-!
# Isotropic and Lagrangian maps into a complex inner product space

Let $`E` be a finite-dimensional complex inner product space, such as $`\mathbb{C}^n`, with its
constant symplectic form $`\operatorname{Im} \langle \cdot, \cdot \rangle_{\mathbb{C}}`
({name}`TauCeti.imInnerSymplecticForm`). A map $`f : M \to E` from a manifold is isotropic exactly
when $`\operatorname{Im} \langle df(v), df(w) \rangle_{\mathbb{C}} = 0` for all tangent vectors
$`v`, $`w` at every point ({forward}`TauCeti.isIsotropicMap_imInnerSymplecticForm_iff`), the
differential being read in $`E` through Mathlib's {name}`mvfderiv`. So an immersion is a Lagrangian
immersion exactly when these imaginary parts vanish and its source has half the real dimension of
$`E` ({forward}`TauCeti.isLagrangianImmersion_imInnerSymplecticForm_iff`); for an immersion of an
$`n`-manifold into $`\mathbb{C}^n` the dimension condition is automatic
({forward}`TauCeti.isLagrangianImmersion_imInnerSymplecticForm_euclideanSpace_iff`). These are the
forms in which a compact Lagrangian submanifold of $`\mathbb{C}^n` is the boundary condition for
holomorphic discs.

In real coordinates $`z = x + i y` on $`\mathbb{C}^n` the same maps are the Lagrangian maps into
$`\mathbb{R}^n \times \mathbb{R}^n` for the standard symplectic form, since the real and imaginary
parts are a linear symplectomorphism
({forward}`TauCeti.isLagrangianMap_imInnerSymplecticForm_iff_comp`).

The radial primitive $`\lambda_z(v) = \operatorname{Im} \langle z, v \rangle_{\mathbb{C}} / 2` of
$`\operatorname{Im} \langle \cdot, \cdot \rangle_{\mathbb{C}}`
({name}`TauCeti.SymplecticForm.radialPrimitive`), which is
$`(1/2) \sum_j (x_j \, dy_j - y_j \, dx_j)` in real coordinates, satisfies
$`d\lambda = \operatorname{Im} \langle \cdot, \cdot \rangle_{\mathbb{C}}`, and it pulls back to a
closed one-form along every isotropic map
({forward}`TauCeti.isClosed_mpullback_radialPrimitive_imInnerSymplecticForm`). Its periods along the
boundary loops of holomorphic discs with Lagrangian boundary are their symplectic areas.

At the other end of the dimension range, a map $`f` of an open subset of $`E` into $`E` whose
derivative preserves $`\operatorname{Im} \langle \cdot, \cdot \rangle_{\mathbb{C}}` has injective
derivative, since the form is nondegenerate ({name}`LinearMap.BilinForm.Isometry.injective`), and is
therefore a local diffeomorphism by the inverse function theorem
({forward}`TauCeti.isLocalDiffeomorphOn_of_forall_im_inner_fderiv`). This is how a symplectic
embedding of a ball into $`\mathbb{C}^n` is read as a partial diffeomorphism onto its image.

## Main results

* {forward}`TauCeti.isIsotropicMap_imInnerSymplecticForm_iff`: isotropy of a map into $`E` is the
  vanishing of $`\operatorname{Im} \langle df(\cdot), df(\cdot) \rangle_{\mathbb{C}}`.
* {forward}`TauCeti.isLagrangianImmersion_imInnerSymplecticForm_iff` and
  {forward}`TauCeti.isLagrangianImmersion_imInnerSymplecticForm_euclideanSpace_iff`: Lagrangian
  immersions into $`E` and into $`\mathbb{C}^n`.
* {forward}`TauCeti.isLagrangianMap_imInnerSymplecticForm_iff_comp`: Lagrangian maps into
  $`\mathbb{C}^n` are those whose real and imaginary parts form a Lagrangian map into
  $`\mathbb{R}^n \times \mathbb{R}^n`.
* {forward}`TauCeti.isClosed_mpullback_radialPrimitive_imInnerSymplecticForm`: the radial primitive
  pulls back to a closed form along an isotropic map.
* {forward}`TauCeti.isLocalDiffeomorphOn_of_forall_im_inner_fderiv`: a $`C^1` map of an open subset
  of $`E` into $`E` whose derivative preserves
  $`\operatorname{Im} \langle \cdot, \cdot \rangle_{\mathbb{C}}` is a local diffeomorphism.

## References

* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, 2nd ed., AMS, 2012,
  Section 2.1 (the standard structure of $`\mathbb{C}^n`).
* M. Gromov, _Pseudo holomorphic curves in symplectic manifolds_, Invent. Math. 82 (1985),
  307–347 (holomorphic discs with boundary on a compact Lagrangian submanifold of $`\mathbb{C}^n`).
-/

public section

open Manifold Module
open scoped ContDiff Manifold InnerProductSpace

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

/-- *Isotropic maps into a complex inner product space.* A map {lean}`f` is isotropic for
$`\operatorname{Im} \langle \cdot, \cdot \rangle_{\mathbb{C}}` exactly when
$`\operatorname{Im} \langle df(v), df(w) \rangle_{\mathbb{C}} = 0` for all tangent vectors at every
point. -/
theorem isIsotropicMap_imInnerSymplecticForm_iff {f : N → E} :
    (SymplecticForm.isNondegenerate_constSmooth (imInnerSymplecticForm E)).IsIsotropicMap J f ↔
      ∀ x (v w : TangentSpace J x), (⟪mvfderiv J f x v, mvfderiv J f x w⟫_ℂ).im = 0 := by
  simp only [SmoothTwoForm.IsNondegenerate.isIsotropicMap_iff,
    SymplecticForm.eval₂_constSmooth_mfderiv_eq, imInnerSymplecticForm_apply]

/-- *Lagrangian immersions into a complex inner product space.* An immersion {lean}`f` is a
Lagrangian immersion for $`\operatorname{Im} \langle \cdot, \cdot \rangle_{\mathbb{C}}` exactly when
$`\operatorname{Im} \langle df(v), df(w) \rangle_{\mathbb{C}} = 0` for all tangent vectors at every
point and the real dimension of the source is half that of {lean}`E`. -/
theorem isLagrangianImmersion_imInnerSymplecticForm_iff {f : N → E}
    (hf : IsImmersion J 𝓘(ℝ, E) ∞ f) :
    (SymplecticForm.isNondegenerate_constSmooth (imInnerSymplecticForm E)).IsLagrangianImmersion
        J f ↔
      (∀ x (v w : TangentSpace J x), (⟪mvfderiv J f x v, mvfderiv J f x w⟫_ℂ).im = 0) ∧
        2 * finrank ℝ E' = finrank ℝ E := by
  rw [← isIsotropicMap_imInnerSymplecticForm_iff]
  exact ⟨fun h ↦ ⟨h.isIsotropicMap, h.two_mul_finrank⟩, fun h ↦ ⟨hf, h.1, h.2⟩⟩

/-- *Lagrangian immersions into $`\mathbb{C}^n`.* An immersion of a manifold modelled on
$`\mathbb{R}^n` into $`\mathbb{C}^n` is a Lagrangian immersion for
$`\operatorname{Im} \langle \cdot, \cdot \rangle_{\mathbb{C}}` exactly when
$`\operatorname{Im} \langle df(v), df(w) \rangle_{\mathbb{C}} = 0` for all tangent vectors at every
point. -/
theorem isLagrangianImmersion_imInnerSymplecticForm_euclideanSpace_iff {ι : Type*} [Fintype ι]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ ι) H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {f : M → EuclideanSpace ℂ ι} (hf : IsImmersion I 𝓘(ℝ, EuclideanSpace ℂ ι) ∞ f) :
    (SymplecticForm.isNondegenerate_constSmooth
        (imInnerSymplecticForm (EuclideanSpace ℂ ι))).IsLagrangianImmersion I f ↔
      ∀ x (v w : TangentSpace I x), (⟪mvfderiv I f x v, mvfderiv I f x w⟫_ℂ).im = 0 := by
  rw [isLagrangianImmersion_imInnerSymplecticForm_iff hf, and_iff_left]
  rw [finrank_real_of_complex, finrank_euclideanSpace, finrank_euclideanSpace]

/-- *Lagrangian maps into $`\mathbb{C}^n` in real coordinates.* A map {lean}`f` into $`\mathbb{C}^n`
is Lagrangian for $`\operatorname{Im} \langle \cdot, \cdot \rangle_{\mathbb{C}}` exactly when the
map $`(\operatorname{Re} f, \operatorname{Im} f)` into $`\mathbb{R}^n \times \mathbb{R}^n` is
Lagrangian for the standard symplectic form. -/
theorem isLagrangianMap_imInnerSymplecticForm_iff_comp {ι : Type*} [Fintype ι]
    {f : N → EuclideanSpace ℂ ι} :
    (SymplecticForm.isNondegenerate_constSmooth
        (imInnerSymplecticForm (EuclideanSpace ℂ ι))).IsLagrangianMap J f ↔
      (SymplecticForm.isNondegenerate_constSmooth stdSymplecticForm).IsLagrangianMap J
        (complexEuclideanEquivRealProd ι ∘ f) :=
  (isSymplectomorphism_complexEuclideanEquivRealProd_symm.symm.isLagrangianMap_comp_iff).symm

/-- *The radial primitive pulls back to a closed form.* Along an isotropic smooth map {lean}`f` into
{lean}`E`, the pullback of $`\lambda_z(v) = \operatorname{Im} \langle z, v \rangle_{\mathbb{C}} / 2`
is closed: $`d(f^* \lambda) = f^* \operatorname{Im} \langle \cdot, \cdot \rangle_{\mathbb{C}} = 0`.
-/
theorem isClosed_mpullback_radialPrimitive_imInnerSymplecticForm [IsManifold J ∞ N] {f : N → E}
    (hf : ContMDiff J 𝓘(ℝ, E) ∞ f)
    (h : ∀ x (v w : TangentSpace J x), (⟪mvfderiv J f x v, mvfderiv J f x w⟫_ℂ).im = 0) :
    (SmoothForm.mpullback f hf (imInnerSymplecticForm E).radialPrimitive).IsClosed :=
  (imInnerSymplecticForm E).isClosed_mpullback_radialPrimitive hf
    (isIsotropicMap_imInnerSymplecticForm_iff.2 h)

/-- *A map preserving the standard symplectic form is a local diffeomorphism.* If {lean}`f` is
$`C^n`, $`n \ge 1`, on an open subset {lean}`s` of {lean}`E`, and its derivative preserves
$`\operatorname{Im} \langle \cdot, \cdot \rangle_{\mathbb{C}}` at every point of {lean}`s`, then
{lean}`f` is a $`C^n` local diffeomorphism on {lean}`s`. -/
theorem isLocalDiffeomorphOn_of_forall_im_inner_fderiv {f : E → E} {s : Set E} {n : WithTop ℕ∞}
    (hf : ContDiffOn ℝ n f s) (hs : IsOpen s) (hn : 1 ≤ n)
    (hω : ∀ x ∈ s, ∀ v w, (⟪fderiv ℝ f x v, fderiv ℝ f x w⟫_ℂ).im = (⟪v, w⟫_ℂ).im) :
    IsLocalDiffeomorphOn 𝓘(ℝ, E) 𝓘(ℝ, E) n f s := by
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  rintro ⟨x, hx⟩
  refine isLocalDiffeomorphAt_of_injective_mfderiv (contMDiffOn_iff_contDiffOn.2 hf) hs hx
    BoundarylessManifold.isInteriorPoint hn ?_ rfl
  rw [mfderiv_eq_fderiv]
  exact LinearMap.BilinForm.Isometry.injective (B := (imInnerSymplecticForm E).toBilinForm)
    (B' := (imInnerSymplecticForm E).toBilinForm)
    ⟨(fderiv ℝ f x).toLinearMap, by simpa using hω x hx⟩ (imInnerSymplecticForm E).nondegenerate.1

end TauCeti
