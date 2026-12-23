/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.DualLine
import scripts.DocRoles

set_option doc.verso true

/-!
# Orientation lines along linear equivalences

Let $`f : E \simeq_{\mathbb{R}} F` be a linear equivalence of finite-dimensional real normed spaces.
An orientation $`\omega` of $`E` is carried by $`f` to the orientation $`f_* \omega` of $`F`
({name}`LinearEquiv.mapOrientation`, in {module}`TauCeti.LinearAlgebra.Orientation.Basic`: the image
{name}`Orientation.map` of $`\omega` read with the $`\dim F` vectors indexed by
$`\operatorname{Fin}(\dim F)`). The orientations of a space select the isomorphisms of its integral
orientation line $`o_E = H_m(E, E \setminus \{0\}; \mathbb{Z})`, $`m = \dim E`, with $`\mathbb{Z}`
({name}`Orientation.localHomologyIso`), and this file identifies the orientation lines of $`E` and
$`F` along $`f`:

* *The integral orientation lines* ({forward}`LinearEquiv.orientationModuleEquiv`). The
  identification $`o_E \simeq o_F` is the isomorphism selected by an orientation $`\omega` of $`E`
  followed by the inverse of the isomorphism selected by $`f_* \omega`. Reversing $`\omega` reverses
  $`f_* \omega`, so it negates both isomorphisms and the identification does not depend on
  $`\omega`: for every $`\omega`, the isomorphism of $`f_* \omega` after it is the isomorphism of
  $`\omega` ({forward}`LinearEquiv.localHomologyIso_hom_orientationModuleEquiv`). In positive
  dimension the local orientation selected by $`\omega` therefore goes to the one selected by
  $`f_* \omega`; up to the identification of the degrees $`\dim E = \dim F`, the latter is also the
  image of the former under the map of pairs
  $`f : (E, E \setminus \{0\}) \to (F, F \setminus \{0\})`
  ({name}`Orientation.localOrientation_map`).
* *The scalar extensions and their duals* ({forward}`LinearEquiv.dualOrientationModuleIso`).
  Extending scalars to a commutative ring $`k`, the identification carries the trivialization
  $`k \otimes o_E \simeq k` of $`\omega` to the trivialization of $`f_* \omega`
  ({forward}`LinearEquiv.baseChangeOrientationModuleEquiv_baseChange_orientationModuleEquiv`), and
  its dual inverse is an isomorphism $`(k \otimes o_E)^\vee \cong (k \otimes o_F)^\vee` of the dual
  orientation lines, the coefficient modules of the classes $`[E]` and $`[F]` of
  {name}`TauCeti.dualOrientationClass`. It sends the trivialization of $`\omega`, a functional on
  $`k \otimes o_E`, to the trivialization of $`f_* \omega`
  ({forward}`LinearEquiv.dualOrientationModuleIso_hom_baseChangeOrientationModuleEquiv`), and its
  inverse carries the trivialization of $`f_* \omega` back to that of $`\omega`
  ({forward}`LinearEquiv.dualOrientationModuleIso_inv_baseChangeOrientationModuleEquiv`).

The identifications are functorial: the identity of $`E` gives the identity
({forward}`LinearEquiv.orientationModuleEquiv_refl`), a composite of linear equivalences gives the
composite of the identifications ({forward}`LinearEquiv.orientationModuleEquiv_trans`), and the
inverse of a linear equivalence gives the inverse identification
({forward}`LinearEquiv.orientationModuleEquiv_symm`). The same holds for the identifications of the
dual orientation lines ({forward}`LinearEquiv.dualOrientationModuleIso_refl`,
{forward}`LinearEquiv.dualOrientationModuleIso_trans`,
{forward}`LinearEquiv.dualOrientationModuleIso_symm`).

For implicit atlases these identify the orientation line of the obstruction space
$`E_B = \bigoplus_{\alpha \in B} E_\alpha` with that of any other presentation of it, such as the
product $`{E_1}_{B_1} \times {E_2}_{B_2}` for a product atlas.

## Main definitions

* {forward}`LinearEquiv.orientationModuleEquiv`: the identification $`o_E \simeq o_F`.
* {forward}`LinearEquiv.dualOrientationModuleIso`: the identification
  $`(k \otimes o_E)^\vee \cong (k \otimes o_F)^\vee`.

## Main results

* {forward}`LinearEquiv.localHomologyIso_hom_orientationModuleEquiv`: the identification carries the
  isomorphism with $`\mathbb{Z}` selected by $`\omega` to the one selected by $`f_* \omega`, for
  every $`\omega`.
* {forward}`LinearEquiv.dualOrientationModuleIso_hom_baseChangeOrientationModuleEquiv`,
  {forward}`LinearEquiv.dualOrientationModuleIso_inv_baseChangeOrientationModuleEquiv`: the dual
  identification carries the trivialization of $`\omega` to the trivialization of $`f_* \omega`, and
  its inverse carries it back.
* {forward}`LinearEquiv.orientationModuleEquiv_refl`,
  {forward}`LinearEquiv.orientationModuleEquiv_trans`,
  {forward}`LinearEquiv.orientationModuleEquiv_symm`,
  {forward}`LinearEquiv.dualOrientationModuleIso_refl`,
  {forward}`LinearEquiv.dualOrientationModuleIso_trans`,
  {forward}`LinearEquiv.dualOrientationModuleIso_symm`: functoriality.

## References

* J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034, Section 4.1 (orientation lines and
  their identifications along isomorphisms).
-/

public section

noncomputable section

open CategoryTheory Module TauCeti Orientation
open scoped TensorProduct

universe w

namespace LinearEquiv

variable {E F G : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-! ### The integral orientation lines -/

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]

/-- *The identification of the integral orientation lines along a linear equivalence*
{lean}`f : E ≃ₗ[ℝ] F`, $`o_E \simeq o_F`: the isomorphism $`o_E \cong \mathbb{Z}` selected by an
orientation $`\omega` of {lean}`E` ({name}`Orientation.localHomologyIso`) followed by the inverse of
the isomorphism $`o_F \cong \mathbb{Z}` selected by $`f_* \omega`
({name}`LinearEquiv.mapOrientation`). It is computed here with the orientation of the standard basis
of {lean}`E`; it does not depend on $`\omega`
({forward}`LinearEquiv.localHomologyIso_hom_orientationModuleEquiv`). -/
def orientationModuleEquiv (f : E ≃ₗ[ℝ] F) : orientationModule E ≃ₗ[ℤ] orientationModule F :=
  (localHomologyIso (ModuleCat.of ℤ (ULift.{w} ℤ)) (Module.finBasis ℝ E).orientation
      rfl).toLinearEquiv ≪≫ₗ
    (localHomologyIso (ModuleCat.of ℤ (ULift.{w} ℤ))
      (f.mapOrientation (Module.finBasis ℝ E).orientation) rfl).toLinearEquiv.symm

/-- *The identification of the orientation lines carries the isomorphism with $`\mathbb{Z}` selected
by {lean}`ω` to the isomorphism selected by $`f_* \omega`*, for every orientation {lean}`ω` of
{lean}`E`.
-/
@[simp]
theorem localHomologyIso_hom_orientationModuleEquiv (f : E ≃ₗ[ℝ] F)
    (ω : Orientation ℝ E (Fin (finrank ℝ E))) (x : orientationModule E) :
    (localHomologyIso (ModuleCat.of ℤ (ULift.{w} ℤ)) (f.mapOrientation ω) rfl).hom
        (f.orientationModuleEquiv x) =
      (localHomologyIso (ModuleCat.of ℤ (ULift.{w} ℤ)) ω rfl).hom x := by
  -- For the orientation of the standard basis this is the definition; reversing it negates both
  -- isomorphisms.
  have href : (localHomologyIso (ModuleCat.of ℤ (ULift.{w} ℤ))
      (f.mapOrientation (Module.finBasis ℝ E).orientation) rfl).hom (f.orientationModuleEquiv x) =
      (localHomologyIso (ModuleCat.of ℤ (ULift.{w} ℤ)) (Module.finBasis ℝ E).orientation
        rfl).hom x := by
    simp [orientationModuleEquiv, Iso.toLinearEquiv]
  rcases ω.eq_or_eq_neg (Module.finBasis ℝ E).orientation (by simp) with rfl | rfl
  · exact href
  · rw [mapOrientation_neg, localHomologyIso_neg_hom, localHomologyIso_neg_hom]
    simp only [ModuleCat.hom_neg, LinearMap.neg_apply, href]

/-- The identification of the orientation lines along the identity is the identity. -/
@[simp]
theorem orientationModuleEquiv_refl :
    (LinearEquiv.refl ℝ E).orientationModuleEquiv = LinearEquiv.refl ℤ (orientationModule E) := by
  ext x
  apply (localHomologyIso (ModuleCat.of ℤ (ULift.{w} ℤ)) (Module.finBasis ℝ E).orientation
    rfl).toLinearEquiv.injective
  have h := localHomologyIso_hom_orientationModuleEquiv (LinearEquiv.refl ℝ E)
    (Module.finBasis ℝ E).orientation x
  rw [mapOrientation_refl] at h
  simpa [Iso.toLinearEquiv] using h

/-- *The identification of the orientation lines along a composite* is the composite of the
identifications. -/
@[simp]
theorem orientationModuleEquiv_trans (f : E ≃ₗ[ℝ] F) (g : F ≃ₗ[ℝ] G) :
    (f.trans g).orientationModuleEquiv =
      f.orientationModuleEquiv.trans g.orientationModuleEquiv := by
  ext x
  apply (localHomologyIso (ModuleCat.of ℤ (ULift.{w} ℤ))
    ((f.trans g).mapOrientation (Module.finBasis ℝ E).orientation) rfl).toLinearEquiv.injective
  have h := localHomologyIso_hom_orientationModuleEquiv (f.trans g)
    (Module.finBasis ℝ E).orientation x
  have hg := localHomologyIso_hom_orientationModuleEquiv g
    (f.mapOrientation (Module.finBasis ℝ E).orientation) (f.orientationModuleEquiv x)
  have hf := localHomologyIso_hom_orientationModuleEquiv f (Module.finBasis ℝ E).orientation x
  rw [← mapOrientation_trans] at hg
  exact (h.trans hf.symm).trans hg.symm

/-- The identification of the orientation lines along the inverse of a linear equivalence is the
inverse of the identification. -/
@[simp]
theorem orientationModuleEquiv_symm (f : E ≃ₗ[ℝ] F) :
    f.symm.orientationModuleEquiv = f.orientationModuleEquiv.symm := by
  have h := orientationModuleEquiv_trans f.symm f
  rw [LinearEquiv.symm_trans_self, orientationModuleEquiv_refl] at h
  ext x
  apply f.orientationModuleEquiv.injective
  rw [LinearEquiv.apply_symm_apply]
  exact (LinearEquiv.congr_fun h x).symm

/-! ### Scalar extensions and dual orientation lines -/

variable (k : Type w) [CommRing k]

/-- *The identification of the orientation lines carries the trivialization of {lean}`ω` to that of
$`f_* \omega`*: after extending scalars to {lean}`k`, the trivialization $`k \otimes o_F \simeq k`
selected by $`f_* \omega` ({name}`Orientation.baseChangeOrientationModuleEquiv`) after the
identification is the trivialization $`k \otimes o_E \simeq k` selected by {lean}`ω`. -/
@[simp]
theorem baseChangeOrientationModuleEquiv_baseChange_orientationModuleEquiv
    (f : E ≃ₗ[ℝ] F) (ω : Orientation ℝ E (Fin (finrank ℝ E))) (y : k ⊗[ℤ] orientationModule E) :
    baseChangeOrientationModuleEquiv k (f.mapOrientation ω)
        (f.orientationModuleEquiv.baseChange ℤ k _ _ y) =
      baseChangeOrientationModuleEquiv k ω y := by
  induction y using TensorProduct.inductionOn with
  | tmul a x =>
    rw [LinearEquiv.baseChange_tmul, baseChangeOrientationModuleEquiv_tmul,
      baseChangeOrientationModuleEquiv_tmul, localHomologyIso_hom_orientationModuleEquiv]
  | add y y' hy hy' => simp only [map_add, hy, hy']

/-- *The identification of the dual orientation lines along a linear equivalence*
{lean}`f : E ≃ₗ[ℝ] F`, $`(k \otimes o_E)^\vee \cong (k \otimes o_F)^\vee`: the dual of the inverse
of the scalar extension of {name}`LinearEquiv.orientationModuleEquiv`. A functional $`\varphi` on
$`k \otimes o_E` goes to $`\varphi` composed with the inverse identification
({forward}`LinearEquiv.dualOrientationModuleIso_hom_apply`), and the trivialization selected by
$`\omega` goes to the trivialization selected by $`f_* \omega`
({forward}`LinearEquiv.dualOrientationModuleIso_hom_baseChangeOrientationModuleEquiv`). -/
def dualOrientationModuleIso (f : E ≃ₗ[ℝ] F) :
    dualOrientationModule k E ≅ dualOrientationModule k F :=
  (f.orientationModuleEquiv.baseChange ℤ k _ _).symm.dualMap.toModuleIso

/-- The identification of the dual orientation lines composes a functional with the inverse of the
identification of the orientation lines. -/
@[simp]
theorem dualOrientationModuleIso_hom_apply (f : E ≃ₗ[ℝ] F)
    (φ : Dual k (k ⊗[ℤ] orientationModule E)) (y : k ⊗[ℤ] orientationModule F) :
    (f.dualOrientationModuleIso k).hom.hom φ y =
      φ ((f.orientationModuleEquiv.baseChange ℤ k _ _).symm y) :=
  (rfl)

/-- The inverse identification of the dual orientation lines composes a functional with the
identification of the orientation lines. -/
@[simp]
theorem dualOrientationModuleIso_inv_apply (f : E ≃ₗ[ℝ] F)
    (φ : Dual k (k ⊗[ℤ] orientationModule F)) (y : k ⊗[ℤ] orientationModule E) :
    (f.dualOrientationModuleIso k).inv.hom φ y =
      φ (f.orientationModuleEquiv.baseChange ℤ k _ _ y) :=
  (rfl)

/-- *The identification of the dual orientation lines carries the trivialization of {lean}`ω` to the
trivialization of $`f_* \omega`*, both read as functionals on the scalar extensions of the
orientation lines. -/
@[simp]
theorem dualOrientationModuleIso_hom_baseChangeOrientationModuleEquiv (f : E ≃ₗ[ℝ] F)
    (ω : Orientation ℝ E (Fin (finrank ℝ E))) :
    (f.dualOrientationModuleIso k).hom.hom (baseChangeOrientationModuleEquiv k ω).toLinearMap =
      (baseChangeOrientationModuleEquiv k (f.mapOrientation ω)).toLinearMap := by
  refine LinearMap.ext fun y ↦ ?_
  rw [dualOrientationModuleIso_hom_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.coe_toLinearMap,
    ← baseChangeOrientationModuleEquiv_baseChange_orientationModuleEquiv k f ω,
    LinearEquiv.apply_symm_apply]

/-- *The inverse identification of the dual orientation lines carries the trivialization of
$`f_* \omega` to the trivialization of {lean}`ω`*, both read as functionals on the scalar extensions
of the orientation lines. -/
@[simp]
theorem dualOrientationModuleIso_inv_baseChangeOrientationModuleEquiv (f : E ≃ₗ[ℝ] F)
    (ω : Orientation ℝ E (Fin (finrank ℝ E))) :
    (f.dualOrientationModuleIso k).inv.hom
        (baseChangeOrientationModuleEquiv k (f.mapOrientation ω)).toLinearMap =
      (baseChangeOrientationModuleEquiv k ω).toLinearMap := by
  refine LinearMap.ext fun y ↦ ?_
  rw [dualOrientationModuleIso_inv_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.coe_toLinearMap, baseChangeOrientationModuleEquiv_baseChange_orientationModuleEquiv]

/-- The identification of the dual orientation lines along the identity is the identity. -/
@[simp]
theorem dualOrientationModuleIso_refl :
    (LinearEquiv.refl ℝ E).dualOrientationModuleIso k = Iso.refl _ := by
  refine Iso.ext (ModuleCat.hom_ext (LinearMap.ext fun φ ↦ LinearMap.ext fun y ↦ ?_))
  rw [dualOrientationModuleIso_hom_apply, orientationModuleEquiv_refl, ← LinearEquiv.one_eq_refl,
    LinearEquiv.baseChange_one, LinearEquiv.one_eq_refl, LinearEquiv.refl_symm,
    LinearEquiv.refl_apply]
  rfl

/-- *The identification of the dual orientation lines along a composite* is the composite of the
identifications. -/
@[simp]
theorem dualOrientationModuleIso_trans (f : E ≃ₗ[ℝ] F) (g : F ≃ₗ[ℝ] G) :
    (f.trans g).dualOrientationModuleIso k =
      f.dualOrientationModuleIso k ≪≫ g.dualOrientationModuleIso k := by
  refine Iso.ext (ModuleCat.hom_ext (LinearMap.ext fun φ ↦ LinearMap.ext fun y ↦ ?_))
  rw [dualOrientationModuleIso_hom_apply, Iso.trans_hom, ModuleCat.hom_comp, LinearMap.comp_apply,
    dualOrientationModuleIso_hom_apply, dualOrientationModuleIso_hom_apply,
    orientationModuleEquiv_trans, LinearEquiv.baseChange_trans, LinearEquiv.symm_trans_apply]

/-- The identification of the dual orientation lines along the inverse of a linear equivalence is
the inverse of the identification. -/
@[simp]
theorem dualOrientationModuleIso_symm (f : E ≃ₗ[ℝ] F) :
    f.symm.dualOrientationModuleIso k = (f.dualOrientationModuleIso k).symm := by
  refine Iso.ext (ModuleCat.hom_ext (LinearMap.ext fun φ ↦ LinearMap.ext fun y ↦ ?_))
  rw [dualOrientationModuleIso_hom_apply, Iso.symm_hom, dualOrientationModuleIso_inv_apply,
    orientationModuleEquiv_symm, LinearEquiv.baseChange_symm, LinearEquiv.symm_symm]

end LinearEquiv
