/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Geometrically.Integral
public import TauCeti.AlgebraicGeometry.PicardFunctor.ComponentTorsor.Basic
public import TauCeti.AlgebraicGeometry.PicardFunctor.SheafPoints
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyIntegral
import scripts.DocRoles

set_option doc.verso true

/-!
# Points of the Picard components over a field with a rational point

Let $`f : X \longrightarrow S` be a morphism of schemes whose degree-$`d` Picard component
$`\operatorname{Pic}^d_{X/S}` is represented by $`\operatorname{picardComponent}(f, d)`, and let
$`g : \operatorname{Spec} k \longrightarrow S` be a point with values in a field $`k` whose fibre
$`X_k = \operatorname{Spec} k \times_S X` is integral, universally closed and quasi-separated over
$`k` and has a $`k`-rational point $`\sigma`. Then the $`k`-points of $`\operatorname{Pic}^d_{X/S}`,
the morphisms $`\operatorname{Spec} k \longrightarrow \operatorname{picardComponent}(f, d)` over
$`S`, are exactly the line-bundle classes of degree $`d` on the curve $`X_k`
({forward}`TauCeti.AlgebraicGeometry.picardComponentEquivOfSection`).

Indeed a $`k`-point of $`\operatorname{Pic}^d_{X/S}` is a section of the relative Picard fppf sheaf
over $`g` of degree $`d` on the geometric fibres. With the rational point $`\sigma`, the sections of
the relative Picard sheaf over $`g` are the line-bundle classes on $`X_k`
({name}`TauCeti.AlgebraicGeometry.relativePicardFppfSheafObjMulEquivOfSection`), and such a class
has degree $`d` on the geometric fibres exactly when its Euler-characteristic degree over $`k` is
$`d`
({name (full := TauCeti.AlgebraicGeometry.relativePicardToFppfSheaf_app_mem_relativePicardDegreeFppfSubfunctor_iff_eulerDegree_eq)}`relativePicardToFppfSheaf_app_mem_relativePicardDegreeFppfSubfunctor_iff_eulerDegree_eq`).

For a smooth proper geometrically connected family of curves the comparison respects the group
structures: the $`k`-points of the group scheme $`\operatorname{Pic}^0_{X/S}` form, under tensor
product, the group of degree-zero line-bundle classes on $`X_k`
({forward}`TauCeti.AlgebraicGeometry.picardComponentZeroToLineBundleClassOfSection`, injective with
range the classes of degree zero), and the action of $`\operatorname{Pic}^0_{X/S}` on
$`\operatorname{Pic}^d_{X/S}` is tensor product of line-bundle classes
({forward}`TauCeti.AlgebraicGeometry.coe_picardComponentEquivOfSection_smul`). So a representing
scheme of $`\operatorname{Pic}^0_{X/S}`, such as a Jacobian, has as $`k`-points the degree-zero
divisor classes of $`X_k` over every field $`k` where the curve has a rational point, even though
$`X` itself need not have one. Without the rational point the comparison fails: a $`k`-point of
$`\operatorname{Pic}^d_{X/S}` need not be the class of a line bundle on $`X_k`; for the pointless
real conic, $`\operatorname{Pic}^1_{X/\mathbb{R}}` has an $`\mathbb{R}`-point while every line
bundle on $`X` has even degree.

## Main declarations

* {forward}`TauCeti.AlgebraicGeometry.picardComponentEquivOfSection`: the $`k`-points of
  $`\operatorname{Pic}^d_{X/S}` are the line-bundle classes of degree $`d` on $`X_k`;
* {forward}`TauCeti.AlgebraicGeometry.picardComponentZeroToLineBundleClassOfSection`: the injective
  group homomorphism from the $`k`-points of $`\operatorname{Pic}^0_{X/S}` to
  $`\operatorname{Pic}(X_k)`, whose range is the degree-zero classes
  ({forward}`TauCeti.AlgebraicGeometry.mem_range_picardComponentZeroToLineBundleClassOfSection_iff`);
* {forward}`TauCeti.AlgebraicGeometry.coe_picardComponentEquivOfSection_smul`: the comparison
  carries the action of $`\operatorname{Pic}^0_{X/S}` on $`\operatorname{Pic}^d_{X/S}` to tensor
  product of line-bundle classes.

## References

* J. S. Milne, _Jacobian varieties_, in _Arithmetic Geometry_ (Storrs, 1984), Theorem 1.1, and
  _Abelian varieties_ (2008), Part III, Theorem 1.6, for the Jacobian as the representing object
  of the degree-zero divisor classes over every field where the curve has a rational point.
* S. Kleiman, _The Picard scheme_, in *Fundamental Algebraic Geometry: Grothendieck's FGA
  Explained*, Section 9.2.
* B. Poonen, M. Stoll, _The Cassels–Tate pairing on polarized abelian varieties_, Ann. of Math.
  150 (1999), Section 2.
-/

public section

open CategoryTheory Limits Opposite MonObj

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

noncomputable section

variable {S X : Scheme.{u}} (f : X ⟶ S) {k : Type u} [Field k] (g : Spec (.of k) ⟶ S)
  (σ : Spec (.of k) ⟶ pullback g f) (hσ : σ ≫ pullback.fst g f = 𝟙 _)

/-! ### The points of $`\operatorname{Pic}^d` -/

section Degree

variable [UniversallyClosed (pullback.fst g f)] [QuasiSeparated (pullback.fst g f)]

/-- A line-bundle class on the fibre $`X_k` lies in $`\operatorname{Pic}^d_{X/S}` at {lean}`g`
exactly when its Euler-characteristic degree over {lean}`k` is {lean}`d`: the fibre is quasi-compact
and quasi-separated. -/
private lemma toFppfSheaf_mk_mem_iff (d : ℤ) (a : LineBundleClass (pullback g f)) :
    (relativePicardToFppfSheaf f).app (op (Over.mk g)) (relativePicardAddPresheafMk f _ a) ∈
        (relativePicardDegreeFppfSubfunctor f d).obj (op (Over.mk g)) ↔
      letI : (pullback g f).Over (Spec (.of k)) := ⟨pullback.fst g f⟩
      a.eulerDegree k = d := by
  have : CompactSpace ↥(pullback g f) :=
    (quasiCompact_iff_compactSpace (pullback.fst g f)).mp inferInstance
  have := quasiSeparatedSpace_of_quasiSeparated (pullback.fst g f)
  exact relativePicardToFppfSheaf_app_mem_relativePicardDegreeFppfSubfunctor_iff_eulerDegree_eq
    f g a

variable [IsIntegral (pullback g f)]

variable (d : ℤ) [HasPicardComponent f d]

/-- *The {lean}`k`-points of $`\operatorname{Pic}^d` over a field with a rational point.* Let
$`g : \operatorname{Spec} k \longrightarrow S` be a point with values in a field whose fibre
$`X_k = \operatorname{Spec} k \times_S X` is integral, universally closed and quasi-separated over
{lean}`k` and has a {lean}`k`-rational point {lean}`σ`. If the degree-{lean}`d` component
$`\operatorname{Pic}^d_{X/S}` is represented by {lean}`picardComponent f d`, then the
{lean}`k`-points of {lean}`picardComponent f d` over {lean}`S` are the line-bundle classes on $`X_k`
of degree {lean}`d` over {lean}`k`. A point goes to the line-bundle class of the section of the
Picard sheaf that it represents
({forward}`relativePicardToFppfSheaf_app_mk_picardComponentEquivOfSection`). -/
def picardComponentEquivOfSection :
    (Over.mk g ⟶ picardComponent f d) ≃
      {a : LineBundleClass (pullback g f) //
        letI : (pullback g f).Over (Spec (.of k)) := ⟨pullback.fst g f⟩
        a.eulerDegree k = d} where
  toFun φ := ⟨relativePicardFppfSheafObjMulEquivOfSection f g σ hσ
      (.ofAdd ((picardComponentRepresentableBy f d).homEquiv φ).val), by
    rw [← toFppfSheaf_mk_mem_iff f g d,
      relativePicardToFppfSheaf_app_mk_relativePicardFppfSheafObjMulEquivOfSection]
    exact ((picardComponentRepresentableBy f d).homEquiv φ).prop⟩
  invFun a := (picardComponentRepresentableBy f d).homEquiv.symm
    ⟨_, (toFppfSheaf_mk_mem_iff f g d a.val).2 a.prop⟩
  left_inv φ := by
    refine (picardComponentRepresentableBy f d).homEquiv.injective ?_
    rw [Equiv.apply_symm_apply]
    exact Subtype.ext
      (relativePicardToFppfSheaf_app_mk_relativePicardFppfSheafObjMulEquivOfSection f g σ hσ _)
  right_inv a := by
    refine Subtype.ext ?_
    simp only [Equiv.apply_symm_apply]
    rw [← relativePicardFppfSheafObjMulEquivOfSection_symm_apply f g σ hσ,
      MulEquiv.apply_symm_apply]

/-- {name}`picardComponentEquivOfSection` reads a {lean}`k`-point of $`\operatorname{Pic}^d_{X/S}`
on $`X_k` through the identification {name}`relativePicardFppfSheafObjMulEquivOfSection` of the
sections of the Picard sheaf over {lean}`g` with $`\operatorname{Pic}(X_k)`. -/
lemma coe_picardComponentEquivOfSection_apply (φ : Over.mk g ⟶ picardComponent f d) :
    (picardComponentEquivOfSection f g σ hσ d φ).val =
      relativePicardFppfSheafObjMulEquivOfSection f g σ hσ
        (.ofAdd ((picardComponentRepresentableBy f d).homEquiv φ).val) :=
  (rfl)

/-- {name}`picardComponentEquivOfSection` sends a {lean}`k`-point of $`\operatorname{Pic}^d_{X/S}`
to a line-bundle class on $`X_k` whose section of the Picard sheaf is the one the point represents.
-/
@[simp]
lemma relativePicardToFppfSheaf_app_mk_picardComponentEquivOfSection
    (φ : Over.mk g ⟶ picardComponent f d) :
    (relativePicardToFppfSheaf f).app (op (Over.mk g)) (relativePicardAddPresheafMk f
        (op (Over.mk g)) (picardComponentEquivOfSection f g σ hσ d φ).val) =
      ((picardComponentRepresentableBy f d).homEquiv φ).val := by
  rw [coe_picardComponentEquivOfSection_apply,
    relativePicardToFppfSheaf_app_mk_relativePicardFppfSheafObjMulEquivOfSection, toAdd_ofAdd]

-- Not `@[simp]`, like the other `(picardComponentRepresentableBy f d).homEquiv` lemmas in
-- `ComponentTorsor/Basic.lean`: `simp` rewrites the type of the sections of `Picᵈ_{X/S}` by
-- `Subfunctor.toFunctor_obj` and `Functor.comp_obj`, after which the left-hand side no longer
-- matches.
/-- The {lean}`k`-point of $`\operatorname{Pic}^d_{X/S}` corresponding to a line-bundle class of
degree {lean}`d` on $`X_k` under {name}`picardComponentEquivOfSection` represents its class in the
Picard sheaf. -/
lemma picardComponentRepresentableBy_homEquiv_picardComponentEquivOfSection_symm_val
    (a : {a : LineBundleClass (pullback g f) //
      letI : (pullback g f).Over (Spec (.of k)) := ⟨pullback.fst g f⟩
      a.eulerDegree k = d}) :
    ((picardComponentRepresentableBy f d).homEquiv
        ((picardComponentEquivOfSection f g σ hσ d).symm a)).val =
      (relativePicardToFppfSheaf f).app (op (Over.mk g))
        (relativePicardAddPresheafMk f (op (Over.mk g)) a.val) := by
  rw [← relativePicardToFppfSheaf_app_mk_picardComponentEquivOfSection f g σ hσ d,
    Equiv.apply_symm_apply]

end Degree

/-! ### The group of points of $`\operatorname{Pic}^0` and its action on the points of
$`\operatorname{Pic}^d` -/

section Group

variable [IsProper f] [SmoothOfRelativeDimension 1 f] [GeometricallyConnected f]
  [HasPicardComponent f 0]

/-- *The {lean}`k`-points of $`\operatorname{Pic}^0` over a field with a rational point form a group
of line-bundle classes.* For a smooth proper geometrically connected family of curves {lean}`f`
whose $`\operatorname{Pic}^0_{X/S}` is represented by {lean}`picardComponent f 0`, and a point
$`g : \operatorname{Spec} k \longrightarrow S` with values in a field whose fibre $`X_k` has a
{lean}`k`-rational point {lean}`σ`, sending a {lean}`k`-point of $`\operatorname{Pic}^0_{X/S}` to
its line-bundle class ({name}`picardComponentEquivOfSection`) is a group homomorphism to
$`\operatorname{Pic}(X_k)`. It is injective
({forward}`picardComponentZeroToLineBundleClassOfSection_injective`), with range the classes of
degree zero ({forward}`mem_range_picardComponentZeroToLineBundleClassOfSection_iff`). -/
def picardComponentZeroToLineBundleClassOfSection :
    (Over.mk g ⟶ picardComponent f 0) →* LineBundleClass (pullback g f) where
  toFun φ := (picardComponentEquivOfSection f g σ hσ 0 φ).val
  map_one' := by
    rw [coe_picardComponentEquivOfSection_apply, picardComponentRepresentableBy_homEquiv_one_val,
      ofAdd_zero, map_one]
  map_mul' φ ψ := by
    simp only [coe_picardComponentEquivOfSection_apply,
      picardComponentRepresentableBy_homEquiv_mul_val, ofAdd_add]
    exact map_mul _ _ _

/-- {name}`picardComponentZeroToLineBundleClassOfSection` is {name}`picardComponentEquivOfSection`
in degree zero. -/
@[simp]
lemma picardComponentZeroToLineBundleClassOfSection_apply (φ : Over.mk g ⟶ picardComponent f 0) :
    picardComponentZeroToLineBundleClassOfSection f g σ hσ φ =
      (picardComponentEquivOfSection f g σ hσ 0 φ).val :=
  (rfl)

/-- The {lean}`k`-points of $`\operatorname{Pic}^0_{X/S}` embed in $`\operatorname{Pic}(X_k)`. -/
theorem picardComponentZeroToLineBundleClassOfSection_injective :
    Function.Injective (picardComponentZeroToLineBundleClassOfSection f g σ hσ) := fun _ _ h ↦
  (picardComponentEquivOfSection f g σ hσ 0).injective (Subtype.ext h)

/-- The line-bundle classes on $`X_k` coming from {lean}`k`-points of $`\operatorname{Pic}^0_{X/S}`
are exactly the classes of degree zero. -/
theorem mem_range_picardComponentZeroToLineBundleClassOfSection_iff
    (a : LineBundleClass (pullback g f)) :
    a ∈ (picardComponentZeroToLineBundleClassOfSection f g σ hσ).range ↔
      letI : (pullback g f).Over (Spec (.of k)) := ⟨pullback.fst g f⟩
      a.eulerDegree k = 0 := by
  refine ⟨?_, fun h ↦ ⟨(picardComponentEquivOfSection f g σ hσ 0).symm ⟨a, h⟩, ?_⟩⟩
  · rintro ⟨φ, rfl⟩
    exact (picardComponentEquivOfSection f g σ hσ 0 φ).prop
  · rw [picardComponentZeroToLineBundleClassOfSection_apply, Equiv.apply_symm_apply]

variable (d : ℤ) [HasPicardComponent f d]

/-- *The action of $`\operatorname{Pic}^0` on $`\operatorname{Pic}^d` is tensor product of
line-bundle classes.* Under {name}`picardComponentEquivOfSection`, the action of a {lean}`k`-point
{lean}`m` of $`\operatorname{Pic}^0_{X/S}` on a {lean}`k`-point {lean}`x` of
$`\operatorname{Pic}^d_{X/S}` is the tensor product of their line-bundle classes on $`X_k`. -/
theorem coe_picardComponentEquivOfSection_smul (m : Over.mk g ⟶ picardComponent f 0)
    (x : Over.mk g ⟶ picardComponent f d) :
    (picardComponentEquivOfSection f g σ hσ d (m • x)).val =
      picardComponentZeroToLineBundleClassOfSection f g σ hσ m *
        (picardComponentEquivOfSection f g σ hσ d x).val := by
  simp only [picardComponentZeroToLineBundleClassOfSection_apply,
    coe_picardComponentEquivOfSection_apply, picardComponentRepresentableBy_homEquiv_smul_val,
    ofAdd_add]
  exact map_mul _ _ _

end Group

end

end TauCeti.AlgebraicGeometry
