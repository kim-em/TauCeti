/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.CommRing
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.LocallyRepresentable.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Affine space as a functor of points

For a type $`\sigma`, affine space $`\mathbb{A}^{\sigma}` over $`R` is the functor
$`A \mapsto (\sigma \to A)` on commutative $`R`-algebras
({forward (full := TauCeti.FunctorOfPoints.affineSpaceFunctor)}`affineSpaceFunctor` applied to $`R`
and $`\sigma`). It is represented by the polynomial algebra $`R[T_i : i \in \sigma]`
({forward (full := TauCeti.FunctorOfPoints.affineSpaceFunctorIsoYoneda)}`affineSpaceFunctorIsoYoneda`),
hence is a FOP scheme
({forward (full := TauCeti.FunctorOfPoints.isLocallyRepresentable_affineSpaceFunctor)}`isLocallyRepresentable_affineSpaceFunctor`).
The coordinate hyperplane $`\{T_i = 0\}` is the closed subfunctor $`V(T_i)` and its complement
$`\{T_i \text{ invertible}\}` is the open subfunctor $`D(T_i)`; both are preimages of subfunctors of
the affine line along the $`i`-th coordinate
{forward (full := TauCeti.FunctorOfPoints.coordinate)}`coordinate` applied to $`R` and $`i`
({forward (full := TauCeti.FunctorOfPoints.preimage_coordinateHyperplane)}`preimage_coordinateHyperplane`,
{forward (full := TauCeti.FunctorOfPoints.preimage_coordinateComplement)}`preimage_coordinateComplement`).
This is the functor-of-points form of \[Stacks 01LZ\].
-/

public section

open CategoryTheory Opposite _root_.CommAlgCat

universe u v w

namespace TauCeti.FunctorOfPoints

variable {R : Type u} [CommRing R]

variable (R) in
/-- Affine space $`\mathbb{A}^{\sigma}` over {lean}`R`: an {lean}`R`-algebra $`A` goes to
$`\sigma \to A`. -/
@[expose] def affineSpaceFunctor (σ : Type v) : (CommAlgCat.{w} R)ᵒᵖᵒᵖ ⥤ Type (max v w) where
  obj X := σ → X.unop.unop
  map f := TypeCat.ofHom fun x i ↦ f.unop.unop.hom (x i)

@[simp]
lemma affineSpaceFunctor_map_apply {σ : Type v} {A B : CommAlgCat.{w} R} (φ : A ⟶ B)
    (x : (affineSpaceFunctor.{u, v, w} R σ).obj (op (op A))) (i : σ) :
    (affineSpaceFunctor.{u, v, w} R σ).map φ.op.op x i = φ.hom (x i) :=
  rfl

variable {σ : Type u}

variable (R σ) in
/-- $`\mathbb{A}^{\sigma}` is represented by the polynomial algebra $`R[T_i : i \in \sigma]`: an
algebra map out of it is determined by the images of the variables. -/
noncomputable def affineSpaceFunctorIsoYoneda :
    affineSpaceFunctor R σ ≅ yoneda.obj (op (CommAlgCat.of R (MvPolynomial σ R))) :=
  NatIso.ofComponents (fun X ↦ Equiv.toIso
    { toFun x := (ofHom (MvPolynomial.aeval x)).op
      invFun φ i := φ.unop.hom (MvPolynomial.X i)
      left_inv x := by
        funext i
        exact MvPolynomial.aeval_X x i
      right_inv φ := by
        refine Quiver.Hom.unop_inj (CommAlgCat.hom_ext (MvPolynomial.algHom_ext fun i ↦ ?_))
        simp })
    fun f ↦ by
      ext x
      refine Quiver.Hom.unop_inj (CommAlgCat.hom_ext (MvPolynomial.algHom_ext fun i ↦ ?_))
      -- Both sides evaluate the `i`-th variable at the image of `x` under `f`.
      change MvPolynomial.aeval _ (MvPolynomial.X i) =
        f.unop.unop.hom (MvPolynomial.aeval x (MvPolynomial.X i))
      exact (MvPolynomial.aeval_X _ i).trans
        (congr_arg f.unop.unop.hom (MvPolynomial.aeval_X x i)).symm

@[simp]
lemma affineSpaceFunctorIsoYoneda_hom_app_apply {A : CommAlgCat.{u} R}
    (x : (affineSpaceFunctor.{u, u, u} R σ).obj (op (op A))) :
    (affineSpaceFunctorIsoYoneda R σ).hom.app _ x = (ofHom (MvPolynomial.aeval x)).op :=
  (rfl)

@[simp]
lemma affineSpaceFunctorIsoYoneda_inv_app_apply {A : CommAlgCat.{u} R}
    (φ : (yoneda.obj (op (CommAlgCat.of R (MvPolynomial σ R)))).obj (op (op A))) (i : σ) :
    (affineSpaceFunctorIsoYoneda R σ).inv.app _ φ i = φ.unop.hom (MvPolynomial.X i) :=
  (rfl)

instance : (affineSpaceFunctor.{u, u, u} R σ).IsRepresentable :=
  isRepresentable_of_natIso _ (affineSpaceFunctorIsoYoneda R σ).symm

variable (R σ) in
/-- Affine space is a FOP scheme. -/
theorem isLocallyRepresentable_affineSpaceFunctor :
    IsLocallyRepresentable (affineSpaceFunctor.{u, u, u} R σ) :=
  isLocallyRepresentable_of_isRepresentable _

section Coordinates

variable (R) in
/-- The {lean}`i`-th coordinate $`\mathbb{A}^{\sigma} \longrightarrow \mathbb{A}^1`. -/
def coordinate (i : σ) : affineSpaceFunctor.{u, u, u} R σ ⟶ affineLine R where
  app _ := TypeCat.ofHom fun x ↦ x i

/-- The {lean}`i`-th coordinate of a point. Not {attr}`@[simp]`: {tactic}`simp` normalizes the
codomain type first. -/
lemma coordinate_app_apply {A : CommAlgCat.{u} R} (i : σ)
    (x : (affineSpaceFunctor.{u, u, u} R σ).obj (op (op A))) :
    (coordinate R i).app _ x = x i :=
  (rfl)

variable (R) in
/-- The coordinate hyperplane $`\{T_i = 0\}` of $`\mathbb{A}^{\sigma}`. -/
def coordinateHyperplane (i : σ) : Subfunctor (affineSpaceFunctor.{u, u, u} R σ) :=
  (zeroSubfunctor R).preimage (coordinate R i)

variable (R) in
/-- The complement $`\{T_i \text{ invertible}\}` of the coordinate hyperplane of
$`\mathbb{A}^{\sigma}`. -/
def coordinateComplement (i : σ) : Subfunctor (affineSpaceFunctor.{u, u, u} R σ) :=
  (unitsSubfunctor R).preimage (coordinate R i)

@[simp]
lemma mem_coordinateHyperplane_iff {A : CommAlgCat.{u} R} (i : σ)
    (x : (affineSpaceFunctor.{u, u, u} R σ).obj (op (op A))) :
    x ∈ (coordinateHyperplane R i).obj (op (op A)) ↔ x i = 0 := by
  rw [coordinateHyperplane, Subfunctor.preimage_obj, Set.mem_preimage, coordinate_app_apply,
    mem_zeroSubfunctor_iff]

@[simp]
lemma mem_coordinateComplement_iff {A : CommAlgCat.{u} R} (i : σ)
    (x : (affineSpaceFunctor.{u, u, u} R σ).obj (op (op A))) :
    x ∈ (coordinateComplement R i).obj (op (op A)) ↔ IsUnit (x i) := by
  rw [coordinateComplement, Subfunctor.preimage_obj, Set.mem_preimage, coordinate_app_apply,
    mem_unitsSubfunctor_iff]

/-- The coordinate hyperplane $`\{T_i = 0\}` is a closed subfunctor of $`\mathbb{A}^{\sigma}`. -/
theorem isClosedSubfunctor_coordinateHyperplane (i : σ) :
    IsClosedSubfunctor (coordinateHyperplane R i) :=
  isClosedSubfunctor_zeroSubfunctor.preimage _

/-- The complement $`\{T_i \text{ invertible}\}` of a coordinate hyperplane is an open subfunctor of
$`\mathbb{A}^{\sigma}`. -/
theorem isOpenSubfunctor_coordinateComplement (i : σ) :
    IsOpenSubfunctor (coordinateComplement R i) :=
  isOpenSubfunctor_unitsSubfunctor.preimage _

/-- Under $`h_{R[T]} \cong \mathbb{A}^{\sigma}`, the coordinate hyperplane $`\{T_i = 0\}` is the
closed subfunctor $`V(T_i)`. -/
theorem preimage_coordinateHyperplane (i : σ) :
    (coordinateHyperplane R i).preimage (affineSpaceFunctorIsoYoneda R σ).inv =
      closedSubfunctor (CommAlgCat.of R (MvPolynomial σ R))
        (Ideal.span {(MvPolynomial.X i : MvPolynomial σ R)}) := by
  refine Subfunctor.eq_iff_forall_op_mem.2 fun B φ ↦ ?_
  rw [mem_closedSubfunctor_span_singleton_iff, Subfunctor.preimage_obj, Set.mem_preimage,
    mem_coordinateHyperplane_iff, affineSpaceFunctorIsoYoneda_inv_app_apply, Quiver.Hom.unop_op]

/-- Under $`h_{R[T]} \cong \mathbb{A}^{\sigma}`, the complement $`\{T_i \text{ invertible}\}` is the
open subfunctor $`D(T_i)`. -/
theorem preimage_coordinateComplement (i : σ) :
    (coordinateComplement R i).preimage (affineSpaceFunctorIsoYoneda R σ).inv =
      openSubfunctor (CommAlgCat.of R (MvPolynomial σ R))
        (Ideal.span {(MvPolynomial.X i : MvPolynomial σ R)}) := by
  refine Subfunctor.eq_iff_forall_op_mem.2 fun B φ ↦ ?_
  rw [mem_openSubfunctor_span_singleton_iff, Subfunctor.preimage_obj, Set.mem_preimage,
    mem_coordinateComplement_iff, affineSpaceFunctorIsoYoneda_inv_app_apply, Quiver.Hom.unop_op]

end Coordinates

end TauCeti.FunctorOfPoints
