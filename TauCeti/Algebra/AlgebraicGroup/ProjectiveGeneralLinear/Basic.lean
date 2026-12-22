/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.StdBasis
public import TauCeti.Algebra.AlgebraicGroup.ConstantMultiplication.Basic
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.HopfIdealPoints.Functor
import scripts.DocRoles

set_option doc.verso true

/-!
# The projective general linear group scheme as automorphisms of a matrix algebra

For a commutative ring $`R` and a natural number $`n`, this file constructs the affine group scheme
$`\operatorname{PGL}_n` over $`R` as the automorphism group scheme of the matrix algebra $`M_n`: the
closed subgroup scheme of $`\operatorname{GL}_{n^2}` of invertible linear maps of $`M_n` that are
multiplicative. Over every commutative $`R`-algebra $`A` its points are exactly the $`A`-algebra
automorphisms of $`M_n(A)`.

Concretely, $`M_n(R)` is free on the matrix units, numbered by {forward_lean}`Fin (n * n)` through
{name}`finProdFinEquiv`. The structure matrices of $`M_n(R)` in this basis are the left
multiplication matrices of the matrix units, and {module -checked}`TauCeti.ConstantMultiplication`
provides the Hopf ideal of $`O(\operatorname{GL}_{n^2})` cutting out the matrices preserving that
multiplication. A bijective multiplicative linear map of a unital algebra automatically preserves
the identity, so these matrices are exactly the matrices of algebra automorphisms.

This is the representing object for the projective general linear group: the conjugation
homomorphism $`\operatorname{GL}_n \to \operatorname{PGL}_n`, its kernel and its surjectivity on
field-valued points are in
{module -checked}`TauCeti.Algebra.AlgebraicGroup.ProjectiveGeneralLinear.Conjugation`. The pointwise
quotient $`A \mapsto \operatorname{GL}_n(A) / Z(\operatorname{GL}_n(A))` of
{name (scope := "TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Projective")}`TauCeti.GeneralLinear.pglPointsFunctor`
maps injectively into the points of $`\operatorname{PGL}_n` by conjugation
({name (scope := "TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InnerAut")}`Matrix.ProjGenLinGroup.innerAut_injective`),
and bijectively over a field.

## Main declarations

* {forward}`TauCeti.ProjectiveGeneralLinear.matrixUnitBasis`: the basis of matrix units of
  $`M_n(S)`, indexed by {forward_lean}`Fin (n * n)`.
* {forward}`TauCeti.ProjectiveGeneralLinear.structureMatrix`: the structure matrices of $`M_n(R)` in
  that basis.
* {forward}`TauCeti.ProjectiveGeneralLinear.definingHopfIdeal`,
  {forward}`TauCeti.ProjectiveGeneralLinear.coordinateHopfAlgebra` and
  {forward}`TauCeti.ProjectiveGeneralLinear.groupScheme`: the closed subgroup scheme
  $`\operatorname{PGL}_n` of $`\operatorname{GL}_{n^2}`.
* {forward}`TauCeti.ProjectiveGeneralLinear.autToGeneralLinear`: the matrix of an algebra
  automorphism of $`M_n(A)` in the matrix-unit basis.
* {forward}`TauCeti.ProjectiveGeneralLinear.hopfIdealPointsSubgroup_definingHopfIdeal`: the matrix
  points of $`\operatorname{PGL}_n` are exactly the matrices of algebra automorphisms.
* {forward}`TauCeti.ProjectiveGeneralLinear.pointsMulEquiv`: the points of $`\operatorname{PGL}_n`
  with values in $`A` are the group of $`A`-algebra automorphisms of $`M_n(A)`.
* {forward}`TauCeti.ProjectiveGeneralLinear.pointsMulEquiv_mapPoints`: this identification is
  natural in $`A`: mapping a point along $`A \longrightarrow B` extends its automorphism to
  $`M_n(B)`.

## References

* J. S. Milne, _Algebraic Groups_ (2017), where $`\operatorname{PGL}_n` is identified with the
  automorphism group functor of the matrix algebra $`M_n`.
* W. C. Waterhouse, _Introduction to Affine Group Schemes_ (1979), Chapter 1, for closed
  subgroups of $`\operatorname{GL}_n` cut out by polynomial identities.
-/

public section

open CategoryTheory Matrix WithConv

namespace TauCeti.ProjectiveGeneralLinear

universe u v w

noncomputable section

section MatrixUnits

variable (n : ℕ) (S : Type v) [CommRing S]

/-- The basis of {lean}`Matrix (Fin n) (Fin n) S` by matrix units, indexed by {lean}`Fin (n * n)`
through {name}`finProdFinEquiv`: the $`k`th basis vector is
{lean}`Matrix.single (n := Fin n) (m := Fin n) (α := S)` applied to $`i`, $`j` and $`1` for
{forward_lean}`(i, j) = finProdFinEquiv.symm k`. -/
def matrixUnitBasis : Module.Basis (Fin (n * n)) S (Matrix (Fin n) (Fin n) S) :=
  (Matrix.stdBasis S (Fin n) (Fin n)).reindex finProdFinEquiv

/-- The {lean}`k`th matrix unit. -/
@[simp]
theorem matrixUnitBasis_apply (k : Fin (n * n)) :
    matrixUnitBasis n S k =
      Matrix.single (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 1 := by
  rw [matrixUnitBasis, Module.Basis.reindex_apply, Matrix.stdBasis_eq_single]

/-- The {lean}`k`th coordinate of a matrix in the matrix-unit basis is its entry at
{lean}`finProdFinEquiv.symm k`. -/
@[simp]
theorem matrixUnitBasis_repr_apply (x : Matrix (Fin n) (Fin n) S) (k : Fin (n * n)) :
    (matrixUnitBasis n S).repr x k =
      x (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 := by
  simp [matrixUnitBasis, Matrix.stdBasis]

variable (R : Type u) [CommRing R]

/-- The structure matrices of the matrix algebra $`M_n(R)`: the {lean}`k`th one is the matrix, in
the matrix-unit basis, of left multiplication by the {lean}`k`th matrix unit. -/
def structureMatrix (k : Fin (n * n)) : Matrix (Fin (n * n)) (Fin (n * n)) R :=
  Algebra.leftMulMatrix (matrixUnitBasis n R) (matrixUnitBasis n R k)

/-- The structure matrices are defined over the base: read in any commutative {lean}`R`-algebra
{lean}`S`, they are the structure matrices of $`M_n(S)`. -/
theorem toMatrix_mulLeft_matrixUnitBasis [Algebra R S] (k : Fin (n * n)) :
    LinearMap.toMatrix (matrixUnitBasis n S) (matrixUnitBasis n S)
        (LinearMap.mulLeft S (matrixUnitBasis n S k)) =
      (structureMatrix n R k).map (algebraMap R S) := by
  ext a c
  rw [Matrix.map_apply, structureMatrix, Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply,
    LinearMap.toMatrix_apply]
  simp only [LinearMap.mulLeft_apply, Algebra.coe_lmul_eq_mul, LinearMap.mul_apply',
    matrixUnitBasis_apply, matrixUnitBasis_repr_apply]
  simp [Matrix.mul_apply, Matrix.single_apply, apply_ite (algebraMap R S)]

end MatrixUnits

section Scheme

variable (n : ℕ) (R : Type u) [CommRing R]

/-- The Hopf ideal of $`O(\operatorname{GL}_{n^2})` cutting out the invertible linear maps of $`M_n`
that are multiplicative. -/
abbrev definingHopfIdeal : HopfIdeal R (GeneralLinear.coordinateHopfAlgebra R (n * n)) :=
  ConstantMultiplication.definingHopfIdeal R (n * n) (structureMatrix n R)

/-- The coordinate Hopf algebra of $`\operatorname{PGL}_n`, the automorphism group scheme of $`M_n`.
-/
abbrev coordinateHopfAlgebra : _root_.CommHopfAlgCat.{u} R :=
  ConstantMultiplication.coordinateHopfAlgebra R (n * n) (structureMatrix n R)

/-- The projective general linear group scheme $`\operatorname{PGL}_n` over {lean}`R`, as the
automorphism group scheme of the matrix algebra $`M_n`, a closed subgroup scheme of
$`\operatorname{GL}_{n^2}`. -/
abbrev groupScheme :=
  ConstantMultiplication.groupScheme R (n * n) (structureMatrix n R)

end Scheme

section Points

variable (n : ℕ) {R : Type u} [CommRing R] (A : Type w) [CommRing A] [Algebra R A]

/-- The matrix, in the matrix-unit basis, of an {lean}`A`-algebra automorphism of $`M_n(A)`, as a
homomorphism into $`\operatorname{GL}_{n^2}(A)`. -/
def autToGeneralLinear :
    (Matrix (Fin n) (Fin n) A ≃ₐ[A] Matrix (Fin n) (Fin n) A) →*
      Matrix.GeneralLinearGroup (Fin (n * n)) A :=
  (Units.map (LinearMap.toMatrixAlgEquiv (matrixUnitBasis n A)).toRingEquiv.toMonoidHom).comp
    ((Units.map (AlgEquiv.toLinearMapHom A _)).comp toUnits.toMonoidHom)

variable {A}

/-- The underlying matrix of {lean}`autToGeneralLinear n A e` is the matrix of {lean}`e` in the
matrix-unit basis. -/
@[simp]
theorem coe_autToGeneralLinear (e : Matrix (Fin n) (Fin n) A ≃ₐ[A] Matrix (Fin n) (Fin n) A) :
    (autToGeneralLinear n A e : Matrix (Fin (n * n)) (Fin (n * n)) A) =
      LinearMap.toMatrix (matrixUnitBasis n A) (matrixUnitBasis n A) e.toLinearMap := by
  ext i j
  simp [autToGeneralLinear, LinearMap.toMatrixAlgEquiv_apply, LinearMap.toMatrix_apply]

/-- An algebra automorphism of $`M_n(A)` is determined by its matrix. -/
theorem autToGeneralLinear_injective : Function.Injective (autToGeneralLinear n A) := by
  intro e₁ e₂ h
  have h' := congrArg (fun g : Matrix.GeneralLinearGroup (Fin (n * n)) A =>
    (g : Matrix (Fin (n * n)) (Fin (n * n)) A)) h
  simp only [coe_autToGeneralLinear, (LinearMap.toMatrix _ _).injective.eq_iff] at h'
  exact AlgEquiv.ext fun x => LinearMap.congr_fun h' x

variable (R) in
/-- The matrix in the matrix-unit basis of a linear endomorphism of $`M_n(A)` preserves the
multiplication exactly when the endomorphism is multiplicative. -/
theorem preserves_toMatrix_iff (f : Matrix (Fin n) (Fin n) A →ₗ[A] Matrix (Fin n) (Fin n) A) :
    ConstantMultiplication.Preserves R (n * n) (structureMatrix n R)
        (LinearMap.toMatrix (matrixUnitBasis n A) (matrixUnitBasis n A) f) ↔
      ∀ x y, f (x * y) = f x * f y :=
  ConstantMultiplication.preserves_toMatrix_iff R (n * n) (structureMatrix n R)
    (matrixUnitBasis n A) (toMatrix_mulLeft_matrixUnitBasis n A R) f

variable (R) in
/-- *An invertible matrix preserves the multiplication of $`M_n(A)` exactly when it is the matrix
of an algebra automorphism.* Multiplicativity and bijectivity force the identity to be
preserved. -/
theorem preserves_iff_mem_range_autToGeneralLinear
    (g : Matrix.GeneralLinearGroup (Fin (n * n)) A) :
    ConstantMultiplication.Preserves R (n * n) (structureMatrix n R)
        (g : Matrix (Fin (n * n)) (Fin (n * n)) A) ↔
      g ∈ (autToGeneralLinear n A).range := by
  constructor
  · intro hg
    let f := Matrix.toLin (matrixUnitBasis n A) (matrixUnitBasis n A)
      (g : Matrix (Fin (n * n)) (Fin (n * n)) A)
    have hf : ∀ x y, f (x * y) = f x * f y := by
      rw [← preserves_toMatrix_iff n R, LinearMap.toMatrix_toLin]
      exact hg
    let g' := Matrix.toLin (matrixUnitBasis n A) (matrixUnitBasis n A)
      (↑g⁻¹ : Matrix (Fin (n * n)) (Fin (n * n)) A)
    let l : Matrix (Fin n) (Fin n) A ≃ₗ[A] Matrix (Fin n) (Fin n) A :=
      LinearEquiv.ofLinearMap f g'
        (by simp [f, g', ← Matrix.toLin_mul])
        (by simp [f, g', ← Matrix.toLin_mul])
    -- `l` is `f`, so it is multiplicative.
    have hmul : ∀ x y, l (x * y) = l x * l y := hf
    refine ⟨AlgEquiv.ofLinearEquiv l hmul, Units.ext ?_⟩
    have hl : (l : Matrix (Fin n) (Fin n) A →ₗ[A] Matrix (Fin n) (Fin n) A) = f :=
      LinearMap.ext fun x => by simp [l]
    rw [coe_autToGeneralLinear, ← AlgEquiv.toLinearEquiv_toLinearMap,
      AlgEquiv.toLinearEquiv_ofLinearEquiv, hl, LinearMap.toMatrix_toLin]
  · rintro ⟨e, rfl⟩
    rw [coe_autToGeneralLinear, preserves_toMatrix_iff n R]
    exact fun x y => map_mul e x y

variable (R) in
/-- *The matrix points of $`\operatorname{PGL}_n` are the matrices of algebra automorphisms*: the
subgroup of $`\operatorname{GL}_{n^2}(A)` cut out by the defining Hopf ideal is the image of the
automorphism group of $`M_n(A)`. -/
theorem hopfIdealPointsSubgroup_definingHopfIdeal (A : Type w) [CommRing A] [Algebra R A] :
    GeneralLinear.hopfIdealPointsSubgroup (n * n) (definingHopfIdeal n R) A =
      (autToGeneralLinear n A).range := by
  ext g
  have h := ConstantMultiplication.mem_definingPointsSubgroup_iff R (n * n) (structureMatrix n R)
    ((GeneralLinear.pointsMulEquiv (n * n)).symm g)
  rw [MulEquiv.apply_symm_apply, CommHopfAlgCat.mem_quotientPointsSubgroup_iff] at h
  rw [← preserves_iff_mem_range_autToGeneralLinear n R,
    GeneralLinear.mem_hopfIdealPointsSubgroup_iff]
  exact h

variable (R) in
/-- *The points of $`\operatorname{PGL}_n` are the automorphisms of the matrix algebra*: for every
commutative {lean}`R`-algebra {lean}`A`, the group of {lean}`A`-points of $`\operatorname{PGL}_n` is
the group of {lean}`A`-algebra automorphisms of $`M_n(A)`. -/
def pointsMulEquiv (A : CommAlgCat.{w} R) :
    HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra n R) A ≃*
      (Matrix (Fin n) (Fin n) A ≃ₐ[A] Matrix (Fin n) (Fin n) A) :=
  (GeneralLinear.hopfIdealPointsSubgroupMulEquiv (n * n) (definingHopfIdeal n R) A).trans
    ((MulEquiv.subgroupCongr (hopfIdealPointsSubgroup_definingHopfIdeal n R A)).trans
      (MonoidHom.ofInjective (autToGeneralLinear_injective n (A := A))).symm)

/-- The automorphism attached to a point of $`\operatorname{PGL}_n` has, as its matrix, the
invertible matrix of the underlying point of $`\operatorname{GL}_{n^2}`. Together with
{name}`autToGeneralLinear_injective` this determines {name}`pointsMulEquiv`. -/
@[simp]
theorem autToGeneralLinear_pointsMulEquiv (A : CommAlgCat.{w} R)
    (q : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra n R) A) :
    autToGeneralLinear n A (pointsMulEquiv n R A q) =
      GeneralLinear.pointsMulEquiv (n * n)
        (CommHopfAlgCat.quotientPointsHom _ (definingHopfIdeal n R) A q) := by
  rw [pointsMulEquiv, MulEquiv.trans_apply, MulEquiv.trans_apply,
    MonoidHom.apply_ofInjective_symm, MulEquiv.subgroupCongr_apply,
    GeneralLinear.coe_hopfIdealPointsSubgroupMulEquiv_apply]

/-- *Naturality of the automorphisms attached to points of $`\operatorname{PGL}_n`*: the
automorphism of $`M_n(B)` attached to the image of a point along $`\varphi : A \longrightarrow B`
extends the automorphism of $`M_n(A)` attached to the point,
$`e'(\operatorname{map}(\varphi, x)) = \operatorname{map}(\varphi, e(x))`. -/
theorem pointsMulEquiv_mapPoints {A B : CommAlgCat.{w} R} (φ : A ⟶ B)
    (q : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra n R) A)
    (x : Matrix (Fin n) (Fin n) A) :
    pointsMulEquiv n R B (HopfAlgebra.mapPoints φ q) (x.map φ) =
      (pointsMulEquiv n R A q x).map φ := by
  have hM : LinearMap.toMatrix (matrixUnitBasis n B) (matrixUnitBasis n B)
        (pointsMulEquiv n R B (HopfAlgebra.mapPoints φ q)).toLinearMap =
      (LinearMap.toMatrix (matrixUnitBasis n A) (matrixUnitBasis n A)
        (pointsMulEquiv n R A q).toLinearMap).map φ := by
    rw [← coe_autToGeneralLinear, ← coe_autToGeneralLinear, autToGeneralLinear_pointsMulEquiv,
      autToGeneralLinear_pointsMulEquiv]
    have hq : CommHopfAlgCat.quotientPointsHom _ (definingHopfIdeal n R) B
        (HopfAlgebra.mapPoints φ q) =
        AlgHom.mapValue (H := GeneralLinear.coordinateHopfAlgebra R (n * n)) φ.hom
          (CommHopfAlgCat.quotientPointsHom _ (definingHopfIdeal n R) A q) := by
      rw [CommHopfAlgCat.quotientPointsHom_apply, CommHopfAlgCat.quotientPointsHom_apply,
        AlgHom.mapValue_apply, HopfAlgebra.mapPoints_apply, ofConv_toConv, ofConv_toConv,
        AlgHom.comp_assoc]
    rw [hq, GeneralLinear.pointsMulEquiv_apply, GeneralLinear.pointsMulEquiv_apply,
      GeneralLinear.pointToGeneralLinear_mapValue]
    ext a c
    exact Matrix.GeneralLinearGroup.map_apply _ a c _
  ext i j
  have key := congrFun (LinearMap.toMatrix_mulVec_repr (matrixUnitBasis n B)
    (matrixUnitBasis n B) (pointsMulEquiv n R B (HopfAlgebra.mapPoints φ q)).toLinearMap
    (x.map φ)) (finProdFinEquiv (i, j))
  have key' := congrFun (LinearMap.toMatrix_mulVec_repr (matrixUnitBasis n A)
    (matrixUnitBasis n A) (pointsMulEquiv n R A q).toLinearMap x) (finProdFinEquiv (i, j))
  rw [hM] at key
  simp only [matrixUnitBasis_repr_apply, Equiv.symm_apply_apply, AlgEquiv.toLinearMap_apply]
    at key key'
  rw [← key, Matrix.map_apply, ← key', Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct,
    map_sum]
  simp

end Points

end

end TauCeti.ProjectiveGeneralLinear
