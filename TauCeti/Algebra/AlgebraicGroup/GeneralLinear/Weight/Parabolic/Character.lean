/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CharacterValue
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Determinant
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Weight.Parabolic.Basic
public import TauCeti.Algebra.Bialgebra.GroupLike.Map
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.MultiplicativeMatrix
import TauCeti.LinearAlgebra.Matrix.Triangular
import scripts.DocRoles

set_option doc.verso true

/-!
# The diagonal characters of the Borel subgroups of $`\operatorname{GL}_n` containing the diagonal
torus

Let $`w` be an injective ranking of the indices {forward_lean}`Fin n` in a linear order, over a
commutative ring $`R`. The weight parabolic of $`w`
({name}`TauCeti.GeneralLinear.weightParabolicCoordinateHopfAlgebra`) is then the Borel subgroup
$`B_w` of $`\operatorname{GL}_n` of the matrices $`g` with $`g_{ij} = 0` whenever $`w(i) < w(j)`:
the lower triangular matrices for a strictly increasing $`w`, the upper triangular matrices for a
strictly decreasing $`w`, and a conjugate of these by a permutation matrix in general.

The $`i`-th diagonal entry is a character of $`B_w`: restricted to $`B_w` the generic matrix is
triangular for $`w`, so in $`\Delta x_{ii} = \sum_l x_{il} \otimes x_{li}` only the term
$`x_{ii} \otimes x_{ii}` survives. This file records these characters as group-like elements of the
coordinate Hopf algebra of $`B_w`, together with their monomials: an integer vector $`d` gives the
character $`b \mapsto \prod_i b_{ii}^{d_i}`
({forward}`TauCeti.GeneralLinear.weightParabolicWeightGroupLike`). The determinant of
$`\operatorname{GL}_n` restricts to the character of the constant vector $`1`.

## Main declarations

* {forward}`TauCeti.GeneralLinear.weightParabolicDiagonalGroupLike`: the $`i`-th diagonal entry, as
  a group-like element of the coordinate Hopf algebra of $`B_w`.
* {forward}`TauCeti.GeneralLinear.weightParabolicWeightGroupLike`: the character
  $`b \mapsto \prod_i b_{ii}^{d_i}` of an integer vector $`d`.
* {forward}`TauCeti.GeneralLinear.val_characterValue_weightParabolicDiagonalGroupLike` and
  {forward}`TauCeti.GeneralLinear.characterValue_weightParabolicWeightGroupLike`: the values of
  these characters at a point of $`B_w` are the diagonal entries of its matrix and the products of
  their integer powers.
* {forward}`TauCeti.GeneralLinear.mapGroupLike_weightParabolicCoordinateMap_determinantGroupLike`:
  the determinant restricts to the character of the constant vector $`1`.
* {forward}`TauCeti.GeneralLinear.weightParabolicWeightGroupLike_add_const`: shifting $`d` by a
  constant $`e` multiplies its character by the restriction of $`\det^e`.

## References

* J. S. Milne, _Algebraic Groups_ (2017), Example 21.2 and Definition 22.21.
* J. C. Jantzen, _Representations of Algebraic Groups_, 2nd ed., II.1.8.
-/

public section

open scoped TensorProduct

namespace TauCeti.GeneralLinear

universe u v

variable (R : Type u) [CommRing R] {n : ℕ} {α : Type*} [LinearOrder α] {w : Fin n → α}

/-- The {lean}`i`-th diagonal character of the Borel subgroup $`B_w` of $`\operatorname{GL}_n`
attached to an injective ranking {lean}`w`: the image of the generic diagonal entry $`x_{ii}` in the
coordinate Hopf algebra of $`B_w`, where it is group-like. On points it sends a matrix of $`B_w` to
its {lean}`i`-th diagonal entry. -/
noncomputable def weightParabolicDiagonalGroupLike (hw : Function.Injective w) (i : Fin n) :
    GroupLike R (weightParabolicCoordinateHopfAlgebra R w) where
  val := (weightParabolicCoordinateMap R w).hom (genericMatrix R n i i)
  isGroupLikeElem_val := by
    have hw' : Function.Injective (OrderDual.toDual ∘ w) := OrderDual.toDual.injective.comp hw
    have hX := blockTriangular_map_weightParabolicCoordinateMap_genericMatrix R w
    refine ⟨?_, ?_⟩
    · simp
    · -- The image of the generic matrix is multiplicative, and the diagonal of a product of
      -- matrices that are triangular for an injective ranking is the product of the diagonals.
      have h := congr($(map_comul_map_genericMatrix (weightParabolicCoordinateMap R w).hom) i i)
      have hd := congrFun (Matrix.BlockTriangular.diag_mul hw'
        (hX.map (Algebra.TensorProduct.includeLeft (S := R)
          (B := weightParabolicCoordinateHopfAlgebra R w)))
        (hX.map (Algebra.TensorProduct.includeRight (R := R)
          (A := weightParabolicCoordinateHopfAlgebra R w)))) i
      simp only [Pi.mul_apply, Matrix.diag_apply] at hd
      rw [hd] at h
      simpa using h

/-- The {lean}`i`-th diagonal character is the image of the generic diagonal entry $`x_{ii}`. -/
@[simp]
theorem val_weightParabolicDiagonalGroupLike (hw : Function.Injective w) (i : Fin n) :
    (weightParabolicDiagonalGroupLike R hw i : weightParabolicCoordinateHopfAlgebra R w) =
      (weightParabolicCoordinateMap R w).hom (genericMatrix R n i i) :=
  (rfl)

/-- *The diagonal characters on points.* The value of the {lean}`i`-th diagonal character at a point
of the Borel subgroup $`B_w`, with coefficients in a commutative {lean}`R`-algebra, is the
{lean}`i`-th diagonal entry of the matrix of the point. -/
theorem val_characterValue_weightParabolicDiagonalGroupLike {A : Type v} [CommRing A]
    [Algebra R A] (hw : Function.Injective w) (i : Fin n)
    (h : HopfAlgebra.points (R := R) (H := weightParabolicCoordinateHopfAlgebra R w)
      (CommAlgCat.of R A)) :
    ((weightParabolicDiagonalGroupLike R hw i).characterValue A h : A) =
      (pointsMulEquiv n (CommHopfAlgCat.quotientPointsHom (coordinateHopfAlgebra R n)
        (weightParabolicDefiningHopfIdeal R w) (CommAlgCat.of R A) h) :
          Matrix (Fin n) (Fin n) A) i i := by
  rw [pointsMulEquiv_apply, pointToGeneralLinear_apply,
    CommHopfAlgCat.quotientPointsHom_apply_apply]
  simp [weightParabolicCoordinateMap_def]

/-- The character $`b \mapsto \prod_i b_{ii}^{d_i}` of the Borel subgroup $`B_w` of
$`\operatorname{GL}_n` attached to an injective ranking {lean}`w` and an integer vector {lean}`d`:
the product of the powers $`\chi_i^{d_i}` of the diagonal characters. -/
noncomputable def weightParabolicWeightGroupLike (hw : Function.Injective w) (d : Fin n → ℤ) :
    GroupLike R (weightParabolicCoordinateHopfAlgebra R w) :=
  ∏ i, weightParabolicDiagonalGroupLike R hw i ^ d i

/-- The character of an integer vector {lean}`d` is the product of the powers $`\chi_i^{d_i}` of the
diagonal characters. -/
theorem weightParabolicWeightGroupLike_def (hw : Function.Injective w) (d : Fin n → ℤ) :
    weightParabolicWeightGroupLike R hw d = ∏ i, weightParabolicDiagonalGroupLike R hw i ^ d i :=
  (rfl)

/-- The character of the zero vector is trivial. -/
@[simp]
theorem weightParabolicWeightGroupLike_zero (hw : Function.Injective w) :
    weightParabolicWeightGroupLike R hw 0 = 1 := by
  simp [weightParabolicWeightGroupLike_def]

/-- The character of a sum of integer vectors is the product of their characters. -/
theorem weightParabolicWeightGroupLike_add (hw : Function.Injective w) (d e : Fin n → ℤ) :
    weightParabolicWeightGroupLike R hw (d + e) =
      weightParabolicWeightGroupLike R hw d * weightParabolicWeightGroupLike R hw e := by
  simp [weightParabolicWeightGroupLike_def, zpow_add, Finset.prod_mul_distrib]

/-- The character of the opposite of an integer vector is the inverse of its character. -/
theorem weightParabolicWeightGroupLike_neg (hw : Function.Injective w) (d : Fin n → ℤ) :
    weightParabolicWeightGroupLike R hw (-d) = (weightParabolicWeightGroupLike R hw d)⁻¹ := by
  simp [weightParabolicWeightGroupLike_def, Finset.prod_inv_distrib]

/-- The character of an integer multiple of an integer vector is the power of its character. -/
theorem weightParabolicWeightGroupLike_zsmul (hw : Function.Injective w) (m : ℤ)
    (d : Fin n → ℤ) :
    weightParabolicWeightGroupLike R hw (m • d) = weightParabolicWeightGroupLike R hw d ^ m := by
  simp [weightParabolicWeightGroupLike_def, zpow_mul', Finset.prod_zpow]

/-- The character of the vector with the single nonzero entry {lean}`k`, at the index {lean}`i`, is
the power $`\chi_i^k` of the {lean}`i`-th diagonal character. -/
theorem weightParabolicWeightGroupLike_single (hw : Function.Injective w) (i : Fin n) (k : ℤ) :
    weightParabolicWeightGroupLike R hw (Pi.single i k) =
      weightParabolicDiagonalGroupLike R hw i ^ k := by
  rw [weightParabolicWeightGroupLike_def,
    Finset.prod_eq_single i (fun j _ hj ↦ by simp [hj]) (by simp)]
  simp

/-- The character of a vector {lean}`e` of natural numbers is the image of the monomial
$`\prod_i x_{ii}^{e_i}` in the diagonal entries of the generic matrix. -/
theorem val_weightParabolicWeightGroupLike_natCast (hw : Function.Injective w) (e : Fin n → ℕ) :
    (weightParabolicWeightGroupLike R hw (fun i ↦ (e i : ℤ)) :
        weightParabolicCoordinateHopfAlgebra R w) =
      ∏ i, (weightParabolicCoordinateMap R w).hom (genericMatrix R n i i) ^ e i := by
  rw [weightParabolicWeightGroupLike_def, ← GroupLike.valMonoidHom_apply, map_prod]
  exact Finset.prod_congr rfl fun i _ ↦ by simp

/-- *The characters $`b \mapsto \prod_i b_{ii}^{d_i}` on points.* The value of the character of an
integer vector {lean}`d` at a point $`b` of the Borel subgroup $`B_w`, with coefficients in a
commutative {lean}`R`-algebra, is the product of the integer powers $`\chi_i(b)^d_i` of the values
of the diagonal characters. The underlying elements of these units are the diagonal entries of the
matrix of $`b`, by
{name}`TauCeti.GeneralLinear.val_characterValue_weightParabolicDiagonalGroupLike`. -/
@[simp]
theorem characterValue_weightParabolicWeightGroupLike {A : Type v} [CommRing A] [Algebra R A]
    (hw : Function.Injective w) (d : Fin n → ℤ)
    (h : HopfAlgebra.points (R := R) (H := weightParabolicCoordinateHopfAlgebra R w)
      (CommAlgCat.of R A)) :
    (weightParabolicWeightGroupLike R hw d).characterValue A h =
      ∏ i, (weightParabolicDiagonalGroupLike R hw i).characterValue A h ^ d i := by
  rw [weightParabolicWeightGroupLike_def, GroupLike.characterValue_prod]
  exact Finset.prod_congr rfl fun i _ ↦ GroupLike.characterValue_zpow _ _ _

/-- *The determinant restricts to the product of the diagonal characters*: on the Borel subgroup
$`B_w` of $`\operatorname{GL}_n` attached to an injective ranking {lean}`w`, the determinant is the
character $`b \mapsto \prod_i b_{ii}` of the constant vector $`1`. -/
theorem mapGroupLike_weightParabolicCoordinateMap_determinantGroupLike
    (hw : Function.Injective w) :
    (weightParabolicCoordinateMap R w).hom.mapGroupLike (determinantGroupLike R n) =
      weightParabolicWeightGroupLike R hw 1 := by
  refine GroupLike.val_injective ?_
  rw [val_mapGroupLike_determinantGroupLike,
    (blockTriangular_map_weightParabolicCoordinateMap_genericMatrix R w).det_eq_prod_diag
      (OrderDual.toDual.injective.comp hw),
    weightParabolicWeightGroupLike_def, ← GroupLike.valMonoidHom_apply, map_prod]
  exact Finset.prod_congr rfl fun i _ ↦ by simp

/-- *Twisting by the determinant.* On the Borel subgroup $`B_w`, the character of the integer vector
{lean}`d` shifted by the constant {lean}`e` is the character of {lean}`d` times the restriction of
the power $`\det^e` of the determinant. -/
theorem weightParabolicWeightGroupLike_add_const (hw : Function.Injective w) (d : Fin n → ℤ)
    (e : ℤ) :
    weightParabolicWeightGroupLike R hw (fun i ↦ d i + e) =
      weightParabolicWeightGroupLike R hw d *
        (weightParabolicCoordinateMap R w).hom.mapGroupLike (determinantGroupLike R n ^ e) := by
  rw [map_zpow, mapGroupLike_weightParabolicCoordinateMap_determinantGroupLike R hw,
    ← weightParabolicWeightGroupLike_zsmul, ← weightParabolicWeightGroupLike_add]
  exact congrArg _ (funext fun i ↦ by simp)

end TauCeti.GeneralLinear
