/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Coordinate.LeadingMinor
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.DiagonalTorus.Basic
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.UpperTriangular.Character
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Weight
public import TauCeti.Algebra.AlgebraicGroup.UpperUnitriangular.Scheme
public import TauCeti.RepresentationTheory.ClassicalGroups.DominantWeight
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.HighestWeight.Dominant
import scripts.DocRoles

set_option doc.verso true

/-!
# The weights of the leading minors on $`\operatorname{GL}_n`

Let $`B^-` be the Borel subgroup of lower triangular matrices of $`\operatorname{GL}_n`, the weight
parabolic of a strictly increasing ranking $`w` of the indices, let $`B^+` be the subgroup of upper
triangular matrices and $`U^+` its subgroup of upper unitriangular matrices, over a commutative ring
$`R`. An integer vector $`d` gives the character $`\chi_d : b \mapsto \prod_i b_{ii}^{d_i}` of
$`B^-` and of $`B^+`. The module induced from $`\chi_d` is

```
∇(d) = {F ∈ O(GLₙ) | F(b g) = χ_d(b) F(g) for b in B⁻},
```

on which $`\operatorname{GL}_n` acts by right translation ({name}`GroupLike.leftWeightSubcomodule`).
The condition is an identity of functions on $`B^- \times \operatorname{GL}_n`, the equation
$`(q \otimes id) (\Delta F) = \chi_d \otimes F` for the restriction
$`q : O(\operatorname{GL}_n) \to O(B^-)`: it holds for the points $`b` and $`g` with coefficients in
every commutative $`R`-algebra, not only in $`R`. The point formulas below are identities of this
kind.

For a partition $`c` and an integer $`e`, the function $`F = \Delta_c \cdot \det^e`
({name}`TauCeti.GeneralLinear.leadingMinorFunction`) satisfies
$`F(b g u) = \chi_d(b) F(g) \chi_d(u)` for $`b` in $`B^-` and $`u` in $`B^+`, where $`d = c + e`. So
it lies in $`\nabla(d)`, it is a weight vector of weight $`d` for $`B^+` under right translation,
and it is fixed by $`U^+`, over every commutative ring. Every weakly decreasing $`d` is of the form
$`c + e`, so over a nonzero ring $`\nabla(d)` is nonzero for these $`d`.

## Main declarations

* {forward}`TauCeti.GeneralLinear.leadingMinorFunction_mem_leftWeightSubcomodule`: $`F` lies in
  $`\nabla(d)`.
* {forward}`TauCeti.GeneralLinear.leadingMinorFunction_mem_rightWeightSubcomodule_weightGroupLike`
  and {forward}`TauCeti.GeneralLinear.leadingMinorFunction_mem_rightWeightSubcomodule_one`: $`F` has
  weight $`d` for $`B^+`, and it is fixed by $`U^+`.
* {forward}`TauCeti.GeneralLinear.leadingMinorFunction_mem_weightSpace_diagonalTorus`: $`F` has
  weight $`d` for the diagonal torus.
* {forward}`TauCeti.DominantWeight.natCast_leadingMinorWeight_detShiftShape_add_detShift`: every
  dominant weight of $`\operatorname{GL}_n` is the weight of a product of leading principal minors,
  shifted by a constant.
* {forward}`TauCeti.GeneralLinear.leftWeightSubcomodule_weightParabolicWeightGroupLike_ne_bot`: over
  a nonzero ring, $`\nabla(d)` is nonzero for a weakly decreasing $`d`.

## References

* E. Eischen, M. Harris, J.-S. Li and C. Skinner, _p-adic L-functions for unitary groups_, Forum
  Math. Pi 8 (2020), Lemma 4.4.8, for the weight of the products $`\Delta_c` of leading principal
  minors; the twist by $`\det^e` extends it from partitions to integer weights.
* J. C. Jantzen, _Representations of Algebraic Groups_, 2nd ed., II.2.2 to II.2.6.
* J. S. Milne, _Algebraic Groups_ (2017), Definition 22.21 and Proposition 22.27.
-/

public section

open scoped TensorProduct

namespace TauCeti.DominantWeight

/-- *Dominant weights are weights of leading minors, twisted by the determinant.* A dominant weight
{lean}`l` of $`\operatorname{GL}_n` is the weight of the product of leading principal minors whose
exponents come from the rows of its polynomial part {name}`TauCeti.DominantWeight.detShiftShape`,
shifted by its last entry {name}`TauCeti.DominantWeight.detShift`. -/
theorem natCast_leadingMinorWeight_detShiftShape_add_detShift {n : ℕ}
    (l : DominantWeight n) (i : Fin n) :
    (leadingMinorWeight (leadingMinorExponent fun j : Fin n ↦ l.detShiftShape.rowLen j) i : ℤ) +
      l.detShift = l.val i := by
  have hc : Antitone fun j : Fin n ↦ l.detShiftShape.rowLen j := fun i j hij ↦
    l.detShiftShape.rowLen_anti i j (Fin.le_def.mp hij)
  rw [leadingMinorWeight_leadingMinorExponent hc]
  exact l.natCast_rowLen_detShiftShape_add_detShift i

end TauCeti.DominantWeight

namespace TauCeti.GeneralLinear

universe u

variable (R : Type u) [CommRing R] {n : ℕ} {α : Type*} [LinearOrder α] {w : Fin n → α}

/-- *Leading minors are induced functions.* Let $`B^-` be the Borel subgroup of lower triangular
matrices of $`\operatorname{GL}_n`, the weight parabolic of a strictly increasing ranking {lean}`w`.
The function $`F = \Delta_c \cdot \det^e` satisfies $`F(b g) = \chi_d(b) F(g)` for $`b` in $`B^-`,
where $`d = c + e` and $`\chi_d(b) = \prod_i b_{ii}^{d_i}`: it lies in the module induced from the
character $`\chi_d` of $`B^-`. -/
theorem leadingMinorFunction_mem_leftWeightSubcomodule (hw : StrictMono w) (m : Fin n → ℕ)
    (e : ℤ) :
    leadingMinorFunction R m e ∈
      (weightParabolicWeightGroupLike R hw.injective
        fun i ↦ (leadingMinorWeight m i : ℤ) + e).leftWeightSubcomodule
          (weightParabolicCoordinateMap R w).hom.toCoalgHom := by
  rw [weightParabolicWeightGroupLike_add_const, leadingMinorFunction_def]
  refine GroupLike.mul_mem_leftWeightSubcomodule ?_
    (GroupLike.val_mem_leftWeightSubcomodule_mapGroupLike _ _)
  rw [GroupLike.mem_leftWeightSubcomodule_iff_map_comul,
    map_comul_coordinateRingMap_leadingMinorProd_of_isLowerTriangular
      (isLowerTriangular_map_weightParabolicCoordinateMap_genericMatrix R hw),
    val_weightParabolicWeightGroupLike_natCast, AlgHom.id_apply, BialgHom.coe_toAlgHom]

/-- *The weight of the leading minors.* The function $`F = \Delta_c \cdot \det^e` on
$`\operatorname{GL}_n` satisfies $`F(g b) = F(g) \chi_d(b)` for $`b` in the subgroup of upper
triangular matrices, where $`d = c + e` and $`\chi_d(b) = \prod_i b_{ii}^{d_i}`: under right
translation it is a weight vector of weight $`d` for the upper triangular Borel subgroup. -/
theorem leadingMinorFunction_mem_rightWeightSubcomodule_weightGroupLike (m : Fin n → ℕ) (e : ℤ) :
    leadingMinorFunction R m e ∈
      (UpperTriangular.weightGroupLike R n
        fun i ↦ (leadingMinorWeight m i : ℤ) + e).rightWeightSubcomodule
          (UpperTriangular.coordinateMap R n).hom := by
  rw [leadingMinorFunction_def]
  refine (UpperTriangular.mul_determinantGroupLike_zpow_mem_rightWeightSubcomodule_iff _ e).mpr ?_
  rw [GroupLike.mem_rightWeightSubcomodule_iff_map_comul,
    map_comul_coordinateRingMap_leadingMinorProd_of_isUpperTriangular _
      (UpperTriangular.isUpperTriangular_map_coordinateMap_genericMatrix R n),
    UpperTriangular.val_weightGroupLike_natCast, AlgHom.id_apply, BialgHom.coe_toAlgHom]

/-- *Leading minors are fixed by the upper unitriangular subgroup.* The function
$`F = \Delta_c \cdot \det^e` on $`\operatorname{GL}_n` satisfies $`F(g u) = F(g)` for $`u` in the
subgroup $`U^+` of upper unitriangular matrices. -/
theorem leadingMinorFunction_mem_rightWeightSubcomodule_one (m : Fin n → ℕ) (e : ℤ) :
    leadingMinorFunction R m e ∈
      (1 : GroupLike R (UpperUnitriangular.coordinateHopfAlgebra R (Fin n))).rightWeightSubcomodule
        (UpperUnitriangular.coordinateMap R n).hom := by
  have h : coordinateHopfAlgebraAlgEquiv R n (coordinateRingMap R n (leadingMinorProd R m)) ∈
      (1 : GroupLike R (UpperUnitriangular.coordinateHopfAlgebra R
        (Fin n))).rightWeightSubcomodule (UpperUnitriangular.coordinateMap R n).hom := by
    have hU := UpperUnitriangular.isUpperUnitriangular_map_coordinateMap_genericMatrix R n
    rw [GroupLike.mem_rightWeightSubcomodule_iff_map_comul,
      map_comul_coordinateRingMap_leadingMinorProd_of_isUpperTriangular _ hU.isUpperTriangular,
      GroupLike.val_one, AlgHom.id_apply]
    exact congrArg _ (Finset.prod_eq_one fun j _ ↦
      (congrArg (· ^ leadingMinorWeight m j) (hU.apply_diag j)).trans (one_pow _))
  have h' := (GroupLike.mul_val_mem_rightWeightSubcomodule_iff (determinantGroupLike R n ^ e)).mpr h
  rwa [map_zpow, UpperUnitriangular.mapGroupLike_coordinateMap_determinantGroupLike, one_zpow,
    mul_one, ← leadingMinorFunction_def] at h'

/-- *Products of leading minors are weight vectors of the diagonal torus.* In the regular
representation of $`\operatorname{GL}_n`, the function $`F = \Delta_c \cdot \det^e` has weight
$`d = c + e` for the diagonal torus: $`F(g t) = F(g) \prod_i t_i^{d_i}` for a diagonal matrix $`t`.
-/
theorem leadingMinorFunction_mem_weightSpace_diagonalTorus (m : Fin n → ℕ) (e : ℤ) :
    leadingMinorFunction R m e ∈ DiagonalizableGroup.weightSpace (coordinateHopfAlgebra R n)
      (diagonalTorusCoordinateMap (R := R) (N := n)).hom.toCoalgHom
      (SplitTorus.weightCharacter
        fun i : ULift.{u} (Fin n) ↦ (leadingMinorWeight m i.down : ℤ) + e) := by
  refine UpperTriangular.mem_weightSpace_of_mem_weightSpace_weightGroupLike
    (UpperTriangular.mem_weightSpace_self_iff.mpr ?_)
  simp only [SplitTorus.toAdd_weightCharacter]
  exact leadingMinorFunction_mem_rightWeightSubcomodule_weightGroupLike R m e

/-- *Induction from a dominant character is nonzero.* Over a nonzero ring, let $`B^-` be the Borel
subgroup of lower triangular matrices of $`\operatorname{GL}_n`, the weight parabolic of a strictly
increasing ranking {lean}`w`. For a weakly decreasing integer vector {lean}`d`, the module induced
from the character $`b \mapsto \prod_i b_{ii}^{d_i}` of $`B^-` is nonzero. -/
theorem leftWeightSubcomodule_weightParabolicWeightGroupLike_ne_bot [Nontrivial R]
    (hw : StrictMono w) {d : Fin n → ℤ} (hd : Antitone d) :
    (weightParabolicWeightGroupLike R hw.injective d).leftWeightSubcomodule
      (weightParabolicCoordinateMap R w).hom.toCoalgHom ≠ ⊥ := by
  -- The leading minor function of the polynomial part of `d`, twisted by its last entry.
  have hF := leadingMinorFunction_mem_leftWeightSubcomodule R hw
    (leadingMinorExponent fun j : Fin n ↦ (DominantWeight.detShiftShape ⟨d, hd⟩).rowLen j)
    (DominantWeight.detShift ⟨d, hd⟩)
  rw [funext (DominantWeight.natCast_leadingMinorWeight_detShiftShape_add_detShift ⟨d, hd⟩)] at hF
  exact Subcomodule.ne_bot_iff.mpr ⟨_, hF, leadingMinorFunction_ne_zero R _ _⟩

end TauCeti.GeneralLinear
