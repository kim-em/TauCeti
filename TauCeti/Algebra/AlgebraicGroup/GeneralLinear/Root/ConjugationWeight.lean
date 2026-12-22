/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.ConjugationWeight
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.Datum
import scripts.DocRoles

set_option doc.verso true

/-!
# The root subgroups of $`\operatorname{GL}_n` are normalized by the diagonal torus through the
roots

For $`i \ne j` the elementary root subgroup $`x_{ij} : \mathbb{G}_a \to \operatorname{GL}_n` is
normalized by the diagonal torus through the root $`\varepsilon_i - \varepsilon_j`: on points,
$`t \cdot x_{ij}(c) = x_{ij}((t_i t_j^{-1}) c) \cdot t`. This file records the relation in the form
{name}`BialgHom.HasConjugationWeight` on the coordinate morphisms, which makes the weight shift of
the divided-power operators available on every $`\operatorname{GL}_n`-comodule: the operator
$`E_{ij}^{(m)}` maps the $`\chi`-weight submodule into the
$`\chi + m (\varepsilon_i - \varepsilon_j)`-weight submodule.

## Main results

* {forward}`TauCeti.GeneralLinear.diagonalTorusPoints_mul_rootSubgroupPoints`: the commutation
  relation $`t \cdot x_{ij}(c) = x_{ij}((t_i t_j^{-1}) c) \cdot t` on points, with the factor
  $`t_i t_j^{-1}` written as the value of the point $`t` at the character
  {forward_lean (ns := TauCeti.GeneralLinear)}`matrixUnitWeight i j`.
* {forward}`TauCeti.GeneralLinear.hasConjugationWeight_rootSubgroupCoordinateMap`: the diagonal
  torus normalizes $`x_{ij}` through
  {forward_lean (ns := TauCeti.GeneralLinear)}`matrixUnitWeight i j`.
* {forward}`TauCeti.GeneralLinear.dividedPower_rootSubgroupCoordinateMap_mem_weightSpace`: the
  divided-power operators of $`x_{ij}` shift diagonal-torus weights by multiples of
  $`\varepsilon_i - \varepsilon_j`.

## References

* J. C. Jantzen, _Representations of Algebraic Groups_ (2nd ed., 2003), II.1.19.
-/

public section

open WithConv
open scoped TensorProduct

namespace TauCeti.GeneralLinear

universe u w

variable {R : Type u} [CommRing R] {N : ℕ}

section Points

variable {A : Type w} [CommRing A] [Algebra R A]

/-- *A diagonal-torus point commutes with a root-subgroup point up to the root character.* On
points, $`t \cdot x_{ij}(c) = x_{ij}((t_i t_j^{-1}) c) \cdot t`, where $`t_i t_j^{-1}` is the value
of {lean}`t` at the character {lean}`matrixUnitWeight i j`. This is
{name}`diagonalTorusPoints_mul_rootSubgroupPoints_mul_inv` without the inverse and with the root
character evaluated on the point. -/
theorem diagonalTorusPoints_mul_rootSubgroupPoints {i j : Fin N} (hij : i ≠ j)
    (t : WithConv (MonoidAlgebra R (Multiplicative (ULift.{u} (Fin N) →₀ ℤ)) →ₐ[R] A))
    (c : WithConv (AdditiveGroup.coordinateHopfAlgebra R →ₐ[R] A)) :
    diagonalTorusPoints t * rootSubgroupPoints hij c =
      rootSubgroupPoints hij ((AdditiveGroup.gaPointsMulEquiv (R := R) (A := A)).symm
          (Multiplicative.ofAdd (t.ofConv (MonoidAlgebra.single (matrixUnitWeight i j) 1) *
            Multiplicative.toAdd (AdditiveGroup.gaPointsMulEquiv c)))) *
        diagonalTorusPoints t := by
  -- The character `εᵢ - εⱼ` evaluated on `t` is the quotient of the coordinates of `t`.
  have hw : (matrixUnitWeight i j : Multiplicative (ULift.{u} (Fin N) →₀ ℤ)) =
      Multiplicative.ofAdd (Finsupp.single (ULift.up i) 1) *
        (Multiplicative.ofAdd (Finsupp.single (ULift.up j) 1))⁻¹ := by
    rw [← ofAdd_diagonalRoot, diagonalRoot_eq_coordinateRoot, SplitTorus.coordinateRoot_def,
      ofAdd_sub, div_eq_mul_inv]
  have ht : t.ofConv (MonoidAlgebra.single (matrixUnitWeight i j) 1) =
      (SplitTorus.pointsMulEquiv t (ULift.up i) : A) *
        (((SplitTorus.pointsMulEquiv t (ULift.up j))⁻¹ : Aˣ) : A) := by
    rw [← DiagonalizableGroup.charOfPoint_apply_coe, hw, map_mul, map_inv, Units.val_mul,
      SplitTorus.pointsMulEquiv_eq_freeAbelianCharEquiv, freeAbelianCharEquiv_apply,
      freeAbelianCharEquiv_apply, DiagonalizableGroup.pointsMulEquiv_apply]
  rw [← mul_inv_eq_iff_eq_mul, diagonalTorusPoints_mul_rootSubgroupPoints_mul_inv, ht,
    mul_right_comm]

end Points

/-- *The diagonal torus of $`\operatorname{GL}_n` normalizes the root subgroup $`x_{ij}` through the
root $`\varepsilon_i - \varepsilon_j`.* Here the root is the character {lean}`matrixUnitWeight i j`
of the diagonal torus, which is {lean}`Multiplicative.ofAdd (diagonalRoot i j)`. -/
theorem hasConjugationWeight_rootSubgroupCoordinateMap {i j : Fin N} (hij : i ≠ j) :
    (rootSubgroupCoordinateMap (R := R) (N := N) hij).hom.HasConjugationWeight
      (diagonalTorusCoordinateMap (R := R) (N := N)).hom (matrixUnitWeight i j) := by
  -- The coordinate morphism of the diagonal torus sends its universal point `t` to
  -- `diagonalTorusPoints t`, and that of the root subgroup sends `c` to `rootSubgroupPoints c`.
  have ht : (diagonalTorusCoordinateMap (R := R) (N := N)).hom.mapDomain
        (toConv (Algebra.TensorProduct.includeLeft :
          MonoidAlgebra R (Multiplicative (ULift.{u} (Fin N) →₀ ℤ)) →ₐ[R]
            MonoidAlgebra R (Multiplicative (ULift.{u} (Fin N) →₀ ℤ)) ⊗[R]
              SymmetricAlgebra R R)) =
      diagonalTorusPoints (toConv Algebra.TensorProduct.includeLeft) := by
    rw [BialgHom.mapDomain_apply,
      ← CommHopfAlgCat.Hom.mapPointsFunctor_app_apply _ (CommAlgCat.of R _),
      mapPointsFunctor_diagonalTorusCoordinateMap_app]
  rw [BialgHom.hasConjugationWeight_iff, mapDomain_rootSubgroupCoordinateMap,
    mapDomain_rootSubgroupCoordinateMap, ht, diagonalTorusPoints_mul_rootSubgroupPoints]
  simp

/-- *The divided-power operators of the root subgroup $`x_{ij}` of $`\operatorname{GL}_n` shift
weights by multiples of the root $`\varepsilon_i - \varepsilon_j`.* On every
$`\operatorname{GL}_n`-comodule, $`E_{ij}^{(m)}` maps the {lean}`χ`-weight submodule of the diagonal
torus into the weight submodule of $`\chi + m (\varepsilon_i - \varepsilon_j)`, written
multiplicatively. -/
theorem dividedPower_rootSubgroupCoordinateMap_mem_weightSpace {i j : Fin N} (hij : i ≠ j)
    {V : Type*} [AddCommMonoid V] [Module R V] [Comodule R (coordinateHopfAlgebra R N) V] (m : ℕ)
    {χ : Multiplicative (ULift.{u} (Fin N) →₀ ℤ)} {v : V}
    (hv : v ∈ DiagonalizableGroup.weightSpace V
      (diagonalTorusCoordinateMap (R := R) (N := N)).hom.toCoalgHom χ) :
    AdditiveGroup.dividedPower V (rootSubgroupCoordinateMap (R := R) (N := N) hij).hom.toCoalgHom
        m v ∈
      DiagonalizableGroup.weightSpace V
        (diagonalTorusCoordinateMap (R := R) (N := N)).hom.toCoalgHom
        (χ * matrixUnitWeight i j ^ m) :=
  (hasConjugationWeight_rootSubgroupCoordinateMap hij).dividedPower_mem_weightSpace m hv

end TauCeti.GeneralLinear
