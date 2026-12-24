/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.StandardComodule.Differential
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.StandardComodule.Weight
public import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace.Differential

set_option doc.verso true

/-!
# The weight shift for the standard representation of $`\operatorname{GL}_n`

This file checks {name}`Derivation.differential_mem_weightSpace_mul` on the standard representation
$`k^n` of $`\operatorname{GL}_n` with its diagonal torus. By the library results used here, the
basis vector $`e_l` has the weight $`e_l`
({name}`TauCeti.GeneralLinear.single_mem_weightSpace_diagonalTorus`), and the matrix unit $`E_{ij}`,
a vector of the adjoint weight space of $`e_i - e_j`, acts by $`E_{ij} e_l = \delta_{jl} e_i`
({name}`TauCeti.GeneralLinear.differential_matrixUnitTangent_single`), so that it moves the weight
$`e_j` to $`e_j + (e_i - e_j) = e_i`.

For $`\operatorname{GL}_2`, the matrix unit $`E_{12}` carries the weight space of $`(0, 1)` into
that of $`(1, 0)`, sends $`e_2` to $`e_1` and kills $`e_1`; the diagonal matrix unit $`E_{11}`, of
trivial weight, preserves every weight space.
-/

public section

namespace TauCeti.GeneralLinear

universe u

variable {k : Type u} [CommRing k]

attribute [local instance] standardComodule

/-- *$`E_{12}` raises the weight $`(0, 1)` to $`(1, 0)`.* For the standard representation of
$`\operatorname{GL}_2` and its diagonal torus, every vector of weight $`(0, 1)` is sent by the
matrix unit $`E_{12}` to a vector of weight $`(1, 0)`. -/
theorem differential_matrixUnitTangent_zero_one_mem_weightSpace {v : Fin 2 → k}
    (hv : v ∈ DiagonalizableGroup.weightSpace (Fin 2 → k)
      (diagonalTorusCoordinateMap (R := k) (N := 2)).hom.toCoalgHom
      (Multiplicative.ofAdd (Finsupp.single (ULift.up 1) 1))) :
    Comodule.differential (R := k) (H := coordinateHopfAlgebra k 2) (M := Fin 2 → k)
        (Derivation.cotangentLinearEquiv (R := k) (A := coordinateHopfAlgebra k 2) (B := k)
          (matrixUnitTangent 0 1)) v ∈
      DiagonalizableGroup.weightSpace (Fin 2 → k)
        (diagonalTorusCoordinateMap (R := k) (N := 2)).hom.toCoalgHom
        (Multiplicative.ofAdd (Finsupp.single (ULift.up 0) 1)) := by
  have h := Derivation.differential_mem_weightSpace_mul
    (matrixUnitTangent_mem_adjointWeightSpace (k := k) 0 1) hv
  have hw : Multiplicative.ofAdd (Finsupp.single (ULift.up (1 : Fin 2)) (1 : ℤ)) *
      matrixUnitWeight 0 1 = Multiplicative.ofAdd (Finsupp.single (ULift.up 0) 1) := by
    apply Multiplicative.toAdd.injective
    ext a
    simp [Finsupp.single_apply]
  rwa [hw] at h

/-- `E₁₂` sends the basis vector `e₂` of weight `(0, 1)` to the basis vector `e₁`. -/
example : Comodule.differential (R := k) (H := coordinateHopfAlgebra k 2) (M := Fin 2 → k)
    (Derivation.cotangentLinearEquiv (R := k) (A := coordinateHopfAlgebra k 2) (B := k)
      (matrixUnitTangent 0 1)) (Pi.single 1 1) = Pi.single 0 1 := by
  simp

/-- `E₁₂` kills the basis vector `e₁` of weight `(1, 0)`. -/
example : Comodule.differential (R := k) (H := coordinateHopfAlgebra k 2) (M := Fin 2 → k)
    (Derivation.cotangentLinearEquiv (R := k) (A := coordinateHopfAlgebra k 2) (B := k)
      (matrixUnitTangent 0 1)) (Pi.single 0 1) = 0 := by
  simp

/-- The diagonal matrix unit `E₁₁`, of trivial adjoint weight, preserves every weight space of the
standard representation of `GL₂`. -/
example {μ : Multiplicative (ULift.{u} (Fin 2) →₀ ℤ)} {v : Fin 2 → k}
    (hv : v ∈ DiagonalizableGroup.weightSpace (Fin 2 → k)
      (diagonalTorusCoordinateMap (R := k) (N := 2)).hom.toCoalgHom μ) :
    Comodule.differential (R := k) (H := coordinateHopfAlgebra k 2) (M := Fin 2 → k)
        (Derivation.cotangentLinearEquiv (R := k) (A := coordinateHopfAlgebra k 2) (B := k)
          (matrixUnitTangent 0 0)) v ∈
      DiagonalizableGroup.weightSpace (Fin 2 → k)
        (diagonalTorusCoordinateMap (R := k) (N := 2)).hom.toCoalgHom μ :=
  Derivation.differential_mem_weightSpace_of_mem_adjointWeightSpace_one
    (matrixUnitTangent_mem_trivialAdjointWeightSpace 0) hv

end TauCeti.GeneralLinear
