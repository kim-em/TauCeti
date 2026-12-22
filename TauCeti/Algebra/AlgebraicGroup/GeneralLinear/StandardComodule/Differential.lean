/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Adjoint.RootSpace
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.StandardComodule
import scripts.DocRoles

set_option doc.verso true

/-!
# The differentiated standard representation of $`\operatorname{GL}_n`

The Lie algebra of $`\operatorname{GL}_n` acts on the standard representation $`k^n` by matrix
multiplication. On the matrix units $`E_{ij}` and the standard basis this reads
$`E_{ij} e_l = \delta_{jl} e_i`.

## Main declarations

* {forward}`TauCeti.GeneralLinear.differential_matrixUnitTangent_single`: the matrix unit $`E_{ij}`
  acts on the standard basis by $`E_{ij} e_l = \delta_{jl} e_i`.
-/

public section

namespace TauCeti.GeneralLinear

universe u

variable {k : Type u} [CommRing k] {n : ℕ}

attribute [local instance] standardComodule

/-- The matrix unit $`E_{ij}` acts on the standard basis by $`E_{ij} e_l = \delta_{jl} e_i`. -/
@[simp↓]
theorem differential_matrixUnitTangent_single (i j l : Fin n) :
    Comodule.differential (R := k) (H := coordinateHopfAlgebra k n) (M := Fin n → k)
        (Derivation.cotangentLinearEquiv (R := k) (A := coordinateHopfAlgebra k n) (B := k)
          (matrixUnitTangent i j)) (Pi.single l 1) =
      if j = l then Pi.single i 1 else 0 := by
  -- Contracting the standard coaction multiplies by the matrix of `d` on the generic entries,
  -- which is the matrix unit `E_ij`.
  have hmat : (Matrix.of fun a b ↦
      ((Bialgebra.CounitAlgebra.algEquivSelf k (coordinateHopfAlgebra k n) k).toLinearMap ∘ₗ
        (Derivation.cotangentLinearEquiv (R := k) (A := coordinateHopfAlgebra k n) (B := k)
          (matrixUnitTangent i j)).toLinearMap) (coordinateHopfAlgebraAlgEquiv k n
          (coordinateRingMap k n (MvPolynomial.X (a, b))))) = Matrix.single i j (1 : k) := by
    rw [← cotangentDualMatrixEquiv_matrixUnitTangent, cotangentDualMatrixEquiv_apply]
    ext a b
    rw [tangentMatrix_apply]
    rfl
  rw [Comodule.differential_apply, standardComodule_coact, LinearMap.tensorComponent_def,
    ← LinearMap.comp_apply, LinearMap.comp_assoc, rid_lTensor_comp_standardCoact, hmat,
    Matrix.mulVecLin_apply, Matrix.single_mulVec]
  ext a
  by_cases hjl : j = l <;> simp [hjl, Pi.single_apply, Function.update_apply]

end TauCeti.GeneralLinear
