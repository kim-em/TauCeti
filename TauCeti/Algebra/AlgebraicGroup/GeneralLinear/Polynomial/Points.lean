/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Polynomial.Basic
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.StandardComodule
public import TauCeti.Algebra.AlgebraicGroup.MatrixMonoid.StandardComodule
import scripts.DocRoles

set_option doc.verso true

/-!
# Polynomial representations of $`\operatorname{GL}_n` as actions of matrices

The polynomial coordinates $`R[X_{ij}]` include into the coordinate Hopf algebra
$`R[X_{ij}, 1 / \det]` of $`\operatorname{GL}_n`
({name}`TauCeti.GeneralLinear.polynomialCoordinateBialgHom`); on points this is the inclusion of
invertible matrices among all matrices
({forward}`TauCeti.GeneralLinear.pointToMatrix_comp_polynomialCoordinateBialgHom`). Consequently,
when the coaction of a rational $`\operatorname{GL}_n`-module extends to the matrix monoid, a point
of $`\operatorname{GL}_n` acts through the extended action of its invertible matrix
({forward}`TauCeti.GeneralLinear.endOfPoint_eq_matrixRepresentation`): the polynomial representation
is the restriction to $`\operatorname{GL}_n` of an action of all matrices, over every commutative
value algebra.

The standard representation of $`\operatorname{GL}_n` on $`R^n` is polynomial: it is the
corestriction of the standard representation of the matrix monoid
({forward}`TauCeti.GeneralLinear.corestrict_standardComodule`), and this is its unique extension
({forward}`TauCeti.GeneralLinear.existsUnique_matrixMonoidComodule_standard`). This holds over every
commutative ring, including $`n = 0`.

## References

* J. A. Green, _Polynomial Representations of GLₙ_, §§1–2.
* J. S. Milne, _Algebraic Groups_ (2017), §4.a.
-/

public section

open WithConv
open scoped TensorProduct

namespace TauCeti.GeneralLinear

universe u

variable {R : Type u} [CommRing R] {n : ℕ}

/-- The matrix of a point of $`\operatorname{GL}_n`, viewed as a point of the matrix monoid through
the polynomial coordinates, is the invertible matrix that the point names. -/
@[simp]
theorem pointToMatrix_comp_polynomialCoordinateBialgHom {A : Type*} [CommRing A] [Algebra R A]
    (g : coordinateHopfAlgebra R n →ₐ[R] A) :
    MatrixMonoid.pointToMatrix (toConv (g.comp (polynomialCoordinateBialgHom R n).toAlgHom)) =
      (pointToGeneralLinear n (toConv g) : Matrix (Fin n) (Fin n) A) := by
  ext i j
  simp [pointToGeneralLinear_apply]

/-- *A polynomial representation is the restriction of an action of all matrices.* If the coaction
of a rational $`\operatorname{GL}_n`-module {lean}`M` extends to the matrix monoid through
{lean}`σ`, then a point of $`\operatorname{GL}_n` acts on $`A \otimes_{R} M` as its invertible
matrix acts through the extended action. -/
theorem endOfPoint_eq_matrixRepresentation
    (M : Type*) [AddCommMonoid M] [Module R M] [Comodule R (coordinateHopfAlgebra R n) M]
    (σ : Comodule R (MatrixMonoid.coordinateBialgebra R (Fin n)) M)
    (hσ : (polynomialCoordinateBialgHom R n).toCoalgHom.toLinearMap.lTensor M ∘ₗ σ.coact =
      Comodule.coact (R := R) (C := coordinateHopfAlgebra R n))
    {A : Type*} [CommRing A] [Algebra R A] (g : coordinateHopfAlgebra R n →ₐ[R] A) :
    Comodule.endOfPoint M g =
      (letI := σ; MatrixMonoid.matrixRepresentation M
        (pointToGeneralLinear n (toConv g) : Matrix (Fin n) (Fin n) A)) := by
  let := σ
  rw [← endOfPoint_matrixMonoidComodule R n M σ hσ g,
    ← pointToMatrix_comp_polynomialCoordinateBialgHom,
    MatrixMonoid.matrixRepresentation_pointToMatrix, ofConv_toConv]

variable (R n)

/-- The standard matrix-monoid coaction, pushed into the coordinates of $`\operatorname{GL}_n`, is
the standard coaction of $`\operatorname{GL}_n`. -/
theorem lTensor_polynomialCoordinateBialgHom_comp_standardComodule_coact :
    (polynomialCoordinateBialgHom R n).toCoalgHom.toLinearMap.lTensor (Fin n → R) ∘ₗ
        (MatrixMonoid.standardComodule R (Fin n)).coact =
      (standardComodule R n).coact := by
  apply (Pi.basisFun R (Fin n)).ext
  intro j
  rw [standardComodule_coact, LinearMap.comp_apply, Pi.basisFun_apply,
    MatrixMonoid.standardComodule_coact_single, standardCoact_apply_basisFun]
  simp

/-- *The standard representation of $`\operatorname{GL}_n` is polynomial*: it is the corestriction
of the standard representation of the matrix monoid along the inclusion of polynomial coordinates.
-/
theorem corestrict_standardComodule :
    (letI := MatrixMonoid.standardComodule R (Fin n);
      Comodule.Corestrict (polynomialCoordinateBialgHom R n).toCoalgHom) =
      standardComodule R n := by
  let := standardComodule R n
  exact CoalgHom.corestrict_eq_of_factor _ (MatrixMonoid.standardComodule R (Fin n))
    (lTensor_polynomialCoordinateBialgHom_comp_standardComodule_coact R n)

/-- The standard coaction of $`\operatorname{GL}_n` extends uniquely to the matrix monoid, and the
extension is the standard coaction of the matrix monoid. -/
theorem existsUnique_matrixMonoidComodule_standard :
    ∃! σ : Comodule R (MatrixMonoid.coordinateBialgebra R (Fin n)) (Fin n → R),
      (polynomialCoordinateBialgHom R n).toCoalgHom.toLinearMap.lTensor (Fin n → R) ∘ₗ
          σ.coact = (standardComodule R n).coact := by
  let := standardComodule R n
  exact ⟨MatrixMonoid.standardComodule R (Fin n),
    lTensor_polynomialCoordinateBialgHom_comp_standardComodule_coact R n, fun _ hσ ↦
      CoalgHom.comoduleFactor_unique _ (polynomialCoordinateBialgHom_injective R n) hσ
        (lTensor_polynomialCoordinateBialgHom_comp_standardComodule_coact R n)⟩

end TauCeti.GeneralLinear
