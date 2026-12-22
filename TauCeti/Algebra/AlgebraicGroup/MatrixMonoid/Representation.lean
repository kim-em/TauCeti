/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.MatrixMonoid.FunctorOfPoints
public import TauCeti.Algebra.Coalgebra.Comodule.PointsAction
import scripts.DocRoles

set_option doc.verso true

/-!
# Matrices act on comodules of the matrix-coordinate bialgebra

Let $`M` be a right comodule over the matrix-coordinate bialgebra $`R[X_{ij}]` of a finite type
$`\iota`, that is, a rational representation of the monoid scheme $`\operatorname{Mat}_{\iota}`. A
point of $`\operatorname{Mat}_{\iota}` with values in a commutative $`R`-algebra $`A` acts
$`A`-linearly on $`A \otimes_{R} M` by pushing the coaction coefficients through it
({name}`TauCeti.Comodule.endOfPoint`). Reading points as matrices
({name}`TauCeti.MatrixMonoid.pointsMulEquiv`), this is an action of the multiplicative monoid of
{forward_lean}`Matrix ι ι A` on $`A \otimes_{R} M`
({forward}`TauCeti.MatrixMonoid.matrixRepresentation`): the identity matrix acts trivially and
products act as composites. It is natural in $`A`.

The action determines the coaction. At the generic matrix, with values in the coordinate ring
itself, the action sends $`1 \otimes m` to the coaction of $`m` with its two factors exchanged, so
two comodule structures on $`M` with the same action of the generic matrix coincide
({forward}`TauCeti.MatrixMonoid.comodule_ext_of_matrixRepresentation_genericMatrix`). Matrices with
values in the base ring $`R` alone need not suffice: over $`\mathbb{F}_2` the one-dimensional
comodules $`x \mapsto x \otimes X_{11}` and $`x \mapsto x \otimes X_{11}^2` of
$`\operatorname{Mat}_1` agree on every $`\mathbb{F}_2`-valued matrix, although they are told apart
by matrices with values in $`\mathbb{F}_4`.

## Main declarations

* {forward}`TauCeti.MatrixMonoid.matrixRepresentation`: the action of {forward_lean}`Matrix ι ι A`
  on $`A \otimes_{R} M`.
* {forward}`TauCeti.MatrixMonoid.rTensor_comp_matrixRepresentation`: naturality in the value
  algebra.
* {forward}`TauCeti.MatrixMonoid.matrixRepresentation_genericMatrix_one_tmul`: the generic matrix
  acts on $`1 \otimes m` by the coaction.
* {forward}`TauCeti.MatrixMonoid.comodule_ext_of_matrixRepresentation_genericMatrix`: the action of
  the generic matrix determines the comodule structure.

## References

* J. S. Milne, _Algebraic Groups_ (2017), §4.a, representations as comodules.
* J. A. Green, _Polynomial Representations of GLₙ_, §2.
-/

public section

open WithConv
open scoped TensorProduct

namespace TauCeti

namespace MatrixMonoid

universe u v w

variable {R : Type u} [CommRing R] {ι : Type v} [Fintype ι] [DecidableEq ι]
variable (M : Type*) [AddCommMonoid M] [Module R M] [Comodule R (coordinateBialgebra R ι) M]
variable {A : Type w} [CommSemiring A] [Algebra R A]

/-- The action of the matrices with entries in {lean}`A` on the scalar extension $`A \otimes_{R} M`
of a comodule of the matrix-coordinate bialgebra: a matrix acts as the point that evaluates the
coordinate functions at its entries. -/
noncomputable def matrixRepresentation : Representation A (Matrix ι ι A) (A ⊗[R] M) :=
  (Comodule.pointsRepresentation M).comp (pointsMulEquiv R ι A).symm.toMonoidHom

/-- A matrix acts on $`A \otimes_{R} M` through the point attached to it. -/
theorem matrixRepresentation_apply (g : Matrix ι ι A) :
    matrixRepresentation M g = Comodule.endOfPoint M (matrixToPoint (R := R) g).ofConv := by
  simp [matrixRepresentation]

/-- A point of the matrix monoid acts on $`A \otimes_{R} M` as its matrix. -/
@[simp]
theorem matrixRepresentation_pointToMatrix (f : WithConv (coordinateBialgebra R ι →ₐ[R] A)) :
    matrixRepresentation M (pointToMatrix f) = Comodule.endOfPoint M f.ofConv := by
  rw [matrixRepresentation_apply, matrixToPoint_pointToMatrix]

/-- A matrix sends $`a \otimes m` to {lean}`a` times the coaction of {lean}`m` with its coordinate
functions evaluated at the entries of the matrix. -/
theorem matrixRepresentation_tmul (g : Matrix ι ι A) (a : A) (m : M) :
    matrixRepresentation M g (a ⊗ₜ[R] m) =
      a • TensorProduct.comm R M A
        (LinearMap.lTensor M (matrixToPoint (R := R) g).ofConv.toLinearMap
          (Comodule.coact (R := R) (C := coordinateBialgebra R ι) m)) := by
  rw [matrixRepresentation_apply, Comodule.endOfPoint_tmul]

/-- *Naturality of the matrix action in the value algebra.* Acting by a matrix and then extending
scalars along $`\varphi : A \to B` agrees with extending scalars first and acting by the image
matrix. -/
theorem rTensor_comp_matrixRepresentation {B : Type*} [CommSemiring B] [Algebra R B]
    (φ : A →ₐ[R] B) (g : Matrix ι ι A) :
    LinearMap.rTensor M φ.toLinearMap ∘ₗ (matrixRepresentation M g).restrictScalars R =
      (matrixRepresentation M (g.map φ)).restrictScalars R ∘ₗ
        LinearMap.rTensor M φ.toLinearMap := by
  rw [matrixRepresentation_apply, matrixRepresentation_apply, Comodule.rTensor_comp_endOfPoint,
    matrixToPoint_map, ofConv_toConv]

/-- *The generic matrix acts by the coaction.* With values in the coordinate ring itself, the
generic matrix sends $`1 \otimes m` to the coaction of {lean}`m`, its two factors exchanged. -/
theorem matrixRepresentation_genericMatrix_one_tmul (m : M) :
    matrixRepresentation M (genericMatrix R ι) (1 ⊗ₜ[R] m) =
      TensorProduct.comm R M (coordinateBialgebra R ι)
        (Comodule.coact (R := R) (C := coordinateBialgebra R ι) m) := by
  rw [← pointToMatrix_toConv_id, matrixRepresentation_pointToMatrix, ofConv_toConv,
    Comodule.endOfPoint_tmul, one_smul, AlgHom.toLinearMap_id, LinearMap.lTensor_id,
    LinearMap.id_apply]

omit [Comodule R (coordinateBialgebra R ι) M] in
/-- *The action of the generic matrix determines the comodule.* Two comodule structures on {lean}`M`
over the matrix-coordinate bialgebra whose generic matrices act in the same way on the elements
$`1 \otimes m` are equal. -/
theorem comodule_ext_of_matrixRepresentation_genericMatrix
    {ρ σ : Comodule R (coordinateBialgebra R ι) M}
    (h : ∀ m : M,
      (letI := ρ; matrixRepresentation M (genericMatrix R ι) (1 ⊗ₜ[R] m)) =
        (letI := σ; matrixRepresentation M (genericMatrix R ι) (1 ⊗ₜ[R] m))) :
    ρ = σ := by
  ext m : 2
  have hm := h m
  rw [matrixRepresentation_genericMatrix_one_tmul,
    matrixRepresentation_genericMatrix_one_tmul] at hm
  exact (TensorProduct.comm R M (coordinateBialgebra R ι)).injective hm

end MatrixMonoid

end TauCeti
