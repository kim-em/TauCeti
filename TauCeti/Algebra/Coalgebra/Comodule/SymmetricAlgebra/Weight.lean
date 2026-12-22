/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.MvPolynomial
public import TauCeti.Algebra.Coalgebra.Comodule.SymmetricAlgebra.Polynomial
import TauCeti.Algebra.Bialgebra.Hom.Basic
import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Corestrict
import TauCeti.Algebra.HopfAlgebra.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Weights of polynomial functions on a representation

Let $`V` be a comodule over a commutative Hopf algebra $`H`, with a finite basis $`b`. The
polynomial functions on $`V` form the comodule {name}`TauCeti.Comodule.polynomial` of $`H` and $`b`
on $`\operatorname{MvPolynomial}(\iota, R)`, on which the group acts by
$`(g \cdot f)(v) = f(g^{-1} v)`. This file computes its restriction to a diagonalizable subgroup
that acts diagonally in the basis $`b`.

The construction commutes with restriction along a morphism of Hopf algebras $`\varphi : H \to K`
({forward}`TauCeti.Comodule.corestrict_polynomial`), because $`\varphi` commutes with the antipodes.
When $`K = R[G]` is the group algebra of a commutative group and $`b(i)` has weight
$`\operatorname{wt}(i)`, the coordinate function $`X(i)` has weight $`(wt i)^{-1}`, so the
polynomial functions carry the diagonal action of {name}`TauCeti.ComoduleAlgebra.mvPolynomialWeight`
with the inverse weights ({forward}`TauCeti.Comodule.polynomial_ofWeights`): the monomial $`X^s` is
a weight vector of weight $`\prod_i \left(\operatorname{wt}(i)^{-1}\right)^{s(i)}`. Together these
give the weights of the polynomial functions on a representation of any affine group restricted to a
diagonalizable subgroup, for instance of the symmetric powers of the dual of the standard
representation of a classical group restricted to its diagonal torus
({forward}`TauCeti.Comodule.corestrict_polynomial_eq_ofWeights`).

## Main results

* {forward}`TauCeti.Comodule.map_comp_polynomialCoact` and
  {forward}`TauCeti.Comodule.corestrict_polynomial`: forming polynomial functions commutes with
  restriction along a morphism of Hopf algebras.
* {forward}`TauCeti.Comodule.polynomialCoact_ofWeights` and
  {forward}`TauCeti.Comodule.polynomial_ofWeights`: the polynomial functions on a diagonal
  representation with weights $`\operatorname{wt}` are the diagonal action on the polynomial ring
  with weights $`wt^{-1}`.
* {forward}`TauCeti.Comodule.corestrict_polynomial_eq_ofWeights`: if the restriction of $`V` along
  $`\varphi : H \to R[G]` is diagonal in the basis $`b` with weights $`\operatorname{wt}`, the
  restriction of the polynomial functions is diagonal in the monomial basis, with the monomial
  weights of $`wt^{-1}`.

## References

* J. C. Jantzen, _Representations of Algebraic Groups_, 2nd ed. (2003), Part I, §§2.7 and 2.11.
-/

public section

open Module
open scoped TensorProduct

namespace TauCeti.Comodule

variable {R H K V ι : Type*} [CommSemiring R] [CommSemiring H] [HopfAlgebra R H]
  [CommSemiring K] [HopfAlgebra R K] [AddCommMonoid V] [Module R V] [Fintype ι]

/-! ### Restriction along a morphism of Hopf algebras -/

section Corestrict

variable [Comodule R H V]

/-- *The coaction on polynomial functions commutes with restriction.* For a morphism of commutative
Hopf algebras $`\varphi : H \to K`, applying {lean}`φ` to the coaction of {lean}`H` on the
polynomial functions on {lean}`V` gives the coaction of {lean}`K` on the polynomial functions on the
restricted comodule. -/
theorem map_comp_polynomialCoact (φ : H →ₐc[R] K) (b : Basis ι R V) :
    letI : Comodule R K V := Corestrict φ.toCoalgHom
    (Algebra.TensorProduct.map (AlgHom.id R (MvPolynomial ι R)) (φ : H →ₐ[R] K)).comp
        (polynomialCoact H b) = polynomialCoact K b := by
  let _ : Comodule R K V := Corestrict φ.toCoalgHom
  refine MvPolynomial.algHom_ext fun i ↦ ?_
  rw [AlgHom.comp_apply, polynomialCoact_X, polynomialCoact_X, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, CoalgHom.matrixCoefficient_corestrict]
  exact congrArg (MvPolynomial.X j ⊗ₜ[R] ·) (BialgHomClass.map_antipode φ _)

variable [DecidableEq ι]

/-- *Polynomial functions commute with restriction.* Restricting the comodule of polynomial
functions on {lean}`V` along a morphism of commutative Hopf algebras $`\varphi : H \to K` gives the
comodule of polynomial functions on the restriction of {lean}`V`. -/
theorem corestrict_polynomial (φ : H →ₐc[R] K) (b : Basis ι R V) :
    letI : Comodule R K V := Corestrict φ.toCoalgHom
    letI := polynomial H b
    Corestrict (M := MvPolynomial ι R) φ.toCoalgHom = polynomial K b := by
  let _ : Comodule R K V := Corestrict φ.toCoalgHom
  let _ := polynomial H b
  refine Comodule.ext (LinearMap.ext fun f ↦ ?_)
  rw [corestrict_coact_apply, polynomial_coact_apply, polynomial_coact_apply,
    ← map_comp_polynomialCoact φ b, AlgHom.comp_apply]
  -- `φ` has the same underlying linear map as a coalgebra and as an algebra morphism.
  have hφ : φ.toCoalgHom.toLinearMap = (φ : H →ₐ[R] K).toLinearMap := by
    rw [CoalgHom.toLinearMap_eq_ofClass, BialgHom.toCoalgHom_toLinearMap,
      AlgHom.toLinearMap_eq_coe, BialgHom.toAlgHom_toLinearMap]
  -- On underlying linear maps, `Algebra.TensorProduct.map` is the tensor product of linear maps.
  rw [hφ, ← AlgHom.toLinearMap_apply (Algebra.TensorProduct.map _ _),
    Algebra.TensorProduct.toLinearMap_map, TensorProduct.AlgebraTensorModule.map_eq,
    AlgHom.toLinearMap_id]

end Corestrict

/-! ### Diagonal representations -/

section Weights

variable {G : Type*} [CommGroup G]

open ComoduleAlgebra

/-- On a diagonal representation with weights {lean}`wt` in the basis {lean}`b`, the coaction on
polynomial functions sends the coordinate function $`X(i)` to $`X i \otimes [(wt i)^{-1}]`: it is
the diagonal coaction on the polynomial ring with the inverse weights. -/
theorem polynomialCoact_ofWeights (b : Basis ι R V) (wt : ι → G) :
    letI : Comodule R (MonoidAlgebra R G) V := ofWeights b wt
    polynomialCoact (MonoidAlgebra R G) b = mvPolynomialWeightCoact fun i ↦ (wt i)⁻¹ := by
  classical
  let _ : Comodule R (MonoidAlgebra R G) V := ofWeights b wt
  refine MvPolynomial.algHom_ext fun i ↦ ?_
  rw [polynomialCoact_X, mvPolynomialWeightCoact_X, Finset.sum_eq_single i]
  · rw [← coefficientMatrix_apply, coefficientMatrix_ofWeights, Matrix.diagonal_apply_eq,
      MonoidAlgebra.antipode_single, HopfAlgebra.antipode_one]
  · intro j _ hji
    rw [← coefficientMatrix_apply, coefficientMatrix_ofWeights,
      Matrix.diagonal_apply_ne _ hji.symm, map_zero, TensorProduct.tmul_zero]
  · exact fun h ↦ (h (Finset.mem_univ i)).elim

variable [DecidableEq ι]

/-- *Polynomial functions on a diagonal representation.* If {lean}`V` is diagonal in the basis
{lean}`b` with weights {lean}`wt`, the comodule of polynomial functions on {lean}`V` is diagonal in
the monomial basis, and the monomial $`X^s` has weight
$`\prod_i \left(\operatorname{wt}(i)^{-1}\right)^{s(i)}`. -/
theorem polynomial_ofWeights (b : Basis ι R V) (wt : ι → G) :
    letI : Comodule R (MonoidAlgebra R G) V := ofWeights b wt
    polynomial (MonoidAlgebra R G) b =
      ofWeights (MvPolynomial.basisMonomials ι R) (monomialWeight fun i ↦ (wt i)⁻¹) := by
  let _ : Comodule R (MonoidAlgebra R G) V := ofWeights b wt
  refine Comodule.ext ?_
  rw [polynomial_coact, polynomialCoact_ofWeights, ofWeights_basisMonomials_coact]

/-- *Weights of polynomial functions on a restricted representation.* Let $`\varphi : H \to R[G]` be
a morphism of commutative Hopf algebras such that the restriction of {lean}`V` along {lean}`φ` is
diagonal in the basis {lean}`b`, with weights {lean}`wt`. Then the restriction along {lean}`φ` of
the polynomial functions on {lean}`V` is diagonal in the monomial basis, and the monomial $`X^s` has
weight $`\prod_i \left(\operatorname{wt}(i)^{-1}\right)^{s(i)}`. -/
theorem corestrict_polynomial_eq_ofWeights [Comodule R H V] (φ : H →ₐc[R] MonoidAlgebra R G)
    (b : Basis ι R V) (wt : ι → G) (h : Corestrict φ.toCoalgHom = ofWeights b wt) :
    letI := polynomial H b
    Corestrict (M := MvPolynomial ι R) φ.toCoalgHom =
      ofWeights (MvPolynomial.basisMonomials ι R) (monomialWeight fun i ↦ (wt i)⁻¹) := by
  rw [corestrict_polynomial, h, polynomial_ofWeights]

end Weights

end TauCeti.Comodule
