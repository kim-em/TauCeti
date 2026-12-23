/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.MinTensor.Functional
public import TauCeti.Analysis.CStarAlgebra.PositiveLinearFunctional.Gram
public import TauCeti.Analysis.CStarAlgebra.State.Space
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.TensorProduct.Finiteness

set_option doc.verso true

/-!
# Product states on the minimal tensor product

The Gram matrix $`[\varphi(a_i^\star a_j)]` of a positive functional is positive semidefinite
({name}`TauCeti.posSemidef_map_star_mul`). For $`z = \sum a_i \otimes b_i` in the algebraic
tensor product, $`(\varphi \otimes \psi)(z^\star z) = \sum_{i,j} \varphi(a_i^\star a_j)\,
\psi(b_i^\star b_j)` is the sum of the entries of the Hadamard product of two such Gram matrices,
which is positive semidefinite by the Schur product theorem, so it is nonnegative. By density and
continuity the tensor product $`\varphi \otimes \psi` of completely positive functionals is
positive on $`A \otimes_{\min} B` ({forward}`TauCeti.MinTensorProduct.tensorFunctionalCP_nonneg`,
bundled as {forward}`TauCeti.MinTensorProduct.tensorPositiveFunctional`). With
{name}`TauCeti.MinTensorProduct.norm_tensorFunctionalCP` this shows that the tensor product of two
states is a state ({forward}`TauCeti.MinTensorProduct.tensorFunctionalCP_mem_stateSpace`).

## References

* B. Blackadar, _Operator Algebras: Theory of C⋆-Algebras and von Neumann Algebras_, II.9.7.
* M. Takesaki, _Theory of Operator Algebras I_, Chapter IV, §4.
-/

public section

noncomputable section

open scoped CStarAlgebra ComplexOrder Matrix TensorProduct

namespace TauCeti.MinTensorProduct

open CStarTensorProduct

variable {A B : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] [PartialOrder A]
  [StarOrderedRing A] [PartialOrder B] [StarOrderedRing B]

/-- $`(\varphi \otimes \psi)(z^\star z) \ge 0` for {lean}`z` in the algebraic tensor product
$`A \otimes_{\mathbb{C}} B`, viewed in $`A \otimes\min B`. -/
private theorem tensorFunctionalCP_of_star_mul_self_nonneg (φ : A →CP ℂ) (ψ : B →CP ℂ)
    (z : A ⊗[ℂ] B) :
    0 ≤ tensorFunctionalCP φ ψ (of (minCStarTensorNorm A B) (star z * z)) := by
  classical
  obtain ⟨S, rfl⟩ := TensorProduct.exists_finset z
  have hP := posSemidef_map_star_mul φ fun p : S ↦ p.val.1
  have hQ := posSemidef_map_star_mul ψ fun p : S ↦ p.val.2
  have h := (hP.hadamard hQ).dotProduct_mulVec_nonneg fun _ ↦ 1
  convert h using 1
  rw [← Finset.sum_coe_sort S]
  simp only [star_sum, Finset.sum_mul, Finset.mul_sum, TensorProduct.star_tmul,
    Algebra.TensorProduct.tmul_mul_tmul, map_sum, tensorFunctionalCP_of_tmul, dotProduct,
    Matrix.mulVec, Matrix.hadamard_apply, Matrix.of_apply, Pi.star_apply, star_one, one_mul,
    mul_one]
  exact Finset.sum_comm

/-- *The tensor product of completely positive functionals is positive* on $`A \otimes\min B`. -/
theorem tensorFunctionalCP_nonneg [PartialOrder (MinTensorProduct A B)]
    [StarOrderedRing (MinTensorProduct A B)] (φ : A →CP ℂ) (ψ : B →CP ℂ)
    {x : MinTensorProduct A B} (hx : 0 ≤ x) : 0 ≤ tensorFunctionalCP φ ψ x := by
  obtain ⟨w, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hx
  clear hx
  induction w using CStarTensorProduct.induction_on with
  | hp =>
    have hc : Continuous fun w : MinTensorProduct A B ↦ star w * w :=
      continuous_star.mul continuous_id
    exact isClosed_le continuous_const ((tensorFunctionalCP φ ψ).continuous.comp hc)
  | ih z => simpa [← map_star, ← map_mul] using tensorFunctionalCP_of_star_mul_self_nonneg φ ψ z

variable [PartialOrder (MinTensorProduct A B)] [StarOrderedRing (MinTensorProduct A B)]

/-- The tensor product $`\varphi \otimes \psi` of completely positive functionals, as a positive
continuous functional on $`A \otimes\min B`. -/
def tensorPositiveFunctional (φ : A →CP ℂ) (ψ : B →CP ℂ) : MinTensorProduct A B →P[ℂ] ℂ :=
  .mk₀ (tensorFunctionalCP φ ψ) fun _ ↦ tensorFunctionalCP_nonneg φ ψ

@[simp]
theorem tensorPositiveFunctional_apply (φ : A →CP ℂ) (ψ : B →CP ℂ) (x : MinTensorProduct A B) :
    tensorPositiveFunctional φ ψ x = tensorFunctionalCP φ ψ x :=
  (rfl)

@[simp]
theorem toContinuousLinearMap_tensorPositiveFunctional (φ : A →CP ℂ) (ψ : B →CP ℂ) :
    (tensorPositiveFunctional φ ψ).toContinuousLinearMap = tensorFunctionalCP φ ψ :=
  PositiveContinuousLinearMap.toContinuousLinearMap_mk₀ _ _

/-- *Product states*: the tensor product of two states is a state of $`A \otimes\min B`. -/
theorem tensorFunctionalCP_mem_stateSpace (φ : A →CP ℂ) (ψ : B →CP ℂ)
    (hφ : ‖φ.toContinuousLinearMap‖ = 1) (hψ : ‖ψ.toContinuousLinearMap‖ = 1) :
    StrongDual.toWeakDual (tensorFunctionalCP φ ψ) ∈ stateSpace (MinTensorProduct A B) :=
  (tensorPositiveFunctional φ ψ).toWeakDual_mem_stateSpace_iff.2 <| by
    rw [toContinuousLinearMap_tensorPositiveFunctional, norm_tensorFunctionalCP, hφ, hψ, mul_one]

end TauCeti.MinTensorProduct
