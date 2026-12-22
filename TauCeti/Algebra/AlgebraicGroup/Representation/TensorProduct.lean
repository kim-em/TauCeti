/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.Differential
public import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.TensorProduct
import TauCeti.Algebra.Coalgebra.Comodule.TensorProduct.Contraction
import scripts.DocRoles

set_option doc.verso true

/-!
# Points and tangent vectors acting on a tensor product of comodules

The tensor product $`M \otimes N` of two comodules over a bialgebra $`H` carries the diagonal
coaction $`m \otimes n \mapsto m_0 \otimes n_0 \otimes m_1 n_1` ({name}`TauCeti.Comodule.tensor`).
This file computes the two actions that a comodule representation induces on it:

* a base-valued point $`g` of $`H` acts *diagonally*,
  $`g \cdot (m \otimes n) = g \cdot m \otimes g \cdot n`, because $`g` is multiplicative;
* a tangent vector $`d` at the identity acts by the *Leibniz rule*,
  $`d \cdot (m \otimes n) = d \cdot m \otimes n + m \otimes d \cdot n`, because $`d` is a derivation
  into the counit coefficients.

The first is the statement that the comodule tensor product integrates the tensor product of
group representations; the second, that differentiating a representation turns tensor products
of representations of the group into tensor products of representations of its Lie algebra.

## Main results

* {forward}`TauCeti.Comodule.basePointsRepresentation_tensor_tmul`: a base-valued point acts
  diagonally on the tensor product comodule.
* {forward}`TauCeti.Comodule.differential_tensor_tmul`: a tangent vector acts on the tensor product
  comodule by the Leibniz rule.

## References

* J. C. Jantzen, _Representations of Algebraic Groups_, I.2.7 and I.7.11.
* J. S. Milne, _Algebraic Groups_ (2017), §§4.5 and 10.
-/

public section

open TensorProduct WithConv

namespace TauCeti.Comodule

attribute [local instance] tensor

section Points

variable {R H V W : Type*} [CommSemiring R] [Semiring H] [HopfAlgebra R H]
variable [AddCommMonoid V] [Module R V] [Comodule R H V]
variable [AddCommMonoid W] [Module R W] [Comodule R H W]

/-- *A point acts diagonally on a tensor product of comodules*: a base-valued point {lean}`g` of the
Hopf algebra {lean}`H` acts on the diagonal tensor product comodule $`V \otimes W` by
$`g \cdot (v \otimes w) = g \cdot v \otimes g \cdot w`. -/
theorem basePointsRepresentation_tensor_tmul (g : WithConv (H →ₐ[R] R)) (v : V) (w : W) :
    basePointsRepresentation (H := H) (V ⊗[R] W) g (v ⊗ₜ w) =
      basePointsRepresentation (H := H) V g v ⊗ₜ basePointsRepresentation (H := H) W g w := by
  have h := endOfPoint_tensor_tmul g.ofConv 1 1 v w
  simp only [endOfPoint_tmul, one_smul, endOfPoint_one_tmul_eq_one_tmul_basePointsRepresentation,
    TensorProduct.AlgebraTensorModule.distribBaseChange_symm_tmul, mul_one] at h
  simpa using congrArg (TensorProduct.lid R (V ⊗[R] W)) h.symm

end Points

section Tangent

variable {R H V W : Type*} [CommRing R] [CommRing H] [Bialgebra R H]
variable [AddCommGroup V] [Module R V] [Comodule R H V]
variable [AddCommGroup W] [Module R W] [Comodule R H W]

/-- *The Leibniz rule for a tensor product of comodules*: a tangent vector {lean}`d` at the identity
acts on the diagonal tensor product comodule $`V \otimes W` by
$`d \cdot (v \otimes w) = d \cdot v \otimes w + v \otimes d \cdot w`. -/
theorem differential_tensor_tmul (d : Derivation R H (Bialgebra.CounitAlgebra R H R)) (v : V)
    (w : W) :
    differential (R := R) (H := H) (M := V ⊗[R] W) d (v ⊗ₜ w) =
      differential (R := R) (H := H) d v ⊗ₜ w + v ⊗ₜ differential (R := R) (H := H) d w := by
  rw [differential_apply, differential_apply, differential_apply, tensor_coact, tensorCoact_tmul,
    tensorComponent_tensorCombine (Bialgebra.CounitAlgebra.algEquivSelf_comp_apply_mul d)]
  simp only [← coactComponent_apply, coactComponent_counit, LinearMap.id_apply]

/-- The Leibniz rule for a tensor product of comodules, as an identity of linear maps:
a tangent vector acts on $`V \otimes W` by $`d \otimes 1 + 1 \otimes d`. -/
theorem differential_tensor (d : Derivation R H (Bialgebra.CounitAlgebra R H R)) :
    differential (R := R) (H := H) (M := V ⊗[R] W) d =
      (differential (R := R) (H := H) (M := V) d).rTensor W +
        (differential (R := R) (H := H) (M := W) d).lTensor V :=
  TensorProduct.ext' fun v w ↦ by
    rw [differential_tensor_tmul, LinearMap.add_apply, LinearMap.rTensor_tmul,
      LinearMap.lTensor_tmul]

end Tangent

end TauCeti.Comodule
