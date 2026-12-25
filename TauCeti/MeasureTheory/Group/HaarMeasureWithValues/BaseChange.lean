/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.HaarMeasureWithValues.CoefficientChange
public import TauCeti.Topology.LocallyConstant.CompactSupport.ScalarRight
import scripts.DocRoles

set_option doc.verso true

/-!
# Base change for Hecke algebras

Let $`B` be a commutative $`A`-algebra and $`\mu` an $`A`-valued Haar measure on a Hausdorff
topological group $`G`, with $`B`-valued image
$`\mu_B = \operatorname{map}(\operatorname{algebraMap}_{A, B})(\mu)`. Base change of test functions,
$`B \otimes_{A} C_c^{\infty}(G, A) \cong C_c^{\infty}(G, B)`
({name}`LocallyConstant.compactlySupported.scalarRight`), identifies

$`B \otimes_{A} H(G, A) \cong H(G, B)`,
$`b \otimes f \mapsto b \cdot (\operatorname{algebraMap}_{A, B} \circ f)`

as $`B`-modules ({forward}`TauCeti.HeckeAlgebra.baseChangeLinearEquiv`), and the map is
multiplicative for the tensor product of non-unital algebras on the left and convolution against
$`\mu_B` on the right ({forward}`TauCeti.HeckeAlgebra.baseChangeLinearEquiv_mul`), since change of
coefficients commutes with convolution ({name}`TauCeti.HaarMeasureWithValues.convolution_map_map`).
Together these give the ring isomorphism {forward}`TauCeti.HeckeAlgebra.baseChangeRingEquiv`.

## Main definitions and results

* {forward}`TauCeti.HeckeAlgebra.baseChangeLinearEquiv`: $`B \otimes_{A} H(G, A) \simeq H(G, B)` as
  $`B`-linear equivalence.
* {forward}`TauCeti.HeckeAlgebra.baseChangeLinearEquiv_tmul`: it sends $`b \otimes f` to
  $`b \cdot \operatorname{mapCoeff}(f)`.
* {forward}`TauCeti.HeckeAlgebra.baseChangeLinearEquiv_symm_mapCoeff`: its inverse sends
  $`\operatorname{mapCoeff}(f)` to $`1 \otimes f`.
* {forward}`TauCeti.HeckeAlgebra.baseChangeLinearEquiv_mul`: it is multiplicative.
* {forward}`TauCeti.HeckeAlgebra.baseChangeRingEquiv`: $`B \otimes_{A} H(G, A) \simeq_{+*} H(G, B)`.

## References

* J. Bernstein, _Representations of p-adic groups_, Harvard lectures 1992, written by
  K. Rumelhart, Chapter I, §2.1, pp. 11–12.
-/

public section

open LocallyConstant TensorProduct

namespace TauCeti.HeckeAlgebra

variable {A B G : Type*} [CommSemiring A] [CommSemiring B] [Algebra A B] [TopologicalSpace G]
  [Group G] [IsTopologicalGroup G] [T2Space G] (μ : HaarMeasureWithValues A G)

/-- *Base change for Hecke algebras*: $`B \otimes_{A} H(G, A) \simeq H(G, B)` as {lean}`B`-modules,
sending $`b \otimes f` to $`b \cdot (\operatorname{algebraMap}_{A, B} \circ f)`, where $`H(G, B)` is
the Hecke algebra of the {lean}`B`-valued Haar measure {lean}`μ.map (algebraMap A B : A →+ B)`. -/
noncomputable def baseChangeLinearEquiv :
    B ⊗[A] HeckeAlgebra μ ≃ₗ[B] HeckeAlgebra (μ.map (algebraMap A B : A →+ B)) :=
  AlgebraTensorModule.congr (LinearEquiv.refl B B) (linearEquiv μ) ≪≫ₗ
    compactlySupported.scalarRight A B B G ≪≫ₗ (linearEquiv _).symm

/-- {name}`baseChangeLinearEquiv` sends $`b \otimes f` to $`b \cdot \operatorname{mapCoeff}(f)`. -/
@[simp]
theorem baseChangeLinearEquiv_tmul (b : B) (f : HeckeAlgebra μ) :
    baseChangeLinearEquiv μ (b ⊗ₜ f) = b • mapCoeff (algebraMap A B) μ f := by
  ext x
  simp [baseChangeLinearEquiv, Algebra.smul_def, mul_comm]

/-- The inverse of {name}`baseChangeLinearEquiv` sends $`\operatorname{mapCoeff}(f)` to
$`1 \otimes f`. -/
@[simp]
theorem baseChangeLinearEquiv_symm_mapCoeff (f : HeckeAlgebra μ) :
    (baseChangeLinearEquiv μ).symm (mapCoeff (algebraMap A B) μ f) = (1 : B) ⊗ₜ f := by
  rw [LinearEquiv.symm_apply_eq, baseChangeLinearEquiv_tmul, one_smul]

/-- *Base change for Hecke algebras is multiplicative*: on $`B \otimes_{A} H(G, A)` with the product
of the tensor product of non-unital algebras, and on $`H(G, B)` with convolution. -/
theorem baseChangeLinearEquiv_mul (x y : B ⊗[A] HeckeAlgebra μ) :
    baseChangeLinearEquiv μ (x * y) = baseChangeLinearEquiv μ x * baseChangeLinearEquiv μ y := by
  induction x using TensorProduct.inductionOn with
  | tmul b f =>
    induction y using TensorProduct.inductionOn with
    | tmul b' f' => simp [map_mul, smul_mul_smul_comm]
    | add y₁ y₂ h₁ h₂ => simp [mul_add, h₁, h₂]
  | add x₁ x₂ h₁ h₂ => simp [add_mul, h₁, h₂]

/-- *Base change for Hecke algebras*, as a ring isomorphism
$`B \otimes_{A} H(G, A) \simeq_{+*} H(G, B)`. -/
noncomputable def baseChangeRingEquiv :
    B ⊗[A] HeckeAlgebra μ ≃+* HeckeAlgebra (μ.map (algebraMap A B : A →+ B)) where
  __ := baseChangeLinearEquiv μ
  map_mul' := baseChangeLinearEquiv_mul μ

@[simp]
theorem baseChangeRingEquiv_apply (x : B ⊗[A] HeckeAlgebra μ) :
    baseChangeRingEquiv μ x = baseChangeLinearEquiv μ x :=
  (rfl)

/-- The inverse of {name}`baseChangeRingEquiv` is the inverse of {name}`baseChangeLinearEquiv`. -/
@[simp]
theorem baseChangeRingEquiv_symm_apply (x : HeckeAlgebra (μ.map (algebraMap A B : A →+ B))) :
    (baseChangeRingEquiv μ).symm x = (baseChangeLinearEquiv μ).symm x :=
  (rfl)

end TauCeti.HeckeAlgebra
