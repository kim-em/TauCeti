/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.MinTensor.CompletelyPositive
public import TauCeti.Analysis.CStarAlgebra.MinTensor.Scalar
import scripts.DocRoles

set_option doc.verso true

/-!
# Tensor products of completely positive functionals

A functional $`\Phi` on $`A \otimes_{\min} B` with $`\Phi(a \otimes b) = f(a) g(b)` for bounded
functionals $`f` and $`g` has norm at least $`\|f\| \|g\|`
({forward}`TauCeti.MinTensorProduct.norm_mul_norm_le_of_tmul`), since the minimal norm is a cross
norm.

For completely positive functionals $`\varphi : A \to \mathbb{C}` and $`\psi : B \to \mathbb{C}`
(for instance positive functionals, via PositiveLinearMap.toCompletelyPositiveMapOfCommCodomain
in {module -checked}`TauCeti.Analysis.CStarAlgebra.CompletelyPositiveMap.Commutative`) the
functional
$`\varphi \otimes \psi = \operatorname{lidCLM} \circ \operatorname{mapCP}(\varphi, \psi)` on
$`A \otimes_{\min} B` ({forward}`TauCeti.MinTensorProduct.tensorFunctionalCP`, built from
{name}`TauCeti.MinTensorProduct.mapCP` and {name}`TauCeti.MinTensorProduct.lidCLM`) satisfies
$`(\varphi \otimes \psi)(a \otimes b) = \varphi(a) \psi(b)` and
$`\|\varphi \otimes \psi\| = \|\varphi\| \|\psi\|`
({forward}`TauCeti.MinTensorProduct.norm_tensorFunctionalCP`): the upper bound is
{name}`TauCeti.MinTensorProduct.norm_mapCP_le` and the lower bound is
{forward}`TauCeti.MinTensorProduct.norm_mul_norm_le_of_tmul`. In particular the product of two
states has norm $`1`.

## Main declarations

* {forward}`TauCeti.MinTensorProduct.tensorFunctionalCP`: the tensor product of completely
  positive functionals.

## Main statements

* {forward}`TauCeti.MinTensorProduct.norm_mul_norm_le_of_tmul`: $`\|f\| \|g\| \le \|\Phi\|`
  when $`\Phi` restricts to $`a \otimes b \mapsto f(a) g(b)`.
* {forward}`TauCeti.MinTensorProduct.norm_tensorFunctionalCP`:
  $`\|\varphi \otimes \psi\| = \|\varphi\| \|\psi\|`.
* {forward}`TauCeti.MinTensorProduct.tensorFunctionalCP_comp_mapCP`:
  $`(\varphi \otimes \psi) \circ (f \otimes g) = (\varphi \circ f) \otimes (\psi \circ g)`.

## References

* B. Blackadar, _Operator Algebras: Theory of C\*-Algebras and von Neumann Algebras_,
  II.9.7.2–II.9.7.3.
-/

public section

noncomputable section

open TensorProduct
open scoped CStarAlgebra ComplexOrder

namespace TauCeti

namespace MinTensorProduct

open CStarTensorProduct

section Bound

variable {A B : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]

/-- A functional on $`A \otimes\min B` that is $`a \otimes b \mapsto f(a) g(b)` on elementary
tensors has norm at least $`\|f\| \|g\|`. -/
theorem norm_mul_norm_le_of_tmul (f : A →L[ℂ] ℂ) (g : B →L[ℂ] ℂ)
    (Φ : MinTensorProduct A B →L[ℂ] ℂ)
    (h : ∀ a b, Φ (of (minCStarTensorNorm A B) (a ⊗ₜ b)) = f a * g b) :
    ‖f‖ * ‖g‖ ≤ ‖Φ‖ := by
  have key (b : B) : ‖g b • f‖ ≤ ‖Φ‖ * ‖b‖ :=
    (g b • f).opNorm_le_bound (by positivity) fun a ↦ by
      have hab := Φ.le_opNorm (of (minCStarTensorNorm A B) (a ⊗ₜ b))
      rw [h, norm_of_tmul] at hab
      rw [smul_apply, smul_eq_mul, mul_comm (g b)]
      exact hab.trans_eq (by ring)
  have hg := ((‖f‖ : ℂ) • g).opNorm_le_bound (norm_nonneg Φ) fun b ↦ by
    rw [smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, norm_norm,
      mul_comm ‖f‖, ← norm_smul]
    exact key b
  rwa [norm_smul, Complex.norm_real, norm_norm] at hg

end Bound

section Functional

variable {A A' B B' : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra A']
  [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra B'] [PartialOrder A] [StarOrderedRing A]
  [PartialOrder A'] [StarOrderedRing A'] [PartialOrder B] [StarOrderedRing B] [PartialOrder B']
  [StarOrderedRing B']

/-- *The tensor product of completely positive functionals* $`\varphi : A \to \mathbb{C}` and
$`\psi : B \to \mathbb{C}` on the minimal tensor product, $`a \otimes b \mapsto \varphi(a) \psi(b)`
({forward}`TauCeti.MinTensorProduct.tensorFunctionalCP_of_tmul`), of norm $`\|\varphi\| \|\psi\|`
({forward}`TauCeti.MinTensorProduct.norm_tensorFunctionalCP`). -/
def tensorFunctionalCP (φ : A →CP ℂ) (ψ : B →CP ℂ) : MinTensorProduct A B →L[ℂ] ℂ :=
  (lidCLM ℂ).comp (mapCP φ ψ)

/-- $`(\varphi \otimes \psi)(a \otimes b) = \varphi(a) \cdot \psi(b)`. -/
@[simp]
theorem tensorFunctionalCP_of_tmul (φ : A →CP ℂ) (ψ : B →CP ℂ) (a : A) (b : B) :
    tensorFunctionalCP φ ψ (of (minCStarTensorNorm A B) (a ⊗ₜ b)) = φ a * ψ b := by
  simp [tensorFunctionalCP]

/-- $`(\varphi \otimes \psi) \circ (f \otimes g) = (\varphi \circ f) \otimes (\psi \circ g)`. -/
theorem tensorFunctionalCP_comp_mapCP (φ : A' →CP ℂ) (ψ : B' →CP ℂ) (f : A →CP A')
    (g : B →CP B') :
    tensorFunctionalCP φ ψ ∘L mapCP f g = tensorFunctionalCP (φ.comp f) (ψ.comp g) :=
  continuousLinearMap_ext fun a b ↦ by simp

/-- $`0 \otimes \psi = 0`. -/
@[simp]
theorem tensorFunctionalCP_zero_left (ψ : B →CP ℂ) :
    tensorFunctionalCP (0 : A →CP ℂ) ψ = 0 :=
  continuousLinearMap_ext fun a b ↦ by simp

/-- $`\varphi \otimes 0 = 0`. -/
@[simp]
theorem tensorFunctionalCP_zero_right (φ : A →CP ℂ) :
    tensorFunctionalCP φ (0 : B →CP ℂ) = 0 :=
  continuousLinearMap_ext fun a b ↦ by simp

/-- *$`\|\varphi \otimes \psi\| = \|\varphi\| \|\psi\|`* for completely positive functionals on the
minimal tensor product. -/
theorem norm_tensorFunctionalCP (φ : A →CP ℂ) (ψ : B →CP ℂ) :
    ‖tensorFunctionalCP φ ψ‖ = ‖φ.toContinuousLinearMap‖ * ‖ψ.toContinuousLinearMap‖ :=
  le_antisymm (((lidCLM ℂ).opNorm_comp_le _).trans <|
      (mul_le_of_le_one_left (norm_nonneg _) norm_lidCLM_le).trans (norm_mapCP_le φ ψ))
    (norm_mul_norm_le_of_tmul _ _ _ fun a b ↦ by simp)

end Functional

end MinTensorProduct

end TauCeti
