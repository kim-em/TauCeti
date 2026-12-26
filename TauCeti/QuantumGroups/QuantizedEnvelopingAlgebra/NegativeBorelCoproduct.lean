/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.HalfAlgebra.InverseBraiding
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.BorelCoproduct
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Generator

import TauCeti.Algebra.Group.AddChar.Nat
import scripts.DocRoles

set_option doc.verso true

/-!
# The negative Borel coproduct from the braided coproduct of $`f`

The coproduct of the quantized enveloping algebra restricted to the negative half is recovered from
the braided coproduct $`r_-` of Lusztig's half at $`q^{-1}`, for $`q \ne 0`:
$`\Delta(F(y)) = \Sigma F(y_1) \otimes K_{-\kappa(|y_1|)} F(y_2)` where
$`r_-(y) = \Sigma y_1 \otimes y_2` and $`\kappa(\alpha_i) = d_ih_i`, so that
$`\Delta(F_i) = F_i \otimes K_i^{-1} + 1 \otimes F_i`. Here $`F` is the negative half $`f \to U`,
$`\theta_i \mapsto F_i`, read on the half $`f'` for the braiding at $`q^{-1}` through the canonical
isomorphism $`f \simeq f'` of {name}`TauCeti.halfEquivInv`: the two halves have the same radical.

The right-hand side is the algebra map
{forward (full := TauCeti.QuantizedEnvelopingAlgebra.negativeBorelComul)}`negativeBorelComul` out of
the braided tensor square of $`f'`, given by
$`a \otimes b \mapsto (F(a) \otimes K_{-\kappa(|a|)})(1 \otimes F(b))`. Its left factor
{forward (full := TauCeti.QuantizedEnvelopingAlgebra.negativeTwist)}`negativeTwist` is the positive
twist $`\theta_i \mapsto K_i \otimes E_i` followed by the swap and the Chevalley involution. The
factors commute up to the braiding at $`q^{-1}` because conjugation by $`K_{-\kappa(\mu)}` scales an
element of $`U^-` of degree $`-\nu` by $`q^{-\langle\nu, \kappa(\mu)\rangle}`, the inverse of the
value of the Cartan bicharacter at $`(\mu, \nu)`.

## References

* G. Lusztig, _Introduction to Quantum Groups_, Progress in Mathematics 110, Birkhäuser,
  1993, §3.1.
* K. McGerty, _Hall algebras and quantum Frobenius_, Duke Math. J. 154 (2010), §2.
-/

public section

open scoped TensorProduct

noncomputable section

namespace TauCeti

namespace QuantizedEnvelopingAlgebra

open BraidedTensorProduct

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  (D : CartanDatum ι X Y) (q : K)

local notation "χ" => cartanBraiding D q
local notation "hχ" => cartanBraiding_symm D q
local notation "ℋ" => halfGradedPiece χ hχ
local notation "U" => QuantizedEnvelopingAlgebra D q

/-- The algebra map $`f \to U \otimes U`, $`\theta_i \mapsto F_i \otimes K_i^{-1}`: the twist
$`\theta_i \mapsto K_i \otimes E_i` of the positive half followed by the swap of the factors and the
Chevalley involution in each. On degree $`\nu` it is $`a \mapsto F(a) \otimes K_{-\kappa(\nu)}`. -/
def negativeTwist : Half χ hχ →ₐ[K] U ⊗[K] U :=
  ((Algebra.TensorProduct.map (chevalleyInvolution D q).toAlgHom
    (chevalleyInvolution D q).toAlgHom).comp (Algebra.TensorProduct.comm K U U).toAlgHom).comp
    (positiveTwist D q)

/-- The twist sends $`\theta_i` to $`F_i \otimes K_i^{-1}`. -/
@[simp]
theorem negativeTwist_generator (i : ι) :
    negativeTwist D q (halfGenerator χ hχ i) = f D q i ⊗ₜ[K] simpleKInv D q i := by
  simp [negativeTwist, simpleK_def, simpleKInv_def]

/-- On the piece of degree {lean}`ν`, the twist is $`a \mapsto F(a) \otimes K_{-\kappa(\nu)}`. -/
theorem negativeTwist_apply_of_mem {ν : ι →₀ ℕ} {a : Half χ hχ} (ha : a ∈ ℋ ν) :
    negativeTwist D q a = negativeHalf D q a ⊗ₜ[K] k D q (-D.degreeTorus ν) := by
  simp [negativeTwist, positiveTwist_apply_of_mem D q ha]

variable {q} (hq : q ≠ 0)

local notation "χ'" => cartanBraiding D q⁻¹
local notation "hχ'" => cartanBraiding_symm D q⁻¹
local notation "ℋ'" => halfGradedPiece χ' hχ'
local notation "ε" => halfEquivInv (cartanBraiding_symm D q) (cartanBraiding_symm D q⁻¹)
  (cartanBraiding_inv_mul_cancel D hq)

variable (ψ' : AddChar (ι →₀ ℕ) (AddChar (ι →₀ ℕ) K))
variable (hψ' : ∀ i j, ψ' (Finsupp.single i 1) (Finsupp.single j 1) = cartanBraiding D q⁻¹ i j)

include hψ' in
private theorem negativeTwist_commute ⦃μ ν : ι →₀ ℕ⦄ {a : Half χ' hχ'} (ha : a ∈ ℋ' μ)
    {b : Half χ' hχ'} (hb : b ∈ ℋ' ν) :
    ((1 : U) ⊗ₜ[K] negativeHalf D q ((ε).symm b)) * negativeTwist D q ((ε).symm a) =
      ψ' ν μ •
        (negativeTwist D q ((ε).symm a) * ((1 : U) ⊗ₜ[K] negativeHalf D q ((ε).symm b))) := by
  let ψ := AddChar.finsuppBichar (cartanBraiding D q)
  have hψ := AddChar.finsuppBichar_single_single (cartanBraiding D q)
  have hs : ψ' ν μ = (ψ μ ν)⁻¹ := eq_inv_of_mul_eq_one_right <|
    AddChar.apply_swap_mul_apply_eq_one_of_mul_eq_one (cartanBraiding_symm D q)
      (cartanBraiding_inv_mul_cancel D hq) hψ hψ' ν μ
  have hb' := negativeHalf_mem_gradedPiece (D := D) (q := q)
    (halfEquivInv_symm_mem_halfGradedPiece _ _ (cartanBraiding_inv_mul_cancel D hq) hb)
  rw [negativeTwist_apply_of_mem D q (halfEquivInv_symm_mem_halfGradedPiece _ _ _ ha), hs,
    bicharacter_eq_zpow_pairing D q hq ψ hψ]
  simp [Algebra.TensorProduct.tmul_mul_tmul, mul_k_of_mem_gradedPiece _ hb',
    TensorProduct.tmul_smul, zpow_neg]

include hψ' in
/-- *The negative Borel coproduct on the braided tensor square of the half at $`q^{-1}`.* The
algebra map $`a \otimes b \mapsto (F(a) \otimes K_{-\kappa(|a|)})(1 \otimes F(b))`. -/
def negativeBorelComul : BraidedTensorProduct K ℋ' ℋ' ψ' →ₐ[K] U ⊗[K] U :=
  BraidedTensorProduct.lift ℋ' ℋ' ψ' ((negativeTwist D q).comp (ε).symm.toAlgHom)
    (Algebra.TensorProduct.includeRight.comp ((negativeHalf D q).comp (ε).symm.toAlgHom))
    fun _ _ _ ha _ hb => by simpa using negativeTwist_commute D hq ψ' hψ' ha hb

/-- On a pure tensor with homogeneous left factor, the Borel coproduct is
$`a \otimes b \mapsto F(a) \otimes K_{-\kappa(|a|)} F(b)`. -/
theorem negativeBorelComul_tmul_of_mem {μ : ι →₀ ℕ} {a : Half χ' hχ'} (ha : a ∈ ℋ' μ)
    (b : Half χ' hχ') :
    negativeBorelComul D hq ψ' hψ' (tmul ℋ' ℋ' ψ' a b) =
      negativeHalf D q ((ε).symm a) ⊗ₜ[K]
        (k D q (-D.degreeTorus μ) * negativeHalf D q ((ε).symm b)) := by
  simp [negativeBorelComul, lift_tmul,
    negativeTwist_apply_of_mem D q (halfEquivInv_symm_mem_halfGradedPiece _ _ _ ha)]

/-- *The coproduct on $`U^-` is reconstructed from the braided coproduct of the half at $`q^{-1}`.*
$`\Delta(F(y)) = \Sigma F(y_1) \otimes K_{-\kappa(|y_1|)} F(y_2)` where
$`r_-(y) = \Sigma y_1 \otimes y_2`. -/
theorem comulAlgHom_negativeHalf (y : Half χ hχ) :
    comulAlgHom D q (negativeHalf D q y) =
      negativeBorelComul D hq ψ' hψ' (halfComul χ' hχ' ψ' hψ' (ε y)) := by
  have h : (comulAlgHom D q).comp (negativeHalf D q) =
      ((negativeBorelComul D hq ψ' hψ').comp
        (GradedAlgHom.toAlgHom (halfComul χ' hχ' ψ' hψ'))).comp (ε).toAlgHom := by
    ext i
    simp [negativeBorelComul_tmul_of_mem D hq ψ' hψ'
      (halfGenerator_mem_halfGradedPiece _ _ i), negativeBorelComul_tmul_of_mem D hq ψ' hψ'
      (SetLike.one_mem_graded ℋ'), simpleKInv_def]
  exact DFunLike.congr_fun h y

end QuantizedEnvelopingAlgebra

end TauCeti
