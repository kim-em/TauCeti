/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Basic
public import TauCeti.NumberTheory.NumberField.InfinitePlace.ArchimedeanWeight
public import TauCeti.RepresentationTheory.ClassicalGroups.SymmetricPower.Basic
public import TauCeti.RepresentationTheory.Tensor.Pi.Basic
import TauCeti.LinearAlgebra.PiTensorProduct.Basis.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Algebraic coefficient systems on subgroups of $`\operatorname{SL}_2(\mathcal{O}_F)`

Let $`F` be a number field and $`\Gamma` a subgroup of $`\operatorname{SL}_2(\mathcal{O}_F)`, for
instance a congruence subgroup. Every complex embedding $`\sigma`, a ring homomorphism from $`F` to
$`\mathbb{C}`, turns $`\Gamma` into a group of complex matrices of determinant one, by applying
$`\sigma` to the entries; this is the standard representation of $`\Gamma` on $`\mathbb{C}^2`
through $`\sigma`. For a tuple $`t` of natural numbers indexed by the complex embeddings of $`F`,
the algebraic coefficient system of weight $`t` is the representation of $`\Gamma` on
$`V_t = \bigotimes_\sigma \operatorname{Sym}^{t_\sigma}(\mathbb{C}^2)`, on which $`\Gamma` acts on
the factor at $`\sigma` through $`\sigma`.

When $`t` is the embedding tuple of an archimedean weight $`\kappa`, the two conjugate embeddings of
a complex place carry the same exponent $`n = \kappa_v / 2 - 1`, and their two factors form
$`\operatorname{Sym}^n(\mathbb{C}^2) \otimes \operatorname{conj} \operatorname{Sym}^n(\mathbb{C}^2)`.
For an imaginary quadratic field and the constant tuple $`n` this is the Bianchi coefficient system
$`E_n`. The group cohomology $`H^i(\Gamma, V_t)` is the cohomology of the arithmetic quotient with
these coefficients, whose growth in $`t` Fu's sharp bound controls.

## Main definitions

* {forward}`TauCeti.embeddingStdRep` σ Γ: the homomorphism
  $`\Gamma \to \operatorname{GL}_2(\mathbb{C})` applying $`\sigma` to the entries.
* {forward}`TauCeti.weightRep` Γ t: the representation of $`\Gamma` on
  $`\bigotimes_\sigma \operatorname{Sym}^{t_\sigma}(\mathbb{C}^2)`.

## Main results

* {forward}`TauCeti.det_embeddingStdRep`: the matrices of {forward}`TauCeti.embeddingStdRep` σ Γ
  have determinant one.
* {forward}`TauCeti.weightRep_ρ_apply_tprod`: $`\gamma` acts on a pure tensor
  $`\bigotimes_\sigma v_\sigma` by
  $`\bigotimes_\sigma \operatorname{Sym}^{t_\sigma}(\sigma(\gamma))\, v_\sigma`.
* {forward}`TauCeti.finrank_weightRep`: $`\dim V_t = \prod_{\sigma} (t_{\sigma} + 1)`.
* {forward}`TauCeti.weightRep_ρ_of_coe_eq_neg_one`: $`-1 \in \Gamma` acts on $`V_t` by
  $`(-1)^{\sum_\sigma t_\sigma}`.
* {forward}`TauCeti.weightRep_zero_ρ`: at $`t = 0` the action is trivial on a one-dimensional space.
* {forward}`TauCeti.finrank_weightRep_embeddingTuple_le`: the coefficient system of an archimedean
  weight $`\kappa` has dimension at most $`\Delta(\kappa)`.

## References

* W. Fu, _Sharp bounds for multiplicities of Bianchi modular forms_, Ann. of Math. (2) 200
  (2024), 123–152, §1 and §7.
* S. Marshall, _Bounds for the multiplicities of cohomological automorphic forms on
  $`\operatorname{GL}_2`_, Ann. of Math. (2) 175 (2012), 1629–1651, §2.
-/

public section

open Matrix NumberField
open scoped MatrixGroups TensorProduct

namespace TauCeti

variable {F : Type*} [Field F]

/-- The standard representation on $`\mathbb{C}^2` of a subgroup {lean}`Γ` of
$`\operatorname{SL}_2(\mathcal{O}_F)` through the complex embedding {lean}`σ : F →+* ℂ`: a matrix of
{lean}`Γ` acts by the matrix obtained by applying {lean}`σ` to its entries. -/
noncomputable def embeddingStdRep (σ : F →+* ℂ) (Γ : Subgroup SL(2, 𝓞 F)) : Γ →* GL (Fin 2) ℂ :=
  SpecialLinearGroup.toGL.comp
    ((SpecialLinearGroup.map (σ.comp (algebraMap (𝓞 F) F))).comp Γ.subtype)

variable (σ : F →+* ℂ) {Γ : Subgroup SL(2, 𝓞 F)}

/-- The entries of {lean}`embeddingStdRep σ Γ γ` are the {lean}`σ`-images of the entries of
{lean}`γ`. -/
@[simp]
theorem coe_embeddingStdRep_apply (γ : Γ) (i j : Fin 2) :
    (embeddingStdRep σ Γ γ : Matrix (Fin 2) (Fin 2) ℂ) i j = σ ((γ : SL(2, 𝓞 F)) i j) :=
  (rfl)

/-- The matrices of {lean}`embeddingStdRep σ Γ` have determinant one. -/
@[simp]
theorem det_embeddingStdRep (γ : Γ) :
    (embeddingStdRep σ Γ γ : Matrix (Fin 2) (Fin 2) ℂ).det = 1 :=
  (SpecialLinearGroup.map (σ.comp (algebraMap (𝓞 F) F)) (γ : SL(2, 𝓞 F))).prop

/-- The element $`-1` of {lean}`Γ` acts on $`\mathbb{C}^2` by $`-1` through every embedding. -/
theorem embeddingStdRep_of_coe_eq_neg_one {γ : Γ} (hγ : (γ : SL(2, 𝓞 F)) = -1) :
    embeddingStdRep σ Γ γ = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hγ]

/-- The algebraic coefficient system
$`V_t = \bigotimes_\sigma \operatorname{Sym}^{t_\sigma}(\mathbb{C}^2)` of weight {lean}`t`, indexed
by the complex embeddings $`\sigma` of {lean}`F`, on which a subgroup
$`\Gamma \le \operatorname{SL}_2(\mathcal{O}_F)` acts on the factor at $`\sigma` through $`\sigma`.
The tuple {lean}`t` is arbitrary: conjugate embeddings may carry different exponents. -/
@[expose]
noncomputable def weightRep (Γ : Subgroup SL(2, 𝓞 F)) (t : (F →+* ℂ) → ℕ) : Rep ℂ Γ :=
  Rep.of (X := ⨂[ℂ] σ : F →+* ℂ, Sym[ℂ]^(t σ) (Fin 2 → ℂ))
    (Representation.piTensorProduct fun σ ↦ (symPowerRep ℂ 2 (t σ)).comp (embeddingStdRep σ Γ))

variable (Γ) (t : (F →+* ℂ) → ℕ)

/-- An element of {lean}`Γ` acts on $`V_t` by the tensor product of its symmetric powers through the
embeddings of {lean}`F`. -/
theorem weightRep_ρ_apply (γ : Γ) :
    (weightRep Γ t).ρ γ =
      PiTensorProduct.map fun σ ↦ symPowerRep ℂ 2 (t σ) (embeddingStdRep σ Γ γ) :=
  Representation.piTensorProduct_apply _ γ

/-- An element {lean}`γ` of {lean}`Γ` acts on a pure tensor $`\bigotimes_\sigma v_\sigma` by
$`\bigotimes_\sigma \operatorname{Sym}^{t_\sigma}(\sigma(\gamma))\, v_\sigma`.
-/
@[simp]
theorem weightRep_ρ_apply_tprod (γ : Γ) (v : ∀ σ : F →+* ℂ, Sym[ℂ]^(t σ) (Fin 2 → ℂ)) :
    (weightRep Γ t).ρ γ (PiTensorProduct.tprod ℂ v) =
      PiTensorProduct.tprod ℂ fun σ ↦ symPowerRep ℂ 2 (t σ) (embeddingStdRep σ Γ γ) (v σ) :=
  Representation.piTensorProduct_apply_tprod _ γ v

/-- The coefficient system of weight $`0` is the trivial representation: every
$`\operatorname{Sym}^0(\mathbb{C}^2)` is a line on which {lean}`Γ` acts trivially, so $`V_0` is the
one-dimensional trivial representation. -/
theorem weightRep_zero_ρ : (weightRep Γ 0).ρ = 1 := by
  ext γ : 1
  -- the exponent `(0 : (F →+* ℂ) → ℕ) σ` reduces to `0`, where `Sym⁰` carries the trivial action
  have h (σ : F →+* ℂ) :
      symPowerRep ℂ 2 ((0 : (F →+* ℂ) → ℕ) σ) (embeddingStdRep σ Γ γ) = 1 :=
    DFunLike.congr_fun (Representation.symmetricPower_zero (stdRep ℂ 2)) _
  rw [weightRep_ρ_apply]
  simp_rw [h]
  exact PiTensorProduct.map_one

variable [NumberField F]

/-- The coefficient system $`V_t` has dimension $`\prod_{\sigma} (t_{\sigma} + 1)`. -/
@[simp]
theorem finrank_weightRep : Module.finrank ℂ (weightRep Γ t) = ∏ σ, (t σ + 1) := by
  -- the carrier of `weightRep Γ t` is by definition the tensor product of the symmetric powers
  change Module.finrank ℂ (⨂[ℂ] σ : F →+* ℂ, Sym[ℂ]^(t σ) (Fin 2 → ℂ)) = _
  simp [SymmetricPower.finrank_eq, Nat.multichoose_two]

/-- An element {lean}`γ` of {lean}`Γ` equal to $`-1` in $`\operatorname{SL}_2(\mathcal{O}_F)` acts
on $`V_t` by $`(-1)^{\sum_\sigma t_\sigma}`. -/
theorem weightRep_ρ_of_coe_eq_neg_one {γ : Γ} (hγ : (γ : SL(2, 𝓞 F)) = -1) :
    (weightRep Γ t).ρ γ = (-1 : ℂ) ^ (∑ σ, t σ) • LinearMap.id := by
  have hs : (-1 : GL (Fin 2) ℂ) = GeneralLinearGroup.scalar (Fin 2) (-1) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [weightRep_ρ_apply]
  -- the carrier of `weightRep Γ t` is by definition the tensor product of the symmetric powers
  change _ = (-1 : ℂ) ^ (∑ σ, t σ) •
    (LinearMap.id : (⨂[ℂ] σ : F →+* ℂ, Sym[ℂ]^(t σ) (Fin 2 → ℂ)) →ₗ[ℂ] _)
  refine PiTensorProduct.ext (MultilinearMap.ext fun v ↦ ?_)
  simp only [LinearMap.compMultilinearMap_apply, PiTensorProduct.map_tprod,
    embeddingStdRep_of_coe_eq_neg_one _ hγ, hs, symPowerRep_scalar, Units.val_neg, Units.val_one,
    MultilinearMap.map_smul_univ, RingHom.id_apply, Finset.prod_pow_eq_pow_sum,
    LinearMap.smul_apply, LinearMap.id_apply]

/-- The coefficient system of an archimedean weight {lean}`κ` has dimension at most
$`\Delta(\kappa)`. -/
theorem finrank_weightRep_embeddingTuple_le (κ : ArchimedeanWeight F) :
    Module.finrank ℂ (weightRep Γ κ.embeddingTuple) ≤ κ.delta := by
  rw [finrank_weightRep]
  exact κ.prod_embeddingTuple_add_one_le_delta

end TauCeti
