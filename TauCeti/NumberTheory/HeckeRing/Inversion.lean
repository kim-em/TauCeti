/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Opposite
public import TauCeti.NumberTheory.HeckeRing.Algebra

import TauCeti.NumberTheory.HeckeRing.Multiplicity.Equiv
import scripts.DocRoles

set_option doc.verso true

/-!
# Inversion reverses the Hecke product

Let $`\Delta` be a submonoid of a group $`G` and $`(H_1, \Delta, H_2)` a Hecke triple. Inversion
$`g \mapsto g^{-1}` is an anti-automorphism of $`G`: it carries the double coset $`H_1 g H_2` to
$`H_2 g^{-1} H_1`, and $`\Delta` to the pointwise inverse submonoid $`\Delta^{-1}`, so
$`(H_2, \Delta^{-1}, H_1)` is again a Hecke triple ({name}`IsHeckeTriple.inv`). The induced
bijection of double cosets $`H_1 \backslash \Delta / H_2 \simeq H_2 \backslash \Delta^{-1} / H_1`
({name}`HeckeCoset.invEquiv`) extends linearly to an $`R`-linear equivalence
$`\operatorname{HeckeCosetModule}(\Delta, H_1, H_2, R) \simeq_{R}
\operatorname{HeckeCosetModule}(\Delta^{-1}, H_2, H_1, R)`
({name}`HeckeCosetModule.invLinearEquiv`); these need no convolution theory and live in
{module}`TauCeti.NumberTheory.HeckeRing.Basic`. This file proves that the linear extension reverses
the convolution product at mixed levels: $`\iota(f \cdot g) = \iota(g) \cdot \iota(f)`
({forward}`HeckeCosetModule.invLinearEquiv_mul`). On the diagonal it is an anti-isomorphism of
algebras an $`R`-algebra isomorphism
$`\mathbb{T} \Delta H R \simeq (\mathbb{T} \Delta^{-1} H R)^{\mathrm{mop}}`
({forward}`HeckeCosetModule.invAlgEquiv`).

The combinatorial input is the transport of Shimura's multiplicity under inversion,
$`m_{H_1H_2H_3}(g, h; d) = m_{H_3H_2H_1}(h^{-1}, g^{-1}; d^{-1})`
({name}`DoubleCoset.multiplicity_inv`, in
{module}`TauCeti.NumberTheory.HeckeRing.Multiplicity.Equiv`), which needs no finiteness.

Unlike a Hecke anti-involution, which is data on a single submonoid $`\Delta` mapped to itself,
inversion changes the ambient submonoid; the inverse submonoid is what makes it available for every
Hecke triple, for instance for $`\Delta` the integral matrices of nonzero determinant in
$`\operatorname{GL}_2(\mathbb{Q})`, which is not closed under inversion. Through it a left action of
$`\mathbb{T} \Delta^{-1} H R` is a right action of $`\mathbb{T} \Delta H R`, which is how the Hecke
operators defined by right-coset sums are organized.

## Main definitions

* {forward}`HeckeCosetModule.invAlgEquiv`: the anti-isomorphism of Hecke algebras an $`R`-algebra
  isomorphism $`\mathbb{T} \Delta H R \simeq (\mathbb{T} \Delta^{-1} H R)^{\mathrm{mop}}`.

## Main results

* {forward}`HeckeCosetModule.invLinearEquiv_structureConstants`: inversion carries the structure
  constants of $`(D_1, D_2)` to those of $`(D_2^{-1}, D_1^{-1})`.
* {forward}`HeckeCosetModule.invLinearEquiv_mul`: inversion reverses the convolution product.

## References

* {cite "shimura1971"}[G. Shimura, _Introduction to the arithmetic theory of automorphic
  functions_], §3.1 and §3.4.
-/

public section

open DoubleCoset Subgroup
open scoped Pointwise HeckeCosetModule

variable {G : Type*} [Group G]

namespace HeckeCosetModule

open HeckeCoset

variable {Δ : Submonoid G} {H₁ H₂ H₃ : Subgroup G} (R : Type*)

section Semiring

variable [Semiring R]

/-- *Inversion of the structure constants*: inversion carries the structure constants of
$`(D_1, D_2)` to those of $`(D_2^{-1}, D_1^{-1})`, read at the chosen representatives. -/
theorem invLinearEquiv_structureConstants [IsHeckeTriple Δ H₁ H₂] [IsHeckeTriple Δ H₂ H₃]
    (D₁ : HeckeCoset Δ H₁ H₂) (D₂ : HeckeCoset Δ H₂ H₃) :
    invLinearEquiv R (structureConstants R H₁ H₂ H₃ D₁.rep D₂.rep) =
      structureConstants R H₃ H₂ H₁ (invEquiv D₂).rep (invEquiv D₁).rep := by
  ext E
  have hE := rep_invEquiv_mem_doubleCoset (invEquiv.symm E)
  rw [Equiv.apply_symm_apply] at hE
  rw [invLinearEquiv_apply, structureConstants_apply, structureConstants_apply,
    multiplicity_doubleCoset_congr_first H₃ H₂ H₁ _ _ (rep_invEquiv_mem_doubleCoset D₂),
    multiplicity_doubleCoset_congr_second H₃ H₂ H₁ _ _ (rep_invEquiv_mem_doubleCoset D₁),
    multiplicity_doubleCoset_congr _ _ hE, multiplicity_inv]

/-- Inversion fixes the identity of the Hecke ring. -/
@[simp]
theorem invLinearEquiv_one {H : Subgroup G} : invLinearEquiv R (1 : 𝕋 Δ H R) = 1 := by
  rw [one_def, one_def, invLinearEquiv_single, invEquiv_one]

end Semiring

section CommSemiring

variable [CommSemiring R]

/-- *Inversion reverses the convolution product* of Hecke coset modules:
$`\iota(f \cdot g) = \iota(g) \cdot \iota(f)`, at mixed levels and over any commutative semiring of
coefficients. -/
theorem invLinearEquiv_mul [IsHeckeTriple Δ H₁ H₂] [IsHeckeTriple Δ H₂ H₃]
    (f : HeckeCosetModule Δ H₁ H₂ R) (g : HeckeCosetModule Δ H₂ H₃ R) :
    invLinearEquiv R (mul R f g) = mul R (invLinearEquiv R g) (invLinearEquiv R f) := by
  induction f using HeckeCosetModule.induction_linear with
  | h0 => simp only [zero_mul, map_zero, mul_zero]
  | hadd f₁ f₂ h₁ h₂ => rw [add_mul, map_add, h₁, h₂, map_add, mul_add]
  | hsingle D₁ a =>
    induction g using HeckeCosetModule.induction_linear with
    | h0 => simp only [mul_zero, map_zero, zero_mul]
    | hadd g₁ g₂ h₁ h₂ => rw [mul_add, map_add, h₁, h₂, map_add, add_mul]
    | hsingle D₂ b =>
      rw [mul_single_single, invLinearEquiv_single, invLinearEquiv_single, mul_single_single,
        map_smul, map_smul, invLinearEquiv_structureConstants, smul_comm]

/-- *Inversion is an anti-isomorphism of Hecke algebras*: $`[H g H] \mapsto [H g^{-1} H]` is an
{lean}`R`-algebra isomorphism from {lean}`𝕋 Δ H R` to the opposite of {lean}`𝕋 Δ⁻¹ H R`. -/
noncomputable def invAlgEquiv {H : Subgroup G} [IsHeckeTriple Δ H H] :
    𝕋 Δ H R ≃ₐ[R] (𝕋 Δ⁻¹ H R)ᵐᵒᵖ where
  toFun f := MulOpposite.op (invLinearEquiv R f)
  invFun f := (invLinearEquiv R).symm f.unop
  left_inv f := by simp
  right_inv f := by simp
  map_mul' f g := by rw [mul_def, invLinearEquiv_mul, ← mul_def, MulOpposite.op_mul]
  map_add' f g := by simp
  map_smul' a f := by simp

/-- {name}`invAlgEquiv` is {name}`invLinearEquiv` followed by {name}`MulOpposite.op`. -/
@[simp]
theorem invAlgEquiv_apply {H : Subgroup G} [IsHeckeTriple Δ H H] (f : 𝕋 Δ H R) :
    invAlgEquiv R f = MulOpposite.op (invLinearEquiv R f) :=
  (rfl)

/-- The inverse of {name}`invAlgEquiv` is {name}`MulOpposite.unop` followed by the inverse of
{name}`invLinearEquiv`. -/
@[simp]
theorem invAlgEquiv_symm_apply {H : Subgroup G} [IsHeckeTriple Δ H H] (f : (𝕋 Δ⁻¹ H R)ᵐᵒᵖ) :
    (invAlgEquiv R).symm f = (invLinearEquiv R).symm f.unop :=
  (rfl)

end CommSemiring

end HeckeCosetModule
