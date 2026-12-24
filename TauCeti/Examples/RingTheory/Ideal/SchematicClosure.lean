/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Ideal.SchematicClosure
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.LocalRing.ResidueField.Defs
public import Mathlib.RingTheory.Localization.Away.AdjoinRoot
import scripts.DocRoles

set_option doc.verso true

/-!
# Checks for the schematic closure

Let $`O` be a domain with fraction field $`K` and $`\varpi \in O` a nonzero nonunit (for instance a
uniformizer of a discrete valuation ring). Two examples of the schematic closure:

* a non-integral point: for $`A = O[x]` and the ideal $`I = (x - \varpi^{-1})` of the generic fibre
  $`K[x] = K \otimes_{O} O[x]`, the closure ideal is $`I^\natural = (\varpi x - 1)`
  ({forward}`TauCeti.Examples.closureIdeal_span_X_sub_inv`). The closure $`O[x] / (\varpi x - 1)`
  has no section ({forward}`TauCeti.Examples.isEmpty_algHom_closure_span_X_sub_inv`) and, over a
  local ring, an empty special fibre
  ({forward}`TauCeti.Examples.subsingleton_residueField_tensorProduct_closure_span_X_sub_inv`): the
  $`K`-point $`x = \varpi^{-1}` does not extend to an $`O`-point.
* the failure of $`(0)^\natural = 0` without flatness: the closure of the zero ideal is the
  $`O`-torsion ideal, which for $`A = O \times O / (\varpi)` is $`0 \times O / (\varpi)`, not $`0`
  when $`\varpi` is a nonunit ({forward}`TauCeti.Examples.mem_closureIdeal_bot_prod_iff`).
-/

public section

namespace TauCeti.Examples

open Polynomial TensorProduct Algebra.TensorProduct SchematicClosure

variable {O K : Type*} [CommRing O] [Field K] [Algebra O K] [IsFractionRing O K]
  {ϖ : O}

/-- In $`K \otimes_{O} O[x]`, the element $`1 \otimes (\varpi x - 1)` is the unit
$`\varpi \otimes 1` times $`1 \otimes x - \varpi^{-1} \otimes 1`. -/
private theorem includeRight_C_mul_X_sub_one (hϖ0 : ϖ ≠ 0) :
    (includeRight : O[X] →ₐ[O] K ⊗[O] O[X]) (C ϖ * X - 1) =
      (algebraMap O K ϖ ⊗ₜ[O] (1 : O[X])) *
        ((1 : K) ⊗ₜ[O] (X : O[X]) - (algebraMap O K ϖ)⁻¹ ⊗ₜ[O] (1 : O[X])) := by
  rw [mul_sub, tmul_mul_tmul, tmul_mul_tmul,
    mul_inv_cancel₀ (IsFractionRing.to_map_eq_zero_iff.not.mpr hϖ0)]
  simp only [mul_one, one_mul, map_sub, map_one, includeRight_apply, ← smul_eq_C_mul,
    Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul, Algebra.TensorProduct.one_def]

/-- *The closure of the non-integral point $`x = \varpi^{-1}`.* For $`A = O[x]` and the ideal
$`I = (x - \varpi^{-1})` of $`K[x] = K \otimes_{O} O[x]`, the closure ideal is
$`I^\natural = (\varpi x - 1)`: the quotient $`O[x] / (\varpi x - 1)` is the localization
$`O[1/\varpi]`, torsion-free over {lean}`O`, and $`\varpi x - 1` generates $`I` in the generic
fibre. -/
theorem closureIdeal_span_X_sub_inv (hϖ0 : ϖ ≠ 0) :
    closureIdeal K (Ideal.span
        {(1 : K) ⊗ₜ[O] (X : O[X]) - (algebraMap O K ϖ)⁻¹ ⊗ₜ[O] (1 : O[X])}) =
      Ideal.span {C ϖ * X - 1} := by
  have : IsLocalization.Away ϖ (O[X] ⧸ Ideal.span {C ϖ * X - 1}) := IsLocalization.adjoin_inv ϖ
  have : Module.Flat O (O[X] ⧸ Ideal.span {C ϖ * X - 1}) :=
    IsLocalization.flat _ (Submonoid.powers ϖ)
  refine (closure_unique ?_).symm
  have hu : IsUnit (algebraMap O K ϖ ⊗ₜ[O] (1 : O[X])) :=
    (isUnit_iff_ne_zero.mpr (IsFractionRing.to_map_eq_zero_iff.not.mpr hϖ0)).map
      (algebraMap K (K ⊗[O] O[X]))
  rw [Ideal.map_span, Set.image_singleton, RingHom.coe_coe, includeRight_C_mul_X_sub_one hϖ0]
  exact Ideal.span_singleton_mul_left_unit hu _

/-- {lean}`ϖ` is invertible in the closure of $`x = \varpi^{-1}`, with inverse the class of $`x`. -/
private theorem algebraMap_mul_mk_X_eq_one (hϖ0 : ϖ ≠ 0) :
    algebraMap O (closure K (Ideal.span
        {(1 : K) ⊗ₜ[O] (X : O[X]) - (algebraMap O K ϖ)⁻¹ ⊗ₜ[O] (1 : O[X])})) ϖ *
      Ideal.Quotient.mk _ X = 1 := by
  -- `ϖx - 1` lies in the closure ideal, so its class vanishes.
  have h := Ideal.Quotient.eq_zero_iff_mem.mpr
    ((closureIdeal_span_X_sub_inv (K := K) hϖ0).ge (Ideal.mem_span_singleton_self (C ϖ * X - 1)))
  rwa [map_sub, map_mul, map_one, sub_eq_zero, Polynomial.C_eq_algebraMap,
    Ideal.Quotient.mk_algebraMap] at h

/-- *The closure of $`x = \varpi^{-1}` has no section*: an {lean}`O`-point of
$`O[x] / (\varpi x - 1)` would make {lean}`ϖ` a unit. -/
theorem isEmpty_algHom_closure_span_X_sub_inv (hϖ0 : ϖ ≠ 0) (hϖ : ¬IsUnit ϖ) :
    IsEmpty (closure K (Ideal.span
        {(1 : K) ⊗ₜ[O] (X : O[X]) - (algebraMap O K ϖ)⁻¹ ⊗ₜ[O] (1 : O[X])}) →ₐ[O] O) := by
  refine ⟨fun f ↦ hϖ (IsUnit.of_mul_eq_one (f (Ideal.Quotient.mk _ X)) ?_)⟩
  simpa only [map_mul, map_one, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]
    using congrArg f (algebraMap_mul_mk_X_eq_one (K := K) hϖ0)

/-- *The closure of $`x = \varpi^{-1}` has empty special fibre*: over a local ring {lean}`O` with
{lean}`ϖ` in the maximal ideal, $`\kappa \otimes_{O} O[x] / (\varpi x - 1)` is the zero ring. -/
theorem subsingleton_residueField_tensorProduct_closure_span_X_sub_inv [IsLocalRing O] (hϖ0 : ϖ ≠ 0)
    (hϖ : ¬IsUnit ϖ) :
    Subsingleton (IsLocalRing.ResidueField O ⊗[O] closure K (Ideal.span
        {(1 : K) ⊗ₜ[O] (X : O[X]) - (algebraMap O K ϖ)⁻¹ ⊗ₜ[O] (1 : O[X])})) := by
  refine subsingleton_of_zero_eq_one ?_
  -- `ϖ` acts invertibly on the closure but as zero on the residue field.
  rw [Algebra.TensorProduct.one_def, ← algebraMap_mul_mk_X_eq_one (K := K) hϖ0,
    ← Algebra.smul_def, ← TensorProduct.smul_tmul]
  simp [Algebra.smul_def, (IsLocalRing.residue_eq_zero_iff ϖ).mpr hϖ]

/-- *The closure of the zero ideal is the torsion, without flatness.* For
$`A = O \times O / (\varpi)`, $`(a, b) \in (0)^\natural` exactly when $`a = 0`: the closure of the
zero ideal of the generic fibre is $`0 \times O / (\varpi)`. When {lean}`ϖ` is a nonunit, $`A` is
not torsion-free and this closure is not $`0`. -/
theorem mem_closureIdeal_bot_prod_iff (hϖ0 : ϖ ≠ 0) (a : O) (b : O ⧸ Ideal.span {ϖ}) :
    (a, b) ∈ closureIdeal K (⊥ : Ideal (K ⊗[O] (O × O ⧸ Ideal.span {ϖ}))) ↔ a = 0 := by
  have : IsDomain O := (IsFractionRing.isDomain_iff_isField (K := K)).mpr (Field.toIsField K)
  rw [closureIdeal_bot_eq_scalarTorsionIdeal, mem_scalarTorsionIdeal]
  constructor
  · rintro ⟨s, h⟩
    have h1 := congrArg Prod.fst h
    simp only [Prod.smul_fst, Prod.fst_zero, Submonoid.smul_def, smul_eq_mul] at h1
    exact (mul_eq_zero.mp h1).resolve_left (nonZeroDivisors.coe_ne_zero s)
  · rintro rfl
    refine ⟨⟨ϖ, mem_nonZeroDivisors_of_ne_zero hϖ0⟩, Prod.ext (smul_zero _) ?_⟩
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self ϖ))

end TauCeti.Examples
