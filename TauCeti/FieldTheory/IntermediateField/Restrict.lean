/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.Normal.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Restricting automorphisms to a stable intermediate field

Let $`E` be an intermediate field of $`L / K` carried onto itself by every $`K`-automorphism of
$`L`. Restriction is then a group homomorphism from $`\operatorname{Aut}(L / K)` to
$`\operatorname{Aut}(E / K)`, whose kernel is the subgroup fixing $`E` pointwise. This is the
general form of the restriction map of Galois theory, which needs no normality: stability under the
automorphisms is assumed instead of derived.

## Main definitions

* {forward}`IntermediateField.restrictAlgEquivHom`: the restriction homomorphism from
  $`\operatorname{Aut}(L / K)` to $`\operatorname{Aut}(E / K)` for a stable intermediate field $`E`.

## Main results

* {forward}`IntermediateField.coe_restrictAlgEquivHom_apply` and
  {forward}`IntermediateField.coe_restrictAlgEquivHom_symm_apply`: the restriction and its inverse
  act as the automorphism and its inverse do.
* {forward}`IntermediateField.ker_restrictAlgEquivHom`: its kernel is
  {name}`IntermediateField.fixingSubgroup` of $`E`.
* {forward}`IntermediateField.natCard_fixingSubgroup_of_finrank_eq_two`: for a separable quadratic
  $`L / E`, the fixing subgroup of $`E` has order two.
-/

public section

namespace IntermediateField

variable {K L : Type*} [Field K] [Field L] [Algebra K L] (E : IntermediateField K L)
  (hE : ∀ σ : L ≃ₐ[K] L, E.map σ.toAlgHom = E)

/-- *Restriction to a stable intermediate field*: for {lean}`E` carried onto itself by every
{lean}`K`-automorphism of {lean}`L`, the homomorphism from $`\operatorname{Aut}(L / K)` to
$`\operatorname{Aut}(E / K)` restricting an automorphism to {lean}`E`. -/
noncomputable def restrictAlgEquivHom : (L ≃ₐ[K] L) →* (E ≃ₐ[K] E) where
  toFun σ := (E.equivMap σ.toAlgHom).trans (equivOfEq (hE σ))
  map_one' := by
    ext y
    simp [coe_equivMap_apply, equivOfEq_apply]
  map_mul' σ τ := by
    ext y
    simp [coe_equivMap_apply, equivOfEq_apply]

/-- The restriction of {lean}`σ` to {lean}`E` acts as {lean}`σ`. -/
@[simp]
theorem coe_restrictAlgEquivHom_apply (σ : L ≃ₐ[K] L) (y : E) :
    (restrictAlgEquivHom E hE σ y : L) = σ y := by
  simp [restrictAlgEquivHom, coe_equivMap_apply, equivOfEq_apply]

/-- The inverse of the restriction of {lean}`σ` to {lean}`E` acts as $`\sigma^{-1}`. -/
@[simp]
theorem coe_restrictAlgEquivHom_symm_apply (σ : L ≃ₐ[K] L) (y : E) :
    ((restrictAlgEquivHom E hE σ).symm y : L) = σ.symm y := by
  rw [← AlgEquiv.aut_inv, ← map_inv, coe_restrictAlgEquivHom_apply, AlgEquiv.aut_inv]

/-- Restriction commutes with inverses, read in {lean}`L` through {lean}`algebraMap E L`:
$`\sigma^{-1}` carries an element {lean}`y` of {lean}`E` to the image in {lean}`L` of
$`(\sigma|_E)^{-1} y`. -/
theorem symm_apply_algebraMap_eq_algebraMap_restrictAlgEquivHom_symm_apply (σ : L ≃ₐ[K] L)
    (y : E) : σ.symm (algebraMap E L y) = algebraMap E L ((restrictAlgEquivHom E hE σ).symm y) := by
  simp

/-- *The kernel of restriction is the fixing subgroup*: an automorphism restricts to the identity
of {lean}`E` exactly when it fixes {lean}`E` pointwise. -/
theorem ker_restrictAlgEquivHom : (restrictAlgEquivHom E hE).ker = E.fixingSubgroup := by
  ext σ
  simp [mem_fixingSubgroup_iff, AlgEquiv.ext_iff, Subtype.ext_iff]

/-- *The fixing subgroup of a separable quadratic subextension has order two*: a separable
quadratic extension is Galois, with Galois group of order $`[L : E] = 2`. -/
theorem natCard_fixingSubgroup_of_finrank_eq_two (hdeg : Module.finrank E L = 2)
    [Algebra.IsSeparable E L] : Nat.card E.fixingSubgroup = 2 := by
  have : Algebra.IsQuadraticExtension E L := ⟨hdeg⟩
  rw [Nat.card_congr (fixingSubgroupEquiv E).toEquiv, IsGalois.card_aut_eq_finrank, hdeg]

end IntermediateField
