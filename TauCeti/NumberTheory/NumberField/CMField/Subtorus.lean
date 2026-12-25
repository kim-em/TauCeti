/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.CMField
public import Mathlib.RingTheory.TensorProduct.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The subtorus $`x \iota_E(x) \in \mathbb{G}_m` of $`\operatorname{Res}_{E/\mathbb{Q}} \mathbb{G}_m`
for a CM field $`E`

Let $`E` be a CM field with complex conjugation $`\iota_E`. The elements $`x` of
$`\operatorname{Res}_{E/\mathbb{Q}} \mathbb{G}_m` with $`x \iota_E(x) \in \mathbb{G}_m` form a
subtorus; on $`R`-points, for a commutative $`\mathbb{Q}`-algebra $`R`, it is the subgroup
{forward_lean}`TauCeti.cmSubtorusUnits E R` of the units $`x` of $`E \otimes_{\mathbb{Q}} R` with
$`x \cdot (\iota_E \otimes id)(x) = 1 \otimes r` for a unit $`r` of $`R`.

## Main definitions

* {forward}`TauCeti.complexConjBaseChange` of $`E` and $`R`: the involutive algebra automorphism
  $`\iota_E \otimes id` of $`E \otimes_{\mathbb{Q}} R`.
* {forward}`TauCeti.cmSubtorusUnits` of $`E` and $`R`: the $`R`-points of the subtorus
  $`x \iota_E(x) \in \mathbb{G}_m` of $`\operatorname{Res}_{E/\mathbb{Q}} \mathbb{G}_m`.

## Main results

* {forward}`TauCeti.complexConjBaseChange_apply_apply`,
  {forward}`TauCeti.complexConjBaseChange_symm`: $`\iota_E \otimes id` is an involution.
* {forward}`TauCeti.mem_cmSubtorusUnits`: membership in {forward}`TauCeti.cmSubtorusUnits` of $`E`
  and $`R`.
-/

public section

noncomputable section

open scoped TensorProduct

namespace TauCeti

variable (E : Type*) [Field E] [CharZero E] [NumberField.IsCMField E] [Algebra.IsIntegral ℚ E]
variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- The $`\mathbb{Q}`-algebra automorphism $`\iota_E \otimes id` of $`E \otimes_{\mathbb{Q}} R`
induced by complex conjugation $`\iota_E` of the CM field {lean}`E`; it is an involution
({forward}`TauCeti.complexConjBaseChange_symm`). -/
def complexConjBaseChange : E ⊗[ℚ] R ≃ₐ[ℚ] E ⊗[ℚ] R :=
  Algebra.TensorProduct.congr
    ((NumberField.IsCMField.complexConj E).restrictScalars ℚ : E ≃ₐ[ℚ] E) AlgEquiv.refl

/-- {lean}`complexConjBaseChange E R` unfolds to {name}`Algebra.TensorProduct.map` of $`\iota_E` and
the identity. -/
theorem complexConjBaseChange_def (x : E ⊗[ℚ] R) : complexConjBaseChange E R x =
    Algebra.TensorProduct.map
      ((NumberField.IsCMField.complexConj E).restrictScalars ℚ : E →ₐ[ℚ] E) (AlgHom.id ℚ R) x :=
  (rfl)

variable {E R}

/-- $`\iota_E \otimes id` sends $`e \otimes r` to $`\iota_E(e) \otimes r`. -/
@[simp]
theorem complexConjBaseChange_tmul (e : E) (r : R) :
    complexConjBaseChange E R (e ⊗ₜ r) = NumberField.IsCMField.complexConj E e ⊗ₜ r :=
  (rfl)

/-- $`\iota_E \otimes id` is an involution of $`E \otimes_{\mathbb{Q}} R`. -/
@[simp]
theorem complexConjBaseChange_apply_apply (x : E ⊗[ℚ] R) :
    complexConjBaseChange E R (complexConjBaseChange E R x) = x := by
  induction x using TensorProduct.inductionOn with
  | tmul e r => rw [complexConjBaseChange_tmul, complexConjBaseChange_tmul,
      NumberField.IsCMField.complexConj_apply_apply]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- $`\iota_E \otimes id` is its own inverse. -/
@[simp]
theorem complexConjBaseChange_symm :
    (complexConjBaseChange E R).symm = complexConjBaseChange E R :=
  AlgEquiv.ext fun x ↦ (AlgEquiv.symm_apply_eq _).2 (complexConjBaseChange_apply_apply x).symm

variable (E R)

/-- *The {lean}`R`-points of the subtorus $`x \iota_E(x) \in \mathbb{G}_m` of
$`\operatorname{Res}_{E/\mathbb{Q}} \mathbb{G}_m`.* The units $`x` of $`E \otimes_{\mathbb{Q}} R`
for which $`x \cdot (\iota_E \otimes id)(x) = 1 \otimes r` for some unit $`r` of {lean}`R`: the
preimage of the image of $`R^x` under $`x \mapsto x \cdot (\iota_E \otimes id)(x)`. -/
def cmSubtorusUnits : Subgroup (E ⊗[ℚ] R)ˣ :=
  (Units.map (Algebra.TensorProduct.includeRight : R →ₐ[ℚ] E ⊗[ℚ] R).toMonoidHom).range.comap
    (MonoidHom.id _ * Units.map (complexConjBaseChange E R : E ⊗[ℚ] R →* E ⊗[ℚ] R))

variable {E R}

/-- A unit {lean}`x` of $`E \otimes_{\mathbb{Q}} R` lies in {lean}`cmSubtorusUnits E R` iff
$`x \cdot (\iota_E \otimes id)(x) = 1 \otimes r` for some unit $`r` of {lean}`R`. -/
@[simp]
theorem mem_cmSubtorusUnits {x : (E ⊗[ℚ] R)ˣ} :
    x ∈ cmSubtorusUnits E R ↔
      ∃ r : Rˣ, (x : E ⊗[ℚ] R) * complexConjBaseChange E R x = (1 : E) ⊗ₜ (r : R) := by
  simp [cmSubtorusUnits, Units.ext_iff, eq_comm]

end TauCeti
