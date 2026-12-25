/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.TotallyPositive
import scripts.DocRoles

set_option doc.verso true

/-!
# The signature map on the units of a number field

The *signature* of a unit records its sign under each real embedding a ring homomorphism from $`K`
to $`\mathbb{R}`, as a class in the sign group
$`\mathbb{R}^x / (\operatorname{posSubgroup}(\mathbb{R}))` (the positive units of $`\mathbb{R}` form
an index-$`2` subgroup, so each factor is the two-element sign group).

We build it first on the full multiplicative group $`K^x` —
{forward (full := NumberField.fieldUnitSignature)}`fieldUnitSignature`, whose kernel is the totally
positive units {name (full := NumberField.totallyPositiveUnits)}`totallyPositiveUnits` — and then
restrict along $`(\mathcal{O} K)^x \to K^x` to the arithmetic unit group to obtain
{forward (full := NumberField.unitSignature)}`unitSignature`, whose kernel is the totally positive
integer units.

The integer-unit signature is the archimedean input to the narrow class group
$`\operatorname{Cl}^+(K)`: the _cokernel_ of the signature — the full sign group modulo the
signatures realized by units — is what contributes the kernel of the surjection
$`\operatorname{Cl}^+(K) \to \operatorname{Cl}(K)` between the narrow and ordinary class groups, and
the $`2`-rank of $`\operatorname{Cl}^+(K)` is what the $`t - 1` genus-theory formula computes for a
real quadratic field.

## Main definitions and results

* {forward}`NumberField.fieldUnitSignature`: the signature homomorphism on $`K^x`, with
  {forward (full := NumberField.fieldUnitSignature_ker)}`fieldUnitSignature_ker` computing its
  kernel as {name (full := NumberField.totallyPositiveUnits)}`totallyPositiveUnits`.
* {forward}`NumberField.unitSignature`: the signature homomorphism on $`(\mathcal{O} K)^x`, the
  restriction of {forward (full := NumberField.fieldUnitSignature)}`fieldUnitSignature`, with
  {forward (full := NumberField.unitSignature_ker)}`unitSignature_ker` its kernel
  {name (full := NumberField.totallyPositiveIntegerUnits)}`totallyPositiveIntegerUnits` (defined in
  {module}`TauCeti.NumberTheory.NumberField.TotallyPositive`).
-/

public section

open NumberField InfinitePlace

namespace NumberField

variable {K : Type*} [Field K]

/-- The *signature homomorphism* on $`K^x`: $`u` is sent, at each real infinite place $`w`, to the
class of its image {name}`Units.map`
({name (full := NumberField.InfinitePlace.embedding_of_isReal)}`embedding_of_isReal` $`w`) $`u` in
the sign group $`\mathbb{R}^x / (\operatorname{posSubgroup}(\mathbb{R}))`. -/
noncomputable def fieldUnitSignature :
    Kˣ →* ({w : InfinitePlace K // w.IsReal} → ℝˣ ⧸ Units.posSubgroup ℝ) :=
  MonoidHom.pi fun w =>
    (QuotientGroup.mk' (Units.posSubgroup ℝ)).comp
      (Units.map (embedding_of_isReal w.property).toMonoidHom)

/-- Componentwise evaluation of the field-unit signature. -/
@[simp] theorem fieldUnitSignature_apply (u : Kˣ) (w : {w : InfinitePlace K // w.IsReal}) :
    fieldUnitSignature u w =
      (Units.map (embedding_of_isReal w.property).toMonoidHom u : ℝˣ ⧸ Units.posSubgroup ℝ) := by
  simp only [fieldUnitSignature, MonoidHom.pi_apply, MonoidHom.comp_apply, QuotientGroup.mk'_apply]

/-- The kernel of the field-unit signature is exactly the subgroup of totally positive units. -/
theorem fieldUnitSignature_ker :
    MonoidHom.ker (fieldUnitSignature (K := K)) = totallyPositiveUnits := by
  ext u
  simp only [MonoidHom.mem_ker, funext_iff, Pi.one_apply, fieldUnitSignature_apply,
    QuotientGroup.eq_one_iff, Units.mem_posSubgroup, Units.coe_map,
    RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, mem_totallyPositiveUnits,
    isTotallyPositive_iff,
    Subtype.forall]

/-- A unit has trivial field signature exactly when it is totally positive. -/
@[simp] theorem fieldUnitSignature_eq_one_iff {u : Kˣ} :
    fieldUnitSignature u = 1 ↔ IsTotallyPositive (u : K) := by
  rw [← MonoidHom.mem_ker, fieldUnitSignature_ker, mem_totallyPositiveUnits]

/-- The *signature homomorphism* on the integer units {lean}`(𝓞 K)ˣ`, the restriction of
{name}`fieldUnitSignature` along the inclusion {lean}`(𝓞 K)ˣ → Kˣ`. -/
noncomputable def unitSignature :
    (𝓞 K)ˣ →* ({w : InfinitePlace K // w.IsReal} → ℝˣ ⧸ Units.posSubgroup ℝ) :=
  fieldUnitSignature.comp (Units.map (algebraMap (𝓞 K) K).toMonoidHom)

/-- Componentwise evaluation of the integer-unit signature: the class, in the sign group, of the
image of {lean}`u` under the real embedding {lean}`w` composed with {lean}`(𝓞 K) → K`. -/
@[simp] theorem unitSignature_apply (u : (𝓞 K)ˣ) (w : {w : InfinitePlace K // w.IsReal}) :
    unitSignature u w = (Units.map (embedding_of_isReal w.property).toMonoidHom
      (Units.map (algebraMap (𝓞 K) K).toMonoidHom u) : ℝˣ ⧸ Units.posSubgroup ℝ) := by
  simp only [unitSignature, MonoidHom.comp_apply, fieldUnitSignature_apply]

/-- The signature of an integer unit is the field-unit signature of its image in $`K^x`. -/
theorem unitSignature_eq_fieldUnitSignature (u : (RingOfIntegers K)ˣ) :
    unitSignature u =
      fieldUnitSignature (Units.map (algebraMap (RingOfIntegers K) K).toMonoidHom u) := by
  funext w
  rw [unitSignature_apply, fieldUnitSignature_apply]

/-- An integer unit has trivial signature exactly when its image in {lean}`K` is totally positive.
-/
@[simp] theorem unitSignature_eq_one_iff {u : (𝓞 K)ˣ} :
    unitSignature u = 1 ↔ IsTotallyPositive (algebraMap (𝓞 K) K (u : 𝓞 K)) := by
  simp only [unitSignature, MonoidHom.comp_apply, fieldUnitSignature_eq_one_iff, Units.coe_map,
    RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass]

/-- The kernel of the integer-unit signature is exactly the totally positive integer units. -/
theorem unitSignature_ker :
    MonoidHom.ker (unitSignature (K := K)) = totallyPositiveIntegerUnits := by
  ext u
  rw [MonoidHom.mem_ker, unitSignature_eq_one_iff, mem_totallyPositiveIntegerUnits]

end NumberField
