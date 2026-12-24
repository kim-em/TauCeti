/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import scripts.DocRoles

set_option doc.verso true

/-!
# Intermediate fields of an intermediate field

For $`E` an intermediate field of $`L / F`, the intermediate fields of $`E / F` are the intermediate
fields of $`L / F` lying below $`E`. Mathlib supplies the two maps — {name}`IntermediateField.lift`
and {name}`IntermediateField.restrict` — and one of the two round trips
({name (full := IntermediateField.lift_restrict)}`lift_restrict`). This file adds the other round
trip and the order-embedding statement, and packages them as an order isomorphism

$`\operatorname{IntermediateField}(F, E) \simeq_o \operatorname{Set.Iic}(E)`.

Having the correspondence as a single {name}`OrderIso` rather than as a pair of monotone maps is
what lets it be composed with the Galois correspondence, which is also an {name}`OrderIso`; that
composition is the subfield dictionary of
{module -checked}`TauCeti.FieldTheory.Galois.SubfieldDictionary`.

## Main results

* {forward}`IntermediateField.restrict_lift`: restricting a lifted intermediate field recovers it.
  This is the round trip Mathlib does not state;
  {name (full := IntermediateField.lift_restrict)}`lift_restrict` is the other one.
* {forward}`IntermediateField.lift_le_lift_iff`: {tactic}`lift` reflects as well as preserves the
  order.
* {forward}`IntermediateField.liftOrderIso`: the resulting order isomorphism with {name}`Set.Iic` of
  $`E`, with {forward}`IntermediateField.liftOrderIso_apply` and
  {forward}`IntermediateField.liftOrderIso_symm_apply` giving its two directions as {tactic}`lift`
  and {name (full := IntermediateField.restrict)}`restrict`.
* {forward}`IntermediateField.restrict_sup`: {name (full := IntermediateField.restrict)}`restrict`
  preserves composita.
* {forward}`IntermediateField.restrict_sup_restrict_eq_top`: inside $`L_1 \sqcup L_2`, the
  restrictions of $`L_1` and $`L_2` have compositum $`\top`.
-/

public section

namespace IntermediateField

variable {F L : Type*} [Field F] [Field L] [Algebra F L] {E : IntermediateField F L}

/-- *Restricting a lifted intermediate field recovers it.* This is the round trip complementary
to Mathlib's {name}`lift_restrict`. -/
@[simp]
theorem restrict_lift (E' : IntermediateField F E) : restrict (lift_le E') = E' :=
  lift_injective E (lift_restrict (lift_le E'))

/-- *{name}`lift` reflects the order.* Monotonicity alone would only give one direction; the
converse is what makes {forward}`liftOrderIso` an order isomorphism rather than a monotone
bijection. -/
@[simp]
theorem lift_le_lift_iff {a b : IntermediateField F E} : lift a ≤ lift b ↔ a ≤ b :=
  ⟨fun h x hx ↦ (mem_lift x).1 (h ((mem_lift x).2 hx)), map_mono E.val⟩

variable (E) in
/-- *The intermediate fields of $`E / F` are the intermediate fields of $`L / F` below {lean}`E`*,
as an order isomorphism. Its body is not exposed: rewrite with {forward}`liftOrderIso_apply` and
{forward}`liftOrderIso_symm_apply`, which evaluate it as {name}`lift` and {name}`restrict`, rather
than unfolding it. -/
def liftOrderIso : IntermediateField F E ≃o Set.Iic E where
  toFun E' := ⟨lift E', lift_le E'⟩
  invFun E' := restrict E'.property
  left_inv E' := restrict_lift E'
  right_inv E' := Subtype.ext (lift_restrict E'.property)
  map_rel_iff' := lift_le_lift_iff

@[simp]
theorem liftOrderIso_apply (E' : IntermediateField F E) :
    (liftOrderIso E E' : IntermediateField F L) = lift E' :=
  (rfl)

@[simp]
theorem liftOrderIso_symm_apply (E' : Set.Iic E) :
    (liftOrderIso E).symm E' = restrict E'.property :=
  (rfl)

/-- *Restriction preserves composita.* For {lean}`L₁` and {lean}`L₂` below {lean}`E`, restricting
their compositum to {lean}`E` gives the compositum of their restrictions. -/
theorem restrict_sup {L₁ L₂ : IntermediateField F L} (h₁ : L₁ ≤ E) (h₂ : L₂ ≤ E) :
    restrict (sup_le h₁ h₂) = restrict h₁ ⊔ restrict h₂ :=
  lift_injective E (by rw [lift_sup, lift_restrict, lift_restrict, lift_restrict])

/-- *Two intermediate fields generate their compositum.* Restricted to $`L_1 \sqcup L_2`, the fields
{lean}`L₁` and {lean}`L₂` have compositum $`\top`. -/
theorem restrict_sup_restrict_eq_top (L₁ L₂ : IntermediateField F L) :
    restrict (le_sup_left : L₁ ≤ L₁ ⊔ L₂) ⊔ restrict (le_sup_right : L₂ ≤ L₁ ⊔ L₂) = ⊤ :=
  lift_injective _ (by rw [lift_sup, lift_restrict, lift_restrict, lift_top])

end IntermediateField

end
