/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.NumberTheory.MulChar.Duality
import scripts.DocRoles

set_option doc.verso true

/-!
# The finite type of multiplicative characters of a monoid with finitely many units

Let $`M` be a commutative monoid with finitely many units and $`R` a domain. Mathlib's
{name}`MulChar.finite` says that there are only finitely many characters
$`\operatorname{MulChar}(M, R)`. This file adds the {name}`Fintype` instance that sums over all
characters need.

The characters trivial on a subgroup $`H` of $`M^x` are the characters of the quotient $`M^x / H`.

## Main results

* {forward}`MulChar.instFintypeMulChar`: $`\operatorname{MulChar}(M, R)` is a {name}`Fintype` for
  $`M^x` finite and $`R` a domain.
* {forward}`MulChar.subtypeTrivialOnEquivQuotientToUnitHom`: the characters trivial on $`H`
  correspond to the monoid homomorphisms $`M^x / H \to R^x`.
-/

public section

namespace MulChar

/-- The characters of a monoid with finitely many units, with values in a domain, form a finite
type (Mathlib's {name}`MulChar.finite`). This instance lets one write sums over all characters. -/
noncomputable instance instFintypeMulChar {M R : Type*} [CommMonoid M] [Finite Mˣ] [CommRing R]
    [IsDomain R] : Fintype (MulChar M R) :=
  .ofFinite _

section TrivialOn

variable {M R : Type*} [CommMonoid M] [CommMonoidWithZero R]

/-- The characters trivial on a subgroup {lean}`H` of $`M^x` correspond to the homomorphisms
{lean}`Mˣ ⧸ H →* Rˣ`: Mathlib's {name}`MulChar.equivToUnitHom` followed by
{name}`MonoidHom.domRestrictHomKerEquiv`. -/
noncomputable def subtypeTrivialOnEquivQuotientToUnitHom (H : Subgroup Mˣ) :
    {χ : MulChar M R // ∀ h ∈ H, χ h = 1} ≃ (Mˣ ⧸ H →* Rˣ) :=
  (equivToUnitHom.subtypeEquiv fun χ ↦ by
    simp [MonoidHom.mem_ker, MonoidHom.domRestrict_eq_one_iff, Units.ext_iff]).trans
    (MonoidHom.domRestrictHomKerEquiv Rˣ H).toEquiv

/-- The quotient character attached to {lean}`χ` takes the value $`\chi u` at the class of
{lean}`u`. -/
@[simp]
theorem subtypeTrivialOnEquivQuotientToUnitHom_apply (H : Subgroup Mˣ)
    (χ : {χ : MulChar M R // ∀ h ∈ H, χ h = 1}) (u : Mˣ) :
    (subtypeTrivialOnEquivQuotientToUnitHom H χ (u : Mˣ ⧸ H) : R) = (χ : MulChar M R) u := by
  simp [subtypeTrivialOnEquivQuotientToUnitHom]

/-- The character attached to a quotient character {lean}`ψ` takes the value {lean}`ψ u` at a unit
{lean}`u`. -/
@[simp]
theorem subtypeTrivialOnEquivQuotientToUnitHom_symm_apply (H : Subgroup Mˣ) (ψ : Mˣ ⧸ H →* Rˣ)
    (u : Mˣ) :
    ((subtypeTrivialOnEquivQuotientToUnitHom H).symm ψ : MulChar M R) u =
      ((ψ (u : Mˣ ⧸ H) : Rˣ) : R) := by
  rw [← subtypeTrivialOnEquivQuotientToUnitHom_apply, Equiv.apply_symm_apply]

end TrivialOn

end MulChar
