/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.LocalizedModule.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The identity as a localization map, and shrinking the submonoid

If every element of a submonoid $`S` of a commutative semiring $`R` acts bijectively on an
$`R`-module $`M`, then localizing $`M` at $`S` changes nothing: the identity of $`M` is a
localization map at $`S`.

A localization map at a submonoid $`T` is also one at a smaller submonoid $`S \le T`, as long as
every element of $`T` has a multiple in $`S`. This is the converse of Mathlib's
{name}`IsLocalizedModule.of_exists_mul_mem`.

## Main statements

* {forward}`TauCeti.isLocalizedModule_id_of_bijective_smul`: if every element of a submonoid $`S`
  acts bijectively, the identity is a localization map at $`S`.
* {forward}`IsLocalizedModule.of_isLocalizedModule_of_le_of_exists_mul_mem`: a localization map at
  $`T` is one at $`S \le T` when every element of $`T` has a multiple in $`S`.
-/

public section

namespace TauCeti

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- If every element of a submonoid {lean}`S` acts bijectively on {lean}`M`, the identity of
{lean}`M` is a localization map at {lean}`S`. -/
theorem isLocalizedModule_id_of_bijective_smul {S : Submonoid R}
    (h : ∀ s ∈ S, Function.Bijective fun x : M ↦ s • x) :
    IsLocalizedModule S (LinearMap.id : M →ₗ[R] M) where
  map_units s := by
    rw [Module.End.isUnit_iff, funext (Module.algebraMap_end_apply R R M (s : R))]
    exact h s s.property
  surj x := ⟨⟨x, 1⟩, by simp⟩
  exists_of_eq hxy := ⟨1, by simpa using hxy⟩

end TauCeti

namespace IsLocalizedModule

variable {R M M' : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid M']
  [Module R M']

/-- *Shrinking the submonoid of a localization.* If $`S \le T` and every element of {lean}`T` has a
multiple in {lean}`S`, a localization map at {lean}`T` is also one at {lean}`S`. This is the
converse of {name}`IsLocalizedModule.of_exists_mul_mem`. -/
theorem of_isLocalizedModule_of_le_of_exists_mul_mem (S T : Submonoid R) (h : S ≤ T)
    (h' : ∀ t : T, ∃ m : R, m * t ∈ S)
    (f : M →ₗ[R] M') [IsLocalizedModule T f] :
    IsLocalizedModule S f where
  map_units s := IsLocalizedModule.map_units f ⟨s, h s.property⟩
  surj y := by
    obtain ⟨⟨x, t⟩, e⟩ := IsLocalizedModule.surj T f y
    obtain ⟨m, hm⟩ := h' t
    exact ⟨⟨m • x, ⟨_, hm⟩⟩, by simp [Submonoid.smul_def, mul_smul, ← e]⟩
  exists_of_eq {x₁ x₂} e := by
    obtain ⟨c, hc⟩ := IsLocalizedModule.exists_of_eq (S := T) (f := f) e
    obtain ⟨m, hm⟩ := h' c
    exact ⟨⟨_, hm⟩, by simpa [Submonoid.smul_def, mul_smul] using congr(m • $hc)⟩

end IsLocalizedModule
