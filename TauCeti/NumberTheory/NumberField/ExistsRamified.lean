/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.ExistsRamified
public import Mathlib.RingTheory.Unramified.Locus
import scripts.DocRoles

set_option doc.verso true

/-!
# Number fields unramified over a degree-one base

Mathlib's {module}`Mathlib.NumberTheory.NumberField.ExistsRamified` records Minkowski's theorem in
the form {name}`NumberField.exists_not_isUnramifiedAt_int`: a number field of degree greater than
one over $`\mathbb{Q}` has a maximal ideal of its ring of integers that is ramified over
$`\mathbb{Z}`, and {name}`NumberField.finrank_eq_one_of_unramified`: a number field whose ring of
integers is unramified over $`\mathbb{Z}` has degree one. This file adds the converse of the latter
and the relative form of Minkowski's theorem over a base of degree one.

The relative form is what a statement about extensions unramified over a subfield
$`\mathbb{Q}(\sqrt{d})` needs in the degenerate case where $`d` is a rational square: then the
subfield is $`\mathbb{Q}`, and an extension unramified over it at every finite prime is
$`\mathbb{Q}` itself.

## Main results

* {forward}`NumberField.unramified_of_finrank_eq_one`: the ring of integers of a number field of
  degree one over $`\mathbb{Q}` is unramified over $`\mathbb{Z}`.
* {forward}`NumberField.finrank_eq_one_of_finrank_eq_one_of_isUnramifiedIn`: a number field that is
  unramified at every finite prime over a field of degree one over $`\mathbb{Q}` has degree one over
  $`\mathbb{Q}`.
-/

public section

open scoped NumberField

namespace NumberField

/-- *The ring of integers of a degree-one number field is unramified over $`\mathbb{Z}`.* If
{lean}`F` has degree one over $`\mathbb{Q}` and {lean}`𝒪` is the integral closure of $`\mathbb{Z}`
in {lean}`F`, then {lean}`𝒪` is unramified over $`\mathbb{Z}`. This is the converse of
{name}`NumberField.finrank_eq_one_of_unramified`. -/
theorem unramified_of_finrank_eq_one {F : Type*} (𝒪 : Type*) [Field F] [CharZero F] [CommRing 𝒪]
    [Algebra 𝒪 F] [IsIntegralClosure 𝒪 ℤ F] (h : Module.finrank ℚ F = 1) :
    Algebra.Unramified ℤ 𝒪 := by
  -- `ℤ → 𝒪` is bijective, as `𝒪` is free of rank `Module.finrank ℚ F = 1` over `ℤ`.
  have : NumberField F := { to_finiteDimensional := Module.finite_of_finrank_eq_succ h }
  have := IsIntegralClosure.module_free ℤ ℚ F 𝒪
  have := IsIntegralClosure.finite ℤ ℚ F 𝒪
  have : Algebra.FormallyUnramified ℤ 𝒪 :=
    .of_surjective (Algebra.ofId ℤ 𝒪)
      (Module.Free.bijective_algebraMap_of_finrank_eq_one
        ((IsIntegralClosure.rank ℤ ℚ F 𝒪).trans h)).2
  exact ⟨inferInstance, inferInstance⟩

/-- *Minkowski's theorem over a degree-one base.* Let {lean}`M` be a number field that is an algebra
over a field {lean}`F` of degree one over $`\mathbb{Q}`. If {lean}`M` is unramified over {lean}`F`
at every nonzero prime of {lean}`𝓞 F`, then {lean}`M` has degree one over $`\mathbb{Q}`. -/
theorem finrank_eq_one_of_finrank_eq_one_of_isUnramifiedIn {F M : Type*} [Field F] [CharZero F]
    [Field M] [NumberField M] [Algebra F M] (hF : Module.finrank ℚ F = 1)
    (hunr : ∀ q : Ideal (𝓞 F), q.IsPrime → q ≠ ⊥ → Algebra.IsUnramifiedIn (𝓞 M) q) :
    Module.finrank ℚ M = 1 := by
  by_contra H
  -- Every prime of `𝓞 M` would be unramified over `ℤ` by transitivity, contradicting
  -- Minkowski's theorem `exists_not_isUnramifiedAt_int`.
  obtain ⟨P, _, hP⟩ := exists_not_isUnramifiedAt_int (K := M) (𝒪 := 𝓞 M) H
  have : Algebra.IsUnramifiedAt (𝓞 F) P := hunr (P.under (𝓞 F)) inferInstance
    (Ideal.under_ne_bot (𝓞 F) (Ideal.IsMaximal.ne_bot_of_isIntegral_int P)) P inferInstance
    inferInstance
  have := unramified_of_finrank_eq_one (𝓞 F) hF
  exact hP (Algebra.IsUnramifiedAt.comp (P.under (𝓞 F)) P)

end NumberField
