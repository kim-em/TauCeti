/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Operations
import scripts.DocRoles

set_option doc.verso true

/-!
# Principal ideals of a subsemiring

For a subsemiring $`s` of a commutative semiring $`A` (for instance a subring or a subalgebra) and
an element $`a \in s`, the principal ideal $`a s` of $`s` consists of the elements of $`s` that are
$`a` times an element of $`s`. Read inside $`A`, its $`n`-th power is cut out of $`s` by the scaled
copy $`a^n \cdot s`.

## Main results

* {forward}`SubsemiringClass.mem_span_singleton_iff`: $`x \in a s` exactly when $`x = a \cdot y` for
  some $`y \in s`.
* {forward}`SubsemiringClass.coe_span_singleton_pow`: $`(a s)^n` is the preimage in $`s` of
  $`a^n \cdot s \subseteq A`.
* {forward}`SubsemiringClass.image_coe_span_singleton_pow`: the image of $`(a s)^n` in $`A` is
  $`a^n \cdot s`.
* {forward}`SubsemiringClass.coe_mem_smul_iff_dvd`: for $`c, y \in s`, $`y \in c \cdot s` exactly
  when $`c \mid y` in $`s`.
-/

public section

open scoped Pointwise

namespace SubsemiringClass

variable {A S : Type*} [CommSemiring A] [SetLike S A] [SubsemiringClass S A] (s : S) {a : A}

/-- Membership in the principal ideal $`a s` of a subsemiring $`s \ni a`: an element of {lean}`s`
lies in it exactly when it is {lean}`a` times an element of {lean}`s`. -/
theorem mem_span_singleton_iff (ha : a ∈ s) {x : s} :
    x ∈ Ideal.span {(⟨a, ha⟩ : s)} ↔ ∃ y ∈ s, a * y = x := by
  simp [Ideal.mem_span_singleton', Subtype.ext_iff, mul_comm]

/-- The {lean}`n`-th power of the principal ideal $`a s` of a subsemiring $`s \ni a` is cut out of
{lean}`s` by the scaled copy $`a^n \cdot s`. -/
theorem coe_span_singleton_pow (ha : a ∈ s) (n : ℕ) :
    ((Ideal.span {(⟨a, ha⟩ : s)} ^ n : Ideal s) : Set s) =
      Subtype.val ⁻¹' ((a ^ n) • (s : Set A)) := by
  ext x
  simp [Ideal.span_singleton_pow, mem_span_singleton_iff s (pow_mem ha n), Set.mem_smul_set]

/-- The image in {lean}`A` of the {lean}`n`-th power of the principal ideal $`a s` of a subsemiring
$`s \ni a` is the scaled copy $`a^n \cdot s`. -/
theorem image_coe_span_singleton_pow (ha : a ∈ s) (n : ℕ) :
    ((↑) : s → A) '' ((Ideal.span {(⟨a, ha⟩ : s)} ^ n : Ideal s) : Set s) =
      (a ^ n) • (s : Set A) := by
  rw [coe_span_singleton_pow s ha, Set.image_preimage_eq_inter_range, Subtype.range_coe,
    Set.inter_eq_left]
  rintro _ ⟨y, hy, rfl⟩
  exact mul_mem (pow_mem ha n) hy

/-- Membership of an element of a subsemiring {lean}`s` in the scaled copy $`c \cdot s`, for
$`c \in s`, is divisibility by {lean}`c` in {lean}`s`. -/
theorem coe_mem_smul_iff_dvd {c y : s} : (y : A) ∈ (c : A) • (s : Set A) ↔ c ∣ y := by
  constructor
  · rintro ⟨r, hr, h⟩
    exact ⟨⟨r, hr⟩, Subtype.ext (by simpa using h.symm)⟩
  · rintro ⟨r, rfl⟩
    exact ⟨r, r.property, by simp⟩

end SubsemiringClass
