/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DividedPowers.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.Nilpotent.Lemmas
import scripts.DocRoles

set_option doc.verso true

/-!
# Nilradical criterion and factorial annihilation for divided power ideals

This file develops a factorial-annihilation nilpotence criterion
({forward}`DividedPowers.pow_eq_zero_of_factorial_eq_zero`, assuming $`(n! : R) = 0`, related to
{name}`DividedPowers.nilpotent_of_mem_dpIdeal`, which assumes $`n \ne 0` and
$`\forall y \in I,\ n \cdot y = 0`) and the nilradical criterion: if $`m \ne 0` is a natural number
that is nilpotent modulo $`I` (or has some power in $`I`), then
$`I \le \operatorname{nilradical}(R)` if and only if $`(m : R)` is nilpotent in $`R`. No primality
assumption on $`m` is required.

## Main results

* {forward}`DividedPowers.pow_eq_zero_of_factorial_eq_zero`: if $`(n! : R) = 0`, then $`x^n = 0` for
  every $`x \in I`.
* {forward}`DividedPowers.pow_eq_zero_of_natCast_pow_eq_zero`: if $`m \ne 0` and $`(m : R)^k = 0`,
  then $`x^{m \cdot k} = 0` for every $`x \in I`.
* {forward}`DividedPowers.le_nilradical_of_isNilpotent_natCast`: if $`m \ne 0` and $`(m : R)` is
  nilpotent, then $`I \le \operatorname{nilradical}(R)`.
* {forward}`DividedPowers.le_nilradical_iff_isNilpotent_natCast` and
  {forward}`DividedPowers.le_nilradical_iff_isNilpotent_of_quotient`: if $`m \ne 0` has a power in
  $`I` (or is nilpotent in $`R / I`), then
  $`I \le \operatorname{nilradical}(R) \iff \operatorname{IsNilpotent}((m : R))`.

## References

* Mathlib's {name}`DividedPowers` formalization by A. Chambert-Loir and M. I. de Frutos-Fernández.
* [Stacks Project, Section 23.2 (Tag 07GR)](https://stacks.math.columbia.edu/tag/07GR),
  Lemma 23.2.6.
-/

public section

namespace DividedPowers

section NilradicalCriterion

variable {R : Type*} [CommSemiring R] {I : Ideal R}

/-- Factorial-annihilation nilpotence criterion: if {lean}`(n.factorial : R) = 0`, then $`x^n = 0`
for every $`x \in I`. This holds for all $`n : \mathbb{N}` (including $`n = 0`, where {lean}`R` is a
subsingleton) and is a related criterion to {name}`DividedPowers.nilpotent_of_mem_dpIdeal` (which
instead assumes $`n \ne 0` and {lean}`∀ {y}, y ∈ I → n • y = 0`). -/
theorem pow_eq_zero_of_factorial_eq_zero (hI : DividedPowers I) {n : ℕ}
    (hn : (n.factorial : R) = 0) {x : R} (hx : x ∈ I) : x ^ n = 0 := by
  rw [← hI.factorial_mul_dpow_eq_pow hx, hn, zero_mul]

/-- If $`m \ne 0` and $`(m : R)^k = 0`, then $`x^{m \cdot k} = 0` for every $`x \in I`. -/
theorem pow_eq_zero_of_natCast_pow_eq_zero (hI : DividedPowers I) {m k : ℕ} (hm : m ≠ 0)
    (hk : (m : R) ^ k = 0) {x : R} (hx : x ∈ I) : x ^ (m * k) = 0 := by
  have hdvd : m ^ k ∣ (m * k).factorial := by
    calc m ^ k ∣ m.factorial ^ k :=
          pow_dvd_pow_of_dvd (Nat.dvd_factorial (Nat.pos_of_ne_zero hm) le_rfl) k
      _ = ∏ _ ∈ Finset.range k, m.factorial := by simp
      _ ∣ (∑ _ ∈ Finset.range k, m).factorial := Nat.prod_factorial_dvd_factorial_sum ..
      _ = (m * k).factorial := by simp [mul_comm]
  obtain ⟨c, hc⟩ := hdvd
  refine hI.pow_eq_zero_of_factorial_eq_zero ?_ hx
  rw [hc, Nat.cast_mul, Nat.cast_pow, hk, zero_mul]

/-- If a nonzero natural number {lean}`m` is nilpotent in {lean}`R`, then every divided power ideal
of {lean}`R` is contained in the nilradical of {lean}`R`. -/
theorem le_nilradical_of_isNilpotent_natCast (hI : DividedPowers I) {m : ℕ} (hm : m ≠ 0)
    (h : _root_.IsNilpotent (m : R)) : I ≤ nilradical R := by
  obtain ⟨k, hk⟩ := h
  intro x hx
  exact mem_nilradical.mpr ⟨m * k, hI.pow_eq_zero_of_natCast_pow_eq_zero hm hk hx⟩

/-- Let {lean}`(I, hI)` be a divided power ideal of a commutative semiring {lean}`R` and $`m \ne 0`
a natural number with some power $`(m : R)^r \in I`. Then {lean}`I ≤ nilradical R` if and only if
$`(m : R)` is nilpotent in {lean}`R` (Stacks Project, Tag 07GR). -/
theorem le_nilradical_iff_isNilpotent_natCast (hI : DividedPowers I) {m : ℕ} (hm : m ≠ 0)
    (hmem : ∃ r : ℕ, (m : R) ^ r ∈ I) :
    I ≤ nilradical R ↔ _root_.IsNilpotent (m : R) := by
  constructor
  · intro hle
    obtain ⟨r, hr⟩ := hmem
    exact (mem_nilradical.mp (hle hr)).of_pow
  · exact hI.le_nilradical_of_isNilpotent_natCast hm

/-- Quotient form of the nilradical criterion: if $`(I, \mathit{hI})` is a divided power ideal of a
commutative ring $`R` and $`m \ne 0` is nilpotent in $`R / I`, then
$`I \le \operatorname{nilradical}(R)` if and only if $`(m : R)` is nilpotent in $`R` (Stacks
Project, Tag 07GR). -/
theorem le_nilradical_iff_isNilpotent_of_quotient {A : Type*} [CommRing A] {J : Ideal A}
    (hJ : DividedPowers J) {m : ℕ} (hm : m ≠ 0)
    (hq : _root_.IsNilpotent (Ideal.Quotient.mk J (m : A))) :
    J ≤ nilradical A ↔ _root_.IsNilpotent (m : A) := by
  refine hJ.le_nilradical_iff_isNilpotent_natCast hm ?_
  obtain ⟨r, hr⟩ := hq
  refine ⟨r, ?_⟩
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem] at hr
  exact hr

end NilradicalCriterion

end DividedPowers
