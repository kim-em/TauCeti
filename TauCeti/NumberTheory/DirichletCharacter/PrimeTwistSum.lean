/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.PrimeCounting
public import TauCeti.NumberTheory.DirichletCharacter.Even
import scripts.DocRoles

set_option doc.verso true

/-!
# Sums over even prime twists

Fix a natural number $`f` and a scale $`Q`. For a family $`L q \chi` indexed by levels $`q` and
Dirichlet characters $`\chi` of level $`q`, the _even prime-twist sum_ is the finite sum
$`\sum_{Q < q \le 2Q,\ q \text{ prime},\ q \nmid f} \sum_{\chi \bmod q,\ \chi \text{ even},\ \chi \ne 1} L(q, \chi)`.

Luo, Rudnick and Sarnak take $`f` to be the conductor of a cuspidal automorphic representation
$`\pi` of $`\operatorname{GL}_m` over $`\mathbb{Q}`, and
$`L q \chi = L(\beta, (\pi \otimes \chi) \times \pi')` with $`\pi'` the contragredient of $`\pi`.
They show that for $`\beta` in a suitable range this sum is asymptotic to $`(1/2) \sum_q q`, hence
nonzero for large $`Q`. A nonzero sum has a nonzero summand
({forward}`TauCeti.DirichletCharacter.exists_ne_zero_of_evenPrimeTwistSum_ne_zero`), so some twist
does not vanish at $`\beta`. The definition fixes only the finite index set; it makes no analytic
assumption on the family. A family depending on a further parameter, such as the point $`\beta`, is
summed at a fixed value of it.

With values in a domain with enough roots of unity there are $`(q - 1) / 2 - 1` even nontrivial
characters at a prime $`q`, so a constant family $`c` has sum $`\sum_q ((q - 1) / 2 - 1) \cdot c`
({forward}`TauCeti.DirichletCharacter.evenPrimeTwistSum_const`). At $`q = 2` and $`q = 3` there are
none.

## Main definitions

* {forward_lean}`TauCeti.DirichletCharacter.primeTwistModuli f Q`: the primes $`q` with
  $`Q < q \le 2Q` not dividing $`f`.
* {forward}`TauCeti.DirichletCharacter.evenPrimeTwistSum` applied to $`f`, $`Q` and $`L`: the sum of
  $`L q \chi` over these primes $`q` and the even nontrivial Dirichlet characters $`\chi` of level
  $`q`.

## Main results

* {forward}`TauCeti.DirichletCharacter.primeTwistModuli_eq_sdiff`: for $`Q \ge f \ne 0` the moduli
  are all the primes in $`(Q, 2Q]`.
* {forward}`TauCeti.DirichletCharacter.evenPrimeTwistSum_congr`,
  {forward}`TauCeti.DirichletCharacter.evenPrimeTwistSum_eq_zero`: the sum depends only on the
  selected values of the family.
* {forward}`TauCeti.DirichletCharacter.exists_ne_zero_of_evenPrimeTwistSum_ne_zero`: a nonzero sum
  has a nonzero selected value.
* {forward}`TauCeti.DirichletCharacter.evenPrimeTwistSum_const`: the sum of a constant family.

## References

* W. Luo, Z. Rudnick and P. Sarnak, _On Selberg's eigenvalue conjecture_, Geom. Funct. Anal. 5
  (1995), 387–401, equation (3.4) and Proposition 3.1.
-/

public section

open Finset

namespace TauCeti.DirichletCharacter

/-- The moduli of the prime twists at scale {lean}`Q` away from {lean}`f`: the primes $`q` with
$`Q < q \le 2Q` that do not divide {lean}`f`. -/
def primeTwistModuli (f Q : ℕ) : Finset ℕ :=
  {q ∈ Ioc Q (2 * Q) | q.Prime ∧ ¬q ∣ f}

@[simp]
theorem mem_primeTwistModuli {f Q q : ℕ} :
    q ∈ primeTwistModuli f Q ↔ (Q < q ∧ q ≤ 2 * Q) ∧ q.Prime ∧ ¬q ∣ f := by
  rw [primeTwistModuli, mem_filter, mem_Ioc]

/-- Every prime divides $`0`, so there are no prime twists away from $`0`. -/
@[simp]
theorem primeTwistModuli_zero_left (Q : ℕ) : primeTwistModuli 0 Q = ∅ := by
  ext q
  simp

/-- The dyadic interval $`(0, 0]` is empty. -/
@[simp]
theorem primeTwistModuli_zero_right (f : ℕ) : primeTwistModuli f 0 = ∅ := by
  ext q
  simp only [mem_primeTwistModuli, mul_zero, notMem_empty, iff_false]
  omega

/-- There are at most {lean}`Q` prime-twist moduli at scale {lean}`Q`, since they lie in $`(Q, 2Q]`.
-/
theorem card_primeTwistModuli_le (f Q : ℕ) : #(primeTwistModuli f Q) ≤ Q := by
  refine (card_le_card (t := Ioc Q (2 * Q)) fun q hq ↦
    mem_Ioc.mpr (mem_primeTwistModuli.mp hq).1).trans ?_
  rw [Nat.card_Ioc]
  omega

/-- Once $`Q \ge f \ne 0`, no prime in $`(Q, 2Q]` divides {lean}`f`, so the moduli of the prime
twists are all the primes in $`(Q, 2Q]`. -/
theorem primeTwistModuli_eq_sdiff {f Q : ℕ} (hf : f ≠ 0) (hfQ : f ≤ Q) :
    primeTwistModuli f Q = Nat.primesLE (2 * Q) \ Nat.primesLE Q := by
  ext q
  simp only [mem_primeTwistModuli, Finset.mem_sdiff, Nat.mem_primesLE, not_and]
  constructor
  · rintro ⟨⟨hQq, hq2Q⟩, hq, -⟩
    exact ⟨⟨hq2Q, hq⟩, fun h ↦ absurd h (not_le.mpr hQq)⟩
  · rintro ⟨⟨hq2Q, hq⟩, hQq⟩
    have hQq : Q < q := not_le.mp fun h ↦ hQq h hq
    exact ⟨⟨hQq, hq2Q⟩, hq, fun hdvd ↦ by
      have := Nat.le_of_dvd (Nat.pos_of_ne_zero hf) hdvd
      omega⟩

variable {R : Type*} [CommRing R] [IsDomain R] {M : Type*}

section AddCommMonoid

variable [AddCommMonoid M] {f Q : ℕ}

open scoped Classical in
/-- The _even prime-twist sum_ of a family $`L q \chi` at scale {lean}`Q` away from {lean}`f`: the
sum of $`L q \chi` over the primes $`Q < q \le 2Q` not dividing {lean}`f` and the even nontrivial
Dirichlet characters $`\chi` of level $`q`. -/
noncomputable def evenPrimeTwistSum (f Q : ℕ) (L : (q : ℕ) → DirichletCharacter R q → M) : M :=
  ∑ q ∈ primeTwistModuli f Q, ∑ χ : DirichletCharacter R q with χ.Even ∧ χ ≠ 1, L q χ

open scoped Classical in
theorem evenPrimeTwistSum_def (f Q : ℕ) (L : (q : ℕ) → DirichletCharacter R q → M) :
    evenPrimeTwistSum f Q L =
      ∑ q ∈ primeTwistModuli f Q, ∑ χ : DirichletCharacter R q with χ.Even ∧ χ ≠ 1, L q χ :=
  (rfl)

/-- The even prime-twist sum depends only on the values $`L q \chi` at the selected primes $`q` and
even nontrivial characters $`\chi`. -/
theorem evenPrimeTwistSum_congr {L L' : (q : ℕ) → DirichletCharacter R q → M}
    (h : ∀ q ∈ primeTwistModuli f Q, ∀ χ : DirichletCharacter R q, χ.Even → χ ≠ 1 →
      L q χ = L' q χ) :
    evenPrimeTwistSum f Q L = evenPrimeTwistSum f Q L' := by
  classical
  rw [evenPrimeTwistSum_def, evenPrimeTwistSum_def]
  refine sum_congr rfl fun q hq ↦ sum_congr rfl fun χ hχ ↦ ?_
  rw [mem_filter] at hχ
  exact h q hq χ hχ.2.1 hχ.2.2

/-- The even prime-twist sum of a family vanishing at the selected primes and even nontrivial
characters is zero. -/
theorem evenPrimeTwistSum_eq_zero {L : (q : ℕ) → DirichletCharacter R q → M}
    (h : ∀ q ∈ primeTwistModuli f Q, ∀ χ : DirichletCharacter R q, χ.Even → χ ≠ 1 → L q χ = 0) :
    evenPrimeTwistSum f Q L = 0 := by
  classical
  rw [evenPrimeTwistSum_congr (L' := fun _ _ ↦ 0) h, evenPrimeTwistSum_def]
  simp

/-- A nonzero even prime-twist sum has a nonzero summand: some prime $`Q < q \le 2Q` not dividing
{lean}`f` and some even nontrivial character $`\chi` of level $`q` have $`L q \chi \ne 0`. -/
theorem exists_ne_zero_of_evenPrimeTwistSum_ne_zero {L : (q : ℕ) → DirichletCharacter R q → M}
    (h : evenPrimeTwistSum f Q L ≠ 0) :
    ∃ q ∈ primeTwistModuli f Q, ∃ χ : DirichletCharacter R q, χ.Even ∧ χ ≠ 1 ∧ L q χ ≠ 0 := by
  contrapose! h
  exact evenPrimeTwistSum_eq_zero h

@[simp]
theorem evenPrimeTwistSum_zero (f Q : ℕ) :
    evenPrimeTwistSum f Q (0 : (q : ℕ) → DirichletCharacter R q → M) = 0 :=
  evenPrimeTwistSum_eq_zero fun _ _ _ _ _ ↦ rfl

@[simp]
theorem evenPrimeTwistSum_add (f Q : ℕ) (L L' : (q : ℕ) → DirichletCharacter R q → M) :
    evenPrimeTwistSum f Q (L + L') = evenPrimeTwistSum f Q L + evenPrimeTwistSum f Q L' := by
  classical
  simp only [evenPrimeTwistSum_def, Pi.add_apply, sum_add_distrib]

/-- The even prime-twist sum of a constant family {lean}`c`: each prime $`q` contributes
$`(q - 1) / 2 - 1` copies of {lean}`c`, one for each even nontrivial character of level $`q`. -/
theorem evenPrimeTwistSum_const
    (hR : ∀ q ∈ primeTwistModuli f Q, HasEnoughRootsOfUnity R (Monoid.exponent (ZMod q)ˣ))
    (c : M) :
    evenPrimeTwistSum f Q (fun (q : ℕ) (_ : DirichletCharacter R q) ↦ c) =
      ∑ q ∈ primeTwistModuli f Q, ((q - 1) / 2 - 1) • c := by
  classical
  rw [evenPrimeTwistSum_def]
  refine sum_congr rfl fun q hq ↦ ?_
  have := hR q hq
  have hq' := (mem_primeTwistModuli.mp hq).2.1
  rw [sum_const, DirichletCharacter.card_even_ne_one, Nat.totient_prime hq']

end AddCommMonoid

section AddCommGroup

variable [AddCommGroup M]

@[simp]
theorem evenPrimeTwistSum_neg (f Q : ℕ) (L : (q : ℕ) → DirichletCharacter R q → M) :
    evenPrimeTwistSum f Q (-L) = -evenPrimeTwistSum f Q L := by
  classical
  simp only [evenPrimeTwistSum_def, Pi.neg_apply, sum_neg_distrib]

@[simp]
theorem evenPrimeTwistSum_sub (f Q : ℕ) (L L' : (q : ℕ) → DirichletCharacter R q → M) :
    evenPrimeTwistSum f Q (L - L') = evenPrimeTwistSum f Q L - evenPrimeTwistSum f Q L' := by
  classical
  simp only [evenPrimeTwistSum_def, Pi.sub_apply, sum_sub_distrib]

end AddCommGroup

/-! ### Examples

The sums below are over a domain $`R` with enough roots of unity at the levels involved, such as
$`\mathbb{C}`. -/

section Examples

variable (L : (q : ℕ) → DirichletCharacter R q → M) [AddCommMonoid M]

/-- The interval `(0, 0]` is empty, and every prime divides `0`. -/
example : evenPrimeTwistSum 1 0 L = 0 ∧ evenPrimeTwistSum 0 5 L = 0 := by
  simp [evenPrimeTwistSum_def]

/-- At `Q = 1` the only prime is `2`, which has no nontrivial character. -/
example : evenPrimeTwistSum 1 1 (fun (q : ℕ) (_ : DirichletCharacter R q) ↦ (1 : ℤ)) = 0 := by
  have h : primeTwistModuli 1 1 = {2} := by decide
  rw [evenPrimeTwistSum_const fun q hq ↦ ?_, h]
  · simp
  · rw [h, mem_singleton] at hq
    subst hq
    rw [Monoid.exp_eq_one_iff.mpr inferInstance]
    infer_instance

variable [HasEnoughRootsOfUnity R (Monoid.exponent (ZMod 3)ˣ)]
  [HasEnoughRootsOfUnity R (Monoid.exponent (ZMod 5)ˣ)]

/-- At `Q = 2` the only prime is `3`, which has no even nontrivial character. -/
example : evenPrimeTwistSum 1 2 (fun (q : ℕ) (_ : DirichletCharacter R q) ↦ (1 : ℤ)) = 0 := by
  have h : primeTwistModuli 1 2 = {3} := by decide
  rw [evenPrimeTwistSum_const fun q hq ↦ ?_, h]
  · simp
  · rw [h, mem_singleton] at hq
    rwa [hq]

/-- At `Q = 3` the only prime is `5`, with the quadratic character as its one even nontrivial
character. -/
example : evenPrimeTwistSum 1 3 (fun (q : ℕ) (_ : DirichletCharacter R q) ↦ (1 : ℤ)) = 1 := by
  have h : primeTwistModuli 1 3 = {5} := by decide
  rw [evenPrimeTwistSum_const fun q hq ↦ ?_, h]
  · simp
  · rw [h, mem_singleton] at hq
    rwa [hq]

/-- Away from `f = 5` the prime `5` is excluded, and no prime is left at `Q = 3`. -/
example : evenPrimeTwistSum 5 3 (fun (q : ℕ) (_ : DirichletCharacter R q) ↦ (1 : ℤ)) = 0 := by
  rw [evenPrimeTwistSum_def, show primeTwistModuli 5 3 = ∅ by decide, sum_empty]

end Examples

end TauCeti.DirichletCharacter
