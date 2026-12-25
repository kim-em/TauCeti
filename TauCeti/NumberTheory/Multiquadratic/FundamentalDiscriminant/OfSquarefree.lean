/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Rat.SquarefreePart
public import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The fundamental discriminant of a squarefree radicand

For a squarefree integer $`d`, the quadratic field $`\mathbb{Q}(\sqrt{d})` has discriminant $`d`
when $`d \equiv 1 (\operatorname{mod}(4))` and $`4 \cdot d` otherwise. This file packages that
assignment as a function {forward}`TauCeti.Multiquadratic.fundamentalDiscriminant` and proves the
two facts the genus-field constructions need of it: for squarefree $`d` the value is a fundamental
discriminant (so the factorization file for fundamental discriminants splits it into prime
discriminants), and it differs from $`d` by a square, so it names the _same_ quadratic field
$`\mathbb{Q}(\sqrt{d})`.

The genus field of $`\mathbb{Q}(\sqrt{d})` is the compositum of the
$`\mathbb{Q}(\sqrt{\operatorname{radicand}(D^*)})` over the prime discriminants $`D^*` dividing the
discriminant of $`\mathbb{Q}(\sqrt{d})`; this function supplies that discriminant from the
squarefree radicand $`d`.

Conversely, every fundamental discriminant $`D` arises this way from exactly one squarefree
radicand, the squarefree part {forward_lean}`Rat.squarefreePart D` of $`D`: the radicand of the
quadratic field of discriminant $`D`.

It also records which primes divide the fundamental discriminant, feeding the prime-ramification law
in {module -checked}`TauCeti.NumberTheory.Multiquadratic.Quadratic.Ramification`: a prime coprime to
$`2` divides it exactly when it divides $`d`, and $`2` divides it exactly when
$`d \not\equiv 1 (\operatorname{mod}(4))`.

## Main definitions and results

* {forward}`TauCeti.Multiquadratic.fundamentalDiscriminant`: $`d` if
  $`d \equiv 1 (\operatorname{mod}(4))`, else $`4 \cdot d`, with its defining equation
  {forward (full := TauCeti.Multiquadratic.fundamentalDiscriminant_def)}`fundamentalDiscriminant_def`.
* {forward}`TauCeti.Multiquadratic.isFundamentalDiscr_fundamentalDiscriminant`,
  {forward}`TauCeti.Multiquadratic.isFundamentalDiscr_fundamentalDiscriminant_iff`:
  {forward_lean (ns := TauCeti.Multiquadratic)}`fundamentalDiscriminant d` is a fundamental
  discriminant if and only if $`d` is squarefree.
* {forward}`TauCeti.Multiquadratic.fundamentalDiscriminant_injective`,
  {forward}`TauCeti.Multiquadratic.fundamentalDiscriminant_inj`,
  {forward}`TauCeti.Multiquadratic.fundamentalDiscriminant_eq_one_iff`:
  {forward (full := TauCeti.Multiquadratic.fundamentalDiscriminant)}`fundamentalDiscriminant` is
  injective on $`\mathbb{Z}` and takes the value $`1` only at $`1`.
* {forward}`Int.IsFundamentalDiscr.squarefree_ite`,
  {forward}`Int.IsFundamentalDiscr.fundamentalDiscriminant_ite`,
  {forward}`Int.IsFundamentalDiscr.existsUnique_squarefree_fundamentalDiscriminant_eq`,
  {forward}`TauCeti.Multiquadratic.isFundamentalDiscr_iff_exists_squarefree`: every fundamental
  discriminant $`D` equals {forward_lean (ns := TauCeti.Multiquadratic)}`fundamentalDiscriminant d`
  for a unique squarefree $`d`, namely $`D` if $`D \equiv 1 (\operatorname{mod}(4))` and $`D / 4`
  otherwise.
* {forward}`TauCeti.Multiquadratic.squarefreePart_fundamentalDiscriminant`,
  {forward}`Int.IsFundamentalDiscr.fundamentalDiscriminant_squarefreePart`: the squarefree part
  inverts
  {forward (full := TauCeti.Multiquadratic.fundamentalDiscriminant)}`fundamentalDiscriminant` on
  squarefree radicands and on fundamental discriminants.
* {forward}`TauCeti.Multiquadratic.exists_sq_mul_eq_fundamentalDiscriminant`: it equals
  $`c^2 \cdot d` for some $`c \in \{1, 2\}`, so it lies in the square class of $`d`.
* {forward}`TauCeti.Multiquadratic.dvd_fundamentalDiscriminant_iff`: for $`p` coprime to $`2`,
  {forward_lean (ns := TauCeti.Multiquadratic)}`p ∣ fundamentalDiscriminant d ↔ p ∣ d` (the ramified
  odd primes are the divisors of $`d`).
* {forward}`TauCeti.Multiquadratic.two_not_dvd_fundamentalDiscriminant_iff_mod_four_eq_one`:
  $`2 \nmid \operatorname{fundamentalDiscriminant}(d) \leftrightarrow d \equiv 1 (\operatorname{mod}(4))`
  ($`2` is unramified exactly then).
* {forward}`TauCeti.Multiquadratic.fundamentalDiscriminant_ne_zero`: it is nonzero for nonzero $`d`.
* {forward}`TauCeti.Multiquadratic.fundamentalDiscriminant_pos_iff`: it is positive exactly when
  $`d` is.
* {forward}`TauCeti.Multiquadratic.abs_le_abs_fundamentalDiscriminant`:
  {forward_lean (ns := TauCeti.Multiquadratic)}`|d| ≤ |fundamentalDiscriminant d|`.
* {forward}`TauCeti.Multiquadratic.fundamentalDiscriminant_primeDiscriminantRadicand`: a prime
  discriminant is the fundamental discriminant of its own radicand.
* {forward}`TauCeti.Multiquadratic.prod_neg_four_oddPrimeDiscriminant`: for an odd prime $`p`, the
  fundamental discriminant of $`-p^*` factors as $`(-4) \cdot p^*`.
-/

public section

namespace TauCeti.Multiquadratic

/-- The *fundamental discriminant* attached to an integer {lean}`d`: the discriminant of the
quadratic field $`\mathbb{Q}(\sqrt{d})` for squarefree {lean}`d`, namely {lean}`d` when
$`d \equiv 1 (\operatorname{mod}(4))` and $`4 \cdot d` otherwise. -/
def fundamentalDiscriminant (d : ℤ) : ℤ := if d % 4 = 1 then d else 4 * d

@[simp] theorem fundamentalDiscriminant_of_mod_four_eq_one {d : ℤ} (hd : d % 4 = 1) :
    fundamentalDiscriminant d = d := ite_eq_left hd

@[simp] theorem fundamentalDiscriminant_of_mod_four_ne_one {d : ℤ} (hd : d % 4 ≠ 1) :
    fundamentalDiscriminant d = 4 * d := ite_eq_right hd

theorem fundamentalDiscriminant_def (d : ℤ) :
    fundamentalDiscriminant d = if d % 4 = 1 then d else 4 * d := by
  by_cases h : d % 4 = 1
  · rw [ite_eq_left h]; exact fundamentalDiscriminant_of_mod_four_eq_one h
  · rw [ite_eq_right h]; exact fundamentalDiscriminant_of_mod_four_ne_one h

/-- The fundamental discriminant attached to $`1` is $`1`. -/
@[simp] theorem fundamentalDiscriminant_one : fundamentalDiscriminant 1 = 1 := (rfl)

/-- {name}`fundamentalDiscriminant` is injective on all integers: its residue modulo $`4`
distinguishes the $`d \equiv 1 (\operatorname{mod}(4))` branch from the $`4 \cdot d` branch. -/
theorem fundamentalDiscriminant_injective : Function.Injective fundamentalDiscriminant := by
  intro d₁ d₂ h
  rw [fundamentalDiscriminant_def, fundamentalDiscriminant_def] at h
  split_ifs at h <;> omega

/-- {name}`fundamentalDiscriminant` is injective, stated as an equality equivalence for
{tactic}`simp`. -/
@[simp] theorem fundamentalDiscriminant_inj {d₁ d₂ : ℤ} :
    fundamentalDiscriminant d₁ = fundamentalDiscriminant d₂ ↔ d₁ = d₂ :=
  fundamentalDiscriminant_injective.eq_iff

/-- {lean}`fundamentalDiscriminant d = 1` if and only if $`d = 1`. -/
@[simp] theorem fundamentalDiscriminant_eq_one_iff {d : ℤ} :
    fundamentalDiscriminant d = 1 ↔ d = 1 :=
  fundamentalDiscriminant_injective.eq_iff' fundamentalDiscriminant_one

/-- {lean}`fundamentalDiscriminant d` is {lean}`d` or $`4 \cdot d`. Implementation helper for
{forward}`exists_sq_mul_eq_fundamentalDiscriminant`. -/
private theorem fundamentalDiscriminant_eq_self_or_four_mul (d : ℤ) :
    fundamentalDiscriminant d = d ∨ fundamentalDiscriminant d = 4 * d := by
  by_cases h : d % 4 = 1
  · exact Or.inl (fundamentalDiscriminant_of_mod_four_eq_one h)
  · exact Or.inr (fundamentalDiscriminant_of_mod_four_ne_one h)

/-- $`c^2 \cdot d = \operatorname{fundamentalDiscriminant}(d)` for some $`c \in \{1, 2\}`: the
fundamental discriminant differs from {lean}`d` by a nonzero square, so
$`\mathbb{Q}(\sqrt{\operatorname{fundamentalDiscriminant}(d)}) = \mathbb{Q}(\sqrt{d})`. The
$`c = 1 \lor c = 2` restriction is part of the statement, so the multiplier is genuinely a
unit-or-$`2` square (not the vacuous $`c = 0`). -/
theorem exists_sq_mul_eq_fundamentalDiscriminant (d : ℤ) :
    ∃ c : ℤ, (c = 1 ∨ c = 2) ∧ c ^ 2 * d = fundamentalDiscriminant d := by
  rcases fundamentalDiscriminant_eq_self_or_four_mul d with h | h
  · exact ⟨1, Or.inl rfl, by rw [h]; ring⟩
  · exact ⟨2, Or.inr rfl, by rw [h]; ring⟩

/-- {lean}`|d| ≤ |fundamentalDiscriminant d|`: the fundamental discriminant is {lean}`d` or
$`4 \cdot d`. -/
theorem abs_le_abs_fundamentalDiscriminant (d : ℤ) : |d| ≤ |fundamentalDiscriminant d| := by
  rcases fundamentalDiscriminant_eq_self_or_four_mul d with h | h <;> rw [h]
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 4)]
  linarith [abs_nonneg d]

/-- *The fundamental discriminant of a nonzero integer is nonzero*, being a nonzero square
multiple of it. -/
theorem fundamentalDiscriminant_ne_zero {d : ℤ} (hd : d ≠ 0) :
    fundamentalDiscriminant d ≠ 0 := by
  obtain ⟨c, hc, hcd⟩ := exists_sq_mul_eq_fundamentalDiscriminant d
  rw [← hcd]
  exact mul_ne_zero (pow_ne_zero 2 (by rcases hc with rfl | rfl <;> norm_num)) hd

/-- *The fundamental discriminant of {lean}`d` has the sign of {lean}`d`*: it is positive exactly
when {lean}`d` is, being {lean}`d` or $`4 \cdot d`. -/
@[simp] theorem fundamentalDiscriminant_pos_iff {d : ℤ} :
    0 < fundamentalDiscriminant d ↔ 0 < d := by
  rw [fundamentalDiscriminant_def]
  split_ifs <;> omega

/-- *The fundamental discriminant of a squarefree integer is a fundamental discriminant.* When
$`d \equiv 1 (\operatorname{mod}(4))` the value is {lean}`d` itself
($`\equiv 1 (\operatorname{mod}(4))`, squarefree); otherwise $`d \equiv 2` or
$`3 (\operatorname{mod}(4))` (it cannot be $`0 (\operatorname{mod}(4))`, as $`4 = 2^2` would break
squarefreeness) and the value is $`4 \cdot d`. -/
theorem isFundamentalDiscr_fundamentalDiscriminant {d : ℤ} (hd : Squarefree d) :
    Int.IsFundamentalDiscr (fundamentalDiscriminant d) := by
  have h4 := TauCeti.Int.not_four_dvd_of_squarefree hd
  by_cases hmod : d % 4 = 1
  · rw [fundamentalDiscriminant_of_mod_four_eq_one hmod]
    exact Int.isFundamentalDiscr_iff_squarefree.mpr (Or.inl ⟨hmod, hd⟩)
  · rw [fundamentalDiscriminant_of_mod_four_ne_one hmod]
    exact Int.isFundamentalDiscr_four_mul.mpr ⟨hd, by omega⟩

/-- {lean}`fundamentalDiscriminant d` is a fundamental discriminant if and only if {lean}`d` is
squarefree. -/
@[simp] theorem isFundamentalDiscr_fundamentalDiscriminant_iff {d : ℤ} :
    Int.IsFundamentalDiscr (fundamentalDiscriminant d) ↔ Squarefree d := by
  refine ⟨fun hD ↦ ?_, isFundamentalDiscr_fundamentalDiscriminant⟩
  by_cases hmod : d % 4 = 1
  · rw [fundamentalDiscriminant_of_mod_four_eq_one hmod] at hD
    exact ((Int.isFundamentalDiscr_iff_squarefree.mp hD).resolve_right (by omega)).2
  · rw [fundamentalDiscriminant_of_mod_four_ne_one hmod] at hD
    exact (Int.isFundamentalDiscr_four_mul.mp hD).1

/-- The radicand {lean}`if D % 4 = 1 then D else D / 4` of a fundamental discriminant {lean}`D` is
squarefree. -/
theorem _root_.Int.IsFundamentalDiscr.squarefree_ite {D : ℤ} (hD : Int.IsFundamentalDiscr D) :
    Squarefree (if D % 4 = 1 then D else D / 4) := by
  rcases Int.isFundamentalDiscr_iff_squarefree.mp hD with ⟨hmod, hsf⟩ | ⟨hmod, hsf, -⟩
  · rwa [ite_eq_left hmod]
  · rwa [ite_eq_right (by omega)]

/-- Applying {name}`fundamentalDiscriminant` to {lean}`if D % 4 = 1 then D else D / 4` recovers a
fundamental discriminant {lean}`D`. -/
theorem _root_.Int.IsFundamentalDiscr.fundamentalDiscriminant_ite {D : ℤ}
    (hD : Int.IsFundamentalDiscr D) :
    fundamentalDiscriminant (if D % 4 = 1 then D else D / 4) = D := by
  rcases Int.isFundamentalDiscr_iff_squarefree.mp hD with ⟨hmod, -⟩ | ⟨hmod, -, hdiv⟩
  · rw [ite_eq_left hmod, fundamentalDiscriminant_of_mod_four_eq_one hmod]
  · rw [ite_eq_right (by omega), fundamentalDiscriminant_of_mod_four_ne_one (by omega)]
    omega

/-- *Unique squarefree radicand of a fundamental discriminant.* Every fundamental discriminant
{lean}`D` equals {forward_lean}`fundamentalDiscriminant d` for a unique squarefree integer $`d`,
namely {lean}`D` when $`D \equiv 1 (\operatorname{mod}(4))` and $`D / 4` otherwise. -/
theorem _root_.Int.IsFundamentalDiscr.existsUnique_squarefree_fundamentalDiscriminant_eq {D : ℤ}
    (hD : Int.IsFundamentalDiscr D) :
    ∃! d : ℤ, Squarefree d ∧ fundamentalDiscriminant d = D := by
  refine ⟨if D % 4 = 1 then D else D / 4, ⟨hD.squarefree_ite, hD.fundamentalDiscriminant_ite⟩, ?_⟩
  rintro d ⟨-, hd⟩
  exact fundamentalDiscriminant_injective (hd.trans hD.fundamentalDiscriminant_ite.symm)

/-- An integer is a fundamental discriminant if and only if it is
{forward_lean}`fundamentalDiscriminant d` for some squarefree integer $`d`. -/
theorem isFundamentalDiscr_iff_exists_squarefree {D : ℤ} :
    Int.IsFundamentalDiscr D ↔ ∃ d : ℤ, Squarefree d ∧ fundamentalDiscriminant d = D := by
  refine ⟨fun hD ↦ ⟨_, hD.squarefree_ite, hD.fundamentalDiscriminant_ite⟩, ?_⟩
  rintro ⟨d, hd, rfl⟩
  exact isFundamentalDiscr_fundamentalDiscriminant hd

/-- The squarefree part of the fundamental discriminant of a squarefree {lean}`d` is {lean}`d`, the
two differing by the square $`1` or $`4`. -/
@[simp]
theorem squarefreePart_fundamentalDiscriminant {d : ℤ} (hd : Squarefree d) :
    (fundamentalDiscriminant d : ℚ).squarefreePart = d := by
  obtain ⟨c, hc, hcd⟩ := exists_sq_mul_eq_fundamentalDiscriminant d
  refine (Rat.squarefreePart_eq_iff hd).mpr ⟨c, ?_, ?_⟩
  · rcases hc with rfl | rfl <;> norm_num
  · rw [← hcd]
    push_cast
    ring

/-- *A fundamental discriminant is the fundamental discriminant of its squarefree part.* The
squarefree part of {lean}`D` is its unique squarefree radicand, {lean}`D` if
$`D \equiv 1 (\operatorname{mod}(4))` and $`D / 4` otherwise. -/
theorem _root_.Int.IsFundamentalDiscr.fundamentalDiscriminant_squarefreePart {D : ℤ}
    (hD : Int.IsFundamentalDiscr D) : fundamentalDiscriminant (D : ℚ).squarefreePart = D := by
  obtain ⟨d, ⟨hd, rfl⟩, -⟩ := hD.existsUnique_squarefree_fundamentalDiscriminant_eq
  rw [squarefreePart_fundamentalDiscriminant hd]

/-- The squarefree part of a fundamental discriminant {lean}`D` is $`1` exactly when $`D = 1`. -/
theorem _root_.Int.IsFundamentalDiscr.squarefreePart_eq_one_iff {D : ℤ}
    (hD : Int.IsFundamentalDiscr D) : (D : ℚ).squarefreePart = 1 ↔ D = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  rw [← hD.fundamentalDiscriminant_squarefreePart, h]
  exact fundamentalDiscriminant_of_mod_four_eq_one rfl

/-- For {lean}`p` coprime to $`2`, divisibility by {lean}`fundamentalDiscriminant d` is the same as
divisibility by {lean}`d`: the only extra factor in the $`d \not\equiv 1 (\operatorname{mod}(4))`
case is $`4`, which is coprime to {lean}`p`. -/
@[simp] theorem dvd_fundamentalDiscriminant_iff {d p : ℤ} (hp : IsCoprime p 2) :
    p ∣ fundamentalDiscriminant d ↔ p ∣ d := by
  rw [fundamentalDiscriminant_def]
  split_ifs with h
  · exact Iff.rfl
  · -- `p` is coprime to `2`, hence to `4 = 2 * 2`; so `p ∣ 4 * d ↔ p ∣ d`.
    have hp4 : IsCoprime p 4 := by
      have h : IsCoprime p (2 * 2) := hp.mul_right hp
      norm_num at h; exact h
    refine ⟨fun hpd => hp4.dvd_of_dvd_mul_right ?_, fun hpd => hpd.mul_left 4⟩
    rwa [mul_comm] at hpd

/-- The fundamental discriminant is odd exactly when $`d \equiv 1 (\operatorname{mod}(4))`
(otherwise it is $`4d`). Not {attr}`@[simp]`: {name}`Int.two_dvd_ne_zero` already normalises
$`\neg 2 \mid x` to {forward_lean}`x % 2 = 1`, so this $`\neg \mid` left-hand side is not a simp
normal form (it is applied explicitly instead). -/
theorem two_not_dvd_fundamentalDiscriminant_iff_mod_four_eq_one (d : ℤ) :
    ¬ (2 : ℤ) ∣ fundamentalDiscriminant d ↔ d % 4 = 1 := by
  rw [fundamentalDiscriminant_def]; split_ifs with h <;> omega

/-- *A prime discriminant is the fundamental discriminant of its own radicand.* For an odd prime
discriminant this is the congruence $`p^* \equiv 1 (\operatorname{mod}(4))`; for $`-4`, $`8`, $`-8`
it is the factor $`4` removed by {name}`primeDiscriminantRadicand`. So
$`\mathbb{Q}(\sqrt{\operatorname{radicand}(D)})` is the quadratic field of discriminant {lean}`D`.
-/
theorem fundamentalDiscriminant_primeDiscriminantRadicand {D : ℤ} (hD : IsPrimeDiscriminant D) :
    fundamentalDiscriminant (primeDiscriminantRadicand D) = D := by
  rcases isPrimeDiscriminant_iff.mp hD with hev | ⟨p, _hp, hodd, rfl⟩
  · rw [primeDiscriminantRadicand_of_isEvenPrimeDiscriminant hev]
    rcases hev with rfl | rfl | rfl <;> norm_num [fundamentalDiscriminant_def]
  · rw [primeDiscriminantRadicand_oddPrimeDiscriminant hodd,
      fundamentalDiscriminant_of_mod_four_eq_one
        (oddPrimeDiscriminant_mod_four_eq_one_iff.mpr hodd)]

/-- For an odd prime {lean}`p`, the fundamental discriminant $`-4p^*` of $`\mathbb{Q}(\sqrt{-}p^*)`
is the product of the distinct prime discriminants $`-4` and $`p^*`. -/
theorem prod_neg_four_oddPrimeDiscriminant {p : ℕ} (hodd : Odd p) :
    ∏ P ∈ ({-4, oddPrimeDiscriminant p} : Finset ℤ), P =
      fundamentalDiscriminant (-oddPrimeDiscriminant p) := by
  have hmod : oddPrimeDiscriminant p % 4 = 1 := oddPrimeDiscriminant_mod_four_eq_one_iff.2 hodd
  rw [Finset.prod_pair (by omega), fundamentalDiscriminant_of_mod_four_ne_one (by omega)]
  ring

end TauCeti.Multiquadratic
