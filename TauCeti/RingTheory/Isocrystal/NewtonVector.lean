/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Group.Int
public import Mathlib.Algebra.Order.Ring.Rat
public import Mathlib.Data.Fintype.Pi
public import TauCeti.Algebra.Order.BigOperators.Dominance
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Rat.Floor
import Mathlib.Order.Fin.Basic
import Mathlib.Order.Fin.Tuple
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import TauCeti.Algebra.Order.Floor.Ring
import scripts.DocRoles

set_option doc.verso true

/-!
# Newton vectors of $`\operatorname{GL}_n` and the admissible set $`B(\operatorname{GL}_n, \mu)`

By the Dieudonné–Manin classification, an isocrystal of height $`n` over an algebraically closed
field of characteristic $`p` is determined up to isomorphism by its _Newton vector_: the decreasing
list $`\nu = (\nu_0 \ge \nu_1 \ge \cdots \ge \nu_{n-1})` of its rational slopes, counted with
multiplicity. A slope $`\lambda` occurs with a multiplicity $`m` such that
$`m \lambda \in \mathbb{Z}`, since the simple isocrystal of slope $`r / s` in lowest terms has
height $`s`. This identifies the set $`B(\operatorname{GL}_n)` of $`\sigma`-conjugacy classes of
$`\operatorname{GL}_n(L)` with the set of such vectors; under it, the Kottwitz invariant is the
total slope.

This file develops the combinatorics of these vectors that the Newton stratification uses. It
builds on the dominance order and the pairing with $`2\rho` of
{module}`TauCeti.Algebra.Order.BigOperators.Dominance`.

* The pairing $`\langle2\rho, \nu\rangle = \sum_{i < j} (\nu_i - \nu_j)` with the sum of the
  positive roots of $`\operatorname{GL}_n` ({name}`TauCeti.twoRhoPairing`). For the Newton vector
  $`\nu_b` of a Newton stratum of a Shimura variety of PEL type, $`d_b = \langle2\rho, \nu_b\rangle`
  is the dimension of its central leaves.
* The order $`\nu \preccurlyeq \nu'` on Newton vectors is the dominance order
  {name}`TauCeti.Dominates` of $`\nu` and $`\nu'`: equal totals, and leading partial sums of
  $`\nu` at most those of $`\nu'`. The pairing with $`2\rho` is monotone
  ({name}`TauCeti.Dominates.twoRhoPairing_le`) and strictly monotone
  ({name}`TauCeti.Dominates.twoRhoPairing_lt`) for it.
* For an integral vector $`\mu`, {forward_lean}`TauCeti.admissibleNewtonVectors μ` consists of the
  Newton vectors $`\nu \preccurlyeq \mu`, that is {name}`TauCeti.Dominates` of $`\nu` and $`\mu`.
  The vector $`\mu` is used in its given order: when $`\mu` is decreasing, the dominant
  representative of an integral cocharacter, this is the admissible set
  $`B(\operatorname{GL}_n, \mu)`; for other $`\mu` it is only the set of Newton vectors dominated by
  $`\mu`. It is finite for every $`\mu` ({forward}`TauCeti.finite_admissibleNewtonVectors`): its
  slopes lie between the last and the first coordinates of $`\mu`, and have denominators dividing
  $`n!`. When $`\mu` is decreasing it is itself the largest element of
  $`B(\operatorname{GL}_n, \mu)`, the ordinary class. Every Newton vector
  $`\nu \preccurlyeq \mu` has $`\langle2\rho, \nu\rangle \le \langle2\rho, \mu\rangle`
  ({name}`TauCeti.Dominates.twoRhoPairing_le`), and in a product of general linear groups the sums
  of these pairings agree only for $`\nu = \mu`
  ({forward}`TauCeti.sum_twoRhoPairing_eq_sum_twoRhoPairing_intCast_iff`).

Reversing the order of the slopes and changing their signs, $`\nu \mapsto (-\nu_{n-1-i})_i`, maps
Newton vectors to Newton vectors and is an involution
({forward}`TauCeti.isNewtonVector_neg_comp_rev_iff`). It preserves and reflects the dominance order,
so it maps the set of Newton vectors $`\nu \preccurlyeq \mu` onto the set of Newton vectors
$`\nu \preccurlyeq \mu'` with $`\mu' = (-\mu_{n-1-i})_i`
({forward}`TauCeti.neg_comp_rev_mem_admissibleNewtonVectors_iff`).

For instance $`B(\operatorname{GL}_2, (1, 0))` consists of the ordinary vector $`(1, 0)` and the
basic vector $`(1/2, 1/2)` ({forward}`TauCeti.admissibleNewtonVectors_one_zero`), with pairings $`1`
and $`0`; the vector $`(1/2, 0)` is not a Newton vector, since the slope $`1/2` would occur only
once.

## Main definitions

* {forward_lean}`TauCeti.IsNewtonVector ν`: $`\nu` is decreasing and each slope $`\lambda` of
  multiplicity $`m` has $`m \lambda \in \mathbb{Z}`.
* {forward_lean}`TauCeti.admissibleNewtonVectors μ`: the Newton vectors $`\nu \preccurlyeq \mu` for
  an integral vector $`\mu`; for decreasing $`\mu` this is $`B(\operatorname{GL}_n, \mu)`.

## Main results

* {forward}`TauCeti.IsNewtonVector.exists_int_factorial_mul_eq`: $`n! \nu_i` is an integer.
* {forward}`TauCeti.IsNewtonVector.exists_int_eq_of_card_eq_one`: a slope of multiplicity one is an
  integer.
* {forward}`TauCeti.IsNewtonVector.neg_comp_rev`,
  {forward}`TauCeti.isNewtonVector_neg_comp_rev_iff`: reversal with a change of sign preserves
  Newton vectors, and is an involution.
* {forward}`TauCeti.neg_comp_rev_mem_admissibleNewtonVectors_iff`: reversal with a change of sign
  identifies the Newton vectors dominated by $`\mu` with those dominated by the reversed negative.
* {forward}`TauCeti.const_mem_admissibleNewtonVectors_iff`: for decreasing $`\mu`, the constant
  vector $`(c, \ldots, c)` lies in the admissible set exactly when $`n c` is the total of $`\mu`.
* {forward}`TauCeti.dominates_const_of_mem_admissibleNewtonVectors`: if $`n c` is the total of
  $`\mu`, then $`(c, \ldots, c)` lies below every member of the admissible set.
* {forward}`TauCeti.existsUnique_const_mem_admissibleNewtonVectors`: for $`n \ne 0` and decreasing
  $`\mu`, exactly one constant vector lies in the admissible set.
* {forward}`TauCeti.finite_admissibleNewtonVectors`: for every integral vector $`\mu`, the Newton
  vectors $`\nu \preccurlyeq \mu` form a finite set; for decreasing $`\mu` this is
  $`B(\operatorname{GL}_n, \mu)`.
* {forward}`TauCeti.sum_twoRhoPairing_eq_sum_twoRhoPairing_intCast_iff`: for Newton vectors
  $`\nu_w \preccurlyeq \mu_w`, the sums of the pairings with $`2\rho` of $`\nu` and of $`\mu` agree
  only for $`\nu = \mu`; for decreasing $`\mu_w` these are the families in
  $`\prod_w B(\operatorname{GL}_n, \mu_w)`.
* {forward}`TauCeti.admissibleNewtonVectors_one_zero`:
  $`B(\operatorname{GL}_2, (1, 0)) = \{(1, 0), (1/2, 1/2)\}`.

## References

* R. E. Kottwitz, _Isocrystals with additional structure_, Compositio Math. 56 (1985), §§4–6.
* M. Rapoport and M. Richartz, *On the classification and specialization of F-isocrystals with
  additional structure*, Compositio Math. 103 (1996), §§1–2.
* A. Caraiani and P. Scholze, *On the generic part of the cohomology of compact unitary Shimura
  varieties*, Ann. of Math. 186 (2017), §3.1.
-/

public section

open Finset

namespace TauCeti

variable {n : ℕ}

/-! ### Newton vectors -/

/-- {lean}`ν` is a *Newton vector*: the slope vector of an isocrystal of height {lean}`n`. Its
coordinates decrease, and each slope $`\lambda = \nu_i`, occurring with multiplicity $`m`, satisfies
$`m \lambda \in \mathbb{Z}`. -/
structure IsNewtonVector (ν : Fin n → ℚ) : Prop where
  /-- The slopes are listed in decreasing order. -/
  antitone : Antitone ν
  /-- A slope $`\lambda` of multiplicity $`m` has $`m \lambda \in \mathbb{Z}`. -/
  exists_int_card_mul_eq : ∀ i, ∃ z : ℤ, (#{j | ν j = ν i} : ℚ) * ν i = z

/-- A decreasing integral vector is a Newton vector. -/
theorem isNewtonVector_intCast {μ : Fin n → ℤ} (hμ : Antitone μ) :
    IsNewtonVector fun i ↦ (μ i : ℚ) := by
  refine ⟨fun i j hij ↦ Int.cast_le.mpr (hμ hij), fun i ↦ ?_⟩
  exact ⟨#{j | (μ j : ℚ) = μ i} * μ i, by simp⟩

/-- A constant vector $`(c, \ldots, c)` of height {lean}`n` is a Newton vector exactly when
$`n c \in \mathbb{Z}`. These are the basic Newton vectors. -/
theorem isNewtonVector_const_iff {c : ℚ} :
    IsNewtonVector (fun _ : Fin n ↦ c) ↔ ∃ z : ℤ, n * c = z := by
  refine ⟨fun h ↦ ?_, fun ⟨z, hz⟩ ↦ ⟨fun _ _ _ ↦ le_rfl, fun _ ↦ ⟨z, by simpa using hz⟩⟩⟩
  rcases n with _ | n
  · exact ⟨0, by simp⟩
  · simpa using h.exists_int_card_mul_eq 0

/-- *Denominators of slopes.* The coordinates of a Newton vector of height {lean}`n` become integers
after multiplication by $`n!`. -/
theorem IsNewtonVector.exists_int_factorial_mul_eq {ν : Fin n → ℚ} (hν : IsNewtonVector ν)
    (i : Fin n) : ∃ z : ℤ, (n.factorial : ℚ) * ν i = z := by
  obtain ⟨z, hz⟩ := hν.exists_int_card_mul_eq i
  have hpos : 0 < #{j | ν j = ν i} := card_pos.mpr ⟨i, by simp⟩
  obtain ⟨c, hc⟩ := Nat.dvd_factorial hpos (card_le_univ _ |>.trans (Fintype.card_fin n).le)
  exact ⟨c * z, by rw [hc]; push_cast; rw [mul_comm (#_ : ℚ), mul_assoc, hz]⟩

/-- A slope of multiplicity one is an integer. -/
theorem IsNewtonVector.exists_int_eq_of_card_eq_one {ν : Fin n → ℚ} (hν : IsNewtonVector ν)
    {i : Fin n} (h : #{j | ν j = ν i} = 1) : ∃ z : ℤ, ν i = z := by
  simpa [h] using hν.exists_int_card_mul_eq i

/-! ### The admissible set -/

/-- The Newton vectors $`\nu` dominated by an integral vector {lean}`μ`, $`\nu \preccurlyeq \mu`
({name}`TauCeti.Dominates` of $`\nu` and {lean}`μ`), that is with the same total slope as
{lean}`μ` and leading partial sums at most those of {lean}`μ`. The vector {lean}`μ` is not
sorted. When {lean}`μ` is decreasing, the dominant representative of an integral cocharacter,
this is the *admissible set* $`B(\operatorname{GL}_n, \mu)`: the set of Newton vectors of the
{lean}`μ`-admissible classes in $`B(\operatorname{GL}_n)`. For other {lean}`μ` it is only the set
of Newton vectors dominated by {lean}`μ`. -/
def admissibleNewtonVectors (μ : Fin n → ℤ) : Set (Fin n → ℚ) :=
  {ν | IsNewtonVector ν ∧ Dominates ν fun i ↦ (μ i : ℚ)}

/-- Membership in {lean}`TauCeti.admissibleNewtonVectors μ`: a Newton vector {lean}`ν` with
$`\nu \preccurlyeq \mu`.
-/
@[simp]
theorem mem_admissibleNewtonVectors {μ : Fin n → ℤ} {ν : Fin n → ℚ} :
    ν ∈ admissibleNewtonVectors μ ↔ IsNewtonVector ν ∧ Dominates ν fun i ↦ (μ i : ℚ) :=
  Iff.rfl

/-- A decreasing integral cocharacter lies in its own admissible set: it is the ordinary class. -/
theorem intCast_mem_admissibleNewtonVectors {μ : Fin n → ℤ} (hμ : Antitone μ) :
    (fun i ↦ (μ i : ℚ)) ∈ admissibleNewtonVectors μ :=
  ⟨isNewtonVector_intCast hμ, Dominates.refl _⟩

/-- *The basic Newton vector.* For a decreasing integral vector {lean}`μ`, the constant vector
$`(c, \ldots, c)` is a Newton vector dominated by {lean}`μ` exactly when $`n c` is the total of
{lean}`μ`. -/
theorem const_mem_admissibleNewtonVectors_iff {μ : Fin n → ℤ} (hμ : Antitone μ) {c : ℚ} :
    (fun _ : Fin n ↦ c) ∈ admissibleNewtonVectors μ ↔ n * c = ((∑ i, μ i : ℤ) : ℚ) := by
  have hμ' : Antitone fun i ↦ (μ i : ℚ) := fun _ _ hij ↦ Int.cast_le.mpr (hμ hij)
  rw [mem_admissibleNewtonVectors, dominates_const_iff_nsmul_eq_sum hμ', nsmul_eq_mul,
    Int.cast_sum, isNewtonVector_const_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨∑ i, μ i, by simpa using h⟩, h⟩⟩

/-- *The basic Newton vector is the minimum of the admissible set.* If $`n c` is the total of
{lean}`μ`, then the constant vector $`(c, \ldots, c)` lies below every member of
{lean}`TauCeti.admissibleNewtonVectors μ` in the Newton order. For decreasing {lean}`μ` it is itself
a member ({name}`TauCeti.const_mem_admissibleNewtonVectors_iff`). -/
theorem dominates_const_of_mem_admissibleNewtonVectors {μ : Fin n → ℤ} {ν : Fin n → ℚ}
    (hν : ν ∈ admissibleNewtonVectors μ) {c : ℚ} (hc : n * c = ((∑ i, μ i : ℤ) : ℚ)) :
    Dominates (fun _ : Fin n ↦ c) ν := by
  obtain ⟨hN, hdom⟩ := mem_admissibleNewtonVectors.mp hν
  rw [dominates_const_iff_nsmul_eq_sum hN.antitone, nsmul_eq_mul, hc, Int.cast_sum]
  exact (dominates_def.mp hdom).1

/-- *The unique constant admissible Newton vector.* If $`n \ne 0` and {lean}`μ` is a decreasing
integral vector, exactly one constant vector lies in {lean}`TauCeti.admissibleNewtonVectors μ`. Its
entry $`c` is determined by {name}`TauCeti.const_mem_admissibleNewtonVectors_iff`. -/
theorem existsUnique_const_mem_admissibleNewtonVectors {μ : Fin n → ℤ} (hn : n ≠ 0)
    (hμ : Antitone μ) : ∃! c : ℚ, (fun _ : Fin n ↦ c) ∈ admissibleNewtonVectors μ := by
  have hn' : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  refine ⟨((∑ i, μ i : ℤ) : ℚ) / n, ?_, fun c hc ↦ ?_⟩
  · exact (const_mem_admissibleNewtonVectors_iff hμ).mpr (mul_div_cancel₀ _ hn')
  · rw [eq_div_iff hn', mul_comm]
    exact (const_mem_admissibleNewtonVectors_iff hμ).mp hc

/-- *Finiteness of the admissible set.* For every integral vector {lean}`μ`, the set of Newton
vectors $`\nu \preccurlyeq \mu` is finite: their coordinates lie between the last and the first
coordinates of {lean}`μ`, and in $`(1 / n!) \mathbb{Z}`. For decreasing {lean}`μ` this is the
admissible set $`B(\operatorname{GL}_n, \mu)`. -/
theorem finite_admissibleNewtonVectors (μ : Fin n → ℤ) : (admissibleNewtonVectors μ).Finite := by
  rcases n with _ | n
  · exact Set.toFinite _
  refine (Set.Finite.pi (t := fun _ ↦ {q : ℚ | q ∈ Set.Icc (μ (Fin.last n) : ℚ) (μ 0) ∧
      ∃ m : ℤ, ((n + 1).factorial : ℚ) * q = m}) fun _ ↦
    finite_setOf_mem_Icc_natCast_mul_eq_intCast (Nat.factorial_ne_zero _) _ _).subset ?_
  rintro ν ⟨hν, hdom⟩ i -
  exact ⟨⟨hdom.apply_last_le_apply hν.antitone i, hdom.apply_le_apply_zero hν.antitone i⟩,
    hν.exists_int_factorial_mul_eq i⟩

/-- *The ordinary class in a product of general linear groups.* Let $`\nu = (\nu_w)_w` be a finite
family of Newton vectors with $`\nu_w \preccurlyeq \mu_w` for every $`w`. Then
$`\sum_w \langle2\rho, \nu_w\rangle = \sum_w \langle2\rho, \mu_w\rangle` only for $`\nu_w = \mu_w`
for every $`w`. Since each $`\langle2\rho, \nu_w\rangle \le \langle2\rho, \mu_w\rangle`
({name}`TauCeti.Dominates.twoRhoPairing_le`), for decreasing $`\mu_w` and the group
$`\prod_w \operatorname{GL}_n` this says that the ordinary class is the only admissible class whose
dimension $`d_b` attains the maximum. -/
theorem sum_twoRhoPairing_eq_sum_twoRhoPairing_intCast_iff {W : Type*} [Fintype W]
    {μ : W → Fin n → ℤ} {ν : W → Fin n → ℚ} (hν : ∀ w, ν w ∈ admissibleNewtonVectors (μ w)) :
    ∑ w, twoRhoPairing (ν w) = ∑ w, twoRhoPairing (fun i ↦ (μ w i : ℚ)) ↔
      ν = fun w i ↦ (μ w i : ℚ) :=
  sum_twoRhoPairing_eq_sum_twoRhoPairing_iff fun w ↦ (hν w).2

/-- *$`B(\operatorname{GL}_2, (1, 0))`.* The admissible set of the cocharacter $`(1, 0)` of
$`\operatorname{GL}_2` consists of the ordinary vector $`(1, 0)` and the basic vector $`(1/2, 1/2)`.
-/
theorem admissibleNewtonVectors_one_zero :
    admissibleNewtonVectors ![1, 0] = {![1, 0], ![1 / 2, 1 / 2]} := by
  ext ν
  simp only [mem_admissibleNewtonVectors, dominates_iff_fin_two, Set.mem_insert_iff,
    Set.mem_singleton_iff, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_one, Int.cast_zero]
  constructor
  · rintro ⟨hN, htot, h₀⟩
    have h₁₀ : ν 1 ≤ ν 0 := hN.antitone (Fin.zero_le 1)
    by_cases heq : ν 0 = ν 1
    · -- equal slopes: the basic vector
      right
      ext i
      fin_cases i <;> simp <;> linarith
    · -- distinct slopes: each occurs once, so is an integer, which forces `(1, 0)`
      left
      obtain ⟨z, hz⟩ := hN.exists_int_eq_of_card_eq_one (i := 0)
        (card_eq_one.mpr ⟨0, by ext j; fin_cases j <;> simp [Ne.symm heq]⟩)
      have hz₁ : z ≤ 1 := by exact_mod_cast hz ▸ h₀
      have hz₀ : 0 < z := by exact_mod_cast (show (0 : ℚ) < z by linarith)
      have hν₀ : ν 0 = 1 := by rw [hz, show z = 1 by omega, Int.cast_one]
      ext i
      fin_cases i <;> simp <;> linarith
  · rintro (rfl | rfl)
    · refine ⟨?_, by norm_num, by norm_num⟩
      have : (![1, 0] : Fin 2 → ℚ) = fun i ↦ ((![1, 0] : Fin 2 → ℤ) i : ℚ) := by
        ext i; fin_cases i <;> simp
      rw [this]
      exact isNewtonVector_intCast (by simp [antitone_vecCons])
    · refine ⟨?_, by norm_num, by norm_num⟩
      have : (![1 / 2, 1 / 2] : Fin 2 → ℚ) = fun _ ↦ 1 / 2 := by
        ext i; fin_cases i <;> simp
      rw [this, isNewtonVector_const_iff]
      exact ⟨1, by norm_num⟩

/-! ### Reversal with a change of sign -/

/-- *Reversal with a change of sign preserves Newton vectors.* If {lean}`ν` is a Newton vector, then
so is $`i \mapsto -\nu (n - 1 - i)`: the slopes decrease again, and the multiplicity of each slope
is unchanged. -/
theorem IsNewtonVector.neg_comp_rev {ν : Fin n → ℚ} (hν : IsNewtonVector ν) :
    IsNewtonVector fun i ↦ -ν i.rev := by
  refine ⟨fun i j hij ↦ neg_le_neg (hν.antitone (Fin.rev_anti hij)), fun i ↦ ?_⟩
  obtain ⟨z, hz⟩ := hν.exists_int_card_mul_eq i.rev
  -- the reversal matches the indices of the slope `-ν i.rev` with those of the slope `ν i.rev`
  have hcard : #{j : Fin n | -ν j.rev = -ν i.rev} = #{j | ν j = ν i.rev} :=
    card_equiv Fin.revPerm fun j ↦ by simp
  have h2 : (#{j : Fin n | -ν j.rev = -ν i.rev} : ℚ) * ν i.rev = z := by
    rw [hcard]
    exact hz
  refine ⟨-z, ?_⟩
  -- state the goal with the reversed negative written out, so that `rw` finds the multiplicity
  show (#{j : Fin n | -ν j.rev = -ν i.rev} : ℚ) * -ν i.rev = ((-z : ℤ) : ℚ)
  rw [Int.cast_neg, mul_neg, h2]

/-- Reversal with a change of sign is an involution that preserves and reflects Newton vectors:
{lean}`ν` is a Newton vector exactly when $`i \mapsto -\nu (n - 1 - i)` is. -/
theorem isNewtonVector_neg_comp_rev_iff {ν : Fin n → ℚ} :
    IsNewtonVector (fun i ↦ -ν i.rev) ↔ IsNewtonVector ν :=
  ⟨fun h ↦ by simpa only [neg_neg, Fin.rev_rev] using h.neg_comp_rev,
    IsNewtonVector.neg_comp_rev⟩

/-- *Reversal with a change of sign transports the admissible set.* A vector {lean}`ν` is a Newton
vector dominated by {lean}`μ` exactly when $`i \mapsto -\nu (n - 1 - i)` is a Newton vector
dominated by $`i \mapsto -\mu (n - 1 - i)`. -/
theorem neg_comp_rev_mem_admissibleNewtonVectors_iff {μ : Fin n → ℤ} {ν : Fin n → ℚ} :
    (fun i ↦ -ν i.rev) ∈ admissibleNewtonVectors (fun i ↦ -μ i.rev) ↔
      ν ∈ admissibleNewtonVectors μ := by
  rw [mem_admissibleNewtonVectors, mem_admissibleNewtonVectors]
  exact and_congr isNewtonVector_neg_comp_rev_iff
    (by simpa only [Int.cast_neg] using
      dominates_neg_comp_rev_iff (a := ν) (g := fun i ↦ (μ i : ℚ)))

end TauCeti
