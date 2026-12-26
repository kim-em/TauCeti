/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Nat.Even
public import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Fin
import TauCeti.Algebra.BigOperators.Finset.Range
import scripts.DocRoles

set_option doc.verso true

/-!
# Admissible triples of spins

The tensor product of the irreducible representations of $`\operatorname{SU}(2)` of spins $`j_1` and
$`j_2` decomposes, without multiplicity, into the irreducible representations of the spins
$`j = j_1 + j_2 - k`, $`k = 0, 1, \ldots, \min(2j_1, 2j_2)`. The same fusion rule holds for the
finite-dimensional type-1 modules of $`U_q(sl_2)` at a generic parameter $`q`. This file defines the
admissible triples $`(j_1, j_2, j)` of this fusion rule and the elementary facts about them.

Spins are encoded by their doubles: the spin $`j = d / 2` is given by $`d : \mathbb{N}`, which is
also the highest weight of the representation of spin $`j`.

## Main definitions

* {forward_lean}`TauCeti.SU2.IsTriad d₁ d₂ d`: the spins $`(d_1 / 2, d_2 / 2, d / 2)` form an
  admissible triple, that is $`d = d_1 + d_2 - 2k` for some $`k \le \min d_1 d_2`.
* {forward}`TauCeti.SU2.IsTriad.index`: the index $`k = (d_1 + d_2 - d) / 2` of an admissible
  triple.

## Main results

* {forward}`TauCeti.SU2.isTriad_iff`: the admissible triples are those satisfying the triangle
  inequalities $`|j_1 - j_2| \le j \le j_1 + j_2` with $`j_1 + j_2 + j` an integer \[Edmonds,
  (3.1.5)\].
* {forward}`TauCeti.SU2.isTriad_iff_mod_two`: the same with the parity as a remainder, for
  {tactic}`omega`.
* {forward}`TauCeti.SU2.IsTriad.exists_eq_add`, {forward}`TauCeti.SU2.isTriad_add_add`: the
  admissible triples are the triples $`(x + y, x + z, y + z)` of natural numbers (triangle
  coordinates).
* {forward}`TauCeti.SU2.isTriad_comm`, {forward}`TauCeti.SU2.isTriad_rotate`: admissibility is
  invariant under permutations of the three spins.
* {forward}`TauCeti.SU2.sum_fin_sub_two_mul_eq_sum_range`: a sum over the indices
  $`k \le \min d_1 d_2` as a sum over the admissible $`d`.
* {forward}`TauCeti.SU2.sum_isTriad_succ`: the dimension count
  $`\Sigma_j (2j + 1) = (2j_1 + 1)(2j_2 + 1)` over the admissible $`j`.

## References

* \[Edmonds\] A. R. Edmonds, _Angular Momentum in Quantum Mechanics_, Princeton University Press,
  1957, §3.1. Equation numbers refer to the 1957 printing.
* NIST Digital Library of Mathematical Functions, §34.2, {url}`https://dlmf.nist.gov/34.2`.

The name {forward (full := TauCeti.SU2.IsTriad)}`IsTriad` and the encoding by doubled spins follow
the prior formalization lean-SFVK of B. J. Braams ({url}`https://github.com/bjbraams/lean-SFVK`,
Apache-2.0), file SFVK/ClebschGordan/Basic/Coefficients.lean.
-/

public section

namespace TauCeti.SU2

open Finset

/-- *Admissible triple* \[Edmonds, (3.1.5)\]; DLMF §34.2: the spin $`d / 2` occurs in the tensor
product of the representations of spins $`d_1 / 2` and $`d_2 / 2`, that is $`d = d_1 + d_2 - 2k` for
some $`k \le \min d_1 d_2`. By {forward}`isTriad_iff`, these are the triples satisfying the triangle
inequalities $`|j_1 - j_2| \le j \le j_1 + j_2` with $`j_1 + j_2 + j` an integer. -/
def IsTriad (d₁ d₂ d : ℕ) : Prop :=
  ∃ k : Fin (min d₁ d₂ + 1), d₁ + d₂ - 2 * (k : ℕ) = d

/-- Definitional characterization of {name}`IsTriad`. -/
theorem isTriad_def {d₁ d₂ d : ℕ} :
    IsTriad d₁ d₂ d ↔ ∃ k : Fin (min d₁ d₂ + 1), d₁ + d₂ - 2 * (k : ℕ) = d := Iff.rfl

instance (d₁ d₂ : ℕ) : DecidablePred (IsTriad d₁ d₂) :=
  fun _ ↦ decidable_of_iff _ isTriad_def.symm

/-- *Triangle and parity characterization* of admissible triples \[Edmonds, (3.1.5)\]. -/
theorem isTriad_iff {d₁ d₂ d : ℕ} :
    IsTriad d₁ d₂ d ↔ d ≤ d₁ + d₂ ∧ d₁ ≤ d₂ + d ∧ d₂ ≤ d₁ + d ∧ Even (d₁ + d₂ + d) := by
  rw [Nat.even_iff]
  constructor
  · rintro ⟨k, rfl⟩
    have := k.isLt
    omega
  · rintro ⟨_, _, _, _⟩
    exact ⟨⟨(d₁ + d₂ - d) / 2, by omega⟩, by dsimp only; omega⟩

/-- The characterization {name}`isTriad_iff` with the parity written as a remainder, the form in
which {tactic}`omega` uses it. -/
theorem isTriad_iff_mod_two {d₁ d₂ d : ℕ} :
    IsTriad d₁ d₂ d ↔ d ≤ d₁ + d₂ ∧ d₁ ≤ d₂ + d ∧ d₂ ≤ d₁ + d ∧ (d₁ + d₂ + d) % 2 = 0 := by
  rw [isTriad_iff, Nat.even_iff]

/-- Every triple $`(x + y, x + z, y + z)` is admissible. -/
theorem isTriad_add_add (x y z : ℕ) : IsTriad (x + y) (x + z) (y + z) :=
  isTriad_iff_mod_two.2 ⟨by omega, by omega, by omega, by omega⟩

/-- *Triangle coordinates*: an admissible triple of doubled spins is $`(x + y, x + z, y + z)`,
with $`x = j_1 + j_2 - j`, $`y = j_1 - j_2 + j` and $`z = -j_1 + j_2 + j`. -/
theorem IsTriad.exists_eq_add {a b e : ℕ} (h : IsTriad a b e) :
    ∃ x y z, a = x + y ∧ b = x + z ∧ e = y + z := by
  have := isTriad_iff_mod_two.1 h
  exact ⟨(a + b - e) / 2, (a + e - b) / 2, (b + e - a) / 2, by omega, by omega, by omega⟩

/-- Admissibility is symmetric in the first two spins. -/
theorem isTriad_comm (d₁ d₂ d : ℕ) : IsTriad d₁ d₂ d ↔ IsTriad d₂ d₁ d := by
  simp only [isTriad_iff, Nat.even_iff]
  omega

/-- Admissibility is invariant under the cyclic permutation of the three spins. -/
theorem isTriad_rotate (d₁ d₂ d : ℕ) : IsTriad d₁ d₂ d ↔ IsTriad d₂ d d₁ := by
  simp only [isTriad_iff, Nat.even_iff]
  omega

/-- The spin of an admissible triple is at most the sum of the other two. -/
theorem IsTriad.le_add {d₁ d₂ d : ℕ} (h : IsTriad d₁ d₂ d) : d ≤ d₁ + d₂ := by
  rcases h with ⟨_, rfl⟩
  omega

/-- Raising an inadmissible spin by $`1` keeps it inadmissible, except across the lower end of the
range $`|j_1 - j_2| \le j`, where the next spin is $`|j_1 - j_2|`. -/
theorem not_isTriad_add_two_or_eq_of_not_isTriad {d₁ d₂ d : ℕ} (h : ¬IsTriad d₁ d₂ d) :
    ¬IsTriad d₁ d₂ (d + 2) ∨ d₂ = d₁ + d + 2 ∨ d₁ = d₂ + d + 2 := by
  simp only [isTriad_iff_mod_two, not_and_or, not_le] at h ⊢
  omega

/-- Lowering an inadmissible spin by $`1` keeps it inadmissible, except across the upper end of the
range $`j \le j_1 + j_2`, where the next spin is $`j_1 + j_2`. -/
theorem not_isTriad_or_eq_add_of_not_isTriad_add_two {d₁ d₂ d : ℕ} (h : ¬IsTriad d₁ d₂ (d + 2)) :
    ¬IsTriad d₁ d₂ d ∨ d = d₁ + d₂ := by
  simp only [isTriad_iff_mod_two, not_and_or, not_le] at h ⊢
  omega

/-- The sum of the spins of an admissible triple is an integer. -/
theorem IsTriad.even {d₁ d₂ d : ℕ} (h : IsTriad d₁ d₂ d) : Even (d₁ + d₂ + d) :=
  (isTriad_iff.1 h).2.2.2

/-- The index $`k \le \min d_1 d_2` with $`d = d_1 + d_2 - 2k` of an admissible triple, computed
explicitly as $`(d_1 + d_2 - d) / 2`. -/
def IsTriad.index {d₁ d₂ d : ℕ} (h : IsTriad d₁ d₂ d) : Fin (min d₁ d₂ + 1) :=
  ⟨(d₁ + d₂ - d) / 2, by rcases h with ⟨k, rfl⟩; have := k.isLt; omega⟩

/-- The underlying natural number of {lean}`h.index` is $`(d_1 + d_2 - d) / 2`. -/
theorem IsTriad.val_index {d₁ d₂ d : ℕ} (h : IsTriad d₁ d₂ d) :
    (h.index : ℕ) = (d₁ + d₂ - d) / 2 := (rfl)

/-- The index of an admissible triple recovers its third spin. -/
@[simp] theorem IsTriad.sub_two_mul_index {d₁ d₂ d : ℕ} (h : IsTriad d₁ d₂ d) :
    d₁ + d₂ - 2 * (h.index : ℕ) = d := by
  rcases h with ⟨k, rfl⟩; have := k.isLt; simp only [index]; omega

/-- Uniqueness of the index of an admissible triple. -/
theorem IsTriad.index_eq_of_eq {d₁ d₂ d : ℕ} (h : IsTriad d₁ d₂ d)
    {k : Fin (min d₁ d₂ + 1)} (hk : d₁ + d₂ - 2 * (k : ℕ) = d) : h.index = k := by
  ext; have := k.isLt; simp only [index, ← hk]; omega

/-- {lean}`h.index = k` holds exactly when $`d_1 + d_2 - 2k = d`. -/
@[simp] theorem IsTriad.index_eq_iff {d₁ d₂ d : ℕ} (h : IsTriad d₁ d₂ d)
    (k : Fin (min d₁ d₂ + 1)) : h.index = k ↔ d₁ + d₂ - 2 * (k : ℕ) = d :=
  ⟨fun hk ↦ hk ▸ h.sub_two_mul_index, h.index_eq_of_eq⟩

/-- Every index {lean}`k ≤ min d₁ d₂` gives an admissible triple. -/
theorem isTriad_sub_two_mul {d₁ d₂ : ℕ} (k : Fin (min d₁ d₂ + 1)) :
    IsTriad d₁ d₂ (d₁ + d₂ - 2 * (k : ℕ)) := ⟨k, rfl⟩

/-- The index of $`d_1 + d_2 - 2k` is {lean}`k`. -/
@[simp] theorem IsTriad.index_sub_two_mul {d₁ d₂ : ℕ} (k : Fin (min d₁ d₂ + 1)) :
    (isTriad_sub_two_mul k).index = k :=
  (isTriad_sub_two_mul k).index_eq_of_eq rfl

/-- The stretched triple $`(j_1, j_2, j_1 + j_2)` ($`k = 0`) is always admissible. -/
theorem isTriad_add (d₁ d₂ : ℕ) : IsTriad d₁ d₂ (d₁ + d₂) := ⟨0, by simp⟩

/-- Coupling spin $`0` on the left gives the second spin only. -/
@[simp] theorem isTriad_zero_left {d₂ d : ℕ} : IsTriad 0 d₂ d ↔ d = d₂ :=
  ⟨by rintro ⟨k, rfl⟩; have := k.isLt; omega, fun h ↦ h ▸ ⟨0, by simp⟩⟩

/-- Coupling spin $`0` on the right gives the first spin only. -/
@[simp] theorem isTriad_zero_right {d₁ d : ℕ} : IsTriad d₁ 0 d ↔ d = d₁ :=
  ⟨by rintro ⟨k, rfl⟩; have := k.isLt; omega, fun h ↦ h ▸ ⟨0, by simp⟩⟩

/-- Reindexing a sum over the indices $`k` of type {lean}`Fin (min d₁ d₂ + 1)` as a sum over the
spins {forward_lean}`d ∈ Finset.range (d₁ + d₂ + 1)` when {lean}`g` vanishes off the admissible
$`d`. -/
theorem sum_fin_sub_two_mul_eq_sum_range {M : Type*} [AddCommMonoid M] (d₁ d₂ : ℕ) (g : ℕ → M)
    (hg : ∀ d, ¬IsTriad d₁ d₂ d → g d = 0) :
    ∑ k : Fin (min d₁ d₂ + 1), g (d₁ + d₂ - 2 * (k : ℕ)) = ∑ d ∈ range (d₁ + d₂ + 1), g d := by
  trans ∑ d ∈ (range (d₁ + d₂ + 1)).filter (IsTriad d₁ d₂), g d
  · refine sum_bij (fun (k : Fin (min d₁ d₂ + 1)) _ ↦ d₁ + d₂ - 2 * (k : ℕ)) ?_ ?_ ?_
      fun _ _ ↦ rfl
    · intro k _; rw [mem_filter, mem_range]
      exact ⟨by omega, isTriad_sub_two_mul k⟩
    · intro k₁ _ k₂ _ _; have := k₁.isLt; have := k₂.isLt; ext; omega
    · intro d hd; rw [mem_filter] at hd
      exact ⟨hd.2.index, mem_univ _, hd.2.sub_two_mul_index⟩
  · exact sum_filter_of_ne fun d _ hgd ↦ by by_contra h; exact hgd (hg d h)

/-- *The dimension count* $`\Sigma_j (2j + 1) = (2j_1 + 1)(2j_2 + 1)`, the sum over the admissible
$`j`: the dimensions of the representations occurring in the tensor product of the
representations of spins $`j_1` and $`j_2` add up to the dimension of that tensor product. -/
theorem sum_isTriad_succ (d₁ d₂ : ℕ) :
    ∑ d ∈ (range (d₁ + d₂ + 1)).filter (IsTriad d₁ d₂), (d + 1) = (d₁ + 1) * (d₂ + 1) := by
  rw [sum_filter,
    ← sum_fin_sub_two_mul_eq_sum_range d₁ d₂ _ fun d hd ↦ ite_eq_right fun h ↦ (hd h).elim,
    ← sum_range_min_add_one_sub_two_mul, ← Fin.sum_univ_eq_sum_range fun k ↦ d₁ + d₂ - 2 * k + 1]
  exact sum_congr rfl fun k _ ↦ ite_eq_left (isTriad_sub_two_mul k)

end TauCeti.SU2
