/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Algebra.MvPolynomial.Eval
import scripts.DocRoles

set_option doc.verso true

/-!
# The sequence of the variables of a polynomial ring

The sequence {forward}`TauCeti.varSeq` applied to $`n` and $`R` lists the variables of
$`R[Y_1, \ldots, Y_n]` as $`1, Y_1, \ldots, Y_n, 0, 0, \ldots`. It is the form in which recursions
between two families of generators of the symmetric polynomials, such as the relations between the
$`e_k` and the $`h_k` or Newton's identities, are written in the polynomial ring
$`R[Y_1, \ldots, Y_n]` whose variable $`Y_r` stands for the $`r`-th generator.

Such a recursion gives polynomials $`E_0 = 1, E_1, E_2, \ldots`; if it can be solved for its last
term $`Y_{k+1}`, the substitution $`Y_r \mapsto E_r` is surjective.

## Main definitions

* {forward}`TauCeti.varSeq` applied to $`n` and $`R`: the sequence
  $`1, Y_1, \ldots, Y_n, 0, 0, \ldots` in $`R[Y_1, \ldots, Y_n]`.

## Main results

* {forward}`TauCeti.aeval_surjective_of_varSeq_mem`: the substitution $`Y_r \mapsto E_r` is
  surjective if each $`Y_{k+1}` lies in every subalgebra containing $`E_0, \ldots, E_n` and
  $`1, Y_1, \ldots, Y_k`.

## References

* The definitions and proofs are adapted from B. Braams,
  [lean-POLY](https://github.com/bjbraams/lean-POLY), file POLY/Symmetric/VarSeq.lean,
  {url}`https://github.com/bjbraams/lean-POLY`.
-/

public section

namespace TauCeti

open MvPolynomial

variable (n : ℕ) (R : Type*) [CommSemiring R]

/-- The sequence $`1, Y_1, \ldots, Y_n, 0, 0, \ldots` in $`R[Y_1, \ldots, Y_n]`, where the variable
$`i` of type {lean}`Fin n` is $`Y_{i+1}`: its term of index $`0` is $`1`, its term of index $`r + 1`
is the variable $`r` for $`r < n`, and $`0` otherwise. -/
noncomputable def varSeq : ℕ → MvPolynomial (Fin n) R
  | 0 => 1
  | r + 1 => if h : r < n then X ⟨r, h⟩ else 0

variable {n R}

/-- The term of index $`0` of {name}`varSeq` is $`1`. -/
@[simp]
theorem varSeq_zero : varSeq n R 0 = 1 :=
  (rfl)

/-- For $`r < n` the term of index $`r + 1` of {name}`varSeq` is the variable {lean}`r`. -/
theorem varSeq_succ_of_lt {r : ℕ} (h : r < n) : varSeq n R (r + 1) = X ⟨r, h⟩ :=
  dite_eq_left h

/-- For $`n \le r` the term of index $`r + 1` of {name}`varSeq` is $`0`. -/
theorem varSeq_succ_of_le {r : ℕ} (h : n ≤ r) : varSeq n R (r + 1) = 0 :=
  dite_eq_right (Nat.not_lt.mpr h)

/-- The variable {lean}`i` is the term of index $`i + 1` of {name}`varSeq`. -/
@[simp]
theorem varSeq_val_add_one (i : Fin n) : varSeq n R (i + 1) = X i :=
  varSeq_succ_of_lt i.isLt

/-- Every term of {name}`varSeq` lies in every subalgebra containing all variables. -/
theorem varSeq_mem {S : Subalgebra R (MvPolynomial (Fin n) R)} (hS : ∀ i, X i ∈ S) (r : ℕ) :
    varSeq n R r ∈ S := by
  rcases r with _ | r
  · exact S.one_mem
  · by_cases h : r < n
    · rw [varSeq_succ_of_lt h]
      exact hS _
    · rw [varSeq_succ_of_le (Nat.not_lt.mp h)]
      exact S.zero_mem

/-- *Surjectivity of a triangular substitution*: let $`E_0 = 1, E_1, E_2, \ldots` be polynomials in
$`R[Y_1, \ldots, Y_n]`. If for $`k < n` the variable $`Y_{k+1}` lies in every subalgebra containing
$`E_0, \ldots, E_n` and $`1, Y_1, \ldots, Y_k`, then the substitution $`Y_r \mapsto E_r` is
surjective. -/
theorem aeval_surjective_of_varSeq_mem (E : ℕ → MvPolynomial (Fin n) R) (hE0 : E 0 = 1)
    (hstep : ∀ S : Subalgebra R (MvPolynomial (Fin n) R), (∀ j ≤ n, E j ∈ S) →
      ∀ k < n, (∀ j ≤ k, varSeq n R j ∈ S) → varSeq n R (k + 1) ∈ S) :
    Function.Surjective (aeval (R := R) fun i : Fin n ↦ E (i + 1)) := by
  set φ := aeval (R := R) fun i : Fin n ↦ E (i + 1)
  have hE (j : ℕ) (hj : j ≤ n) : E j ∈ φ.range := by
    rcases j with _ | j
    · exact hE0 ▸ φ.range.one_mem
    · exact ⟨X ⟨j, hj⟩, by simp [φ]⟩
  have hY (k : ℕ) (hk : k ≤ n) : varSeq n R k ∈ φ.range := by
    induction k using Nat.strong_induction_on with
    | _ k ih =>
    rcases k with _ | k
    · simp
    · exact hstep _ hE k hk fun j hj ↦ ih j (by omega) (by omega)
  rw [← AlgHom.range_eq_top, eq_top_iff, ← adjoin_range_X, Algebra.adjoin_le_iff]
  rintro _ ⟨i, rfl⟩
  simpa using hY (i + 1) i.isLt

end TauCeti
