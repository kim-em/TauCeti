/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Fin.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Interlacing of finite sequences

A sequence $`\eta_0, \ldots, \eta_{m-1}` _interlaces_ a sequence $`\theta_0, \ldots, \theta_{n-1}`
when $`m \le n` and $`\theta_i \ge \eta_i \ge \theta_{n-m+i}` for every $`i < m`. This is the
conclusion of Cauchy's interlacing theorem for the sorted eigenvalues of a compression $`S^H A S` of
a Hermitian matrix $`A` along a matrix with orthonormal columns, in particular of a principal
submatrix. The interlacing is _tight_ when the first $`k` terms of $`\eta` sit at the top of their
intervals and the others at the bottom: $`\eta_i = \theta_i` for $`i < k` and
$`\eta_i = \theta_{n-m+i}` for $`i \ge k`. Tight interlacing of a compression forces the compressed
subspace to be invariant.

Indices are zero-based, and both sequences are meant to be nonincreasing, as the sorted eigenvalues
{name (scope := "Mathlib.Analysis.Matrix.Spectrum")}`Matrix.IsHermitian.eigenvalues₀` are; the
predicates themselves do not require it. The index $`n - m + i` is written $`i + (n - m)` and
matched against the values of elements of {forward_lean}`Fin n`, so that no proof of $`m \le n`
enters the statements. When $`\theta` has exactly one more term than $`\eta`, interlacing is the
betweenness condition $`\theta_i \ge \eta_i \ge \theta_{i+1}`
({forward}`TauCeti.interlaces_succ_iff`), which relates consecutive rows of a Gelfand-Tsetlin
pattern.

## Main definitions

* {forward}`TauCeti.Interlaces` η θ: $`\eta` interlaces $`\theta`.
* {forward}`TauCeti.IsTightInterlacing` η θ: $`\eta` interlaces $`\theta` tightly.

## Main results

* {forward}`TauCeti.interlaces_succ_iff`: interlacing a sequence with one more term, index by index.
* {forward}`TauCeti.Interlaces.antitone`: a sequence interlacing a sequence with one more term is
  weakly decreasing.

## References

* A. E. Brouwer, W. H. Haemers, _Spectra of Graphs_, Universitext, Springer, 2012, §2.5, p. 26.
-/

public section

namespace TauCeti

variable {α : Type*} [Preorder α] {m n : ℕ} {η : Fin m → α} {θ : Fin n → α}

/-- The sequence $`\eta_0, \ldots, \eta_{m-1}` _interlaces_ $`\theta_0, \ldots, \theta_{n-1}`:
$`m \le n` and $`\theta_i \ge \eta_i \ge \theta_{n-m+i}` for every $`i < m`, with zero-based
indices. -/
def Interlaces (η : Fin m → α) (θ : Fin n → α) : Prop :=
  m ≤ n ∧ (∀ (i : Fin m) (j : Fin n), (j : ℕ) = i → η i ≤ θ j) ∧
    ∀ (i : Fin m) (j : Fin n), (j : ℕ) = i + (n - m) → θ j ≤ η i

theorem interlaces_iff : Interlaces η θ ↔ m ≤ n ∧
    (∀ (i : Fin m) (j : Fin n), (j : ℕ) = i → η i ≤ θ j) ∧
    ∀ (i : Fin m) (j : Fin n), (j : ℕ) = i + (n - m) → θ j ≤ η i :=
  Iff.rfl

/-- {lean}`η` interlaces {lean}`θ` _tightly_: it interlaces {lean}`θ`, and for some $`k \le m` its
first $`k` terms are the first $`k` terms of {lean}`θ`, $`\eta_i = \theta_i` for $`i < k`, while the
others are the last terms of {lean}`θ`, $`\eta_i = \theta_{n-m+i}` for $`i \ge k`. -/
def IsTightInterlacing (η : Fin m → α) (θ : Fin n → α) : Prop :=
  Interlaces η θ ∧ ∃ k ≤ m,
    (∀ (i : Fin m) (j : Fin n), (i : ℕ) < k → (j : ℕ) = i → η i = θ j) ∧
    ∀ (i : Fin m) (j : Fin n), k ≤ (i : ℕ) → (j : ℕ) = i + (n - m) → η i = θ j

theorem isTightInterlacing_iff : IsTightInterlacing η θ ↔ Interlaces η θ ∧ ∃ k ≤ m,
    (∀ (i : Fin m) (j : Fin n), (i : ℕ) < k → (j : ℕ) = i → η i = θ j) ∧
    ∀ (i : Fin m) (j : Fin n), k ≤ (i : ℕ) → (j : ℕ) = i + (n - m) → η i = θ j :=
  Iff.rfl

theorem IsTightInterlacing.interlaces (h : IsTightInterlacing η θ) : Interlaces η θ :=
  h.1

section Succ

variable {η : Fin n → α} {θ : Fin (n + 1) → α}

/-- Interlacing a sequence with one more term, index by index:
$`\theta_i \ge \eta_i \ge \theta_{i+1}` for every $`i`. This is the introduction and elimination
rule in that case. -/
@[simp]
theorem interlaces_succ_iff :
    Interlaces η θ ↔ ∀ i : Fin n, η i ≤ θ i.castSucc ∧ θ i.succ ≤ η i := by
  refine ⟨fun h i ↦ ⟨h.2.1 i _ rfl, h.2.2 i _ (by simp)⟩, fun h ↦ ⟨n.le_succ, fun i j hj ↦ ?_,
    fun i j hj ↦ ?_⟩⟩
  · obtain rfl : j = i.castSucc := Fin.ext hj
    exact (h i).1
  · obtain rfl : j = i.succ := Fin.ext (by simpa using hj)
    exact (h i).2

/-- Half of the interlacing condition: $`\eta_i \le \theta_i`. -/
theorem Interlaces.le_castSucc (h : Interlaces η θ) (i : Fin n) : η i ≤ θ i.castSucc :=
  (interlaces_succ_iff.mp h i).1

/-- The other half of the interlacing condition: $`\theta_{i+1} \le \eta_i`. -/
theorem Interlaces.succ_le (h : Interlaces η θ) (i : Fin n) : θ i.succ ≤ η i :=
  (interlaces_succ_iff.mp h i).2

/-- *A sequence interlacing a sequence with one more term is weakly decreasing.* The two
interlacing inequalities at adjacent indices meet at the same term of {lean}`θ`, giving
$`\eta_{i+1} \le \theta_{i+1} \le \eta_i`; no assumption on {lean}`θ` is needed. -/
theorem Interlaces.antitone (h : Interlaces η θ) : Antitone η := by
  cases n with
  | zero => exact fun i => i.elim0
  | succ _ =>
    exact Fin.antitone_iff_succ_le.mpr fun i =>
      (h.le_castSucc i.succ).trans (by simpa using h.succ_le i.castSucc)

end Succ

end TauCeti
