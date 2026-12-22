/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Fin
public import TauCeti.Order.Fin.Interlacing
import scripts.DocRoles

set_option doc.verso true

/-!
# Sums of interlacing sequences

If $`\eta_0, \ldots, \eta_{m-1}` interlaces $`\theta_0, \ldots, \theta_{n-1}`
({name}`TauCeti.Interlaces`), then $`\theta_{i + (n - m)} \le \eta_i` for every $`i < m`. Summed
over the indices $`i \ge a`, this bounds the sum of the last $`m - a` terms of $`\theta` by the sum
of the last $`m - a` terms of $`\eta`. For the sorted eigenvalues of a compression $`S^{H} A S` of a
Hermitian matrix $`A`, this is the form in which Cauchy interlacing enters Hoffman's bound on the
chromatic number.

## Main statements

* {forward}`TauCeti.Interlaces.sum_filter_le_sum_filter`: if $`\eta` interlaces $`\theta`, then
  $`\sum_{j < n, n + a \le j + m} \theta_j \le \sum_{i < m, a \le i} \eta_i` for every
  $`a : \mathbb{N}`.

## References

* A. E. Brouwer, W. H. Haemers, _Spectra of Graphs_, Universitext, Springer, 2012,
  Theorem 2.5.1, p. 26.
-/

public section

namespace TauCeti

open Finset

variable {α : Type*} [AddCommMonoid α] [Preorder α] [AddLeftMono α] {m n : ℕ}
  {η : Fin m → α} {θ : Fin n → α}

/-- If {lean}`η` interlaces {lean}`θ`, then for every {lean}`a`, the sum of the terms $`\theta_j`
with $`n + a \le j + m` is at most the sum of the terms $`\eta_i` with $`a \le i`: both sums have
$`m - a` terms (when $`a \le m`), and the lower interlacing bound $`\theta_{i + (n - m)} \le \eta_i`
compares them term by term. -/
theorem Interlaces.sum_filter_le_sum_filter (h : Interlaces η θ) (a : ℕ) :
    ∑ j ∈ univ.filter (fun j : Fin n ↦ n + a ≤ (j : ℕ) + m), θ j ≤
      ∑ i ∈ univ.filter (fun i : Fin m ↦ a ≤ (i : ℕ)), η i := by
  obtain ⟨hmn, -, hlow⟩ := interlaces_iff.mp h
  calc ∑ j ∈ univ.filter (fun j : Fin n ↦ n + a ≤ (j : ℕ) + m), θ j
      = ∑ i ∈ univ.filter (fun i : Fin m ↦ a ≤ (i : ℕ)),
          θ ⟨i + (n - m), by have := i.isLt; omega⟩ := by
        refine sum_bij' (fun j hj ↦ ⟨j - (n - m), by
            have := j.isLt
            simp only [mem_filter, mem_univ, true_and] at hj
            omega⟩) (fun i _ ↦ ⟨i + (n - m), by have := i.isLt; omega⟩) (fun j hx ↦ ?_)
          (fun i hx ↦ ?_) (fun j hx ↦ ?_) (fun i hx ↦ ?_) (fun j hx ↦ congrArg θ (Fin.ext ?_)) <;>
          simp only [mem_filter, mem_univ, true_and, Fin.ext_iff] at hx ⊢ <;> omega
    _ ≤ ∑ i ∈ univ.filter (fun i : Fin m ↦ a ≤ (i : ℕ)), η i :=
      sum_le_sum fun i _ ↦ hlow i _ rfl

end TauCeti
