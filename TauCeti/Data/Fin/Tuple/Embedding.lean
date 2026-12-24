/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fin.Tuple.Embedding
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import scripts.DocRoles

set_option doc.verso true

/-!
# Sums over injective pairs

The injective maps {forward_lean}`Fin 2 ↪ ι` are the ordered pairs of distinct elements of $`\iota`
({name}`Function.Embedding.twoEmbeddingEquiv`). Summing over them splits a product of two sums into
its diagonal and off-diagonal parts:
$`\left(\sum_i u_i\right)\left(\sum_j v_j\right) = \sum_i u_i v_i + \sum_{a : \operatorname{Fin} 2 \hookrightarrow \iota} u_{a(0)} v_{a(1)}`.

## Main statements

* {forward}`TauCeti.sum_mul_sum_eq_sum_add_sum_embedding`: the diagonal and off-diagonal split.
-/

public section

open Finset

namespace TauCeti

/-- A product of two finite sums is the sum of its diagonal terms plus the sum over the
injective choices $`a` in {lean}`Fin 2 ↪ ι` of the off-diagonal terms $`u(a(0)) \cdot v(a(1))`. -/
theorem sum_mul_sum_eq_sum_add_sum_embedding {ι R : Type*} [Fintype ι]
    [NonUnitalNonAssocSemiring R] (u v : ι → R) :
    (∑ i, u i) * ∑ j, v j = ∑ i, u i * v i + ∑ a : Fin 2 ↪ ι, u (a 0) * v (a 1) := by
  classical
  have h : ∑ a : Fin 2 ↪ ι, u (a 0) * v (a 1) =
      ∑ p ∈ univ.filter (fun p : ι × ι ↦ p.1 ≠ p.2), u p.1 * v p.2 := by
    rw [Fintype.sum_equiv Function.Embedding.twoEmbeddingEquiv (fun a ↦ u (a 0) * v (a 1))
      (fun p ↦ u p.val.1 * v p.val.2) fun _ ↦ rfl]
    exact (Finset.sum_subtype _ (fun p ↦ by simp) (fun p : ι × ι ↦ u p.1 * v p.2)).symm
  rw [h, Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsplit (j : ι) : u i * v j =
      (if i = j then u i * v j else 0) + (if i ≠ j then u i * v j else 0) := by
    split_ifs <;> simp_all
  rw [Finset.sum_congr rfl fun j _ ↦ hsplit j, Finset.sum_add_distrib, Finset.sum_ite_eq]
  simp only [mem_univ, ↓reduceIte]

end TauCeti
