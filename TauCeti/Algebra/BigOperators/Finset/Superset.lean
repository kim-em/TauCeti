/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Module.Defs
public import Mathlib.Data.Fintype.Powerset

import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Tactic.Ring
import scripts.DocRoles

set_option doc.verso true

/-!
# Sums over the supersets of a subset of a finite type

A function $`b` on the subsets of a finite type $`\iota` is a vector on the Boolean cube
$`\{0, 1\}^\iota`. Its alternating sums $`\sum_{J \subseteq B} (-1)^{|J|} b(J)` are its mixed
differences at the vertex $`\emptyset`, in the directions of $`B`. A combination of the values of
$`b` whose coefficients are products
$`\prod_i (\text{if } i \in J \text{ then } v(i) \text{ else } u(i))` of one weight per coordinate
is again such a product combination of these mixed differences, with weight $`-v(i)` on the
coordinates in $`B` and $`u(i) + v(i)` on the others.

In each coordinate this is the identity
$`u \cdot b_0 + v \cdot b_1 = (u + v) \cdot b_0 - v \cdot (b_0 - b_1)`. When $`u(i) + v(i) = 0` for
every $`i \in A`, only the differences in directions $`B \supseteq A` survive. This is how mixed
derivatives of multilinear interpolants are expanded in mixed finite differences.

## Main results

* {forward}`Fintype.sum_superset_prod_ite_neg_add`: summing the product weights over the supersets
  of $`J`.
* {forward}`Fintype.sum_prod_ite_smul_eq_sum_prod_ite_smul_sum_powerset`: the expansion of a
  product-weighted combination of values in mixed differences.
* {forward}`Fintype.sum_sum_superset`: each subset $`B` has $`2^{\# B}` subsets, so a double sum
  over the subsets $`A` and the supersets of $`A` counts the term of $`B` that many times.
-/

public section

open Finset

namespace Fintype

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

section Ring

variable {R E : Type*} [CommRing R] [AddCommGroup E] [Module R E]

/-- Summing the product weights
$`\prod_i (\text{if } i \in B \text{ then } -v(i) \text{ else } u(i) + v(i))` over the supersets
$`B` of {lean}`J` gives the weights $`-v(i)` on {lean}`J` and $`u(i)` off {lean}`J`. -/
theorem sum_superset_prod_ite_neg_add (u v : ι → R) (J : Finset ι) :
    ∑ B with J ⊆ B, ∏ i, (if i ∈ B then -v i else u i + v i) =
      ∏ i, if i ∈ J then -v i else u i := by
  have h := Fintype.prod_add (fun i ↦ -v i) (fun i ↦ if i ∈ J then 0 else u i + v i)
  have hl : ∀ i, (-v i + if i ∈ J then 0 else u i + v i) = if i ∈ J then -v i else u i := by
    intro i
    split_ifs <;> ring
  simp only [hl] at h
  rw [h, sum_filter]
  refine Finset.sum_congr rfl fun B _ ↦ ?_
  split_ifs with hJB
  · rw [← Finset.prod_mul_prod_compl B]
    congr 1
    · exact Finset.prod_congr rfl fun i hi ↦ by simp [hi]
    · refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hiB : i ∉ B := mem_compl.mp hi
      have hiJ : i ∉ J := fun h ↦ hiB (hJB h)
      simp [hiB, hiJ]
  · obtain ⟨i, hiJ, hiB⟩ := not_subset.mp hJB
    rw [Finset.prod_eq_zero (mem_compl.mpr hiB) (by simp [hiJ]), mul_zero]

/-- *Expansion in mixed differences.* A combination of the values of {lean}`b` with product weights,
$`v(i)` on the coordinates in $`J` and $`u(i)` on the others, is the combination of the mixed
differences $`\sum_{J \subseteq B} (-1)^{|J|} b(J)` with product weights, $`-v(i)` on the
coordinates in $`B` and $`u(i) + v(i)` on the others. -/
theorem sum_prod_ite_smul_eq_sum_prod_ite_smul_sum_powerset (u v : ι → R) (b : Finset ι → E) :
    ∑ J, (∏ i, if i ∈ J then v i else u i) • b J =
      ∑ B : Finset ι, (∏ i, if i ∈ B then -v i else u i + v i) •
        ∑ J ∈ B.powerset, (-1 : ℤ) ^ #J • b J := by
  simp_rw [smul_sum]
  rw [sum_comm' (t' := univ) (s' := fun J ↦ {B | J ⊆ B}) (by intro B J; simp)]
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  simp_rw [← Int.cast_smul_eq_zsmul R, smul_smul, ← sum_smul, ← sum_mul,
    sum_superset_prod_ite_neg_add]
  congr 1
  have hsign : ∀ i, (if i ∈ J then -v i else u i) =
      (if i ∈ J then -1 else 1) * if i ∈ J then v i else u i := by
    intro i
    split_ifs <;> ring
  simp_rw [hsign, prod_mul_distrib, Fintype.prod_ite_mem, prod_const]
  push_cast
  rw [mul_comm, ← mul_assoc, ← mul_pow]
  simp

end Ring

/-- Each subset $`B` of a finite type has {forward_lean}`2 ^ #B` subsets, so summing over all
subsets $`A` the sums over the supersets of $`A` counts each term $`f(B)` that many times. -/
theorem sum_sum_superset {M : Type*} [AddCommMonoid M] (f : Finset ι → M) :
    ∑ A : Finset ι, ∑ B with A ⊆ B, f B = ∑ B, 2 ^ #B • f B := by
  rw [sum_comm' (t' := univ) (s' := fun B ↦ B.powerset) (by intro A B; simp)]
  simp [card_powerset]

end Fintype
