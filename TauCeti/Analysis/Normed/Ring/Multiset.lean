/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Multiset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import scripts.DocRoles

set_option doc.verso true

/-!
# Norm bounds for multiset products in seminormed commutative rings

In a seminormed commutative ring $`\alpha`, submultiplicativity of the norm extends to nonempty
multiset products ({forward}`Multiset.norm_prod_le'`), and to arbitrary multiset products when
$`\|(1 : \alpha)\| = 1` ({forward}`Multiset.norm_prod_le`). Uniform factor bounds $`\|f x\| \le B`
then yield power bounds $`B^{\operatorname{card}(s)}` ({forward}`Multiset.norm_prod_le_pow_card`,
{forward}`Multiset.norm_prod_map_le_pow_card`). These are the {name}`Multiset` counterparts of
{name}`List.norm_prod_le` and {name}`Finset.norm_prod_le`. If $`\|(1 : \alpha)\| \le 1`, the
triangle inequality bounds the elementary symmetric functions:
$`\|\operatorname{esymm}(s, k)\| \le \operatorname{esymm}(\operatorname{map}(\operatorname{norm}, s), k)`
({forward}`Multiset.norm_esymm_le_esymm_map_norm`).

## Main results

* {forward}`Multiset.norm_prod_le'`, {forward}`Multiset.norm_prod_le`: submultiplicativity of
  {name}`norm` on multiset products.
* {forward}`Multiset.norm_prod_le_pow_card`, {forward}`Multiset.norm_prod_map_le_pow_card`: uniform
  factor bounds give
  $`\|\operatorname{prod}(\operatorname{map}(f, s))\| \le B^{\operatorname{card}(s)}`.
* {forward}`Multiset.norm_esymm_le_esymm_map_norm`: the triangle inequality for elementary symmetric
  functions.
-/

public section

namespace Multiset

variable {ι α : Type*}

/-- In a seminormed commutative ring, the norm of a nonempty multiset product is at most the
product of the norms. -/
theorem norm_prod_le' [SeminormedCommRing α] (s : Multiset α) (hs : s ≠ 0) :
    ‖s.prod‖ ≤ (s.map norm).prod := by
  rcases s with ⟨l⟩
  have hl : l ≠ [] := by simpa using hs
  simpa using List.norm_prod_le' hl

/-- In a seminormed commutative ring with $`\|1\| = 1`, the norm of a multiset product is at most
the product of the norms. -/
theorem norm_prod_le [SeminormedCommRing α] [NormOneClass α] (s : Multiset α) :
    ‖s.prod‖ ≤ (s.map norm).prod := by
  rcases s with ⟨l⟩
  simpa using l.norm_prod_le

/-- If every element of {lean}`s` has norm at most {lean}`B`, then {lean}`‖s.prod‖ ≤ B ^ s.card`. -/
theorem norm_prod_le_pow_card [SeminormedCommRing α] [NormOneClass α] (s : Multiset α) {B : ℝ}
    (hs : ∀ x ∈ s, ‖x‖ ≤ B) : ‖s.prod‖ ≤ B ^ s.card := by
  refine s.norm_prod_le.trans ?_
  simpa using prod_map_le_prod_map₀ norm (fun _ ↦ B) (fun _ _ ↦ norm_nonneg _) hs

/-- If $`\|f x\| \le B` for every $`x \in s`, then {lean}`‖(s.map f).prod‖ ≤ B ^ s.card`. -/
theorem norm_prod_map_le_pow_card [SeminormedCommRing α] [NormOneClass α] (s : Multiset ι)
    (f : ι → α) {B : ℝ} (hf : ∀ x ∈ s, ‖f x‖ ≤ B) : ‖(s.map f).prod‖ ≤ B ^ s.card := by
  simpa using (s.map f).norm_prod_le_pow_card (by simpa using hf)

/-- *The triangle inequality for elementary symmetric functions.* If $`\|(1 : \alpha)\| \le 1`, the
norm of {lean}`s.esymm k` is at most the elementary symmetric function $`\operatorname{esymm}(k)` of
the norms of the elements of {lean}`s`. -/
theorem norm_esymm_le_esymm_map_norm [SeminormedCommRing α] (h_one : ‖(1 : α)‖ ≤ 1)
    (s : Multiset α) (k : ℕ) : ‖s.esymm k‖ ≤ (s.map norm).esymm k := by
  rw [esymm, esymm, powersetCard_map, map_map]
  refine (norm_multiset_sum_le _).trans ?_
  rw [map_map]
  exact sum_map_le_sum_map _ _ fun t _ ↦
    le_prod_of_submultiplicative_of_nonneg norm norm_nonneg h_one norm_mul_le t

end Multiset
