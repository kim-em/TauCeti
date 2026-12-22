/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Pi.Interval
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.NatInt
import Mathlib.Algebra.Order.Pi
import Mathlib.Algebra.Order.Sub.Prod
import TauCeti.Algebra.BigOperators.Pi
import TauCeti.Data.Finsupp.Choose
import scripts.DocRoles

set_option doc.verso true

/-!
# The multi-index binomial coefficient

For multi-indices $`\alpha \beta : \iota \to \mathbb{N}` over a finite type,
{forward}`TauCeti.multiIndexChoose` sends them to the binomial coefficient
$`\binom{\alpha}{\beta} = \prod_i \binom{\alpha_i}{\beta_i}`. It vanishes exactly when
$`\neg\beta \le \alpha` ({forward}`TauCeti.multiIndexChoose_eq_zero_iff`,
{forward}`TauCeti.multiIndexChoose_pos_iff`) and satisfies Pascal's rule in each coordinate
({forward}`TauCeti.multiIndexChoose_add_single`); both are transported from the finitely supported
form {name}`Finsupp.prod_choose_eq_zero_iff` and {name}`Finsupp.prod_choose_add_single` through
{name}`Finsupp.equivFunOnFinite`, along the comparison
{forward}`TauCeti.multiIndexChoose_eq_finsupp_prod`. Summed against an arbitrary family, Pascal's
rule reads
$`\sum_{\beta \le \alpha + e_i} \binom{\alpha + e_i}{\beta} T(\beta) = \sum_{\beta \le \alpha} \binom{\alpha}{\beta} \left(T(\beta + e_i) + T(\beta)\right)`
({forward}`TauCeti.sum_Iic_add_single_multiIndexChoose`), the inductive step of multi-index Leibniz
rules.

The multi-indices of order $`|\alpha| = \Sigma_i \alpha_i \le r` form the finite set
{forward}`TauCeti.multiIndicesLE` (taking $`\iota` and $`r` explicitly;
{forward}`TauCeti.mem_multiIndicesLE`); for $`r = 0` it is $`\{0\}`
({forward}`TauCeti.multiIndicesLE_zero`).
-/

public section

open Finset

namespace TauCeti

variable {ι : Type*} [Fintype ι]

/-- The multi-index binomial coefficient
$`\binom{\alpha}{\beta} = \prod_i \binom{\alpha_i}{\beta_i}`. -/
def multiIndexChoose (α β : ι → ℕ) : ℕ := ∏ i, (α i).choose (β i)

/-- The multi-index binomial coefficient is the product of the coordinate binomial coefficients. -/
theorem multiIndexChoose_def (α β : ι → ℕ) :
    multiIndexChoose α β = ∏ i, (α i).choose (β i) := by
  rw [multiIndexChoose]

/-- Choosing the zero multi-index gives $`1`. -/
@[simp]
theorem multiIndexChoose_zero_right (α : ι → ℕ) : multiIndexChoose α 0 = 1 := by
  simp [multiIndexChoose]

/-- Choosing all of a multi-index gives $`1`. -/
@[simp]
theorem multiIndexChoose_self (α : ι → ℕ) : multiIndexChoose α α = 1 := by
  simp [multiIndexChoose]

/-- The multi-index binomial coefficient is the finitely supported product
{lean}`(Finsupp.equivFunOnFinite.symm β).prod fun j k ↦ (Finsupp.equivFunOnFinite.symm α j).choose k`
of {module}`TauCeti.Data.Finsupp.Choose`, with {lean}`α` and {lean}`β` transported along
{name}`Finsupp.equivFunOnFinite`. This bridges the function and the finitely supported encodings of
multi-indices. -/
theorem multiIndexChoose_eq_finsupp_prod (α β : ι → ℕ) :
    multiIndexChoose α β = (Finsupp.equivFunOnFinite.symm β).prod
      fun j k ↦ (Finsupp.equivFunOnFinite.symm α j).choose k := by
  rw [multiIndexChoose_def, Finsupp.prod_fintype _ _ fun _ ↦ Nat.choose_zero_right _]
  simp

/-- The multi-index binomial coefficient vanishes exactly when $`\neg\beta \le \alpha`. -/
theorem multiIndexChoose_eq_zero_iff {α β : ι → ℕ} : multiIndexChoose α β = 0 ↔ ¬β ≤ α := by
  rw [multiIndexChoose_eq_finsupp_prod, Finsupp.prod_choose_eq_zero_iff]
  simp [Finsupp.le_def, Pi.le_def]

/-- The multi-index binomial coefficient is positive exactly when $`\beta \le \alpha`. -/
theorem multiIndexChoose_pos_iff {α β : ι → ℕ} : 0 < multiIndexChoose α β ↔ β ≤ α := by
  rw [Nat.pos_iff_ne_zero, Ne, multiIndexChoose_eq_zero_iff, not_not]

/-- The multi-index binomial coefficient vanishes unless $`\beta \le \alpha`. -/
theorem multiIndexChoose_eq_zero_of_not_le {α β : ι → ℕ} (h : ¬β ≤ α) :
    multiIndexChoose α β = 0 :=
  multiIndexChoose_eq_zero_iff.2 h

variable [DecidableEq ι]

/-- Pascal's rule in the {lean}`i`th coordinate:
$`\binom{\alpha + e_i}{\beta} = [\beta_i > 0] \binom{\alpha}{\beta - e_i} + \binom{\alpha}{\beta}`.
-/
theorem multiIndexChoose_add_single (α β : ι → ℕ) (i : ι) :
    multiIndexChoose (α + Pi.single i 1) β =
      (if 0 < β i then multiIndexChoose α (β - Pi.single i 1) else 0) + multiIndexChoose α β := by
  have h₁ : Finsupp.equivFunOnFinite.symm (α + Pi.single i 1) =
      Finsupp.equivFunOnFinite.symm α + Finsupp.single i 1 := by
    ext j
    simp [Pi.single_apply, Finsupp.single_apply, eq_comm]
  have h₂ : Finsupp.equivFunOnFinite.symm (β - Pi.single i 1) =
      Finsupp.equivFunOnFinite.symm β - Finsupp.single i 1 := by
    ext j
    simp [Pi.single_apply, Finsupp.single_apply, eq_comm]
  rw [multiIndexChoose_eq_finsupp_prod, multiIndexChoose_eq_finsupp_prod,
    multiIndexChoose_eq_finsupp_prod, h₁, h₂, Finsupp.prod_choose_add_single, add_comm]
  simp [Nat.pos_iff_ne_zero, ite_not]

/-- Pascal's rule in the {lean}`i`th coordinate: if $`\beta_i > 0`, then
$`\binom{\alpha + e_i}{\beta} = \binom{\alpha}{\beta - e_i} + \binom{\alpha}{\beta}`. -/
theorem multiIndexChoose_add_single_of_pos (α β : ι → ℕ) (i : ι) (hβ : 0 < β i) :
    multiIndexChoose (α + Pi.single i 1) β =
      multiIndexChoose α (β - Pi.single i 1) + multiIndexChoose α β := by
  rw [multiIndexChoose_add_single, ite_eq_left hβ]

/-- Pascal's rule in the {lean}`i`th coordinate when $`\beta_i = 0`:
$`\binom{\alpha + e_i}{\beta} = \binom{\alpha}{\beta}`. -/
theorem multiIndexChoose_add_single_of_eq_zero (α β : ι → ℕ) (i : ι) (hβ : β i = 0) :
    multiIndexChoose (α + Pi.single i 1) β = multiIndexChoose α β := by
  rw [multiIndexChoose_add_single, ite_eq_right hβ.not_gt, zero_add]

/-- Reindexing the second Pascal summand by $`\beta \mapsto \beta + e_i`. -/
private theorem sum_Iic_add_single_pascal {E : Type*} [AddCommMonoid E] (α : ι → ℕ) (i : ι)
    (f : (ι → ℕ) → E) :
    ∑ β ∈ Iic (α + Pi.single i 1),
        (if 0 < β i then multiIndexChoose α (β - Pi.single i 1) else 0) • f β =
      ∑ β ∈ Iic α, multiIndexChoose α β • f (β + Pi.single i 1) := by
  have hinj : Set.InjOn (fun β : ι → ℕ ↦ β + Pi.single i 1) (Iic α) :=
    fun _ _ _ _ h ↦ add_right_cancel h
  rw [← sum_subset (s₁ := (Iic α).image fun β ↦ β + Pi.single i 1), sum_image hinj]
  · exact sum_congr rfl fun β _ ↦ by simp
  · intro β hβ
    obtain ⟨γ, hγ, rfl⟩ := mem_image.1 hβ
    exact mem_Iic.2 (add_le_add_left (mem_Iic.1 hγ) _)
  · intro β hβ hβ'
    split_ifs with hpos
    · obtain ⟨γ, rfl⟩ := Pi.exists_eq_add_single_one hpos
      exact absurd (mem_image.2 ⟨γ, mem_Iic.2 (le_of_add_le_add_right (mem_Iic.1 hβ)), rfl⟩) hβ'
    · simp

/-- Pascal's rule summed over multi-indices:
$`\sum_{\beta \le \alpha + e_i} \binom{\alpha + e_i}{\beta} T(\beta) = \sum_{\beta \le \alpha} \binom{\alpha}{\beta} \left(T(\beta + e_i) + T(\beta)\right)`.
-/
theorem sum_Iic_add_single_multiIndexChoose {E : Type*} [AddCommMonoid E] (α : ι → ℕ) (i : ι)
    (T : (ι → ℕ) → E) :
    ∑ β ∈ Iic (α + Pi.single i 1), multiIndexChoose (α + Pi.single i 1) β • T β =
      ∑ β ∈ Iic α, multiIndexChoose α β • (T (β + Pi.single i 1) + T β) := by
  simp only [multiIndexChoose_add_single, add_smul, sum_add_distrib, sum_Iic_add_single_pascal,
    smul_add]
  congr 1
  refine (Finset.sum_subset (fun β (hβ : β ∈ Iic α) ↦ mem_Iic.2 ((mem_Iic.1 hβ).trans le_self_add))
    fun β _ hβ ↦ ?_).symm
  rw [multiIndexChoose_eq_zero_of_not_le (mt mem_Iic.2 hβ), zero_smul]

/-! ## Multi-indices of bounded order -/

variable (ι) in
/-- The multi-indices $`\alpha : \iota \to \mathbb{N}` of order
$`|\alpha| = \Sigma_i \alpha_i \le r`. -/
def multiIndicesLE (r : ℕ) : Finset (ι → ℕ) :=
  (Iic fun _ ↦ r).filter fun α ↦ ∑ i, α i ≤ r

/-- A multi-index lies in {lean}`multiIndicesLE ι r` exactly when its order is at most {lean}`r`. -/
@[simp] theorem mem_multiIndicesLE {r : ℕ} {α : ι → ℕ} :
    α ∈ multiIndicesLE ι r ↔ ∑ i, α i ≤ r := by
  rw [multiIndicesLE, mem_filter, mem_Iic, and_iff_right_iff_imp]
  intro hα i
  exact (Finset.single_le_sum (fun l _ ↦ Nat.zero_le (α l)) (mem_univ i)).trans hα

/-- The zero multi-index lies in {lean}`multiIndicesLE ι r` for every {lean}`r`. -/
theorem zero_mem_multiIndicesLE (r : ℕ) : (0 : ι → ℕ) ∈ multiIndicesLE ι r := by
  simp

variable (ι) in
/-- The only multi-index of order $`0` is $`0`. -/
@[simp] theorem multiIndicesLE_zero : multiIndicesLE ι 0 = {0} := by
  ext α
  simp only [mem_multiIndicesLE, Nat.le_zero, sum_eq_zero_iff, mem_univ, true_implies,
    mem_singleton]
  exact ⟨fun h ↦ funext h, fun h i ↦ by simp [h]⟩

end TauCeti
