/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Data.Finsupp.Antidiagonal
public import Mathlib.Data.Finsupp.Interval
public import Mathlib.Data.Pi.Interval
public import Mathlib.Order.Interval.Finset.Nat
import scripts.DocRoles

set_option doc.verso true

/-!
# Sets of multi-indices bounded coordinatewise

A finite set of multi-indices {forward_lean (ns := Finsupp)}`(m : σ →₀ ℕ)` with $`m_i \le r_i` for
every $`i` lies in the box $`\operatorname{Iic}(r)`, so it has at most $`\prod_i (r_i + 1)`
elements. A sum over such a set of terms bounded by $`C \ge 0` is therefore at most
$`\prod_i (r_i + 1) C`. This is how the monomials of a polynomial with partial degrees
$`\operatorname{degreeOf}(i, P) \le r(i)` are counted.

In finitely many variables, a sum over the antidiagonal of $`m`, the pairs $`(a, b)` with
$`a + b = m`, is a sum over the box $`\operatorname{Iic}(m)` of the corresponding functions
$`\sigma \to \mathbb{N}`. This translates Cauchy products of formal power series into multi-index
sums over boxes.

## Main results

* {forward}`Finsupp.card_le_prod_of_forall_le`: $`\#s \le \prod_i (r_i + 1)`.
* {forward}`Finsupp.sum_le_prod_mul_of_forall_le`: $`\sum_{m \in s} f(m) \le \prod_i (r_i + 1) C`
  when $`f \le C` on $`s`.
* {forward}`Finsupp.sum_antidiagonal_eq_sum_Iic_coe`: a sum over the antidiagonal of $`m` is the sum
  over $`\operatorname{Iic}(m)` (with $`m` coerced to a function) of the corresponding pairs of
  functions.
* {forward}`Finsupp.boundedEquivPiFin`: in finitely many variables, the multi-indices $`c` with
  $`c_i < n_i` for every $`i` correspond to the tuples in $`\prod_i \operatorname{Fin}(n_i)`.
-/

public section

open Finset

namespace Finsupp

variable {σ : Type*} [Fintype σ]

/-- A finite set of multi-indices bounded coordinatewise by {lean}`r` has at most
$`\prod_i (r_i + 1)` elements. -/
theorem card_le_prod_of_forall_le {s : Finset (σ →₀ ℕ)} {r : σ → ℕ}
    (h : ∀ m ∈ s, ∀ i, m i ≤ r i) : #s ≤ ∏ i, (r i + 1) := by
  classical
  calc #s ≤ #(Iic r) := card_le_card_of_injOn (⇑) (fun m hm ↦ mem_Iic.2 fun i ↦ h m hm i)
        DFunLike.coe_injective.injOn
    _ = ∏ i, (r i + 1) := by simp [Pi.card_Iic]

/-- A sum of terms bounded by $`C \ge 0` over a set of multi-indices bounded coordinatewise by
{lean}`r` is at most $`\prod_i (r_i + 1) C`. -/
theorem sum_le_prod_mul_of_forall_le {R : Type*} [CommSemiring R] [PartialOrder R]
    [IsOrderedRing R] {s : Finset (σ →₀ ℕ)} {r : σ → ℕ} (hs : ∀ m ∈ s, ∀ i, m i ≤ r i)
    {f : (σ →₀ ℕ) → R} {C : R} (hf : ∀ m ∈ s, f m ≤ C) (hC : 0 ≤ C) :
    ∑ m ∈ s, f m ≤ (∏ i, ((r i : R) + 1)) * C := by
  refine (sum_le_card_nsmul s f C hf).trans ?_
  rw [nsmul_eq_mul]
  gcongr
  simpa using Nat.mono_cast (α := R) (card_le_prod_of_forall_le hs)

/-- In finitely many variables, a sum over the antidiagonal of a multi-index {lean}`m` is the sum
over the box {lean}`Iic ⇑m` of functions $`\sigma \to \mathbb{N}`, the second index being $`m - b`
(with $`m` coerced to a function).
-/
theorem sum_antidiagonal_eq_sum_Iic_coe {M : Type*} [AddCommMonoid M] [DecidableEq σ]
    (F : (σ → ℕ) → (σ → ℕ) → M) (m : σ →₀ ℕ) :
    ∑ p ∈ antidiagonal m, F p.1 p.2 = ∑ b ∈ Iic (m : σ → ℕ), F b (m - b) := by
  refine sum_nbij' (·.1) (fun b ↦ (equivFunOnFinite.symm b, m - equivFunOnFinite.symm b)) ?_
    (fun b hb ↦ mem_antidiagonal.2 <| add_tsub_cancel_of_le fun i ↦ by simpa using mem_Iic.1 hb i)
    ?_ (fun b _ ↦ by simp) ?_
  -- The remaining goals concern a pair `(a, b)` in the antidiagonal, so `m = a + b`.
  all_goals
    rintro ⟨a, b⟩ h
    rw [mem_antidiagonal] at h
    subst h
  · simp
  · simp
  · rw [← coe_tsub, add_tsub_cancel_left]

end Finsupp

namespace Finsupp

variable {σ : Type*} [Finite σ]

/-- In finitely many variables, the multi-indices $`c` with $`c_i < n_i` for every $`i` correspond
to the tuples in {lean}`∀ i, Fin (n i)`. -/
noncomputable def boundedEquivPiFin (n : σ → ℕ) :
    {c : σ →₀ ℕ // ∀ i, c i < n i} ≃ ∀ i, Fin (n i) :=
  (equivFunOnFinite.subtypeEquiv fun _ ↦ Iff.rfl).trans
    (Equiv.subtypePiEquivPi.trans (Equiv.piCongrRight fun _ ↦ Fin.equivSubtype.symm))

@[simp]
theorem boundedEquivPiFin_apply (n : σ → ℕ) (c : {c : σ →₀ ℕ // ∀ i, c i < n i}) (i : σ) :
    boundedEquivPiFin n c i = ⟨c.val i, c.property i⟩ := by
  rfl

@[simp]
theorem boundedEquivPiFin_symm_apply_coe (n : σ → ℕ) (x : ∀ i, Fin (n i)) (i : σ) :
    ((boundedEquivPiFin n).symm x : σ →₀ ℕ) i = x i := by
  rfl

end Finsupp
