/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Data.ZMod.Defs
public import Mathlib.RingTheory.Trace.Defs
import Mathlib.FieldTheory.Finite.Trace
import TauCeti.Algebra.BigOperators.Ring.PowerSum
import scripts.DocRoles

set_option doc.verso true

/-!
# Power sums over finite fields

Let $`F` be a finite field with $`q` elements. Mathlib computes $`\sum_x x^m = 0` for $`m < q - 1`
({name}`FiniteField.sum_pow_lt_card_sub_one`) and, for every $`m \ne 0`, shows that the sum is $`-1`
when $`q - 1` divides $`m` and $`0` otherwise ({name}`FiniteField.sum_pow_of_ne_zero`). This file
deduces that for $`m < 2(q - 1)` the sum is $`-1` at $`m = q - 1` and $`0` otherwise. Consequently
the sum of the values of a polynomial of degree below $`2(q - 1)` is minus its coefficient of
$`X^{q - 1}`; this computes point counts of curves modulo the characteristic. The power sums also
give two sums used for Jacobi and Gauss sums.

## Main results

* {forward}`TauCeti.FiniteField.sum_pow_of_lt`:
  $`\sum_x x^m = (\text{if } m = q - 1 \text{ then } -1 \text{ else } 0)` for $`m < 2(q - 1)`.
* {forward}`TauCeti.FiniteField.sum_eval_of_natDegree_lt`:
  $`\sum_x g(x) = -\operatorname{coeff}(g, q - 1)` for a polynomial $`g` of degree below
  $`2(q - 1)`.
* {forward}`TauCeti.FiniteField.injective_iff_sum_pow`: a map $`a : F \to F` is injective exactly
  when $`\sum_c a(c)^t = 0` for $`t < q - 1` and $`\sum_c a(c)^{q - 1} \ne 0` (Lidl and
  Niederreiter, _Finite Fields_, 2nd ed., Lemma 7.3, p. 349, with the weaker last condition).
* {forward}`TauCeti.FiniteField.sum_pow_mul_one_sub_pow`: $`\sum_y y^{q - 2} (1 - y)^n = n` for
  $`n \le q - 1`.
* {forward}`TauCeti.FiniteField.sum_pow_mul_trace`: $`\sum_x x^{q - 2} \operatorname{Tr}(x) = -1`,
  where $`\operatorname{Tr}` is the trace to the prime field $`\mathbb{F}_p`. Since
  $`x^{q - 2} = x^{-1}` for $`x \ne 0` and $`\operatorname{Tr}(0) = 0`, this is
  $`\sum x^{-1} \operatorname{Tr}(x) = -1`.
-/

public section

open Finset

namespace TauCeti

namespace FiniteField

variable {F : Type*} [Field F] [Fintype F]

/-- The power sums $`\sum_x x^m` of a finite field of cardinality $`q`, for $`m < 2(q - 1)`. -/
theorem sum_pow_of_lt {m : ℕ} (hm' : m < 2 * (Fintype.card F - 1)) :
    ∑ x : F, x ^ m = if m = Fintype.card F - 1 then -1 else 0 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have := Fintype.one_lt_card (α := F)
    rw [_root_.FiniteField.sum_pow_lt_card_sub_one _ _ (by omega), ite_eq_right (by omega)]
  rw [_root_.FiniteField.sum_pow_of_ne_zero F m hm.ne']
  congr 1
  refine propext ⟨fun ⟨k, hk⟩ ↦ ?_, fun h ↦ h ▸ dvd_rfl⟩
  have hk1 : k = 1 := by
    rcases k with _ | _ | k
    · omega
    · rfl
    · nlinarith
  rw [hk, hk1, mul_one]

/-- The sum of the values of a polynomial {lean}`g` of degree below $`2(q - 1)` over a finite field
with $`q` elements is $`-\operatorname{coeff}(g, q - 1)`: of the power sums $`\sum_x x^m` with
$`m < 2(q - 1)`, only the one with $`m = q - 1` is nonzero, and it is $`-1`. -/
theorem sum_eval_of_natDegree_lt {g : Polynomial F}
    (hg : g.natDegree < 2 * (Fintype.card F - 1)) :
    ∑ x : F, g.eval x = -g.coeff (Fintype.card F - 1) := by
  simp_rw [Polynomial.eval_eq_sum_range' hg]
  rw [sum_comm]
  simp_rw [← mul_sum]
  rw [sum_eq_single_of_mem (Fintype.card F - 1) (mem_range.2 (by omega))]
  · rw [sum_pow_of_lt (by omega), ite_eq_left rfl, mul_neg_one]
  · intro m hm hm'
    rw [sum_pow_of_lt (mem_range.1 hm), ite_eq_right hm', mul_zero]

/-- *Power sum criterion* for injectivity: a map {lean}`a` of a finite field with $`q` elements to
itself is injective exactly when $`\sum_c a(c)^t = 0` for $`t < q - 1` and
$`\sum_c a(c)^{q - 1} \ne 0`. -/
theorem injective_iff_sum_pow {a : F → F} :
    Function.Injective a ↔ (∀ t < Fintype.card F - 1, ∑ c, a c ^ t = 0) ∧
      ∑ c, a c ^ (Fintype.card F - 1) ≠ 0 := by
  have hq := Fintype.one_lt_card (α := F)
  constructor
  · intro hinj
    have hS : ∀ t, ∑ c, a c ^ t = ∑ c : F, c ^ t :=
      fun t ↦ (Finite.injective_iff_bijective.1 hinj).sum_comp (· ^ t)
    simp only [hS]
    refine ⟨fun t ht ↦ _root_.FiniteField.sum_pow_lt_card_sub_one _ t ht, ?_⟩
    rw [sum_pow_of_lt (by omega), ite_eq_left rfl]
    exact neg_ne_zero.2 one_ne_zero
  · rintro ⟨h0, h1⟩
    refine Finite.injective_iff_surjective.2 fun b ↦ ?_
    by_contra hb
    push Not at hb
    have h1' : ∀ c, (a c - b) ^ (Fintype.card F - 1) = 1 :=
      fun c ↦ _root_.FiniteField.pow_card_sub_one_eq_one _ (sub_ne_zero.2 (hb c))
    apply h1
    rw [← Finset.sum_sub_pow_eq_sum_pow_of_sum_pow_eq_zero univ h0 b]
    simp [h1']

/-- The finite-field sum $`\sum_y y^{q - 2} (1 - y)^n` equals {lean}`n` for $`n \le q - 1`. -/
theorem sum_pow_mul_one_sub_pow {n : ℕ} (hn : n ≤ Fintype.card F - 1) :
    ∑ y : F, y ^ (Fintype.card F - 2) * (1 - y) ^ n = n := by
  have hq := Fintype.one_lt_card (α := F)
  have h : ∀ y : F, y ^ (Fintype.card F - 2) * (1 - y) ^ n =
      ∑ m ∈ range (n + 1), (-1) ^ m * (n.choose m : F) * y ^ (Fintype.card F - 2 + m) := by
    intro y
    rw [sub_eq_neg_add, add_pow, mul_sum]
    refine sum_congr rfl fun m _ ↦ ?_
    rw [neg_pow, one_pow, pow_add]
    ring
  simp_rw [h]
  rw [sum_comm]
  simp_rw [← mul_sum]
  rw [sum_eq_single 1]
  · rw [sum_pow_of_lt (by omega), ite_eq_left (by omega)]
    simp
  · intro m hm hm1
    rw [mem_range] at hm
    rw [sum_pow_of_lt (by omega), ite_eq_right (by omega), mul_zero]
  · intro h1
    rw [mem_range, not_lt] at h1
    rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp

/-- $`\sum_x x^{q - 2} \operatorname{Tr}(x) = -1` for the trace $`\operatorname{Tr}` to the prime
field. Since $`x^{q - 2} = x^{-1}` for $`x \ne 0` and the $`x = 0` term vanishes as
$`\operatorname{Tr}(0) = 0`, this is $`\sum_x x^{-1} \operatorname{Tr}(x) = -1`. -/
theorem sum_pow_mul_trace {p : ℕ} [hp : Fact p.Prime] [Algebra (ZMod p) F] :
    ∑ x : F, x ^ (Fintype.card F - 2) * algebraMap (ZMod p) F (Algebra.trace (ZMod p) F x) =
      -1 := by
  have hq := Fintype.one_lt_card (α := F)
  have hcard : Fintype.card F = p ^ Module.finrank (ZMod p) F := by
    rw [Module.card_eq_pow_finrank (K := ZMod p), ZMod.card]
  have hn : 0 < Module.finrank (ZMod p) F := by
    rcases Nat.eq_zero_or_pos (Module.finrank (ZMod p) F) with h | h
    · rw [h, pow_zero] at hcard; omega
    · exact h
  simp_rw [_root_.FiniteField.algebraMap_trace_eq_sum_pow, Nat.card_zmod, mul_sum, ← pow_add]
  rw [sum_comm, sum_eq_single_of_mem 0 (mem_range.2 hn)]
  · rw [pow_zero, sum_pow_of_lt (by omega), ite_eq_left (by omega)]
  · intro i hi hi0
    have hlt : p ^ i < Fintype.card F := hcard ▸ Nat.pow_lt_pow_right hp.out.one_lt (mem_range.1 hi)
    have hge : 2 ≤ p ^ i := le_trans hp.out.two_le (Nat.le_self_pow hi0 p)
    rw [sum_pow_of_lt (by omega), ite_eq_right (by omega)]

end FiniteField

end TauCeti
