/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Normed.Field.Lemmas
import scripts.DocRoles

set_option doc.verso true

/-!
# Li test functions

We define {forward (full := TauCeti.LFunctions.liTestFunction)}`liTestFunction` and compute its
values at index zero and input one, as well as its behavior under conjugation and under the
reflection $`s \mapsto 1 - \operatorname{conj}(s)` used in Li pairings. Its binomial expansion in
powers of $`1 / s` is {forward}`TauCeti.LFunctions.liTestFunction_eq_sum_range`. Both
{forward_lean (ns := TauCeti.LFunctions)}`liTestFunction n` and its reflection
$`s \mapsto \operatorname{conj}(\operatorname{liTestFunction}(k, 1 - \operatorname{conj}(s)))` decay
like $`1 / \|s\|` at infinity ({forward}`TauCeti.LFunctions.isBigO_liTestFunction`,
{forward}`TauCeti.LFunctions.isBigO_conj_liTestFunction_one_sub_conj`).

## References

* J. C. Lagarias, _Li coefficients for automorphic L-functions_, arXiv:math/0404394v4,
  Theorem 3.1, equations (3.3)–(3.4).
-/

public section

open Asymptotics Bornology Filter
open scoped ComplexConjugate

namespace TauCeti.LFunctions

/-- The Li test function $`G_n(s) = 1 - (1 - 1 / s)^n`. -/
noncomputable def liTestFunction (n : ℕ) (s : ℂ) : ℂ :=
  1 - (1 - 1 / s) ^ n

/-- Evaluating the {lean}`n`-th Li test function at {lean}`s` gives $`1 - (1 - 1 / s)^n`. -/
theorem liTestFunction_def (n : ℕ) (s : ℂ) : liTestFunction n s = 1 - (1 - 1 / s) ^ n := by
  rfl

/-- The binomial expansion $`G_n(s) = \sum_{j < n} C(n, j + 1) (-1)^j / s^{j + 1}`, written with the
values $`(-1)^j j! / s^{j + 1}` of the Mellin integrals of $`(\log x)^j` over $`(0, 1]`. -/
theorem liTestFunction_eq_sum_range (n : ℕ) (s : ℂ) :
    liTestFunction n s = ∑ j ∈ Finset.range n, (n.choose (j + 1) / j.factorial : ℂ) *
      ((-1) ^ j * j.factorial / s ^ (j + 1)) := by
  have h := add_pow (-(1 / s)) 1 n
  simp only [one_pow, mul_one, Finset.sum_range_succ' _ n, pow_zero, Nat.choose_zero_right,
    Nat.cast_one] at h
  rw [liTestFunction_def, show (1 : ℂ) - 1 / s = -(1 / s) + 1 by ring, h,
    show ∀ a : ℂ, 1 - (a + 1) = -a from fun a ↦ by ring, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
  field_simp
  ring

/-- The zeroth Li test function vanishes at every {lean}`s`. -/
@[simp]
theorem liTestFunction_zero (s : ℂ) : liTestFunction 0 s = 0 := by
  simp only [liTestFunction_def, pow_zero, sub_self]

/-- Every Li test function of positive index takes the value $`1` at input $`1`. -/
@[simp]
theorem liTestFunction_one (n : ℕ) : liTestFunction (n + 1) 1 = 1 := by
  simp only [liTestFunction_def, div_one, sub_self, zero_pow (Nat.succ_ne_zero n), sub_zero]

/-- The Li test functions commute with complex conjugation. -/
@[simp]
theorem liTestFunction_conj (n : ℕ) (s : ℂ) :
    liTestFunction n (conj s) = conj (liTestFunction n s) := by
  simp only [liTestFunction_def, map_sub, map_one, map_pow, map_div₀]

/-- At the reflected input $`1 - s`, the Li test function is
$`1 - (s / (s - 1))^n` provided $`s \ne 1`. -/
theorem liTestFunction_one_sub (n : ℕ) {s : ℂ} (hs : s ≠ 1) :
    liTestFunction n (1 - s) = 1 - (s / (s - 1)) ^ n := by
  have hratio : 1 - 1 / (1 - s) = s / (s - 1) := by
    grind
  rw [liTestFunction_def, hratio]

/-- At the reflected input {lean}`1 - conj s`, the conjugated Li test function is
$`1 - (s / (s - 1))^n` provided $`s \ne 1`. -/
theorem conj_liTestFunction_one_sub_conj (n : ℕ) {s : ℂ} (hs : s ≠ 1) :
    conj (liTestFunction n (1 - conj s)) = 1 - (s / (s - 1)) ^ n := by
  rw [← liTestFunction_conj, map_sub, map_one, Complex.conj_conj,
    liTestFunction_one_sub n hs]

/-- Li's test function $`G_n` decays like $`1 / \|s\|` at infinity. -/
theorem isBigO_liTestFunction (n : ℕ) :
    liTestFunction n =O[cobounded ℂ] fun s ↦ s⁻¹ := by
  have hφ : DifferentiableAt ℂ (fun z : ℂ ↦ 1 - (1 - z) ^ n) 0 := by fun_prop
  refine (hφ.isBigO_sub.comp_tendsto tendsto_inv₀_cobounded).congr (fun s ↦ ?_) fun s ↦ ?_ <;>
    simp [liTestFunction_def]

/-- The reflected test function $`\operatorname{conj}(G_k(1 - \operatorname{conj}(s)))` decays like
$`1 / \|s\|` at infinity. -/
theorem isBigO_conj_liTestFunction_one_sub_conj (k : ℕ) :
    (fun s ↦ conj (liTestFunction k (1 - conj s))) =O[cobounded ℂ] fun s ↦ s⁻¹ := by
  -- Away from `0` and `1` the function is `ψ (s⁻¹)` with `ψ z = 1 - ((1 - z)⁻¹) ^ k`.
  have hψ : DifferentiableAt ℂ (fun z : ℂ ↦ 1 - ((1 - z)⁻¹) ^ k) 0 :=
    (((differentiableAt_const _).sub differentiableAt_id).inv (by simp)).pow k
      |>.const_sub 1
  have h : (fun s : ℂ ↦ 1 - ((1 - s⁻¹)⁻¹) ^ k) =O[cobounded ℂ] fun s ↦ s⁻¹ := by
    simpa [Function.comp_def] using hψ.isBigO_sub.comp_tendsto tendsto_inv₀_cobounded
  refine h.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_cobounded_le_norm (E := ℂ) 2] with s hs
  have h0 : s ≠ 0 := by rintro rfl; norm_num at hs
  have h1 : s ≠ 1 := by rintro rfl; norm_num at hs
  rw [conj_liTestFunction_one_sub_conj k h1]
  congr 2
  field_simp

end TauCeti.LFunctions
