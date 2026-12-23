/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.AbsoluteValue.Equivalence
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.MeanInequalitiesPow
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import scripts.DocRoles

set_option doc.verso true

/-!
# Real powers of an absolute value

For a real absolute value $`v` and $`t > 0`, the function $`x \mapsto v x^t` is multiplicative, and
it is an absolute value equivalent to $`v` as soon as it satisfies the triangle inequality
({forward}`AbsoluteValue.rpow`). It need not when $`t > 1`: $`|\cdot|^2` on $`\mathbb{Q}` does not.
It does when it is bounded by the real absolute value on the natural numbers, that is, when
$`v n^t \le n` for every $`n : \mathbb{N}` ({forward}`AbsoluteValue.rpow_add_le_of_forall_natCast`).
The proof applies $`v` to the binomial expansion of $`(x + y)^n`, which gives
$`v(x + y)^n \le (n + 1) M^n` for every $`n`, where $`M^t = v x^t + v y^t`, and takes $`n`-th
roots.

This is what lets an absolute value of a field of characteristic zero be raised to the power that
makes it restrict to the real or a $`p`-adic absolute value on $`\mathbb{Q}`
({name (scope := "TauCeti.Analysis.AbsoluteValue.Place")}`AbsoluteValue.Place.exists_isEquiv_of_isNontrivial_under`).

## Main definitions

* {forward}`AbsoluteValue.rpow`: the absolute value $`x \mapsto v x^t`, for $`t > 0`, given its
  triangle inequality. The power of a nonarchimedean absolute value,
  {name (scope := "TauCeti.Analysis.AbsoluteValue.Nonarchimedean")}`AbsoluteValue.nonarchRpow`, is a
  special case.

## Main results

* {forward}`AbsoluteValue.isEquiv_rpow`: $`v` is equivalent to {forward}`AbsoluteValue.rpow`.
* {forward}`AbsoluteValue.rpow_add_le_of_forall_natCast`: the triangle inequality for
  $`x \mapsto v x^t` when $`v n^t \le n` on $`\mathbb{N}`.
* {forward}`AbsoluteValue.rpow_add_le_of_le_one`: the triangle inequality for $`x \mapsto v x^t`
  when $`0 \le t \le 1`.
* {forward}`AbsoluteValue.logb_two_apply_two_le_one`: $`\log_2 (v 2) \le 1` for every real absolute
  value $`v`.

The argument is the one of the source's triangle-inequality lemma for the normalization in Jz Pan's
lean-iwasawa ([acmepjz/lean-iwasawa](https://github.com/acmepjz/lean-iwasawa) at
[7666c16](https://github.com/acmepjz/lean-iwasawa/commit/7666c16), branch
[autoformalize.v1](https://github.com/acmepjz/lean-iwasawa/tree/autoformalize.v1), file
[Iwasawalib/NumberTheory/AbsoluteValue/Normalization.lean](https://github.com/acmepjz/lean-iwasawa/blob/7666c16/Iwasawalib/NumberTheory/AbsoluteValue/Normalization.lean),
Apache 2.0).

## References

* E. Artin, _Algebraic Numbers and Algebraic Functions_, Gordon and Breach, 1967, Chapter 1,
  Theorem 3.
* J. W. S. Cassels, _Local Fields_, Cambridge University Press, 1986, Chapter 2, Lemma 2.1.
-/

public section

namespace AbsoluteValue

section Semiring

variable {R : Type*} [Semiring R] (v : AbsoluteValue R ℝ) {t : ℝ} (ht : 0 < t)
  (hadd : ∀ x y, v (x + y) ^ t ≤ v x ^ t + v y ^ t)

/-- The power $`x \mapsto v x^t` of a real absolute value {lean}`v`, as an absolute value, when
$`t > 0` and it satisfies the triangle inequality {lean}`hadd`. -/
noncomputable def rpow : AbsoluteValue R ℝ where
  toFun x := v x ^ t
  map_mul' x y := by simp [Real.mul_rpow (v.nonneg x) (v.nonneg y)]
  nonneg' x := Real.rpow_nonneg (v.nonneg x) t
  eq_zero' x := by simp [Real.rpow_eq_zero (v.nonneg x) ht.ne']
  add_le' := hadd

@[simp]
theorem rpow_apply (x : R) : v.rpow ht hadd x = v x ^ t :=
  (rfl)

/-- A real absolute value {lean}`v` is equivalent to its power $`x \mapsto v x^t`. -/
theorem isEquiv_rpow : v.IsEquiv (v.rpow ht hadd) := fun x y ↦ by
  simp [Real.rpow_le_rpow_iff (v.nonneg x) (v.nonneg y) ht]

/-- *The triangle inequality for a power at most one.* For $`0 \le s \le 1`,
{lean}`v (x + y) ^ s ≤ v x ^ s + v y ^ s`, so $`x \mapsto v x^s` is an absolute value for
$`0 < s \le 1`. -/
theorem rpow_add_le_of_le_one {s : ℝ} (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1) (x y : R) :
    v (x + y) ^ s ≤ v x ^ s + v y ^ s :=
  (Real.rpow_le_rpow (v.nonneg _) (v.add_le x y) hs₀).trans <|
    Real.rpow_add_le_add_rpow (v.nonneg x) (v.nonneg y) hs₀ hs₁

variable {v} in
/-- The exponent $`\log_2 (v 2)` of an absolute value {lean}`v` is at most $`1`, by the triangle
inequality at $`1 + 1`. -/
theorem logb_two_apply_two_le_one : Real.logb 2 (v 2) ≤ 1 := by
  rcases eq_or_ne (v 2) 0 with h | h
  · simp [h]
  have : Nontrivial R := ⟨⟨2, 0, fun h0 ↦ h (by rw [h0, map_zero])⟩⟩
  have h2 : v 2 ≤ 2 := by simpa [one_add_one_eq_two] using v.add_le 1 1
  calc Real.logb 2 (v 2) ≤ Real.logb 2 2 :=
        Real.logb_le_logb_of_le one_lt_two ((v.nonneg 2).lt_of_ne' h) h2
    _ = 1 := Real.logb_self_eq_one one_lt_two

end Semiring

variable {R : Type*} [CommSemiring R] (v : AbsoluteValue R ℝ) {t : ℝ} (ht : 0 < t)
  (h : ∀ n : ℕ, v n ^ t ≤ n)

include ht h in
/-- If {lean}`v n ^ t ≤ n` for every natural number {lean}`n`, then each term
$`v(x)^k \cdot v(y)^{n - k} \cdot v(C(n, k))` of the binomial bound for {lean}`v ((x + y) ^ n)` is
at most $`M^n`, where $`M^t = v x^t + v y^t`. -/
private theorem apply_choose_mul_le (x y : R) (n k : ℕ) (hk : k ≤ n) :
    v x ^ k * v y ^ (n - k) * v (n.choose k) ≤ ((v x ^ t + v y ^ t) ^ t⁻¹) ^ n := by
  have hS : 0 ≤ v x ^ t + v y ^ t := by positivity
  have hl : (v x ^ k * v y ^ (n - k) * v (n.choose k)) ^ t ≤
      (v x ^ t) ^ k * (v y ^ t) ^ (n - k) * n.choose k := by
    rw [Real.mul_rpow (by positivity) (v.nonneg _), Real.mul_rpow (by positivity) (by positivity),
      Real.rpow_pow_comm (v.nonneg _), Real.rpow_pow_comm (v.nonneg _)]
    gcongr
    exact h _
  have hr : (((v x ^ t + v y ^ t) ^ t⁻¹) ^ n) ^ t = (v x ^ t + v y ^ t) ^ n := by
    rw [← Real.rpow_pow_comm (Real.rpow_nonneg hS _), Real.rpow_inv_rpow hS ht.ne']
  rw [← Real.rpow_le_rpow_iff (by positivity) (by positivity) ht, hr, add_pow]
  refine hl.trans <| (le_of_eq ?_).trans (Finset.single_le_sum (fun i _ ↦ by positivity)
    (Finset.mem_range_succ_iff.mpr hk))
  ring

include ht h in
/-- *The triangle inequality for a power of an absolute value.* If $`v n^t \le n` for every
natural number $`n`, then {lean}`v (x + y) ^ t ≤ v x ^ t + v y ^ t`. -/
theorem rpow_add_le_of_forall_natCast (x y : R) : v (x + y) ^ t ≤ v x ^ t + v y ^ t := by
  set M := (v x ^ t + v y ^ t) ^ t⁻¹
  have hS : 0 ≤ v x ^ t + v y ^ t := by positivity
  have hM : M ^ t = v x ^ t + v y ^ t := Real.rpow_inv_rpow hS ht.ne'
  rcases subsingleton_or_nontrivial R with _ | _
  · simp [Subsingleton.elim (x + y) 0, Real.zero_rpow ht.ne', hS]
  rcases (Real.rpow_nonneg hS t⁻¹).eq_or_lt with hM0 | hM0
  · -- `M = 0` forces `x = 0` and `y = 0`.
    have h0 := (Real.rpow_eq_zero hS (inv_ne_zero ht.ne')).mp hM0.symm
    obtain ⟨hx, hy⟩ := (add_eq_zero_iff_of_nonneg (by positivity) (by positivity)).mp h0
    rw [Real.rpow_eq_zero (v.nonneg _) ht.ne', v.eq_zero] at hx hy
    simp [hx, hy, Real.zero_rpow ht.ne']
  -- `v (x + y) ^ n ≤ (n + 1) * M ^ n` for every `n`, so `v (x + y) ≤ M`.
  have hn (n : ℕ) : (v (x + y) / M) ^ n ≤ 1 * (1 + n) ^ (1 : ℝ) := by
    rw [div_pow, div_le_iff₀ (by positivity), Real.rpow_one, one_mul, add_comm (1 : ℝ),
      ← v.map_pow, add_pow]
    refine (v.sum_le _ _).trans ?_
    calc ∑ k ∈ Finset.range (n + 1), v (x ^ k * y ^ (n - k) * n.choose k)
        ≤ ∑ _k ∈ Finset.range (n + 1), M ^ n := Finset.sum_le_sum fun k hk ↦ by
          rw [map_mul, map_mul, map_pow, map_pow]
          exact apply_choose_mul_le v ht h x y n k (Finset.mem_range_succ_iff.mp hk)
      _ = (n + 1) * M ^ n := by simp
  have hle : v (x + y) ≤ M := (div_le_one hM0).mp (Real.le_one_of_forall_pow_le_mul_rpow hn)
  exact (Real.rpow_le_rpow (v.nonneg _) hle ht.le).trans_eq hM

end AbsoluteValue
