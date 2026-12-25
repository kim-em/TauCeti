/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.AddChar
public import TauCeti.NumberTheory.Padics.Distribution.Amice.Mahler
import Mathlib.Data.Nat.Choose.Dvd
import scripts.DocRoles

set_option doc.verso true

/-!
# Analyticity of the additive characters of $`\mathbb{Z}_p`

For $`t` with $`t^n \to 0` in a complete ultrametric normed $`\mathbb{Z}_p`-algebra $`R`, Mathlib's
{name}`PadicInt.addChar_of_value_at_one` applied to $`t` is the continuous character
$`\chi_t(x) = (1 + t)^x`, the Mahler series $`\sum_n t^n \binom{x}{n}`. This file expands $`\chi_t`
on the discs of level $`h`.

When $`R` is moreover a normed $`\mathbb{Q}_p`-module, the Mahler coefficient $`t^n` is
$`\lfloor n / p^h\rfloor! c_n` with Amice coordinate

$`c_n = t^n / \lfloor n / p^h\rfloor!`   ({forward}`TauCeti.amiceCharCoeff`).

The weight bound $`r_h^n \le \|\lfloor n / p^h\rfloor!\|`, with $`r_h = p^{-1 / ((p - 1) p^h)}`,
shows that these coordinates tend to zero, and have norm at most one, when $`\|t\| < r_h`. Amice's
map then sends them to a coefficient vector in the analytic stage $`\operatorname{LA}_h(R)` whose
evaluation is $`\chi_t` ({forward}`TauCeti.AnalyticStage.eval_addCharExpansion`): the character is
analytic on every disc $`a + p^h\mathbb{Z}_p`. When the norm of $`R` is multiplicative, as over a
normed field, the expansion on each disc has Gauss norm exactly one, its constant term being
$`\chi_t(a)`, of norm one.

For a multiplicative norm the Amice coordinates tend to zero _exactly_ when $`\|t\| < r_h`
({forward}`TauCeti.tendsto_amiceCharCoeff_iff`): on the boundary and beyond, along $`n = p^{h + k}`
they keep norm at least $`p^{-1 / (p - 1)}`, the weight bound being sharp there. Since $`r_h \to 1`,
every continuous character of $`\mathbb{Z}_p` with values in a complete normed field over
$`\mathbb{Q}_p`, or more generally in such an algebra with multiplicative norm, is analytic at some
level ({forward}`TauCeti.AnalyticStage.exists_eval_eq_addChar`). For a general Banach algebra,
$`\|t\| < r_h` remains a sufficient condition, and the expansion has norm exactly one.

Conversely, for a multiplicative norm $`\chi_t` lies in the image of $`\operatorname{LA}_h(K)` only
when $`\|t\| < r_h` ({forward}`TauCeti.AnalyticStage.exists_eval_eq_addChar_iff`). By Amice's
theorem a continuous function is analytic on the discs of level $`h` exactly when its Mahler
coefficients divided by $`\lfloor n / p^h\rfloor!` tend to zero
({name}`TauCeti.AnalyticStage.mem_range_eval_iff`), and for $`\chi_t` these quotients are the Amice
coordinates $`t^n / \lfloor n / p^h\rfloor!`.

The condition $`\|t\| < r_h` can be read on the value $`\chi_t(p^h) = (1 + t)^{p^h}`: for a
multiplicative ultrametric norm, $`\|t\| < r_h` exactly when
$`\|(1 + t)^{p^h} - 1\| < r_0 = p^{-1 / (p - 1)}`, the radius of convergence of the $`p`-adic
exponential ({forward}`TauCeti.norm_one_add_pow_sub_one_lt_iff`). One step
$`t \mapsto (1 + t)^p - 1` compares $`r_{h+1}` with $`r_h = r_{h+1}^p`: inside $`r_0` the binomial
term $`p t` keeps $`(1 + t)^p - 1` inside $`r_0`, while beyond $`r_0` the term $`t^p` dominates.

## Main definitions

* {forward}`TauCeti.amiceCharCoeff` applied to $`p`, $`h`, $`t` and $`n`: the Amice coordinate
  $`t^n / \lfloor n / p^h\rfloor!` of $`\chi_t` at level $`h`.
* {forward}`TauCeti.AnalyticStage.addCharExpansion` applied to $`p`, $`h`, $`t` and a proof
  of $`\|t\| < r_h`: the expansion of $`\chi_t` in $`\operatorname{LA}_h(R)`.

## Main results

* {forward}`TauCeti.tendsto_amiceCharCoeff`: the Amice coordinates tend to zero when $`\|t\| < r_h`.
* {forward}`TauCeti.tendsto_amiceCharCoeff_iff`: for a multiplicative norm, they tend to zero
  exactly when $`\|t\| < r_h`; {forward}`TauCeti.le_norm_amiceCharCoeff_pow` is the subsequence
  detecting the failure.
* {forward}`TauCeti.not_tendsto_amiceCharCoeff_one_and_tendsto_amiceCharCoeff_two`: at $`p = 2`, a
  parameter of norm $`2^{-1 / 2}` fails the criterion at level one and satisfies it at level two.
* {forward}`TauCeti.AnalyticStage.eval_addCharExpansion`: the expansion evaluates to $`\chi_t`.
* {forward}`TauCeti.AnalyticStage.norm_addCharExpansion`: the expansion has norm exactly one.
* {forward}`TauCeti.AnalyticStage.isGreatest_norm_addCharExpansion`: for a multiplicative norm, the
  expansion has Gauss norm exactly one on each disc.
* {forward}`TauCeti.AnalyticStage.exists_eval_eq_addChar_iff`: for a multiplicative norm, $`\chi_t`
  is analytic on the discs of level $`h` exactly when $`\|t\| < r_h`.
* {forward}`TauCeti.AnalyticStage.exists_eval_eq_addChar`: every continuous character of
  $`\mathbb{Z}_p` with values in a complete normed field over $`\mathbb{Q}_p` is analytic at some
  level.
* {forward}`TauCeti.norm_one_add_pow_sub_one_lt_iff`: for a multiplicative norm, $`\|t\| < r_h`
  exactly when $`\|(1 + t)^{p^h} - 1\| < r_0`;
  {forward}`TauCeti.norm_one_add_pow_sub_one_lt_of_norm_lt` is the sufficient direction for a
  submultiplicative norm.
* {forward}`TauCeti.norm_sub_one_lt_amiceRadius_of_pow_eq_one`: for a multiplicative norm, a
  $`p^h`-th root of unity $`\eta` satisfies $`\|\eta - 1\| < r_h`;
  {forward}`TauCeti.norm_pow_sub_one_lt_one_of_pow_eq_one` is its consequence $`\|\zeta^j - 1\| < 1`
  in a normed field over $`\mathbb{Q}_p`.

## References

* Y. Amice, _Interpolation p-adique_, Bull. Soc. Math. France 92 (1964), 117–180.
* P. Colmez, _Fonctions d'une variable p-adique_, Astérisque 330 (2010), §I.4.
-/

public section

open Filter Topology Nat
open scoped ZeroAtInfty

variable {p : ℕ} [hp : Fact p.Prime]

namespace TauCeti

/-! ### The Amice coordinates of a character -/

section Coordinates

variable {R : Type*} [NormedRing R] [Module ℚ_[p] R]

variable (p) in
/-- The Amice coordinate $`t^n / \lfloor n / p^h\rfloor!` at level {lean}`h` of the character
$`x \mapsto (1 + t)^x`, whose Mahler coefficients are the powers $`t^n`. The factorial is inverted
in $`\mathbb{Q}_p`. -/
noncomputable def amiceCharCoeff (h : ℕ) (t : R) (n : ℕ) : R :=
  ((n / p ^ h)! : ℚ_[p])⁻¹ • t ^ n

/-- The defining formula of the Amice coordinate. -/
theorem amiceCharCoeff_def (h : ℕ) (t : R) (n : ℕ) :
    amiceCharCoeff p h t n = ((n / p ^ h)! : ℚ_[p])⁻¹ • t ^ n :=
  (rfl)

/-- Multiplying the Amice coordinate by $`\lfloor n / p^h\rfloor!` recovers the Mahler coefficient
$`t^n`. -/
theorem factorial_smul_amiceCharCoeff (h : ℕ) (t : R) (n : ℕ) :
    (n / p ^ h)! • amiceCharCoeff p h t n = t ^ n := by
  rw [amiceCharCoeff_def, ← Nat.cast_smul_eq_nsmul ℚ_[p], smul_smul,
    mul_inv_cancel₀ (by exact_mod_cast factorial_ne_zero _), one_smul]

variable [IsBoundedSMul ℚ_[p] R]

/-- The Amice coordinate has norm at most $`\|t^n\| / \|\lfloor n / p^h\rfloor!\|`. -/
theorem norm_amiceCharCoeff_le (h : ℕ) (t : R) (n : ℕ) :
    ‖amiceCharCoeff p h t n‖ ≤ ‖t ^ n‖ / ‖((n / p ^ h)! : ℚ_[p])‖ := by
  rw [amiceCharCoeff_def, div_eq_inv_mul, ← norm_inv]
  exact norm_smul_le _ _

/-- For $`n \ge 1` the Amice coordinate has norm at most $`(\|t\| / r_h)^n`. -/
private theorem norm_amiceCharCoeff_le_div_pow {h n : ℕ} (t : R) (hn : n ≠ 0) :
    ‖amiceCharCoeff p h t n‖ ≤ (‖t‖ / amiceRadius p h) ^ n := by
  have hr := (pow_pos (amiceRadius_pos (p := p) h) n)
  refine (norm_amiceCharCoeff_le h t n).trans ?_
  rw [div_pow]
  exact div_le_div₀ (by positivity) (norm_pow_le' t (Nat.pos_of_ne_zero hn)) hr
    (amiceRadius_pow_le_norm_factorial h n)

/-- *The Amice coordinates of $`\chi_t` tend to zero* when $`\|t\| < r_h`. -/
theorem tendsto_amiceCharCoeff {h : ℕ} {t : R} (ht : ‖t‖ < amiceRadius p h) :
    Tendsto (amiceCharCoeff p h t) atTop (𝓝 0) := by
  have hr := amiceRadius_pos (p := p) h
  refine squeeze_zero_norm' (eventually_atTop.mpr ⟨1, fun n hn ↦
    norm_amiceCharCoeff_le_div_pow t (Nat.one_le_iff_ne_zero.mp hn)⟩) ?_
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) ((div_lt_one hr).mpr ht)

/-- When $`\|t\| \le r_h`, every Amice coordinate of $`\chi_t` has norm at most one. -/
theorem norm_amiceCharCoeff_le_one [NormOneClass R] {h : ℕ} {t : R}
    (ht : ‖t‖ ≤ amiceRadius p h) (n : ℕ) : ‖amiceCharCoeff p h t n‖ ≤ 1 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [amiceCharCoeff_def]
  · have hr := amiceRadius_pos (p := p) h
    exact (norm_amiceCharCoeff_le_div_pow t hn).trans
      (pow_le_one₀ (by positivity) ((div_le_one hr).mpr ht))

end Coordinates

section NormMulClass

variable {K : Type*} [NormedRing K] [NormMulClass K] [NormOneClass K] [Module ℚ_[p] K]
  [NormSMulClass ℚ_[p] K]

/-- For a multiplicative norm, the Amice coordinate has norm exactly
$`\|t\|^n / \|\lfloor n / p^h\rfloor!\|`. -/
theorem norm_amiceCharCoeff (h : ℕ) (t : K) (n : ℕ) :
    ‖amiceCharCoeff p h t n‖ = ‖t‖ ^ n / ‖((n / p ^ h)! : ℚ_[p])‖ := by
  rw [amiceCharCoeff_def, norm_smul, norm_inv, norm_pow, inv_mul_eq_div]

/-- *The Amice coordinates do not tend to zero on and beyond the boundary.* If $`r_h \le \|t\|`,
then along $`n = p^{h + k}` the Amice coordinate of $`\chi_t` has norm at least $`p^{-1 / (p - 1)}`.
-/
theorem le_norm_amiceCharCoeff_pow {h : ℕ} {t : K} (ht : amiceRadius p h ≤ ‖t‖) (k : ℕ) :
    (p : ℝ) ^ (-(1 / ((p : ℝ) - 1))) ≤ ‖amiceCharCoeff p h t (p ^ (h + k))‖ := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have hr := pow_pos (amiceRadius_pos (p := p) h) (p ^ (h + k))
  rw [norm_amiceCharCoeff, pow_add, Nat.mul_div_cancel_left _ (pow_pos hp.out.pos h),
    norm_factorial_pow_eq_mul_amiceRadius_pow h k, le_div_iff₀ (by positivity), ← mul_assoc,
    Real.rpow_neg hp0.le, inv_mul_cancel₀ (by positivity), one_mul, ← pow_add]
  exact pow_le_pow_left₀ (amiceRadius_pos h).le ht _

/-- *The coefficient criterion for analyticity of $`\chi_t`.* For a multiplicative norm, the Amice
coordinates $`t^n / \lfloor n / p^h\rfloor!` tend to zero exactly when
$`\|t\| < r_h = p^{-1 / ((p - 1) p^h)}`. -/
theorem tendsto_amiceCharCoeff_iff {h : ℕ} {t : K} :
    Tendsto (amiceCharCoeff p h t) atTop (𝓝 0) ↔ ‖t‖ < amiceRadius p h := by
  refine ⟨fun hlim ↦ ?_, tendsto_amiceCharCoeff⟩
  by_contra! ht
  have hpos : (0 : ℝ) < (p : ℝ) ^ (-(1 / ((p : ℝ) - 1))) :=
    Real.rpow_pos_of_pos (by exact_mod_cast hp.out.pos) _
  have hsub : Tendsto (fun k ↦ p ^ (h + k)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hp.out.one_lt).comp
      (tendsto_atTop_mono (fun k ↦ Nat.le_add_left k h) tendsto_id)
  obtain ⟨k, hk⟩ := ((tendsto_zero_iff_norm_tendsto_zero.mp (hlim.comp hsub)).eventually
    (gt_mem_nhds hpos)).exists
  exact (le_norm_amiceCharCoeff_pow ht k).not_gt hk

/-- *A parameter on the level-one boundary at $`p = 2`.* If $`\|t\| = 2^{-1 / 2}`, then the Amice
coordinates of $`\chi_t` do not tend to zero at level one, where $`r_1 = 2^{-1 / 2}`, but do at
level two, where $`r_2 = 2^{-1 / 4}`. -/
theorem not_tendsto_amiceCharCoeff_one_and_tendsto_amiceCharCoeff_two [Module ℚ_[2] K]
    [NormSMulClass ℚ_[2] K] {t : K} (ht : ‖t‖ = (2 : ℝ) ^ (-(1 / 2 : ℝ))) :
    ¬ Tendsto (amiceCharCoeff 2 1 t) atTop (𝓝 0) ∧ Tendsto (amiceCharCoeff 2 2 t) atTop (𝓝 0) := by
  rw [tendsto_amiceCharCoeff_iff, tendsto_amiceCharCoeff_iff, ht, amiceRadius_def,
    amiceRadius_def]
  norm_num

end NormMulClass

/-! ### The radius $`r_h` read through $`(1 + t)^{p^h}` -/

section OneAddPow

section Bound

variable {R : Type*} [NormedRing R] [Module ℚ_[p] R]

/-- The middle binomial terms: $`(1 + t)^p - 1 - t^p = \sum_{0 < i < p} \binom{p}{i} t^i`. -/
theorem one_add_pow_prime_sub_one_sub_pow (t : R) :
    (1 + t) ^ p - 1 - t ^ p = ∑ i ∈ Finset.Ico 1 p, ((p.choose i : ℕ) : ℚ_[p]) • t ^ i := by
  rw [add_comm, (Commute.one_right t).add_pow, Finset.sum_range_succ,
    Finset.sum_range_eq_add_Ico _ hp.out.pos]
  simp only [one_pow, mul_one, pow_zero, Nat.choose_zero_right, Nat.choose_self, Nat.cast_one,
    Nat.cast_smul_eq_nsmul, nsmul_eq_mul, Nat.cast_comm]
  abel

variable [IsBoundedSMul ℚ_[p] R]

/-- Each middle binomial term has norm at most $`p^{-1} \|t\|^i`, since {lean}`p` divides
{lean}`p.choose i`. -/
theorem norm_choose_smul_pow_le {i : ℕ} (hi : i ∈ Finset.Ico 1 p) (t : R) :
    ‖((p.choose i : ℕ) : ℚ_[p]) • t ^ i‖ ≤ (p : ℝ)⁻¹ * ‖t‖ ^ i := by
  rw [Finset.mem_Ico] at hi
  obtain ⟨m, hm⟩ := hp.out.dvd_choose_self (by omega) hi.2
  have hnorm : ‖((p.choose i : ℕ) : ℚ_[p])‖ ≤ (p : ℝ)⁻¹ := by
    rw [hm, Nat.cast_mul, norm_mul, Padic.norm_p]
    exact mul_le_of_le_one_right (by positivity) (by simpa using Padic.norm_int_le_one m)
  exact (norm_smul_le _ _).trans
    (mul_le_mul hnorm (norm_pow_le' t hi.1) (norm_nonneg _) (by positivity))

variable [IsUltrametricDist R]

/-- Inside the radius $`r_0`, raising $`1 + t` to the power {lean}`p` stays inside it:
$`\|(1 + t)^p - 1\| < r_0` when $`\|t\| \le r_0`. -/
private theorem norm_one_add_pow_prime_sub_one_lt_of_le {t : R} (ht : ‖t‖ ≤ amiceRadius p 0) :
    ‖(1 + t) ^ p - 1‖ < amiceRadius p 0 := by
  have hr := amiceRadius_pos (p := p) 0
  have hr1 := (amiceRadius_lt_one (p := p) 0).le
  have hp1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
  -- `‖tᵖ‖ ≤ r_0 ^ p = p⁻¹ r_0` and every middle term has norm at most `p⁻¹ ‖t‖ ≤ p⁻¹ r_0`.
  have hpow : ‖t ^ p‖ ≤ (p : ℝ)⁻¹ * amiceRadius p 0 := by
    rw [← amiceRadius_zero_pow_sub_one, pow_sub_one_mul hp.out.ne_zero]
    exact (norm_pow_le' t hp.out.pos).trans (pow_le_pow_left₀ (norm_nonneg t) ht p)
  have hmid : ‖(1 + t) ^ p - 1 - t ^ p‖ ≤ (p : ℝ)⁻¹ * amiceRadius p 0 := by
    rw [one_add_pow_prime_sub_one_sub_pow]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i hi ↦ ?_
    refine (norm_choose_smul_pow_le hi t).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact (pow_le_of_le_one (norm_nonneg t) (ht.trans hr1)
      (by have := (Finset.mem_Ico.mp hi).1; omega)).trans ht
  rw [← add_sub_cancel (t ^ p) ((1 + t) ^ p - 1)]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt ?_
  exact (max_le hpow hmid).trans_lt (mul_lt_of_lt_one_left hr hp1)

/-- Beyond the radius $`r_0`, the term $`t^p` dominates the middle binomial terms:
$`\|(1 + t)^p - 1 - t^p\| < \|t\|^p`. -/
private theorem norm_one_add_pow_prime_sub_one_sub_pow_lt {t : R}
    (ht : amiceRadius p 0 < ‖t‖) : ‖(1 + t) ^ p - 1 - t ^ p‖ < ‖t‖ ^ p := by
  have hr := amiceRadius_pos (p := p) 0
  have hr1 := (amiceRadius_lt_one (p := p) 0).le
  rw [one_add_pow_prime_sub_one_sub_pow]
  obtain ⟨i, hi, hle⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty
    ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, hp.out.one_lt⟩⟩
    fun i ↦ ((p.choose i : ℕ) : ℚ_[p]) • t ^ i
  refine hle.trans_lt ((norm_choose_smul_pow_le hi t).trans_lt ?_)
  obtain ⟨hi1, hip⟩ := Finset.mem_Ico.mp hi
  -- `p⁻¹ = r_0 ^ (p - 1) ≤ r_0 ^ (p - i) < ‖t‖ ^ (p - i)`
  have hlt : (p : ℝ)⁻¹ < ‖t‖ ^ (p - i) := by
    rw [← amiceRadius_zero_pow_sub_one]
    exact (pow_le_pow_of_le_one hr.le hr1 (by omega)).trans_lt
      (pow_lt_pow_left₀ ht hr.le (by omega))
  rw [← pow_sub_mul_pow ‖t‖ hip.le]
  exact mul_lt_mul_of_pos_right hlt (pow_pos (hr.trans ht) i)

/-- Beyond the radius $`r_0`, $`\|(1 + t)^p - 1\| \le \|t\|^p`. -/
private theorem norm_one_add_pow_prime_sub_one_le {t : R} (ht : amiceRadius p 0 < ‖t‖) :
    ‖(1 + t) ^ p - 1‖ ≤ ‖t‖ ^ p := by
  rw [← add_sub_cancel (t ^ p) ((1 + t) ^ p - 1)]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans
    (max_le (norm_pow_le' t hp.out.pos) (norm_one_add_pow_prime_sub_one_sub_pow_lt ht).le)

/-- One step of the radius comparison: $`\|t\| < r_{h+1}` implies $`\|(1 + t)^p - 1\| < r_h`. -/
private theorem norm_one_add_pow_prime_sub_one_lt {h : ℕ} {t : R}
    (ht : ‖t‖ < amiceRadius p (h + 1)) : ‖(1 + t) ^ p - 1‖ < amiceRadius p h := by
  rcases le_or_gt ‖t‖ (amiceRadius p 0) with h0 | h0
  · exact (norm_one_add_pow_prime_sub_one_lt_of_le h0).trans_le
      (strictMono_amiceRadius.monotone (Nat.zero_le h))
  · rw [← amiceRadius_succ_pow]
    exact (norm_one_add_pow_prime_sub_one_le h0).trans_lt
      (pow_lt_pow_left₀ ht (norm_nonneg t) hp.out.ne_zero)

/-- *The radius $`r_h` through $`(1 + t)^{p^h}`, sufficient direction.* In an ultrametric normed
ring with bounded $`\mathbb{Q}_p`-action, $`\|t\| < r_h` implies $`\|(1 + t)^{p^h} - 1\| < r_0`,
where $`r_0 = p^{-1 / (p - 1)}` is the radius of convergence of the {lean}`p`-adic exponential. -/
theorem norm_one_add_pow_sub_one_lt_of_norm_lt {h : ℕ} {t : R} (ht : ‖t‖ < amiceRadius p h) :
    ‖(1 + t) ^ p ^ h - 1‖ < amiceRadius p 0 := by
  induction h generalizing t with
  | zero => simpa using ht
  | succ h ih =>
    rw [pow_succ', pow_mul, ← add_sub_cancel 1 ((1 + t) ^ p)]
    exact ih (norm_one_add_pow_prime_sub_one_lt ht)

end Bound

variable {K : Type*} [NormedRing K] [NormMulClass K] [NormOneClass K] [Module ℚ_[p] K]
  [NormSMulClass ℚ_[p] K] [IsUltrametricDist K]

/-- One step of the radius comparison for a multiplicative norm:
$`\|(1 + t)^p - 1\| < r_h` exactly when $`\|t\| < r_{h+1}`. -/
private theorem norm_one_add_pow_prime_sub_one_lt_iff {h : ℕ} {t : K} :
    ‖(1 + t) ^ p - 1‖ < amiceRadius p h ↔ ‖t‖ < amiceRadius p (h + 1) := by
  refine ⟨fun hs ↦ ?_, norm_one_add_pow_prime_sub_one_lt⟩
  rcases le_or_gt ‖t‖ (amiceRadius p 0) with h0 | h0
  · exact h0.trans_lt (strictMono_amiceRadius (Nat.succ_pos h))
  · -- beyond `r_0` the norm of `(1 + t) ^ p - 1` is exactly `‖t‖ ^ p`
    have heq : ‖(1 + t) ^ p - 1‖ = ‖t‖ ^ p := by
      have hlt := norm_one_add_pow_prime_sub_one_sub_pow_lt h0
      rw [← add_sub_cancel (t ^ p) ((1 + t) ^ p - 1),
        IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_pow]; exact hlt.ne'),
        norm_pow, max_eq_left hlt.le]
    rw [heq, ← amiceRadius_succ_pow] at hs
    exact lt_of_pow_lt_pow_left₀ p (amiceRadius_pos _).le hs

/-- *The radius $`r_h` through $`(1 + t)^{p^h}`.* For a multiplicative ultrametric norm,
$`\|t\| < r_h = p^{-1 / ((p - 1) p^h)}` exactly when $`\|(1 + t)^{p^h} - 1\| < r_0`, where
$`r_0 = p^{-1 / (p - 1)}` is the radius of convergence of the {lean}`p`-adic exponential. Thus the
analyticity criterion {forward}`TauCeti.AnalyticStage.exists_eval_eq_addChar_iff` for $`\chi_t` at
level {lean}`h` says equivalently that $`\chi_t(p^h) - 1` lies in the disc of convergence of the
exponential. -/
theorem norm_one_add_pow_sub_one_lt_iff {h : ℕ} {t : K} :
    ‖(1 + t) ^ p ^ h - 1‖ < amiceRadius p 0 ↔ ‖t‖ < amiceRadius p h := by
  induction h generalizing t with
  | zero => simp
  | succ h ih =>
    rw [pow_succ', pow_mul, ← add_sub_cancel 1 ((1 + t) ^ p), ih,
      norm_one_add_pow_prime_sub_one_lt_iff]

/-- *The $`p^h`-th roots of unity lie in the disc of radius $`r_h` about one.* For a multiplicative
ultrametric norm, $`\eta^{p^h} = 1` implies $`\|\eta - 1\| < r_h`. -/
theorem norm_sub_one_lt_amiceRadius_of_pow_eq_one {h : ℕ} {η : K} (hη : η ^ p ^ h = 1) :
    ‖η - 1‖ < amiceRadius p h := by
  rw [← norm_one_add_pow_sub_one_lt_iff, add_sub_cancel, hη, sub_self, norm_zero]
  exact amiceRadius_pos 0

end OneAddPow

/-- *The powers of a $`p^h`-th root of unity lie in the open unit disc about one*, in an ultrametric
normed field over $`\mathbb{Q}_p`: if $`\zeta^{p^h} = 1`, then $`\|\zeta^j - 1\| < 1` for every
{lean}`j`.
-/
theorem norm_pow_sub_one_lt_one_of_pow_eq_one {K : Type*} [NormedField K] [Module ℚ_[p] K]
    [IsBoundedSMul ℚ_[p] K] [IsUltrametricDist K] {h : ℕ} {ζ : K} (hζ : ζ ^ p ^ h = 1) (j : ℕ) :
    ‖ζ ^ j - 1‖ < 1 := by
  have := NormedDivisionRing.toNormSMulClass (α := ℚ_[p]) (β := K)
  refine (norm_sub_one_lt_amiceRadius_of_pow_eq_one (h := h) ?_).trans
    (amiceRadius_lt_one (p := p) h)
  rw [pow_right_comm, hζ, one_pow]

/-! ### The expansion of a character on the discs of level $`h` -/

namespace AnalyticStage

variable {R : Type*} [NormedRing R] [Algebra ℤ_[p] R] [IsBoundedSMul ℤ_[p] R] [Module ℚ_[p] R]
  [IsBoundedSMul ℚ_[p] R] [IsUltrametricDist R] [CompleteSpace R]

variable (p) in
/-- *The expansion of the character $`x \mapsto (1 + t)^x` on the discs of level {lean}`h`*, for
$`\|t\| < r_h`: the image under Amice's map of the Amice coordinates
$`t^n / \lfloor n / p^h\rfloor!`. -/
noncomputable def addCharExpansion (h : ℕ) (t : R) (ht : ‖t‖ < amiceRadius p h) :
    AnalyticStage p h R :=
  amiceMap p h ℤ_[p] <| ZeroAtInftyContinuousMap.mkOfDiscrete (amiceCharCoeff p h t) <| by
    rw [Nat.cofinite_eq_atTop]
    exact tendsto_amiceCharCoeff ht

/-- The coefficients of the expansion of $`\chi_t`: on the disc of $`a`, the coefficient of $`w^k`
is the sum over $`n` of the $`k`-th coefficient of Amice's polynomial
{name}`TauCeti.amicePolynomial` applied to $`p`, $`h`, $`n` and a.val, times the Amice coordinate
$`t^n / \lfloor n / p^h\rfloor!`. -/
theorem addCharExpansion_apply {h : ℕ} {t : R} (ht : ‖t‖ < amiceRadius p h)
    (i : ZMod (p ^ h) × ℕ) :
    addCharExpansion p h t ht i =
      ∑' n, (amicePolynomial p h n (i.1.val : ℤ_[p])).coeff i.2 • amiceCharCoeff p h t n := by
  rw [addCharExpansion, amiceMap_apply, ZeroAtInftyContinuousMap.coe_mkOfDiscrete]

variable (S : Type*) [Semiring S] [Module S R] [ContinuousConstSMul S R] [SMulCommClass ℤ_[p] S R]

/-- *The character $`\chi_t` is analytic on the discs of level {lean}`h`* when $`\|t\| < r_h`: its
expansion evaluates to $`x \mapsto (1 + t)^x`. (The hypothesis {lean}`hr`, needed to name the
character, follows from {lean}`ht`.) -/
theorem eval_addCharExpansion {h : ℕ} {t : R} (ht : ‖t‖ < amiceRadius p h)
    (hr : Tendsto (t ^ ·) atTop (𝓝 0)) :
    ⇑(eval S (addCharExpansion p h t ht)) = PadicInt.addChar_of_value_at_one t hr := by
  -- `addCharExpansion` uses Amice's map over `ℤ_p`; both maps sum the same vectors.
  rw [PadicInt.coe_addChar_of_value_at_one, addCharExpansion,
    (hasSum_amiceMap ℤ_[p] _).unique (hasSum_amiceMap S _), eval_amiceMap]
  simp only [ZeroAtInftyContinuousMap.coe_mkOfDiscrete, factorial_smul_amiceCharCoeff]

/-- The expansion of $`\chi_t` has norm at most one. -/
theorem norm_addCharExpansion_le [NormOneClass R] {h : ℕ} {t : R}
    (ht : ‖t‖ < amiceRadius p h) : ‖addCharExpansion p h t ht‖ ≤ 1 :=
  (norm_amiceMap_le ℤ_[p] _).trans <| (ZeroAtInftyContinuousMap.norm_le zero_le_one).mpr fun n ↦ by
    simpa using norm_amiceCharCoeff_le_one ht.le n

/-- The constant term of the expansion of $`\chi_t` on the disc of {lean}`a` is $`\chi_t(a)`, the
value at its centre {lean}`a.val`. -/
@[simp]
theorem addCharExpansion_apply_zero {h : ℕ} {t : R} (ht : ‖t‖ < amiceRadius p h)
    (a : ZMod (p ^ h)) :
    addCharExpansion p h t ht (a, 0) = (1 + t) ^ a.val := by
  have hval := eval_natCast_val_add_mul ℤ_[p] (addCharExpansion p h t ht) a 0
  rw [mul_zero, add_zero, tsum_eq_single 0 fun n hn ↦ by simp [zero_pow hn], pow_zero,
    one_smul] at hval
  rw [← hval, eval_addCharExpansion ℤ_[p] ht
      (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (ht.trans (amiceRadius_lt_one h))),
    ← nsmul_one, AddChar.map_nsmul_eq_pow, PadicInt.addChar_of_value_at_one_def]

/-- The expansion of $`\chi_t` has norm exactly one: its constant term on the disc of $`0` is $`1`.
-/
@[simp]
theorem norm_addCharExpansion [NormOneClass R] {h : ℕ} {t : R} (ht : ‖t‖ < amiceRadius p h) :
    ‖addCharExpansion p h t ht‖ = 1 :=
  (norm_addCharExpansion_le ht).antisymm <| by
    simpa using (addCharExpansion p h t ht).norm_coe_le_norm (0, 0)

/-! ### Characters with values in a ring with multiplicative norm -/

section NormMulClass

variable {K : Type*} [NormedRing K] [NormMulClass K] [NormOneClass K] [Algebra ℤ_[p] K]
  [IsBoundedSMul ℤ_[p] K] [Module ℚ_[p] K] [NormSMulClass ℚ_[p] K] [IsUltrametricDist K]
  [CompleteSpace K]

/-- *The expansion of $`\chi_t` has Gauss norm one on every disc.* For a multiplicative norm, on the
disc of {lean}`a` the largest coefficient norm of the expansion is one, attained by the constant
term $`\chi_t(a)`. -/
theorem isGreatest_norm_addCharExpansion {h : ℕ} {t : K} (ht : ‖t‖ < amiceRadius p h)
    (a : ZMod (p ^ h)) :
    IsGreatest (Set.range fun k ↦ ‖addCharExpansion p h t ht (a, k)‖) 1 := by
  refine ⟨⟨0, ?_⟩, ?_⟩
  · have ht1 : ‖t‖ < 1 := ht.trans (amiceRadius_lt_one h)
    have h1 : ‖1 + t‖ = 1 := by
      rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_one]; exact ht1.ne'),
        norm_one, max_eq_left ht1.le]
    simp [addCharExpansion_apply_zero, h1]
  · rintro _ ⟨k, rfl⟩
    exact ((addCharExpansion p h t ht).norm_coe_le_norm _).trans (norm_addCharExpansion_le ht)

variable (S : Type*) [Semiring S] [Module S K] [ContinuousConstSMul S K] [SMulCommClass ℤ_[p] S K]

/-- *The analyticity criterion for the character $`\chi_t`.* For a multiplicative norm, the
character $`x \mapsto (1 + t)^x` is the evaluation of a coefficient vector in
$`\operatorname{LA}_h(K)` exactly when $`\|t\| < r_h = p^{-1 / ((p - 1) p^h)}`. -/
theorem exists_eval_eq_addChar_iff {h : ℕ} {t : K} (hr : Tendsto (t ^ ·) atTop (𝓝 0)) :
    (∃ f : AnalyticStage p h K, ⇑(eval S f) = PadicInt.addChar_of_value_at_one t hr) ↔
      ‖t‖ < amiceRadius p h := by
  refine ⟨fun ⟨f, hf⟩ ↦ ?_, fun ht ↦ ⟨_, eval_addCharExpansion S ht hr⟩⟩
  rw [← tendsto_amiceCharCoeff_iff]
  refine ((mem_range_eval_iff S).mp ⟨f, rfl⟩).congr fun n ↦ ?_
  rw [PadicInt.mahlerEquiv_eq_pow_of_coe_eq_addChar hr hf, amiceCharCoeff_def]

/-- *Every continuous character of $`\mathbb{Z}_p` is analytic at some level*, when its values lie
in a complete ultrametric normed $`\mathbb{Q}_p`-algebra with multiplicative norm, such as a
complete normed field over $`\mathbb{Q}_p`: it is the evaluation of a coefficient vector of norm one
in some analytic stage $`\operatorname{LA}_h(K)`. -/
theorem exists_eval_eq_addChar {κ : AddChar ℤ_[p] K} (hκ : Continuous κ) :
    ∃ h, ∃ f : AnalyticStage p h K, ‖f‖ = 1 ∧ ⇑(eval S f) = κ := by
  have hlim := AddChar.tendsto_eval_one_sub_pow hκ
  have hnorm := tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.mp hlim
  obtain ⟨h, ht⟩ := exists_lt_amiceRadius (p := p) hnorm
  refine ⟨h, addCharExpansion p h _ ht, norm_addCharExpansion ht, ?_⟩
  rw [eval_addCharExpansion S ht hlim,
    ← PadicInt.eq_addChar_of_value_at_one hlim hκ (by abel)]

end NormMulClass

end AnalyticStage

end TauCeti
