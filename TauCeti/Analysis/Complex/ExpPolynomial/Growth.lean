/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
import scripts.DocRoles

set_option doc.verso true

/-!
# Growth bounds for multivariate complex exponential polynomials

On $`\iota \to \mathbb{C}` equipped with the supremum norm, an exponential monomial
$`z \mapsto \left(\prod_v z(v)^{\tau(v)}\right) \exp\left(\sum_v w(v) z(v)\right)` satisfies
$`\left\|\left(\prod_v z(v)^{\tau(v)}\right) \exp(w \cdot z)\right\| \le (1 + \|z\|)^{\sum_v \tau(v)} \exp\left(\left(\sum_v \|w(v)\|\right) \|z\|\right)`.
Using $`1 + \|z\|` rather than $`\|z\|` for the polynomial factor makes $`(1 + \|z\|)^d` monotone in
the total degree $`d = \sum_v \tau(v)` even inside the unit polydisc $`\|z\| < 1`, so a single upper
bound $`(1 + R)^D \cdot \exp (B \cdot R)` controls every monomial of total degree at most $`D` and
frequency $`\mathcal{l}^1`-norm at most $`B` on the closed polydisc of radius $`R`. In transcendence
proofs by auxiliary functions (such as the Schneider–Lang criterion and Baker's theorem), these
bounds supply the polydisc growth estimates fed into Cauchy coefficient bounds and Schwarz-type
extrapolation inequalities.

## Main results

* {forward}`TauCeti.norm_cexp_sum_mul_le`:
  $`\left\|\exp\left(\sum_v w(v) z(v)\right)\right\| \le \exp\left(\left(\sum_v \|w(v)\|\right) \|z\|\right)`.
* {forward}`TauCeti.sum_norm_sum_natCast_mul_le`: the $`\mathcal{l}^1`-norm of a frequency
  $`\sum_i t_i x_i` with natural multipliers $`t_i \le T`.
* {forward}`TauCeti.norm_prod_pow_mul_cexp_le`: growth bound for a single exponential monomial.
* {forward}`TauCeti.norm_prod_pow_mul_cexp_le_of_le`: uniform growth bound for an exponential
  monomial of total degree at most $`D` and frequency $`\mathcal{l}^1`-norm at most $`B` on
  $`\|z\| \le R`.
* {forward}`TauCeti.norm_prod_pow_mul_cexp_le_pow_mul_exp`: the sharper bound
  $`R^D \cdot \exp (B \cdot R)` for radii $`R \ge 1`.
* {forward}`TauCeti.norm_sum_mul_prod_pow_mul_cexp_le_of_le` and
  {forward}`TauCeti.norm_sum_mul_prod_pow_mul_cexp_le`: uniform growth bounds for finite linear
  combinations of exponential monomials.

## References

* M. Waldschmidt, _Diophantine Approximation on Linear Algebraic Groups_, Grundlehren 326,
  Springer (2000), Chapter 4, §4.6.
* M. Karatarakis, formalization of Baker's theorem
  ([mkaratarakis/mathlib4](https://github.com/mkaratarakis/mathlib4), branch
  [baker](https://github.com/mkaratarakis/mathlib4/tree/baker), commit
  [1d51891b5b](https://github.com/mkaratarakis/mathlib4/commit/1d51891b5b),
  [Mathlib/NumberTheory/Transcendental/Baker/ExpPoly.lean](https://github.com/mkaratarakis/mathlib4/blob/1d51891b5b/Mathlib/NumberTheory/Transcendental/Baker/ExpPoly.lean),
  Apache 2.0).
-/

public section

open Finset

namespace TauCeti

/-- On $`\iota \to \mathbb{C}` with the supremum norm,
$`\left\|\exp\left(\sum_v w(v) z(v)\right)\right\| \le \exp\left(\left(\sum_v \|w(v)\|\right) \|z\|\right)`.
-/
theorem norm_cexp_sum_mul_le {ι : Type*} [Fintype ι] (w z : ι → ℂ) :
    ‖Complex.exp (∑ v, w v * z v)‖ ≤ Real.exp ((∑ v, ‖w v‖) * ‖z‖) := by
  refine (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.2 ?_)
  rw [sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun v _ ↦ ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_le_pi_norm z v) (norm_nonneg _)

/-- A frequency $`\sum_i t_i x_i` with natural multipliers $`t_i \le T` has coordinate norms summing
to at most $`T \sum_i \sum_v \|x_{i,v}\|`. -/
theorem sum_norm_sum_natCast_mul_le {ι κ : Type*} [Fintype ι] [Fintype κ] (x : κ → ι → ℂ)
    {t : κ → ℕ} {T : ℕ} (ht : ∀ i, t i ≤ T) :
    ∑ v, ‖∑ i, (t i : ℂ) * x i v‖ ≤ T * ∑ i, ∑ v, ‖x i v‖ := by
  calc ∑ v, ‖∑ i, (t i : ℂ) * x i v‖ ≤ ∑ v, ∑ i, (T : ℝ) * ‖x i v‖ := by
        refine sum_le_sum fun v _ ↦ (norm_sum_le _ _).trans (sum_le_sum fun i _ ↦ ?_)
        rw [norm_mul, Complex.norm_natCast]
        gcongr
        exact_mod_cast ht i
    _ = T * ∑ i, ∑ v, ‖x i v‖ := by rw [sum_comm]; simp only [mul_sum]

/-- *Growth bound for a multivariate exponential monomial.* On $`\iota \to \mathbb{C}` with the
supremum norm,
{lean}`‖(∏ v, z v ^ τ v) * Complex.exp (∑ v, w v * z v)‖ ≤ (1 + ‖z‖) ^ (∑ v, τ v) * Real.exp ((∑ v, ‖w v‖) * ‖z‖)`.
The base $`1 + \|z\|` keeps the polynomial factor monotone in the total degree {lean}`∑ v, τ v` even
inside the unit polydisc $`\|z\| < 1`. -/
theorem norm_prod_pow_mul_cexp_le {ι : Type*} [Fintype ι] (τ : ι → ℕ) (w z : ι → ℂ) :
    ‖(∏ v, z v ^ τ v) * Complex.exp (∑ v, w v * z v)‖ ≤
      (1 + ‖z‖) ^ (∑ v, τ v) * Real.exp ((∑ v, ‖w v‖) * ‖z‖) := by
  rw [norm_mul, norm_prod, ← prod_pow_eq_pow_sum]
  refine mul_le_mul ?_ (norm_cexp_sum_mul_le w z) (by positivity) (by positivity)
  gcongr with v
  rw [norm_pow]
  gcongr
  exact (norm_le_pi_norm z v).trans (le_add_of_nonneg_left zero_le_one)

/-- Uniform growth bound for an exponential monomial of total degree at most {lean}`D` and frequency
$`\mathcal{l}^1`-norm at most {lean}`B` on $`\|z\| \le R`. Nonnegativity of {lean}`B` and {lean}`R`
follows from the norm hypotheses and is not assumed separately. -/
theorem norm_prod_pow_mul_cexp_le_of_le {ι : Type*} [Fintype ι] {τ : ι → ℕ} {D : ℕ}
    (hτ : ∑ v, τ v ≤ D) {w : ι → ℂ} {B : ℝ} (hw : ∑ v, ‖w v‖ ≤ B) {z : ι → ℂ} {R : ℝ}
    (hz : ‖z‖ ≤ R) :
    ‖(∏ v, z v ^ τ v) * Complex.exp (∑ v, w v * z v)‖ ≤
      (1 + R) ^ D * Real.exp (B * R) := by
  have hR : 0 ≤ R := (norm_nonneg z).trans hz
  have hB : 0 ≤ B := (sum_nonneg fun _ _ ↦ norm_nonneg _).trans hw
  refine (norm_prod_pow_mul_cexp_le τ w z).trans ?_
  refine mul_le_mul ?_ (Real.exp_le_exp.2 ?_) (Real.exp_nonneg _) (by positivity)
  · exact (pow_le_pow_left₀ (by positivity) (by linarith) _).trans
      (pow_le_pow_right₀ (by linarith) hτ)
  · exact mul_le_mul hw hz (norm_nonneg z) hB

/-- Uniform growth bound for an exponential monomial of total degree at most {lean}`D` and frequency
$`\mathcal{l}^1`-norm at most {lean}`B` on $`\|z\| \le R`, for a radius $`R \ge 1`: the polynomial
factor is then at most $`R^D` rather than $`(1 + R)^D`. -/
theorem norm_prod_pow_mul_cexp_le_pow_mul_exp {ι : Type*} [Fintype ι] {τ : ι → ℕ} {D : ℕ}
    (hτ : ∑ v, τ v ≤ D) {w : ι → ℂ} {B : ℝ} (hw : ∑ v, ‖w v‖ ≤ B) {z : ι → ℂ} {R : ℝ}
    (hR : 1 ≤ R) (hz : ‖z‖ ≤ R) :
    ‖(∏ v, z v ^ τ v) * Complex.exp (∑ v, w v * z v)‖ ≤ R ^ D * Real.exp (B * R) := by
  have hB : 0 ≤ B := (sum_nonneg fun _ _ ↦ norm_nonneg _).trans hw
  rw [norm_mul, norm_prod]
  refine mul_le_mul ?_ ((norm_cexp_sum_mul_le w z).trans (Real.exp_le_exp.2 ?_))
    (norm_nonneg _) (by positivity)
  · calc ∏ v, ‖z v ^ τ v‖ ≤ ∏ v, R ^ τ v := by
          gcongr with v
          rw [norm_pow]
          exact pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm z v).trans hz) _
      _ = R ^ ∑ v, τ v := prod_pow_eq_pow_sum _ _ _
      _ ≤ R ^ D := pow_le_pow_right₀ hR hτ
  · exact mul_le_mul hw hz (norm_nonneg z) hB

/-- Uniform growth bound for a finite linear combination of exponential monomials on $`\|z\| \le R`.
None of {lean}`C`, {lean}`B`, or {lean}`R` is assumed nonnegative: when {lean}`s` is empty both
sides are $`0`, and when {lean}`s` is nonempty their nonnegativity follows from the norm hypotheses.
-/
theorem norm_sum_mul_prod_pow_mul_cexp_le_of_le {ι κ : Type*} [Fintype ι] {s : Finset κ}
    {c : κ → ℂ} {C : ℝ} (hc : ∀ k ∈ s, ‖c k‖ ≤ C)
    {τ : κ → ι → ℕ} {D : ℕ} (hτ : ∀ k ∈ s, ∑ v, τ k v ≤ D)
    {w : κ → ι → ℂ} {B : ℝ} (hw : ∀ k ∈ s, ∑ v, ‖w k v‖ ≤ B)
    {z : ι → ℂ} {R : ℝ} (hz : ‖z‖ ≤ R) :
    ‖∑ k ∈ s, c k * ((∏ v, z v ^ τ k v) * Complex.exp (∑ v, w k v * z v))‖ ≤
      #s * C * (1 + R) ^ D * Real.exp (B * R) := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨k₀, hk₀⟩
  · simp
  have hC : 0 ≤ C := (norm_nonneg (c k₀)).trans (hc k₀ hk₀)
  refine (norm_sum_le _ _).trans ?_
  refine (sum_le_card_nsmul s _ (C * ((1 + R) ^ D * Real.exp (B * R))) fun k hk ↦ ?_).trans_eq ?_
  · rw [norm_mul]
    exact mul_le_mul (hc k hk)
      (norm_prod_pow_mul_cexp_le_of_le (hτ k hk) (hw k hk) hz) (norm_nonneg _) hC
  · simp only [nsmul_eq_mul]
    ring

/-- Pointwise growth bound for a finite linear combination of exponential monomials of total degree
at most {lean}`D`, coefficient norm at most {lean}`C`, and frequency $`\mathcal{l}^1`-norm at most
{lean}`B`. -/
theorem norm_sum_mul_prod_pow_mul_cexp_le {ι κ : Type*} [Fintype ι] {s : Finset κ}
    {c : κ → ℂ} {C : ℝ} (hc : ∀ k ∈ s, ‖c k‖ ≤ C)
    {τ : κ → ι → ℕ} {D : ℕ} (hτ : ∀ k ∈ s, ∑ v, τ k v ≤ D)
    {w : κ → ι → ℂ} {B : ℝ} (hw : ∀ k ∈ s, ∑ v, ‖w k v‖ ≤ B) (z : ι → ℂ) :
    ‖∑ k ∈ s, c k * ((∏ v, z v ^ τ k v) * Complex.exp (∑ v, w k v * z v))‖ ≤
      #s * C * (1 + ‖z‖) ^ D * Real.exp (B * ‖z‖) :=
  norm_sum_mul_prod_pow_mul_cexp_le_of_le hc hτ hw le_rfl

end TauCeti
