/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Meromorphic.Divisor
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import TauCeti.NumberTheory.DirichletCharacter.LFunction.Entire
import Mathlib.NumberTheory.LSeries.Nonvanishing
import TauCeti.Analysis.Complex.JensenFormula
import TauCeti.Analysis.Complex.LocalLogDeriv
import TauCeti.Analysis.Meromorphic.Divisor
import TauCeti.NumberTheory.DirichletCharacter.LFunction.PoleClearedGrowth
import scripts.DocRoles

set_option doc.verso true

/-!
# The level-uniform local expansion of $`L'/L(s, \chi)`

Let $`\chi` be a nonprincipal Dirichlet character of level $`N`. Fix a real $`\sigma_0 > 1` and
radii $`r < r'`. There is a constant $`C`, depending only on $`\sigma_0, r, r'` and not on $`N` or
$`\chi`, such that for every centre $`s_0` with $`\operatorname{Re} s_0 = \sigma_0` and every $`s`
with $`\|s - s_0\| \le r` and $`L(s, \chi) \ne 0`,
$`\left\|L'/L(s, \chi) - \sum_{\|\rho - s_0\| \le r'} m(\rho)/(s - \rho)\right\| \le C \log(N (|\operatorname{Im} s_0| + 2))`.
The sum runs over every zero $`\rho` of $`L(s, \chi)` in the closed disc, trivial zeros included,
weighted by its analytic order $`m(\rho)`. With the same uniformity, the zeros in such a disc,
counted with order, number $`O(\log(N (|\operatorname{Im} s_0| + 2)))`; this count holds for discs
centred on any vertical line.

These are the level-uniform zero count and local logarithmic derivative used, for primitive
characters of conductor $`N`, in Landau's and Siegel's arguments, in the zero-free regions and in
the explicit formula. The case $`N = 1`, where $`L(s, \chi) = \zeta(s)` has a pole, is
{name (scope := "TauCeti.NumberTheory.LSeries.RiemannZeta.LogDeriv.Local")}`TauCeti.riemannZeta_local_logDeriv`.

## Main results

* {forward}`DirichletCharacter.divisor_LFunction_closedBall_apply`: for $`\chi \ne 1`, the divisor
  of $`L(\cdot, \chi)` on a closed disc records the orders of its zeros in the disc.
* {forward}`DirichletCharacter.finsum_subtype_LFunction_eq_finsum_divisor`: an order-weighted sum
  over the zeros of $`L(\cdot, \chi)` in a closed disc is the corresponding divisor sum.
* {forward}`DirichletCharacter.exists_sum_divisor_entireLFunction_le`: for every character of level
  $`q`, the zeros of the pole-cleared L-function in a closed disc of fixed radius centred on a line
  $`\operatorname{Re} z = \sigma` number $`O(\log(q (|\operatorname{Im} z| + 2)))`.
* {forward}`DirichletCharacter.re_lt_one_of_divisor_entireLFunction_ne_zero`: every point of the
  divisor of the pole-cleared L-function lies left of $`\operatorname{Re} s = 1`.
* {forward}`TauCeti.exists_norm_LFunction_le_rpow_mul`: on discs centred on a line
  $`\operatorname{Re} s_0 = \sigma_0 > 1`,
  $`\|L(w, \chi)\| \le (N (|\operatorname{Im} s_0| + 2))^D \|L(s_0, \chi)\|`, uniformly in $`N` and
  $`\chi`.
* {forward}`TauCeti.exists_finsum_analyticOrderAt_LFunction_le`: the zeros of $`L(\cdot, \chi)` in a
  closed disc of fixed radius centred on a line $`\operatorname{Re} s_0 = \sigma_0` number
  $`O(\log(N (|\operatorname{Im} s_0| + 2)))`.
* {forward}`TauCeti.entireLFunction_local_logDeriv`: the local expansion of $`E_{\chi}'/E_{\chi}(s)`
  for every character, principal or not.
* {forward}`TauCeti.LFunction_local_logDeriv`: the local expansion of $`L'/L(s, \chi)`.

## Implementation notes

For $`\chi \ne 1` the function $`L(\cdot, \chi)` is entire and equals
{name}`DirichletCharacter.entireLFunction`, so the relative growth bound
{forward}`TauCeti.exists_norm_LFunction_le_rpow_mul` is the nonprincipal case of the level-uniform
bound {name}`TauCeti.exists_norm_entireLFunction_le_rpow_mul` for all characters. Jensen's bound
{name}`AnalyticOnNhd.sum_divisor_le_log_div_log_of_closedBall_subset` on a larger disc about
$`2 + i \operatorname{Im} z` counts the zeros of the pole-cleared L-function, and Landau's local
lemma, in the uniform form {name}`TauCeti.exists_norm_logDeriv_sub_finsum_divisor_le`, on the discs
of radii $`r'` and $`r' + 1` gives the expansion. The divisor translations are instances of
{name}`AnalyticOnNhd.divisor_closedBall_apply` and
{name}`AnalyticOnNhd.finsum_subtype_eq_finsum_divisor`.

## References

* D. Koukoulopoulos, _The Distribution of Prime Numbers_, Lemma 8.6, pp.90–91, and Lemmas 11.2
  and 11.4, pp.113–115.
* H. Davenport, _Multiplicative Number Theory_, 3rd ed., Chapter 16.
-/

public section

open Complex Metric Set

namespace DirichletCharacter

variable {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)

/-- For a nonprincipal character {lean}`χ`, the divisor of the entire function $`L(\cdot, \chi)` on
a closed disc is the analytic order of $`L(\cdot, \chi)` at its zeros in the disc, and zero
elsewhere. -/
theorem divisor_LFunction_closedBall_apply (hχ : χ ≠ 1) (s₀ ρ : ℂ) (r : ℝ) :
    MeromorphicOn.divisor χ.LFunction (closedBall s₀ r) ρ =
      if ‖ρ - s₀‖ ≤ r ∧ χ.LFunction ρ = 0 then ((analyticOrderAt χ.LFunction ρ).toNat : ℤ)
      else 0 :=
  AnalyticOnNhd.divisor_closedBall_apply (fun _ _ ↦ χ.analyticAt_LFunction (.inr hχ)) ρ

/-- For a nonprincipal character {lean}`χ`, a sum over the zeros of $`L(\cdot, \chi)` in a closed
disc, each weighted by its analytic order, is the corresponding sum against the divisor of
$`L(\cdot, \chi)` on that disc. -/
theorem finsum_subtype_LFunction_eq_finsum_divisor {R : Type*} [Ring R] (hχ : χ ≠ 1) (s₀ : ℂ)
    (r : ℝ) (w : ℂ → R) :
    ∑ᶠ ρ : {z : ℂ // ‖z - s₀‖ ≤ r ∧ χ.LFunction z = 0},
        ((analyticOrderAt χ.LFunction ρ.val).toNat : R) * w ρ.val =
      ∑ᶠ ρ, (MeromorphicOn.divisor χ.LFunction (closedBall s₀ r) ρ : R) * w ρ :=
  AnalyticOnNhd.finsum_subtype_eq_finsum_divisor (fun _ _ ↦ χ.analyticAt_LFunction (.inr hχ)) w

/-- *Level-uniform count of zeros in discs, for all characters.* On a closed disc of fixed radius
centred on any fixed vertical line, the number of zeros, counted with multiplicity, of the
pole-cleared L-function is at most $`C \log(q (|\operatorname{Im} z| + 2))`, uniformly in the
ambient level $`q` and the character. The divisor counts the zeros of the deleted Euler factors and
has no contribution from the pole at $`1`. -/
theorem exists_sum_divisor_entireLFunction_le (σ b : ℝ) :
    ∃ C : ℝ, ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {z : ℂ}, z.re = σ →
      ((∑ᶠ ρ, MeromorphicOn.divisor χ.entireLFunction (closedBall z b) ρ : ℤ) : ℝ) ≤
        C * Real.log (q * (|z.im| + 2)) := by
  let r := max 1 b + |σ - 2|
  obtain ⟨D, hD⟩ := TauCeti.exists_norm_entireLFunction_le_rpow_mul one_lt_two (r + 1)
  refine ⟨D / Real.log ((r + 1) / r), fun {q} _ χ {z} hz ↦ ?_⟩
  let c : ℂ := 2 + z.im * I
  have hc : c.re = 2 := by simp [c]
  have hcim : c.im = z.im := by simp [c]
  have hr : 0 < r := by dsimp [r]; linarith [le_max_left (1 : ℝ) b, abs_nonneg (σ - 2)]
  have hsub : closedBall z b ⊆ closedBall c r := closedBall_subset_closedBall' (by
    rw [Complex.dist_of_im_eq hcim.symm, hz, hc, Real.dist_eq]
    exact add_le_add (le_max_right 1 b) le_rfl)
  have h := AnalyticOnNhd.sum_divisor_le_log_div_log_of_closedBall_subset
    (fun w _ ↦ χ.analyticAt_entireLFunction w) hr (lt_add_one r)
    (χ.entireLFunction_ne_zero_of_one_le_re (by simp [hc]))
    (fun w hw ↦ hD χ hc (mem_sphere_iff_norm.mp hw).le) hsub
  have hpos : 0 < (q : ℝ) * (|c.im| + 2) := by have := NeZero.pos q; positivity
  rw [Real.log_rpow hpos, hcim] at h
  exact h.trans_eq (by ring)

/-- Every point counted by the divisor of the pole-cleared L-function lies strictly
left of the line $`\operatorname{Re} s = 1`. In particular the pole at $`1` contributes no zero. -/
theorem re_lt_one_of_divisor_entireLFunction_ne_zero {U : Set ℂ} {ρ : ℂ}
    (hρ : MeromorphicOn.divisor χ.entireLFunction U ρ ≠ 0) : ρ.re < 1 := by
  by_contra! h
  exact hρ ((χ.analyticAt_entireLFunction ρ).divisor_apply_eq_zero
    (χ.entireLFunction_ne_zero_of_one_le_re h))

end DirichletCharacter

open DirichletCharacter

namespace TauCeti

/-- *Level-uniform relative growth on discs.* For real $`\sigma_0 > 1` and a radius {lean}`R` there
is an exponent $`D` such that every nonprincipal Dirichlet character $`\chi` of level $`N` satisfies
$`\|L(w, \chi)\| \le (N (|\operatorname{Im} s_0| + 2))^D \|L(s_0, \chi)\|` for every centre $`s_0`
with $`\operatorname{Re} s_0 = \sigma_0` and every $`w` with $`\|w - s_0\| \le R`. The exponent
depends on {lean}`σ₀` and {lean}`R` alone. -/
theorem exists_norm_LFunction_le_rpow_mul {σ₀ : ℝ} (hσ₀ : 1 < σ₀) (R : ℝ) :
    ∃ D : ℝ, ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ ≠ 1 →
      ∀ s₀ w : ℂ, s₀.re = σ₀ → ‖w - s₀‖ ≤ R →
        ‖χ.LFunction w‖ ≤ (N * (|s₀.im| + 2)) ^ D * ‖χ.LFunction s₀‖ := by
  obtain ⟨D, hD⟩ := exists_norm_entireLFunction_le_rpow_mul hσ₀ R
  refine ⟨D, fun N _ χ hne s₀ w hs₀ hw ↦ ?_⟩
  simpa only [entireLFunction_of_ne_one hne] using hD χ hs₀ hw

/-- *Level-uniform count of zeros in discs.* For real {lean}`σ₀` and {lean}`r` there is a constant
$`C` such that for every nonprincipal Dirichlet character $`\chi` of level $`N` and every centre
$`s_0` with $`\operatorname{Re} s_0 = \sigma_0`, the zeros of $`L(\cdot, \chi)` in the closed disc
of radius {lean}`r` about $`s_0`, counted with analytic order, number at most
$`C \log(N (|\operatorname{Im} s_0| + 2))`. -/
theorem exists_finsum_analyticOrderAt_LFunction_le (σ₀ r : ℝ) :
    ∃ C : ℝ, ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ ≠ 1 →
      ∀ s₀ : ℂ, s₀.re = σ₀ →
        ∑ᶠ ρ : {z : ℂ // ‖z - s₀‖ ≤ r ∧ χ.LFunction z = 0},
            ((analyticOrderAt χ.LFunction ρ.val).toNat : ℝ) ≤
          C * Real.log (N * (|s₀.im| + 2)) := by
  obtain ⟨C, hC⟩ := exists_sum_divisor_entireLFunction_le σ₀ r
  refine ⟨C, fun N _ χ hne s₀ hs₀ ↦ ?_⟩
  have hsum := χ.finsum_subtype_LFunction_eq_finsum_divisor (R := ℝ) hne s₀ r fun _ ↦ 1
  simp only [mul_one] at hsum
  have hcast := map_finsum (Int.castRingHom ℝ)
    ((MeromorphicOn.divisor χ.LFunction (closedBall s₀ r)).finiteSupport (isCompact_closedBall _ _))
  simp only [eq_intCast] at hcast
  rw [hsum, ← hcast, ← entireLFunction_of_ne_one hne]
  exact hC χ hs₀

/-- *The level-uniform local expansion of $`E_{\chi}'/E_{\chi}`.* For real $`\sigma_0 > 1` and radii
$`r < r'` there is a constant $`C` such that for every Dirichlet character $`\chi` of level $`N`,
principal or not, every $`s_0` with $`\operatorname{Re} s_0 = \sigma_0` and every $`s` with
$`\|s - s_0\| \le r` and $`E_{\chi}(s) \ne 0`, the logarithmic derivative of the pole-cleared
L-function $`E_{\chi}` at $`s` differs from $`\sum m(\rho)/(s - \rho)` over the zeros $`\rho` of
$`E_{\chi}` with $`\|\rho - s_0\| \le r'`, the order $`m(\rho)` read off the divisor of $`E_{\chi}`
on that disc, by at most $`C \log(N (|\operatorname{Im} s_0| + 2))`. The constant depends on
$`\sigma_0, r, r'` alone. -/
theorem entireLFunction_local_logDeriv {σ₀ r r' : ℝ} (hσ₀ : 1 < σ₀) (hrr' : r < r') :
    ∃ C : ℝ, ∀ {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {s₀ s : ℂ}, s₀.re = σ₀ →
      ‖s - s₀‖ ≤ r → χ.entireLFunction s ≠ 0 →
        ‖logDeriv χ.entireLFunction s -
            ∑ᶠ ρ, (MeromorphicOn.divisor χ.entireLFunction (closedBall s₀ r') ρ : ℂ) / (s - ρ)‖ ≤
          C * Real.log (N * (|s₀.im| + 2)) := by
  obtain ⟨D, hD⟩ := exists_norm_entireLFunction_le_rpow_mul hσ₀ (r' + 1)
  obtain ⟨A, hA⟩ := exists_norm_logDeriv_sub_finsum_divisor_le hrr' (lt_add_one r')
  refine ⟨A * D, fun {N} _ χ {s₀ s} hs₀ hs hE ↦ ?_⟩
  have hX : 0 < (N : ℝ) * (|s₀.im| + 2) := by have := NeZero.pos N; positivity
  have key := hA (fun w _ ↦ χ.analyticAt_entireLFunction w)
    (fun w hw ↦ hD χ hs₀ (by rw [mem_sphere, dist_eq_norm] at hw; exact hw.le))
    (χ.entireLFunction_ne_zero_of_one_le_re (by linarith)) hs hE
  rw [Real.log_rpow hX] at key
  exact key.trans_eq (by ring)

/-- *The level-uniform local expansion of $`L'/L`.* For real $`\sigma_0 > 1` and radii $`r < r'`
there is a constant $`C` such that for every nonprincipal Dirichlet character $`\chi` of level $`N`,
every $`s_0` with $`\operatorname{Re} s_0 = \sigma_0` and every $`s` with $`\|s - s_0\| \le r` and
$`L(s, \chi) \ne 0`, $`L'/L(s, \chi)` differs from $`\sum m(\rho)/(s - \rho)` over the zeros $`\rho`
of $`L(\cdot, \chi)` with $`\|\rho - s_0\| \le r'`, counted with analytic order $`m(\rho)`, by at
most $`C \log(N (|\operatorname{Im} s_0| + 2))`. The constant depends on $`\sigma_0, r, r'` alone.
-/
theorem LFunction_local_logDeriv {σ₀ r r' : ℝ} (hσ₀ : 1 < σ₀) (hrr' : r < r') :
    ∃ C : ℝ, ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ ≠ 1 →
      ∀ s₀ s : ℂ, s₀.re = σ₀ → ‖s - s₀‖ ≤ r → χ.LFunction s ≠ 0 →
        ‖deriv χ.LFunction s / χ.LFunction s -
            ∑ᶠ ρ : {z : ℂ // ‖z - s₀‖ ≤ r' ∧ χ.LFunction z = 0},
              ((analyticOrderAt χ.LFunction ρ.val).toNat : ℂ) / (s - ρ.val)‖ ≤
          C * Real.log (N * (|s₀.im| + 2)) := by
  obtain ⟨C, hC⟩ := entireLFunction_local_logDeriv hσ₀ hrr'
  refine ⟨C, fun N _ χ hne s₀ s hs₀ hs hL ↦ ?_⟩
  have hsum := χ.finsum_subtype_LFunction_eq_finsum_divisor (R := ℂ) hne s₀ r' fun ρ ↦ 1 / (s - ρ)
  simp only [mul_one_div] at hsum
  have h := hC χ hs₀ hs (by rwa [entireLFunction_of_ne_one hne])
  rwa [entireLFunction_of_ne_one hne, logDeriv_apply, ← hsum] at h

end TauCeti
