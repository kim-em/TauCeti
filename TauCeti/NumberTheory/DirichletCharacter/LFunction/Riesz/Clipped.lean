/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Riesz.Basic
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Riesz.Clipped

set_option doc.verso true

/-!
# Passing from clipped prime sums to Dirichlet Riesz remainders

A bound for a clipped von Mangoldt sum twisted by a Dirichlet character $`\chi` on $`[Y, Y^K]`
transfers to the corrected Riesz sum $`\operatorname{rieszSum}(\chi(\Lambda), y) + y(L')/L(1, \chi)`
on the same window. The result holds for any truncation index $`N` with $`\lfloor y\rfloor_+ \le N`,
given a bound in terms of $`Y^K` on the error of truncating $`-L'/L(1, \chi)` at $`N`; hence a
single $`N \ge \lfloor Y^K\rfloor_+` serves the whole window. This is the case $`a = \chi \Lambda`,
$`c = L'/L(1, \chi)`, $`\mathcal{l} = \log Q` of
{name}`TauCeti.eventually_norm_rieszSum_add_mul_le_of_sum_min`.

The clipped-sum decomposition and cutoff comparison follow the twist-selection argument in
L. Alpöge's [formalization of Dirichlet GRH][alpo].

[alpo]: https://github.com/leanprover-community/riemann-hypothesis
-/

public section

open Filter Finset Real TauCeti
open scoped ArithmeticFunction.vonMangoldt

namespace TauCeti.DirichletCharacter

/-- Let $`2b + Kd < 1/2 + \tau` with $`0 \le 1/2 + \tau`. For all large $`Y`, uniformly in the
character $`\chi`, the truncation index $`N`, the scale $`y \in [Y, Y^K]` with
$`\lfloor y\rfloor_+ \le N` and the height $`Q` with $`|\log Q| \le Y^b`: if
$`\|L'/L(1, \chi) + \sum_{n \le N} \chi(n) \Lambda(n)/n\| \le C (Y^K)^{-1+d} (\log Q)^2` and the
clipped sum $`\sum_{n \le N} \chi(n) \Lambda(n) \min(1, y/n)` has norm at most $`y^{1/2+\tau}/2`,
then $`\|\operatorname{rieszSum}(\chi \Lambda, y) + y L'/L(1, \chi)\| \le y^{1/2+\tau}`. For a
nonprincipal character the left side is its first Riesz remainder. -/
theorem eventually_norm_rieszSum_add_mul_logDeriv_le_of_sum_min {C K b d τ : ℝ}
    (hgap : 2 * b + K * d < 1 / 2 + τ) (hτ : 0 ≤ 1 / 2 + τ) :
    ∀ᶠ Y : ℝ in atTop, ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
      {N : ℕ} {y Q : ℝ}, Y ≤ y → y ≤ Y ^ K → ⌊y⌋₊ ≤ N → |log Q| ≤ Y ^ b →
      ‖logDeriv χ.LFunction 1 + ∑ n ∈ Icc 1 N, χ n * Λ n / (n : ℂ)‖ ≤
        C * (Y ^ K) ^ (-1 + d) * log Q ^ 2 →
      ‖∑ n ∈ Icc 1 N, χ n * Λ n * (min 1 (y / n) : ℝ)‖ ≤ y ^ (1 / 2 + τ) / 2 →
      ‖rieszSum (fun n ↦ χ n * Λ n) y + (y : ℂ) * logDeriv χ.LFunction 1‖ ≤
        y ^ (1 / 2 + τ) :=
  (eventually_norm_rieszSum_add_mul_le_of_sum_min hgap hτ).mono
    fun _ hY _ _ χ _ _ _ ↦ hY (fun n ↦ χ n * Λ n) (logDeriv χ.LFunction 1)

end TauCeti.DirichletCharacter
