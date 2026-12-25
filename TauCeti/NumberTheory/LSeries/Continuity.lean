/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LSeries.Deriv
import scripts.DocRoles

set_option doc.verso true

/-!
# Continuity of an L-series on a closed half-plane of summability

If a Dirichlet series is summable at $`s`, then at every point $`z` with
$`\operatorname{Re}(s) \le \operatorname{Re}(z)` its terms have norms at most those of the terms at
$`s`, so the series converges uniformly on the closed half-plane
$`\{z \mid \operatorname{Re}(s) \le \operatorname{Re}(z)\}` and {forward_lean}`LSeries a` is
continuous there. Continuity along the vertical line $`s + \mathbb{R} \cdot I` and from the right
along the real axis are special cases.

Mathlib's {name}`LSeries_differentiableOn` gives more, but only _strictly_ inside the half-plane of
absolute convergence: it needs {forward_lean}`LSeries.abscissaOfAbsConv a < (s : ℂ).re`, whereas
{forward_lean}`LSeriesSummable a s` only gives
{forward_lean}`LSeries.abscissaOfAbsConv a ≤ (s : ℂ).re`. The line through a point of summability
may therefore be the boundary line of that half-plane, which is exactly the situation in the
Wiener--Ikehara argument.

## Main results

* {forward}`LSeriesSummable.continuousOn_LSeries`: {forward_lean}`LSeries a` is continuous on the
  closed half-plane $`\{z \mid \operatorname{Re}(s) \le \operatorname{Re}(z)\}` whenever
  {forward_lean}`LSeriesSummable a s`.
* {forward}`LSeriesSummable.norm_LSeries_le`: on the same closed half-plane,
  {forward_lean}`‖LSeries a z‖` is at most {forward_lean}`∑' n, ‖LSeries.term a s n‖`.
* {forward}`LSeriesSummable.isBounded_image_LSeries`: {forward_lean}`LSeries a` has bounded image on
  that half-plane.
* {forward}`TauCeti.LSeries.continuous_vertical`: {forward_lean}`fun t : ℝ ↦ LSeries a (s + t * I)`
  is continuous, with no summability hypothesis (when {forward_lean}`LSeriesSummable a s` fails the
  function is identically $`0`).
* {forward}`TauCeti.LSeries.continuous_term_vertical`:
  {forward_lean}`fun t : ℝ ↦ LSeries.term a (s + t * I) n` is continuous along any vertical line.
* {forward}`LSeriesSummable.tendsto_LSeries_nhdsGE`: at a real point of summability $`\sigma`, the
  values of {forward_lean}`LSeries a` along the real half-line $`[\sigma, \infty)` tend to its value
  at $`\sigma`.
-/

public section

namespace LSeriesSummable

open Complex Filter Topology

variable {a : ℕ → ℂ} {s : ℂ}

/-- A Dirichlet series summable at {lean}`s` is continuous on the closed half-plane
$`\{z \mid \operatorname{Re}(s) \le \operatorname{Re}(z)\}`, including its boundary line
{lean}`{z : ℂ | z.re = s.re}`. When {lean}`s.re = LSeries.abscissaOfAbsConv a`, Mathlib's
{name}`LSeries_differentiableOn` says nothing on that line.
-/
theorem continuousOn_LSeries (hs : LSeriesSummable a s) :
    ContinuousOn (LSeries a) {z : ℂ | s.re ≤ z.re} :=
  continuousOn_tsum
    (fun n z _ ↦ (LSeries.hasDerivAt_term a n z).continuousAt.continuousWithinAt)
    (summable_norm_iff.mpr hs) (fun n _ hz ↦ LSeries.norm_term_le_of_re_le_re a hz n)

/-- A Dirichlet series summable at {lean}`s` is bounded on the closed half-plane
$`\{z \mid \operatorname{Re}(s) \le \operatorname{Re}(z)\}` by the sum of the norms of its terms at
{lean}`s`. -/
theorem norm_LSeries_le (hs : LSeriesSummable a s) {z : ℂ} (hz : s.re ≤ z.re) :
    ‖LSeries a z‖ ≤ ∑' n, ‖LSeries.term a s n‖ := by
  have hz' : LSeriesSummable a z := hs.of_re_le_re hz
  exact (norm_tsum_le_tsum_norm hz'.norm).trans
    (hz'.norm.tsum_le_tsum (fun n ↦ LSeries.norm_term_le_of_re_le_re a hz n) hs.norm)

/-- A Dirichlet series summable at {lean}`s` has bounded image on the closed half-plane
$`\{z \mid \operatorname{Re}(s) \le \operatorname{Re}(z)\}`. -/
theorem isBounded_image_LSeries (hs : LSeriesSummable a s) :
    Bornology.IsBounded (LSeries a '' {z : ℂ | s.re ≤ z.re}) := by
  refine isBounded_iff_forall_norm_le.mpr ⟨∑' n, ‖LSeries.term a s n‖, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  exact hs.norm_LSeries_le hz

/-- Approaching a real point of summability {lean}`σ` along the real half-line $`[\sigma, \infty)`,
the values of a Dirichlet series converge to its value at {lean}`σ`. -/
theorem tendsto_LSeries_nhdsGE {σ : ℝ} (hs : LSeriesSummable a σ) :
    Tendsto (fun τ : ℝ ↦ LSeries a τ) (𝓝[≥] σ) (𝓝 (LSeries a σ)) :=
  (hs.continuousOn_LSeries σ (by simp)).tendsto.comp <|
    continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin fun τ hτ ↦ by simpa using hτ

end LSeriesSummable

namespace TauCeti.LSeries

open Complex

/-- A Dirichlet series is continuous along any vertical line {lean}`{s + t * I | t : ℝ}`. If it is
summable at {lean}`s` this is
{name (full := LSeriesSummable.continuousOn_LSeries)}`continuousOn_LSeries`; otherwise it is
summable at no point of the line, so it vanishes identically. -/
theorem continuous_vertical (a : ℕ → ℂ) (s : ℂ) :
    Continuous fun t : ℝ ↦ LSeries a (s + t * I) := by
  by_cases hs : LSeriesSummable a s
  · exact hs.continuousOn_LSeries.comp_continuous (by fun_prop) fun t ↦ by simp
  · have h0 (t : ℝ) : LSeries a (s + t * I) = 0 :=
      LSeries.eq_zero_of_not_LSeriesSummable _ _
        fun h ↦ hs ((LSeriesSummable_iff_of_re_eq_re (by simp)).mp h)
    simp only [h0]
    exact continuous_const

/-- Each $`L`-series term {lean}`fun t : ℝ ↦ LSeries.term a (s + t * I) n` is continuous along any
vertical line. -/
theorem continuous_term_vertical (a : ℕ → ℂ) (s : ℂ) (n : ℕ) :
    Continuous fun t : ℝ ↦ LSeries.term a (s + t * I) n := by
  have hline : Continuous fun t : ℝ ↦ s + (t : ℂ) * I := by fun_prop
  exact continuous_iff_continuousAt.mpr fun t ↦ ContinuousAt.comp
    (g := fun z : ℂ ↦ LSeries.term a z n)
    (LSeries.hasDerivAt_term a n (s + (t : ℂ) * I)).continuousAt hline.continuousAt

end TauCeti.LSeries
