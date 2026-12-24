/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.W1p.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Sobolev.Local.LogLogExample
import scripts.DocRoles

set_option doc.verso true

/-!
# The exponents of the $`L^2`-based Gagliardo–Nirenberg inequality

The $`L^2`-based Gagliardo–Nirenberg inequality on a space $`E` of dimension $`d` reads

$`\|u\|_q \le C \|u\|_2^{1 - \theta} \|\nabla u\|_2^{\theta}`,  $`\theta = d (1/2 - 1/q)`,

for $`2 \le q \le 2d / (d - 2)` when $`d \ge 3` and $`2 \le q < \infty` when $`d = 2`. Two facts fix
its exponents; the first is proved in
{module -checked}`TauCeti.Analysis.Sobolev.GagliardoNirenberg.Basic`, and this file proves the
second.

* *Scaling forces $`\theta`.* Replacing $`u` by its dilate $`u (r^{-1} \cdot)` multiplies $`\|u\|_q`
  by $`r^{d / q}`, $`\|u\|_2` by $`r^{d / 2}` and $`\|\nabla u\|_2` by $`r^{d / 2 - 1}`
  ({name}`MeasureTheory.Measure.eLpNorm_comp_inv_smul`,
  {name (scope := "TauCeti.Analysis.Sobolev.Dilation")}`MeasureTheory.Measure.eLpNorm_fderiv_comp_inv_smul`).
  If the inequality held, for some $`\theta` and some constant, for all compactly supported smooth
  functions, then applying it to the dilates of one bump function would bound
  $`r^{d / q - d / 2 + \theta}` uniformly in $`r > 0`, so that exponent vanishes and
  $`\theta = d / 2 - d / q`
  ({name (scope := "TauCeti.Analysis.Sobolev.GagliardoNirenberg.Basic")}`TauCeti.eq_of_forall_eLpNorm_le_mul_rpow_mul_rpow`,
  in {module -checked}`TauCeti.Analysis.Sobolev.GagliardoNirenberg.Basic`). This holds for every
  exponent $`q \ne 0`, $`q = \infty` included, on every nontrivial finite-dimensional real normed
  space with an additive Haar measure.
* *In dimension two the endpoint $`q = \infty` is excluded.* In a two-dimensional real inner product
  space, the function $`\log \log (4 / \|x\|)`, multiplied by a smooth cutoff equal to $`1` near the
  origin, lies in $`W^{1,2}` of the whole space but is not essentially bounded
  ({name}`TauCeti.exists_w1p_value_eq_log_log_not_memLp_top`). Hence no inequality
  $`\|u\|_\infty \le C \|u\|_2^{1 - \theta} \|\nabla u\|_2^{\theta}` with $`0 \le \theta \le 1`
  holds on $`W^{1,2}`
  ({forward (full := TauCeti.Examples.GagliardoNirenberg.not_exists_eLpNorm_w1p_value_top_le_of_finrank_eq_two)}`not_exists_eLpNorm_w1p_value_top_le_of_finrank_eq_two`),
  although scaling alone allows $`\theta = 1` there.

## References

* O. A. Ladyzhenskaya, _The Mathematical Theory of Viscous Incompressible Flow_, 2nd ed., Gordon
  and Breach, 1969, Chapter 1, §1.
* J. Bedrossian and V. Vicol, *The Mathematical Analysis of the Incompressible Euler and
  Navier–Stokes Equations: An Introduction*, Graduate Studies in Mathematics 225, American
  Mathematical Society, 2022, Theorem A.26.
* L. C. Evans, _Partial Differential Equations_, §5.6.3 (the example $`\log \log (1 / |x|)` of an
  unbounded $`W^{1,n}` function).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Module Set Topology TopologicalSpace
open scoped ENNReal NNReal

namespace TauCeti.Examples.GagliardoNirenberg

section Endpoint

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- *The endpoint $`q = \infty` of the Gagliardo–Nirenberg inequality fails in dimension two.* In a
two-dimensional real inner product space {lean}`E` there is no constant $`C` and no
$`\theta \in [0, 1]` with

$`\|u\|_\infty \le C \|u\|_2^{1 - \theta} \|\nabla u\|_2^{\theta}`

for every $`u \in W^{1,2}(E)`: the right side is always finite, while
{name}`TauCeti.exists_w1p_value_eq_log_log_not_memLp_top` supplies an element of $`W^{1,2}(E)` that
is not essentially bounded. By
{name (scope := "TauCeti.Analysis.Sobolev.GagliardoNirenberg.Basic")}`TauCeti.eq_of_forall_eLpNorm_le_mul_rpow_mul_rpow`,
$`\theta = 1` is the only exponent that scaling allows at $`q = \infty` in dimension two. -/
theorem not_exists_eLpNorm_w1p_value_top_le_of_finrank_eq_two (hE : finrank ℝ E = 2) :
    ¬ ∃ (C : ℝ≥0) (θ : ℝ), 0 ≤ θ ∧ θ ≤ 1 ∧ ∀ u : W1p (volume : Measure E) ⊤ 2,
      eLpNorm (W1p.value u) ∞ volume ≤
        C * (eLpNorm (W1p.value u) 2 volume ^ (1 - θ) *
          eLpNorm (W1p.gradient u) 2 volume ^ θ) := by
  rintro ⟨C, θ, hθ0, hθ1, h⟩
  obtain ⟨u, -, hu⟩ := exists_w1p_value_eq_log_log_not_memLp_top (μ := volume) (p := 2) hE.ge
    (by simp [hE])
  have hμ : (volume : Measure E) ≤ volume.restrict ((⊤ : Opens E) : Set E) := by
    rw [Opens.coe_top, Measure.restrict_univ]
  have hv := (Lp.memLp (W1p.value u)).mono_measure hμ
  have hg := (Lp.memLp (W1p.gradient u)).mono_measure hμ
  refine hu ((memLp_iff_eLpNorm_of_ne_zero ENNReal.top_ne_zero).2 ((h u).trans_lt ?_))
  exact ENNReal.mul_lt_top ENNReal.coe_lt_top (ENNReal.mul_lt_top
    (ENNReal.rpow_lt_top_of_nonneg (by linarith) hv.eLpNorm_ne_top)
    (ENNReal.rpow_lt_top_of_nonneg hθ0 hg.eLpNorm_ne_top))

end Endpoint

end TauCeti.Examples.GagliardoNirenberg
