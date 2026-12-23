/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convolution
public import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.Calculus.ContDiff.Convolution
import TauCeti.Analysis.Convolution.Young
import scripts.DocRoles

set_option doc.verso true

/-!
# Young's inequality for the derivative of a convolution

Convolution with a fixed compactly supported $`C^1` kernel $`f` gains one derivative on $`L^p`:
since the derivative falls on the kernel, $`D(f \star_L g) = Df \star g`
({forward}`HasCompactSupport.fderiv_convolution_left`), and
$`\|D(f \star_L g)\|_p \le \|L\| \, \|Df\|_1 \, \|g\|_p`
({forward}`HasCompactSupport.eLpNorm_fderiv_convolution_left_le`). So mollification with a fixed
kernel turns convergence in $`L^p` into convergence in $`W^{1,p}`. The constant is finite, so
$`g \mapsto D(f \star_L g)` is bounded on $`L^p`
({forward}`HasCompactSupport.exists_eLpNorm_fderiv_convolution_left_le`). For a smooth kernel the
same argument applies to derivatives of every order: each derivative of $`f \star_L g` lies in
$`L^p` ({forward}`HasCompactSupport.memLp_iteratedFDeriv_convolution_left`).
-/

public section

open ContinuousLinearMap MeasureTheory
open scoped Convolution ENNReal NNReal

variable {G E E' F : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [μ.IsAddHaarMeasure] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F]
  [NormedSpace ℝ F] (L : E →L[ℝ] E' →L[ℝ] F) {f : G → E} {p : ℝ≥0∞}

/-- *The derivative of a convolution falls on the kernel.* If {lean}`f` is $`C^1` with compact
support and {lean}`g` is locally integrable, then $`D(f \star_L g) = Df \star_{L'} g`, where
$`L'(a, b, v) = L(a(v), b)`. -/
theorem HasCompactSupport.fderiv_convolution_left {g : G → E'} (hfc : HasCompactSupport f)
    (hf : ContDiff ℝ 1 f) (hg : LocallyIntegrable g μ) :
    fderiv ℝ (f ⋆[L, μ] g) = fderiv ℝ f ⋆[L.precompL G, μ] g :=
  funext fun x ↦ (hfc.hasFDerivAt_convolution_left L hf hg x).fderiv

/-- *Young's inequality for the derivative of a convolution.* If {lean}`f` is $`C^1` with compact
support and $`g \in L^p`, $`1 \le p \le \infty`, then
$`\|D(f \star_L g)\|_p \le \|L\| \, \|Df\|_1 \, \|g\|_p`. -/
theorem HasCompactSupport.eLpNorm_fderiv_convolution_left_le {g : G → E'}
    (hfc : HasCompactSupport f) (hf : ContDiff ℝ 1 f) (hp : 1 ≤ p) (hg : MemLp g p μ) :
    eLpNorm (fderiv ℝ (f ⋆[L, μ] g)) p μ ≤
      ‖L‖ₑ * eLpNorm (fderiv ℝ f) 1 μ * eLpNorm g p μ := by
  -- The derivative falls on `f`, so this is Young's inequality for the kernel `Df`.
  rw [hfc.fderiv_convolution_left L hf (hg.locallyIntegrable hp)]
  refine (eLpNorm_convolution_le (L.precompL G)
    (hf.continuous_fderiv one_ne_zero).aestronglyMeasurable hg.aestronglyMeasurable hp).trans ?_
  gcongr
  exact eNorm_le_iff_norm_le.2 (norm_precompL_le G L)

/-- *Convolution with a compactly supported $`C^1` kernel is bounded from $`L^p` to functions with
derivative in $`L^p`.* For $`1 \le p \le \infty` there is a finite constant $`K`, depending only on
{lean}`L`, {lean}`f` and the measure, with $`\|D(f \star_L g)\|_p \le K \, \|g\|_p` for all
$`g \in L^p`. The explicit constant is in
{name}`HasCompactSupport.eLpNorm_fderiv_convolution_left_le`. -/
theorem HasCompactSupport.exists_eLpNorm_fderiv_convolution_left_le
    (hfc : HasCompactSupport f) (hf : ContDiff ℝ 1 f) (hp : 1 ≤ p) :
    ∃ K : ℝ≥0, ∀ g : G → E', MemLp g p μ →
      eLpNorm (fderiv ℝ (f ⋆[L, μ] g)) p μ ≤ K * eLpNorm g p μ := by
  lift ‖L‖ₑ * eLpNorm (fderiv ℝ f) 1 μ to ℝ≥0 using ENNReal.mul_ne_top eNorm_ne_top
    ((hf.continuous_fderiv one_ne_zero).memLp_of_hasCompactSupport
      (hfc.fderiv ℝ)).eLpNorm_ne_top with K hK
  exact ⟨K, fun g hg ↦ hK ▸ hfc.eLpNorm_fderiv_convolution_left_le L hf hp hg⟩

/-- *Derivatives of a convolution with a compactly supported smooth kernel lie in $`L^p`.* If
{lean}`f` is $`C^N` with compact support and $`g \in L^p` for $`1 \le p \le \infty`, then for
$`n \le N` the {lean}`n`-th derivative of $`f \star_L g` lies in $`L^p`. -/
theorem HasCompactSupport.memLp_iteratedFDeriv_convolution_left {N : ℕ∞} {g : G → E'}
    (hfc : HasCompactSupport f) (hf : ContDiff ℝ N f) {n : ℕ} (hn : n ≤ N) (hp : 1 ≤ p)
    (hg : MemLp g p μ) : MemLp (iteratedFDeriv ℝ n (f ⋆[L, μ] g)) p μ := by
  have hint : Integrable (iteratedFDeriv ℝ n f) μ :=
    (hf.continuous_iteratedFDeriv (by exact_mod_cast hn)).integrable_of_hasCompactSupport
      (hfc.iteratedFDeriv n)
  -- The derivatives fall on `f`, so this is Young's inequality for the kernel `Dⁿ f`.
  rw [hfc.iteratedFDeriv_convolution_left L hf (hg.locallyIntegrable hp) hn]
  exact hint.memLp_convolution _ hg hp
