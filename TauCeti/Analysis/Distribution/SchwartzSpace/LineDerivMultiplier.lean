/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.FourierMultiplier
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import TauCeti.Analysis.Sobolev.DerivativeUnbounded
import scripts.DocRoles

set_option doc.verso true

/-!
# The symbol $`\langle \xi, m \rangle` is not an $`L^p` Fourier multiplier

Let $`E` be a finite-dimensional real inner product space and $`m \ne 0` a vector of $`E`. The
Fourier multiplier with the linear symbol $`\xi \mapsto \langle \xi, m \rangle` is, up to the factor
$`2\pi i`, the directional derivative $`\partial_m`
({name}`SchwartzMap.lineDeriv_eq_fourierMultiplierCLM`). Since $`\partial_m` is unbounded in every
$`L^p` seminorm ({name}`TauCeti.not_exists_eLpNorm_fderiv_apply_le_const_mul_eLpNorm`), so is this
multiplier: for no exponent $`p \ne 0`, including $`p = 1` and $`p = \infty`, is there a constant
$`C` with

$`\|\mathcal{F}^{-1}(\langle \cdot, m \rangle \cdot \mathcal{F} f)\|_p \le C \|f\|_p`

for every Schwartz function $`f`
({forward}`SchwartzMap.not_exists_eLpNorm_fourierMultiplierCLM_inner_le`). On the real line the
symbol is $`m(\xi) = \xi` ({forward}`SchwartzMap.not_exists_eLpNorm_fourierMultiplierCLM_id_le`).
This is consistent with the Mihlin–Hörmander multiplier theorem
({name (scope := "TauCeti.Analysis.Fourier.MihlinHormander")}`SchwartzMap.exists_eLpNorm_fourierMultiplierCLM_le_of_norm_iteratedFDeriv_le`),
whose hypothesis of order zero asks the symbol to be bounded, which $`\langle \xi, m \rangle` is
not.

## Main declarations

* {forward}`SchwartzMap.not_exists_eLpNorm_fourierMultiplierCLM_inner_le`: the multiplier with
  symbol $`\langle \xi, m \rangle`, $`m \ne 0`, is unbounded in every $`L^p` seminorm.
* {forward}`SchwartzMap.not_exists_eLpNorm_fourierMultiplierCLM_id_le`: on $`\mathbb{R}`, the
  multiplier with symbol $`\xi` is unbounded in every $`L^p` seminorm.

## References

* L. Grafakos, _Classical Fourier Analysis_, 3rd ed., Section 2.5 and Theorem 6.2.7.
-/

public section

namespace SchwartzMap

open MeasureTheory Real
open scoped ENNReal NNReal SchwartzMap LineDeriv

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] [Nontrivial F]

/-- *The linear symbol $`\langle \xi, m \rangle` is not an $`L^p` Fourier multiplier.* For
$`m \ne 0` and every exponent $`p \ne 0`, including $`p = \infty`, there is no constant $`C` with
$`\|\mathcal{F}^{-1}(\langle \cdot, m \rangle \cdot \mathcal{F} f)\|_p \le C \|f\|_p` for every
Schwartz function $`f`. -/
theorem not_exists_eLpNorm_fourierMultiplierCLM_inner_le {m : E} (hm : m ≠ 0) {p : ℝ≥0∞}
    (hp₀ : p ≠ 0) :
    ¬ ∃ C : ℝ≥0, ∀ f : 𝓢(E, F),
      eLpNorm (fourierMultiplierCLM F (inner ℝ · m) f) p μ ≤ C * eLpNorm f p μ := by
  rintro ⟨C, hC⟩
  -- A bound on the multiplier bounds `∂ₘ = 2πi T` on the smooth compactly supported functions.
  refine TauCeti.not_exists_eLpNorm_fderiv_apply_le_const_mul_eLpNorm μ (F := F) hm hp₀
    (k := ⊤) ⟨‖(2 * π * Complex.I : ℂ)‖₊ * C, fun u hu hus => ?_⟩
  set f : 𝓢(E, F) := hus.toSchwartzMap hu
  have hfu : (f : E → F) = u := by
    ext x
    simp [f]
  have hf : (fun x => fderiv ℝ u x m) =
      (2 * π * Complex.I) • ⇑(fourierMultiplierCLM F (inner ℝ · m) f) := by
    funext x
    rw [Pi.smul_apply, ← smul_apply, ← lineDeriv_eq_fourierMultiplierCLM,
      lineDerivOp_apply_eq_fderiv, hfu]
  calc eLpNorm (fun x => fderiv ℝ u x m) p μ
      = ‖(2 * π * Complex.I : ℂ)‖₊ * eLpNorm (fourierMultiplierCLM F (inner ℝ · m) f) p μ := by
        rw [hf, eLpNorm_const_smul, eNorm_eq_nnNorm]
    _ ≤ ‖(2 * π * Complex.I : ℂ)‖₊ * (C * eLpNorm u p μ) := by
        rw [← hfu]
        gcongr
        exact hC f
    _ = ↑(‖(2 * π * Complex.I : ℂ)‖₊ * C) * eLpNorm u p μ := by
        rw [ENNReal.coe_mul]
        ring

/-- *The symbol $`\xi` is not an $`L^p` Fourier multiplier on $`\mathbb{R}`.* For every exponent
$`p \ne 0`, including $`p = \infty`, there is no constant $`C` with
$`\|\mathcal{F}^- (\xi \cdot \mathcal{F} f)\|_p \le C \|f\|_p` for every Schwartz function $`f` on
the real line. -/
theorem not_exists_eLpNorm_fourierMultiplierCLM_id_le (μ : Measure ℝ) [μ.IsAddHaarMeasure]
    {p : ℝ≥0∞} (hp₀ : p ≠ 0) :
    ¬ ∃ C : ℝ≥0, ∀ f : 𝓢(ℝ, F),
      eLpNorm (fourierMultiplierCLM F (fun ξ : ℝ => ξ) f) p μ ≤ C * eLpNorm f p μ := by
  simpa [Real.inner_apply] using
    not_exists_eLpNorm_fourierMultiplierCLM_inner_le μ (F := F) one_ne_zero hp₀

end SchwartzMap
