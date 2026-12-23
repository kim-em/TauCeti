/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.L2Multiplier.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import scripts.DocRoles

set_option doc.verso true

/-!
# $`L^q` bounds of Fourier multipliers pass to limits and dilation limits of their symbols

Let $`T_m` be the Fourier multiplier on $`L^2(E, F)` with symbol $`m \in L^{\infty}(E)`
({name}`MeasureTheory.Lp.fourierMultiplierCLM`). Conjugating $`T_m` by the normalized dilation of
$`L^2` dilates its symbol ({name}`MeasureTheory.Lp.fourierMultiplierCLM_dilateLp`), and a normalized
dilation multiplies every $`L^q` seminorm by the same factor. So a bound
$`\|T_m f\|_q \le C \|f\|_q` for all $`f \in L^2` holds with the same constant for every dilated
symbol $`m (c \cdot \cdot)`, $`c > 0`
({forward}`MeasureTheory.Lp.eLpNorm_fourierMultiplierCLM_dilateLp_le`).

If uniformly bounded symbols converge almost everywhere, the multipliers converge strongly on $`L^2`
({name}`MeasureTheory.Lp.tendsto_fourierMultiplierCLM_apply`), and Fatou's lemma along an almost
everywhere convergent subsequence passes a common $`L^q` bound to the limit
({forward}`MeasureTheory.Lp.eLpNorm_fourierMultiplierCLM_le_of_tendsto`). In particular, if the
dilated symbols $`m(c(n) \cdot \cdot)` converge almost everywhere to a symbol $`m_0`, the bound for
$`m` holds for $`m_0`
({forward}`MeasureTheory.Lp.eLpNorm_fourierMultiplierCLM_le_of_tendsto_comp_smul`). As
$`c \to \infty` the limit symbol records the behaviour of $`m` at high frequencies, and as
$`c \to 0` at low frequencies. So an $`L^q`-bounded multiplier has $`L^q`-bounded multipliers as its
symbol's limits at high and at low frequencies; conversely, a multiplier whose symbol is asymptotic
at infinity to that of an unbounded operator is unbounded itself, whatever its symbol does on
bounded sets.

## Main declarations

* {forward}`MeasureTheory.Lp.eLpNorm_fourierMultiplierCLM_dilateLp_le`: $`L^q` bounds are invariant
  under dilating the symbol.
* {forward}`MeasureTheory.Lp.eLpNorm_fourierMultiplierCLM_le_of_tendsto`: $`L^q` bounds pass to
  almost everywhere limits of uniformly bounded symbols.
* {forward}`MeasureTheory.Lp.eLpNorm_fourierMultiplierCLM_le_of_tendsto_comp_smul`: $`L^q` bounds
  pass to almost everywhere limits of dilated symbols.

## References

* L. Grafakos, _Classical Fourier Analysis_, 3rd ed., Section 2.5 (dilations of multipliers).
-/

public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace MeasureTheory.Lp

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F]

/-- *Dilating the symbol preserves $`L^q` bounds.* If the multiplier with symbol {lean}`m` satisfies
$`\|T_m f\|_q \le C \|f\|_q` for every $`f \in L^2`, then so does the multiplier with the dilated
symbol $`m (r^{-1} \cdot \cdot)` (the dilation by {lean}`r` on $`L^{\infty}`), for every $`r > 0`,
with the same constant. -/
theorem eLpNorm_fourierMultiplierCLM_dilateLp_le {m : Lp ℂ ∞ (volume : Measure E)}
    {q : ℝ≥0∞} {C : ℝ≥0∞}
    (hC : ∀ f : Lp F 2 (volume : Measure E),
      eLpNorm (fourierMultiplierCLM F m f) q volume ≤ C * eLpNorm f q volume)
    {r : ℝ} (hr : 0 < r) (f : Lp F 2 (volume : Measure E)) :
    eLpNorm (fourierMultiplierCLM F (Measure.dilateLp volume ℝ ∞ r hr m) f) q volume ≤
      C * eLpNorm f q volume := by
  -- Both sides of the bound for `D_r f` carry the same factor `r ^ (n / q - n / 2)`.
  have h := hC (Measure.dilateLp volume ℝ 2 r hr f)
  rw [fourierMultiplierCLM_dilateLp, Measure.eLpNorm_dilateLp, Measure.eLpNorm_dilateLp,
    mul_left_comm] at h
  exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos hr _)).ne'
    ENNReal.ofReal_ne_top).1 h

/-- *$`L^q` bounds pass to almost everywhere limits of symbols.* Let the symbols $`M(n)` be
eventually bounded in $`L^{\infty}` and converge almost everywhere to {lean}`m₀`. If the multipliers
with symbols $`M(n)` satisfy $`\|T_{M n} f\|_q \le C \|f\|_q`, then so does the multiplier with
symbol {lean}`m₀`, with the same constant: the multipliers converge strongly on $`L^2`, and Fatou's
lemma applies along an almost everywhere convergent subsequence. -/
theorem eLpNorm_fourierMultiplierCLM_le_of_tendsto {M : ℕ → Lp ℂ ∞ (volume : Measure E)}
    {m₀ : Lp ℂ ∞ (volume : Measure E)} {B : ℝ} (hB : ∀ᶠ n in atTop, ‖M n‖ ≤ B)
    (hlim : ∀ᵐ ξ ∂volume, Tendsto (fun n ↦ M n ξ) atTop (𝓝 (m₀ ξ)))
    (f : Lp F 2 (volume : Measure E)) {q : ℝ≥0∞} {C : ℝ≥0∞}
    (hC : ∀ n, eLpNorm (fourierMultiplierCLM F (M n) f) q volume ≤ C * eLpNorm f q volume) :
    eLpNorm (fourierMultiplierCLM F m₀ f) q volume ≤ C * eLpNorm f q volume := by
  obtain ⟨ns, -, hae⟩ := (tendstoInMeasure_of_tendsto_Lp
    (tendsto_fourierMultiplierCLM_apply hB hlim f)).exists_seq_tendsto_ae
  refine (Lp.eLpNorm_lim_le_liminf_eLpNorm (fun _ ↦ Lp.aestronglyMeasurable _) _
    (Lp.aestronglyMeasurable _) hae).trans ?_
  exact liminf_le_of_frequently_le' (.of_forall fun n ↦ hC (ns n))

/-- *$`L^q` bounds pass to dilation limits of the symbol.* Let $`m = \psi` almost everywhere, and
let the dilated symbols $`\psi(c(n) \cdot \cdot)`, $`c(n) > 0`, converge almost everywhere to
{lean}`m₀`. If the multiplier with symbol {lean}`m` satisfies $`\|T_m f\|_q \le C \|f\|_q` for every
$`f \in L^2`, then so does the multiplier with symbol {lean}`m₀`, with the same constant. -/
theorem eLpNorm_fourierMultiplierCLM_le_of_tendsto_comp_smul
    {m m₀ : Lp ℂ ∞ (volume : Measure E)} {ψ : E → ℂ} (hψ : m =ᵐ[volume] ψ) {c : ℕ → ℝ}
    (hc : ∀ n, 0 < c n) (hlim : ∀ᵐ ξ ∂volume, Tendsto (fun n ↦ ψ (c n • ξ)) atTop (𝓝 (m₀ ξ)))
    {q : ℝ≥0∞} {C : ℝ≥0∞}
    (hC : ∀ f : Lp F 2 (volume : Measure E),
      eLpNorm (fourierMultiplierCLM F m f) q volume ≤ C * eLpNorm f q volume)
    (f : Lp F 2 (volume : Measure E)) :
    eLpNorm (fourierMultiplierCLM F m₀ f) q volume ≤ C * eLpNorm f q volume := by
  set M : ℕ → Lp ℂ ∞ (volume : Measure E) :=
    fun n ↦ Measure.dilateLp volume ℝ ∞ (c n)⁻¹ (inv_pos.2 (hc n)) m
  -- The dilation by `(c n)⁻¹` on `L^∞` is precomposition with `ξ ↦ c n • ξ`.
  have hM : ∀ᵐ ξ ∂volume, ∀ n, M n ξ = ψ (c n • ξ) := ae_all_iff.2 fun n ↦ by
    filter_upwards [Measure.coeFn_dilateLp_top (μ := volume) (𝕜 := ℝ) (inv_pos.2 (hc n)) m,
      (Measure.quasiMeasurePreserving_smul (volume : Measure E) (hc n).ne').ae_eq_comp hψ]
      with ξ h₁ h₂
    rw [h₁, inv_inv]
    exact h₂
  exact eLpNorm_fourierMultiplierCLM_le_of_tendsto (B := ‖m‖)
    (.of_forall fun n ↦ (LinearIsometryEquiv.norm_map _ m).le)
    (by filter_upwards [hM, hlim] with ξ h₁ h₂; exact (tendsto_congr h₁).2 h₂) f fun n ↦
    eLpNorm_fourierMultiplierCLM_dilateLp_le hC _ f

end MeasureTheory.Lp
