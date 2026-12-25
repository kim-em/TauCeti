/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.AdelicGaussSum
public import TauCeti.NumberTheory.NumberField.CMField.Norm.Density
import TauCeti.NumberTheory.NumberField.Countable
import TauCeti.NumberTheory.NumberField.Global.Adeles.IdealZeta
import scripts.DocRoles

set_option doc.verso true

/-!
# The density of the standard lattice at an integral norm is close to
$`\operatorname{vol}(\hat{O})^n`

Let $`E` be a CM field with integral finite adeles {forward_lean}`Ô`, standard finite character
$`\psi_f`, and dual lattice $`\mathfrak{d} = \{z \in \mathbb{A}_f^+ : \psi_f(z\hat{O}) = 1\}` in the
self-adjoint finite adeles $`\mathbb{A}_f^+`. Suppose that {forward_lean}`Ô` contains an element
$`\tau` of trace one, {forward_lean}`τ + star τ = 1` (for instance the element
{name (scope := "TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.Data")}`TauCeti.WeilData.traceOne`
of Weil data). For the indicator of the standard lattice $`\hat{O}^n`, the density
$`\delta(1_{\hat{O}^n}, \alpha)` ({name}`TauCeti.normDensity`) at an integral self-adjoint norm
$`\alpha` is the integral over $`\mathbb{A}_f^+` of the adelic Gauss sums
$`G(b) = \int_{\hat{O}^n} \psi_f(b (w^* w - \alpha) / 2) \, dw` ({name}`TauCeti.adelicGaussSum`).
The trace-one element makes $`G = \mu(\hat{O})^n` on $`\mathfrak{d}`
({name}`TauCeti.adelicGaussSum_eq_pow_of_mem_selfAdjointFiniteAdeleDual`), and $`\mathfrak{d}` has
measure one. The other frequencies are bounded by the ideal-zeta bound
$`\int \|G\| \le \zeta_{\hat{O}}(k) \mu(\hat{O})^n` of
{name}`TauCeti.lintegral_enorm_adelicGaussSum_le_submoduleZeta`, minus the contribution of
$`\mathfrak{d}`. Hence

$`\|\delta(1_{\hat{O}^n}, \alpha) - \mu(\hat{O})^n\| \le (\zeta_{\hat{O}}(k) - 1) \mu(\hat{O})^n`
whenever $`n \ge 2 (k + 1)`.

Let $`f` be the number of infinite places of $`E`, so $`[E : \mathbb{Q}] = 2 f`. If $`8 f \le 2^u`,
then $`[E : \mathbb{Q}] \le 2^{u-2}`, and {name}`TauCeti.submoduleZeta_integralAdeles_pow_le` (with
exponent $`1`) gives $`\zeta_{\hat{O}}(2u + 3) \le 1 + 2^{-u-1}`. Taking $`k = 2u + 3`, the standard
density $`\delta(1_{\hat{O}^n}, 1) = x \operatorname{vol}(\hat{O})^n` satisfies
$`|x - 1| \le 2^{-u-1}` as soon as $`n \ge 4u + 8`. This is the estimate behind the comparison of
the masses of the standard lattices in consecutive ranks.

## Main results

* {forward}`TauCeti.normDensity_indicator_eq_integral_adelicGaussSum`: the density of the indicator
  of $`\hat{O}^n` is the integral of the Gauss sums.
* {forward}`TauCeti.eNorm_normDensity_indicator_sub_le`:
  $`\|\delta(1_{\hat{O}^n}, \alpha) - \mu(\hat{O})^n\| \le (\zeta_{\hat{O}}(k) - 1) \mu(\hat{O})^n`
  for $`n \ge 2 (k + 1)`, $`\alpha \in \hat{O}` self-adjoint, and an element of trace one in
  {forward_lean}`Ô`.
* {forward}`TauCeti.norm_sub_one_le_of_standardNormDensity_eq`: if {forward_lean}`Ô` has an element
  of trace one, $`8 f \le 2^u`, $`n \ge 4u + 8`, and
  $`\delta(1_{\hat{O}^n}, 1) = x \operatorname{vol}(\hat{O})^n` for the standard density, then
  $`|x - 1| \le 2^{-u-1}`.

## References

* W. T. Gan, J. Hanke, J.-K. Yu, _On an exact mass formula of Shimura_, Duke Math. J. 107 (2001).
* M. Kirschmer, _Definite quadratic and hermitian forms with small class number_ (2016), 4.2.7
  and 4.2.9.
* The statement of {forward}`TauCeti.norm_sub_one_le_of_standardNormDensity_eq` and its route
  (integral frequencies, then the ideal-zeta bounds) follow the source's corresponding lemma
  in [src/Lib/SiegelWeil/OneVector/SiegelClassSum.lean][SiegelClassSum] of the folder grh of
  https://github.com/lsernau/grh-lean at commit 72fead102f663d5c7a407964a13dc0cf9d977207.

[SiegelClassSum]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/SiegelWeil/OneVector/SiegelClassSum.lean
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField NumberField.IsCMField
  NumberField.InfinitePlace MeasureTheory MeasureTheory.Measure TauCeti.GlobalNumberFields
open scoped NumberField.AdeleRing ENNReal

namespace TauCeti

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]

/-- The density $`\delta(1_{\hat{O}^\iota}, \alpha)` of the indicator of the standard lattice
$`\hat{O}^\iota` is the integral over the self-adjoint finite adeles of the adelic Gauss sums
$`G(b)` with shift {lean}`α`. -/
theorem normDensity_indicator_eq_integral_adelicGaussSum (μ : Measure 𝔸ᶠ[E]) (α : 𝔸ᶠ[E]) :
    normDensity E μ ((Set.univ.pi fun _ : ι ↦ (integralAdeles (𝓞 E) E : Set 𝔸ᶠ[E])).indicator 1)
      α = ∫ b, adelicGaussSum E ι μ b α ∂selfAdjointFiniteAdeleHaar E := by
  rw [normDensity_def]
  refine integral_congr_ae (.of_forall fun b ↦ ?_)
  dsimp only
  rw [adelicGaussSum_def, ← integral_indicator
    (.univ_pi fun _ ↦ (isOpen_integralAdeles (𝓞 E) E).measurableSet)]
  congr 1
  ext x
  by_cases hx : x ∈ Set.univ.pi fun _ : ι ↦ (integralAdeles (𝓞 E) E : Set 𝔸ᶠ[E]) <;> simp [hx]

/-- *The density of the standard lattice is close to $`\mu(\hat{O})^n`.* Let {lean}`E` be a CM field
whose integral finite adeles {forward_lean}`Ô` contain an element of trace one, {lean}`μ` a
translation-invariant measure on $`\mathbb{A}_f` that is finite on compact sets, and
$`\alpha \in \hat{O}` self-adjoint. If $`2 (k + 1) \le n = |\iota|`, then the density of the
indicator of $`\hat{O}^\iota` at {lean}`α` satisfies
$`\|\delta(1_{\hat{O}^\iota}, \alpha) - \mu(\hat{O})^n\| \le (\zeta_{\hat{O}}(k) - 1) \mu(\hat{O})^n`,
where $`\zeta_{\hat{O}}` is the ideal zeta sum of {forward_lean}`Ô`. -/
theorem eNorm_normDensity_indicator_sub_le
    (hτ : ∃ τ ∈ integralAdeles (𝓞 E) E, τ + star τ = 1) (μ : Measure 𝔸ᶠ[E])
    [μ.IsAddLeftInvariant] [IsFiniteMeasureOnCompacts μ] {α : 𝔸ᶠ[E]}
    (hα : α ∈ integralAdeles (𝓞 E) E) (hαs : IsSelfAdjoint α) {k : ℕ}
    (hk : 2 * (k + 1) ≤ Fintype.card ι) :
    ‖normDensity E μ ((Set.univ.pi fun _ : ι ↦ (integralAdeles (𝓞 E) E : Set 𝔸ᶠ[E])).indicator 1)
        α - ((μ (integralAdeles (𝓞 E) E)).toReal : ℂ) ^ Fintype.card ι‖ₑ ≤
      (Module.submoduleZeta (integralAdeles (𝓞 E) E) (integralAdeles (𝓞 E) E) k - 1) *
        μ (integralAdeles (𝓞 E) E) ^ Fintype.card ι := by
  set ζ := Module.submoduleZeta (integralAdeles (𝓞 E) E) (integralAdeles (𝓞 E) E) k
  set G : selfAdjoint 𝔸ᶠ[E] → ℂ := fun b ↦ adelicGaussSum E ι μ b α
  set C : ℂ := ((μ (integralAdeles (𝓞 E) E)).toReal : ℂ) ^ Fintype.card ι
  set c := μ (integralAdeles (𝓞 E) E) ^ Fintype.card ι
  have hc : c ≠ ⊤ := ENNReal.pow_ne_top isCompact_integralAdeles.measure_lt_top.ne
  set D : Set (selfAdjoint 𝔸ᶠ[E]) := (selfAdjointFiniteAdeleDual E : Set (selfAdjoint 𝔸ᶠ[E]))
  have hD : MeasurableSet D := (isOpen_selfAdjointFiniteAdeleDual E).measurableSet
  have hDν : selfAdjointFiniteAdeleHaar E D = 1 :=
    selfAdjointFiniteAdeleHaar_selfAdjointFiniteAdeleDual E
  have hGD : Set.EqOn G (fun _ ↦ C) D :=
    fun b hb ↦ adelicGaussSum_eq_pow_of_mem_selfAdjointFiniteAdeleDual hτ μ hb hα hαs
  have hbound : ∫⁻ b, ‖G b‖ₑ ∂selfAdjointFiniteAdeleHaar E ≤ ζ * c :=
    lintegral_enorm_adelicGaussSum_le_submoduleZeta μ α hk
  -- the integral frequencies contribute `c` to the integral of `‖G‖`
  have hnorm : ‖C‖ₑ = c := by
    simp only [C, c, ← ofReal_norm, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_pow ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal isCompact_integralAdeles.measure_lt_top.ne]
  have hDlint : ∫⁻ b in D, ‖G b‖ₑ ∂selfAdjointFiniteAdeleHaar E = c := by
    rw [setLIntegral_congr_fun hD fun b hb ↦ congrArg (‖·‖ₑ) (hGD hb), setLIntegral_const,
      hnorm, hDν, mul_one]
  have hsum := lintegral_add_compl (fun b ↦ ‖G b‖ₑ) hD (μ := selfAdjointFiniteAdeleHaar E)
  rw [hDlint] at hsum
  by_cases hint : Integrable G (selfAdjointFiniteAdeleHaar E)
  · have hDint : ∫ b in D, G b ∂selfAdjointFiniteAdeleHaar E = C := by
      simp [setIntegral_congr_fun hD hGD, Measure.real_def, hDν]
    rw [normDensity_indicator_eq_integral_adelicGaussSum, ← integral_add_compl hD hint, hDint,
      add_sub_cancel_left, ENNReal.sub_mul fun _ _ ↦ hc, one_mul]
    exact (eNorm_integral_le_lintegral_eNorm _).trans
      (ENNReal.le_sub_of_add_le_left hc (hsum.trans_le hbound))
  -- otherwise `∫ ‖G‖ = ∞`, which forces `ζ_Ô(k) = ∞` and `c ≠ 0`
  have hinf : ζ * c = ⊤ := by
    refine top_le_iff.mp (le_of_not_gt fun hlt ↦ hint ?_)
    exact ⟨(continuous_adelicGaussSum μ α).aestronglyMeasurable, hbound.trans_lt hlt⟩
  obtain ⟨hζ, hc0⟩ := (ENNReal.mul_eq_top.mp hinf).resolve_left fun h ↦ hc h.2
  rw [hζ, ENNReal.top_sub ENNReal.one_ne_top, ENNReal.top_mul hc0]
  exact le_top

/-- *The standard density of the standard lattice in large rank.* Let {lean}`E` be a CM field with
$`f` infinite places (all complex, so $`f = \operatorname{nrComplexPlaces}(E)`) whose integral
finite adeles {forward_lean}`Ô` contain an element of trace one. If $`8 f \le 2^u`,
$`4u + 8 \le n = |\iota|`, and the standard density of the indicator of $`\hat{O}^\iota` at the norm
$`1` is $`\delta(1_{\hat{O}^\iota}, 1) = x \operatorname{vol}(\hat{O})^n`, then
$`\|x - 1\| \le 2^{-u-1}`. -/
theorem norm_sub_one_le_of_standardNormDensity_eq
    (hτ : ∃ τ ∈ integralAdeles (𝓞 E) E, τ + star τ = 1) {u : ℕ}
    (hu : 8 * nrComplexPlaces E ≤ 2 ^ u) (hn : 4 * u + 8 ≤ Fintype.card ι) {x : ℂ}
    (hx : standardNormDensity E
      ((Set.univ.pi fun _ : ι ↦ (integralAdeles (𝓞 E) E : Set 𝔸ᶠ[E])).indicator 1) 1 =
        x * (volIntegralAdeles E : ℂ) ^ Fintype.card ι) :
    ‖x - 1‖ ≤ 2⁻¹ ^ (u + 1) := by
  -- `[E : ℚ] = 2 f ≤ 2^(u - 2)`, so `ζ_Ô(2u + 3) ≤ 1 + 2^(-u-1)`
  have hdeg := IsTotallyComplex.finrank (K := E)
  have hf : 0 < nrComplexPlaces E := by
    have := Module.finrank_pos (R := ℚ) (M := E)
    omega
  obtain ⟨w, rfl⟩ : ∃ w, u = w + 3 := by
    have : 2 ^ 3 ≤ 2 ^ u := (by omega : 2 ^ 3 ≤ 8 * nrComplexPlaces E).trans hu
    exact ⟨u - 3, by have := (Nat.pow_le_pow_iff_right (by norm_num)).mp this; omega⟩
  have hv : 1 * Module.finrank ℚ E ≤ 2 ^ (w + 1) := by
    have : 2 ^ (w + 3) = 4 * 2 ^ (w + 1) := by ring
    omega
  have hζ : Module.submoduleZeta (integralAdeles (𝓞 E) E) (integralAdeles (𝓞 E) E)
      (2 * (w + 3) + 3) ≤ 1 + 2⁻¹ ^ (w + 3 + 1) := by
    simpa [show w + 3 + 1 + (w + 1) + 4 = 2 * (w + 3) + 3 by omega] using
      submoduleZeta_integralAdeles_pow_le (u := w + 3 + 1) hv
  have h := eNorm_normDensity_indicator_sub_le (ι := ι) (k := 2 * (w + 3) + 3) hτ
    (standardFiniteAdeleHaar E) (one_mem _) (.one _) (by omega)
  rw [← standardNormDensity_def, hx, standardFiniteAdeleHaar_integralAdeles] at h
  rw [ENNReal.coe_toReal, ← sub_one_mul, eNorm_mul] at h
  have hV : (volIntegralAdeles E : ℝ≥0∞) ^ Fintype.card ι ≠ 0 :=
    pow_ne_zero _ (by simpa using volIntegralAdeles_ne_zero E)
  have h1 : ‖x - 1‖ₑ ≤ 2⁻¹ ^ (w + 3 + 1) :=
    ((ENNReal.mul_le_mul_iff_left hV (by simp)).mp (by simpa [eNorm_eq_nnNorm] using h)).trans
      (tsub_le_iff_left.mpr hζ)
  simpa using ENNReal.toReal_mono (by simp) h1

end TauCeti
