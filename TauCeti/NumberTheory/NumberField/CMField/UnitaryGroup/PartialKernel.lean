/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Algebra.Group.Units.Countable
import TauCeti.Data.Matrix.Countable
import TauCeti.NumberTheory.NumberField.Countable
import scripts.DocRoles

set_option doc.verso true

/-!
# Partial automorphic kernels on adelic unitary groups

For a framed hermitian space $`V = (J, x)` of signs $`s` over a CM field $`E`, functions
$`k : G_{\infty}(s) \to \mathbb{C}` and $`\varphi : G_f \to \mathbb{C}`, a weight
$`a : U(J)(E) \to \mathbb{C}`, and a subset $`Z \subseteq U(J)(E)`, this file defines the weighted
rational kernel term {forward}`TauCeti.FramedHermitianSpace.kernelTerm` and the partial kernel
{forward}`TauCeti.FramedHermitianSpace.partialKernel` summed over $`Z`, and proves their left
rational invariance
({forward (full := TauCeti.FramedHermitianSpace.partialKernel_rationalEmbedding_mul)}`partialKernel_rationalEmbedding_mul`),
right finite-level invariance
({forward (full := TauCeti.FramedHermitianSpace.partialKernel_mul_ofFinite)}`partialKernel_mul_ofFinite`),
and reproduction under right convolution with an idempotent archimedean kernel
({forward (full := TauCeti.FramedHermitianSpace.integral_mul_kernelTerm)}`integral_mul_kernelTerm`,
{forward (full := TauCeti.FramedHermitianSpace.integral_mul_partialKernel)}`integral_mul_partialKernel`).

## Attribution

The definitions and invariance / convolution-reproducing lemmas follow \[ShortProof\],
[src/Lib/Adelic/TraceFormula/Convergence.lean][Convergence] (New.Space.kernelTerm,
New.Space.partialKernel, New.Space.partialKernel\_ratEmbed\_mul,
New.Space.hasLevel\_partialKernel, New.Space.integral\_mul\_kernelTerm,
New.Space.realConv\_partialKernel) in [lsernau/grh-lean](https://github.com/lsernau/grh-lean)
(commit [72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1]); the formalization here is
independent of that code and drops unnecessary hypotheses on $`\varphi` and $`\mu`.

[Convergence]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Adelic/TraceFormula/Convergence.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public noncomputable section

open Matrix MeasureTheory NumberField
open scoped ENNReal

namespace TauCeti.FramedHermitianSpace

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {s : ι → ℤˣ} (V : FramedHermitianSpace E s)

/-- The term of a rational point {lean}`γ`, weighted by {lean}`a γ`, in the automorphic kernel of
$`k \otimes \varphi` at the pair $`(g, x)`:
$`a(\gamma) \cdot (k((g^{-1} \gamma x)_\infty) \cdot \varphi((g^{-1} \gamma x)_f))`. -/
def kernelTerm (k : infiniteAdelicUnitaryGroup E s → ℂ) (φ : finiteAdelicUnitaryGroup E ι → ℂ)
    (a : unitaryGroupOf V.gram → ℂ) (g : adelicUnitaryGroup E s) (γ : unitaryGroupOf V.gram)
    (x : adelicUnitaryGroup E s) : ℂ :=
  a γ * (k (adelicUnitaryGroup.infinitePart E s (g⁻¹ * V.rationalEmbedding γ * x)) *
    φ (adelicUnitaryGroup.finitePart E s (g⁻¹ * V.rationalEmbedding γ * x)))

/-- Unfolding lemma for {name}`TauCeti.FramedHermitianSpace.kernelTerm`. -/
theorem kernelTerm_def (k : infiniteAdelicUnitaryGroup E s → ℂ)
    (φ : finiteAdelicUnitaryGroup E ι → ℂ) (a : unitaryGroupOf V.gram → ℂ)
    (g : adelicUnitaryGroup E s) (γ : unitaryGroupOf V.gram)
    (x : adelicUnitaryGroup E s) :
    V.kernelTerm k φ a g γ x =
      a γ * (k (adelicUnitaryGroup.infinitePart E s (g⁻¹ * V.rationalEmbedding γ * x)) *
        φ (adelicUnitaryGroup.finitePart E s (g⁻¹ * V.rationalEmbedding γ * x))) :=
  (rfl)

/-- The partial kernel of $`k \otimes \varphi` at $`(g, x)` summed over the rational points in
{lean}`Z`. -/
def partialKernel (k : infiniteAdelicUnitaryGroup E s → ℂ) (φ : finiteAdelicUnitaryGroup E ι → ℂ)
    (Z : Set (unitaryGroupOf V.gram)) (g x : adelicUnitaryGroup E s) : ℂ :=
  ∑' γ : unitaryGroupOf V.gram, V.kernelTerm k φ (Z.indicator 1) g γ x

/-- Unfolding lemma for {name}`TauCeti.FramedHermitianSpace.partialKernel`. -/
theorem partialKernel_def (k : infiniteAdelicUnitaryGroup E s → ℂ)
    (φ : finiteAdelicUnitaryGroup E ι → ℂ) (Z : Set (unitaryGroupOf V.gram))
    (g x : adelicUnitaryGroup E s) :
    V.partialKernel k φ Z g x =
      ∑' γ : unitaryGroupOf V.gram, V.kernelTerm k φ (Z.indicator 1) g γ x :=
  (rfl)

/-- The partial kernel summed over {lean}`Z` is left invariant in {lean}`g` under every rational
point {lean}`ν` whose left multiplication preserves {lean}`Z`. -/
theorem partialKernel_rationalEmbedding_mul (k : infiniteAdelicUnitaryGroup E s → ℂ)
    (φ : finiteAdelicUnitaryGroup E ι → ℂ) {Z : Set (unitaryGroupOf V.gram)}
    {ν : unitaryGroupOf V.gram} (hν : ∀ γ : unitaryGroupOf V.gram, ν * γ ∈ Z ↔ γ ∈ Z)
    (g x : adelicUnitaryGroup E s) :
    V.partialKernel k φ Z (V.rationalEmbedding ν * g) x = V.partialKernel k φ Z g x := by
  classical
  have hpt (γ : unitaryGroupOf V.gram) :
      (V.rationalEmbedding ν * g)⁻¹ * V.rationalEmbedding (ν * γ) * x =
        g⁻¹ * V.rationalEmbedding γ * x := by
    simp [mul_assoc]
  calc V.partialKernel k φ Z (V.rationalEmbedding ν * g) x
      = ∑' γ : unitaryGroupOf V.gram,
          V.kernelTerm k φ (Z.indicator 1) (V.rationalEmbedding ν * g) (ν * γ) x :=
        ((Equiv.mulLeft ν).tsum_eq _).symm
    _ = V.partialKernel k φ Z g x :=
        tsum_congr fun γ ↦ by simp only [kernelTerm, hpt, Set.indicator, hν, Pi.one_apply]

/-- If {lean}`φ` is left invariant under $`u^{-1}`, then the partial kernel is right invariant in
{lean}`g` under {lean}`adelicUnitaryGroup.ofFinite E s u`. -/
theorem partialKernel_mul_ofFinite (k : infiniteAdelicUnitaryGroup E s → ℂ)
    {φ : finiteAdelicUnitaryGroup E ι → ℂ} {u : finiteAdelicUnitaryGroup E ι}
    (hu : ∀ y : finiteAdelicUnitaryGroup E ι, φ (u⁻¹ * y) = φ y)
    (Z : Set (unitaryGroupOf V.gram)) (g x : adelicUnitaryGroup E s) :
    V.partialKernel k φ Z (g * adelicUnitaryGroup.ofFinite E s u) x =
      V.partialKernel k φ Z g x := by
  refine tsum_congr fun γ ↦ ?_
  have hpt : (g * adelicUnitaryGroup.ofFinite E s u)⁻¹ * V.rationalEmbedding γ * x =
      adelicUnitaryGroup.ofFinite E s u⁻¹ * (g⁻¹ * V.rationalEmbedding γ * x) := by
    simp [mul_assoc]
  simp only [kernelTerm, hpt, map_mul, adelicUnitaryGroup.infinitePart_ofFinite, one_mul,
    adelicUnitaryGroup.finitePart_ofFinite, hu]

private theorem mul_kernelTerm_mul_ofInfinite (k : infiniteAdelicUnitaryGroup E s → ℂ)
    (φ : finiteAdelicUnitaryGroup E ι → ℂ) (a : unitaryGroupOf V.gram → ℂ)
    (g : adelicUnitaryGroup E s) (γ : unitaryGroupOf V.gram) (x : adelicUnitaryGroup E s)
    (h : infiniteAdelicUnitaryGroup E s) :
    k h * V.kernelTerm k φ a (g * adelicUnitaryGroup.ofInfinite E s h) γ x =
      a γ * φ (adelicUnitaryGroup.finitePart E s (g⁻¹ * V.rationalEmbedding γ * x)) *
        (k h * k (h⁻¹ * adelicUnitaryGroup.infinitePart E s
          (g⁻¹ * V.rationalEmbedding γ * x))) := by
  set y := g⁻¹ * V.rationalEmbedding γ * x
  have hpt : (g * adelicUnitaryGroup.ofInfinite E s h)⁻¹ * V.rationalEmbedding γ * x =
      adelicUnitaryGroup.ofInfinite E s h⁻¹ * y := by simp [y, mul_assoc]
  dsimp only [kernelTerm]
  rw [hpt, (adelicUnitaryGroup.infinitePart E s).map_mul,
    (adelicUnitaryGroup.finitePart E s).map_mul, adelicUnitaryGroup.infinitePart_ofInfinite,
    adelicUnitaryGroup.finitePart_ofInfinite, one_mul]
  ring

section Convolution

variable [MeasurableSpace (infiniteAdelicUnitaryGroup E s)]

/-- If {lean}`k` is idempotent under convolution with respect to {lean}`μ`, then each weighted
kernel term is fixed by right convolution with {lean}`k` in the first variable. -/
theorem integral_mul_kernelTerm {μ : Measure (infiniteAdelicUnitaryGroup E s)}
    {k : infiniteAdelicUnitaryGroup E s → ℂ}
    (hk : ∀ y : infiniteAdelicUnitaryGroup E s, ∫ h, k h * k (h⁻¹ * y) ∂μ = k y)
    (φ : finiteAdelicUnitaryGroup E ι → ℂ) (a : unitaryGroupOf V.gram → ℂ)
    (g : adelicUnitaryGroup E s) (γ : unitaryGroupOf V.gram) (x : adelicUnitaryGroup E s) :
    ∫ h, k h * V.kernelTerm k φ a (g * adelicUnitaryGroup.ofInfinite E s h) γ x ∂μ =
      V.kernelTerm k φ a g γ x := by
  simp_rw [V.mul_kernelTerm_mul_ofInfinite, integral_const_mul, hk, kernelTerm]
  ring

/-- If {lean}`k` is measurable, has finite integral for {lean}`μ`, and is idempotent under
convolution, and the {name (full := ENorm.eNorm)}`eNorm`-sum of the terms in
{lean}`fun h => V.partialKernel k φ Z (g * adelicUnitaryGroup.ofInfinite E s h) x` is bounded
uniformly in $`h` by some $`C \ne \top`, then {lean}`(V.partialKernel k φ Z · x)` is fixed at
{lean}`g` by right convolution with {lean}`k`. -/
theorem integral_mul_partialKernel [MeasurableMul (infiniteAdelicUnitaryGroup E s)]
    [MeasurableInv (infiniteAdelicUnitaryGroup E s)]
    {μ : Measure (infiniteAdelicUnitaryGroup E s)} {k : infiniteAdelicUnitaryGroup E s → ℂ}
    (hk_meas : Measurable k) (hk_int : HasFiniteIntegral k μ)
    (hk_conv : ∀ y : infiniteAdelicUnitaryGroup E s, ∫ h, k h * k (h⁻¹ * y) ∂μ = k y)
    (φ : finiteAdelicUnitaryGroup E ι → ℂ) {Z : Set (unitaryGroupOf V.gram)}
    {g x : adelicUnitaryGroup E s} {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hbound : ∀ h : infiniteAdelicUnitaryGroup E s,
      ∑' γ : unitaryGroupOf V.gram,
        ‖V.kernelTerm k φ (Z.indicator 1) (g * adelicUnitaryGroup.ofInfinite E s h) γ x‖ₑ ≤ C) :
    ∫ h, k h * V.partialKernel k φ Z (g * adelicUnitaryGroup.ofInfinite E s h) x ∂μ =
      V.partialKernel k φ Z g x := by
  let term (γ : unitaryGroupOf V.gram) (h : infiniteAdelicUnitaryGroup E s) : ℂ :=
    k h * V.kernelTerm k φ (Z.indicator 1) (g * adelicUnitaryGroup.ofInfinite E s h) γ x
  have hmeas (γ : unitaryGroupOf V.gram) : Measurable (term γ) := by
    simp_rw [term, V.mul_kernelTerm_mul_ofInfinite]
    exact measurable_const.mul (hk_meas.mul (hk_meas.comp (measurable_inv.mul_const _)))
  have hsum_ne_top : ∑' γ : unitaryGroupOf V.gram, ∫⁻ h, ‖term γ h‖ₑ ∂μ ≠ ⊤ := by
    rw [← lintegral_tsum fun γ ↦ (hmeas γ).eNorm.aemeasurable]
    refine ne_of_lt <| lt_of_le_of_lt ?_ (ENNReal.mul_lt_top hk_int hC.lt_top)
    calc ∫⁻ h, ∑' γ, ‖term γ h‖ₑ ∂μ
        ≤ ∫⁻ h, ‖k h‖ₑ * C ∂μ := by
          simp only [term, eNorm_mul, ENNReal.tsum_mul_left]
          exact lintegral_mono fun h ↦ mul_le_mul_right (hbound h) _
      _ = (∫⁻ h, ‖k h‖ₑ ∂μ) * C := lintegral_mul_const' _ _ hC
  simp only [partialKernel, ← tsum_mul_left]
  rw [integral_tsum (fun γ ↦ (hmeas γ).aestronglyMeasurable) hsum_ne_top]
  exact tsum_congr fun γ ↦ V.integral_mul_kernelTerm hk_conv φ (Z.indicator 1) g γ x

end Convolution

end TauCeti.FramedHermitianSpace
