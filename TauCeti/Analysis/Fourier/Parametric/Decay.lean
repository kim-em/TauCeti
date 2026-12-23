/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import scripts.DocRoles

set_option doc.verso true

/-!
# Parametric Fourier decay for smooth amplitudes with complex exponential phases

Let $`E` be a finite-dimensional real inner product space equipped with its canonical Haar measure
{name (full := MeasureTheory.MeasureSpace.volume)}`volume`, and let $`T` be a real normed space of
parameters. Given smooth functions $`c, q : T \times E \to \mathbb{C}` such that $`c (s, \cdot)`
vanishes outside a compact set $`K \subseteq E` for every $`s` in a compact parameter set
$`S \subseteq T`, and a compact set $`A \subseteq \mathbb{C}` of scaling parameters $`a`, we prove
that for every order $`M : \mathbb{N}` there exists a uniform constant $`C \ge 0` such that

$`(\|a\| \cdot (1 + \|b\|))^M \cdot \|\mathcal{F}(x \mapsto c(s, x) \cdot \exp(q(s, x) / a))(b)\| \le C \cdot D`

whenever $`s \in S`, $`a \in A`, and $`\|\exp (q (s, x) / a)\| \le D` for all $`x \in K`.

The proof proceeds by induction on $`M`, quantifying over all parameter spaces $`T` and compact
parameter sets $`S`. Each step integrates by parts once in the unit direction
$`v = \|b\|^{-1} \cdot b` via the Schwartz-space identity
$`\mathcal{F}(\partial_v F)(b) = 2\pi i \langle b, v\rangle \mathcal{F}(F)(b)`, absorbing one factor
of $`\|a\| \cdot (1 + \|b\|)` into a new smooth amplitude $`c'` depending on the tuple
$`(s, v, a) \in S \times \operatorname{closedBall}(0, 1) \times A`.

## Main results

* {forward}`TauCeti.exists_pow_mul_norm_fourier_exp_div_le`: uniform-in-parameters Fourier decay of
  $`c(s, \cdot) \cdot \exp(q(s, \cdot) / a)` of arbitrary order $`M`.

## Provenance

Adapted from the source's main uniform Fourier decay theorem (and its helper lemmas the source's
auxiliary lemma bounding $`1 + \|b\|` and the source's lemma computing the derivative of
$`c \cdot \exp(q / a)`) in [src/Lib/General/Analysis/FourierTransforms.lean][FourierTransforms] of
[grh-lean](https://github.com/lsernau/grh-lean) (commit [72fead1][grhlean-72fead1], Apache 2.0,
Copyright 2026 Anthropic, PBC), generalized from {forward_lean}`EuclideanSpace ℂ n` and unit balls
in a {name}`ProperSpace` $`T` to an arbitrary finite-dimensional real inner product space $`E`,
arbitrary compact parameter sets $`S \subseteq T` and $`A \subseteq \mathbb{C}`, and without the
$`a \ne 0` hypothesis.

[FourierTransforms]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/General/Analysis/FourierTransforms.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

noncomputable section

open Complex Real SchwartzMap FourierTransform ContDiff MeasureTheory LineDeriv Set

universe u v

namespace TauCeti

section ParametricDecay

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Amplitude obtained by one integration-by-parts step with direction and scale parameters. -/
private def ibpAmplitude {T : Type*} (c q : T × E → ℂ) : (T × E × ℂ) × E → ℂ :=
  fun ((s, v, a), x) ↦
    a * (I * c (s, x) + fderiv ℝ (fun y ↦ c (s, y)) x v) +
      c (s, x) * fderiv ℝ (fun y ↦ q (s, y)) x v

/-- Single integration-by-parts step: multiplying the Fourier transform of
$`c(s, \cdot) \cdot \exp(q(s, \cdot) / a)` by $`\|a\| \cdot (1 + \|b\|)` is bounded by the Fourier
transform of {lean}`fun x ↦ ibpAmplitude c q ((s, ‖b‖⁻¹ • b, a), x) * exp (q (s, x) / a)`. -/
private theorem norm_mul_one_add_norm_mul_fourier_le {T : Type*} [NormedAddCommGroup T]
    [NormedSpace ℝ T] {K : Set E} (hK : IsCompact K) {c q : T × E → ℂ} (hc : ContDiff ℝ ∞ c)
    (hq : ContDiff ℝ ∞ q) {s : T} (h_zero : ∀ x ∉ K, c (s, x) = 0) {a : ℂ} (b : E) :
    (‖a‖ * (1 + ‖b‖)) * ‖𝓕 (fun x : E ↦ c (s, x) * Complex.exp (q (s, x) / a)) b‖ ≤
      ‖𝓕 (fun x : E ↦ ibpAmplitude c q ((s, ‖b‖⁻¹ • b, a), x) *
        Complex.exp (q (s, x) / a)) b‖ := by
  by_cases ha : a = 0
  · simp [ha]
  let v : E := ‖b‖⁻¹ • b
  let F : 𝓢(E, ℂ) := HasCompactSupport.toSchwartzMap
    (f := fun x ↦ c (s, x) * Complex.exp (q (s, x) / a))
    (.intro hK fun x hx ↦ by simp [h_zero x hx]) (by fun_prop)
  have hF : (⇑F : E → ℂ) = fun x ↦ c (s, x) * Complex.exp (q (s, x) / a) := by ext x; simp [F]
  have h_parts (x : E) :
      ibpAmplitude c q ((s, v, a), x) * Complex.exp (q (s, x) / a) = (a • (I • F + ∂_{v} F)) x := by
    have hc_diff : DifferentiableAt ℝ (fun y ↦ c (s, y)) x :=
      (hc.differentiable (by simp)).differentiableAt.comp x (by fun_prop)
    have hq_diff : DifferentiableAt ℝ (fun y ↦ q (s, y)) x :=
      (hq.differentiable (by simp)).differentiableAt.comp x (by fun_prop)
    have h_leibniz : ∂_{v} F x =
        fderiv ℝ (fun y ↦ c (s, y)) x v * Complex.exp (q (s, x) / a) +
          c (s, x) * (Complex.exp (q (s, x) / a) * (fderiv ℝ (fun y ↦ q (s, y)) x v / a)) := by
      have h_eq : (fun y : E ↦ c (s, y) * Complex.exp (q (s, y) / a)) =
          fun y : E ↦ c (s, y) * Complex.exp (q (s, y) * a⁻¹) := by simp [div_eq_mul_inv]
      rw [lineDerivOp_apply_eq_fderiv, hF, h_eq,
        (hc_diff.hasFDerivAt.fun_mul (hq_diff.hasFDerivAt.mul_const a⁻¹).cexp).fderiv]
      simp [div_eq_mul_inv]
      ring
    simp only [smul_apply, add_apply, smul_eq_mul, h_leibniz, congrFun hF x, ibpAmplitude]
    field_simp [ha]; ring
  have h_fourier :
      𝓕 (a • (I • F + ∂_{v} F)) b = a * (I + 2 * π * I * inner ℝ b v) * 𝓕 F b := by
    simp (disch := fun_prop) [fourier_lineDerivOp_eq, add_mul, mul_add, mul_assoc]
  have h_factor : 1 + ‖b‖ ≤ ‖(I + 2 * π * I * inner ℝ b v : ℂ)‖ := by
    have h_inner : inner ℝ b v = ‖b‖ := by simp [v, inner_smul_right, field, sq]
    calc 1 + ‖b‖ ≤ 1 + 2 * π * ‖b‖ := by nlinarith [norm_nonneg b, two_le_pi]
      _ = (I + 2 * π * I * inner ℝ b v : ℂ).im := by simp [h_inner]
      _ ≤ _ := im_le_norm _
  calc (‖a‖ * (1 + ‖b‖)) * ‖𝓕 (fun x : E ↦ c (s, x) * Complex.exp (q (s, x) / a)) b‖
    _ = (‖a‖ * (1 + ‖b‖)) * ‖𝓕 F b‖ := by rw [fourier_coe, hF]
    _ ≤ ‖a * (I + 2 * π * I * inner ℝ b v) * 𝓕 F b‖ := by rw [norm_mul, norm_mul]; gcongr
    _ = ‖𝓕 (a • (I • F + ∂_{v} F)) b‖ := by rw [h_fourier]
    _ = ‖𝓕 (fun x : E ↦ ibpAmplitude c q ((s, v, a), x) * Complex.exp (q (s, x) / a)) b‖ := by
      rw [fourier_coe, ← funext h_parts]

/-- Universe-coupled induction core for {forward}`exists_pow_mul_norm_fourier_exp_div_le`, where the
parameter space {lean}`T` lives in {lean}`Type (max u v)` so $`T \times E \times \mathbb{C}` stays
in the same universe. -/
private theorem exists_pow_mul_norm_fourier_exp_div_le_aux {T : Type (max u v)}
    [NormedAddCommGroup T] [NormedSpace ℝ T]
    {S : Set T} (hS : IsCompact S) {A : Set ℂ} (hA : IsCompact A) {K : Set E} (hK : IsCompact K)
    (M : ℕ) {c q : T × E → ℂ} (hc : ContDiff ℝ ∞ c) (hq : ContDiff ℝ ∞ q)
    (h_zero : ∀ s ∈ S, ∀ x ∉ K, c (s, x) = 0) :
    ∃ C ≥ 0, ∀ (b : E), ∀ s ∈ S, ∀ a ∈ A, ∀ D : ℝ,
      (∀ x ∈ K, ‖Complex.exp (q (s, x) / a)‖ ≤ D) →
      (‖a‖ * (1 + ‖b‖)) ^ M *
        ‖𝓕 (fun x : E ↦ c (s, x) * Complex.exp (q (s, x) / a)) b‖ ≤ C * D := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · refine ⟨0, le_rfl, fun b s hs a _ D _ ↦ ?_⟩
    have h_integrand_zero : (fun x : E ↦ c (s, x) * Complex.exp (q (s, x) / a)) = 0 := by
      ext x
      simp [h_zero s hs x (notMem_empty x)]
    simp [h_integrand_zero, fourier_eq]
  induction M generalizing T with
  | zero =>
    obtain ⟨B, hB⟩ := (hS.prod hK).exists_bound_of_continuousOn hc.continuous.continuousOn
    refine ⟨max B 0 * volume.real K, by positivity, fun b s hs a _ D hD ↦ ?_⟩
    have h_bound (x : E) (hx : x ∈ K) :
        ‖𝐞 (-inner ℝ x b) • (c (s, x) * Complex.exp (q (s, x) / a))‖ ≤ max B 0 * D := by
      simpa using norm_mul_le_of_le ((hB (s, x) ⟨hs, hx⟩).trans (le_max_left B 0)) (hD x hx)
    rw [pow_zero, one_mul, fourier_eq,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K) fun x hx ↦ by
        simp [h_zero s hs x hx]]
    simpa [mul_right_comm] using norm_setIntegral_le_of_norm_le_const hK.measure_lt_top h_bound
  | succ M ih =>
    let S' : Set (T × E × ℂ) := S ×ˢ Metric.closedBall (0 : E) 1 ×ˢ A
    let c' := ibpAmplitude c q
    have h_supp : ∀ p ∈ S', ∀ x ∉ K, c' (p, x) = 0 := fun (s, v, a) hp x hx ↦ by
      have h_near : (fun y ↦ c (s, y)) =ᶠ[nhds x] fun _ ↦ 0 :=
        Filter.eventuallyEq_of_mem (hK.isClosed.compl_mem_nhds hx) (h_zero s hp.1)
      simp [c', ibpAmplitude, h_near.fderiv_eq, h_zero s hp.1 x hx]
    obtain ⟨C, hC_nonneg, hC⟩ := ih (hS.prod ((isCompact_closedBall 0 1).prod hA))
      (c := c') (q := fun ((s, _), x) ↦ q (s, x))
      (by unfold c' ibpAmplitude; fun_prop) (by fun_prop) h_supp
    refine ⟨C, hC_nonneg, fun b s hs a ha D hD ↦ ?_⟩
    by_cases ha_ne : a = 0
    · simp [ha_ne, mul_nonneg hC_nonneg ((norm_nonneg _).trans (hD x₀ hx₀))]
    have hv : ‖b‖⁻¹ • b ∈ Metric.closedBall (0 : E) 1 := by simp [norm_smul, inv_mul_le_one]
    calc (‖a‖ * (1 + ‖b‖)) ^ (M + 1) * ‖𝓕 (fun x ↦ c (s, x) * Complex.exp (q (s, x) / a)) b‖
      _ = (‖a‖ * (1 + ‖b‖)) ^ M *
          ((‖a‖ * (1 + ‖b‖)) * ‖𝓕 (fun x ↦ c (s, x) * Complex.exp (q (s, x) / a)) b‖) := by
        rw [pow_succ, mul_assoc]
      _ ≤ (‖a‖ * (1 + ‖b‖)) ^ M *
          ‖𝓕 (fun x ↦ c' ((s, ‖b‖⁻¹ • b, a), x) * Complex.exp (q (s, x) / a)) b‖ := by
        gcongr; exact norm_mul_one_add_norm_mul_fourier_le hK hc hq (h_zero s hs) b
      _ ≤ C * D := hC b (s, ‖b‖⁻¹ • b, a) ⟨hs, hv, ha⟩ a ha D hD

/-- *Uniform-in-parameters Fourier decay with complex exponential phase.* Let
$`c, q : T \times E \to \mathbb{C}` be smooth, with $`c (s, \cdot)` vanishing off a compact set
$`K \subseteq E` for all $`s` in a compact set $`S \subseteq T`. For any compact set
$`A \subseteq \mathbb{C}` and any decay order $`M : \mathbb{N}`, there exists $`C \ge 0` such that
for all $`b : E`, $`s \in S`, $`a \in A`, and every upper bound $`D` of
$`\|\exp (q (s, \cdot) / a)\|` on {lean}`K`,
$`(\|a\| \cdot (1 + \|b\|))^M \cdot \|\mathcal{F}(x \mapsto c(s, x) \cdot \exp(q(s, x) / a))(b)\| \le C \cdot D`.
-/
theorem exists_pow_mul_norm_fourier_exp_div_le {T : Type v} [NormedAddCommGroup T] [NormedSpace ℝ T]
    {S : Set T} (hS : IsCompact S) {A : Set ℂ} (hA : IsCompact A) {K : Set E} (hK : IsCompact K)
    (M : ℕ) {c q : T × E → ℂ} (hc : ContDiff ℝ ∞ c) (hq : ContDiff ℝ ∞ q)
    (h_zero : ∀ s ∈ S, ∀ x ∉ K, c (s, x) = 0) :
    ∃ C ≥ 0, ∀ (b : E), ∀ s ∈ S, ∀ a ∈ A, ∀ D : ℝ,
      (∀ x ∈ K, ‖Complex.exp (q (s, x) / a)‖ ≤ D) →
      (‖a‖ * (1 + ‖b‖)) ^ M *
        ‖𝓕 (fun x : E ↦ c (s, x) * Complex.exp (q (s, x) / a)) b‖ ≤ C * D := by
  have hproj : ContDiff ℝ ∞ (fun p : ULift.{u} T × E ↦ (p.1.down, p.2)) :=
    (((ContinuousLinearEquiv.ulift : ULift.{u} T ≃L[ℝ] T).toContinuousLinearMap).contDiff.comp
      contDiff_fst).prodMk contDiff_snd
  obtain ⟨C, hC_nonneg, hC⟩ := exists_pow_mul_norm_fourier_exp_div_le_aux (E := E)
    (T := ULift.{u} T) (hS.image continuous_uliftUp) hA hK M (hc.comp hproj) (hq.comp hproj)
    (by rintro _ ⟨s, hs, rfl⟩ x hx; exact h_zero s hs x hx)
  exact ⟨C, hC_nonneg, fun b s hs a ha D hD ↦ hC b ⟨s⟩ ⟨s, hs, rfl⟩ a ha D hD⟩

end ParametricDecay

end TauCeti
