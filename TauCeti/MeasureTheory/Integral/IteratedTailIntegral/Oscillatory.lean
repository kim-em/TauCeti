/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Asymptotics.Oscillatory
public import TauCeti.MeasureTheory.Integral.IteratedTailIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.SpecialFunctions.Integrals.Trigonometric.Oscillation
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.MeasureTheory.Integral.IteratedTailIntegral.Asymptotics
import scripts.DocRoles

set_option doc.verso true

/-!
# Repeated improper tail integrals of oscillatory functions

Integration by parts for power-damped oscillations $`t^{-\alpha} \cdot \cos (c \cdot t^p + \varphi)`
with $`c \ne 0`, $`1 \le p`, and $`0 < \alpha + p - 1` improves polynomial decay by $`p - 1` at each
step while preserving the oscillatory form {forward_lean}`TauCeti.HasOscillatoryDecay c p α₀ f`
(defined in {module}`TauCeti.Analysis.Asymptotics.Oscillatory`). This file proves that
{name}`TauCeti.iteratedTailIntegral` preserves
{forward_lean (ns := TauCeti.HasOscillatoryDecay)}`HasOscillatoryDecay` to all orders:

* Every {forward_lean (ns := TauCeti.HasOscillatoryDecay)}`iteratedTailIntegral f n` satisfies
  {forward_lean (ns := TauCeti.HasOscillatoryDecay)}`HasOscillatoryDecay c p (α₀ + n * (p - 1))`
  ({forward}`TauCeti.HasOscillatoryDecay.iteratedTailIntegral`), hence
  $`\operatorname{iteratedTailIntegral}(f, n)(t) = O\left(t^{-(\alpha_0 + n (p - 1))}\right)` as
  $`t \to \infty` via {name}`TauCeti.HasOscillatoryDecay.isBigO_rpow_neg`.
* For every $`n : \mathbb{N}` and $`x : \mathbb{R}`,
  $`R \mapsto \int_x^R \operatorname{iteratedTailIntegral}(f, n)(t)\, dt` converges to
  $`\operatorname{iteratedTailIntegral}(f, n + 1)(x)` as $`R \to \infty`
  ({forward}`TauCeti.HasOscillatoryDecay.tendsto_intervalIntegral_iteratedTailIntegral`). When
  {forward_lean (ns := TauCeti)}`MeasureTheory.LocallyIntegrableOn (iteratedTailIntegral f n) (Set.Ici x)`
  holds, this represents a genuine convergent improper integral; where local integrability of
  {forward_lean (ns := TauCeti.HasOscillatoryDecay)}`iteratedTailIntegral f n` on $`[x, \infty)`
  fails, truncated integrals vanish for large $`R` by Mathlib's
  {name}`intervalIntegral.integral_undef` convention (and positive-order iterates collapse to $`0`
  if $`f` is locally integrable on no ray $`[a, \infty)`).

## Main declarations

* {forward}`TauCeti.iteratedTailIntegral_one_rpow_mul_cos_add`: single-mode integration-by-parts
  tail recurrence for $`0 < p` and $`0 < \alpha + p - 1`.
* {forward}`TauCeti.HasOscillatoryDecay.iteratedTailIntegral_one` and
  {forward}`TauCeti.HasOscillatoryDecay.tendsto_intervalIntegral`: one-step oscillatory decay
  preservation and improper integral convergence under $`0 < p` and $`0 < \alpha_0 + p - 1`.
* {forward}`TauCeti.HasOscillatoryDecay.iteratedTailIntegral`: preservation of
  {forward_lean (ns := TauCeti.HasOscillatoryDecay)}`HasOscillatoryDecay` under
  {name}`TauCeti.iteratedTailIntegral` for all orders $`n` with exponent shift $`n \cdot (p - 1)`
  when $`1 \le p`.
* {forward}`TauCeti.HasOscillatoryDecay.tendsto_intervalIntegral_iteratedTailIntegral`: convergence
  of all repeated improper tail integrals when $`1 \le p`.

## References

* F. W. J. Olver, _Asymptotics and Special Functions_, Academic Press, 1974.
* NIST Digital Library of Mathematical Functions, §9.10(v).
-/

public section

namespace TauCeti

open Asymptotics Filter MeasureTheory Set
open scoped Topology Interval

/-- Improper oscillatory integration by parts on $`(x, \infty)` ($`0 < x`, $`0 < \alpha + p - 1`)
for a phase-shifted cosine mode $`t^{-\alpha} \cdot \cos (c \cdot t^p + \varphi)`. -/
private theorem tendsto_and_tail_rpow_mul_cos_add {c p α φ x : ℝ}
    (hc : c ≠ 0) (hp : 0 < p) (hα : 0 < α + p - 1) (hx : 0 < x) :
    (∃ L, Tendsto (fun R : ℝ ↦ ∫ t in x..R, t ^ (-α) * Real.cos (c * t ^ p + φ)) atTop (𝓝 L)) ∧
      iteratedTailIntegral (fun t ↦ t ^ (-α) * Real.cos (c * t ^ p + φ)) 1 x =
        -(c * p)⁻¹ * (x ^ (-(α + p - 1)) * Real.cos (c * x ^ p + (φ - Real.pi / 2))) +
          ((α + p - 1) / (c * p)) *
            iteratedTailIntegral
              (fun t ↦ t ^ (-(α + p)) * Real.cos (c * t ^ p + (φ - Real.pi / 2))) 1 x := by
  have hbnd : Tendsto (fun R : ℝ ↦ (c * p)⁻¹ * R ^ (-(α + p - 1)) * Real.sin (c * R ^ p + φ))
      atTop (𝓝 0) := by
    have hbig : (fun R : ℝ ↦ (c * p)⁻¹ * R ^ (-(α + p - 1)) * Real.sin (c * R ^ p + φ)) =O[atTop]
        fun R : ℝ ↦ R ^ (-(α + p - 1)) := by
      simpa only [mul_assoc] using ((HasOscillatoryDecay.rpow_mul_sin_add (c := c) (p := p)
        le_rfl φ).const_mul (c * p)⁻¹).isBigO_rpow_neg
    exact hbig.trans_tendsto (tendsto_rpow_neg_atTop hα)
  have hrem_int : IntegrableOn
      (fun t : ℝ ↦ t ^ (-(α + p)) * Real.cos (c * t ^ p + (φ - Real.pi / 2))) (Ioi x) := by
    refine Integrable.mono' (integrableOn_Ioi_rpow_of_lt (by linarith : -(α + p) < -1) hx)
      (((continuousOn_rpow_mul_comp_add Real.continuous_cos).mono
        (Ioi_subset_Ioi hx.le)).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg (hx.trans ht).le _), Real.norm_eq_abs]
    exact mul_le_of_le_one_right (Real.rpow_nonneg (hx.trans ht).le _) (Real.abs_cos_le_one _)
  have ht : Tendsto (fun R : ℝ ↦ ∫ t in x..R, t ^ (-α) * Real.cos (c * t ^ p + φ)) atTop
      (𝓝 (-(c * p)⁻¹ * (x ^ (-(α + p - 1)) * Real.cos (c * x ^ p + (φ - Real.pi / 2))) +
        ((α + p - 1) / (c * p)) *
          ∫ t in Ioi x, t ^ (-(α + p)) * Real.cos (c * t ^ p + (φ - Real.pi / 2)))) := by
    have hlim := (hbnd.sub_const ((c * p)⁻¹ * x ^ (-(α + p - 1)) * Real.sin (c * x ^ p + φ))).add
      ((intervalIntegral_tendsto_integral_Ioi x hrem_int tendsto_id).const_mul
        ((α + p - 1) / (c * p)))
    convert hlim.congr' ?_ using 2
    · rw [← add_sub_assoc, Real.cos_sub_pi_div_two]; ring
    · filter_upwards [eventually_ge_atTop x] with R hR
      rw [integral_rpow_mul_cos_add (α := -α) hc hp hx (hx.trans_le hR)]
      have h1 : -α - p + 1 = -(α + p - 1) := by ring
      have h2 : -α - p = -(α + p) := by ring
      rw [h1, h2]
      simp only [id_eq]
      ring
  refine ⟨⟨_, ht⟩, ?_⟩
  rw [iteratedTailIntegral_one_eq_of_tendsto ht, iteratedTailIntegral_one_eq_integral_Ioi hrem_int]

/-- *Single-mode oscillatory integration-by-parts recurrence.* For $`c \ne 0`, $`0 < p`,
$`0 < \alpha + p - 1`, and $`0 < x`, the first tail integral of
$`t \mapsto t^{-\alpha} \cdot \cos (c \cdot t^p + \varphi)` at {lean}`x` equals the leading boundary
term plus $`(\alpha + p - 1) / (c \cdot p)` times the tail integral of order $`-(\alpha + p)`. -/
theorem iteratedTailIntegral_one_rpow_mul_cos_add {c p α φ x : ℝ}
    (hc : c ≠ 0) (hp : 0 < p) (hα : 0 < α + p - 1) (hx : 0 < x) :
    iteratedTailIntegral (fun t ↦ t ^ (-α) * Real.cos (c * t ^ p + φ)) 1 x =
      -(c * p)⁻¹ * (x ^ (-(α + p - 1)) * Real.cos (c * x ^ p + (φ - Real.pi / 2))) +
        ((α + p - 1) / (c * p)) *
          iteratedTailIntegral
            (fun t ↦ t ^ (-(α + p)) * Real.cos (c * t ^ p + (φ - Real.pi / 2))) 1 x :=
  (tendsto_and_tail_rpow_mul_cos_add hc hp hα hx).2

/-- Inductive step in {lean}`m` for {forward}`TauCeti.hasOscillatoryDecay_tail_rpow_mul_cos_add`. -/
private theorem hasOscillatoryDecayAt_tail_rpow_mul_cos_add_aux {c p : ℝ}
    (hc : c ≠ 0) (hp : 0 < p) (m : ℕ) {γ B : ℝ} (φ : ℝ)
    (hγ : 0 < γ + p - 1) (hB : B ≤ γ + p - 1 + m * p) :
    HasOscillatoryDecayAt c p (γ + p - 1) B
      (iteratedTailIntegral (fun t ↦ t ^ (-γ) * Real.cos (c * t ^ p + φ)) 1) := by
  have htail : HasOscillatoryDecayAt c p (γ + p - 1) B
      (iteratedTailIntegral
        (fun t ↦ t ^ (-(γ + p)) * Real.cos (c * t ^ p + (φ - Real.pi / 2))) 1) := by
    cases m with
    | zero =>
      have hbig : (fun t : ℝ ↦ t ^ (-(γ + p)) * Real.cos (c * t ^ p + (φ - Real.pi / 2))) =O[atTop]
          fun t : ℝ ↦ t ^ (-(γ + p)) :=
        (HasOscillatoryDecay.rpow_mul_cos_add (c := c) (p := p) le_rfl
          (φ - Real.pi / 2)).isBigO_rpow_neg
      exact HasOscillatoryDecayAt.of_isBigO
        (integrableOn_Ioi_and_isBigO_iteratedTailIntegral_one_of_isBigO_rpow (B := B)
          (((continuousOn_rpow_mul_comp_add Real.continuous_cos (c := c) (p := p) (q := -(γ + p))
            (φ := φ - Real.pi / 2)).mono (Ici_subset_Ioi.mpr one_pos)).locallyIntegrableOn
            measurableSet_Ici) (by linarith) (by push_cast at hB; linarith) hbig).2
    | succ m =>
      exact (hasOscillatoryDecayAt_tail_rpow_mul_cos_add_aux hc hp m (γ := γ + p) (B := B)
        (φ - Real.pi / 2) (by linarith) (by push_cast at hB; linarith)).mono (by linarith)
  have hlead : HasOscillatoryDecayAt c p (γ + p - 1) B
      (fun x ↦ -(c * p)⁻¹ * (x ^ (-(γ + p - 1)) * Real.cos (c * x ^ p + (φ - Real.pi / 2)))) :=
    (((HasOscillatoryDecay.rpow_mul_cos_add (c := c) (p := p)
      (le_refl (γ + p - 1)) (φ - Real.pi / 2)).const_mul (-(c * p)⁻¹)).hasOscillatoryDecayAt B)
  refine (hlead.add (htail.const_mul ((γ + p - 1) / (c * p)))).congr_atTop ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  simpa only [Pi.add_apply] using iteratedTailIntegral_one_rpow_mul_cos_add hc hp hγ hx |>.symm

/-- Iterated oscillatory integration by parts shows that the tail integral of a single phase-shifted
cosine mode $`t^{-\alpha} \cdot \cos (c \cdot t^p + \varphi)` ($`0 < \alpha + p - 1`, $`0 < p`,
$`c \ne 0`) has {lean}`HasOscillatoryDecay c p (α + p - 1)`. -/
private theorem hasOscillatoryDecay_tail_rpow_mul_cos_add {c p α : ℝ} (φ : ℝ)
    (hc : c ≠ 0) (hp : 0 < p) (hα : 0 < α + p - 1) :
    HasOscillatoryDecay c p (α + p - 1)
      (iteratedTailIntegral (fun t ↦ t ^ (-α) * Real.cos (c * t ^ p + φ)) 1) :=
  HasOscillatoryDecay.of_forall fun B ↦ hasOscillatoryDecayAt_tail_rpow_mul_cos_add_aux hc hp
    ⌈(B - (α + p - 1)) / p⌉₊ φ hα (by
      have := (div_le_iff₀ hp).mp (Nat.le_ceil ((B - (α + p - 1)) / p)); linarith)

/-- Improper tail integral of a finite oscillatory sum on $`[x, \infty)` ($`0 < x`). -/
private theorem tendsto_oscillatorySum {c p x : ℝ} {k : ℕ} {α u v : Fin k → ℝ}
    (hc : c ≠ 0) (hp : 0 < p) (hα : ∀ i, 0 < α i + p - 1) (hx : 0 < x) :
    Tendsto (fun R : ℝ ↦ ∫ t in x..R,
        ∑ i, (u i * (t ^ (-α i) * Real.cos (c * t ^ p)) +
          v i * (t ^ (-α i) * Real.sin (c * t ^ p)))) atTop
      (𝓝 (∑ i, (u i * iteratedTailIntegral (fun t ↦ t ^ (-α i) * Real.cos (c * t ^ p)) 1 x +
        v i * iteratedTailIntegral (fun t ↦ t ^ (-α i) * Real.sin (c * t ^ p)) 1 x))) := by
  have hL (i : Fin k) (φ : ℝ) :
      Tendsto (fun R : ℝ ↦ ∫ t in x..R, t ^ (-α i) * Real.cos (c * t ^ p + φ))
        atTop (𝓝 (iteratedTailIntegral (fun t ↦ t ^ (-α i) * Real.cos (c * t ^ p + φ)) 1 x)) := by
    obtain ⟨_, h⟩ := (tendsto_and_tail_rpow_mul_cos_add (α := α i) (φ := φ) hc hp (hα i) hx).1
    rwa [iteratedTailIntegral_one_eq_of_tendsto h]
  refine (tendsto_finsetSum Finset.univ fun i _ ↦
    (Filter.Tendsto.const_mul (u i) (by simpa only [add_zero] using hL i 0)).add
      (Filter.Tendsto.const_mul (v i)
        (by simpa only [← sub_eq_add_neg, Real.cos_sub_pi_div_two] using
          hL i (-(Real.pi / 2))))).congr' ?_
  filter_upwards [eventually_ge_atTop x] with R hR
  have hsub : [[x, R]] ⊆ Ici x := ordConnected_Ici.uIcc_subset le_rfl hR
  have hint (i : Fin k) (a : ℝ) {trig : ℝ → ℝ} (htrig : Continuous trig) :
      IntervalIntegrable (fun t ↦ a * (t ^ (-α i) * trig (c * t ^ p))) volume x R :=
    (continuousOn_const.mul (by
      simpa only [add_zero] using
        (continuousOn_rpow_mul_comp_add htrig (c := c) (p := p) (q := -α i) (φ := 0)).mono
          (hsub.trans (Ici_subset_Ioi.mpr hx)))).intervalIntegrable
  symm
  rw [intervalIntegral.integral_finsetSum fun i _ ↦
    (hint i (u i) Real.continuous_cos).add (hint i (v i) Real.continuous_sin)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [intervalIntegral.integral_add (hint i (u i) Real.continuous_cos)
      (hint i (v i) Real.continuous_sin),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

/-- {name}`HasOscillatoryDecayAt` bound for the tail of a finite oscillatory decomposition plus a
fast remainder. -/
private theorem hasOscillatoryDecayAt_sum_tail_add {c p α₀ B : ℝ} {k : ℕ} {α u v : Fin k → ℝ}
    {r : ℝ → ℝ} (hc : c ≠ 0) (hp : 0 < p) (hαi : ∀ i, α₀ ≤ α i) (hα_pos : ∀ i, 0 < α i + p - 1)
    (hr_tail : iteratedTailIntegral r 1 =O[atTop] fun x ↦ x ^ (-B)) :
    HasOscillatoryDecayAt c p (α₀ + p - 1) B
      (fun x ↦ (∑ i,
        (u i * iteratedTailIntegral (fun t ↦ t ^ (-α i) * Real.cos (c * t ^ p)) 1 x +
          v i * iteratedTailIntegral (fun t ↦ t ^ (-α i) * Real.sin (c * t ^ p)) 1 x)) +
        iteratedTailIntegral r 1 x) := by
  refine (HasOscillatoryDecayAt.sum fun i _ ↦ ?_).add (HasOscillatoryDecayAt.of_isBigO hr_tail)
  have hdc : HasOscillatoryDecay c p (α i + p - 1)
      (iteratedTailIntegral (fun t ↦ t ^ (-α i) * Real.cos (c * t ^ p)) 1) := by
    simpa only [add_zero] using
      hasOscillatoryDecay_tail_rpow_mul_cos_add (α := α i) 0 hc hp (hα_pos i)
  have hds : HasOscillatoryDecay c p (α i + p - 1)
      (iteratedTailIntegral (fun t ↦ t ^ (-α i) * Real.sin (c * t ^ p)) 1) := by
    simpa only [← sub_eq_add_neg, Real.cos_sub_pi_div_two] using
      hasOscillatoryDecay_tail_rpow_mul_cos_add (α := α i) (-(Real.pi / 2)) hc hp (hα_pos i)
  exact (((hdc.hasOscillatoryDecayAt B).mono (by linarith [hαi i])).const_mul (u i)).add
    (((hds.hasOscillatoryDecayAt B).mono (by linarith [hαi i])).const_mul (v i))

/-- Single-step convergence and {name}`HasOscillatoryDecay` preservation for a locally integrable
function on $`[a, \infty)`. -/
private theorem tendsto_and_hasOscillatoryDecay_step {c p α₀ a : ℝ} {f : ℝ → ℝ}
    (hc : c ≠ 0) (hp : 0 < p) (hα : 0 < α₀ + p - 1)
    (hf : HasOscillatoryDecay c p α₀ f) (hloc : LocallyIntegrableOn f (Ici a)) :
    (∃ L, Tendsto (fun R : ℝ ↦ ∫ t in a..R, f t) atTop (𝓝 L)) ∧
      HasOscillatoryDecay c p (α₀ + p - 1) (iteratedTailIntegral f 1) := by
  have hB (B : ℝ) : (∃ L, Tendsto (fun R : ℝ ↦ ∫ t in a..R, f t) atTop (𝓝 L)) ∧
      HasOscillatoryDecayAt c p (α₀ + p - 1) B (iteratedTailIntegral f 1) := by
    obtain ⟨k, α, u, v, r, hαi, hr, heq⟩ :=
      hasOscillatoryDecayAt_iff.mp (hf.hasOscillatoryDecayAt (max B 1 + 2))
    obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp heq
    let x₀ : ℝ := max (max a 1) R₀
    have hx₀_pos : 0 < x₀ :=
      lt_of_lt_of_le zero_lt_one ((le_max_right a 1).trans (le_max_left _ _))
    have ha_x₀ : a ≤ x₀ := (le_max_left a 1).trans (le_max_left _ _)
    have hα_pos : ∀ i, 0 < α i + p - 1 := fun i ↦ by linarith [hαi i]
    have hr_loc : LocallyIntegrableOn r (Ici x₀) := by
      refine ((hloc.mono_set (Ici_subset_Ici.mpr ha_x₀)).sub (ContinuousOn.locallyIntegrableOn
        ((continuousOn_oscillatorySum c p α u v).mono (Ici_subset_Ioi.mpr hx₀_pos))
        measurableSet_Ici)).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ici] with t (ht : x₀ ≤ t)
      simp [hR₀ t ((le_max_right _ _).trans ht)]
    obtain ⟨hr_int, hr_tail⟩ := integrableOn_Ioi_and_isBigO_iteratedTailIntegral_one_of_isBigO_rpow
      (B := B) hr_loc (by linarith [le_max_right B 1]) (by linarith [le_max_left B 1]) hr
    have hfx_of_ge {x : ℝ} (hx : x₀ ≤ x) :
        Tendsto (fun R : ℝ ↦ ∫ t in x..R, f t) atTop
          (𝓝 ((∑ i, (u i * iteratedTailIntegral (fun t ↦ t ^ (-α i) * Real.cos (c * t ^ p)) 1 x +
            v i * iteratedTailIntegral (fun t ↦ t ^ (-α i) * Real.sin (c * t ^ p)) 1 x)) +
            ∫ t in Ioi x, r t)) := by
      refine ((tendsto_oscillatorySum hc hp hα_pos (hx₀_pos.trans_le hx) (u := u) (v := v)).add
        (intervalIntegral_tendsto_integral_Ioi x (hr_int.mono_set (Ioi_subset_Ioi hx))
          tendsto_id)).congr' ?_
      filter_upwards [eventually_ge_atTop x] with R hR
      have hsub : [[x, R]] ⊆ Ici x := ordConnected_Ici.uIcc_subset le_rfl hR
      rw [id, ← intervalIntegral.integral_add
        (((continuousOn_oscillatorySum c p α u v).mono
          (hsub.trans (Ici_subset_Ioi.mpr (hx₀_pos.trans_le hx)))).intervalIntegrable)
        (hr_loc.intervalIntegrable (hsub.trans (Ici_subset_Ici.mpr hx)))]
      exact intervalIntegral.integral_congr fun t ht ↦
        (hR₀ t ((le_max_right _ _).trans (hx.trans (hsub ht)))).symm
    refine ⟨⟨_, hloc.tendsto_intervalIntegral_sub ha_x₀ le_rfl (hfx_of_ge le_rfl)⟩,
      (hasOscillatoryDecayAt_sum_tail_add (u := u) (v := v) hc hp hαi hα_pos hr_tail).congr_atTop
        ?_⟩
    filter_upwards [eventually_ge_atTop x₀] with x hx
    simp only [iteratedTailIntegral_one_eq_integral_Ioi (hr_int.mono_set (Ioi_subset_Ioi hx)),
      iteratedTailIntegral_one_eq_of_tendsto (hfx_of_ge hx)]
  exact ⟨(hB 0).1, HasOscillatoryDecay.of_forall fun B ↦ (hB B).2⟩

/-- Single-step convergence (for every basepoint $`x : \mathbb{R}`, genuinely when
{forward_lean (ns := TauCeti)}`MeasureTheory.LocallyIntegrableOn f (Set.Ici x)` holds and vacuously
to $`0` by {name}`intervalIntegral.integral_undef` otherwise) and {name}`HasOscillatoryDecay`
preservation ($`0 < p`, $`0 < \alpha_0 + p - 1`). -/
private theorem tendsto_and_hasOscillatoryDecay_one {c p α₀ : ℝ} {f : ℝ → ℝ}
    (hc : c ≠ 0) (hp : 0 < p) (hα : 0 < α₀ + p - 1) (hf : HasOscillatoryDecay c p α₀ f) :
    (∀ x : ℝ, Tendsto (fun R : ℝ ↦ ∫ t in x..R, f t) atTop
      (𝓝 (iteratedTailIntegral f 1 x))) ∧
      HasOscillatoryDecay c p (α₀ + p - 1) (iteratedTailIntegral f 1) := by
  have hx_tend (x : ℝ) :
      Tendsto (fun R : ℝ ↦ ∫ t in x..R, f t) atTop (𝓝 (iteratedTailIntegral f 1 x)) := by
    by_cases hx : LocallyIntegrableOn f (Ici x)
    · obtain ⟨_, hL⟩ := (tendsto_and_hasOscillatoryDecay_step hc hp hα hf hx).1
      rwa [iteratedTailIntegral_one_eq_of_tendsto hL]
    · rw [iteratedTailIntegral_succ_of_not_locallyIntegrableOn_Ici (n := 0)
        (by simpa only [iteratedTailIntegral_zero] using hx)]
      exact tendsto_intervalIntegral_zero_of_not_locallyIntegrableOn_Ici hx
  refine ⟨hx_tend, ?_⟩
  by_cases hex : ∃ a : ℝ, LocallyIntegrableOn f (Ici a)
  · exact (tendsto_and_hasOscillatoryDecay_step hc hp hα hf hex.choose_spec).2
  · push Not at hex
    have hzero : iteratedTailIntegral f 1 = 0 := by
      ext x
      exact iteratedTailIntegral_succ_of_not_locallyIntegrableOn_Ici (n := 0)
        (by simpa only [iteratedTailIntegral_zero] using hex x)
    rw [hzero]
    exact HasOscillatoryDecay.zero c p (α₀ + p - 1)

namespace HasOscillatoryDecay

/-- *One-step oscillatory decay preservation under {forward}`iteratedTailIntegral`.* If {lean}`f`
satisfies {lean}`HasOscillatoryDecay c p α₀ f` with $`c \ne 0`, $`0 < p`, and
$`0 < \alpha_0 + p - 1`, then $`\operatorname{iteratedTailIntegral}(f, 1)` satisfies
{lean}`HasOscillatoryDecay c p (α₀ + p - 1)` (and hence
$`\operatorname{iteratedTailIntegral}(f, 1)(t) = O\left(t^{-(\alpha_0 + p - 1)}\right)` as
$`t \to \infty` via {name}`HasOscillatoryDecay.isBigO_rpow_neg`). If {lean}`f` fails
{name (full := MeasureTheory.LocallyIntegrableOn)}`LocallyIntegrableOn` on every ray $`[a, \infty)`,
$`\operatorname{iteratedTailIntegral}(f, 1)` collapses to $`0` by
{name}`intervalIntegral.integral_undef`. -/
theorem iteratedTailIntegral_one {c p α₀ : ℝ} {f : ℝ → ℝ}
    (hc : c ≠ 0) (hp : 0 < p) (hα : 0 < α₀ + p - 1)
    (hf : HasOscillatoryDecay c p α₀ f) :
    HasOscillatoryDecay c p (α₀ + p - 1) (TauCeti.iteratedTailIntegral f 1) :=
  (tendsto_and_hasOscillatoryDecay_one hc hp hα hf).2

/-- *One-step convergence of improper tail integrals* of a function satisfying
{lean}`HasOscillatoryDecay c p α₀ f` ($`c \ne 0`, $`0 < p`, $`0 < \alpha_0 + p - 1`). For every
$`x : \mathbb{R}`, {lean}`fun R ↦ ∫ t in x..R, f t` tends to
$`\operatorname{iteratedTailIntegral}(f, 1)(x)` as $`R \to \infty`. This represents a genuine
convergent improper integral whenever
{forward_lean (ns := TauCeti)}`MeasureTheory.LocallyIntegrableOn f (Set.Ici x)` holds; where local
integrability on $`[x, \infty)` fails, truncated integrals vanish for large $`R` by Mathlib's
{name}`intervalIntegral.integral_undef` convention and the limit holds vacuously with value $`0`. -/
theorem tendsto_intervalIntegral {c p α₀ : ℝ} {f : ℝ → ℝ}
    (hc : c ≠ 0) (hp : 0 < p) (hα : 0 < α₀ + p - 1)
    (hf : HasOscillatoryDecay c p α₀ f) (x : ℝ) :
    Tendsto (fun R : ℝ ↦ ∫ t in x..R, f t) atTop
      (𝓝 (TauCeti.iteratedTailIntegral f 1 x)) :=
  (tendsto_and_hasOscillatoryDecay_one hc hp hα hf).1 x

/-- Positivity of the shifted damping exponent after $`n + 1` tail integrals when $`1 \le p` and
$`0 < \alpha_0 + p - 1`. -/
private theorem add_nat_mul_sub_one_pos {p α₀ : ℝ} (hp : 1 ≤ p) (hα : 0 < α₀ + p - 1) (n : ℕ) :
    0 < (α₀ + n * (p - 1)) + p - 1 := by
  have : 0 ≤ (n : ℝ) * (p - 1) := mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr hp)
  linarith

/-- *Oscillatory decay preservation under {name}`iteratedTailIntegral`.* If {lean}`f` satisfies
{lean}`HasOscillatoryDecay c p α₀ f` with $`c \ne 0`, $`1 \le p`, and $`0 < \alpha_0 + p - 1`, then
for every $`n : \mathbb{N}`, {forward_lean}`iteratedTailIntegral f n` satisfies
{lean}`HasOscillatoryDecay c p (α₀ + n * (p - 1))` (and hence
$`\operatorname{iteratedTailIntegral}(f, n)(t) = O\left(t^{-(\alpha_0 + n (p - 1))}\right)` as
$`t \to \infty` via {name}`HasOscillatoryDecay.isBigO_rpow_neg`). If {lean}`f` fails
{name (full := MeasureTheory.LocallyIntegrableOn)}`LocallyIntegrableOn` on every ray $`[a, \infty)`,
positive-order iterates collapse to $`0` by {name}`intervalIntegral.integral_undef`. -/
theorem iteratedTailIntegral {c p α₀ : ℝ} {f : ℝ → ℝ}
    (hc : c ≠ 0) (hp : 1 ≤ p) (hα : 0 < α₀ + p - 1)
    (hf : HasOscillatoryDecay c p α₀ f) (n : ℕ) :
    HasOscillatoryDecay c p (α₀ + n * (p - 1)) (TauCeti.iteratedTailIntegral f n) := by
  induction n with
  | zero => simpa only [Nat.cast_zero, zero_mul, add_zero, iteratedTailIntegral_zero] using hf
  | succ n ih =>
    have hstep := ih.iteratedTailIntegral_one hc (zero_lt_one.trans_le hp)
      (add_nat_mul_sub_one_pos hp hα n)
    have hshift : (α₀ + n * (p - 1)) + p - 1 = α₀ + ↑(n + 1) * (p - 1) := by push_cast; ring
    rwa [← iteratedTailIntegral_succ, hshift] at hstep

/-- *Convergence of repeated improper tail integrals* of a function satisfying
{lean}`HasOscillatoryDecay c p α₀ f` ($`c \ne 0`, $`1 \le p`, $`0 < \alpha_0 + p - 1`). For every
$`n : \mathbb{N}` and $`x : \mathbb{R}`,
$`R \mapsto \int_x^R \operatorname{iteratedTailIntegral}(f, n)(t)\, dt` tends to
$`\operatorname{iteratedTailIntegral}(f, n + 1)(x)` as $`R \to \infty`. This represents a genuine
convergent improper integral whenever
{forward_lean (ns := TauCeti)}`MeasureTheory.LocallyIntegrableOn (iteratedTailIntegral f n) (Set.Ici x)`
holds; where local integrability of {forward_lean}`iteratedTailIntegral f n` on $`[x, \infty)`
fails, truncated integrals vanish for large $`R` by Mathlib's
{name}`intervalIntegral.integral_undef` convention and the limit holds vacuously with value $`0`. -/
theorem tendsto_intervalIntegral_iteratedTailIntegral {c p α₀ : ℝ} {f : ℝ → ℝ}
    (hc : c ≠ 0) (hp : 1 ≤ p) (hα : 0 < α₀ + p - 1)
    (hf : HasOscillatoryDecay c p α₀ f) (n : ℕ) (x : ℝ) :
    Tendsto (fun R : ℝ ↦ ∫ t in x..R, TauCeti.iteratedTailIntegral f n t) atTop
      (𝓝 (TauCeti.iteratedTailIntegral f (n + 1) x)) := by
  simpa only [← iteratedTailIntegral_succ] using
    (hf.iteratedTailIntegral hc hp hα n).tendsto_intervalIntegral hc (zero_lt_one.trans_le hp)
      (add_nat_mul_sub_one_pos hp hα n) x

end HasOscillatoryDecay

end TauCeti
