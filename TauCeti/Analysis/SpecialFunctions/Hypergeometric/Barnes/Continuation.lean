/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric
public import TauCeti.Analysis.SpecialFunctions.Hypergeometric.EulerIntegral.Basic
public import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Barnes.Analyticity
import Mathlib.Analysis.Analytic.Uniqueness
import TauCeti.Analysis.Complex.RealIdentity
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Order
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Gauss
import scripts.DocRoles

set_option doc.verso true

/-!
# Mellin–Barnes continuation of Euler's integral and the Gauss hypergeometric function

This module defines the normalized Mellin–Barnes analytic continuations on the cut plane
{forward_lean}`-z ∈ Complex.slitPlane`:
* $`\operatorname{mellinBarnesRegularizedGaussHGFun}(a, b, c, z) = (\Gamma(a) \Gamma(b))^{-1} \cdot \operatorname{mellinBarnesIntegral}(a, b, c, z)`,
  extending {name}`Complex.regularizedGaussHGFun` ($`\mathbf{F}(a, b; c; z)`) to all
  $`a, b \notin -\mathbb{N}`, arbitrary $`c : \mathbb{C}`, and
  {forward_lean}`-z ∈ Complex.slitPlane`;
* $`\operatorname{mellinBarnesOrdinaryHypergeometric}(a, b, c, z) = \frac{\Gamma(c)}{\Gamma(a) \Gamma(b)} \cdot \operatorname{mellinBarnesIntegral}(a, b, c, z)`,
  extending {name}`ordinaryHypergeometric` ($`{}_2F_1(a, b; c; z)`) to all
  $`a, b, c \notin -\mathbb{N}` and {forward_lean}`-z ∈ Complex.slitPlane`.

It proves joint four-variable holomorphy on their respective parameter domains and establishes the
overlap identities with Euler's normalized integral {name}`Complex.eulerIntegral` (for
$`0 < \operatorname{Re} b < \operatorname{Re} c`) and with the hypergeometric power series on
$`\|z\| < 1` (DLMF 15.6.6), including negative real parameters and integer differences
$`a - b \in \mathbb{Z}`.

For $`0 < \operatorname{Re} a` and $`0 < \operatorname{Re} b < \operatorname{Re} c`,
{name}`Complex.eulerIntegral_eq_mellinBarnes`
({module}`TauCeti.Analysis.SpecialFunctions.Hypergeometric.MellinBarnes`) together with
abscissa-independence ({name}`Complex.hypergeometricMellinBarnes_eq`) already identifies
{forward_lean (ns := Complex)}`eulerIntegral a b c z` with
$`(\Gamma(a) \Gamma(b))^{-1} \cdot \operatorname{hypergeometricMellinBarnes}(a, b, c, z, \sigma)` at
any admissible negative abscissa $`\sigma < 0` on {forward_lean}`-z ∈ Complex.slitPlane`. Combining
this with joint holomorphy of {forward_lean (ns := Complex)}`mellinBarnesIntegral`
({name}`Complex.analyticOnNhd_mellinBarnesIntegral`), {forward_lean (ns := Complex)}`eulerIntegral`
({name}`Complex.analyticOnNhd_eulerIntegral`), and
{forward_lean (ns := Complex)}`regularizedGaussHGFun` ({name}`AnalyticAt.regularizedGaussHGFun`),
together with {name}`Complex.regularizedGaussHGFun_eq_eulerIntegral` and identity continuation on
{lean}`{w : ℂ | ∀ k : ℕ, w ≠ -k}` from $`0 < \operatorname{Re} w`, extends the representation to
general parameters.

## Main results

* {forward}`Complex.mellinBarnesRegularizedGaussHGFun`,
  {forward}`Complex.mellinBarnesRegularizedGaussHGFun_def`,
  {forward}`Complex.mellinBarnesRegularizedGaussHGFun_neg_natCast_left`,
  {forward}`Complex.mellinBarnesRegularizedGaussHGFun_neg_natCast_right`,
  {forward}`Complex.mellinBarnesRegularizedGaussHGFun_symm`,
  {forward}`Complex.mellinBarnesRegularizedGaussHGFun_eq_hypergeometricMellinBarnes`,
  {forward}`Complex.analyticOnNhd_mellinBarnesRegularizedGaussHGFun`,
  {forward}`AnalyticAt.mellinBarnesRegularizedGaussHGFun`: normalized regularized Mellin–Barnes
  continuation, totalized values at excluded upper parameters, and joint cut-plane holomorphy for
  $`a, b \notin -\mathbb{N}`, arbitrary $`c : \mathbb{C}`, {forward_lean}`-z ∈ Complex.slitPlane`.
* {forward}`Complex.mellinBarnesOrdinaryHypergeometric`,
  {forward}`Complex.mellinBarnesOrdinaryHypergeometric_def`,
  {forward}`Complex.mellinBarnesOrdinaryHypergeometric_neg_natCast_left`,
  {forward}`Complex.mellinBarnesOrdinaryHypergeometric_neg_natCast_right`,
  {forward}`Complex.mellinBarnesOrdinaryHypergeometric_neg_natCast_lower`,
  {forward}`Complex.mellinBarnesOrdinaryHypergeometric_eq_Gamma_mul`,
  {forward}`Complex.mellinBarnesOrdinaryHypergeometric_symm`,
  {forward}`Complex.mellinBarnesOrdinaryHypergeometric_eq_hypergeometricMellinBarnes`,
  {forward}`Complex.analyticOnNhd_mellinBarnesOrdinaryHypergeometric`,
  {forward}`AnalyticAt.mellinBarnesOrdinaryHypergeometric`: ordinary Mellin–Barnes continuation,
  totalized values at excluded parameters, and joint cut-plane holomorphy for
  $`a, b, c \notin -\mathbb{N}`, {forward_lean}`-z ∈ Complex.slitPlane`.
* {forward}`Complex.eulerIntegral_eq_mellinBarnesRegularizedGaussHGFun`,
  {forward}`Complex.eulerIntegral_eq_hypergeometricMellinBarnes`: overlap with Euler's integral for
  $`0 < \operatorname{Re} b < \operatorname{Re} c`, $`a \notin -\mathbb{N}`, and
  {forward_lean}`-z ∈ Complex.slitPlane`.
* {forward}`Complex.regularizedGaussHGFun_eq_mellinBarnesRegularizedGaussHGFun`,
  {forward}`Complex.regularizedGaussHGFun_eq_hypergeometricMellinBarnes`,
  {forward}`Complex.eqOn_mellinBarnesRegularizedGaussHGFun_of_analyticOnNhd`: DLMF 15.6.6 overlap
  and cut-plane uniqueness for {forward_lean (ns := Complex)}`regularizedGaussHGFun` across
  $`a, b \notin -\mathbb{N}`, arbitrary $`c : \mathbb{C}`, and
  {forward_lean (ns := Complex)}`-z ∈ slitPlane`.
* {forward}`Complex.ordinaryHypergeometric_eq_mellinBarnesOrdinaryHypergeometric`,
  {forward}`Complex.ordinaryHypergeometric_eq_hypergeometricMellinBarnes`,
  {forward}`Complex.eqOn_mellinBarnesOrdinaryHypergeometric_of_analyticOnNhd`: DLMF 15.6.6 overlap
  and cut-plane uniqueness for {name}`ordinaryHypergeometric` ($`{}_2F_1`) across
  $`a, b, c \notin -\mathbb{N}` and {forward_lean (ns := Complex)}`-z ∈ slitPlane`.

## References

* NIST Digital Library of Mathematical Functions, §15.6(ii), equation 15.6.6.
* E. T. Whittaker and G. N. Watson, _A Course of Modern Analysis_, §14.5.
* F. W. J. Olver, _Asymptotics and Special Functions_, Chapter 5.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set
open scoped Real Topology

namespace Complex

private theorem eulerIntegral_eq_hypergeometricMellinBarnes_of_re_pos {a b c z : ℂ}
    (ha : 0 < a.re) (hb : 0 < b.re) (hbc : b.re < c.re) (hz : -z ∈ slitPlane) {σ : ℝ}
    (hσ : σ < 0) (haσ : ∀ n : ℕ, a.re + σ ≠ -n) (hbσ : ∀ n : ℕ, b.re + σ ≠ -n) :
    eulerIntegral a b c z = (Gamma a * Gamma b)⁻¹ * hypergeometricMellinBarnes a b c z σ := by
  -- A line between `-min (Re a, Re b)` and `0`, with no poles to its right.
  set σ' := max (-a.re) (-b.re) / 2
  have ha' : -a.re < σ' := by have := le_max_left (-a.re) (-b.re); simp only [σ']; linarith
  have hb' : -b.re < σ' := by have := le_max_right (-a.re) (-b.re); simp only [σ']; linarith
  have hσ' : σ' < 0 := by simp only [σ']; linarith [max_lt (neg_neg_of_pos ha) (neg_neg_of_pos hb)]
  have hpa : ∀ n : ℕ, a.re + σ' ≠ -n := fun n hn ↦ by linarith [n.cast_nonneg' (α := ℝ)]
  have hpb : ∀ n : ℕ, b.re + σ' ≠ -n := fun n hn ↦ by linarith [n.cast_nonneg' (α := ℝ)]
  rw [hypergeometricMellinBarnes_eq a b c hz hσ hσ' haσ hbσ hpa hpb,
    hypergeometricMellinBarnes_eq_integral a b c z ha'.le hb'.le,
    eulerIntegral_eq_mellinBarnes a hbc hz hσ' ha' hb']
  simp only [hypergeometricMellinBarnesIntegrand_def, mul_inv]
  ring

private theorem eulerIntegral_mul_Gamma_eq_mellinBarnesIntegral {a b c z : ℂ}
    (ha : ∀ k : ℕ, a ≠ -k) (hb : 0 < b.re) (hbc : b.re < c.re) (hz : -z ∈ slitPlane) :
    Gamma a * Gamma b * eulerIntegral a b c z = mellinBarnesIntegral a b c z := by
  have hb_ne := ne_neg_natCast_of_re_pos hb
  have hstep1 {a' : ℂ} (ha' : 0 < a'.re) :
      Gamma a' * Gamma b * eulerIntegral a' b c z = mellinBarnesIntegral a' b c z := by
    obtain ⟨σ, hσ, haσ, hbσ, hm⟩ :=
      exists_mellinBarnesIntegral_eq_hypergeometricMellinBarnes a' b c z
    rw [hm, eulerIntegral_eq_hypergeometricMellinBarnes_of_re_pos ha' hb hbc hz hσ haσ hbσ,
      mul_inv_cancel_left₀ (mul_ne_zero (Gamma_ne_zero_of_re_pos ha') (Gamma_ne_zero_of_re_pos hb))]
  refine AnalyticOnNhd.eqOn_forall_ne_neg_natCast_of_re_pos ?_ ?_ (fun hw => hstep1 hw) ha
  · exact fun w hw => ((analyticAt_Gamma hw).mul analyticAt_const).mul
      ((analyticOnNhd_eulerIntegral hb hbc (w, z)
        (by simpa [sub_eq_add_neg] using
          TauCeti.ofReal_add_mem_slitPlane hz zero_le_one)).comp_of_eq
        ((by fun_prop : Differentiable ℂ fun x : ℂ => (x, z)).analyticAt w) rfl)
  · exact fun w hw => analyticAt_id.mellinBarnesIntegral analyticAt_const analyticAt_const
      analyticAt_const hw hb_ne hz

/-! ### Section 1: Normalized cut-plane continuations and holomorphy -/

/-- *Mellin–Barnes analytic continuation of the regularized Gauss hypergeometric function
$`\mathbf{F}(a, b; c; z)`* to the cut plane {lean}`-z ∈ Complex.slitPlane`, defined as
$`(\Gamma(a) \Gamma(b))^{-1} \cdot \operatorname{mellinBarnesIntegral}(a, b, c, z)`. On the domain
$`a, b \notin -\mathbb{N}`, arbitrary $`c : \mathbb{C}`, {lean}`-z ∈ slitPlane`, this function is
jointly analytic in $`(a, b, c, z)`, agrees with {lean}`regularizedGaussHGFun a b c z` on
$`\|z\| < 1`, and agrees with {lean}`eulerIntegral a b c z` for
$`0 < \operatorname{Re} b < \operatorname{Re} c`. -/
def mellinBarnesRegularizedGaussHGFun (a b c z : ℂ) : ℂ :=
  (Gamma a * Gamma b)⁻¹ * mellinBarnesIntegral a b c z

/-- Defining formula for {name}`mellinBarnesRegularizedGaussHGFun`. -/
theorem mellinBarnesRegularizedGaussHGFun_def (a b c z : ℂ) :
    mellinBarnesRegularizedGaussHGFun a b c z =
      (Gamma a * Gamma b)⁻¹ * mellinBarnesIntegral a b c z := (rfl)

/-- Totalized value of {name}`mellinBarnesRegularizedGaussHGFun` when the first upper parameter is a
nonpositive integer $`-n` (so $`(\Gamma(-n))^{-1} = 0`). -/
@[simp]
theorem mellinBarnesRegularizedGaussHGFun_neg_natCast_left (n : ℕ) (b c z : ℂ) :
    mellinBarnesRegularizedGaussHGFun (-n) b c z = 0 := by
  simp [mellinBarnesRegularizedGaussHGFun_def, Gamma_neg_nat_eq_zero]

/-- Totalized value of {name}`mellinBarnesRegularizedGaussHGFun` when the first upper parameter is
$`0` (so $`(\Gamma(0))^{-1} = 0`). -/
@[simp]
theorem mellinBarnesRegularizedGaussHGFun_zero_left (b c z : ℂ) :
    mellinBarnesRegularizedGaussHGFun 0 b c z = 0 := by
  simp [mellinBarnesRegularizedGaussHGFun_def]

/-- Totalized value of {name}`mellinBarnesRegularizedGaussHGFun` when the second upper parameter is
a nonpositive integer $`-n` (so $`(\Gamma(-n))^{-1} = 0`). -/
@[simp]
theorem mellinBarnesRegularizedGaussHGFun_neg_natCast_right (a : ℂ) (n : ℕ) (c z : ℂ) :
    mellinBarnesRegularizedGaussHGFun a (-n) c z = 0 := by
  simp [mellinBarnesRegularizedGaussHGFun_def, Gamma_neg_nat_eq_zero]

/-- Totalized value of {name}`mellinBarnesRegularizedGaussHGFun` when the second upper parameter is
$`0` (so $`(\Gamma(0))^{-1} = 0`). -/
@[simp]
theorem mellinBarnesRegularizedGaussHGFun_zero_right (a c z : ℂ) :
    mellinBarnesRegularizedGaussHGFun a 0 c z = 0 := by
  simp [mellinBarnesRegularizedGaussHGFun_def]

/-- Symmetry of {name}`mellinBarnesRegularizedGaussHGFun` in the upper parameters {lean}`a` and
{lean}`b`. -/
theorem mellinBarnesRegularizedGaussHGFun_symm (a b c z : ℂ) :
    mellinBarnesRegularizedGaussHGFun a b c z = mellinBarnesRegularizedGaussHGFun b a c z := by
  simp only [mellinBarnesRegularizedGaussHGFun_def, mul_comm (Gamma a), mellinBarnesIntegral_symm]

/-- Separating-contour formula for {name}`mellinBarnesRegularizedGaussHGFun` at any admissible
negative abscissa $`\sigma < 0`. -/
theorem mellinBarnesRegularizedGaussHGFun_eq_hypergeometricMellinBarnes (a b c z : ℂ)
    {σ : ℝ} (hσ : σ < 0) (haσ : ∀ k : ℕ, a.re + σ ≠ -k) (hbσ : ∀ k : ℕ, b.re + σ ≠ -k)
    (hz : -z ∈ slitPlane) :
    mellinBarnesRegularizedGaussHGFun a b c z =
      (Gamma a * Gamma b)⁻¹ * hypergeometricMellinBarnes a b c z σ := by
  rw [mellinBarnesRegularizedGaussHGFun_def,
    mellinBarnesIntegral_eq_hypergeometricMellinBarnes c hσ haσ hbσ hz]

/-- *Joint four-variable holomorphy of {name}`mellinBarnesRegularizedGaussHGFun`* on the cut plane
{forward_lean}`-z ∈ slitPlane` for $`a, b \notin -\mathbb{N}` and arbitrary $`c : \mathbb{C}`,
including resonant integer differences $`a - b \in \mathbb{Z}`. -/
theorem analyticOnNhd_mellinBarnesRegularizedGaussHGFun :
    AnalyticOnNhd ℂ
      (fun p : ℂ × ℂ × ℂ × ℂ => mellinBarnesRegularizedGaussHGFun p.1 p.2.1 p.2.2.1 p.2.2.2)
      {p | (∀ k : ℕ, p.1 ≠ -k) ∧ (∀ k : ℕ, p.2.1 ≠ -k) ∧ -p.2.2.2 ∈ slitPlane} := by
  intro p hp
  have hdef :
      (fun q : ℂ × ℂ × ℂ × ℂ =>
        mellinBarnesRegularizedGaussHGFun q.1 q.2.1 q.2.2.1 q.2.2.2) =
      fun q => (Gamma q.1)⁻¹ * (Gamma q.2.1)⁻¹ *
        mellinBarnesIntegral q.1 q.2.1 q.2.2.1 q.2.2.2 := by
    ext q
    rw [mellinBarnesRegularizedGaussHGFun_def, mul_inv]
  rw [hdef]
  have hp1 : AnalyticAt ℂ (fun q : ℂ × ℂ × ℂ × ℂ => q.1) p := analyticAt_fst
  have hp2 : AnalyticAt ℂ (fun q : ℂ × ℂ × ℂ × ℂ => q.2.1) p := analyticAt_fst.comp analyticAt_snd
  have hinv1 : AnalyticAt ℂ (fun s : ℂ => (Gamma s)⁻¹) p.1 := by
    simpa only [one_div] using differentiable_one_div_Gamma.analyticAt p.1
  have hinv2 : AnalyticAt ℂ (fun s : ℂ => (Gamma s)⁻¹) p.2.1 := by
    simpa only [one_div] using differentiable_one_div_Gamma.analyticAt p.2.1
  have ha_an : AnalyticAt ℂ (fun q : ℂ × ℂ × ℂ × ℂ => (Gamma q.1)⁻¹) p :=
    hinv1.comp_of_eq hp1 rfl
  have hb_an : AnalyticAt ℂ (fun q : ℂ × ℂ × ℂ × ℂ => (Gamma q.2.1)⁻¹) p :=
    hinv2.comp_of_eq hp2 rfl
  exact (ha_an.mul hb_an).mul (analyticOnNhd_mellinBarnesIntegral p hp)

/-- {name}`Complex.mellinBarnesRegularizedGaussHGFun` composed with four analytic functions is
analytic wherever $`fa x, fb x \notin -\mathbb{N}` and {lean}`-fz x ∈ slitPlane`. -/
theorem _root_.AnalyticAt.mellinBarnesRegularizedGaussHGFun {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {fa fb fc fz : E → ℂ} {x : E}
    (hfa : AnalyticAt ℂ fa x) (hfb : AnalyticAt ℂ fb x) (hfc : AnalyticAt ℂ fc x)
    (hfz : AnalyticAt ℂ fz x) (ha : ∀ k : ℕ, fa x ≠ -k) (hb : ∀ k : ℕ, fb x ≠ -k)
    (hz : -fz x ∈ Complex.slitPlane) :
    AnalyticAt ℂ
      (fun w => Complex.mellinBarnesRegularizedGaussHGFun (fa w) (fb w) (fc w) (fz w)) x :=
  (Complex.analyticOnNhd_mellinBarnesRegularizedGaussHGFun (fa x, fb x, fc x, fz x)
    ⟨ha, hb, hz⟩).comp_of_eq (hfa.prod (hfb.prod (hfc.prod hfz))) rfl

/-- *Mellin–Barnes analytic continuation of the ordinary Gauss hypergeometric function
$`{}_2F_1(a, b; c; z)`* to the cut plane {lean}`-z ∈ Complex.slitPlane`, defined as
$`\frac{\Gamma(c)}{\Gamma(a) \Gamma(b)} \cdot \operatorname{mellinBarnesIntegral}(a, b, c, z)`. On
the domain $`a, b, c \notin -\mathbb{N}`, {lean}`-z ∈ slitPlane`, this function is jointly analytic
in $`(a, b, c, z)` and agrees with {lean}`ordinaryHypergeometric a b c z` on $`\|z\| < 1`. -/
def mellinBarnesOrdinaryHypergeometric (a b c z : ℂ) : ℂ :=
  Gamma c / (Gamma a * Gamma b) * mellinBarnesIntegral a b c z

/-- Defining formula for {name}`mellinBarnesOrdinaryHypergeometric`. -/
theorem mellinBarnesOrdinaryHypergeometric_def (a b c z : ℂ) :
    mellinBarnesOrdinaryHypergeometric a b c z =
      Gamma c / (Gamma a * Gamma b) * mellinBarnesIntegral a b c z := (rfl)

/-- Totalized value of {name}`mellinBarnesOrdinaryHypergeometric` when the first upper parameter is
a nonpositive integer $`-n` (so $`(\Gamma(-n))^{-1} = 0`). -/
@[simp]
theorem mellinBarnesOrdinaryHypergeometric_neg_natCast_left (n : ℕ) (b c z : ℂ) :
    mellinBarnesOrdinaryHypergeometric (-n) b c z = 0 := by
  simp [mellinBarnesOrdinaryHypergeometric_def, Gamma_neg_nat_eq_zero]

/-- Totalized value of {name}`mellinBarnesOrdinaryHypergeometric` when the first upper parameter is
$`0` (so $`(\Gamma(0))^{-1} = 0`). -/
@[simp]
theorem mellinBarnesOrdinaryHypergeometric_zero_left (b c z : ℂ) :
    mellinBarnesOrdinaryHypergeometric 0 b c z = 0 := by
  simp [mellinBarnesOrdinaryHypergeometric_def]

/-- Totalized value of {name}`mellinBarnesOrdinaryHypergeometric` when the second upper parameter is
a nonpositive integer $`-n` (so $`(\Gamma(-n))^{-1} = 0`). -/
@[simp]
theorem mellinBarnesOrdinaryHypergeometric_neg_natCast_right (a : ℂ) (n : ℕ) (c z : ℂ) :
    mellinBarnesOrdinaryHypergeometric a (-n) c z = 0 := by
  simp [mellinBarnesOrdinaryHypergeometric_def, Gamma_neg_nat_eq_zero]

/-- Totalized value of {name}`mellinBarnesOrdinaryHypergeometric` when the second upper parameter is
$`0` (so $`(\Gamma(0))^{-1} = 0`). -/
@[simp]
theorem mellinBarnesOrdinaryHypergeometric_zero_right (a c z : ℂ) :
    mellinBarnesOrdinaryHypergeometric a 0 c z = 0 := by
  simp [mellinBarnesOrdinaryHypergeometric_def]

/-- Totalized value of {name}`mellinBarnesOrdinaryHypergeometric` when the lower parameter is a
nonpositive integer $`-n` (so $`\Gamma(-n) = 0`). -/
@[simp]
theorem mellinBarnesOrdinaryHypergeometric_neg_natCast_lower (a b : ℂ) (n : ℕ) (z : ℂ) :
    mellinBarnesOrdinaryHypergeometric a b (-n) z = 0 := by
  simp [mellinBarnesOrdinaryHypergeometric_def, Gamma_neg_nat_eq_zero]

/-- Totalized value of {name}`mellinBarnesOrdinaryHypergeometric` when the lower parameter is $`0`
(so $`\Gamma(0) = 0`). -/
@[simp]
theorem mellinBarnesOrdinaryHypergeometric_zero_lower (a b z : ℂ) :
    mellinBarnesOrdinaryHypergeometric a b 0 z = 0 := by
  simp [mellinBarnesOrdinaryHypergeometric_def]

/-- Relation between {name}`mellinBarnesOrdinaryHypergeometric` and
{name}`mellinBarnesRegularizedGaussHGFun`. -/
theorem mellinBarnesOrdinaryHypergeometric_eq_Gamma_mul (a b c z : ℂ) :
    mellinBarnesOrdinaryHypergeometric a b c z =
      Gamma c * mellinBarnesRegularizedGaussHGFun a b c z := by
  rw [mellinBarnesOrdinaryHypergeometric_def, mellinBarnesRegularizedGaussHGFun_def,
    div_eq_mul_inv]
  ring

/-- Symmetry of {name}`mellinBarnesOrdinaryHypergeometric` in the upper parameters {lean}`a` and
{lean}`b`. -/
theorem mellinBarnesOrdinaryHypergeometric_symm (a b c z : ℂ) :
    mellinBarnesOrdinaryHypergeometric a b c z =
      mellinBarnesOrdinaryHypergeometric b a c z := by
  simp only [mellinBarnesOrdinaryHypergeometric_eq_Gamma_mul,
    mellinBarnesRegularizedGaussHGFun_symm]

/-- Separating-contour formula for {name}`mellinBarnesOrdinaryHypergeometric` at any admissible
negative abscissa $`\sigma < 0`. -/
theorem mellinBarnesOrdinaryHypergeometric_eq_hypergeometricMellinBarnes (a b c z : ℂ)
    {σ : ℝ} (hσ : σ < 0) (haσ : ∀ k : ℕ, a.re + σ ≠ -k) (hbσ : ∀ k : ℕ, b.re + σ ≠ -k)
    (hz : -z ∈ slitPlane) :
    mellinBarnesOrdinaryHypergeometric a b c z =
      Gamma c / (Gamma a * Gamma b) * hypergeometricMellinBarnes a b c z σ := by
  rw [mellinBarnesOrdinaryHypergeometric_def,
    mellinBarnesIntegral_eq_hypergeometricMellinBarnes c hσ haσ hbσ hz]

/-- *Joint four-variable holomorphy of {name}`mellinBarnesOrdinaryHypergeometric`* on the cut plane
{forward_lean}`-z ∈ slitPlane` for $`a, b, c \notin -\mathbb{N}`, including resonant integer
differences $`a - b \in \mathbb{Z}`. -/
theorem analyticOnNhd_mellinBarnesOrdinaryHypergeometric :
    AnalyticOnNhd ℂ
      (fun p : ℂ × ℂ × ℂ × ℂ => mellinBarnesOrdinaryHypergeometric p.1 p.2.1 p.2.2.1 p.2.2.2)
      {p | (∀ k : ℕ, p.1 ≠ -k) ∧ (∀ k : ℕ, p.2.1 ≠ -k) ∧ (∀ k : ℕ, p.2.2.1 ≠ -k) ∧
        -p.2.2.2 ∈ slitPlane} := by
  rintro p ⟨ha, hb, hc, hz⟩
  have hdef :
      (fun q : ℂ × ℂ × ℂ × ℂ =>
        mellinBarnesOrdinaryHypergeometric q.1 q.2.1 q.2.2.1 q.2.2.2) =
      fun q => Gamma q.2.2.1 * mellinBarnesRegularizedGaussHGFun q.1 q.2.1 q.2.2.1 q.2.2.2 := by
    ext q
    exact mellinBarnesOrdinaryHypergeometric_eq_Gamma_mul q.1 q.2.1 q.2.2.1 q.2.2.2
  rw [hdef]
  have hp3 : AnalyticAt ℂ (fun q : ℂ × ℂ × ℂ × ℂ => q.2.2.1) p :=
    analyticAt_fst.comp (analyticAt_snd.comp analyticAt_snd)
  have hc_an : AnalyticAt ℂ (fun q : ℂ × ℂ × ℂ × ℂ => Gamma q.2.2.1) p :=
    (analyticAt_Gamma hc).comp_of_eq hp3 rfl
  exact hc_an.mul (analyticOnNhd_mellinBarnesRegularizedGaussHGFun p ⟨ha, hb, hz⟩)

/-- {name}`Complex.mellinBarnesOrdinaryHypergeometric` composed with four analytic functions is
analytic wherever $`fa x, fb x, fc x \notin -\mathbb{N}` and {lean}`-fz x ∈ slitPlane`. -/
theorem _root_.AnalyticAt.mellinBarnesOrdinaryHypergeometric {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {fa fb fc fz : E → ℂ} {x : E}
    (hfa : AnalyticAt ℂ fa x) (hfb : AnalyticAt ℂ fb x) (hfc : AnalyticAt ℂ fc x)
    (hfz : AnalyticAt ℂ fz x) (ha : ∀ k : ℕ, fa x ≠ -k) (hb : ∀ k : ℕ, fb x ≠ -k)
    (hc : ∀ k : ℕ, fc x ≠ -k) (hz : -fz x ∈ Complex.slitPlane) :
    AnalyticAt ℂ
      (fun w => Complex.mellinBarnesOrdinaryHypergeometric (fa w) (fb w) (fc w) (fz w)) x :=
  (Complex.analyticOnNhd_mellinBarnesOrdinaryHypergeometric (fa x, fb x, fc x, fz x)
    ⟨ha, hb, hc, hz⟩).comp_of_eq (hfa.prod (hfb.prod (hfc.prod hfz))) rfl

/-! ### Section 2: Overlap lemmas with Euler's integral and hypergeometric series -/

/-- *Overlap with Euler's integral.* For $`0 < \operatorname{Re} b < \operatorname{Re} c`,
$`a \notin -\mathbb{N}`, and {lean}`-z ∈ slitPlane`, Euler's normalized integral equals
{lean}`mellinBarnesRegularizedGaussHGFun a b c z`. -/
theorem eulerIntegral_eq_mellinBarnesRegularizedGaussHGFun {a b c z : ℂ} (ha : ∀ k : ℕ, a ≠ -k)
    (hb : 0 < b.re) (hbc : b.re < c.re) (hz : -z ∈ slitPlane) :
    eulerIntegral a b c z = mellinBarnesRegularizedGaussHGFun a b c z := by
  rw [mellinBarnesRegularizedGaussHGFun_def,
    ← eulerIntegral_mul_Gamma_eq_mellinBarnesIntegral ha hb hbc hz,
    inv_mul_cancel_left₀ (mul_ne_zero (Gamma_ne_zero ha) (Gamma_ne_zero_of_re_pos hb))]

/-- *Separating-contour Mellin–Barnes representation of Euler's integral* (DLMF 15.6.6). For
$`0 < \operatorname{Re} b < \operatorname{Re} c`, $`a \notin -\mathbb{N}`, {lean}`-z ∈ slitPlane`,
and any admissible abscissa $`\sigma < 0` avoiding $`-\operatorname{Re} a - \mathbb{N}` and
$`-\operatorname{Re} b - \mathbb{N}`, Euler's normalized integral equals
$`(\Gamma(a) \Gamma(b))^{-1}` times {lean}`hypergeometricMellinBarnes a b c z σ`. -/
theorem eulerIntegral_eq_hypergeometricMellinBarnes {a b c z : ℂ} {σ : ℝ}
    (ha : ∀ k : ℕ, a ≠ -k) (hb : 0 < b.re) (hbc : b.re < c.re) (hσ : σ < 0)
    (haσ : ∀ k : ℕ, a.re + σ ≠ -k) (hbσ : ∀ k : ℕ, b.re + σ ≠ -k) (hz : -z ∈ slitPlane) :
    eulerIntegral a b c z = (Gamma a * Gamma b)⁻¹ * hypergeometricMellinBarnes a b c z σ := by
  rw [eulerIntegral_eq_mellinBarnesRegularizedGaussHGFun ha hb hbc hz,
    mellinBarnesRegularizedGaussHGFun_eq_hypergeometricMellinBarnes a b c z hσ haσ hbσ hz]

private theorem regularizedGaussHGFun_mul_Gamma_eq_mellinBarnesIntegral {a b : ℂ} (c : ℂ) {z : ℂ}
    (ha : ∀ k : ℕ, a ≠ -k) (hb : ∀ k : ℕ, b ≠ -k) (hz_norm : ‖z‖ < 1)
    (hz_slit : -z ∈ slitPlane) :
    Gamma a * Gamma b * regularizedGaussHGFun a b c z = mellinBarnesIntegral a b c z := by
  have hstep_c {b' : ℂ} (hb' : 0 < b'.re) :
      Gamma a * Gamma b' * regularizedGaussHGFun a b' c z = mellinBarnesIntegral a b' c z := by
    have hfc : AnalyticOnNhd ℂ (fun w => Gamma a * Gamma b' * regularizedGaussHGFun a b' w z)
        univ := fun _ _ => analyticAt_const.mul
      (analyticAt_const.regularizedGaussHGFun analyticAt_const analyticAt_id analyticAt_const
        hz_norm)
    have hgc : AnalyticOnNhd ℂ (fun w => mellinBarnesIntegral a b' w z) univ := fun _ _ =>
      analyticAt_const.mellinBarnesIntegral analyticAt_const analyticAt_id analyticAt_const
        ha (ne_neg_natCast_of_re_pos hb') hz_slit
    have hevc : (fun w => Gamma a * Gamma b' * regularizedGaussHGFun a b' w z) =ᶠ[𝓝 (b' + 1)]
        (fun w => mellinBarnesIntegral a b' w z) := by
      filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
        (by simp : b'.re < (b' + 1).re)] with w hw
      rw [regularizedGaussHGFun_eq_eulerIntegral a hb' hw hz_norm]
      exact eulerIntegral_mul_Gamma_eq_mellinBarnesIntegral ha hb' hw hz_slit
    exact congrFun (hfc.eq_of_eventuallyEq hgc hevc) c
  refine AnalyticOnNhd.eqOn_forall_ne_neg_natCast_of_re_pos ?_ ?_ hstep_c hb
  · exact fun w hw => (analyticAt_const.mul (analyticAt_Gamma hw)).mul
      (analyticAt_const.regularizedGaussHGFun analyticAt_id analyticAt_const analyticAt_const
        hz_norm)
  · exact fun w hw => analyticAt_const.mellinBarnesIntegral analyticAt_id analyticAt_const
      analyticAt_const ha hw hz_slit

/-- *Overlap with the regularized Gauss hypergeometric series (DLMF 15.6.6).* For all
$`a, b \notin -\mathbb{N}`, arbitrary $`c : \mathbb{C}`, $`\|z\| < 1`, and {lean}`-z ∈ slitPlane`,
{lean}`regularizedGaussHGFun a b c z` agrees with {lean}`mellinBarnesRegularizedGaussHGFun a b c z`.
-/
theorem regularizedGaussHGFun_eq_mellinBarnesRegularizedGaussHGFun {a b : ℂ} (c : ℂ) {z : ℂ}
    (ha : ∀ k : ℕ, a ≠ -k) (hb : ∀ k : ℕ, b ≠ -k) (hz_norm : ‖z‖ < 1)
    (hz_slit : -z ∈ slitPlane) :
    regularizedGaussHGFun a b c z = mellinBarnesRegularizedGaussHGFun a b c z := by
  rw [mellinBarnesRegularizedGaussHGFun_def,
    ← regularizedGaussHGFun_mul_Gamma_eq_mellinBarnesIntegral c ha hb hz_norm hz_slit,
    inv_mul_cancel_left₀ (mul_ne_zero (Gamma_ne_zero ha) (Gamma_ne_zero hb))]

/-- *Separating-contour Mellin–Barnes representation of {name}`regularizedGaussHGFun` (DLMF 15.6.6)*
at any admissible abscissa $`\sigma < 0` avoiding $`-\operatorname{Re} a - \mathbb{N}` and
$`-\operatorname{Re} b - \mathbb{N}`, giving
$`\mathbf{F}(a, b; c; z) = (\Gamma(a) \Gamma(b))^{-1} \cdot \operatorname{hypergeometricMellinBarnes}(a, b, c, z, \sigma)`
for all $`a, b \notin -\mathbb{N}`, arbitrary $`c : \mathbb{C}`, $`\|z\| < 1`, and
{lean}`-z ∈ slitPlane`.
-/
theorem regularizedGaussHGFun_eq_hypergeometricMellinBarnes {a b : ℂ} (c : ℂ) {z : ℂ} {σ : ℝ}
    (ha : ∀ k : ℕ, a ≠ -k) (hb : ∀ k : ℕ, b ≠ -k) (hσ : σ < 0)
    (haσ : ∀ k : ℕ, a.re + σ ≠ -k) (hbσ : ∀ k : ℕ, b.re + σ ≠ -k)
    (hz_norm : ‖z‖ < 1) (hz_slit : -z ∈ slitPlane) :
    regularizedGaussHGFun a b c z =
      (Gamma a * Gamma b)⁻¹ * hypergeometricMellinBarnes a b c z σ := by
  rw [regularizedGaussHGFun_eq_mellinBarnesRegularizedGaussHGFun c ha hb hz_norm hz_slit,
    mellinBarnesRegularizedGaussHGFun_eq_hypergeometricMellinBarnes a b c z hσ haσ hbσ hz_slit]

/-- *Uniqueness of the Mellin–Barnes continuation for {name}`regularizedGaussHGFun` on the cut
plane.* Any function holomorphic on {lean}`{z : ℂ | -z ∈ slitPlane}` that agrees with
{lean}`regularizedGaussHGFun a b c` on {lean}`{z : ℂ | ‖z‖ < 1 ∧ -z ∈ slitPlane}` agrees with
{lean}`mellinBarnesRegularizedGaussHGFun a b c` throughout {lean}`{z : ℂ | -z ∈ slitPlane}`. -/
theorem eqOn_mellinBarnesRegularizedGaussHGFun_of_analyticOnNhd {a b c : ℂ} {f : ℂ → ℂ}
    (ha : ∀ k : ℕ, a ≠ -k) (hb : ∀ k : ℕ, b ≠ -k)
    (hf : AnalyticOnNhd ℂ f {z : ℂ | -z ∈ slitPlane})
    (hEq : Set.EqOn f (regularizedGaussHGFun a b c) {z : ℂ | ‖z‖ < 1 ∧ -z ∈ slitPlane}) :
    Set.EqOn f (mellinBarnesRegularizedGaussHGFun a b c) {z : ℂ | -z ∈ slitPlane} := by
  refine hf.eqOn_neg_slitPlane_of_eqOn_cut_ball
    (fun z hz => analyticAt_const.mellinBarnesRegularizedGaussHGFun
      analyticAt_const analyticAt_const analyticAt_id ha hb hz) fun z hz => ?_
  rw [hEq hz, regularizedGaussHGFun_eq_mellinBarnesRegularizedGaussHGFun c ha hb hz.1 hz.2]

/-- *Overlap with the ordinary Gauss hypergeometric series $`{}_2F_1` (DLMF 15.6.6).* For all
$`a, b, c \notin -\mathbb{N}`, $`\|z\| < 1`, and {lean}`-z ∈ slitPlane`,
{lean}`ordinaryHypergeometric a b c z` agrees with
{lean}`mellinBarnesOrdinaryHypergeometric a b c z`. -/
theorem ordinaryHypergeometric_eq_mellinBarnesOrdinaryHypergeometric {a b c z : ℂ}
    (ha : ∀ k : ℕ, a ≠ -k) (hb : ∀ k : ℕ, b ≠ -k) (hc : ∀ k : ℕ, c ≠ -k)
    (hz_norm : ‖z‖ < 1) (hz_slit : -z ∈ slitPlane) :
    ordinaryHypergeometric a b c z = mellinBarnesOrdinaryHypergeometric a b c z := by
  have h := ordinaryHypergeometric_div_Gamma_eq (a := a) (b := b) (z := z) hc
  rw [div_eq_iff (Gamma_ne_zero hc),
    regularizedGaussHGFun_eq_mellinBarnesRegularizedGaussHGFun c ha hb hz_norm hz_slit,
    mul_comm] at h
  rw [h, mellinBarnesOrdinaryHypergeometric_eq_Gamma_mul]

/-- *Separating-contour Mellin–Barnes representation of {name}`ordinaryHypergeometric` ($`{}_2F_1`)*
(DLMF 15.6.6) at any admissible abscissa $`\sigma < 0` avoiding $`-\operatorname{Re} a - \mathbb{N}`
and $`-\operatorname{Re} b - \mathbb{N}`, giving
$`{}_2F_1(a, b; c; z) = \frac{\Gamma(c)}{\Gamma(a) \Gamma(b)} \cdot \operatorname{hypergeometricMellinBarnes}(a, b, c, z, \sigma)`
for all $`a, b, c \notin -\mathbb{N}`, $`\|z\| < 1`, and {lean}`-z ∈ slitPlane`. -/
theorem ordinaryHypergeometric_eq_hypergeometricMellinBarnes {a b c z : ℂ} {σ : ℝ}
    (ha : ∀ k : ℕ, a ≠ -k) (hb : ∀ k : ℕ, b ≠ -k) (hc : ∀ k : ℕ, c ≠ -k) (hσ : σ < 0)
    (haσ : ∀ k : ℕ, a.re + σ ≠ -k) (hbσ : ∀ k : ℕ, b.re + σ ≠ -k)
    (hz_norm : ‖z‖ < 1) (hz_slit : -z ∈ slitPlane) :
    ordinaryHypergeometric a b c z =
      Gamma c / (Gamma a * Gamma b) * hypergeometricMellinBarnes a b c z σ := by
  rw [ordinaryHypergeometric_eq_mellinBarnesOrdinaryHypergeometric ha hb hc hz_norm hz_slit,
    mellinBarnesOrdinaryHypergeometric_eq_hypergeometricMellinBarnes a b c z hσ haσ hbσ hz_slit]

/-- *Uniqueness of the Mellin–Barnes continuation for {name}`ordinaryHypergeometric` ($`{}_2F_1`) on
the cut plane.* Any function holomorphic on {lean}`{z : ℂ | -z ∈ slitPlane}` that agrees with
$`\operatorname{ordinaryHypergeometric}(a, b, c)` on {lean}`{z : ℂ | ‖z‖ < 1 ∧ -z ∈ slitPlane}`
agrees with {lean}`mellinBarnesOrdinaryHypergeometric a b c` throughout
{lean}`{z : ℂ | -z ∈ slitPlane}`. -/
theorem eqOn_mellinBarnesOrdinaryHypergeometric_of_analyticOnNhd {a b c : ℂ} {f : ℂ → ℂ}
    (ha : ∀ k : ℕ, a ≠ -k) (hb : ∀ k : ℕ, b ≠ -k) (hc : ∀ k : ℕ, c ≠ -k)
    (hf : AnalyticOnNhd ℂ f {z : ℂ | -z ∈ slitPlane})
    (hEq : Set.EqOn f (ordinaryHypergeometric a b c) {z : ℂ | ‖z‖ < 1 ∧ -z ∈ slitPlane}) :
    Set.EqOn f (mellinBarnesOrdinaryHypergeometric a b c) {z : ℂ | -z ∈ slitPlane} := by
  refine hf.eqOn_neg_slitPlane_of_eqOn_cut_ball
    (fun z hz => analyticAt_const.mellinBarnesOrdinaryHypergeometric
      analyticAt_const analyticAt_const analyticAt_id ha hb hc hz) fun z hz => ?_
  rw [hEq hz, ordinaryHypergeometric_eq_mellinBarnesOrdinaryHypergeometric ha hb hc hz.1 hz.2]

end Complex
