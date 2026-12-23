/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Pick.Nevanlinna
public import TauCeti.Analysis.CompletelyMonotone.Stieltjes.CompleteBernstein
import scripts.DocRoles

set_option doc.verso true

/-!
# Complete Bernstein functions from a Nevanlinna representation off the positive half-axis

A Nevanlinna representation

$`F(z) = c + b z + \int \frac{1 + x z}{x - z} \, d\rho(x)`

with a finite measure $`\rho` carried by $`(-\infty, 0]` restricts on $`(0, \infty)` to a real
function, and this file converts such data into complete-Bernstein representing data whenever that
restriction is nonnegative.

Reflecting $`\rho` to the finite measure $`\nu` on $`\mathbb{R}\ge0` obtained by pushing forward
along $`x \mapsto -x`, the kernel becomes $`(t y - 1) / (t + y) = t - (1 + t^2) / (t + y)`, so the
representation reads

$`f(t) = c + (b + \nu(\mathbb{R}_{\ge 0})) t - (1 + t^2) \int (t + y)^{-1} \, d\nu(y)`.

Nonnegativity of $`f` on $`(0, \infty)` bounds the Stieltjes transform
$`\int (t + y)^{-1} \, d\nu(y)` by an affine function of $`t`, and letting $`t` decrease to zero
turns that bound into the finiteness of $`\int y^{-1} \, d\nu(y)`, the pivot of the whole argument:
it forbids an atom of $`\nu` at $`0`, it makes the weighted measure $`\mu = (1 + y^2) y^{-1} \nu`
satisfy the Stieltjes weight condition, and it makes the constant $`c - \int y^{-1} \, d\nu(y)`
nonnegative. The pointwise identity

$`(1 + y^2) y^{-1} \cdot t / (t + y) = y^{-1} + t - (1 + t^2) / (t + y)`  ($`y > 0`)

then rewrites the representation as
$`f(t) = \left(c - \int y^{-1} \, d\nu(y)\right) + b t + \int \frac{t}{t + y} \, d\mu(y)`, which is
the complete-Bernstein form.

This is the half of the analytic characterization of complete Bernstein functions that starts from
the Nevanlinna data; the converse, that a complete Bernstein function extends to a Pick function on
the slit plane, is
{name (scope := "TauCeti.Analysis.CompletelyMonotone.Stieltjes.Holomorphic")}`TauCeti.IsCompleteBernsteinFunction.exists_analyticOnNhd_slitPlane`.

## Main declarations

* {forward}`TauCeti.exists_isCompleteBernsteinFunction_eqOn_of_eq_integral_reflected_nevanlinnaKernel`:
  the reflected form of the conversion, for a measure on $`\mathbb{R}\ge0`.
* {forward}`TauCeti.exists_isCompleteBernsteinFunction_eqOn_of_eq_integral_nevanlinnaKernel`: the
  conversion, for Nevanlinna data on $`\mathbb{R}` carried by $`(-\infty, 0]`.

## References

* R. Schilling, R. Song, Z. Vondraček, _Bernstein Functions: Theory and Applications_,
  de Gruyter, 2nd ed. (2012), Theorem 6.2.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace TauCeti

/-- The algebraic identity behind the conversion: the complete-Bernstein kernel weighted by the
Stieltjes density $`(1 + y^2) / y` differs from the reflected Nevanlinna kernel by $`y^{-1}`. -/
private lemma one_add_sq_div_mul_div_add_eq (t : ℝ) {y : ℝ} (hy : y ≠ 0) (hty : t + y ≠ 0) :
    (1 + y ^ 2) / y * (t / (t + y)) = y⁻¹ + (t * y - 1) / (t + y) := by
  field_simp
  ring

/-- The reflected Nevanlinna kernel is a constant minus a multiple of the Stieltjes kernel:
$`(t y - 1) / (t + y) = t - (1 + t^2) (t + y)^{-1}`. -/
private lemma reflected_nevanlinnaKernel_eq (t : ℝ) {y : ℝ} (hty : t + y ≠ 0) :
    (t * y - 1) / (t + y) = t - (1 + t ^ 2) * (t + y)⁻¹ := by
  field_simp
  ring

/-- The reflected Nevanlinna kernel is integrable against a finite measure on $`\mathbb{R}\ge0`,
since it differs from the Stieltjes kernel $`(t + y)^{-1}` by an affine change. -/
private lemma integrable_reflected_nevanlinnaKernel (ν : Measure ℝ≥0) [IsFiniteMeasure ν] {t : ℝ}
    (ht : 0 < t) : Integrable (fun y : ℝ≥0 => (t * y - 1) / (t + y)) ν :=
  ((integrable_const t).sub ((integrable_inv_add (integrable_stieltjesWeight ν) ht).const_mul
    (1 + t ^ 2))).congr (.of_forall fun y => by
      simp only [Pi.sub_apply]
      exact (reflected_nevanlinnaKernel_eq t (by positivity)).symm)

/-- The reflected Nevanlinna integral splits into a constant and a multiple of the Stieltjes
transform: $`(t y - 1) / (t + y) = t - (1 + t^2) (t + y)^{-1}`. -/
private lemma integral_reflected_nevanlinnaKernel (ν : Measure ℝ≥0) [IsFiniteMeasure ν] {t : ℝ}
    (ht : 0 < t) : ∫ y : ℝ≥0, (t * y - 1) / (t + y) ∂ν =
      ν.real univ * t - (1 + t ^ 2) * ∫ y : ℝ≥0, (t + (y : ℝ))⁻¹ ∂ν := by
  rw [integral_congr_ae (g := fun y : ℝ≥0 => t - (1 + t ^ 2) * (t + (y : ℝ))⁻¹)
    (.of_forall fun y => reflected_nevanlinnaKernel_eq t (by positivity)),
    integral_sub (integrable_const t)
    ((integrable_inv_add (integrable_stieltjesWeight ν) ht).const_mul _), integral_const_mul,
    integral_const, smul_eq_mul]

/-- *Complete Bernstein functions from reflected Nevanlinna data.* A function that agrees on
$`(0, \infty)` with $`c + b t + \int \frac{t y - 1}{t + y} \, d\nu(y)`, for a finite measure
{lean}`ν` on $`\mathbb{R}\ge0` and $`b \ge 0`, and is nonnegative there, agrees on $`(0, \infty)`
with a complete Bernstein function.

The integrand is the Nevanlinna kernel $`\frac{1 + x t}{x - t}` after the reflection $`x = -y` that
carries $`(-\infty, 0]` onto $`\mathbb{R}\ge0`. -/
theorem exists_isCompleteBernsteinFunction_eqOn_of_eq_integral_reflected_nevanlinnaKernel
    {ν : Measure ℝ≥0}
    [IsFiniteMeasure ν] {b c : ℝ} (hb : 0 ≤ b) {f : ℝ → ℝ}
    (hf : ∀ t : ℝ, 0 < t → f t = c + b * t + ∫ y : ℝ≥0, (t * y - 1) / (t + y) ∂ν)
    (hpos : ∀ t : ℝ, 0 < t → 0 ≤ f t) :
    ∃ g : ℝ → ℝ, IsCompleteBernsteinFunction g ∧ EqOn g f (Ioi 0) := by
  have hKnonneg : ∀ t : ℝ, 0 < t → 0 ≤ ∫ y : ℝ≥0, (t + (y : ℝ))⁻¹ ∂ν :=
    fun t ht => integral_nonneg fun y => by positivity
  -- Nonnegativity forces an affine bound on the Stieltjes transform of `ν` near the origin.
  have hbound : ∀ t : ℝ, 0 < t →
      (∫ y : ℝ≥0, (t + (y : ℝ))⁻¹ ∂ν) ≤ c + (b + ν.real univ) * t := by
    intro t ht
    have h1 := hpos t ht
    rw [hf t ht, integral_reflected_nevanlinnaKernel ν ht] at h1
    nlinarith [hKnonneg t ht, sq_nonneg t]
  have htend : Tendsto (fun t : ℝ => c + (b + ν.real univ) * t) (𝓝[>] 0) (𝓝 c) :=
    ((by fun_prop : Continuous fun t : ℝ => c + (b + ν.real univ) * t).tendsto' 0 c
      (by simp)).mono_left nhdsWithin_le_nhds
  have hc : 0 ≤ c := ge_of_tendsto htend
    (eventually_nhdsWithin_of_forall (s := Ioi 0) fun t ht => (hKnonneg t ht).trans (hbound t ht))
  -- The pivot: `∫ y⁻¹ ∂ν` is finite and bounded by `c`.
  have hmeas : AEMeasurable (fun y : ℝ≥0 => (y : ℝ≥0∞)⁻¹) ν := by fun_prop
  have hlint := lintegral_inv_le_of_eventually_integral_inv_add_le (integrable_stieltjesWeight ν)
    htend (eventually_nhdsWithin_of_forall hbound)
  have hlinttop := (hlint.trans_lt ENNReal.ofReal_lt_top).ne
  have hfin := ae_lt_top' hmeas hlinttop
  have hane : ∀ᵐ y ∂ν, y ≠ 0 := hfin.mono fun y hy => by
    simpa [pos_iff_ne_zero] using hy
  have hyint : Integrable (fun y : ℝ≥0 => ((y : ℝ))⁻¹) ν := by
    simpa [ENNReal.toReal_inv] using integrable_toReal_of_lintegral_ne_top hmeas hlinttop
  have hIc : ∫ y : ℝ≥0, ((y : ℝ))⁻¹ ∂ν ≤ c := by
    simpa [ENNReal.toReal_inv] using (integral_toReal hmeas hfin).trans_le
      (ENNReal.toReal_le_of_le_ofReal hc hlint)
  -- The weighted measure carrying the complete-Bernstein representation.
  set d : ℝ≥0 → ℝ≥0 := fun y => (1 + y ^ 2) / y
  have hdcoe : ∀ y : ℝ≥0, (d y : ℝ) = (1 + (y : ℝ) ^ 2) / (y : ℝ) := fun y => by simp [d]
  set μ : Measure ℝ≥0 := ν.withDensity (fun y => (d y : ℝ≥0∞)) with hμdef
  -- the density vanishes at `0` only since division by zero is `0` in `ℝ≥0`
  have hd0 : d 0 = 0 := by simp [d]
  have hμ0 : μ {0} = 0 := by simp [hμdef, withDensity_apply, hd0]
  -- The reflected Nevanlinna integral in terms of the weighted measure.
  refine ⟨stieltjesBernsteinTransform μ (c - ∫ y : ℝ≥0, ((y : ℝ))⁻¹ ∂ν).toNNReal b.toNNReal,
    isCompleteBernsteinFunction_stieltjesBernsteinTransform hμ0, fun t ht => ?_⟩
  have ht := mem_Ioi.mp ht
  have hkey : ∫ y : ℝ≥0, d y • (t / (t + y)) ∂ν =
      ∫ y : ℝ≥0, (y : ℝ)⁻¹ ∂ν + ∫ y : ℝ≥0, (t * y - 1) / (t + y) ∂ν := by
    rw [← integral_add hyint (integrable_reflected_nevanlinnaKernel ν ht)]
    refine integral_congr_ae ?_
    filter_upwards [hane] with y hy
    rw [NNReal.smul_def, smul_eq_mul, hdcoe,
      one_add_sq_div_mul_div_add_eq t (NNReal.coe_ne_zero.2 hy) (by positivity)]
  rw [stieltjesBernsteinTransform_apply, hf t ht, Real.coe_toNNReal _ (sub_nonneg.mpr hIc),
    Real.coe_toNNReal _ hb, hμdef, integral_withDensity_eq_integral_smul (by fun_prop), hkey]
  ring

/-- The reflection $`x = -y` transporting the Nevanlinna kernel to $`\mathbb{R}\ge0`: negating
numerator and denominator turns the reflected kernel back into $`\frac{1 + x t}{x - t}`. -/
private lemma mul_neg_sub_one_div_add_neg_eq (t : ℝ) {x : ℝ} (hxt : x - t ≠ 0) :
    (t * -x - 1) / (t + -x) = (1 + x * t) / (x - t) := by
  have hx : t + -x ≠ 0 := fun h => hxt (by linarith)
  rw [div_eq_div_iff hx hxt]
  ring

/-- *Complete Bernstein functions from a Nevanlinna representation off the positive half-axis.* A
function that agrees on $`(0, \infty)` with the Nevanlinna transform
$`b t + \int \frac{1 + x t}{x - t} \, d\rho(x) + c` of a nonnegative coefficient {lean}`b` and a
finite measure {lean}`ρ` giving no mass to $`(0, \infty)`, and is nonnegative there, agrees on
$`(0, \infty)` with a complete Bernstein function. -/
theorem exists_isCompleteBernsteinFunction_eqOn_of_eq_integral_nevanlinnaKernel
    {ρ : Measure ℝ} [IsFiniteMeasure ρ] (hρ : ρ (Ioi 0) = 0) {b c : ℝ} (hb : 0 ≤ b) {f : ℝ → ℝ}
    (hf : ∀ t : ℝ, 0 < t →
      (f t : ℂ) = (b : ℂ) * t + (∫ x : ℝ, nevanlinnaKernel (t : ℂ) x ∂ρ) + c)
    (hpos : ∀ t : ℝ, 0 < t → 0 ≤ f t) :
    ∃ g : ℝ → ℝ, IsCompleteBernsteinFunction g ∧ EqOn g f (Ioi 0) := by
  have hale : ∀ᵐ x ∂ρ, x ≤ 0 :=
    (measure_eq_zero_iff_ae_notMem.mp hρ).mono fun x hx => not_lt.mp hx
  set ν : Measure ℝ≥0 := ρ.map (fun x => (-x).toNNReal) with hν
  have : IsFiniteMeasure ν := by
    rw [hν]
    exact ρ.isFiniteMeasure_map fun x => (-x).toNNReal
  refine exists_isCompleteBernsteinFunction_eqOn_of_eq_integral_reflected_nevanlinnaKernel
    (ν := ν) (c := c) hb ?_ hpos
  intro t ht
  have hreal : (∫ x : ℝ, nevanlinnaKernel (t : ℂ) x ∂ρ : ℂ)
      = ((∫ x : ℝ, (1 + x * t) / (x - t) ∂ρ : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    exact integral_congr_ae (.of_forall fun x => nevanlinnaKernel_ofReal t x)
  have htransport : ∫ x : ℝ, (1 + x * t) / (x - t) ∂ρ
      = ∫ y : ℝ≥0, (t * y - 1) / (t + y) ∂ν := by
    have hcont : Continuous fun y : ℝ≥0 => (t * (y : ℝ) - 1) / (t + y) :=
      Continuous.div (by fun_prop) (by fun_prop) fun y => by positivity
    rw [hν, integral_map (by fun_prop) hcont.aestronglyMeasurable]
    refine (integral_congr_ae ?_).symm
    filter_upwards [hale] with x hx
    have hxc : ((-x).toNNReal : ℝ) = -x := Real.coe_toNNReal _ (by linarith)
    have hxt : x - t ≠ 0 := (by linarith : x - t < 0).ne
    rw [hxc, mul_neg_sub_one_div_add_neg_eq t hxt]
  have := hf t ht
  rw [hreal, htransport] at this
  have hcast : (f t : ℂ) = ((c + b * t + ∫ y : ℝ≥0, (t * y - 1) / (t + y) ∂ν : ℝ) : ℂ) := by
    rw [this]
    push_cast
    ring
  exact_mod_cast hcast

end TauCeti

end

end
