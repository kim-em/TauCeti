/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Conformal
public import TauCeti.Analysis.Sobolev.Cylinder
public import TauCeti.Analysis.Sobolev.JetOperator
import Mathlib.MeasureTheory.Function.Jacobian
import TauCeti.Algebra.Order.Floor.Ring
import TauCeti.LinearAlgebra.Determinant.Prod
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.LpSeminorm.Comp
import scripts.DocRoles

set_option doc.verso true

/-!
# Transfer between the cylinder and a planar domain along a conformal band chart

Operators on a punctured Riemann surface with cylindrical ends are compared with operators on the
cylinder $`\mathbb{R} \times S^1` through the charts of the ends. This file treats one such chart,
written in a coordinate of the plane: a *conformal band chart* of a domain
$`U \subseteq \mathbb{R} \times \mathbb{R}` ({forward}`TauCeti.ConformalBandChart`) is a $`C^1` map
$`\varphi` from the cylinder, of period one in the angular coordinate, whose derivative is
everywhere a rotation followed by multiplication by a positive continuous *conformal scale* $`r`,
and which maps the band $`\mathbb{R} \times [0, 1)` bijectively onto the plane with one point, the
*center* $`c`, removed. Its inverse on the band is given by the *band coordinates* $`\psi`,
normalised to send the center to $`0`, and $`U` has full measure. The end lifts of the PSS planes
and the end charts of the pair of pants are conformal band charts.

* *The $`L^2` isometry.* By the change of variables formula
  ({forward}`TauCeti.ConformalBandChart.lintegral_eq`), $`h \mapsto (h / r) \circ \psi` is a linear
  isometric equivalence {forward}`TauCeti.ConformalBandChart.lpEquiv` from $`L^2` of the strip
  $`\mathbb{R} \times [0, 1]` onto $`L^2(U)`, with inverse $`g \mapsto r \cdot (g \circ \varphi)`.
  Since the $`L^2` norm of $`D \xi` for a first-order operator $`D = \partial s + J \partial t + C`
  is conformally invariant, this is the change of variables for the values of first-order operators.
  It carries the part of the strip beyond a height $`a` to the part of $`U` whose first band
  coordinate is at least $`a`
  ({forward}`TauCeti.ConformalBandChart.lpEquiv_indicatorMultiplication`). More generally, for a
  measure $`\mu` on $`U` that pulls back along the chart to the density $`|a|^p` on the strip, an
  *$`L^p` scale* $`a` ({forward}`TauCeti.ConformalBandChart.IsLpScale`),
  $`h \mapsto (h / a) \circ \psi` is a linear isometric equivalence
  {forward}`TauCeti.ConformalBandChart.IsLpScale.lpEquiv` from $`L^p` of the strip onto
  $`L^p(U, \mu)`; the $`L^2` isometry is the one of the conformal scale
  ({forward}`TauCeti.ConformalBandChart.isLpScale_scale`).
* *Transfer of sections.* For a cutoff $`\beta` on the plane, a test section $`\xi` of the cylinder
  becomes the section $`\beta \cdot (\xi \circ \psi)` of $`U`, set to $`0` at the center
  ({forward}`TauCeti.ConformalBandChart.transferSection`). By the chain rule its conformal jet
  $`(\sqrt{\rho} \xi', \partial s \xi', \partial t \xi')` at $`\varphi(\zeta)` is $`1 / r(\zeta)`
  times a linear image of the jet $`(\xi, \partial s \xi, \partial t \xi)` of $`\xi` at $`\zeta`,
  under the *jet coefficient of the transfer* {forward}`TauCeti.ConformalBandChart.transferCoeff`
  ({forward}`TauCeti.ConformalBandChart.jet_smul_comp_bandCoord_chart`). This coefficient is
  $`\beta(\varphi)` times the one for the cutoff $`1`, plus a term that only reads the value of a
  jet and involves the derivative of $`\beta`
  ({forward}`TauCeti.ConformalBandChart.transferCoeff_apply_eq_smul_add`), so where $`\beta` is $`1`
  to first order it is the one for the cutoff $`1`
  ({forward}`TauCeti.ConformalBandChart.transferCoeff_eq_of_eq_one`), and where $`\beta` vanishes to
  first order it vanishes ({forward}`TauCeti.ConformalBandChart.transferCoeff_eq_zero_of_eq_zero`).
  The weight enters it only through the factor $`r \sqrt{\rho}` in front of the value of a jet, and
  the coefficient field of a first-order operator on the conformal jets of $`\rho` only through the
  factor $`\rho^{-1/2}` in front of its zeroth-order part, so their composite does not depend on the
  weight
  ({forward}`TauCeti.ConformalBandChart.firstOrderJetCoeff_smul_comp_transferCoeff_of_mul_sqrt_eq`).
  Its norm is at most $`r \sqrt{\rho} |\beta| + r \|d\beta\| + 2 |\beta|`
  ({forward}`TauCeti.ConformalBandChart.norm_transferCoeff_le`), and where $`r \sqrt{\rho} \ge 1`
  the coefficient for the cutoff $`1` loses at most a factor $`2`
  ({forward}`TauCeti.ConformalBandChart.norm_le_two_mul_norm_transferCoeff_one`).
* *Transfer of $`W^{1,2}`.* If the band coordinates read smooth sections of the cylinder as smooth
  maps away from the center, the transfer of a test section of the cylinder is a test section of
  $`U` ({forward}`TauCeti.ConformalBandChart.transferSection_mem_testSection`). For an essentially
  bounded jet coefficient, its first-order operator followed by the $`L^2` isometry,
  {forward}`TauCeti.ConformalBandChart.transfer`, sends the jet of every test section of the
  cylinder to the conformal jet of its transfer
  ({forward}`TauCeti.ConformalBandChart.transfer_jetLp_ae_eq`). Hence it maps
  $`W^{1,2}(\mathbb{R} \times S^1, V)` into $`W^{1,2}_0(U, V)`
  ({forward}`TauCeti.ConformalBandChart.transfer_mem_H1`), as the bounded operator
  {forward}`TauCeti.ConformalBandChart.transferH1`. The transfer is bounded by any bound of its jet
  coefficient ({forward}`TauCeti.ConformalBandChart.norm_transfer_apply_le`).
* *Operators along the transfer.* A first-order operator on $`U` with an essentially bounded
  coefficient field $`M` on conformal jets, applied after the transfer, is the $`L^2` isometry
  applied after the first-order operator on the strip with coefficient field
  $`\zeta \mapsto M(\varphi(\zeta)) \circ \operatorname{transferCoeff}(\rho, \beta, \zeta)`
  ({forward}`TauCeti.ConformalBandChart.jetOperator_transfer`). Conversely, the operator on $`U`
  applied to an $`L^2` jet and read back along the chart by the inverse isometry is the operator of
  $`M \circ \varphi` on the read jet
  ({forward}`TauCeti.ConformalBandChart.lpEquiv_symm_jetOperator`). Both hold for the $`L^p`
  isometry of any $`L^p` scale
  ({forward}`TauCeti.ConformalBandChart.IsLpScale.jetOperator_lpEquiv_jetOperator`,
  {forward}`TauCeti.ConformalBandChart.IsLpScale.lpEquiv_symm_jetOperator`).

## Main definitions

* {forward}`TauCeti.ConformalBandChart`: a conformal band chart of a domain of the plane.
* {forward}`TauCeti.ConformalBandChart.IsLpScale`: a scale for $`L^p` of a measure on the domain
  along the chart.
* {forward}`TauCeti.ConformalBandChart.IsLpScale.lpEquiv`: the $`L^p` isometry of an $`L^p` scale
  between the strip and the domain.
* {forward}`TauCeti.ConformalBandChart.lpEquiv`: the $`L^2` isometry between the strip and the
  domain.
* {forward}`TauCeti.ConformalBandChart.transferCoeff`: the jet coefficient of the transfer.
* {forward}`TauCeti.ConformalBandChart.transfer`: the transfer of $`L^2` jets along the chart.
* {forward}`TauCeti.ConformalBandChart.transferH1`: the transfer as an operator from $`W^{1,2}` of
  the cylinder to $`W^{1,2}_0(U)`.

## References

* D. McDuff and D. Salamon, _J-holomorphic curves and symplectic topology_, 2nd ed., Section 3.1
  and Appendix B, on Sobolev spaces on punctured Riemann surfaces with cylindrical ends.
-/

public section

noncomputable section

open Set Function Filter MeasureTheory
open scoped ENNReal Topology

namespace TauCeti

/-- A *conformal band chart* of a domain {lean}`U` of the plane $`\mathbb{R} \times \mathbb{R}`: a
$`C^1` map $`\varphi` from the cylinder, of period one in the angular coordinate, whose derivative
at every point is a rotation followed by multiplication by a positive continuous conformal scale
$`r`, and which maps the band $`\mathbb{R} \times [0, 1)` bijectively onto the plane with one point,
the center $`c`, removed, with inverse the band coordinates $`\psi`, which send the center to $`0`.
The domain {lean}`U` has full measure. Since the derivative of $`\varphi` is a rotation followed by
multiplication by $`r`, the Jacobian of $`\varphi` is $`r^2`
({forward}`ConformalBandChart.det_fderiv_chart`). -/
structure ConformalBandChart (U : Set (ℝ × ℝ)) where
  /-- The chart $`\varphi`, from the cylinder to the plane. -/
  chart : ℝ × ℝ → ℝ × ℝ
  /-- The conformal scale $`r = |d\varphi|`. -/
  scale : ℝ × ℝ → ℝ
  /-- The band coordinates $`\psi`, the inverse of the chart on the band
  $`\mathbb{R} \times [0, 1)`. -/
  bandCoord : ℝ × ℝ → ℝ × ℝ
  /-- The center: the point of the plane that the chart misses. -/
  center : ℝ × ℝ
  contDiff_chart : ContDiff ℝ 1 chart
  chart_add_one (s t : ℝ) : chart (s, t + 1) = chart (s, t)
  continuous_scale : Continuous scale
  scale_pos (ζ : ℝ × ℝ) : 0 < scale ζ
  /-- The derivative of the chart along $`(0, 1)` is $`d\varphi(\zeta)(1, 0)` turned by a right
  angle. -/
  fderiv_chart_zero_one (ζ : ℝ × ℝ) : fderiv ℝ chart ζ (0, 1) =
    (-(fderiv ℝ chart ζ (1, 0)).2, (fderiv ℝ chart ζ (1, 0)).1)
  sq_scale (ζ : ℝ × ℝ) :
    scale ζ ^ 2 = (fderiv ℝ chart ζ (1, 0)).1 ^ 2 + (fderiv ℝ chart ζ (1, 0)).2 ^ 2
  chart_ne_center (ζ : ℝ × ℝ) : chart ζ ≠ center
  measurable_bandCoord : Measurable bandCoord
  bandCoord_mem (z : ℝ × ℝ) : bandCoord z ∈ (univ : Set ℝ) ×ˢ Ico (0 : ℝ) 1
  chart_bandCoord {z : ℝ × ℝ} (hz : z ≠ center) : chart (bandCoord z) = z
  bandCoord_chart {ζ : ℝ × ℝ} (hζ : ζ.2 ∈ Ico (0 : ℝ) 1) : bandCoord (chart ζ) = ζ
  /-- The band coordinates of the center, which the chart misses, are normalised to $`0`. -/
  bandCoord_center : bandCoord center = 0
  ae_mem : ∀ᵐ z, z ∈ U

namespace ConformalBandChart

variable {U : Set (ℝ × ℝ)} (Φ : ConformalBandChart U)

/-! ### The chart and its band coordinates -/

theorem continuous_chart : Continuous Φ.chart :=
  Φ.contDiff_chart.continuous

theorem differentiable_chart : Differentiable ℝ Φ.chart :=
  Φ.contDiff_chart.differentiable one_ne_zero

/-- *The Jacobian of a conformal band chart* is the square of its conformal scale: the derivative
$`d\varphi(\zeta)` has the matrix $`[[a, -b], [b, a]]` for $`(a, b) = d\varphi(\zeta)(1, 0)`, and
$`r^2 = a^2 + b^2`. -/
theorem det_fderiv_chart (ζ : ℝ × ℝ) : (fderiv ℝ Φ.chart ζ).det = Φ.scale ζ ^ 2 := by
  rw [ContinuousLinearMap.det, LinearMap.det_finTwoProd, ContinuousLinearMap.coe_coe,
    Φ.fderiv_chart_zero_one, Φ.sq_scale]
  ring

/-- Each component of $`d\varphi(\zeta)(1, 0)` is at most the conformal scale in absolute value. -/
theorem abs_fst_fderiv_chart_le (ζ : ℝ × ℝ) : |(fderiv ℝ Φ.chart ζ (1, 0)).1| ≤ Φ.scale ζ :=
  abs_le_of_sq_le_sq ((le_add_of_nonneg_right (sq_nonneg _)).trans_eq (Φ.sq_scale ζ).symm)
    (Φ.scale_pos ζ).le

/-- Each component of $`d\varphi(\zeta)(1, 0)` is at most the conformal scale in absolute value. -/
theorem abs_snd_fderiv_chart_le (ζ : ℝ × ℝ) : |(fderiv ℝ Φ.chart ζ (1, 0)).2| ≤ Φ.scale ζ :=
  abs_le_of_sq_le_sq ((le_add_of_nonneg_left (sq_nonneg _)).trans_eq (Φ.sq_scale ζ).symm)
    (Φ.scale_pos ζ).le

/-- The derivative of the chart sends $`(1, 0)` to a vector of norm at most the conformal scale. -/
theorem norm_fderiv_chart_apply_one_zero_le (ζ : ℝ × ℝ) :
    ‖fderiv ℝ Φ.chart ζ (1, 0)‖ ≤ Φ.scale ζ := by
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  exact max_le (Φ.abs_fst_fderiv_chart_le ζ) (Φ.abs_snd_fderiv_chart_le ζ)

/-- The derivative of the chart sends $`(0, 1)` to a vector of norm at most the conformal scale. -/
theorem norm_fderiv_chart_apply_zero_one_le (ζ : ℝ × ℝ) :
    ‖fderiv ℝ Φ.chart ζ (0, 1)‖ ≤ Φ.scale ζ := by
  rw [Φ.fderiv_chart_zero_one, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg]
  exact max_le (Φ.abs_snd_fderiv_chart_le ζ) (Φ.abs_fst_fderiv_chart_le ζ)

/-- *The derivative of the chart has norm at most twice its conformal scale.* -/
theorem norm_fderiv_chart_le (ζ : ℝ × ℝ) : ‖fderiv ℝ Φ.chart ζ‖ ≤ 2 * Φ.scale ζ := by
  have hr := (Φ.scale_pos ζ).le
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦ ?_
  have hy : fderiv ℝ Φ.chart ζ y =
      y.1 • fderiv ℝ Φ.chart ζ (1, 0) + y.2 • fderiv ℝ Φ.chart ζ (0, 1) := by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    ext <;> simp
  have h10 := Φ.norm_fderiv_chart_apply_one_zero_le ζ
  have h01 := Φ.norm_fderiv_chart_apply_zero_one_le ζ
  have hy1 : ‖y.1‖ ≤ ‖y‖ := norm_fst_le y
  have hy2 : ‖y.2‖ ≤ ‖y‖ := norm_snd_le y
  rw [hy]
  calc ‖y.1 • fderiv ℝ Φ.chart ζ (1, 0) + y.2 • fderiv ℝ Φ.chart ζ (0, 1)‖ ≤
        ‖y.1‖ * Φ.scale ζ + ‖y.2‖ * Φ.scale ζ := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [norm_smul] <;> gcongr
    _ ≤ 2 * Φ.scale ζ * ‖y‖ := by nlinarith

/-- *The derivative of the chart is onto, with a bounded inverse along $`(0, 1)`.* It is
multiplication by $`a + i b`, of modulus the conformal scale $`r`: it sends the vector
$`(b, a) / r^2`, of norm at most $`1 / r`, to $`(0, 1)`. -/
theorem exists_fderiv_chart_eq_zero_one (ζ : ℝ × ℝ) :
    ∃ y : ℝ × ℝ, fderiv ℝ Φ.chart ζ y = (0, 1) ∧ ‖y‖ ≤ (Φ.scale ζ)⁻¹ := by
  set a := (fderiv ℝ Φ.chart ζ (1, 0)).1
  set b := (fderiv ℝ Φ.chart ζ (1, 0)).2
  set r := Φ.scale ζ
  have hr : 0 < r := Φ.scale_pos ζ
  have hab : a ^ 2 + b ^ 2 = r ^ 2 := (Φ.sq_scale ζ).symm
  refine ⟨(r ^ 2)⁻¹ • (b, a), ?_, ?_⟩
  · have hsplit : ((r ^ 2)⁻¹ • (b, a) : ℝ × ℝ) =
        ((r ^ 2)⁻¹ * b) • ((1 : ℝ), (0 : ℝ)) + ((r ^ 2)⁻¹ * a) • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    rw [hsplit, map_add, map_smul, map_smul, Φ.fderiv_chart_zero_one]
    ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      ring
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      field_simp
      linarith
  · -- `(b, a)` has the norm of the image `(-b, a)` of `(0, 1)`.
    have hmax : ‖((b, a) : ℝ × ℝ)‖ ≤ r := by
      have h := Φ.norm_fderiv_chart_apply_zero_one_le ζ
      rw [Φ.fderiv_chart_zero_one, Prod.norm_def, norm_neg] at h
      rw [Prod.norm_def]
      exact h
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    calc (r ^ 2)⁻¹ * ‖((b, a) : ℝ × ℝ)‖ ≤ (r ^ 2)⁻¹ * r := by gcongr
      _ = r⁻¹ := by field_simp

/-- *The derivative of the chart has a bounded inverse along $`(1, 0)`.* It is multiplication by
$`a + i b`, so it commutes with the rotation $`(u, v) \mapsto (v, -u)`: the rotation of the preimage
$`y` of $`(0, 1)` from {name}`TauCeti.ConformalBandChart.exists_fderiv_chart_eq_zero_one`, of the
same norm, is a preimage of $`(1, 0)`. -/
theorem exists_fderiv_chart_eq_one_zero (ζ : ℝ × ℝ) :
    ∃ y : ℝ × ℝ, fderiv ℝ Φ.chart ζ y = (1, 0) ∧ ‖y‖ ≤ (Φ.scale ζ)⁻¹ := by
  obtain ⟨y, hy, hyr⟩ := Φ.exists_fderiv_chart_eq_zero_one ζ
  refine ⟨(y.2, -y.1), ?_, ?_⟩
  · have hsplit (u : ℝ × ℝ) : u = u.1 • ((1 : ℝ), (0 : ℝ)) + u.2 • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    rw [hsplit y, map_add, map_smul, map_smul, Φ.fderiv_chart_zero_one] at hy
    rw [hsplit (y.2, -y.1), map_add, map_smul, map_smul, Φ.fderiv_chart_zero_one]
    obtain ⟨hy₁, hy₂⟩ := Prod.ext_iff.1 hy
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hy₁ hy₂
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
      linarith
  · rwa [Prod.norm_def, norm_neg, max_comm, ← Prod.norm_def]

/-- *The derivative of the chart is onto, with a bounded inverse.* Every vector {lean}`e` is the
image under $`d\varphi(\zeta)` of a vector of norm at most $`2 \|e\| / r(\zeta)`: combine the
preimages of $`(1, 0)` and $`(0, 1)`. -/
theorem exists_fderiv_chart_eq (ζ e : ℝ × ℝ) :
    ∃ y : ℝ × ℝ, fderiv ℝ Φ.chart ζ y = e ∧ ‖y‖ ≤ 2 * ‖e‖ / Φ.scale ζ := by
  have hr := Φ.scale_pos ζ
  obtain ⟨y₁, hy₁, hy₁r⟩ := Φ.exists_fderiv_chart_eq_one_zero ζ
  obtain ⟨y₂, hy₂, hy₂r⟩ := Φ.exists_fderiv_chart_eq_zero_one ζ
  refine ⟨e.1 • y₁ + e.2 • y₂, ?_, ?_⟩
  · rw [map_add, map_smul, map_smul, hy₁, hy₂]
    ext <;> simp
  · calc ‖e.1 • y₁ + e.2 • y₂‖ ≤ ‖e.1‖ * (Φ.scale ζ)⁻¹ + ‖e.2‖ * (Φ.scale ζ)⁻¹ := by
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [norm_smul] <;> gcongr
      _ ≤ ‖e‖ * (Φ.scale ζ)⁻¹ + ‖e‖ * (Φ.scale ζ)⁻¹ := by
          gcongr
          exacts [norm_fst_le e, norm_snd_le e]
      _ = 2 * ‖e‖ / Φ.scale ζ := by ring

/-- *An upper bound on the weighted conformal scale.* If the area factor $`\rho r(\zeta)^2` of a
metric $`\rho (ds^2 + dt^2)` read in the chart is at most $`c^2`, with $`c \ge 0`, then its weighted
conformal scale $`r(\zeta) \sqrt{\rho}` is at most {lean}`c`. -/
theorem scale_mul_sqrt_le_of_mul_sq_le {ζ : ℝ × ℝ} {ρ c : ℝ} (hc : 0 ≤ c)
    (h : ρ * Φ.scale ζ ^ 2 ≤ c ^ 2) : Φ.scale ζ * √ρ ≤ c :=
  calc Φ.scale ζ * √ρ = √(ρ * Φ.scale ζ ^ 2) := by
        rw [Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (Φ.scale_pos ζ).le, mul_comm]
    _ ≤ √(c ^ 2) := Real.sqrt_le_sqrt h
    _ = c := Real.sqrt_sq hc

/-- *An upper bound on the area factor.* If the weighted conformal scale $`r(\zeta) \sqrt{\rho}` of
a metric $`\rho (ds^2 + dt^2)` read in the chart is at most {lean}`c`, then its area factor
$`\rho r(\zeta)^2` is at most $`c^2`. This is the converse of
{name}`scale_mul_sqrt_le_of_mul_sq_le`. -/
theorem mul_sq_scale_le_sq_of_scale_mul_sqrt_le {ζ : ℝ × ℝ} {ρ c : ℝ}
    (h : Φ.scale ζ * √ρ ≤ c) : ρ * Φ.scale ζ ^ 2 ≤ c ^ 2 := by
  rcases le_or_gt 0 ρ with hρ | hρ
  · calc ρ * Φ.scale ζ ^ 2 = (Φ.scale ζ * √ρ) ^ 2 := by rw [mul_pow, Real.sq_sqrt hρ, mul_comm]
      _ ≤ c ^ 2 := pow_le_pow_left₀ (mul_nonneg (Φ.scale_pos ζ).le (Real.sqrt_nonneg _)) h 2
  · exact (mul_nonpos_of_nonpos_of_nonneg hρ.le (sq_nonneg _)).trans (sq_nonneg c)

section Weighted

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- *The weighted $`t`-derivative is bounded by the derivative in the chart.* For $`a \ge 0`, the
derivative of any map {lean}`w` at $`\varphi(\zeta)` in the direction $`(0, 1)`, divided by
{lean}`a`, is at most the derivative of $`w \circ \varphi` at {lean}`ζ` divided by $`r(\zeta) a`.
For a weight $`\rho` on the domain and $`a = \sqrt{\rho}(\varphi(\zeta))`, the left side is the
derivative along $`(0, 1)` in the metric $`\rho (ds^2 + dt^2)`. -/
theorem norm_inv_smul_fderiv_apply_le_norm_fderiv_comp_chart_div (w : ℝ × ℝ → V) (ζ : ℝ × ℝ)
    {a : ℝ} (ha : 0 ≤ a) :
    ‖a⁻¹ • fderiv ℝ w (Φ.chart ζ) (0, 1)‖ ≤
      ‖fderiv ℝ (w ∘ Φ.chart) ζ‖ / (Φ.scale ζ * a) := by
  by_cases hw : DifferentiableAt ℝ w (Φ.chart ζ)
  swap
  · rw [fderiv_zero_of_not_differentiableAt hw, zero_apply, smul_zero, norm_zero]
    have := Φ.scale_pos ζ
    positivity
  obtain ⟨y, hy, hyr⟩ := Φ.exists_fderiv_chart_eq_zero_one ζ
  have heq : fderiv ℝ w (Φ.chart ζ) (0, 1) = fderiv ℝ (w ∘ Φ.chart) ζ y := by
    rw [fderiv_comp ζ hw (Φ.differentiable_chart ζ), ContinuousLinearMap.comp_apply, hy]
  rw [heq, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ha), div_eq_mul_inv, mul_inv]
  calc a⁻¹ * ‖fderiv ℝ (w ∘ Φ.chart) ζ y‖ ≤
      a⁻¹ * (‖fderiv ℝ (w ∘ Φ.chart) ζ‖ * (Φ.scale ζ)⁻¹) := by
        gcongr
        exact (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr)
    _ = ‖fderiv ℝ (w ∘ Φ.chart) ζ‖ * ((Φ.scale ζ)⁻¹ * a⁻¹) := by ring

/-- *The derivative in the chart is bounded by the weighted derivative.* For $`a > 0`, if the
derivative of {lean}`w` at $`\varphi(\zeta)` divided by {lean}`a` is at most {lean}`B`, then the
derivative of $`w \circ \varphi` at {lean}`ζ` is at most $`2 B r(\zeta) a`. For a weight $`\rho` on
the domain and $`a = \sqrt{\rho}(\varphi(\zeta))`, the hypothesis bounds the derivative of {lean}`w`
in the metric $`\rho (ds^2 + dt^2)`. -/
theorem norm_fderiv_comp_chart_le {w : ℝ × ℝ → V} {ζ : ℝ × ℝ}
    (hw : DifferentiableAt ℝ w (Φ.chart ζ)) {a B : ℝ} (ha : 0 < a)
    (hB : ‖a⁻¹ • fderiv ℝ w (Φ.chart ζ)‖ ≤ B) :
    ‖fderiv ℝ (w ∘ Φ.chart) ζ‖ ≤ 2 * B * (Φ.scale ζ * a) := by
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ha.le), inv_mul_le_iff₀ ha] at hB
  rw [fderiv_comp ζ hw (Φ.differentiable_chart ζ)]
  calc ‖(fderiv ℝ w (Φ.chart ζ)).comp (fderiv ℝ Φ.chart ζ)‖ ≤
        ‖fderiv ℝ w (Φ.chart ζ)‖ * ‖fderiv ℝ Φ.chart ζ‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (a * B) * (2 * Φ.scale ζ) :=
        mul_le_mul hB (Φ.norm_fderiv_chart_le ζ) (norm_nonneg _) ((norm_nonneg _).trans hB)
    _ = 2 * B * (Φ.scale ζ * a) := by ring

/-- *The derivative is bounded by the derivative in the chart.* The derivative of a map {lean}`w`
differentiable at $`\varphi(\zeta)` is at most twice the derivative of $`w \circ \varphi` at
{lean}`ζ` divided by the conformal scale $`r(\zeta)`: every vector $`v` is the image under
$`d\varphi(\zeta)` of a vector of norm at most $`2 \|v\| / r(\zeta)`. -/
theorem norm_fderiv_le_two_mul_norm_fderiv_comp_chart_div {w : ℝ × ℝ → V} {ζ : ℝ × ℝ}
    (hw : DifferentiableAt ℝ w (Φ.chart ζ)) :
    ‖fderiv ℝ w (Φ.chart ζ)‖ ≤ 2 * ‖fderiv ℝ (w ∘ Φ.chart) ζ‖ / Φ.scale ζ := by
  have hr := Φ.scale_pos ζ
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  obtain ⟨y, hy, hyr⟩ := Φ.exists_fderiv_chart_eq ζ v
  calc ‖fderiv ℝ w (Φ.chart ζ) v‖ = ‖fderiv ℝ (w ∘ Φ.chart) ζ y‖ := by
        rw [← hy, ← ContinuousLinearMap.comp_apply, ← fderiv_comp ζ hw (Φ.differentiable_chart ζ)]
    _ ≤ ‖fderiv ℝ (w ∘ Φ.chart) ζ‖ * ‖y‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖fderiv ℝ (w ∘ Φ.chart) ζ‖ * (2 * ‖v‖ / Φ.scale ζ) := by gcongr
    _ = 2 * ‖fderiv ℝ (w ∘ Φ.chart) ζ‖ / Φ.scale ζ * ‖v‖ := by ring

end Weighted

/-- A map of period one in the angular coordinate, read in the band coordinates and then in the
chart, is the map itself. -/
theorem apply_bandCoord_chart {α : Type*} {ξ : ℝ × ℝ → α} (hξp : ∀ s t, ξ (s, t + 1) = ξ (s, t))
    (ζ : ℝ × ℝ) : ξ (Φ.bandCoord (Φ.chart ζ)) = ξ ζ := by
  obtain ⟨s, t⟩ := ζ
  have hφ : Φ.chart (s, Int.fract t) = Φ.chart (s, t) :=
    Periodic.apply_fract (f := fun t ↦ Φ.chart (s, t)) (fun t ↦ Φ.chart_add_one s t) t
  rw [← hφ, Φ.bandCoord_chart ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩]
  exact Periodic.apply_fract (f := fun t ↦ ξ (s, t)) (fun t ↦ hξp s t) t

/-- A map of period one in the angular coordinate, read in the band coordinates and then in the
chart, is the map itself. -/
theorem comp_bandCoord_comp_chart {α : Type*} {ξ : ℝ × ℝ → α}
    (hξp : ∀ s t, ξ (s, t + 1) = ξ (s, t)) : (ξ ∘ Φ.bandCoord) ∘ Φ.chart = ξ :=
  funext (Φ.apply_bandCoord_chart hξp)

/-- The band coordinates recover the height of a point of the cylinder from its image under the
chart. -/
@[simp]
theorem fst_bandCoord_chart (ζ : ℝ × ℝ) : (Φ.bandCoord (Φ.chart ζ)).1 = ζ.1 :=
  Φ.apply_bandCoord_chart (ξ := Prod.fst) (fun _ _ ↦ rfl) ζ

/-- The part of {lean}`U` beyond the height {lean}`R` of the chart, the points whose first band
coordinate is at least {lean}`R`, is measurable. -/
theorem measurableSet_le_fst_bandCoord (R : ℝ) :
    MeasurableSet {z : ℝ × ℝ | R ≤ (Φ.bandCoord z).1} :=
  measurableSet_le measurable_const Φ.measurable_bandCoord.fst

/-- The chart is injective on the band $`\mathbb{R} \times [0, 1)`. -/
theorem injOn_chart : InjOn Φ.chart ((univ : Set ℝ) ×ˢ Ico (0 : ℝ) 1) := fun ζ hζ η hη h ↦ by
  rw [← Φ.bandCoord_chart hζ.2, h, Φ.bandCoord_chart hη.2]

/-- The chart maps the band $`\mathbb{R} \times [0, 1)` onto the plane with the center removed. -/
theorem image_chart : Φ.chart '' ((univ : Set ℝ) ×ˢ Ico (0 : ℝ) 1) = {z | z ≠ Φ.center} :=
  Set.ext fun z ↦ ⟨fun ⟨ζ, _, hζ⟩ ↦ hζ ▸ Φ.chart_ne_center ζ,
    fun hz ↦ ⟨Φ.bandCoord z, Φ.bandCoord_mem z, Φ.chart_bandCoord hz⟩⟩

/-! ### The change of variables along the chart -/

/-- Lebesgue measure on {lean}`U` is Lebesgue measure on the plane with the center removed. -/
theorem volume_restrict_eq : volume.restrict U = volume.restrict {z | z ≠ Φ.center} := by
  have := Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)
  rw [Measure.restrict_eq_self_of_ae_mem Φ.ae_mem,
    Measure.restrict_eq_self_of_ae_mem (Measure.ae_ne volume Φ.center)]

/-- Almost every point of {lean}`U` is not the center. -/
theorem ae_ne_center : ∀ᵐ z ∂(volume.restrict U), z ≠ Φ.center := by
  rw [Φ.volume_restrict_eq]
  exact ae_restrict_mem (isOpen_ne_fun continuous_id continuous_const).measurableSet

/-- *Change of variables along a conformal band chart.* The integral of a function over {lean}`U` is
the integral over the strip $`\mathbb{R} \times [0, 1]` of the function read in the chart
$`\varphi`, times the Jacobian $`r^2` of $`\varphi`. -/
theorem lintegral_eq (G : ℝ × ℝ → ℝ≥0∞) :
    ∫⁻ z in U, G z =
      ∫⁻ ζ, ENNReal.ofReal (Φ.scale ζ ^ 2) * G (Φ.chart ζ) ∂StripSobolev.stripMeasure := by
  have := Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)
  rw [Φ.volume_restrict_eq, ← Φ.image_chart,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
      (MeasurableSet.univ.prod measurableSet_Ico)
      (fun ζ _ ↦ (Φ.differentiable_chart ζ).hasFDerivAt.hasFDerivWithinAt) Φ.injOn_chart,
    StripSobolev.stripMeasure_eq_restrict_univ_prod_Ico]
  refine lintegral_congr fun ζ ↦ ?_
  rw [Φ.det_fderiv_chart, abs_of_pos (pow_pos (Φ.scale_pos ζ) 2)]

/-- The chart is quasi-measure-preserving from the strip to {lean}`U`. -/
theorem quasiMeasurePreserving_chart :
    QuasiMeasurePreserving Φ.chart StripSobolev.stripMeasure (volume.restrict U) := by
  have hm : Measurable Φ.chart := Φ.continuous_chart.measurable
  refine ⟨hm.aemeasurable, Measure.AbsolutelyContinuous.mk fun A hA h0 ↦ ?_⟩
  rw [Measure.map_apply hm hA]
  have h := Φ.lintegral_eq (A.indicator 1)
  rw [lintegral_indicator_one hA, h0] at h
  have hmeas : Measurable fun ζ ↦ ENNReal.ofReal (Φ.scale ζ ^ 2) * A.indicator 1 (Φ.chart ζ) :=
    (ENNReal.measurable_ofReal.comp (Φ.continuous_scale.pow 2).measurable).mul
      ((measurable_one.indicator hA).comp hm)
  refine measure_eq_zero_iff_ae_notMem.2 (((lintegral_eq_zero_iff hmeas).1 h.symm).mono
    fun ζ hζ hζA ↦ ?_)
  rw [Pi.zero_apply, mul_eq_zero, ENNReal.ofReal_eq_zero,
    indicator_of_mem (mem_preimage.1 hζA), Pi.one_apply] at hζ
  exact hζ.elim (pow_pos (Φ.scale_pos ζ) 2).not_ge one_ne_zero

/-- The band coordinates are quasi-measure-preserving from {lean}`U` to the strip. -/
theorem quasiMeasurePreserving_bandCoord :
    QuasiMeasurePreserving Φ.bandCoord (volume.restrict U) StripSobolev.stripMeasure := by
  have := Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)
  refine ⟨Φ.measurable_bandCoord.aemeasurable, Measure.AbsolutelyContinuous.mk fun A hA h0 ↦ ?_⟩
  rw [Measure.map_apply Φ.measurable_bandCoord hA, Measure.restrict_eq_self_of_ae_mem Φ.ae_mem]
  set B : Set (ℝ × ℝ) := (univ : Set ℝ) ×ˢ Ico (0 : ℝ) 1
  have hAB : volume (A ∩ B) = 0 := by
    rw [StripSobolev.stripMeasure_eq_restrict_univ_prod_Ico, Measure.restrict_apply hA] at h0
    exact h0
  have himage : volume (Φ.chart '' (A ∩ B)) = 0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      (fun ζ _ ↦ (Φ.differentiable_chart ζ).differentiableWithinAt) hAB
  refine measure_mono_null (t := Φ.chart '' (A ∩ B) ∪ {Φ.center}) (fun z hz ↦ ?_)
    (measure_union_null himage (measure_singleton _))
  by_cases hzc : z = Φ.center
  · exact Or.inr hzc
  · exact Or.inl ⟨Φ.bandCoord z, ⟨hz, Φ.bandCoord_mem z⟩, Φ.chart_bandCoord hzc⟩

/-! ### $`L^p` isometries between the strip and the domain -/

section Lp

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- A *scale for $`L^p` along a conformal band chart*, for a measure {lean}`μ` on {lean}`U` and an
exponent $`0 < p < \infty`: an almost everywhere measurable and nonzero function {lean}`a` on the
strip such that the integral for {lean}`μ` is the integral on the strip, with the density $`|a|^p`,
of the integrand read in the chart. The measure {lean}`μ` is absolutely continuous for Lebesgue
measure on {lean}`U`, and the chart is quasi-measure-preserving from the strip to {lean}`μ`. Then
$`h \mapsto (h / a) \circ \psi` is a linear isometric equivalence from $`L^p` of the strip onto
$`L^p(U, \mu)` ({forward}`ConformalBandChart.IsLpScale.lpEquiv`). The conformal scale is a scale for
$`L^2` and Lebesgue measure on {lean}`U` ({forward}`ConformalBandChart.isLpScale_scale`). -/
structure IsLpScale (μ : Measure (ℝ × ℝ)) (p : ℝ≥0∞) (a : ℝ × ℝ → ℝ) : Prop where
  ne_zero : p ≠ 0
  ne_top : p ≠ ∞
  absolutelyContinuous : μ ≪ volume.restrict U
  quasiMeasurePreserving_chart : QuasiMeasurePreserving Φ.chart StripSobolev.stripMeasure μ
  aemeasurable : AEMeasurable a StripSobolev.stripMeasure
  ae_ne_zero : ∀ᵐ ζ ∂StripSobolev.stripMeasure, a ζ ≠ 0
  lintegral_eq (G : ℝ × ℝ → ℝ≥0∞) :
    ∫⁻ z, G z ∂μ = ∫⁻ ζ, ‖a ζ‖ₑ ^ p.toReal * G (Φ.chart ζ) ∂StripSobolev.stripMeasure

namespace IsLpScale

variable {Φ} {μ : Measure (ℝ × ℝ)} {p : ℝ≥0∞} {a : ℝ × ℝ → ℝ} (ha : Φ.IsLpScale μ p a)
include ha

/-- The band coordinates are quasi-measure-preserving from {lean}`U`, with the measure of an $`L^p`
scale, to the strip. -/
theorem quasiMeasurePreserving_bandCoord :
    QuasiMeasurePreserving Φ.bandCoord μ StripSobolev.stripMeasure :=
  Φ.quasiMeasurePreserving_bandCoord.mono_left ha.absolutelyContinuous

/-- Almost every point of {lean}`U` is not the center, for the measure of an $`L^p` scale. -/
theorem ae_ne_center : ∀ᵐ z ∂μ, z ≠ Φ.center :=
  ha.absolutelyContinuous.ae_le Φ.ae_ne_center

/-- Reading a function on {lean}`U` in the chart and multiplying by an $`L^p` scale carries its
$`L^p(\mu)` norm to its $`L^p` norm on the strip. -/
theorem eLpNorm_smul_comp_chart {g : ℝ × ℝ → W} (hg : AEStronglyMeasurable g μ) :
    eLpNorm (fun ζ ↦ a ζ • g (Φ.chart ζ)) p StripSobolev.stripMeasure = eLpNorm g p μ := by
  have hm : AEStronglyMeasurable (fun ζ ↦ a ζ • g (Φ.chart ζ)) StripSobolev.stripMeasure :=
    ha.aemeasurable.aestronglyMeasurable.smul
      (hg.comp_quasiMeasurePreserving ha.quasiMeasurePreserving_chart)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal ha.ne_zero ha.ne_top hm,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal ha.ne_zero ha.ne_top hg, ha.lintegral_eq]
  congr 1
  refine lintegral_congr fun ζ ↦ ?_
  rw [eNorm_smul, ENNReal.mul_rpow_of_nonneg _ _ ENNReal.toReal_nonneg]

/-- Reading a function on the strip in the band coordinates and dividing by an $`L^p` scale carries
its $`L^p` norm on the strip to its $`L^p(\mu)` norm. -/
theorem eLpNorm_inv_smul_comp_bandCoord {h : ℝ × ℝ → W}
    (hh : AEStronglyMeasurable h StripSobolev.stripMeasure) :
    eLpNorm (fun z ↦ (a (Φ.bandCoord z))⁻¹ • h (Φ.bandCoord z)) p μ =
      eLpNorm h p StripSobolev.stripMeasure := by
  have hm : AEStronglyMeasurable (fun z ↦ (a (Φ.bandCoord z))⁻¹ • h (Φ.bandCoord z)) μ :=
    (ha.aemeasurable.comp_quasiMeasurePreserving
      ha.quasiMeasurePreserving_bandCoord).inv.aestronglyMeasurable.smul
      (hh.comp_quasiMeasurePreserving ha.quasiMeasurePreserving_bandCoord)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal ha.ne_zero ha.ne_top hm,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal ha.ne_zero ha.ne_top hh, ha.lintegral_eq]
  congr 1
  refine lintegral_congr_ae ?_
  filter_upwards [ha.ae_ne_zero, StripSobolev.ae_mem_openStrip] with ζ hζ hζI
  rw [Φ.bandCoord_chart (Ioo_subset_Ico_self hζI.2),
    ← ENNReal.mul_rpow_of_nonneg _ _ ENNReal.toReal_nonneg, ← eNorm_smul, smul_inv_smul₀ hζ]

/-- Reading an $`L^p(\mu)` function on {lean}`U` in the chart and multiplying by an $`L^p` scale
gives an $`L^p` function on the strip. -/
theorem memLp_smul_comp_chart {g : ℝ × ℝ → W} (hg : MemLp g p μ) :
    MemLp (fun ζ ↦ a ζ • g (Φ.chart ζ)) p StripSobolev.stripMeasure := by
  rw [memLp_iff_eLpNorm_of_ne_zero ha.ne_zero, ha.eLpNorm_smul_comp_chart hg.aestronglyMeasurable]
  exact hg.eLpNorm_lt_top

/-- Reading an $`L^p` function on the strip in the band coordinates and dividing by an $`L^p` scale
gives an $`L^p(\mu)` function on {lean}`U`. -/
theorem memLp_inv_smul_comp_bandCoord {h : ℝ × ℝ → W} (hh : MemLp h p StripSobolev.stripMeasure) :
    MemLp (fun z ↦ (a (Φ.bandCoord z))⁻¹ • h (Φ.bandCoord z)) p μ := by
  rw [memLp_iff_eLpNorm_of_ne_zero ha.ne_zero,
    ha.eLpNorm_inv_smul_comp_bandCoord hh.aestronglyMeasurable]
  exact hh.eLpNorm_lt_top

variable [Fact (1 ≤ p)]

/-- Reading an $`L^p(\mu)` function on {lean}`U` in the chart, multiplied by an $`L^p` scale, as a
linear isometry into $`L^p` of the strip. Its inverse is
{forward}`ConformalBandChart.IsLpScale.lpEquiv`. -/
private def pullLp : Lp W p μ →ₗᵢ[ℝ] Lp W p StripSobolev.stripMeasure where
  toFun g := (ha.memLp_smul_comp_chart (Lp.memLp g)).toLp _
  map_add' g h := by
    refine Lp.ext ?_
    filter_upwards [MemLp.coeFn_toLp (ha.memLp_smul_comp_chart (Lp.memLp (g + h))),
      Lp.coeFn_add ((ha.memLp_smul_comp_chart (Lp.memLp g)).toLp _)
        ((ha.memLp_smul_comp_chart (Lp.memLp h)).toLp _),
      MemLp.coeFn_toLp (ha.memLp_smul_comp_chart (Lp.memLp g)),
      MemLp.coeFn_toLp (ha.memLp_smul_comp_chart (Lp.memLp h)),
      ha.quasiMeasurePreserving_chart.ae (Lp.coeFn_add g h)] with ζ h₁ h₂ h₃ h₄ h₅
    rw [h₁, h₂, Pi.add_apply, h₃, h₄, h₅, Pi.add_apply, smul_add]
  map_smul' c g := by
    refine Lp.ext ?_
    filter_upwards [MemLp.coeFn_toLp (ha.memLp_smul_comp_chart (Lp.memLp (c • g))),
      Lp.coeFn_smul c ((ha.memLp_smul_comp_chart (Lp.memLp g)).toLp _),
      MemLp.coeFn_toLp (ha.memLp_smul_comp_chart (Lp.memLp g)),
      ha.quasiMeasurePreserving_chart.ae (Lp.coeFn_smul c g)] with ζ h₁ h₂ h₃ h₄
    rw [RingHom.id_apply, h₂, h₁, Pi.smul_apply, h₃, h₄, Pi.smul_apply, smul_comm]
  norm_map' g := by
    rw [LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_toLp,
      ha.eLpNorm_smul_comp_chart (Lp.aestronglyMeasurable g), Lp.norm_def]

private theorem coeFn_pullLp (g : Lp W p μ) :
    ha.pullLp g =ᵐ[StripSobolev.stripMeasure] fun ζ ↦ a ζ • g (Φ.chart ζ) :=
  MemLp.coeFn_toLp (ha.memLp_smul_comp_chart (Lp.memLp g))

private theorem pullLp_toLp (h : Lp W p StripSobolev.stripMeasure) :
    ha.pullLp ((ha.memLp_inv_smul_comp_bandCoord (Lp.memLp h)).toLp _) = h := by
  refine Lp.ext ?_
  filter_upwards [ha.coeFn_pullLp ((ha.memLp_inv_smul_comp_bandCoord (Lp.memLp h)).toLp _),
    ha.quasiMeasurePreserving_chart.ae
      (MemLp.coeFn_toLp (ha.memLp_inv_smul_comp_bandCoord (Lp.memLp h))),
    ha.ae_ne_zero, StripSobolev.ae_mem_openStrip] with ζ h₁ h₂ hζ hζI
  rw [h₁, h₂, Φ.bandCoord_chart (Ioo_subset_Ico_self hζI.2), smul_inv_smul₀ hζ]

/-- *The $`L^p` isometry of an $`L^p` scale along a conformal band chart.* For $`1 \le p < \infty`
and an $`L^p` scale {lean}`a` for the measure {lean}`μ` on {lean}`U`, the chart $`\varphi`
identifies $`L^p` of the strip $`\mathbb{R} \times [0, 1]` isometrically with $`L^p(U, \mu)`: a
function $`h` on the strip goes to $`z \mapsto h(\zeta) / a(\zeta)` for the band coordinates
$`\zeta` of $`z` ({forward}`ConformalBandChart.IsLpScale.coeFn_lpEquiv`), and the inverse multiplies
a function on {lean}`U` read in the chart by {lean}`a`
({forward}`ConformalBandChart.IsLpScale.coeFn_lpEquiv_symm`). -/
def lpEquiv : Lp W p StripSobolev.stripMeasure ≃ₗᵢ[ℝ] Lp W p μ :=
  (LinearIsometryEquiv.ofSurjective ha.pullLp fun h ↦ ⟨_, ha.pullLp_toLp h⟩).symm

/-- The inverse of the $`L^p` isometry of an $`L^p` scale reads a function on {lean}`U` in the chart
and multiplies it by the scale. -/
theorem coeFn_lpEquiv_symm (g : Lp W p μ) :
    ha.lpEquiv.symm g =ᵐ[StripSobolev.stripMeasure] fun ζ ↦ a ζ • g (Φ.chart ζ) := by
  rw [lpEquiv, LinearIsometryEquiv.symm_symm]
  exact ha.coeFn_pullLp g

/-- The $`L^p` isometry of an $`L^p` scale reads a function on the strip in the band coordinates and
divides it by the scale. -/
theorem coeFn_lpEquiv (h : Lp W p StripSobolev.stripMeasure) :
    ha.lpEquiv h =ᵐ[μ] fun z ↦ (a (Φ.bandCoord z))⁻¹ • h (Φ.bandCoord z) := by
  have heq : ha.lpEquiv h = (ha.memLp_inv_smul_comp_bandCoord (Lp.memLp h)).toLp _ := by
    refine ha.lpEquiv.symm.injective ?_
    rw [LinearIsometryEquiv.symm_apply_apply, lpEquiv, LinearIsometryEquiv.symm_symm]
    exact (ha.pullLp_toLp h).symm
  rw [heq]
  exact MemLp.coeFn_toLp _

section JetOperator

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A first-order operator on the strip with an essentially bounded coefficient field {lean}`N`,
followed by the $`L^p` isometry of an $`L^p` scale, reads its argument in the band coordinates. -/
theorem coeFn_lpEquiv_jetOperator {N : ℝ × ℝ → V × V × V →L[ℝ] W}
    (hN : MemLp N ∞ StripSobolev.stripMeasure) (f : Lp (V × V × V) p StripSobolev.stripMeasure) :
    ha.lpEquiv (jetOperator p StripSobolev.stripMeasure N f) =ᵐ[μ]
      fun z ↦ (a (Φ.bandCoord z))⁻¹ • N (Φ.bandCoord z) (f (Φ.bandCoord z)) := by
  filter_upwards [ha.coeFn_lpEquiv (jetOperator p StripSobolev.stripMeasure N f),
    ha.quasiMeasurePreserving_bandCoord.ae (coeFn_jetOperator hN f)] with z h₁ h₂
  rw [h₁, h₂]

/-- *First-order operators read along the $`L^p` isometry of an $`L^p` scale.* A first-order
operator on {lean}`U` with a coefficient field {lean}`M` essentially bounded for {lean}`μ`, applied
after the $`L^p` isometry to the value of a first-order operator on the strip with an essentially
bounded coefficient field {lean}`N`, is the $`L^p` isometry applied to the first-order operator on
the strip whose coefficient field at $`\zeta` is $`M(\varphi(\zeta))` composed with $`N(\zeta)`. -/
theorem jetOperator_lpEquiv_jetOperator {N : ℝ × ℝ → V × V × V →L[ℝ] V × V × V}
    (hN : MemLp N ∞ StripSobolev.stripMeasure) {M : ℝ × ℝ → V × V × V →L[ℝ] W}
    (hM : MemLp M ∞ μ) (f : Lp (V × V × V) p StripSobolev.stripMeasure) :
    jetOperator p μ M (ha.lpEquiv (jetOperator p StripSobolev.stripMeasure N f)) =
      ha.lpEquiv (jetOperator p StripSobolev.stripMeasure
        (fun ζ ↦ (M (Φ.chart ζ)).comp (N ζ)) f) := by
  have hMφ : MemLp (fun ζ ↦ (M (Φ.chart ζ)).comp (N ζ)) ∞ StripSobolev.stripMeasure :=
    (hM.comp_quasiMeasurePreserving_top ha.quasiMeasurePreserving_chart).clm_comp ∞ hN
  refine Lp.ext ?_
  filter_upwards [coeFn_jetOperator hM (ha.lpEquiv (jetOperator p StripSobolev.stripMeasure N f)),
    ha.coeFn_lpEquiv_jetOperator hN f, ha.coeFn_lpEquiv_jetOperator hMφ f, ha.ae_ne_center]
    with z h₁ h₂ h₃ hz
  rw [h₁, h₂, h₃, map_smul, ContinuousLinearMap.comp_apply, Φ.chart_bandCoord hz]

/-- *First-order operators read back along the $`L^p` isometry of an $`L^p` scale.* The value of a
first-order operator on {lean}`U` with a coefficient field {lean}`M` essentially bounded for
{lean}`μ`, read back along the chart by the inverse $`L^p` isometry, is the first-order operator on
the strip with the coefficient field $`M \circ \varphi` applied to the jet read back along the
chart. -/
theorem lpEquiv_symm_jetOperator {M : ℝ × ℝ → V × V × V →L[ℝ] W} (hM : MemLp M ∞ μ)
    (f : Lp (V × V × V) p μ) :
    ha.lpEquiv.symm (jetOperator p μ M f) =
      jetOperator p StripSobolev.stripMeasure (fun ζ ↦ M (Φ.chart ζ)) (ha.lpEquiv.symm f) := by
  have hMφ : MemLp (fun ζ ↦ M (Φ.chart ζ)) ∞ StripSobolev.stripMeasure :=
    hM.comp_quasiMeasurePreserving_top ha.quasiMeasurePreserving_chart
  refine Lp.ext ?_
  filter_upwards [ha.coeFn_lpEquiv_symm (jetOperator p μ M f),
    coeFn_jetOperator hMφ (ha.lpEquiv.symm f), ha.coeFn_lpEquiv_symm f,
    ha.quasiMeasurePreserving_chart.ae (coeFn_jetOperator hM f)] with ζ h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, h₄, map_smul]

end JetOperator

end IsLpScale

/-- The conformal scale is a scale for $`L^2` and Lebesgue measure on {lean}`U`: by the change of
variables formula, the integral over {lean}`U` is the integral over the strip, with the Jacobian
$`r^2` of the chart, of the integrand read in the chart. -/
theorem isLpScale_scale : Φ.IsLpScale (volume.restrict U) 2 Φ.scale where
  ne_zero := two_ne_zero
  ne_top := ENNReal.ofNat_ne_top
  absolutelyContinuous := Measure.AbsolutelyContinuous.rfl
  quasiMeasurePreserving_chart := Φ.quasiMeasurePreserving_chart
  aemeasurable := Φ.continuous_scale.measurable.aemeasurable
  ae_ne_zero := ae_of_all _ fun ζ ↦ (Φ.scale_pos ζ).ne'
  lintegral_eq G := by
    rw [Φ.lintegral_eq]
    refine lintegral_congr fun ζ ↦ ?_
    simp [Real.eNorm_eq_ofReal (Φ.scale_pos ζ).le, ENNReal.ofReal_pow (Φ.scale_pos ζ).le]

/-- Reading a function on {lean}`U` in the chart and multiplying by the conformal scale preserves
its $`L^2` norm. -/
theorem eLpNorm_smul_comp_chart {g : ℝ × ℝ → W} (hg : AEStronglyMeasurable g (volume.restrict U)) :
    eLpNorm (fun ζ ↦ Φ.scale ζ • g (Φ.chart ζ)) 2 StripSobolev.stripMeasure =
      eLpNorm g 2 (volume.restrict U) :=
  Φ.isLpScale_scale.eLpNorm_smul_comp_chart hg

/-- Reading a function on the strip in the band coordinates and dividing by the conformal scale
preserves its $`L^2` norm. -/
theorem eLpNorm_inv_smul_comp_bandCoord {h : ℝ × ℝ → W}
    (hh : AEStronglyMeasurable h StripSobolev.stripMeasure) :
    eLpNorm (fun z ↦ (Φ.scale (Φ.bandCoord z))⁻¹ • h (Φ.bandCoord z)) 2 (volume.restrict U) =
      eLpNorm h 2 StripSobolev.stripMeasure :=
  Φ.isLpScale_scale.eLpNorm_inv_smul_comp_bandCoord hh

/-- Reading an $`L^2` function on {lean}`U` in the chart and multiplying by the conformal scale
gives an $`L^2` function on the strip. -/
theorem memLp_smul_comp_chart {g : ℝ × ℝ → W} (hg : MemLp g 2 (volume.restrict U)) :
    MemLp (fun ζ ↦ Φ.scale ζ • g (Φ.chart ζ)) 2 StripSobolev.stripMeasure :=
  Φ.isLpScale_scale.memLp_smul_comp_chart hg

/-- Reading an $`L^2` function on the strip in the band coordinates and dividing by the conformal
scale gives an $`L^2` function on {lean}`U`. -/
theorem memLp_inv_smul_comp_bandCoord {h : ℝ × ℝ → W} (hh : MemLp h 2 StripSobolev.stripMeasure) :
    MemLp (fun z ↦ (Φ.scale (Φ.bandCoord z))⁻¹ • h (Φ.bandCoord z)) 2 (volume.restrict U) :=
  Φ.isLpScale_scale.memLp_inv_smul_comp_bandCoord hh

/-- *The $`L^2` isometry along a conformal band chart.* The chart $`\varphi` identifies $`L^2` of
the strip $`\mathbb{R} \times [0, 1]` isometrically with $`L^2(U)`: a function $`h` on the strip
goes to $`z \mapsto h(\zeta) / r(\zeta)` for the band coordinates $`\zeta` of $`z`
({forward}`coeFn_lpEquiv`), and the inverse multiplies a function on {lean}`U` read in the chart by
the conformal scale $`r` ({forward}`coeFn_lpEquiv_symm`). This is the change of variables for the
values of first-order operators, whose $`L^2` norm is conformally invariant. It is the $`L^p`
isometry of the conformal scale ({name}`ConformalBandChart.isLpScale_scale`). -/
def lpEquiv : Lp W 2 StripSobolev.stripMeasure ≃ₗᵢ[ℝ] Lp W 2 (volume.restrict U) :=
  Φ.isLpScale_scale.lpEquiv

/-- The $`L^2` isometry along the chart is the $`L^p` isometry of the conformal scale. -/
theorem lpEquiv_def : Φ.lpEquiv (W := W) = Φ.isLpScale_scale.lpEquiv :=
  (rfl)

/-- The inverse of the $`L^2` isometry along the chart reads a function on {lean}`U` in the chart
and multiplies it by the conformal scale. -/
theorem coeFn_lpEquiv_symm (g : Lp W 2 (volume.restrict U)) :
    Φ.lpEquiv.symm g =ᵐ[StripSobolev.stripMeasure] fun ζ ↦ Φ.scale ζ • g (Φ.chart ζ) :=
  Φ.isLpScale_scale.coeFn_lpEquiv_symm g

/-- The $`L^2` isometry along the chart reads a function on the strip in the band coordinates and
divides it by the conformal scale. -/
theorem coeFn_lpEquiv (h : Lp W 2 StripSobolev.stripMeasure) :
    Φ.lpEquiv h =ᵐ[volume.restrict U] fun z ↦ (Φ.scale (Φ.bandCoord z))⁻¹ • h (Φ.bandCoord z) :=
  Φ.isLpScale_scale.coeFn_lpEquiv h

/-- Multiplication by a function {lean}`β` on {lean}`U` is, through the $`L^2` isometry along the
chart, multiplication by {lean}`β` read in the chart. -/
theorem lpEquiv_ae_eq_smul {β : ℝ × ℝ → ℝ} (g : Lp W 2 (volume.restrict U))
    {f : Lp W 2 StripSobolev.stripMeasure}
    (hf : f =ᵐ[StripSobolev.stripMeasure] fun ζ ↦ β (Φ.chart ζ) • Φ.lpEquiv.symm g ζ) :
    Φ.lpEquiv f =ᵐ[volume.restrict U] fun z ↦ β z • g z := by
  filter_upwards [Φ.coeFn_lpEquiv f, Φ.quasiMeasurePreserving_bandCoord.ae hf,
    Φ.quasiMeasurePreserving_bandCoord.ae (Φ.coeFn_lpEquiv_symm g), Φ.ae_ne_center]
    with z h₁ h₂ h₃ hz
  rw [h₁, h₂, h₃, Φ.chart_bandCoord hz, smul_comm, inv_smul_smul₀ (Φ.scale_pos _).ne']

/-- Cutting a strip function off to the part beyond the height {lean}`a` and reading it along the
chart is cutting its reading along the chart off to the part of {lean}`U` beyond the height
{lean}`a`. -/
theorem lpEquiv_indicatorMultiplication (a : ℝ) (f : Lp W 2 StripSobolev.stripMeasure) :
    Φ.lpEquiv (Lp.indicatorMultiplication ℝ 2
        (measurableSet_le measurable_const measurable_fst : MeasurableSet {z : ℝ × ℝ | a ≤ z.1})
        f) =
      Lp.indicatorMultiplication ℝ 2 (Φ.measurableSet_le_fst_bandCoord a) (Φ.lpEquiv f) := by
  have hpull := Φ.lpEquiv_ae_eq_smul (β := {z : ℝ × ℝ | a ≤ (Φ.bandCoord z).1}.indicator 1)
    (Φ.lpEquiv f) (by
      rw [LinearIsometryEquiv.symm_apply_apply]
      filter_upwards [Lp.indicatorMultiplication_ae (𝕜 := ℝ)
        (measurableSet_le measurable_const measurable_fst : MeasurableSet {z : ℝ × ℝ | a ≤ z.1})
        f] with ζ hζ
      rw [hζ]
      by_cases hζa : a ≤ ζ.1
      · rw [indicator_of_mem (show ζ ∈ {z : ℝ × ℝ | a ≤ z.1} from hζa),
          indicator_of_mem (show Φ.chart ζ ∈ {z : ℝ × ℝ | a ≤ (Φ.bandCoord z).1} by
            simpa [fst_bandCoord_chart] using hζa), Pi.one_apply, one_smul]
      · rw [indicator_of_notMem (show ζ ∉ {z : ℝ × ℝ | a ≤ z.1} from hζa),
          indicator_of_notMem (show Φ.chart ζ ∉ {z : ℝ × ℝ | a ≤ (Φ.bandCoord z).1} by
            simpa [fst_bandCoord_chart] using hζa), zero_smul])
  refine Lp.ext ?_
  filter_upwards [hpull, Lp.indicatorMultiplication_ae (𝕜 := ℝ)
    (Φ.measurableSet_le_fst_bandCoord a) (Φ.lpEquiv f)] with z h₁ h₂
  rw [h₁, h₂]
  by_cases hz : z ∈ {z : ℝ × ℝ | a ≤ (Φ.bandCoord z).1}
  · rw [indicator_of_mem hz, indicator_of_mem hz, Pi.one_apply, one_smul]
  · rw [indicator_of_notMem hz, indicator_of_notMem hz, zero_smul]

end Lp

/-! ### Jets read along the chart -/

section Jet

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The *jet coefficient of the transfer along a conformal band chart*, for the weight {lean}`ρ`.
For a cutoff {lean}`β` on the plane and a point {lean}`ζ` of the cylinder, with
$`w = \varphi(\zeta)`, conformal scale $`r` and $`(a, b) = d\varphi(\zeta)(1, 0)`, it sends the jet
$`(x, y, z) = (\xi, \partial s \xi, \partial t \xi)` of a section $`\xi` of the cylinder at
{lean}`ζ` to $`r` times the conformal jet $`(\sqrt{\rho} \xi', \partial s \xi', \partial t \xi')` at
$`w` of $`\xi' = \beta \cdot (\xi \circ \psi)`, for the band coordinates $`\psi`
({forward}`jet_smul_comp_bandCoord_chart`):

$`(r \sqrt{\rho(w)} \beta(w) x, r \partial s \beta(w) x + \beta(w) (a y - b z) / r, r \partial t \beta(w) x + \beta(w) (b y + a z) / r)`.
-/
def transferCoeff (ρ β : ℝ × ℝ → ℝ) (ζ : ℝ × ℝ) : V × V × V →L[ℝ] V × V × V :=
  let w := Φ.chart ζ
  let r := Φ.scale ζ
  let a := (fderiv ℝ Φ.chart ζ (1, 0)).1
  let b := (fderiv ℝ Φ.chart ζ (1, 0)).2
  let P₀ := ContinuousLinearMap.fst ℝ V (V × V)
  let P₁ := (ContinuousLinearMap.fst ℝ V V).comp (ContinuousLinearMap.snd ℝ V (V × V))
  let P₂ := (ContinuousLinearMap.snd ℝ V V).comp (ContinuousLinearMap.snd ℝ V (V × V))
  let I₀ := ContinuousLinearMap.inl ℝ V (V × V)
  let I₁ := (ContinuousLinearMap.inr ℝ V (V × V)).comp (ContinuousLinearMap.inl ℝ V V)
  let I₂ := (ContinuousLinearMap.inr ℝ V (V × V)).comp (ContinuousLinearMap.inr ℝ V V)
  (r * (√(ρ w) * β w)) • I₀.comp P₀ +
    ((r * fderiv ℝ β w (1, 0)) • I₁.comp P₀ + (β w * a / r) • I₁.comp P₁ -
      (β w * b / r) • I₁.comp P₂) +
    ((r * fderiv ℝ β w (0, 1)) • I₂.comp P₀ + (β w * b / r) • I₂.comp P₁ +
      (β w * a / r) • I₂.comp P₂)

theorem transferCoeff_apply (ρ β : ℝ × ℝ → ℝ) (ζ : ℝ × ℝ) (v : V × V × V) :
    Φ.transferCoeff ρ β ζ v =
      ((Φ.scale ζ * (√(ρ (Φ.chart ζ)) * β (Φ.chart ζ))) • v.1,
        (Φ.scale ζ * fderiv ℝ β (Φ.chart ζ) (1, 0)) • v.1 +
          (β (Φ.chart ζ) * (fderiv ℝ Φ.chart ζ (1, 0)).1 / Φ.scale ζ) • v.2.1 -
          (β (Φ.chart ζ) * (fderiv ℝ Φ.chart ζ (1, 0)).2 / Φ.scale ζ) • v.2.2,
        (Φ.scale ζ * fderiv ℝ β (Φ.chart ζ) (0, 1)) • v.1 +
          (β (Φ.chart ζ) * (fderiv ℝ Φ.chart ζ (1, 0)).2 / Φ.scale ζ) • v.2.1 +
          (β (Φ.chart ζ) * (fderiv ℝ Φ.chart ζ (1, 0)).1 / Φ.scale ζ) • v.2.2) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [transferCoeff]

/-- *The jet coefficient of the transfer splits off the cutoff.* The jet coefficient of the transfer
with a cutoff {lean}`β` is $`\beta(w)` times the jet coefficient of the transfer with the cutoff
$`1`, plus a term which only reads the value of the jet: at $`w = \varphi(\zeta)` with conformal
scale $`r`, the jet $`(x, y, z)` goes to $`(0, r \partial s \beta(w) x, r \partial t \beta(w) x)`.
-/
theorem transferCoeff_apply_eq_smul_add (ρ β : ℝ × ℝ → ℝ) (ζ : ℝ × ℝ) (v : V × V × V) :
    Φ.transferCoeff ρ β ζ v =
      β (Φ.chart ζ) • Φ.transferCoeff ρ (fun _ ↦ 1) ζ v +
        (0, (Φ.scale ζ * fderiv ℝ β (Φ.chart ζ) (1, 0)) • v.1,
          (Φ.scale ζ * fderiv ℝ β (Φ.chart ζ) (0, 1)) • v.1) := by
  simp only [transferCoeff_apply, fderiv_const_apply, zero_apply,
    mul_zero, zero_smul, zero_add, mul_one]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, add_zero] <;> module

/-- Where a cutoff {lean}`β` is $`1` to first order, at $`\varphi(\zeta)`, the jet coefficient of
the transfer with {lean}`β` at {lean}`ζ` is that of the transfer with the cutoff $`1`. -/
theorem transferCoeff_eq_of_eq_one {ρ β : ℝ × ℝ → ℝ} {ζ : ℝ × ℝ} (h1 : β (Φ.chart ζ) = 1)
    (h0 : fderiv ℝ β (Φ.chart ζ) = 0) :
    Φ.transferCoeff (V := V) ρ β ζ = Φ.transferCoeff ρ (fun _ ↦ 1) ζ := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  rw [transferCoeff_apply_eq_smul_add, h1, h0]
  simp

/-- Where a cutoff {lean}`β` vanishes to first order, at $`\varphi(\zeta)`, the jet coefficient of
the transfer with {lean}`β` at {lean}`ζ` vanishes. -/
theorem transferCoeff_eq_zero_of_eq_zero {ρ β : ℝ × ℝ → ℝ} {ζ : ℝ × ℝ} (h0 : β (Φ.chart ζ) = 0)
    (h0' : fderiv ℝ β (Φ.chart ζ) = 0) :
    Φ.transferCoeff (V := V) ρ β ζ = 0 := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  rw [transferCoeff_apply_eq_smul_add, h0, h0']
  simp

/-- *Changing the weight does not change an operator read along the chart.* Let
$`w = \varphi(\zeta)`. The coefficient field $`\partial s + A \partial t + k L` of a first-order
operator on conformal jets, composed with the jet coefficient of the transfer for the weight
$`\rho`, only sees the weight through the product $`k \sqrt{\rho}(w)`: for two weights {lean}`ρ₁`,
{lean}`ρ₂` and scalars with $`k_1 \sqrt{\rho}_1(w) = k_2 \sqrt{\rho}_2(w)` the composites agree.
With $`k_i = \rho_i(w)^{-1/2}`, as for the coefficient fields on the conformal jets of $`\rho_i`,
this is the statement that the operator read in the cylindrical coordinates of the chart does not
depend on the weight. -/
theorem firstOrderJetCoeff_smul_comp_transferCoeff_of_mul_sqrt_eq (A L : V →L[ℝ] V)
    {ρ₁ ρ₂ β : ℝ × ℝ → ℝ} {k₁ k₂ : ℝ} {ζ : ℝ × ℝ}
    (hk : k₁ * √(ρ₁ (Φ.chart ζ)) = k₂ * √(ρ₂ (Φ.chart ζ))) :
    (firstOrderJetCoeff A (k₁ • L)).comp (Φ.transferCoeff ρ₁ β ζ) =
      (firstOrderJetCoeff A (k₂ • L)).comp (Φ.transferCoeff ρ₂ β ζ) := by
  refine ContinuousLinearMap.ext fun x ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, firstOrderJetCoeff_apply, transferCoeff_apply,
    smul_apply, map_smul, smul_smul]
  congr 2
  linear_combination (Φ.scale ζ * β (Φ.chart ζ)) * hk

/-- *Derivatives along a conformal band chart.* Let {lean}`ξ` be a section of the cylinder of period
one in the angular coordinate, differentiable at {lean}`ζ`, whose reading $`\xi \circ \psi` in the
band coordinates is differentiable at $`w = \varphi(\zeta)`. With conformal scale $`r` and
$`(a, b) = d\varphi(\zeta)(1, 0)`, the partial derivatives of $`\xi \circ \psi` at $`w` are
$`(a \partial s \xi - b \partial t \xi) / r^2` and $`(b \partial s \xi + a \partial t \xi) / r^2`,
the derivatives of {lean}`ξ` at {lean}`ζ` read through the inverse of the rotation and dilation
$`d\varphi(\zeta)`. -/
theorem fderiv_comp_bandCoord_chart {ξ : ℝ × ℝ → V} (hξp : ∀ s t, ξ (s, t + 1) = ξ (s, t))
    {ζ : ℝ × ℝ} (hξd : DifferentiableAt ℝ (ξ ∘ Φ.bandCoord) (Φ.chart ζ)) :
    fderiv ℝ (ξ ∘ Φ.bandCoord) (Φ.chart ζ) (1, 0) =
        (Φ.scale ζ ^ 2)⁻¹ • ((fderiv ℝ Φ.chart ζ (1, 0)).1 • fderiv ℝ ξ ζ (1, 0) -
          (fderiv ℝ Φ.chart ζ (1, 0)).2 • fderiv ℝ ξ ζ (0, 1)) ∧
      fderiv ℝ (ξ ∘ Φ.bandCoord) (Φ.chart ζ) (0, 1) =
        (Φ.scale ζ ^ 2)⁻¹ • ((fderiv ℝ Φ.chart ζ (1, 0)).2 • fderiv ℝ ξ ζ (1, 0) +
          (fderiv ℝ Φ.chart ζ (1, 0)).1 • fderiv ℝ ξ ζ (0, 1)) := by
  set L := fderiv ℝ (ξ ∘ Φ.bandCoord) (Φ.chart ζ)
  -- The chain rule for `(ξ ∘ ψ) ∘ φ = ξ` expresses the derivatives of `ξ` through `L`.
  have hchain (v : ℝ × ℝ) : fderiv ℝ ξ ζ v = L (fderiv ℝ Φ.chart ζ v) := by
    have h := fderiv_comp ζ hξd (Φ.differentiable_chart ζ)
    rw [Φ.comp_bandCoord_comp_chart hξp] at h
    rw [h, ContinuousLinearMap.comp_apply]
  set a := (fderiv ℝ Φ.chart ζ (1, 0)).1
  set b := (fderiv ℝ Φ.chart ζ (1, 0)).2
  have hab : fderiv ℝ Φ.chart ζ (1, 0) = (a, b) := Prod.mk.eta.symm
  have hr2 : Φ.scale ζ ^ 2 = a ^ 2 + b ^ 2 := Φ.sq_scale ζ
  have h2 : a ^ 2 + b ^ 2 ≠ 0 := hr2 ▸ pow_ne_zero 2 (Φ.scale_pos ζ).ne'
  have hlin (c d : ℝ) : L (c, d) = c • L (1, 0) + d • L (0, 1) := by
    rw [show ((c, d) : ℝ × ℝ) = c • (1, 0) + d • (0, 1) by ext <;> simp, map_add, map_smul,
      map_smul]
  have hs : fderiv ℝ ξ ζ (1, 0) = a • L (1, 0) + b • L (0, 1) := by
    rw [hchain, hab, hlin]
  have ht : fderiv ℝ ξ ζ (0, 1) = -b • L (1, 0) + a • L (0, 1) := by
    rw [hchain, Φ.fderiv_chart_zero_one, hlin]
  rw [hs, ht, hr2]
  constructor <;> rw [eq_inv_smul_iff₀ h2] <;> module

/-- *Jets along a conformal band chart.* Let {lean}`ξ` be a section of the cylinder of period one in
the angular coordinate, differentiable at {lean}`ζ`, whose reading $`\xi \circ \psi` in the band
coordinates is differentiable at $`w = \varphi(\zeta)`, and {lean}`β` a function differentiable at
$`w`. Then the conformal jet of $`\beta \cdot (\xi \circ \psi)` at $`w` is the image of the jet of
{lean}`ξ` at {lean}`ζ` under the jet coefficient of the transfer, divided by the conformal scale. -/
theorem jet_smul_comp_bandCoord_chart (ρ : ℝ × ℝ → ℝ) {β : ℝ × ℝ → ℝ} {ξ : ℝ × ℝ → V}
    (hξp : ∀ s t, ξ (s, t + 1) = ξ (s, t)) {ζ : ℝ × ℝ}
    (hξd : DifferentiableAt ℝ (ξ ∘ Φ.bandCoord) (Φ.chart ζ))
    (hβ : DifferentiableAt ℝ β (Φ.chart ζ)) :
    ConformalSobolev.jet ρ (fun z ↦ β z • ξ (Φ.bandCoord z)) (Φ.chart ζ) =
      (Φ.scale ζ)⁻¹ • Φ.transferCoeff ρ β ζ (StripSobolev.jet ξ ζ) := by
  have hFw : ξ (Φ.bandCoord (Φ.chart ζ)) = ξ ζ := Φ.apply_bandCoord_chart hξp ζ
  -- The Leibniz rule for `β · (ξ ∘ ψ)`.
  have hβF (v : ℝ × ℝ) :
      fderiv ℝ (fun z ↦ β z • ξ (Φ.bandCoord z)) (Φ.chart ζ) v =
        fderiv ℝ β (Φ.chart ζ) v • ξ ζ +
          β (Φ.chart ζ) • fderiv ℝ (ξ ∘ Φ.bandCoord) (Φ.chart ζ) v := by
    rw [fderiv_fun_smul (f := fun z ↦ ξ (Φ.bandCoord z)) hβ hξd, ← hFw]
    simp [add_comm, Function.comp_def]
  obtain ⟨hX, hY⟩ := Φ.fderiv_comp_bandCoord_chart hξp hξd
  have hr : Φ.scale ζ ≠ 0 := (Φ.scale_pos ζ).ne'
  rw [ConformalSobolev.jet_apply, StripSobolev.jet_apply, transferCoeff_apply, hβF, hβF, hX, hY,
    hFw]
  simp only [Prod.smul_mk, smul_add, smul_sub, smul_smul, inv_mul_cancel_left₀ hr]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only <;> module

/-- A bound on the jet coefficient of the transfer along a conformal band chart, at
$`w = \varphi(\zeta)` with conformal scale $`r`:
$`r \sqrt{\rho(w)} |\beta(w)| + r \|d\beta(w)\| + 2 |\beta(w)|`. -/
theorem norm_transferCoeff_le (ρ β : ℝ × ℝ → ℝ) (ζ : ℝ × ℝ) :
    ‖Φ.transferCoeff (V := V) ρ β ζ‖ ≤
      Φ.scale ζ * (√(ρ (Φ.chart ζ)) * |β (Φ.chart ζ)|) +
        Φ.scale ζ * ‖fderiv ℝ β (Φ.chart ζ)‖ + 2 * |β (Φ.chart ζ)| := by
  set w := Φ.chart ζ with hw_def
  set r := Φ.scale ζ with hr_def
  have hr : 0 < r := Φ.scale_pos ζ
  have hd (v : ℝ × ℝ) (hv : ‖v‖ = 1) : |r * fderiv ℝ β w v| ≤ r * ‖fderiv ℝ β w‖ := by
    rw [abs_mul, abs_of_pos hr]
    gcongr
    simpa [hv] using (fderiv ℝ β w).le_opNorm v
  have hcoef (c : ℝ) (hc : |c| ≤ r) : |β w * c / r| ≤ |β w| := by
    rw [abs_div, abs_mul, abs_of_pos hr, div_le_iff₀ hr]
    exact mul_le_mul_of_nonneg_left hc (abs_nonneg _)
  have hβa := hcoef _ (Φ.abs_fst_fderiv_chart_le ζ)
  have hβb := hcoef _ (Φ.abs_snd_fderiv_chart_le ζ)
  have hκ : 0 ≤ r * (√(ρ w) * |β w|) := by positivity
  have hdβ : 0 ≤ r * ‖fderiv ℝ β w‖ := by positivity
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  have h₁ : ‖v.1‖ ≤ ‖v‖ := norm_fst_le v
  have h₂ : ‖v.2.1‖ ≤ ‖v‖ := (norm_fst_le v.2).trans (norm_snd_le v)
  have h₃ : ‖v.2.2‖ ≤ ‖v‖ := (norm_snd_le v.2).trans (norm_snd_le v)
  -- The last two components combine the components of `v` with coefficients bounded by
  -- `r ‖dβ(w)‖`, `|β(w)|` and `|β(w)|`.
  have hcomb (c₁ c₂ c₃ : ℝ) (x y z : V) (hc₁ : |c₁| ≤ r * ‖fderiv ℝ β w‖) (hc₂ : |c₂| ≤ |β w|)
      (hc₃ : |c₃| ≤ |β w|) (hx : ‖x‖ ≤ ‖v‖) (hy : ‖y‖ ≤ ‖v‖) (hz : ‖z‖ ≤ ‖v‖) :
      ‖c₁ • x‖ + ‖c₂ • y‖ + ‖c₃ • z‖ ≤
        (r * (√(ρ w) * |β w|) + r * ‖fderiv ℝ β w‖ + 2 * |β w|) * ‖v‖ := by
    simp only [norm_smul, Real.norm_eq_abs]
    calc |c₁| * ‖x‖ + |c₂| * ‖y‖ + |c₃| * ‖z‖
        ≤ r * ‖fderiv ℝ β w‖ * ‖v‖ + |β w| * ‖v‖ + |β w| * ‖v‖ := by gcongr
      _ ≤ _ := by nlinarith [mul_nonneg hκ (norm_nonneg v)]
  rw [transferCoeff_apply, Prod.norm_def, Prod.norm_def, ← hw_def, ← hr_def]
  refine max_le ?_ (max_le ?_ ?_)
  · rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hr, abs_mul,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    refine (mul_le_mul_of_nonneg_left h₁ hκ).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg v))
    linarith [abs_nonneg (β w)]
  · exact (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans
      (hcomb _ _ _ _ _ _ (hd (1, 0) (by simp [Prod.norm_def])) hβa hβb h₁ h₂ h₃))
  · exact (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans
      (hcomb _ _ _ _ _ _ (hd (0, 1) (by simp [Prod.norm_def])) hβb hβa h₁ h₂ h₃))

/-- *The jet coefficient of the transfer with the cutoff $`1` is bounded below*: where
$`r \sqrt{\rho}(w) \ge 1` at $`w = \varphi(\zeta)`, with conformal scale $`r`, it loses at most a
factor $`2`. The value component is multiplied by $`r \sqrt{\rho}(w)`, and the two derivative
components are rotated by the unit tangent $`(a, b) / r` of the chart, which the inverse rotation
undoes up to a factor $`2` in the sup norm. -/
theorem norm_le_two_mul_norm_transferCoeff_one {ρ : ℝ × ℝ → ℝ} {ζ : ℝ × ℝ}
    (hρ : 1 ≤ Φ.scale ζ * √(ρ (Φ.chart ζ))) (v : V × V × V) :
    ‖v‖ ≤ 2 * ‖Φ.transferCoeff ρ (fun _ ↦ 1) ζ v‖ := by
  set r := Φ.scale ζ with hr_def
  set a := (fderiv ℝ Φ.chart ζ (1, 0)).1 with ha_def
  set b := (fderiv ℝ Φ.chart ζ (1, 0)).2 with hb_def
  set c := Φ.transferCoeff ρ (fun _ ↦ 1) ζ v with hc_def
  have hr : 0 < r := Φ.scale_pos ζ
  have hab : (a / r) ^ 2 + (b / r) ^ 2 = 1 := by
    rw [div_pow, div_pow, ← add_div, hr_def, Φ.sq_scale]
    exact div_self (by rw [← Φ.sq_scale]; positivity)
  have ha : |a / r| ≤ 1 := (sq_le_one_iff_abs_le_one _).1 (by nlinarith [sq_nonneg (b / r)])
  have hb : |b / r| ≤ 1 := (sq_le_one_iff_abs_le_one _).1 (by nlinarith [sq_nonneg (a / r)])
  have hc : c = ((r * √(ρ (Φ.chart ζ))) • v.1,
      (a / r) • v.2.1 - (b / r) • v.2.2, (b / r) • v.2.1 + (a / r) • v.2.2) := by
    simp only [hc_def, transferCoeff_apply, fderiv_const_apply, zero_apply,
      mul_zero, zero_smul, zero_add, mul_one, one_mul, ← hr_def, ← ha_def, ← hb_def]
  have hc1 : ‖c.1‖ ≤ ‖c‖ := norm_fst_le c
  have hc2 : ‖c.2.1‖ ≤ ‖c‖ := (norm_fst_le c.2).trans (norm_snd_le c)
  have hc3 : ‖c.2.2‖ ≤ ‖c‖ := (norm_snd_le c.2).trans (norm_snd_le c)
  -- The inverse rotation recovers the derivative components.
  have hy : v.2.1 = (a / r) • c.2.1 + (b / r) • c.2.2 := by
    rw [hc]
    calc v.2.1 = ((a / r) ^ 2 + (b / r) ^ 2) • v.2.1 := by rw [hab, one_smul]
      _ = _ := by module
  have hz : v.2.2 = -(b / r) • c.2.1 + (a / r) • c.2.2 := by
    rw [hc]
    calc v.2.2 = ((a / r) ^ 2 + (b / r) ^ 2) • v.2.2 := by rw [hab, one_smul]
      _ = _ := by module
  have hrot (u w : ℝ) (hu : |u| ≤ 1) (hw : |w| ≤ 1) : ‖u • c.2.1 + w • c.2.2‖ ≤ 2 * ‖c‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    nlinarith [abs_nonneg u, abs_nonneg w, norm_nonneg c.2.1, norm_nonneg c.2.2]
  refine norm_prod_le_iff.2 ⟨?_, norm_prod_le_iff.2 ⟨hy ▸ hrot _ _ ha hb,
    hz ▸ hrot _ _ (by rwa [abs_neg]) ha⟩⟩
  have h1 : ‖c.1‖ = r * √(ρ (Φ.chart ζ)) * ‖v.1‖ := by
    rw [hc, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith)]
  nlinarith [norm_nonneg v.1, norm_nonneg c]

/-- The jet coefficient of the transfer along a conformal band chart is continuous, for a $`C^1`
cutoff {lean}`β` such that $`\sqrt{\rho} \beta` read in the chart is continuous. -/
theorem continuous_transferCoeff {ρ β : ℝ × ℝ → ℝ} (hβ : ContDiff ℝ 1 β)
    (hκ : Continuous fun ζ ↦ √(ρ (Φ.chart ζ)) * β (Φ.chart ζ)) :
    Continuous (Φ.transferCoeff (V := V) ρ β) := by
  have hφ := Φ.continuous_chart
  have hr := Φ.continuous_scale
  have hr0 (ζ : ℝ × ℝ) : Φ.scale ζ ≠ 0 := (Φ.scale_pos ζ).ne'
  have hdφ : Continuous fun ζ ↦ fderiv ℝ Φ.chart ζ (1, 0) :=
    (Φ.contDiff_chart.continuous_fderiv one_ne_zero).clm_apply continuous_const
  -- The weight `ρ` need not be continuous, so `√ρ β` read in the chart enters as one coefficient.
  obtain ⟨κ, hκeq, hκc⟩ : ∃ κ : ℝ × ℝ → ℝ,
      (∀ ζ, √(ρ (Φ.chart ζ)) * β (Φ.chart ζ) = κ ζ) ∧ Continuous κ := ⟨_, fun _ ↦ rfl, hκ⟩
  unfold transferCoeff
  simp only [hκeq]
  fun_prop (disch := first | exact hr0 | exact hr0 _)

/-- For an open set {lean}`S` of the plane, a weight {lean}`ρ` continuous on {lean}`S` and a
continuous cutoff {lean}`β` supported in {lean}`S` away from the center of the chart,
$`\sqrt{\rho} \beta` read in the chart is continuous. This is the continuity hypothesis of
{name}`continuous_transferCoeff`. -/
theorem continuous_sqrt_chart_mul {S : Set (ℝ × ℝ)} {ρ β : ℝ × ℝ → ℝ} (hS : IsOpen S)
    (hρ : ContinuousOn ρ S) (hβ : Continuous β) (hβS : ∀ z ∈ tsupport β, z ≠ Φ.center → z ∈ S) :
    Continuous fun ζ ↦ √(ρ (Φ.chart ζ)) * β (Φ.chart ζ) := by
  refine continuous_iff_continuousAt.2 fun ζ ↦
    ContinuousAt.comp (g := fun w ↦ √(ρ w) * β w) ?_ Φ.continuous_chart.continuousAt
  by_cases hw : Φ.chart ζ ∈ S
  · exact (Real.continuous_sqrt.continuousAt.comp
      (hρ.continuousAt (hS.mem_nhds hw))).mul hβ.continuousAt
  · have hβw : Φ.chart ζ ∉ tsupport β := fun h ↦ hw (hβS _ h (Φ.chart_ne_center ζ))
    refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hβw] with y hy
    simp [hy]

end Jet

/-! ### Transfer of sections and jets -/

section Transfer

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The *transfer of a section along a conformal band chart*: a section {lean}`ξ` of the cylinder
read in the band coordinates and cut off by {lean}`β`, as a section of the plane. It is $`0` at the
center. -/
def transferSection (β : ℝ × ℝ → ℝ) (ξ : ℝ × ℝ → V) (z : ℝ × ℝ) : V :=
  open Classical in
  if z = Φ.center then 0 else β z • ξ (Φ.bandCoord z)

/-- The transferred section vanishes at the center. -/
@[simp]
theorem transferSection_center (β : ℝ × ℝ → ℝ) (ξ : ℝ × ℝ → V) :
    Φ.transferSection β ξ Φ.center = 0 := by
  simp [transferSection]

/-- Away from the center, the transferred section is $`\beta \cdot (\xi \circ \psi)`. -/
theorem transferSection_of_ne (β : ℝ × ℝ → ℝ) (ξ : ℝ × ℝ → V) {z : ℝ × ℝ} (hz : z ≠ Φ.center) :
    Φ.transferSection β ξ z = β z • ξ (Φ.bandCoord z) := by
  simp [transferSection, hz]

/-- Away from the center, the transferred section is $`\beta \cdot (\xi \circ \psi)` near every
point. -/
theorem transferSection_eventuallyEq (β : ℝ × ℝ → ℝ) (ξ : ℝ × ℝ → V) {z : ℝ × ℝ}
    (hz : z ≠ Φ.center) :
    Φ.transferSection β ξ =ᶠ[𝓝 z] fun z ↦ β z • ξ (Φ.bandCoord z) := by
  filter_upwards [isOpen_ne.mem_nhds hz] with y hy
  exact Φ.transferSection_of_ne β ξ hy

/-- The transferred section of a section vanishing for $`|s| \ge R` vanishes outside the image of
$`[-R, R] \times [0, 1]` under the chart. -/
theorem transferSection_eq_zero_of_notMem (β : ℝ × ℝ → ℝ) {ξ : ℝ × ℝ → V} {R : ℝ}
    (hR : ∀ s t, R ≤ |s| → ξ (s, t) = 0) {z : ℝ × ℝ}
    (hz : z ∉ Φ.chart '' (Icc (-R) R ×ˢ Icc (0 : ℝ) 1)) :
    Φ.transferSection β ξ z = 0 := by
  by_cases hzc : z = Φ.center
  · rw [hzc, transferSection_center]
  rw [Φ.transferSection_of_ne β ξ hzc]
  by_cases hs : R ≤ |(Φ.bandCoord z).1|
  · rw [← Prod.mk.eta (p := Φ.bandCoord z), hR _ _ hs, smul_zero]
  · refine absurd ⟨Φ.bandCoord z, ⟨abs_le.1 (not_le.1 hs).le, Ico_subset_Icc_self
      (Φ.bandCoord_mem z).2⟩, Φ.chart_bandCoord hzc⟩ hz

/-- *Transferred test sections.* Let {lean}`β` be a $`C^2` cutoff vanishing near every point outside
{lean}`U` other than the center, and {lean}`ξ` a test section of the cylinder which, read in the
band coordinates, is $`C^2` away from the center. The transfer of {lean}`ξ` along the chart is a
test section of {lean}`U`. No condition at the center is needed: {lean}`ξ` vanishes for $`|s|`
large, so its transfer vanishes near the center. -/
theorem transferSection_mem_testSection {β : ℝ × ℝ → ℝ} (hβ : ContDiff ℝ 2 β)
    (hβU : ∀ z ∈ tsupport β, z ≠ Φ.center → z ∈ U) {ξ : ℝ × ℝ → V}
    (hξ : ξ ∈ CylinderSobolev.testSection V)
    (hψ : ∀ z, z ≠ Φ.center → ContDiffAt ℝ 2 (ξ ∘ Φ.bandCoord) z) :
    Φ.transferSection β ξ ∈ ConformalSobolev.testSection V U := by
  obtain ⟨-, -, R, hR⟩ := CylinderSobolev.mem_testSection_iff.1 hξ
  set K := Φ.chart '' (Icc (-R) R ×ˢ Icc (0 : ℝ) 1)
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).image Φ.continuous_chart
  have hKc (z : ℝ × ℝ) (hz : z ∈ K) : z ≠ Φ.center := by
    obtain ⟨ζ, -, rfl⟩ := hz
    exact Φ.chart_ne_center ζ
  have hsuppK : tsupport (Φ.transferSection β ξ) ⊆ K :=
    closure_minimal (fun z hz ↦ by_contra fun h ↦ hz
      (Φ.transferSection_eq_zero_of_notMem β hR h)) hK.isClosed
  have hsuppβ : tsupport (Φ.transferSection β ξ) ⊆ tsupport β :=
    closure_mono fun z hz ↦ by
      by_contra h
      refine hz ?_
      by_cases hzc : z = Φ.center
      · rw [hzc, transferSection_center]
      · rw [Φ.transferSection_of_ne β ξ hzc, Function.notMem_support.1 h, zero_smul]
  refine ConformalSobolev.mem_testSection_iff.2 ⟨contDiff_iff_contDiffAt.2 fun z ↦ ?_,
    hK.of_isClosed_subset (isClosed_tsupport _) hsuppK,
    fun z hz ↦ hβU z (hsuppβ hz) (hKc z (hsuppK hz))⟩
  by_cases hzc : z = Φ.center
  · -- Near the center the transferred section vanishes.
    have hzK : z ∉ K := fun h ↦ hKc z h hzc
    refine (contDiffAt_const (c := (0 : V))).congr_of_eventuallyEq ?_
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hzK] with y hy
    exact Φ.transferSection_eq_zero_of_notMem β hR hy
  · exact (hβ.contDiffAt.smul (hψ z hzc)).congr_of_eventuallyEq
      (Φ.transferSection_eventuallyEq β ξ hzc)

/-- The *transfer of $`L^2` jets along a conformal band chart*, for the weight {lean}`ρ` and the
cutoff {lean}`β`: a jet $`(\xi, \partial s \xi, \partial t \xi)` on the strip is sent by the jet
coefficient of the transfer ({name}`transferCoeff`) and then by the $`L^2` isometry
({name}`lpEquiv`) to {lean}`U`. Under the hypotheses of {forward}`transfer_mem_H1`, it sends the jet
of a test section $`\xi` of the cylinder to the conformal jet of the transferred section
({forward}`transfer_jetLp_ae_eq`), so it maps $`W^{1,2}` of the cylinder into $`W^{1,2}_0(U)`
({forward}`transfer_mem_H1`). -/
def transfer (ρ β : ℝ × ℝ → ℝ) :
    Lp (V × V × V) 2 StripSobolev.stripMeasure →L[ℝ] Lp (V × V × V) 2 (volume.restrict U) :=
  (Φ.lpEquiv (W := V × V × V)).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (jetOperator 2 StripSobolev.stripMeasure (Φ.transferCoeff ρ β))

theorem transfer_apply (ρ β : ℝ × ℝ → ℝ) (f : Lp (V × V × V) 2 StripSobolev.stripMeasure) :
    Φ.transfer ρ β f =
      Φ.lpEquiv (jetOperator 2 StripSobolev.stripMeasure (Φ.transferCoeff ρ β) f) :=
  (rfl)

/-- The transfer of an $`L^2` jet along the chart reads it in the band coordinates. -/
theorem coeFn_transfer {ρ β : ℝ × ℝ → ℝ}
    (hN : MemLp (Φ.transferCoeff (V := V) ρ β) ∞ StripSobolev.stripMeasure)
    (f : Lp (V × V × V) 2 StripSobolev.stripMeasure) :
    Φ.transfer ρ β f =ᵐ[volume.restrict U] fun z ↦ (Φ.scale (Φ.bandCoord z))⁻¹ •
      Φ.transferCoeff ρ β (Φ.bandCoord z) (f (Φ.bandCoord z)) :=
  Φ.isLpScale_scale.coeFn_lpEquiv_jetOperator hN f

/-- The transfer along the chart is bounded by any bound of its jet coefficient. -/
theorem norm_transfer_apply_le {ρ β : ℝ × ℝ → ℝ}
    (hN : MemLp (Φ.transferCoeff (V := V) ρ β) ∞ StripSobolev.stripMeasure) {τ : ℝ}
    (hτ : ∀ ζ, ‖Φ.transferCoeff (V := V) ρ β ζ‖ ≤ τ)
    (f : Lp (V × V × V) 2 StripSobolev.stripMeasure) :
    ‖Φ.transfer ρ β f‖ ≤ τ * ‖f‖ := by
  rw [transfer_apply, LinearIsometryEquiv.norm_map]
  exact norm_jetOperator_apply_le hN (ae_of_all _ hτ) f

/-- *The transfer of the jet of a test section* is the conformal jet of the transferred
section, if the test section read in the band coordinates is differentiable away from the
center. -/
theorem transfer_jetLp_ae_eq {ρ β : ℝ × ℝ → ℝ} (hβ : ContDiff ℝ 1 β)
    (hN : MemLp (Φ.transferCoeff (V := V) ρ β) ∞ StripSobolev.stripMeasure)
    (ξ : CylinderSobolev.testSection V)
    (hψ : ∀ z, z ≠ Φ.center → DifferentiableAt ℝ ((ξ : ℝ × ℝ → V) ∘ Φ.bandCoord) z) :
    Φ.transfer ρ β (StripSobolev.jetLp 2 (CylinderSobolev.testSection V) ξ)
      =ᵐ[volume.restrict U] ConformalSobolev.jet ρ (Φ.transferSection β ξ) := by
  obtain ⟨-, hξp, -⟩ := CylinderSobolev.mem_testSection_iff.1 ξ.property
  filter_upwards [Φ.coeFn_transfer hN _,
    Φ.quasiMeasurePreserving_bandCoord.ae (StripSobolev.coeFn_jetLp 2 ξ), Φ.ae_ne_center]
    with z h₁ h₂ hzc
  set ζ := Φ.bandCoord z
  have hφ : Φ.chart ζ = z := Φ.chart_bandCoord hzc
  -- The jet of the transferred section only depends on the section near `z`.
  have hjet : ConformalSobolev.jet ρ (Φ.transferSection β ξ) z =
      ConformalSobolev.jet ρ (fun z ↦ β z • (ξ : ℝ × ℝ → V) (Φ.bandCoord z)) z := by
    have he := Φ.transferSection_eventuallyEq β (ξ : ℝ × ℝ → V) hzc
    rw [ConformalSobolev.jet_apply, ConformalSobolev.jet_apply, he.eq_of_nhds, he.fderiv_eq]
  rw [h₁, h₂, hjet, ← hφ, Φ.jet_smul_comp_bandCoord_chart ρ hξp (hφ ▸ hψ z hzc)
    (hβ.differentiable one_ne_zero _)]

/-- *The transfer along a conformal band chart maps $`W^{1,2}` of the cylinder into
$`W^{1,2}_0(U)`.* Let the band coordinates read $`C^2` sections of the cylinder of period one in the
angular coordinate as $`C^2` maps away from the center. For a $`C^2` cutoff {lean}`β` vanishing near
every point outside {lean}`U` other than the center, with an essentially bounded jet coefficient,
the transfer of an element of $`W^{1,2}(\mathbb{R} \times S^1, V)` lies in $`W^{1,2}_0(U, V)` for
the weight {lean}`ρ`. -/
theorem transfer_mem_H1 {ρ β : ℝ × ℝ → ℝ}
    (hψ : ∀ ξ : ℝ × ℝ → V, ContDiff ℝ 2 ξ → (∀ s t, ξ (s, t + 1) = ξ (s, t)) →
      ∀ z, z ≠ Φ.center → ContDiffAt ℝ 2 (ξ ∘ Φ.bandCoord) z)
    (hβ : ContDiff ℝ 2 β) (hβU : ∀ z ∈ tsupport β, z ≠ Φ.center → z ∈ U)
    (hN : MemLp (Φ.transferCoeff (V := V) ρ β) ∞ StripSobolev.stripMeasure)
    {f : Lp (V × V × V) 2 StripSobolev.stripMeasure} (hf : f ∈ CylinderSobolev.H1 V) :
    Φ.transfer ρ β f ∈ ConformalSobolev.H1 V U ρ := by
  refine StripSobolev.jetClosure_subset_of_isClosed
    (s := Φ.transfer ρ β ⁻¹' (ConformalSobolev.H1 V U ρ :
      Set (Lp (V × V × V) 2 (volume.restrict U))))
    (ConformalSobolev.isClosed_H1.preimage (Φ.transfer ρ β).continuous) ?_ hf
  rintro _ ⟨ξ, rfl⟩
  obtain ⟨hξ2, hξp, -⟩ := CylinderSobolev.mem_testSection_iff.1 ξ.property
  have hξψ := hψ ξ hξ2 hξp
  exact ConformalSobolev.jetSubmodule_le_H1 (ConformalSobolev.mem_jetSubmodule_iff.2
    ⟨_, Φ.transferSection_mem_testSection hβ hβU ξ.property hξψ,
      Φ.transfer_jetLp_ae_eq (hβ.of_le one_le_two) hN ξ
        fun z hz ↦ (hξψ z hz).differentiableAt two_ne_zero⟩)

/-- *The transfer along a conformal band chart on $`W^{1,2}`.* Under the hypotheses of
{name}`transfer_mem_H1`, the transfer along the chart, as a bounded operator from
$`W^{1,2}(\mathbb{R} \times S^1, V)` to $`W^{1,2}_0(U, V)` for the weight {lean}`ρ`. -/
def transferH1 {ρ β : ℝ × ℝ → ℝ}
    (hψ : ∀ ξ : ℝ × ℝ → V, ContDiff ℝ 2 ξ → (∀ s t, ξ (s, t + 1) = ξ (s, t)) →
      ∀ z, z ≠ Φ.center → ContDiffAt ℝ 2 (ξ ∘ Φ.bandCoord) z)
    (hβ : ContDiff ℝ 2 β) (hβU : ∀ z ∈ tsupport β, z ≠ Φ.center → z ∈ U)
    (hN : MemLp (Φ.transferCoeff (V := V) ρ β) ∞ StripSobolev.stripMeasure) :
    CylinderSobolev.H1 V →L[ℝ] ConformalSobolev.H1 V U ρ :=
  ((Φ.transfer ρ β).comp (CylinderSobolev.H1 V).subtypeL).codRestrict _ fun x ↦
    Φ.transfer_mem_H1 hψ hβ hβU hN x.property

/-- As an $`L^2` jet, the transfer on $`W^{1,2}` is the transfer along the chart. -/
@[simp]
theorem coe_transferH1 {ρ β : ℝ × ℝ → ℝ}
    (hψ : ∀ ξ : ℝ × ℝ → V, ContDiff ℝ 2 ξ → (∀ s t, ξ (s, t + 1) = ξ (s, t)) →
      ∀ z, z ≠ Φ.center → ContDiffAt ℝ 2 (ξ ∘ Φ.bandCoord) z)
    (hβ : ContDiff ℝ 2 β) (hβU : ∀ z ∈ tsupport β, z ≠ Φ.center → z ∈ U)
    (hN : MemLp (Φ.transferCoeff (V := V) ρ β) ∞ StripSobolev.stripMeasure)
    (x : CylinderSobolev.H1 V) :
    (Φ.transferH1 hψ hβ hβU hN x : Lp (V × V × V) 2 (volume.restrict U)) =
      Φ.transfer ρ β (x : Lp (V × V × V) 2 StripSobolev.stripMeasure) :=
  (rfl)

/-- *First-order operators read along a conformal band chart.* A first-order operator on {lean}`U`
with an essentially bounded coefficient field {lean}`M` on conformal jets, applied to the transfer
of an $`L^2` jet {lean}`f` along the chart, is the transfer, by the $`L^2` isometry, of the
first-order operator on the strip whose coefficient field at $`\zeta` is $`M(\varphi(\zeta))`
composed with the jet coefficient of the transfer. -/
theorem jetOperator_transfer {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {ρ β : ℝ × ℝ → ℝ} (hN : MemLp (Φ.transferCoeff (V := V) ρ β) ∞ StripSobolev.stripMeasure)
    {M : ℝ × ℝ → V × V × V →L[ℝ] W} (hM : MemLp M ∞ (volume.restrict U))
    (f : Lp (V × V × V) 2 StripSobolev.stripMeasure) :
    jetOperator 2 (volume.restrict U) M (Φ.transfer ρ β f) =
      Φ.lpEquiv (jetOperator 2 StripSobolev.stripMeasure
        (fun ζ ↦ (M (Φ.chart ζ)).comp (Φ.transferCoeff ρ β ζ)) f) :=
  Φ.isLpScale_scale.jetOperator_lpEquiv_jetOperator hN hM f

/-- *First-order operators read back along a conformal band chart.* The value of a first-order
operator on {lean}`U` with an essentially bounded coefficient field {lean}`M` on conformal jets,
read back along the chart by the inverse $`L^2` isometry, is the first-order operator on the strip
with the coefficient field $`M \circ \varphi` applied to the jet read back along the chart. -/
theorem lpEquiv_symm_jetOperator {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {M : ℝ × ℝ → V × V × V →L[ℝ] W} (hM : MemLp M ∞ (volume.restrict U))
    (f : Lp (V × V × V) 2 (volume.restrict U)) :
    Φ.lpEquiv.symm (jetOperator 2 (volume.restrict U) M f) =
      jetOperator 2 StripSobolev.stripMeasure (fun ζ ↦ M (Φ.chart ζ)) (Φ.lpEquiv.symm f) :=
  Φ.isLpScale_scale.lpEquiv_symm_jetOperator hM f

end Transfer

end ConformalBandChart

end TauCeti
