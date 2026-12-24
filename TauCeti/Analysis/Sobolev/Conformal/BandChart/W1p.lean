/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Conformal.BandChart.AreaMeasure
import TauCeti.Data.ENNReal.Inv
import scripts.DocRoles

set_option doc.verso true

/-!
# Transfer of $`W^{1,p}` between the cylinder and a planar domain along a conformal band chart

Let $`\Phi` be a conformal band chart of a domain $`U \subseteq \mathbb{R} \times \mathbb{R}`
({name}`TauCeti.ConformalBandChart`), with chart $`\varphi`, band coordinates $`\psi` and conformal
scale $`r`, and let $`\rho` be a conformal weight on $`U`
({name}`TauCeti.ConformalSobolev.IsWeight`). The nonlinear Floer operator on a surface with
cylindrical ends lives on $`W^{1,p}`, $`p > 2`, of the metric $`\rho (ds^2 + dt^2)`
({name}`TauCeti.ConformalSobolev.W1p`), normed by the $`L^p` norm of the orthonormal jet
$`(\xi, \rho^{-1/2} \partial s \xi, \rho^{-1/2} \partial t \xi)` for the area measure $`\rho ds dt`.
This file is the $`W^{1,p}` counterpart of the $`W^{1,2}` transfer of
{module}`TauCeti.Analysis.Sobolev.Conformal.BandChart`, which uses Lebesgue measure on $`U` and the
conformal invariance of the $`L^2` norm of a one-form; for $`p \ne 2` that invariance fails and the
conformal factor $`c = r \sqrt{\rho}` of the metric read in the chart enters with the power
$`2 / p`.

* *The $`L^p` isometry.* Along the chart, the area measure $`\rho ds dt` is $`c^2 ds dt`, for
  $`c^2 = \rho(\varphi) r^2` ({name}`TauCeti.ConformalBandChart.lintegral_areaMeasure_eq`). So with
  the *area scale* $`a = c^{2 / p}` ({forward}`TauCeti.ConformalBandChart.areaScale`), whose $`p`-th
  power is $`c^2` ({forward}`TauCeti.ConformalBandChart.areaScale_rpow`), is an $`L^p` scale for the
  area measure ({forward}`TauCeti.ConformalBandChart.isLpScale_areaScale`), and
  $`h \mapsto (h / a) \circ \psi` is a linear isometric equivalence
  {forward}`TauCeti.ConformalBandChart.areaLpEquiv` from $`L^p` of the strip
  $`\mathbb{R} \times [0, 1]` onto $`L^p(U, \rho ds dt)` for $`1 \le p < \infty`, with inverse
  $`g \mapsto a \cdot (g \circ \varphi)`: the $`L^p` isometry
  {name}`TauCeti.ConformalBandChart.IsLpScale.lpEquiv` of the area scale.
* *The jet coefficient.* The orthonormal jet of the transferred section
  $`\beta \cdot (\xi \circ \psi)` ({name}`TauCeti.ConformalBandChart.transferSection`) at
  $`\varphi(\zeta)` is $`1 / c` times the image of the jet $`(\xi, \partial s \xi, \partial t \xi)`
  of $`\xi` at $`\zeta` under the jet coefficient of the transfer
  {name}`TauCeti.ConformalBandChart.transferCoeff`. Splitting $`1 / c = c^{2 / p - 1} / a`, the
  factor $`1 / a` is absorbed by the isometry, and the *$`W^{1,p}` jet coefficient*
  $`c^{2 / p - 1} \cdot \operatorname{transferCoeff}`
  ({forward}`TauCeti.ConformalBandChart.areaTransferCoeff`) is what the transfer applies on the
  strip ({forward}`TauCeti.ConformalBandChart.orthonormalJet_transferSection_chart`). For $`p = 2`
  it is the jet coefficient of the $`W^{1,2}` transfer
  ({forward}`TauCeti.ConformalBandChart.areaTransferCoeff_two`), and it is bounded in terms of $`c`,
  $`\beta` and $`r \, d\beta` ({forward}`TauCeti.ConformalBandChart.norm_areaTransferCoeff_le`), and
  measurable when the jet coefficient of the $`W^{1,2}` transfer is
  ({forward}`TauCeti.ConformalBandChart.aestronglyMeasurable_areaTransferCoeff`). For $`p \ge 2` the
  power of $`c` is nonpositive, so where $`c \ge m > 0` the $`W^{1,p}` jet coefficient is at most
  $`m^{2 / p - 1}` times the jet coefficient of the $`W^{1,2}` transfer
  ({forward}`TauCeti.ConformalBandChart.norm_areaTransferCoeff_le_mul_norm_transferCoeff`), and it
  is essentially bounded when that one is
  ({forward}`TauCeti.ConformalBandChart.memLp_areaTransferCoeff_of_le`). On the end charts of the
  pair of pants $`c \ge 2\pi`.
* *Orthonormal jets read in the chart.* Conversely, the orthonormal jet of a map $`f` at
  $`\varphi(\zeta)` is the image of the jet of $`f \circ \varphi` at $`\zeta` under the $`W^{1,p}`
  jet coefficient with the cutoff $`1`, divided by the area scale
  ({forward}`TauCeti.ConformalBandChart.orthonormalJet_chart`). Where $`1 \le c \le M` that
  coefficient is at most $`M(M + 2)`
  ({forward}`TauCeti.ConformalBandChart.norm_areaTransferCoeff_one_le`). So on a part of $`U` which
  the chart reads as the part $`s > T` of the strip, where $`1 \le c \le M`, the
  $`L^p(U, \rho ds dt)` norm of an orthonormal jet is at most $`M(M + 2)` times the $`L^p` norm on
  the strip of the jet read in the chart
  ({forward}`TauCeti.ConformalBandChart.eLpNorm_indicator_orthonormalJet_le`), a case of the bound
  from any bound of that coefficient on any part of the strip
  ({forward}`TauCeti.ConformalBandChart.eLpNorm_indicator_orthonormalJet_le_of_norm_areaTransferCoeff_le`).
  This is how $`L^p` norms on the ends of a surface are estimated from the strip.
* *Transfer of $`W^{1,p}`.* For an essentially bounded $`W^{1,p}` jet coefficient, the first-order
  operator of that coefficient followed by the isometry,
  {forward}`TauCeti.ConformalBandChart.areaTransfer`, sends the jet of every test section of the
  cylinder to the orthonormal jet of its transfer
  ({forward}`TauCeti.ConformalBandChart.areaTransfer_jetLp_ae_eq`), so it maps
  $`W^{1,p}(\mathbb{R} \times S^1, V)` ({name}`TauCeti.CylinderSobolev.W1p`) into $`W^{1,p}_0(U, V)`
  ({forward}`TauCeti.ConformalBandChart.areaTransfer_mem_W1p`), as the bounded operator
  {forward}`TauCeti.ConformalBandChart.transferW1p`.
* *Operators along the transfer.* A first-order operator on $`U` with an essentially bounded
  coefficient field $`M` on orthonormal jets, such as the $`W^{1,p}` realization
  {name (scope := "TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Section")}`TauCeti.SymplecticForm.floerConformalW1pOperator`
  of the linearized Floer operator, applied after the transfer, is the isometry applied after the
  first-order operator on the strip with coefficient field
  $`\zeta \mapsto M(\varphi(\zeta)) \circ \operatorname{areaTransferCoeff}(\zeta)`
  ({forward}`TauCeti.ConformalBandChart.jetOperator_areaTransfer`); conversely, read back along the
  chart it is the operator of $`M \circ \varphi`
  ({forward}`TauCeti.ConformalBandChart.areaLpEquiv_symm_jetOperator`).

These are the changes of variables that splice inverses of cylinder operators into operators on
$`W^{1,p}_0` of a surface with cylindrical ends, as for the parametrices and the uniformly bounded
right inverses of linear gluing, in the Sobolev setting of the Newton iteration
({name (scope := "TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Newton")}`TauCeti.SymplecticForm.exists_mem_range_norm_le_ae_floerConformal_add`).

## Main definitions

* {forward}`TauCeti.ConformalBandChart.areaScale`: the area scale $`(r \sqrt{\rho})^{2 / p}` of the
  chart.
* {forward}`TauCeti.ConformalBandChart.areaLpEquiv`: the $`L^p` isometry between the strip and $`U`
  with its area measure.
* {forward}`TauCeti.ConformalBandChart.areaTransferCoeff`: the $`W^{1,p}` jet coefficient of the
  transfer.
* {forward}`TauCeti.ConformalBandChart.areaTransfer`: the transfer of $`L^p` jets along the chart.
* {forward}`TauCeti.ConformalBandChart.transferW1p`: the transfer as an operator from $`W^{1,p}` of
  the cylinder to $`W^{1,p}_0(U)`.

## References

* D. McDuff and D. Salamon, _J-holomorphic curves and symplectic topology_, 2nd ed., Section 3.1
  and Appendix B, on Sobolev spaces on punctured Riemann surfaces with cylindrical ends.
-/

public section

noncomputable section

open Set Function Filter MeasureTheory TauCeti.ConformalSobolev
open scoped ENNReal Topology

namespace TauCeti

namespace ConformalBandChart

variable {U : Set (ℝ × ℝ)} (Φ : ConformalBandChart U) {ρ : ℝ × ℝ → ℝ}

/-! ### The $`L^p` isometry between the strip and the domain with its area measure -/

section Lp

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {p : ℝ≥0∞}

/-- The *area scale* of a conformal band chart for the exponent {lean}`p`: at a point {lean}`ζ` of
the cylinder, the conformal factor $`r \sqrt{\rho}` of the metric $`\rho (ds^2 + dt^2)` read in the
chart, raised to the power $`2 / p`. Its {lean}`p`-th power $`\rho(\varphi(\zeta)) r^2` is the
density of the area measure $`\rho ds dt` read in the chart
({forward}`ConformalBandChart.areaScale_rpow`), so it is an $`L^p` scale for the area measure
({forward}`ConformalBandChart.isLpScale_areaScale`), and dividing by it carries $`L^p` of the strip
isometrically to $`L^p(U, \rho ds dt)` ({forward}`ConformalBandChart.areaLpEquiv`). -/
def areaScale (p : ℝ≥0∞) (ρ : ℝ × ℝ → ℝ) (ζ : ℝ × ℝ) : ℝ :=
  (Φ.scale ζ * √(ρ (Φ.chart ζ))) ^ (2 / p.toReal)

theorem areaScale_def (ζ : ℝ × ℝ) :
    Φ.areaScale p ρ ζ = (Φ.scale ζ * √(ρ (Φ.chart ζ))) ^ (2 / p.toReal) :=
  (rfl)

/-- The area scale is nonnegative. -/
theorem areaScale_nonneg (ζ : ℝ × ℝ) : 0 ≤ Φ.areaScale p ρ ζ :=
  Real.rpow_nonneg (mul_nonneg (Φ.scale_pos ζ).le (Real.sqrt_nonneg _)) _

/-- The area scale is positive where the weight read in the chart is. -/
theorem areaScale_pos {ζ : ℝ × ℝ} (hζ : 0 < ρ (Φ.chart ζ)) : 0 < Φ.areaScale p ρ ζ :=
  Real.rpow_pos_of_pos (mul_pos (Φ.scale_pos ζ) (Real.sqrt_pos.2 hζ)) _

/-- The {lean}`p`-th power of the area scale is the density $`\rho(\varphi(\zeta)) r^2` of the area
measure read in the chart. -/
theorem areaScale_rpow (hp₀ : p ≠ 0) (hp : p ≠ ∞) {ζ : ℝ × ℝ} (hζ : 0 ≤ ρ (Φ.chart ζ)) :
    Φ.areaScale p ρ ζ ^ p.toReal = ρ (Φ.chart ζ) * Φ.scale ζ ^ 2 := by
  rw [areaScale_def, ← Real.rpow_mul (mul_nonneg (Φ.scale_pos ζ).le (Real.sqrt_nonneg _)),
    div_mul_cancel₀ _ (ENNReal.toReal_ne_zero.2 ⟨hp₀, hp⟩), Real.rpow_two, mul_pow,
    Real.sq_sqrt hζ, mul_comm]

/-- The area scale is almost everywhere measurable on the strip. -/
theorem aemeasurable_areaScale (hρ : IsWeight U ρ) :
    AEMeasurable (Φ.areaScale p ρ) StripSobolev.stripMeasure :=
  (Φ.aemeasurable_scale_mul_sqrt_comp_chart hρ).pow_const _

/-- For $`0 < p < \infty` and a weight {lean}`ρ` on {lean}`U`, the area scale is an $`L^p` scale for
the area measure $`\rho ds dt`: by the change of variables
{name}`ConformalBandChart.lintegral_areaMeasure_eq`, the integral for the area measure is the
integral on the strip, with the density $`\rho(\varphi(\zeta)) r^2`, the {lean}`p`-th power of the
area scale, of the integrand read in the chart. -/
theorem isLpScale_areaScale (hρ : IsWeight U ρ) (hp₀ : p ≠ 0) (hp : p ≠ ∞) :
    Φ.IsLpScale (areaMeasure U ρ) p (Φ.areaScale p ρ) where
  ne_zero := hp₀
  ne_top := hp
  absolutelyContinuous := areaMeasure_absolutelyContinuous
  quasiMeasurePreserving_chart := Φ.quasiMeasurePreserving_chart_areaMeasure hρ
  aemeasurable := Φ.aemeasurable_areaScale hρ
  ae_ne_zero := (Φ.ae_pos_comp_chart hρ).mono fun _ hζ ↦ (Φ.areaScale_pos hζ).ne'
  lintegral_eq G := by
    rw [Φ.lintegral_areaMeasure_eq (hρ.continuousOn.aemeasurable hρ.isOpen.measurableSet)]
    refine lintegral_congr_ae ?_
    filter_upwards [Φ.ae_pos_comp_chart hρ] with ζ hζ
    rw [Real.eNorm_eq_ofReal (Φ.areaScale_nonneg ζ),
      ENNReal.ofReal_rpow_of_nonneg (Φ.areaScale_nonneg ζ) ENNReal.toReal_nonneg,
      Φ.areaScale_rpow hp₀ hp hζ.le]

variable [Fact (1 ≤ p)]

/-- *The $`L^p` isometry along a conformal band chart for the area measure.* For $`1 \le p < \infty`
and a weight {lean}`ρ` on {lean}`U`, the chart $`\varphi` identifies $`L^p` of the strip
$`\mathbb{R} \times [0, 1]` isometrically with $`L^p(U, \rho ds dt)`: a function $`h` on the strip
goes to $`z \mapsto h(\zeta) / a(\zeta)` for the band coordinates $`\zeta` of $`z` and the area
scale $`a = (r \sqrt{\rho})^{2 / p}` ({forward}`coeFn_areaLpEquiv`), and the inverse multiplies a
function on {lean}`U` read in the chart by the area scale ({forward}`coeFn_areaLpEquiv_symm`). It is
the $`L^p` isometry of the area scale ({name}`ConformalBandChart.isLpScale_areaScale`). -/
def areaLpEquiv (hρ : IsWeight U ρ) (hp : p ≠ ∞) :
    Lp W p StripSobolev.stripMeasure ≃ₗᵢ[ℝ] Lp W p (areaMeasure U ρ) :=
  (Φ.isLpScale_areaScale hρ (zero_lt_one.trans_le Fact.out).ne' hp).lpEquiv

/-- The $`L^p` isometry along the chart for the area measure is the $`L^p` isometry of the area
scale. -/
theorem areaLpEquiv_def (hρ : IsWeight U ρ) (hp : p ≠ ∞) :
    Φ.areaLpEquiv (W := W) hρ hp =
      (Φ.isLpScale_areaScale hρ (zero_lt_one.trans_le Fact.out).ne' hp).lpEquiv :=
  (rfl)

/-- The inverse of the $`L^p` isometry along the chart reads a function on {lean}`U` in the chart
and multiplies it by the area scale. -/
theorem coeFn_areaLpEquiv_symm (hρ : IsWeight U ρ) (hp : p ≠ ∞) (g : Lp W p (areaMeasure U ρ)) :
    (Φ.areaLpEquiv hρ hp).symm g =ᵐ[StripSobolev.stripMeasure]
      fun ζ ↦ Φ.areaScale p ρ ζ • g (Φ.chart ζ) :=
  IsLpScale.coeFn_lpEquiv_symm _ g

/-- The $`L^p` isometry along the chart reads a function on the strip in the band coordinates and
divides it by the area scale. -/
theorem coeFn_areaLpEquiv (hρ : IsWeight U ρ) (hp : p ≠ ∞)
    (h : Lp W p StripSobolev.stripMeasure) :
    Φ.areaLpEquiv hρ hp h =ᵐ[areaMeasure U ρ]
      fun z ↦ (Φ.areaScale p ρ (Φ.bandCoord z))⁻¹ • h (Φ.bandCoord z) :=
  IsLpScale.coeFn_lpEquiv _ h

end Lp

/-! ### The jet coefficient of the transfer on $`W^{1,p}` -/

section Jet

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {p : ℝ≥0∞}

/-- The *$`W^{1,p}` jet coefficient of the transfer along a conformal band chart*: the jet
coefficient of the transfer ({name}`ConformalBandChart.transferCoeff`) times $`c^{2 / p - 1}`, for
the conformal factor $`c = r \sqrt{\rho}` read in the chart. Together with the $`L^p` isometry
{name}`ConformalBandChart.areaLpEquiv` it sends the jet of a section of the cylinder to the
orthonormal jet of its transfer
({forward}`ConformalBandChart.orthonormalJet_transferSection_chart`). For $`p = 2` it is the jet
coefficient of the transfer. -/
def areaTransferCoeff (p : ℝ≥0∞) (ρ β : ℝ × ℝ → ℝ) (ζ : ℝ × ℝ) : V × V × V →L[ℝ] V × V × V :=
  (Φ.scale ζ * √(ρ (Φ.chart ζ))) ^ (2 / p.toReal - 1) • Φ.transferCoeff ρ β ζ

theorem areaTransferCoeff_def (β : ℝ × ℝ → ℝ) (ζ : ℝ × ℝ) :
    Φ.areaTransferCoeff (V := V) p ρ β ζ =
      (Φ.scale ζ * √(ρ (Φ.chart ζ))) ^ (2 / p.toReal - 1) • Φ.transferCoeff ρ β ζ :=
  (rfl)

/-- For $`p = 2` the $`W^{1,p}` jet coefficient of the transfer is the jet coefficient of the
transfer. -/
@[simp]
theorem areaTransferCoeff_two (β : ℝ × ℝ → ℝ) :
    Φ.areaTransferCoeff (V := V) 2 ρ β = Φ.transferCoeff ρ β := by
  ext1 ζ
  rw [areaTransferCoeff_def]
  norm_num

/-- A bound on the $`W^{1,p}` jet coefficient of the transfer along a conformal band chart, at
$`w = \varphi(\zeta)` with conformal scale $`r` and conformal factor $`c = r \sqrt{\rho}(w)`:
$`c^{2 / p - 1} (c |\beta(w)| + r \|d\beta(w)\| + 2 |\beta(w)|)`. -/
theorem norm_areaTransferCoeff_le (β : ℝ × ℝ → ℝ) (ζ : ℝ × ℝ) :
    ‖Φ.areaTransferCoeff (V := V) p ρ β ζ‖ ≤
      (Φ.scale ζ * √(ρ (Φ.chart ζ))) ^ (2 / p.toReal - 1) *
        (Φ.scale ζ * (√(ρ (Φ.chart ζ)) * |β (Φ.chart ζ)|) +
          Φ.scale ζ * ‖fderiv ℝ β (Φ.chart ζ)‖ + 2 * |β (Φ.chart ζ)|) := by
  have hc : 0 ≤ (Φ.scale ζ * √(ρ (Φ.chart ζ))) ^ (2 / p.toReal - 1) :=
    Real.rpow_nonneg (mul_nonneg (Φ.scale_pos ζ).le (Real.sqrt_nonneg _)) _
  rw [areaTransferCoeff_def, norm_smul, Real.norm_of_nonneg hc]
  exact mul_le_mul_of_nonneg_left (Φ.norm_transferCoeff_le ρ β ζ) hc

/-- For $`p \ge 2`, where the conformal factor $`r \sqrt{\rho}` read in the chart is at least
$`m > 0`, the $`W^{1,p}` jet coefficient of the transfer is at most $`m^{2 / p - 1}` times the jet
coefficient of the transfer. -/
theorem norm_areaTransferCoeff_le_mul_norm_transferCoeff (hp : 2 ≤ p) (β : ℝ × ℝ → ℝ) {m : ℝ}
    (hm : 0 < m) {ζ : ℝ × ℝ} (hc : m ≤ Φ.scale ζ * √(ρ (Φ.chart ζ))) :
    ‖Φ.areaTransferCoeff (V := V) p ρ β ζ‖ ≤
      m ^ (2 / p.toReal - 1) * ‖Φ.transferCoeff (V := V) ρ β ζ‖ := by
  -- The exponent `2 / p - 1` is nonpositive, also for `p = ∞`, where `2 / p.toReal = 0`.
  have hexp : 2 / p.toReal - 1 ≤ 0 :=
    sub_nonpos.2 (by simpa using (ENNReal.natCast_div_toReal_mem_Icc (n := 2) (by simpa)).2)
  rw [areaTransferCoeff_def, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hm hc hexp) (norm_nonneg _)

/-- The $`W^{1,p}` jet coefficient of the transfer is almost everywhere strongly measurable on the
strip if the jet coefficient of the transfer is. -/
theorem aestronglyMeasurable_areaTransferCoeff (hρ : IsWeight U ρ) {β : ℝ × ℝ → ℝ}
    (hN : AEStronglyMeasurable (Φ.transferCoeff (V := V) ρ β) StripSobolev.stripMeasure) :
    AEStronglyMeasurable (Φ.areaTransferCoeff (V := V) p ρ β) StripSobolev.stripMeasure :=
  ((Φ.aemeasurable_scale_mul_sqrt_comp_chart hρ).pow_const _).aestronglyMeasurable.smul hN

/-- For $`p \ge 2`, the $`W^{1,p}` jet coefficient of the transfer is essentially bounded if the jet
coefficient of the transfer is and the conformal factor $`r \sqrt{\rho}` read in the chart is almost
everywhere bounded below by some $`m > 0`. -/
theorem memLp_areaTransferCoeff_of_le (hρ : IsWeight U ρ) (hp : 2 ≤ p) {β : ℝ × ℝ → ℝ}
    (hN : MemLp (Φ.transferCoeff (V := V) ρ β) ∞ StripSobolev.stripMeasure) {m : ℝ} (hm : 0 < m)
    (hc : ∀ᵐ ζ ∂StripSobolev.stripMeasure, m ≤ Φ.scale ζ * √(ρ (Φ.chart ζ))) :
    MemLp (Φ.areaTransferCoeff (V := V) p ρ β) ∞ StripSobolev.stripMeasure :=
  (hN.const_smul (m ^ (2 / p.toReal - 1))).of_le
    (Φ.aestronglyMeasurable_areaTransferCoeff hρ hN.aestronglyMeasurable)
    (hc.mono fun ζ hζ ↦ by
      rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hm.le _)]
      exact Φ.norm_areaTransferCoeff_le_mul_norm_transferCoeff hp β hm hζ)

/-- *Orthonormal jets along a conformal band chart.* Let {lean}`ξ` be a section of the cylinder of
period one in the angular coordinate whose reading $`\xi \circ \psi` in the band coordinates is
differentiable at $`w = \varphi(\zeta)`, let {lean}`β` be differentiable at $`w`, and let
$`\rho(w) > 0`. Then the orthonormal jet of $`\beta \cdot (\xi \circ \psi)` at $`w` is the image of
the jet of {lean}`ξ` at {lean}`ζ` under the $`W^{1,p}` jet coefficient of the transfer, divided by
the area scale. -/
theorem orthonormalJet_transferSection_chart {β : ℝ × ℝ → ℝ} {ξ : ℝ × ℝ → V}
    (hξp : ∀ s t, ξ (s, t + 1) = ξ (s, t)) {ζ : ℝ × ℝ}
    (hξd : DifferentiableAt ℝ (ξ ∘ Φ.bandCoord) (Φ.chart ζ))
    (hβ : DifferentiableAt ℝ β (Φ.chart ζ)) (hζ : 0 < ρ (Φ.chart ζ)) :
    orthonormalJet ρ (Φ.transferSection β ξ) (Φ.chart ζ) =
      (Φ.areaScale p ρ ζ)⁻¹ • Φ.areaTransferCoeff p ρ β ζ (StripSobolev.jet ξ ζ) := by
  have he := Φ.transferSection_eventuallyEq β ξ (Φ.chart_ne_center ζ)
  -- The jet of the transferred section only depends on the section near `φ(ζ)`.
  have hjet : ConformalSobolev.jet ρ (Φ.transferSection β ξ) (Φ.chart ζ) =
      ConformalSobolev.jet ρ (fun z ↦ β z • ξ (Φ.bandCoord z)) (Φ.chart ζ) := by
    rw [ConformalSobolev.jet_apply, ConformalSobolev.jet_apply, he.eq_of_nhds, he.fderiv_eq]
  rw [orthonormalJet_eq_inv_sqrt_smul_jet hζ, hjet, Φ.jet_smul_comp_bandCoord_chart ρ hξp hξd hβ,
    areaTransferCoeff_def, areaScale_def, smul_apply, smul_smul, smul_smul]
  -- The scalars agree: `1 / (√ρ r) = c ^ (2 / p - 1) / c ^ (2 / p)` for `c = r √ρ`.
  have hc : 0 < Φ.scale ζ * √(ρ (Φ.chart ζ)) := mul_pos (Φ.scale_pos ζ) (Real.sqrt_pos.2 hζ)
  have hr := Φ.scale_pos ζ
  rw [Real.rpow_sub hc, Real.rpow_one]
  congr 1
  field_simp

/-- *Orthonormal jets read in a conformal band chart.* At a point $`\varphi(\zeta)` where {lean}`f`
is differentiable and the weight is positive, the orthonormal jet
$`(f, \rho^{-1/2} \partial s f, \rho^{-1/2} \partial t f)` of {lean}`f` is the image of the jet of
$`f \circ \varphi` at {lean}`ζ` under the $`W^{1,p}` jet coefficient of the transfer with the cutoff
$`1`, divided by the area scale. -/
theorem orthonormalJet_chart (p : ℝ≥0∞) {f : ℝ × ℝ → V} {ζ : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f (Φ.chart ζ)) (hζ : 0 < ρ (Φ.chart ζ)) :
    orthonormalJet ρ f (Φ.chart ζ) =
      (Φ.areaScale p ρ ζ)⁻¹ •
        Φ.areaTransferCoeff p ρ (fun _ ↦ 1) ζ (StripSobolev.jet (f ∘ Φ.chart) ζ) := by
  have hc : Φ.chart ζ ≠ Φ.center := Φ.chart_ne_center ζ
  -- Away from the center, reading `f ∘ φ` in the band coordinates gives back `f`.
  have he : (f ∘ Φ.chart) ∘ Φ.bandCoord =ᶠ[𝓝 (Φ.chart ζ)] f := by
    filter_upwards [isOpen_ne.mem_nhds hc] with z hz
    rw [Function.comp_apply, Function.comp_apply, Φ.chart_bandCoord hz]
  have hT : Φ.transferSection (fun _ ↦ 1) (f ∘ Φ.chart) =ᶠ[𝓝 (Φ.chart ζ)] f := by
    filter_upwards [Φ.transferSection_eventuallyEq (fun _ ↦ 1) (f ∘ Φ.chart) hc, he]
      with z hz hz'
    rw [hz, one_smul]
    exact hz'
  have h := Φ.orthonormalJet_transferSection_chart (p := p) (β := fun _ ↦ 1) (ξ := f ∘ Φ.chart)
    (fun s t ↦ by simp only [Function.comp_apply, Φ.chart_add_one])
    (he.differentiableAt_iff.2 hf) (differentiableAt_const (1 : ℝ)) hζ
  rwa [orthonormalJet_apply, hT.eq_of_nhds, hT.fderiv_eq, ← orthonormalJet_apply] at h

/-- Where the conformal factor $`c = r \sqrt{\rho}` read in the chart lies between $`1` and
{lean}`M`, the $`W^{1,p}` jet coefficient of the transfer with the cutoff $`1` is at most
$`M(M + 2)`, for $`p \ge 1`. -/
theorem norm_areaTransferCoeff_one_le [Fact (1 ≤ p)] {M : ℝ} {ζ : ℝ × ℝ}
    (h₁ : 1 ≤ Φ.scale ζ * √(ρ (Φ.chart ζ))) (hM : Φ.scale ζ * √(ρ (Φ.chart ζ)) ≤ M) :
    ‖Φ.areaTransferCoeff (V := V) p ρ (fun _ ↦ 1) ζ‖ ≤ M * (M + 2) := by
  have h := Φ.norm_areaTransferCoeff_le (V := V) (p := p) (ρ := ρ) (fun _ ↦ 1) ζ
  set c := Φ.scale ζ * √(ρ (Φ.chart ζ))
  rw [show fderiv ℝ (fun _ : ℝ × ℝ ↦ (1 : ℝ)) (Φ.chart ζ) = 0 from fderiv_const_apply 1] at h
  simp only [abs_one, mul_one, norm_zero, mul_zero, add_zero] at h
  -- The exponent `2 / p - 1` is at most `1`, also for `p = ∞`, where `2 / p.toReal = 0`.
  have hexp : 2 / p.toReal - 1 ≤ 1 := by
    rcases eq_or_ne p ∞ with rfl | hp
    · simp
    · have h1 : 1 ≤ p.toReal := by
        simpa using ENNReal.toReal_mono hp (Fact.out : 1 ≤ p)
      linarith [div_le_self (zero_le_two : (0 : ℝ) ≤ 2) h1]
  have hpow : c ^ (2 / p.toReal - 1) ≤ c := by
    simpa using Real.rpow_le_rpow_of_exponent_le h₁ hexp
  have h0 : 0 ≤ c ^ (2 / p.toReal - 1) := Real.rpow_nonneg (by linarith) _
  calc _ ≤ c ^ (2 / p.toReal - 1) * (c + 2) := h
    _ ≤ M * (M + 2) := by nlinarith [h0, hpow]

end Jet

/-! ### $`L^p` norms read in the chart -/

section ChartNorm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- *$`L^p` norms of orthonormal jets from the strip.* Let $`1 \le p < \infty` and {lean}`ρ` a
weight on {lean}`U`. Let {lean}`E` be a measurable subset of the plane whose points in the image of
the chart are the images of a set {lean}`A` of the cylinder. If on {lean}`A` the weight read in the
chart is positive, {lean}`f` is differentiable in the chart and the $`W^{1,p}` jet coefficient of
the transfer with the cutoff $`1` is at most {lean}`M`, then the $`L^p(U, \rho ds dt)` norm of the
orthonormal jet of {lean}`f` on {lean}`E` is at most {lean}`M` times the $`L^p` norm on the strip of
the jet of $`f \circ \varphi` on {lean}`A`. -/
theorem eLpNorm_indicator_orthonormalJet_le_of_norm_areaTransferCoeff_le (hρ : IsWeight U ρ)
    (hp : p ≠ ∞) {E A : Set (ℝ × ℝ)} (hE : MeasurableSet E) (hEA : ∀ ζ, Φ.chart ζ ∈ E ↔ ζ ∈ A)
    {M : ℝ} (hM : ∀ ζ ∈ A, ‖Φ.areaTransferCoeff (V := V) p ρ (fun _ ↦ 1) ζ‖ ≤ M)
    (hpos : ∀ ζ ∈ A, 0 < ρ (Φ.chart ζ)) {f : ℝ × ℝ → V}
    (hfm : AEStronglyMeasurable (orthonormalJet ρ f) (areaMeasure U ρ))
    (hf : ∀ ζ ∈ A, DifferentiableAt ℝ f (Φ.chart ζ)) :
    eLpNorm (E.indicator (orthonormalJet ρ f)) p (areaMeasure U ρ) ≤
      ENNReal.ofReal M *
        eLpNorm (A.indicator (StripSobolev.jet (f ∘ Φ.chart))) p StripSobolev.stripMeasure := by
  have ha := Φ.isLpScale_areaScale hρ (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp
  rw [← ha.eLpNorm_smul_comp_chart (hfm.indicator hE)]
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul
    (ha.aemeasurable.aestronglyMeasurable.smul ((hfm.indicator hE).comp_quasiMeasurePreserving
      ha.quasiMeasurePreserving_chart)) (.of_forall fun ζ ↦ ?_) p
  rw [Pi.smul_apply', Function.comp_apply]
  by_cases hζ : ζ ∈ A
  · have ha0 : Φ.areaScale p ρ ζ ≠ 0 := (Φ.areaScale_pos (hpos ζ hζ)).ne'
    rw [indicator_of_mem ((hEA ζ).2 hζ), indicator_of_mem hζ,
      Φ.orthonormalJet_chart p (hf ζ hζ) (hpos ζ hζ), smul_inv_smul₀ ha0]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hM ζ hζ) (norm_nonneg _))
  · simp [indicator_of_notMem (mt (hEA ζ).1 hζ), indicator_of_notMem hζ]

/-- *$`L^p` norms of orthonormal jets beyond a height, from the strip.* Let {lean}`E` be a
measurable set whose points read in the chart are those beyond the height {lean}`T`, and suppose
that beyond {lean}`T` the conformal factor $`r \sqrt{\rho}` read in the chart lies between $`1` and
{lean}`M`. Then for $`1 \le p < \infty` the $`L^p(U, \rho ds dt)` norm on {lean}`E` of the
orthonormal jet of a map {lean}`f`, differentiable along the chart beyond {lean}`T`, is at most
$`M(M + 2)` times the $`L^p` norm on the strip of the jet of $`f \circ \varphi` beyond {lean}`T`. -/
theorem eLpNorm_indicator_orthonormalJet_le (hρ : IsWeight U ρ) (hp : p ≠ ∞)
    {E : Set (ℝ × ℝ)} (hEm : MeasurableSet E) {T M : ℝ} (hE : ∀ ζ, Φ.chart ζ ∈ E ↔ T < ζ.1)
    (hc : ∀ ζ : ℝ × ℝ, T < ζ.1 →
      1 ≤ Φ.scale ζ * √(ρ (Φ.chart ζ)) ∧ Φ.scale ζ * √(ρ (Φ.chart ζ)) ≤ M)
    {f : ℝ × ℝ → V} (hfm : AEStronglyMeasurable (orthonormalJet ρ f) (areaMeasure U ρ))
    (hf : ∀ ζ : ℝ × ℝ, T < ζ.1 → DifferentiableAt ℝ f (Φ.chart ζ)) :
    eLpNorm (E.indicator (orthonormalJet ρ f)) p (areaMeasure U ρ) ≤
      ENNReal.ofReal (M * (M + 2)) *
        eLpNorm ({ζ : ℝ × ℝ | T < ζ.1}.indicator (StripSobolev.jet (f ∘ Φ.chart))) p
          StripSobolev.stripMeasure :=
  Φ.eLpNorm_indicator_orthonormalJet_le_of_norm_areaTransferCoeff_le hρ hp hEm hE
    (fun ζ hζ ↦ Φ.norm_areaTransferCoeff_one_le (hc ζ hζ).1 (hc ζ hζ).2)
    (fun ζ hζ ↦ Real.sqrt_pos.1
      (pos_of_mul_pos_right (one_pos.trans_le (hc ζ hζ).1) (Φ.scale_pos ζ).le))
    hfm hf

end ChartNorm

/-! ### The transfer of $`W^{1,p}` -/

section Transfer

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The *transfer of $`L^p` jets along a conformal band chart*, for $`1 \le p < \infty`, the weight
{lean}`ρ` and the cutoff {lean}`β`: a jet $`(\xi, \partial s \xi, \partial t \xi)` on the strip is
sent by the $`W^{1,p}` jet coefficient of the transfer
({name}`ConformalBandChart.areaTransferCoeff`) and then by the $`L^p` isometry
({name}`ConformalBandChart.areaLpEquiv`) to {lean}`U` with its area measure. Under the hypotheses of
{forward}`ConformalBandChart.areaTransfer_mem_W1p`, it sends the jet of a test section $`\xi` of the
cylinder to the orthonormal jet of the transferred section
({forward}`ConformalBandChart.areaTransfer_jetLp_ae_eq`), so it maps $`W^{1,p}` of the cylinder into
$`W^{1,p}_0(U)`. -/
def areaTransfer (hρ : IsWeight U ρ) (hp : p ≠ ∞) (β : ℝ × ℝ → ℝ) :
    Lp (V × V × V) p StripSobolev.stripMeasure →L[ℝ] Lp (V × V × V) p (areaMeasure U ρ) :=
  (Φ.areaLpEquiv hρ hp).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (jetOperator p StripSobolev.stripMeasure (Φ.areaTransferCoeff p ρ β))

theorem areaTransfer_apply (hρ : IsWeight U ρ) (hp : p ≠ ∞) (β : ℝ × ℝ → ℝ)
    (f : Lp (V × V × V) p StripSobolev.stripMeasure) :
    Φ.areaTransfer hρ hp β f =
      Φ.areaLpEquiv hρ hp (jetOperator p StripSobolev.stripMeasure (Φ.areaTransferCoeff p ρ β) f) :=
  (rfl)

/-- The transfer of an $`L^p` jet along the chart reads it in the band coordinates. -/
theorem coeFn_areaTransfer (hρ : IsWeight U ρ) (hp : p ≠ ∞) {β : ℝ × ℝ → ℝ}
    (hN : MemLp (Φ.areaTransferCoeff (V := V) p ρ β) ∞ StripSobolev.stripMeasure)
    (f : Lp (V × V × V) p StripSobolev.stripMeasure) :
    Φ.areaTransfer hρ hp β f =ᵐ[areaMeasure U ρ] fun z ↦ (Φ.areaScale p ρ (Φ.bandCoord z))⁻¹ •
      Φ.areaTransferCoeff p ρ β (Φ.bandCoord z) (f (Φ.bandCoord z)) :=
  IsLpScale.coeFn_lpEquiv_jetOperator _ hN f

/-- The transfer along the chart is bounded by any bound of its $`W^{1,p}` jet coefficient. -/
theorem norm_areaTransfer_apply_le (hρ : IsWeight U ρ) (hp : p ≠ ∞) {β : ℝ × ℝ → ℝ}
    (hN : MemLp (Φ.areaTransferCoeff (V := V) p ρ β) ∞ StripSobolev.stripMeasure) {τ : ℝ}
    (hτ : ∀ᵐ ζ ∂StripSobolev.stripMeasure, ‖Φ.areaTransferCoeff (V := V) p ρ β ζ‖ ≤ τ)
    (f : Lp (V × V × V) p StripSobolev.stripMeasure) :
    ‖Φ.areaTransfer hρ hp β f‖ ≤ τ * ‖f‖ := by
  rw [areaTransfer_apply, LinearIsometryEquiv.norm_map]
  exact norm_jetOperator_apply_le hN hτ f

/-- *The transfer of the jet of a test section* is the orthonormal jet of the transferred
section, if the test section read in the band coordinates is differentiable away from the
center. -/
theorem areaTransfer_jetLp_ae_eq (hρ : IsWeight U ρ) (hp : p ≠ ∞) {β : ℝ × ℝ → ℝ}
    (hβ : ContDiff ℝ 1 β)
    (hN : MemLp (Φ.areaTransferCoeff (V := V) p ρ β) ∞ StripSobolev.stripMeasure)
    (ξ : CylinderSobolev.testSection V)
    (hψ : ∀ z, z ≠ Φ.center → DifferentiableAt ℝ ((ξ : ℝ × ℝ → V) ∘ Φ.bandCoord) z) :
    Φ.areaTransfer hρ hp β (StripSobolev.jetLp p (CylinderSobolev.testSection V) ξ)
      =ᵐ[areaMeasure U ρ] orthonormalJet ρ (Φ.transferSection β ξ) := by
  obtain ⟨-, hξp, -⟩ := CylinderSobolev.mem_testSection_iff.1 ξ.property
  have ha := Φ.isLpScale_areaScale hρ (zero_lt_one.trans_le Fact.out).ne' hp
  filter_upwards [Φ.coeFn_areaTransfer hρ hp hN _,
    ha.quasiMeasurePreserving_bandCoord.ae (StripSobolev.coeFn_jetLp p ξ),
    ha.ae_ne_center, ae_areaMeasure_mem hρ.isOpen.measurableSet] with z h₁ h₂ hzc hzU
  have hφ : Φ.chart (Φ.bandCoord z) = z := Φ.chart_bandCoord hzc
  have hd : DifferentiableAt ℝ ((ξ : ℝ × ℝ → V) ∘ Φ.bandCoord) (Φ.chart (Φ.bandCoord z)) := by
    rw [hφ]
    exact hψ z hzc
  have hpos : 0 < ρ (Φ.chart (Φ.bandCoord z)) := by
    rw [hφ]
    exact hρ.pos z hzU
  rw [h₁, h₂, ← Φ.orthonormalJet_transferSection_chart hξp hd (hβ.differentiable one_ne_zero _)
    hpos, hφ]

/-- *The transfer along a conformal band chart maps $`W^{1,p}` of the cylinder into
$`W^{1,p}_0(U)`.* Let $`1 \le p < \infty`, let {lean}`ρ` be a weight on {lean}`U`, and let the band
coordinates read $`C^2` sections of the cylinder of period one in the angular coordinate as $`C^2`
maps away from the center. For a $`C^2` cutoff {lean}`β` vanishing near every point outside
{lean}`U` other than the center, with an essentially bounded $`W^{1,p}` jet coefficient, the
transfer of an element of $`W^{1,p}(\mathbb{R} \times S^1, V)` lies in $`W^{1,p}_0(U, V)` for the
metric $`\rho (ds^2 + dt^2)`. -/
theorem areaTransfer_mem_W1p (hρ : IsWeight U ρ) (hp : p ≠ ∞)
    (hψ : ∀ ξ : ℝ × ℝ → V, ContDiff ℝ 2 ξ → (∀ s t, ξ (s, t + 1) = ξ (s, t)) →
      ∀ z, z ≠ Φ.center → ContDiffAt ℝ 2 (ξ ∘ Φ.bandCoord) z)
    {β : ℝ × ℝ → ℝ} (hβ : ContDiff ℝ 2 β) (hβU : ∀ z ∈ tsupport β, z ≠ Φ.center → z ∈ U)
    (hN : MemLp (Φ.areaTransferCoeff (V := V) p ρ β) ∞ StripSobolev.stripMeasure)
    {f : Lp (V × V × V) p StripSobolev.stripMeasure} (hf : f ∈ CylinderSobolev.W1p V p) :
    Φ.areaTransfer hρ hp β f ∈ W1p V U ρ p := by
  have hclosed : IsClosed (W1p V U ρ p : Set (Lp (V × V × V) p (areaMeasure U ρ))) := by
    rw [coe_W1p p hρ]
    exact isClosed_closure
  refine StripSobolev.jetClosure_subset_of_isClosed
    (s := Φ.areaTransfer hρ hp β ⁻¹' (W1p V U ρ p : Set (Lp (V × V × V) p (areaMeasure U ρ))))
    (hclosed.preimage (Φ.areaTransfer hρ hp β).continuous) ?_ hf
  rintro _ ⟨ξ, rfl⟩
  obtain ⟨hξ2, hξp, -⟩ := CylinderSobolev.mem_testSection_iff.1 ξ.property
  have hξψ := hψ ξ hξ2 hξp
  have hmem := Φ.transferSection_mem_testSection hβ hβU ξ.property hξψ
  have heq : Φ.areaTransfer hρ hp β (StripSobolev.jetLp p (CylinderSobolev.testSection V) ξ) =
      ConformalSobolev.jetLp p hρ ⟨_, hmem⟩ :=
    Lp.ext ((Φ.areaTransfer_jetLp_ae_eq hρ hp (hβ.of_le one_le_two) hN ξ
      fun z hz ↦ (hξψ z hz).differentiableAt two_ne_zero).trans
        (ConformalSobolev.coeFn_jetLp p hρ ⟨_, hmem⟩).symm)
  rw [mem_preimage, heq]
  exact jetLp_mem_W1p p hρ _

/-- *The transfer along a conformal band chart on $`W^{1,p}`.* Under the hypotheses of
{name}`ConformalBandChart.areaTransfer_mem_W1p`, the transfer along the chart, as a bounded operator
from $`W^{1,p}(\mathbb{R} \times S^1, V)` to $`W^{1,p}_0(U, V)` for the metric
$`\rho (ds^2 + dt^2)`. -/
def transferW1p (hρ : IsWeight U ρ) (hp : p ≠ ∞)
    (hψ : ∀ ξ : ℝ × ℝ → V, ContDiff ℝ 2 ξ → (∀ s t, ξ (s, t + 1) = ξ (s, t)) →
      ∀ z, z ≠ Φ.center → ContDiffAt ℝ 2 (ξ ∘ Φ.bandCoord) z)
    {β : ℝ × ℝ → ℝ} (hβ : ContDiff ℝ 2 β) (hβU : ∀ z ∈ tsupport β, z ≠ Φ.center → z ∈ U)
    (hN : MemLp (Φ.areaTransferCoeff (V := V) p ρ β) ∞ StripSobolev.stripMeasure) :
    CylinderSobolev.W1p V p →L[ℝ] W1p V U ρ p :=
  ((Φ.areaTransfer hρ hp β).comp (CylinderSobolev.W1p V p).subtypeL).codRestrict _ fun x ↦
    Φ.areaTransfer_mem_W1p hρ hp hψ hβ hβU hN x.property

/-- As an $`L^p` jet, the transfer on $`W^{1,p}` is the transfer along the chart. -/
@[simp]
theorem coe_transferW1p (hρ : IsWeight U ρ) (hp : p ≠ ∞)
    (hψ : ∀ ξ : ℝ × ℝ → V, ContDiff ℝ 2 ξ → (∀ s t, ξ (s, t + 1) = ξ (s, t)) →
      ∀ z, z ≠ Φ.center → ContDiffAt ℝ 2 (ξ ∘ Φ.bandCoord) z)
    {β : ℝ × ℝ → ℝ} (hβ : ContDiff ℝ 2 β) (hβU : ∀ z ∈ tsupport β, z ≠ Φ.center → z ∈ U)
    (hN : MemLp (Φ.areaTransferCoeff (V := V) p ρ β) ∞ StripSobolev.stripMeasure)
    (x : CylinderSobolev.W1p V p) :
    (Φ.transferW1p hρ hp hψ hβ hβU hN x : Lp (V × V × V) p (areaMeasure U ρ)) =
      Φ.areaTransfer hρ hp β (x : Lp (V × V × V) p StripSobolev.stripMeasure) :=
  (rfl)

/-- *First-order operators read along a conformal band chart, on $`W^{1,p}`.* A first-order operator
on {lean}`U` with an essentially bounded coefficient field {lean}`M` on orthonormal jets, for the
area measure, applied to the transfer of an $`L^p` jet {lean}`f` along the chart, is the $`L^p`
isometry applied to the first-order operator on the strip whose coefficient field at $`\zeta` is
$`M(\varphi(\zeta))` composed with the $`W^{1,p}` jet coefficient of the transfer. -/
theorem jetOperator_areaTransfer {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (hρ : IsWeight U ρ) (hp : p ≠ ∞) {β : ℝ × ℝ → ℝ}
    (hN : MemLp (Φ.areaTransferCoeff (V := V) p ρ β) ∞ StripSobolev.stripMeasure)
    {M : ℝ × ℝ → V × V × V →L[ℝ] W} (hM : MemLp M ∞ (areaMeasure U ρ))
    (f : Lp (V × V × V) p StripSobolev.stripMeasure) :
    jetOperator p (areaMeasure U ρ) M (Φ.areaTransfer hρ hp β f) =
      Φ.areaLpEquiv hρ hp (jetOperator p StripSobolev.stripMeasure
        (fun ζ ↦ (M (Φ.chart ζ)).comp (Φ.areaTransferCoeff p ρ β ζ)) f) :=
  IsLpScale.jetOperator_lpEquiv_jetOperator _ hN hM f

/-- *First-order operators read back along a conformal band chart, on $`W^{1,p}`.* The value of a
first-order operator on {lean}`U` with an essentially bounded coefficient field {lean}`M` on
orthonormal jets, read back along the chart by the inverse $`L^p` isometry, is the first-order
operator on the strip with the coefficient field $`M \circ \varphi` applied to the jet read back
along the chart. -/
theorem areaLpEquiv_symm_jetOperator {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (hρ : IsWeight U ρ) (hp : p ≠ ∞) {M : ℝ × ℝ → V × V × V →L[ℝ] W}
    (hM : MemLp M ∞ (areaMeasure U ρ)) (f : Lp (V × V × V) p (areaMeasure U ρ)) :
    (Φ.areaLpEquiv hρ hp).symm (jetOperator p (areaMeasure U ρ) M f) =
      jetOperator p StripSobolev.stripMeasure (fun ζ ↦ M (Φ.chart ζ))
        ((Φ.areaLpEquiv hρ hp).symm f) :=
  IsLpScale.lpEquiv_symm_jetOperator _ hM f

end Transfer

end ConformalBandChart

end TauCeti
