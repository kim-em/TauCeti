/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.DiscreteSeries
public import TauCeti.Analysis.Complex.HolomorphicFunctions.Bergman.Kernel
public import TauCeti.MeasureTheory.Measure.Haar.Matrix.SpecialLinearTwo
import TauCeti.Analysis.Complex.UpperHalfPlane.DiscreteSeries.Continuous
import TauCeti.MeasureTheory.Group.Lattice.SpecialLinearTwo.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Square integrability of the holomorphic discrete series

Let $`\pi_n` be the weight-$`n` action of $`\operatorname{SL}(2, \mathbb{R})` on the weighted
Bergman space $`A^2_n` of the upper half-plane ({name}`TauCeti.holomorphicDiscreteSeries`), and let
$`K_i \in A^2_n` be the reproducing kernel vector of the point $`i`, so that
$`\langle K_i, u \rangle = u(i)`. For the Haar measure on $`\operatorname{SL}(2, \mathbb{R})`
normalized as in {name}`Matrix.SpecialLinearGroup.instMeasureSpaceSL2R` (hyperbolic area on
$`\mathbb{H}` and mass one on the stabilizer of $`i`), the matrix coefficient
$`g \mapsto \langle K_i, \pi_n(g) u \rangle` is square integrable with

$`\int |\langle K_i, \pi_n(g) u \rangle|^2 \, dg = \|u\|^2`

for every $`u \in A^2_n` ({forward}`TauCeti.eLpNorm_inner_discreteSeriesKernelI`). So the matrix
coefficients of $`\pi_n` against $`K_i` are square integrable
({forward}`TauCeti.memLp_inner_discreteSeriesKernelI`, using the strong continuity of $`\pi_n`), and
the coefficient map $`u \mapsto \langle K_i, \pi_n(\cdot) u \rangle` is a linear isometry of
$`A^2_n` into $`L^2(\operatorname{SL}(2, \mathbb{R}))`
({forward}`TauCeti.discreteSeriesKernelICoeff`). For $`n \le 1` the space $`A^2_n` is zero, so the
statement is empty there; nonvanishing of $`A^2_n` and irreducibility of $`\pi_n` for $`n \ge 2`,
and square integrability of the general coefficients $`\langle v, \pi_n(\cdot) u \rangle`, are not
proved here.

The proof is a change of variables. Since $`\operatorname{Im}(g \cdot i) = |j(g, i)|^{-2}`, the
value $`(\pi_n(g^{-1}) u)(i) = j(g, i)^{-n} u(g \cdot i)` satisfies
$`|(\pi_n(g^{-1}) u)(i)|^2 = \operatorname{Im}(g \cdot i)^n |u(g \cdot i)|^2`, a function of
$`g \cdot i` alone. The orbit map $`g \mapsto g \cdot i` carries the Haar measure to the hyperbolic
area $`y^{-2} dx dy` ({name}`Matrix.SpecialLinearGroup.measurePreserving_smul_I`), so the integral
over $`\operatorname{SL}(2, \mathbb{R})` is
$`\int_{\mathbb{H}} y^n |u|^2 y^{-2} \, dx \, dy = \|u\|^2`; the Haar measure is inversion
invariant, which turns $`\pi_n(g^{-1})` into $`\pi_n(g)`.

## Main results

* {forward}`TauCeti.inner_discreteSeriesKernelI_holomorphicDiscreteSeries`: the matrix coefficients
  of $`K_i` are $`\langle K_i, \pi_n(g) x \rangle = j(g^{-1}, i)^{-n} x(g^{-1} \cdot i)`.
* {forward}`TauCeti.discreteSeriesKernelI_eq_zero_iff`: $`K_i = 0` if and only if $`K(i, i) = 0`.
* {forward}`TauCeti.lintegral_enorm_discreteSeriesFun_inv_I_sq`: for $`f` continuous on
  $`\mathbb{H}`, $`\int |(\pi_n(g^{-1}) f)(i)|^2 \, dg = \int |f|^2 y^{n - 2} \, dx \, dy`.
* {forward}`TauCeti.lintegral_enorm_inner_discreteSeriesKernelI_sq` and
  {forward}`TauCeti.eLpNorm_inner_discreteSeriesKernelI`:
  $`\|\langle K_i, \pi_n(\cdot) u \rangle\|_{L^2} = \|u\|`.
* {forward}`TauCeti.memLp_inner_discreteSeriesKernelI`:
  $`\langle K_i, \pi_n(\cdot) u \rangle \in L^2(\operatorname{SL}(2, \mathbb{R}))`.
* {forward}`TauCeti.discreteSeriesKernelICoeff`, the $`\mathbb{C}`-linear isometry
  $`A^2_n \to L^2(\operatorname{SL}(2, \mathbb{R}))` given by the coefficient map
  $`u \mapsto \langle K_i, \pi_n(\cdot) u \rangle`.

## References

* Goodman–de la Harpe–Jones, _Coxeter Graphs and Towers of Algebras_, §3.3, pp. 142–148
  (square-integrable representations and the holomorphic discrete series of
  $`\operatorname{PSL}_2(\mathbb{R})`).
-/

public noncomputable section

open MeasureTheory Set Matrix.SpecialLinearGroup
open scoped ENNReal InnerProductSpace MatrixGroups

namespace TauCeti

variable {n : ℕ}

/-- At the point $`i`,
$`|(\pi_n(g^{-1}) f)(i)|^2 = \operatorname{Im}(g \cdot i)^n |f(g \cdot i)|^2`. -/
theorem enorm_discreteSeriesFun_inv_I_sq (g : SL(2, ℝ)) (f : ℂ → ℂ) :
    ‖discreteSeriesFun n g⁻¹ f (UpperHalfPlane.I : ℂ)‖ₑ ^ 2 =
      ENNReal.ofReal ((g • UpperHalfPlane.I).im ^ n) * ‖f ↑(g • UpperHalfPlane.I)‖ₑ ^ 2 := by
  simpa using ofReal_im_pow_mul_enorm_discreteSeriesFun_sq (n := n) g⁻¹ f UpperHalfPlane.I

/-- *Change of variables to the upper half-plane.* For {lean}`f` continuous on $`\mathbb{H}`,
$`\int |(\pi_n(g^{-1}) f)(i)|^2 \, dg = \int |f|^2 y^{n - 2} \, dx \, dy`, for the Haar measure of
$`\operatorname{SL}(2, \mathbb{R})` that the orbit map $`g \mapsto g \cdot i` carries to the
hyperbolic area. -/
theorem lintegral_enorm_discreteSeriesFun_inv_I_sq {f : ℂ → ℂ}
    (hf : ContinuousOn f UpperHalfPlane.upperHalfPlaneSet) :
    ∫⁻ g : SL(2, ℝ), ‖discreteSeriesFun n g⁻¹ f (UpperHalfPlane.I : ℂ)‖ₑ ^ 2 =
      ∫⁻ z, ‖f z‖ₑ ^ 2 ∂upperHalfPlaneWeightedMeasure (n - 2) := by
  have hcont : Continuous fun τ : UpperHalfPlane ↦ f τ :=
    hf.comp_continuous UpperHalfPlane.continuous_coe fun τ ↦ τ.im_pos
  simp_rw [enorm_discreteSeriesFun_inv_I_sq]
  rw [lintegral_upperHalfPlaneWeightedMeasure, sub_add_cancel]
  simp_rw [Real.rpow_natCast]
  exact measurePreserving_smul_I.lintegral_comp
    (f := fun τ : UpperHalfPlane ↦ ENNReal.ofReal (τ.im ^ n) * ‖f τ‖ₑ ^ 2)
    (((UpperHalfPlane.continuous_im.pow n).measurable.ennreal_ofReal).mul
      (hcont.measurable.eNorm.pow_const 2))

/-- The reproducing kernel vector $`K_i \in A^2_n` of the point $`i`, characterized by
$`\langle K_i, u \rangle = u(i)` ({forward}`TauCeti.inner_discreteSeriesKernelI`). -/
def discreteSeriesKernelI (n : ℕ) : discreteSeriesSpace n :=
  RKHS.kerFun (discreteSeriesSpace n) ⟨Complex.I, mem_upperHalfPlaneOpens.2 (by simp)⟩ 1

/-- Unfolding lemma for {name}`TauCeti.discreteSeriesKernelI`. -/
theorem discreteSeriesKernelI_def (n : ℕ) :
    discreteSeriesKernelI n =
      RKHS.kerFun (discreteSeriesSpace n) ⟨Complex.I, mem_upperHalfPlaneOpens.2 (by simp)⟩ 1 :=
  (rfl)

/-- The reproducing property of $`K_i`: $`\langle K_i, u \rangle = u(i)`. -/
theorem inner_discreteSeriesKernelI (u : discreteSeriesSpace n) :
    ⟪discreteSeriesKernelI n, u⟫_ℂ = WeightedBergmanSpace.representative u Complex.I :=
  WeightedBergmanSpace.kerFun_one_inner _ u

/-- $`K_i` vanishes exactly when its value at $`i` does. -/
theorem discreteSeriesKernelI_eq_zero_iff :
    discreteSeriesKernelI n = 0 ↔
      WeightedBergmanSpace.representative (discreteSeriesKernelI n) Complex.I = 0 := by
  rw [← inner_self_eq_zero (𝕜 := ℂ), inner_discreteSeriesKernelI]

/-- The matrix coefficients of $`K_i` are
$`\langle K_i, \pi_n(g) x \rangle = j(g^{-1}, i)^{-n} x(g^{-1} \cdot i)`. -/
theorem inner_discreteSeriesKernelI_holomorphicDiscreteSeries (g : SL(2, ℝ))
    (x : discreteSeriesSpace n) :
    ⟪discreteSeriesKernelI n, holomorphicDiscreteSeries n g x⟫_ℂ =
      (UpperHalfPlane.denom (mapGL ℝ g⁻¹) Complex.I ^ n)⁻¹ *
        WeightedBergmanSpace.representative x (g⁻¹ • UpperHalfPlane.I : UpperHalfPlane) := by
  rw [inner_discreteSeriesKernelI]
  exact representative_holomorphicDiscreteSeries g x UpperHalfPlane.I

/-- *Square integrability of the $`K_i` matrix coefficients*, integral form: for the kernel vector
$`K_i` of the point $`i`,
$`\int |\langle K_i, \pi_n(g) u \rangle|^2 \, dg = \int |u|^2 y^{n - 2} \, dx \, dy`. -/
theorem lintegral_enorm_inner_discreteSeriesKernelI_sq (u : discreteSeriesSpace n) :
    ∫⁻ g : SL(2, ℝ),
        ‖⟪discreteSeriesKernelI n, holomorphicDiscreteSeries n g u⟫_ℂ‖ₑ ^ 2 =
      ∫⁻ z, ‖WeightedBergmanSpace.representative u z‖ₑ ^ 2
        ∂upperHalfPlaneWeightedMeasure (n - 2) := by
  have hrep (g : SL(2, ℝ)) :
      ⟪discreteSeriesKernelI n, holomorphicDiscreteSeries n g u⟫_ℂ =
        discreteSeriesFun n g (WeightedBergmanSpace.representative u)
          (UpperHalfPlane.I : ℂ) := by
    rw [inner_discreteSeriesKernelI_holomorphicDiscreteSeries, discreteSeriesFun_coe,
      UpperHalfPlane.coe_I]
  simp_rw [hrep]
  rw [← lintegral_inv_eq_self]
  exact lintegral_enorm_discreteSeriesFun_inv_I_sq
    (WeightedBergmanSpace.differentiableOn_representative_upperHalfPlane u).continuousOn

/-- *Square integrability of the $`K_i` matrix coefficients*: for the kernel vector $`K_i` of the
point $`i`, the matrix coefficient $`g \mapsto \langle K_i, \pi_n(g) u \rangle` has $`L^2` norm
$`\|u\|` for the Haar measure of $`\operatorname{SL}(2, \mathbb{R})` normalized by the hyperbolic
area of $`\mathbb{H}` and mass one on the stabilizer of $`i`. So the coefficient map
$`u \mapsto \langle K_i, \pi_n(\cdot) u \rangle` is an isometry of $`A^2_n` into
$`L^2(\operatorname{SL}(2, \mathbb{R}))`; this is trivial when $`A^2_n = 0`, and nonvanishing of
$`A^2_n` is not proved here. -/
theorem eLpNorm_inner_discreteSeriesKernelI (u : discreteSeriesSpace n) :
    eLpNorm (fun g : SL(2, ℝ) ↦
        ⟪discreteSeriesKernelI n, holomorphicDiscreteSeries n g u⟫_ℂ) 2
      volume = ENNReal.ofReal ‖u‖ := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    (continuous_inner_holomorphicDiscreteSeries _ u).aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
  rw [lintegral_enorm_inner_discreteSeriesKernelI_sq,
    WeightedBergmanSpace.lintegral_enorm_representative_sq, ENNReal.ofReal_pow (norm_nonneg u),
    ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

/-- *Square integrability of the $`K_i` matrix coefficients*, {name}`MemLp` form: the matrix
coefficient $`g \mapsto \langle K_i, \pi_n(g) u \rangle` lies in
$`L^2(\operatorname{SL}(2, \mathbb{R}))`. -/
theorem memLp_inner_discreteSeriesKernelI (u : discreteSeriesSpace n) :
    MemLp (fun g : SL(2, ℝ) ↦ ⟪discreteSeriesKernelI n, holomorphicDiscreteSeries n g u⟫_ℂ) 2
      volume :=
  (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 (by
    rw [eLpNorm_inner_discreteSeriesKernelI]
    exact ENNReal.ofReal_lt_top)

/-- *The coefficient map* $`u \mapsto \langle K_i, \pi_n(\cdot) u \rangle` of the kernel vector
$`K_i`, as a linear isometry of $`A^2_n` into $`L^2(\operatorname{SL}(2, \mathbb{R}))` for the Haar
measure normalized as in {name}`Matrix.SpecialLinearGroup.instMeasureSpaceSL2R`. -/
def discreteSeriesKernelICoeff (n : ℕ) :
    discreteSeriesSpace n →ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure SL(2, ℝ)) where
  toFun u := (memLp_inner_discreteSeriesKernelI u).toLp _
  map_add' u v := by
    simp only [map_add, inner_add_right]
    exact MemLp.toLp_add (memLp_inner_discreteSeriesKernelI u)
      (memLp_inner_discreteSeriesKernelI v)
  map_smul' c u := by
    convert MemLp.toLp_const_smul c (memLp_inner_discreteSeriesKernelI u) using 2
    funext g
    simp [inner_smul_right]
  norm_map' u := by
    rw [LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_toLp, eLpNorm_inner_discreteSeriesKernelI,
      ENNReal.toReal_ofReal (norm_nonneg u)]

/-- {lean}`TauCeti.discreteSeriesKernelICoeff n u` is the class of
$`g \mapsto \langle K_i, \pi_n(g) u \rangle`. -/
theorem coeFn_discreteSeriesKernelICoeff (u : discreteSeriesSpace n) :
    discreteSeriesKernelICoeff n u =ᵐ[volume]
      fun g : SL(2, ℝ) ↦ ⟪discreteSeriesKernelI n, holomorphicDiscreteSeries n g u⟫_ℂ :=
  MemLp.coeFn_toLp (memLp_inner_discreteSeriesKernelI u)

end TauCeti
