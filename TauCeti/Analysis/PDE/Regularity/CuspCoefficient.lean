/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.EnergyForm.Sobolev
public import Mathlib.Topology.MetricSpace.Holder
import TauCeti.Analysis.Sobolev.W1p.ContDiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Distribution.TestFunction.Integral
import TauCeti.Topology.MetricSpace.Holder
import scripts.DocRoles

set_option doc.verso true

/-!
# A coefficient with a Hölder cusp

Fix $`0 < \alpha \le 1` and a coordinate $`i` of $`\mathbb{R}^d`. This file studies the
divergence-form equation

$`-\operatorname{div}(a \nabla u) = 0`, $`a(x) = (1 + |x_i|^{\alpha}) I`,

whose coefficient {forward_lean}`TauCeti.PDE.cuspCoefficient α i` is $`\alpha`-Hölder with
constant $`1` ({forward}`TauCeti.PDE.holderWith_matrixBilinearForm_cuspCoefficient`) and
uniformly elliptic on every slab $`|x_i| \le R`
({forward}`TauCeti.PDE.uniformlyEllipticOn_cuspCoefficient`), but no better than
$`\alpha`-Hölder across the hyperplane $`x_i = 0`. The equation depends on $`x_i` only,
and the function

$`u(x) = \int_0^{x_i} (1 + |t|^{\alpha})^{-1} \, dt`

solves it: its flux $`a \nabla u` is the constant unit vector $`e_i`, which is divergence free. Its
gradient $`\nabla u(x) = (1 + |x_i|^{\alpha})^{-1} e_i` is $`\alpha`-Hölder, and no better: it moves
by $`t^{\alpha} / (1 + t^{\alpha})` between $`0` and $`t e_i`. So $`u \in C^{1,\alpha}` exactly
({forward (full := TauCeti.PDE.exists_energyFormH1_cuspCoefficient_eq_zero_and_holderWith_and_not_holderOnWith_gradient)}`exists_energyFormH1_cuspCoefficient_eq_zero_and_holderWith_and_not_holderOnWith_gradient`
in the namespace TauCeti.PDE).

This shows that the interior Schauder estimate for divergence-form equations
({name (scope := "TauCeti.Analysis.PDE.Regularity.DivergenceFormSchauder.Basic")}`TauCeti.PDE.exists_holderOnWith_preciseRepresentative_gradient_of_holderOnWith_matrixBilinearForm`
in the namespace TauCeti.PDE) is sharp in the Hölder exponent of the coefficients: for
$`\alpha`-Hölder coefficients with $`0 < \alpha < 1` it makes $`\nabla u` $`\alpha`-Hölder, and the
example shows that no exponent $`\beta > \alpha` can replace $`\alpha` in its conclusion. The
example itself holds for every $`0 < \alpha \le 1`, and works in every dimension, including
$`d = 1`, where it is the equation $`-((1 + |x|^{\alpha}) u')' = 0` on an interval.

## References

* D. Gilbarg, N. S. Trudinger, _Elliptic Partial Differential Equations of Second Order_,
  Theorem 8.32 (the interior $`C^{1,\alpha}` estimate in divergence form).
* M. Giaquinta, L. Martinazzi, *An Introduction to the Regularity Theory for Elliptic Systems,
  Harmonic Maps and Minimal Graphs*, 2nd ed., Chapter 5 (Schauder estimates for equations in
  divergence form with Hölder continuous coefficients).
-/

public section

noncomputable section

namespace TauCeti

namespace PDE

open InnerProductSpace MeasureTheory Metric Set Filter Topology TopologicalSpace
open scoped ENNReal NNReal Distributions Gradient RealInnerProductSpace

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ℝ≥0}

/-! ### The coefficient -/

/-- The coefficient field $`(1 + |x_i|^{\alpha}) I` on $`\mathbb{R}^d`: uniformly elliptic on
bounded sets and, for $`\alpha \le 1`, {lean}`α`-Hölder, with a cusp along the hyperplane
$`x_i = 0`. -/
def cuspCoefficient (α : ℝ≥0) (i : ι) (x : EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  (1 + |x i| ^ (α : ℝ)) • 1

omit [Fintype ι] in
/-- Unfolding {name}`TauCeti.PDE.cuspCoefficient`. -/
theorem cuspCoefficient_apply (α : ℝ≥0) (i : ι) (x : EuclideanSpace ℝ ι) :
    cuspCoefficient α i x = (1 + |x i| ^ (α : ℝ)) • 1 :=
  (rfl)

omit [DecidableEq ι] in
/-- For $`\alpha \le 1` the cusp $`x \mapsto |x_i|^{\alpha}` is {lean}`α`-Hölder with constant $`1`.
-/
private theorem abs_sub_le_dist_rpow (hα : α ≤ 1) (i : ι) (x y : EuclideanSpace ℝ ι) :
    |(|x i| ^ (α : ℝ)) - |y i| ^ (α : ℝ)| ≤ dist x y ^ (α : ℝ) := by
  have h := ((holderWith_norm_rpow (E := ℝ) hα).comp_lipschitzWith_one
    (LipschitzWith.of_dist_le_mul fun x y : EuclideanSpace ℝ ι ↦ by
      simpa only [NNReal.coe_one, one_mul] using PiLp.dist_apply_le x y i)).dist_le x y
  simpa only [Function.comp_apply, Real.norm_eq_abs, Real.dist_eq, NNReal.coe_one,
    one_mul] using h

/-- The cusp coefficient is uniformly elliptic with constants $`1` and $`1 + R^{\alpha}` on the slab
$`|x_i| \le R`, in particular on the ball of radius {lean}`R` about the origin. -/
theorem uniformlyEllipticOn_cuspCoefficient (α : ℝ≥0) (i : ι) {R : ℝ} (hR : 0 ≤ R) :
    UniformlyEllipticOn {x : EuclideanSpace ℝ ι | |x i| ≤ R} (cuspCoefficient α i) 1
      (1 + R ^ (α : ℝ)) :=
  uniformlyEllipticOn_smul_one _ (fun x : EuclideanSpace ℝ ι ↦ 1 + |x i| ^ (α : ℝ)) one_pos
    (le_add_of_nonneg_right (by positivity)) fun x hx ↦
      ⟨le_add_of_nonneg_right (by positivity), by
        have hx : |x i| ≤ R := hx
        gcongr⟩

/-- For $`\alpha \le 1` the cusp coefficient is {lean}`α`-Hölder with constant $`1`, measured in the
operator norm of the attached bilinear forms, as in the divergence-form Schauder estimate. -/
theorem holderWith_matrixBilinearForm_cuspCoefficient (hα : α ≤ 1) (i : ι) :
    HolderWith 1 α fun x : EuclideanSpace ℝ ι ↦ matrixBilinearForm (cuspCoefficient α i x) := by
  rw [← holderOnWith_univ]
  refine HolderOnWith.of_dist_le fun x _ y _ ↦ ?_
  -- The two coefficients differ by the scalar `|xᵢ| ^ α - |yᵢ| ^ α`.
  have hdiff : matrixBilinearForm (cuspCoefficient α i x) -
      matrixBilinearForm (cuspCoefficient α i y) =
      matrixBilinearForm ((|x i| ^ (α : ℝ) - |y i| ^ (α : ℝ)) • 1) := by
    rw [← matrixBilinearForm_sub, cuspCoefficient_apply, cuspCoefficient_apply, ← sub_smul,
      add_sub_add_left_eq_sub]
  rw [dist_eq_norm, NNReal.coe_one, one_mul, hdiff]
  exact (ContinuousLinearMap.opNorm_le_bound₂ _ (abs_nonneg _) fun η ξ ↦
    norm_matrixBilinearForm_smul_one_le_of_abs_le le_rfl η ξ).trans (abs_sub_le_dist_rpow hα i x y)

/-! ### The solution -/

/-- The slope $`(1 + |t|^{\alpha})^{-1}` of the solution along $`e_i`. -/
private def cuspSlope (α : ℝ≥0) (t : ℝ) : ℝ :=
  (1 + |t| ^ (α : ℝ))⁻¹

private theorem one_add_abs_rpow_pos (t : ℝ) : 0 < 1 + |t| ^ (α : ℝ) := by
  positivity

private theorem continuous_cuspSlope (α : ℝ≥0) : Continuous (cuspSlope α) :=
  (continuous_const.add ((Real.continuous_rpow_const α.coe_nonneg).comp continuous_abs)).inv₀
    fun t ↦ (one_add_abs_rpow_pos t).ne'

/-- The solution $`u(x) = \int_0^{x_i} (1 + |t|^{\alpha})^{-1} \, dt`. -/
private def cuspSolution (α : ℝ≥0) (i : ι) (x : EuclideanSpace ℝ ι) : ℝ :=
  ∫ t in 0..x i, cuspSlope α t

/-- The gradient $`(1 + |x_i|^{\alpha})^{-1} e_i` of the solution. -/
private def cuspGradient (α : ℝ≥0) (i : ι) (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  cuspSlope α (x i) • EuclideanSpace.single i 1

omit [Fintype ι] in
private theorem continuous_cuspGradient [Finite ι] (α : ℝ≥0) (i : ι) :
    Continuous (cuspGradient α i) :=
  have := Fintype.ofFinite ι
  ((continuous_cuspSlope α).comp (EuclideanSpace.proj i).continuous).smul continuous_const

private theorem hasGradientAt_cuspSolution (i : ι) (x : EuclideanSpace ℝ ι) :
    HasGradientAt (cuspSolution α i) (cuspGradient α i x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h := ((continuous_cuspSlope α).integral_hasStrictDerivAt 0 (x i)).hasDerivAt.comp_hasFDerivAt
    x (EuclideanSpace.proj i : EuclideanSpace ℝ ι →L[ℝ] ℝ).hasFDerivAt
  convert h using 1
  · -- `cuspSolution α i` is the primitive of the slope composed with the coordinate `xᵢ`.
    funext y
    simp [cuspSolution, EuclideanSpace.coe_proj]
  · ext v
    simp [cuspGradient, EuclideanSpace.inner_single_left]

/-- On a bounded open set the solution lies in $`H^1(\Omega)`, with gradient
$`(1 + |x_i|^{\alpha})^{-1} e_i`. -/
private theorem exists_w1p_cuspSolution (i : ι) {Ω : Opens (EuclideanSpace ℝ ι)}
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ ι))) :
    ∃ u : W1p volume Ω 2, W1p.value u =ᵐ[volume.restrict Ω] cuspSolution α i ∧
      W1p.gradient u =ᵐ[volume.restrict Ω] cuspGradient α i := by
  have hC1 : ContDiff ℝ 1 (cuspSolution α i) := contDiff_one_iff_hasFDerivAt.2
    ⟨_, (toDual ℝ (EuclideanSpace ℝ ι)).continuous.comp (continuous_cuspGradient α i),
      fun x ↦ (hasGradientAt_cuspSolution i x).hasFDerivAt⟩
  rw [← gradient_eq (hasGradientAt_cuspSolution i)]
  exact W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact isOpen_univ hC1.contDiffOn
    hb.isCompact_closure subset_closure (subset_univ _)

/-- *The weak equation.* The flux $`a \nabla u` of the solution is the constant vector $`e_i`, so
every element of $`H^1(\Omega)` with the gradient of the solution is a weak solution of
$`-\operatorname{div}(a \nabla u) = 0`. -/
private theorem energyFormH1_cuspCoefficient_eq_zero (i : ι) {Ω : Opens (EuclideanSpace ℝ ι)}
    {u : W1p volume Ω 2} (hu : W1p.gradient u =ᵐ[volume.restrict Ω] cuspGradient α i)
    (φ : 𝓓(Ω, ℝ)) :
    energyFormH1 (cuspCoefficient α i) 0 0 u (W1p.ofTestFunctionₗ volume Ω 2 φ) = 0 := by
  set e : EuclideanSpace ℝ ι := EuclideanSpace.single i 1
  have hflux : ∫ x in Ω, matrixBilinearForm (cuspCoefficient α i x)
      (W1p.gradient (W1p.ofTestFunctionₗ volume Ω 2 φ) x) (W1p.gradient u x) =
      ∫ x in Ω, ⟪e, ∇ (φ : EuclideanSpace ℝ ι → ℝ) x⟫ := by
    refine integral_congr_ae ?_
    filter_upwards [gradientTestFunctionLp_apply_ae (mu := volume) 2 φ, hu] with x hx hx'
    rw [W1p.gradient_ofTestFunctionₗ, hx, hx', cuspCoefficient_apply,
      matrixBilinearForm_smul_one_apply, cuspGradient, cuspSlope]
    simp only [WithLp.ofLp_smul, dotProduct_smul, smul_eq_mul,
      mul_inv_cancel_left₀ (one_add_abs_rpow_pos (α := α) (x i)).ne']
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  -- `⟪eᵢ, ∇φ⟫` is the directional derivative `∂ᵢφ`, whose integral vanishes.
  have hpt : ∀ x, ⟪e, ∇ (φ : EuclideanSpace ℝ ι → ℝ) x⟫ = lineDeriv ℝ (φ : _ → ℝ) x e :=
    fun x ↦ by
      rw [(φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv, ← toDual_gradient,
        toDual_apply_apply, real_inner_comm]
  rw [energyFormH1_zero_zero_eq_setIntegral, hflux,
    φ.setIntegral_inner_gradient_eq_integral_inner_gradient _ φ.tsupport_subset]
  simpa only [hpt] using TestFunction.integral_lineDeriv_eq_zero (μ := volume) φ le_top e

/-! ### The gradient is $`\alpha`-Hölder and no better -/

/-- The gradient moves only along the unit vector $`e_i`, by the change of the slope. -/
private theorem dist_cuspGradient (i : ι) (x y : EuclideanSpace ℝ ι) :
    dist (cuspGradient α i x) (cuspGradient α i y) = |cuspSlope α (x i) - cuspSlope α (y i)| := by
  rw [dist_eq_norm, cuspGradient, cuspGradient, ← sub_smul, norm_smul, PiLp.norm_single, norm_one,
    mul_one, Real.norm_eq_abs]

/-- For $`\alpha \le 1` the gradient of the solution is {lean}`α`-Hölder with constant $`1`. -/
private theorem holderWith_cuspGradient (hα : α ≤ 1) (i : ι) :
    HolderWith 1 α (cuspGradient α i) := by
  rw [← holderOnWith_univ]
  refine HolderOnWith.of_dist_le fun x _ y _ ↦ ?_
  have hx := one_add_abs_rpow_pos (α := α) (x i)
  have hy := one_add_abs_rpow_pos (α := α) (y i)
  have hsub : cuspSlope α (x i) - cuspSlope α (y i) =
      (|y i| ^ (α : ℝ) - |x i| ^ (α : ℝ)) / ((1 + |x i| ^ (α : ℝ)) * (1 + |y i| ^ (α : ℝ))) := by
    unfold cuspSlope
    field_simp
    ring
  rw [dist_cuspGradient, NNReal.coe_one, one_mul, hsub, abs_div, abs_of_pos (mul_pos hx hy),
    abs_sub_comm]
  refine (div_le_self (abs_nonneg _) ?_).trans (abs_sub_le_dist_rpow hα i x y)
  exact one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (by positivity))
    (le_add_of_nonneg_right (by positivity))

/-- For $`\alpha < \beta` the gradient of the solution is not {lean}`β`-Hölder on any ball about the
origin: it moves by $`t^{\alpha} / (1 + t^{\alpha}) \ge t^{\alpha} / 2` between $`0` and $`t e_i`,
$`0 < t < 1`. -/
private theorem not_holderOnWith_cuspGradient (hα : 0 < α) {β : ℝ≥0} (hαβ : α < β) (i : ι)
    {r : ℝ} (hr : 0 < r) (C : ℝ≥0) :
    ¬ HolderOnWith C β (cuspGradient α i) (ball 0 r) := by
  intro h
  set e : EuclideanSpace ℝ ι := EuclideanSpace.single i 1
  set ε : ℝ := β - α with hε
  have hε0 : 0 < ε := by rw [hε]; exact sub_pos.2 (NNReal.coe_lt_coe.2 hαβ)
  -- `2 C t ^ ε → 0` as `t → 0⁺`, so for small `t > 0` it is below `1`.
  have hlim : Tendsto (fun t : ℝ ↦ 2 * (C : ℝ) * t ^ ε) (𝓝[>] 0) (𝓝 0) := by
    have := ((Real.continuousAt_rpow_const 0 ε (Or.inr hε0.le)).tendsto).const_mul (2 * (C : ℝ))
    rw [Real.zero_rpow hε0.ne', mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  obtain ⟨t, ht, htr⟩ := ((hlim.eventually (gt_mem_nhds one_pos)).and
    (Ioo_mem_nhdsGT (lt_min hr one_pos))).exists
  have ht0 : 0 < t := htr.1
  have ht1 : t < 1 := htr.2.trans_le (min_le_right _ _)
  have hnorm : ‖t • e‖ = t := by
    rw [norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_of_nonneg ht0.le]
  have hmem : t • e ∈ ball (0 : EuclideanSpace ℝ ι) r := by
    rw [mem_ball_zero_iff, hnorm]
    exact htr.2.trans_le (min_le_left _ _)
  have hdist := h.dist_le hmem (mem_ball_self hr)
  -- The two values of the gradient.
  have hα' : (α : ℝ) ≠ 0 := (NNReal.coe_pos.2 hα).ne'
  have hte : (t • e) i = t := by simp [e]
  have hval : dist (cuspGradient α i (t • e)) (cuspGradient α i 0) =
      t ^ (α : ℝ) / (1 + t ^ (α : ℝ)) := by
    have hsub : 1 - (1 + t ^ (α : ℝ))⁻¹ = t ^ (α : ℝ) / (1 + t ^ (α : ℝ)) := by
      field_simp
      ring
    rw [dist_cuspGradient, hte]
    simp only [cuspSlope, PiLp.zero_apply, abs_zero, Real.zero_rpow hα', add_zero, inv_one,
      abs_of_pos ht0]
    rw [abs_sub_comm, hsub, abs_of_nonneg (by positivity)]
  rw [hval, dist_zero_right, hnorm, show (β : ℝ) = ε + α by rw [hε]; ring,
    Real.rpow_add ht0] at hdist
  have hpow : 0 < t ^ (α : ℝ) := Real.rpow_pos_of_pos ht0 _
  have hpow1 : t ^ (α : ℝ) ≤ 1 := Real.rpow_le_one ht0.le ht1.le α.coe_nonneg
  -- `t ^ α / 2 ≤ t ^ α / (1 + t ^ α) ≤ C t ^ ε t ^ α` forces `1 ≤ 2 C t ^ ε`.
  have hhalf : t ^ (α : ℝ) / 2 ≤ t ^ (α : ℝ) / (1 + t ^ (α : ℝ)) :=
    div_le_div_of_nonneg_left hpow.le (by positivity) (by linarith)
  have hkey : t ^ (α : ℝ) * 1 ≤ t ^ (α : ℝ) * (2 * (C : ℝ) * t ^ ε) := by
    nlinarith
  linarith [le_of_mul_le_mul_left hkey hpow]

/-- *The coefficient exponent of the divergence-form Schauder estimate is sharp.* Let
$`0 < \alpha \le 1`, let $`\alpha < \beta`, let {lean}`i` be a coordinate of $`\mathbb{R}^d`, and
let $`\Omega \subseteq \mathbb{R}^d` be a bounded open set. For the coefficient
$`a(x) = (1 + |x_i|^{\alpha}) I` ({lean}`TauCeti.PDE.cuspCoefficient α i`), which is
{lean}`α`-Hölder ({name}`TauCeti.PDE.holderWith_matrixBilinearForm_cuspCoefficient`) and uniformly
elliptic on bounded sets ({name}`TauCeti.PDE.uniformlyEllipticOn_cuspCoefficient`), the function
$`u(x) = \int_0^{x_i} (1 + |t|^{\alpha})^{-1} \, dt` lies in $`H^1(\Omega)` and is a weak solution
of $`-\operatorname{div}(a \nabla u) = 0`, that is
$`\int_{\Omega} \langle a \nabla u, \nabla\varphi\rangle = 0` for every test function $`\varphi`.
Its gradient has an {lean}`α`-Hölder representative with constant $`1`, but no representative of it
is {lean}`β`-Hölder on any ball about the origin contained in {lean}`Ω`.

So the interior Schauder estimate
{name (scope := "TauCeti.Analysis.PDE.Regularity.DivergenceFormSchauder.Basic")}`TauCeti.PDE.exists_holderOnWith_preciseRepresentative_gradient_of_holderOnWith_matrixBilinearForm`,
which makes $`\nabla u` {lean}`α`-Hölder for {lean}`α`-Hölder coefficients when $`0 < \alpha < 1`,
cannot conclude any exponent larger than the Hölder exponent of the coefficients. -/
theorem exists_energyFormH1_cuspCoefficient_eq_zero_and_holderWith_and_not_holderOnWith_gradient
    (hα : 0 < α) (hα1 : α ≤ 1) {β : ℝ≥0} (hαβ : α < β) (i : ι)
    {Ω : Opens (EuclideanSpace ℝ ι)} (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ ι))) :
    ∃ u : W1p volume Ω 2,
      W1p.value u =ᵐ[volume.restrict Ω] (fun x ↦ ∫ t in 0..x i, (1 + |t| ^ (α : ℝ))⁻¹) ∧
      (∀ φ : 𝓓(Ω, ℝ),
        energyFormH1 (cuspCoefficient α i) 0 0 u (W1p.ofTestFunctionₗ volume Ω 2 φ) = 0) ∧
      (∃ g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι,
        g =ᵐ[volume.restrict Ω] W1p.gradient u ∧ HolderWith 1 α g) ∧
      ∀ r : ℝ, 0 < r → ball (0 : EuclideanSpace ℝ ι) r ⊆ (Ω : Set (EuclideanSpace ℝ ι)) →
        ∀ (C : ℝ≥0) (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι),
          g =ᵐ[volume.restrict (ball 0 r)] W1p.gradient u → ¬ HolderOnWith C β g (ball 0 r) := by
  obtain ⟨u, hvu, hgu⟩ := exists_w1p_cuspSolution (α := α) i hb
  refine ⟨u, hvu, energyFormH1_cuspCoefficient_eq_zero i hgu,
    ⟨cuspGradient α i, hgu.symm, holderWith_cuspGradient hα1 i⟩, ?_⟩
  intro r hr hball C g hg hH
  -- On the ball, `g` agrees almost everywhere with the continuous gradient, hence everywhere.
  have hae : g =ᵐ[volume.restrict (ball 0 r)] cuspGradient α i :=
    hg.trans (ae_restrict_of_ae_restrict_of_subset hball hgu)
  have heq : EqOn g (cuspGradient α i) (ball 0 r) :=
    Measure.eqOn_open_of_ae_eq hae isOpen_ball (hH.continuousOn (hα.trans hαβ))
      (continuous_cuspGradient α i).continuousOn
  exact not_holderOnWith_cuspGradient hα hαβ i hr C fun x hx y hy ↦ by
    rw [← heq hx, ← heq hy]
    exact hH x hx y hy

end PDE

end TauCeti
