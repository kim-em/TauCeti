/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.Distribution.TemperateGrowth
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.Topology.Circle.Metric
import scripts.DocRoles

set_option doc.verso true

/-!
# Derivatives, growth and Lipschitz bounds of the Fourier phases

On a real inner-product space, the phases $`\zeta \mapsto \mathbf{e}(\langle \zeta, x \rangle)` and
$`y \mapsto \mathbf{e}(-\langle y, \zeta \rangle)` of the inverse and direct Fourier integrals have
directional derivatives $`2\pi i \langle v, x \rangle\, \mathbf{e}(\langle \zeta, x \rangle)` and
$`-2\pi i \langle v, \zeta \rangle\, \mathbf{e}(-\langle y, \zeta \rangle)` in the direction $`v`.
These are Mathlib's derivatives {name}`Real.hasFDerivAt_fourierChar_neg_bilinear_right` and
{name}`Real.hasFDerivAt_fourierChar_neg_bilinear_left` of the Fourier character composed with a
bilinear map, specialized to the inner product and evaluated in a direction, which is the form used
to integrate by parts against the phase.

The plane wave
$`x \mapsto \mathbf{e}(\langle x, \eta \rangle) = \exp(2\pi i \langle x, \eta \rangle)` of frequency
$`\eta` is smooth, and jointly continuous in the frequency and the position; its derivatives of
order $`k` are bounded by $`(2\pi \|\eta\|)^k`
({name (scope := "TauCeti.Analysis.PositiveDefinite.FourierAtom")}`Real.norm_iteratedFDeriv_fourierChar_inner_le`,
stated with the Fourier atoms in {module -checked}`TauCeti.Analysis.PositiveDefinite.FourierAtom`).

The Fourier character $`\mathbf{e}(t)` equals {name}`Circle.exp` applied to $`2\pi t` is
$`2\pi`-Lipschitz, since {name}`Circle.exp` is $`1`-Lipschitz
({name}`TauCeti.lipschitzWith_one_circleExp`). Hence the phase
$`z \mapsto \mathbf{e}(\langle \zeta, z \rangle)` changes by at most $`2\pi \|\zeta\| \|z - z'\|`,
which is how increments of oscillatory integrals in the spatial variable are bounded by a first
frequency moment.

The plane wave $`x \mapsto \mathbf{e}(\langle x, \xi \rangle)` is a function of temperate growth,
and since it has modulus one it lies in $`L^{\infty}` of any measure, with norm one when the measure
is nonzero. Products of plane waves add their frequencies.

## Main results

* {forward}`Real.hasLineDerivAt_fourierChar_inner`: the directional derivative of
  $`\zeta \mapsto \mathbf{e}(\langle \zeta, x \rangle)`.
* {forward}`Real.hasLineDerivAt_fourierChar_neg_inner`: the directional derivative of
  $`y \mapsto \mathbf{e}(-\langle y, \zeta \rangle)`.
* {forward}`Real.continuous_fourierChar_inner`, {forward}`Real.contDiff_fourierChar_inner`: the
  plane waves are jointly continuous and smooth in the position.
* {forward}`Real.norm_fourierChar_sub_fourierChar_le`:
  $`\|\mathbf{e} t - \mathbf{e} t'\| \le 2\pi |t - t'|`.
* {forward}`Real.norm_fourierChar_smul_sub_fourierChar_smul_le`:
  $`\|\mathbf{e}(\langle \zeta, z \rangle) \cdot v - \mathbf{e}(\langle \zeta, z' \rangle) \cdot v\| \le 2\pi \|\zeta\| \|z - z'\| \|v\|`.
* {forward}`Real.norm_fourierChar_inner_sub_sub_le`: the first-order Taylor remainder of
  $`y \mapsto \mathbf{e}(\langle \zeta, y \rangle)`, divided by the increment, is at most
  $`4\pi \|\zeta\|`.
* {forward}`Real.hasTemperateGrowth_fourierChar_inner`: the plane wave
  $`x \mapsto \mathbf{e}(\langle x, \xi \rangle)` has temperate growth.
* {forward}`Real.memLp_top_fourierChar_inner`, {forward}`Real.norm_toLp_fourierChar_inner`: the
  plane wave lies in $`L^{\infty}` of any measure, with norm one when the measure is nonzero.
* {forward}`Real.toLp_fourierChar_inner_smul_toLp_fourierChar_inner`: in $`L^{\infty}`, the product
  of the plane waves of frequencies $`\xi` and $`\eta` is the plane wave of frequency $`\xi + \eta`.
* {forward}`ContDiff.fourierChar`, {forward}`ContDiffOn.fourierChar`:
  $`y \mapsto \mathbf{e}(\Phi(y))` is $`C^n` (on a set) when the phase $`\Phi` is.
* {forward}`HasFDerivAt.fourierChar`: the derivative of $`y \mapsto \mathbf{e}(\Phi(y))` is
  $`2\pi i\, \mathbf{e}(\Phi(y))\, D\Phi(y)`.
* {forward}`Real.fderiv_fourierChar_comp_apply`: its value in a direction $`w`,
  $`2\pi i\, D\Phi(y)(w)\, \mathbf{e}(\Phi(y))`.
-/

public section

open MeasureTheory
open scoped FourierTransform RealInnerProductSpace ENNReal

namespace Real

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The line derivative in the direction {lean}`v` of the phase
$`\zeta \mapsto \mathbf{e}(\langle \zeta, x \rangle)` is
$`2\pi i \langle v, x \rangle\, \mathbf{e}(\langle \zeta, x \rangle)`. This is Mathlib's derivative
of $`\zeta \mapsto \mathbf{e}(-L(x, \zeta))` with $`L = -\operatorname{innerSL}(\mathbb{R})`. -/
theorem hasLineDerivAt_fourierChar_inner (x v ζ : E) :
    HasLineDerivAt ℝ (fun ζ ↦ (𝐞 ⟪ζ, x⟫ : ℂ)) ((2 * π * Complex.I * ⟪v, x⟫) * 𝐞 ⟪ζ, x⟫) ζ v := by
  convert (hasFDerivAt_fourierChar_neg_bilinear_right (-innerSL ℝ) x ζ).hasLineDerivAt v
    using 1 <;> simp [innerSL_apply_apply ℝ, real_inner_comm x]
  ring

/-- The line derivative in the direction {lean}`v` of the phase
$`y \mapsto \mathbf{e}(-\langle y, \zeta \rangle)` is
$`-2\pi i \langle v, \zeta \rangle\, \mathbf{e}(-\langle y, \zeta \rangle)`. This is Mathlib's
derivative of $`y \mapsto \mathbf{e}(-L(y, \zeta))` with $`L = \operatorname{innerSL}(\mathbb{R})`.
-/
theorem hasLineDerivAt_fourierChar_neg_inner (ζ v y : E) :
    HasLineDerivAt ℝ (fun y ↦ (𝐞 (-⟪y, ζ⟫) : ℂ))
      ((-2 * π * Complex.I * ⟪v, ζ⟫) * 𝐞 (-⟪y, ζ⟫)) y v := by
  convert (hasFDerivAt_fourierChar_neg_bilinear_left (innerSL ℝ) y ζ).hasLineDerivAt v
    using 1 <;> simp [innerSL_apply_apply ℝ, real_inner_comm ζ]
  ring

/-- The plane waves $`\mathbf{e}(\langle \eta, x \rangle)` depend continuously on the frequency and
the position jointly. -/
theorem continuous_fourierChar_inner :
    Continuous fun p : E × E ↦ (𝐞 ⟪p.1, p.2⟫ : ℂ) :=
  continuous_subtypeVal.comp (continuous_fourierChar.comp continuous_inner)

/-- The Fourier character is $`2\pi`-Lipschitz:
$`\|\mathbf{e} t - \mathbf{e} t'\| \le 2\pi |t - t'|`, since $`\mathbf{e}(t)` equals
{name}`Circle.exp` applied to $`2\pi t` and {name}`Circle.exp` is $`1`-Lipschitz. -/
theorem norm_fourierChar_sub_fourierChar_le (t t' : ℝ) :
    ‖(𝐞 t : ℂ) - 𝐞 t'‖ ≤ 2 * π * |t - t'| := by
  have h := TauCeti.lipschitzWith_one_circleExp.dist_le_mul (2 * π * t) (2 * π * t')
  rw [← fourierChar_apply', ← fourierChar_apply'] at h
  calc ‖(𝐞 t : ℂ) - 𝐞 t'‖ = dist (𝐞 t) (𝐞 t') := (Circle.dist_eq_norm_coe_sub _ _).symm
    _ ≤ 2 * π * |t - t'| := by
        simpa [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos two_pi_pos] using h

/-- The phase $`z \mapsto \mathbf{e}(\langle \zeta, z \rangle)` acting on a vector {lean}`v` is
$`2\pi \|\zeta\| \|v\|`-Lipschitz:
$`\|\mathbf{e}(\langle \zeta, z \rangle) \cdot v - \mathbf{e}(\langle \zeta, z' \rangle) \cdot v\| \le 2\pi \|\zeta\| \|z - z'\| \|v\|`.
-/
theorem norm_fourierChar_smul_sub_fourierChar_smul_le {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] (ζ z z' : E) (v : F) :
    ‖𝐞 ⟪ζ, z⟫ • v - 𝐞 ⟪ζ, z'⟫ • v‖ ≤ 2 * π * ‖ζ‖ * ‖z - z'‖ * ‖v‖ := by
  rw [Circle.smul_def, Circle.smul_def, ← sub_smul, norm_smul]
  gcongr
  calc ‖(𝐞 ⟪ζ, z⟫ : ℂ) - 𝐞 ⟪ζ, z'⟫‖ ≤ 2 * π * |⟪ζ, z⟫ - ⟪ζ, z'⟫| :=
        norm_fourierChar_sub_fourierChar_le _ _
    _ ≤ 2 * π * (‖ζ‖ * ‖z - z'‖) := by
        rw [← inner_sub_right]
        gcongr
        exact abs_real_inner_le_norm _ _
    _ = 2 * π * ‖ζ‖ * ‖z - z'‖ := by ring

/-- The first-order Taylor remainder of the phase $`y \mapsto \mathbf{e}(\langle \zeta, y \rangle)`,
divided by the increment, is bounded by $`4\pi \|\zeta\|`:
$`\|h\|^{-1} \|\mathbf{e}(\langle \zeta, y + h \rangle) - \mathbf{e}(\langle \zeta, y \rangle) - \langle \zeta, h \rangle\, 2\pi i\, \mathbf{e}(\langle \zeta, y \rangle)\| \le 4\pi \|\zeta\|`.
-/
theorem norm_fourierChar_inner_sub_sub_le (ζ y h : E) :
    ‖h‖⁻¹ * ‖(𝐞 ⟪ζ, y + h⟫ : ℂ) - 𝐞 ⟪ζ, y⟫ - ⟪ζ, h⟫ * (2 * π * Complex.I * 𝐞 ⟪ζ, y⟫)‖ ≤
      4 * π * ‖ζ‖ := by
  rcases eq_or_ne h 0 with rfl | hh
  · rw [_root_.norm_zero, inv_zero, zero_mul]
    positivity
  have h1 := norm_fourierChar_sub_fourierChar_le ⟪ζ, y + h⟫ ⟪ζ, y⟫
  rw [inner_add_right, add_sub_cancel_left] at h1
  have h2 : ‖(⟪ζ, h⟫ : ℂ) * (2 * π * Complex.I * 𝐞 ⟪ζ, y⟫)‖ = 2 * π * |⟪ζ, h⟫| := by
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_ofNat, Complex.norm_I,
      Circle.norm_coe, abs_of_pos pi_pos]
    ring
  have h3 : |⟪ζ, h⟫| ≤ ‖ζ‖ * ‖h‖ := abs_real_inner_le_norm ζ h
  rw [inv_mul_le_iff₀ (norm_pos_iff.2 hh)]
  calc _ ≤ ‖(𝐞 ⟪ζ, y + h⟫ : ℂ) - 𝐞 ⟪ζ, y⟫‖ + ‖(⟪ζ, h⟫ : ℂ) * (2 * π * Complex.I * 𝐞 ⟪ζ, y⟫)‖ :=
        norm_sub_le _ _
    _ ≤ 2 * π * |⟪ζ, h⟫| + 2 * π * |⟪ζ, h⟫| := by rw [h2, inner_add_right]; gcongr
    _ ≤ ‖h‖ * (4 * π * ‖ζ‖) := by nlinarith [pi_pos]

/-- The plane wave $`x \mapsto \mathbf{e}(\langle x, \xi \rangle)` has temperate growth. -/
theorem hasTemperateGrowth_fourierChar_inner (ξ : E) :
    (fun x : E ↦ (𝐞 ⟪x, ξ⟫ : ℂ)).HasTemperateGrowth := by
  have h : (fun x : E ↦ (𝐞 ⟪x, ξ⟫ : ℂ)) =
      fun x ↦ Complex.exp (((2 * π * ⟪x, ξ⟫ : ℝ) : ℂ) * Complex.I) := by
    funext x
    rw [fourierChar_apply]
  rw [h]
  exact Complex.hasTemperateGrowth_exp_mul_I.comp (by fun_prop)

variable [MeasurableSpace E] [OpensMeasurableSpace E] {μ : Measure E}

/-- The plane wave $`x \mapsto \mathbf{e}(\langle x, \xi \rangle)` is essentially bounded. -/
theorem memLp_top_fourierChar_inner (ξ : E) : MemLp (fun x : E ↦ (𝐞 ⟪x, ξ⟫ : ℂ)) ∞ μ :=
  memLp_top_of_bound (by fun_prop : Continuous fun x : E ↦ (𝐞 ⟪x, ξ⟫ : ℂ)).aestronglyMeasurable 1
    (ae_of_all _ fun x ↦ by simp)

/-- The plane wave $`x \mapsto \mathbf{e}(\langle x, \xi \rangle)` has norm one in $`L^{\infty}` of
any nonzero measure. -/
theorem norm_toLp_fourierChar_inner [NeZero μ] (ξ : E) :
    ‖(memLp_top_fourierChar_inner (μ := μ) ξ).toLp _‖ = 1 := by
  rw [Lp.norm_toLp, eLpNorm_congr_norm_ae (memLp_top_fourierChar_inner ξ).aestronglyMeasurable
    aestronglyMeasurable_const (g := fun _ : E ↦ (1 : ℂ)) (ae_of_all _ fun x ↦ by simp),
    eLpNorm_const _ ENNReal.top_ne_zero (NeZero.ne μ)]
  simp

/-- *The product of two plane waves.* In $`L^{\infty}` of any measure, the product of the plane
waves $`x \mapsto \mathbf{e}(\langle x, \xi \rangle)` and {lean}`fun x ↦ 𝐞 ⟪x, η⟫` is the plane wave
{lean}`fun x ↦ 𝐞 ⟪x, ξ + η⟫`. -/
theorem toLp_fourierChar_inner_smul_toLp_fourierChar_inner (ξ η : E) :
    ((memLp_top_fourierChar_inner (μ := μ) ξ).toLp _ •
        (memLp_top_fourierChar_inner (μ := μ) η).toLp _ : Lp ℂ ∞ μ) =
      (memLp_top_fourierChar_inner (ξ + η)).toLp _ := by
  rw [MemLp.toLp_smul_toLp]
  exact MemLp.toLp_congr _ _ (.of_forall fun x ↦ by
    simp [inner_add_right, AddChar.map_add_eq_mul])

end Real

/-- The Fourier character composed with a $`C^n` real phase is $`C^n`. -/
@[fun_prop]
theorem ContDiff.fourierChar {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : WithTop ℕ∞} {Φ : F → ℝ} (hΦ : ContDiff ℝ n Φ) : ContDiff ℝ n fun y ↦ (𝐞 (Φ y) : ℂ) := by
  simp_rw [Real.fourierChar_apply]
  exact ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul hΦ)).mul contDiff_const).cexp

/-- The Fourier character composed with a real phase that is $`C^n` on {lean}`s` is $`C^n` on
{lean}`s`. -/
@[fun_prop]
theorem ContDiffOn.fourierChar {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : WithTop ℕ∞} {Φ : F → ℝ} {s : Set F} (hΦ : ContDiffOn ℝ n Φ s) :
    ContDiffOn ℝ n (fun y ↦ (𝐞 (Φ y) : ℂ)) s := by
  simp_rw [Real.fourierChar_apply]
  exact ((Complex.ofRealCLM.contDiff.comp_contDiffOn (contDiffOn_const.mul hΦ)).mul
    contDiffOn_const).cexp

/-- The plane wave {lean}`fun x ↦ 𝐞 ⟪x, η⟫` is smooth. -/
theorem Real.contDiff_fourierChar_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (η : E) {n : WithTop ℕ∞} : ContDiff ℝ n fun x : E ↦ (𝐞 ⟪x, η⟫ : ℂ) :=
  (contDiff_inner.comp (contDiff_id.prodMk contDiff_const)).fourierChar

/-- The derivative of the Fourier character composed with a real phase {lean}`Φ` is
$`2\pi i\, \mathbf{e}(\Phi(y))\, D\Phi(y)`. -/
theorem HasFDerivAt.fourierChar {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Φ : F → ℝ} {Φ' : F →L[ℝ] ℝ} {y : F} (hΦ : HasFDerivAt Φ Φ' y) :
    HasFDerivAt (fun z ↦ (𝐞 (Φ z) : ℂ)) (Φ'.smulRight (2 * Real.pi * Complex.I * 𝐞 (Φ y))) y := by
  refine ((Real.hasDerivAt_fourierChar (Φ y)).hasFDerivAt.comp y hΦ).congr_fderiv ?_
  ext w
  simp [mul_comm]

/-- The derivative of the phase $`y \mapsto \mathbf{e}(\Phi(y))` in the direction {lean}`w` is
$`2\pi i\, D\Phi(x)(w)\, \mathbf{e}(\Phi(x))`.
-/
theorem Real.fderiv_fourierChar_comp_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Φ : F → ℝ} {x : F} (hΦ : DifferentiableAt ℝ Φ x) (w : F) :
    fderiv ℝ (fun y ↦ (𝐞 (Φ y) : ℂ)) x w =
      2 * Real.pi * Complex.I * fderiv ℝ Φ x w * 𝐞 (Φ x) := by
  rw [hΦ.hasFDerivAt.fourierChar.fderiv, ContinuousLinearMap.smulRight_apply, Complex.real_smul]
  ring
