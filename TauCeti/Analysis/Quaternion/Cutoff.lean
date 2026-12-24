/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import TauCeti.Analysis.Quaternion.Integral
public import TauCeti.Analysis.Quaternion.Kernel
import scripts.DocRoles

set_option doc.verso true

/-!
# The radial cutoff of the Cauchy–Fueter kernel and its mass

To prove the Cauchy–Fueter formula with the divergence theorem, the pole of the kernel $`G(q - q_0)`
is removed by multiplying the kernel-weighted field $`G(q - q_0) \cdot e_i \cdot f(q)` with
$`\psi(\|q - q_0\| / \varepsilon)`, where {forward_lean}`ψ = TauCeti.cauchyFueterCutoff` is the
smooth monotone cutoff {lean}`fun s : ℝ ↦ Real.smoothTransition (2 * s - 1)`, equal to $`0` for
$`s \le 1 / 2` and to $`1` for $`1 \le s`. The divergence of the cut-off field is then
$`G(q - q_0) \cdot \left(\sum_i e_i \partial_i \psi\right) \cdot f(q)` plus $`\psi` times the
divergence of the original field. This file defines the first factor as
{forward (full := TauCeti.cauchyFueterCutoffDensity)}`cauchyFueterCutoffDensity`, proves its
nonnegativity and annular support, and computes its total mass and integrability. It also defines
the cut-off field
$`\operatorname{cauchyFueterCutoffField}(\varepsilon, q_0, F) = \psi(\|q - q_0\| / \varepsilon) \cdot F`,
which vanishes near the pole, is continuous and differentiable wherever $`F` is away from the pole,
and satisfies the product rule
{forward (full := TauCeti.fderiv_cauchyFueterCutoffField)}`fderiv_cauchyFueterCutoffField`. For the
left kernel-weighted field $`G(q - q_0) \cdot e_i \cdot f(q)` and the right field
$`f(q) \cdot e_i \cdot G(q - q_0)`, with $`f` left, respectively right, Fueter regular away from the
pole, the divergence of the cut-off field is exactly
$`\operatorname{cauchyFueterCutoffDensity}(\varepsilon, q, q_0) \cdot f(q)`. Both identities are
instances of the two-sided
{forward (full := TauCeti.sum_fderiv_cauchyFueterCutoffField_mul_mul)}`sum_fderiv_cauchyFueterCutoffField_mul_mul`
for $`g \cdot e_i \cdot f` with $`g` right regular and $`f` left regular. Neither differentiability
of $`f` at the pole nor continuity of its derivative is needed.

* {forward}`Quaternion.hasFDerivAt_cauchyFueterCutoff_norm_sub_div`:
  $`q \mapsto \psi(\|q - q_0\| / \varepsilon)` is differentiable everywhere, with gradient
  $`\varepsilon^{-1} \psi'(\|q - q_0\| / \varepsilon) (q - q_0) / \|q - q_0\|`.
* {forward}`Quaternion.cauchyFueterKernel_mul_sum_fderiv_cauchyFueterCutoff`: hence
  $`G(q - q_0) \cdot \sum_i (\partial_i \psi) e_i = \varepsilon^{-1} \psi'(\|q - q_0\| / \varepsilon) \|q - q_0\|^{-3}`,
  a real density supported on the annulus $`\varepsilon / 2 \le \|q - q_0\| \le \varepsilon`. The
  mirror {forward}`Quaternion.sum_fderiv_cauchyFueterCutoff_mul_cauchyFueterKernel` gives the same
  density for $`\left(\sum_i (\partial_i \psi) e_i\right) \cdot G(q - q_0)`, the factor occurring
  for the right field $`f(q) \cdot e_i \cdot G(q - q_0)`.
* {forward}`Quaternion.integral_cauchyFueterCutoff_density`: the density above has total mass
  $`2\pi^2` for every $`\varepsilon > 0` and $`q_0`, the reciprocal of the normalization
  $`1 / (2\pi^2)` of the Cauchy–Fueter formula. It is computed with the polar formula
  {name}`TauCeti.Quaternion.integral_fun_norm_dq_sub`,
  $`\int f(\|\operatorname{dq}(x) - q_0\|)\, dx = 2\pi^2 \int_0^\infty y^3 f(y)\, dy`.

Integrals over the quaternions are taken on the coordinate space {lean}`Fin 4 → ℝ`, read as
$`\mathbb{H}` through {name}`TauCeti.Quaternion.dq`, with its product Lebesgue measure; no measure
is placed on $`\mathbb{H}` itself. Radial variables are the Euclidean norm of $`\mathbb{H}`, never
the sup norm of the coordinate space.

## References

* I. Frenkel and M. Libine, _Quaternionic analysis, representation theory and physics_,
  Adv. Math. 218 (2008), arXiv:0711.2699v5, §2.2, Theorem 9, for the Cauchy–Fueter formula
  with normalization $`1 / (2\pi^2)`.
* A. Sudbery, _Quaternionic analysis_, Math. Proc. Cambridge Philos. Soc. 85 (1979), 199–225.
-/

public section

open MeasureTheory Set Filter Real
open scoped Quaternion Topology RealInnerProductSpace

namespace TauCeti

open _root_.TauCeti.Quaternion

/-! ### The cutoff -/

/-- The radial cutoff {lean}`fun s : ℝ ↦ Real.smoothTransition (2 * s - 1)` used to excise the pole
of the Cauchy–Fueter kernel: it is $`0` for $`s \le 1 / 2`, $`1` for $`1 \le s`, smooth and
monotone. -/
noncomputable def cauchyFueterCutoff (s : ℝ) : ℝ :=
  Real.smoothTransition (2 * s - 1)

theorem cauchyFueterCutoff_apply (s : ℝ) :
    cauchyFueterCutoff s = Real.smoothTransition (2 * s - 1) :=
  (rfl)

@[simp]
theorem cauchyFueterCutoff_eq_zero_iff {s : ℝ} : cauchyFueterCutoff s = 0 ↔ s ≤ 1 / 2 := by
  rw [cauchyFueterCutoff_apply, Real.smoothTransition.zero_iff_nonpos]
  constructor <;> intro h <;> linarith

@[simp]
theorem cauchyFueterCutoff_eq_one_iff {s : ℝ} : cauchyFueterCutoff s = 1 ↔ 1 ≤ s := by
  rw [cauchyFueterCutoff_apply, Real.smoothTransition.eq_one_iff_one_le]
  constructor <;> intro h <;> linarith

theorem cauchyFueterCutoff_of_le {s : ℝ} (hs : s ≤ 1 / 2) : cauchyFueterCutoff s = 0 :=
  cauchyFueterCutoff_eq_zero_iff.2 hs

theorem cauchyFueterCutoff_of_one_le {s : ℝ} (hs : 1 ≤ s) : cauchyFueterCutoff s = 1 :=
  cauchyFueterCutoff_eq_one_iff.2 hs

theorem cauchyFueterCutoff_nonneg (s : ℝ) : 0 ≤ cauchyFueterCutoff s :=
  Real.smoothTransition.nonneg _

theorem cauchyFueterCutoff_le_one (s : ℝ) : cauchyFueterCutoff s ≤ 1 :=
  Real.smoothTransition.le_one _

theorem monotone_cauchyFueterCutoff : Monotone cauchyFueterCutoff := fun _ _ h ↦
  Real.smoothTransition.monotone (by linarith)

@[fun_prop]
theorem contDiff_cauchyFueterCutoff {n : ℕ∞} : ContDiff ℝ n cauchyFueterCutoff :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

@[fun_prop]
theorem differentiable_cauchyFueterCutoff : Differentiable ℝ cauchyFueterCutoff :=
  (contDiff_cauchyFueterCutoff (n := 1)).differentiable one_ne_zero

/-- The derivative of the cutoff vanishes below $`1 / 2`, where the cutoff is constantly $`0`. -/
theorem deriv_cauchyFueterCutoff_of_lt {s : ℝ} (hs : s < 1 / 2) :
    deriv cauchyFueterCutoff s = 0 := by
  rw [Filter.EventuallyEq.deriv_eq (f := fun _ ↦ (0 : ℝ)), deriv_const]
  filter_upwards [Iio_mem_nhds hs] with t ht using cauchyFueterCutoff_of_le (le_of_lt ht)

/-- The derivative of the cutoff vanishes above $`1`, where the cutoff is constantly $`1`. -/
theorem deriv_cauchyFueterCutoff_of_one_lt {s : ℝ} (hs : 1 < s) :
    deriv cauchyFueterCutoff s = 0 := by
  rw [Filter.EventuallyEq.deriv_eq (f := fun _ ↦ (1 : ℝ)), deriv_const]
  filter_upwards [Ioi_mem_nhds hs] with t ht using cauchyFueterCutoff_of_one_le (le_of_lt ht)

/-- The cutoff rises from $`0` to $`1`, so its derivative has total integral $`1`. -/
theorem integral_Ioi_deriv_cauchyFueterCutoff :
    ∫ s in Ioi (0 : ℝ), deriv cauchyFueterCutoff s = 1 := by
  have hlim : Tendsto cauchyFueterCutoff atTop (𝓝 1) :=
    tendsto_const_nhds.congr' <| (eventually_ge_atTop 1).mono fun s hs ↦
      (cauchyFueterCutoff_of_one_le hs).symm
  rw [integral_Ioi_of_hasDerivAt_of_nonneg'
    (fun s _ ↦ (differentiable_cauchyFueterCutoff s).hasDerivAt)
    (fun _ _ ↦ monotone_cauchyFueterCutoff.deriv_nonneg) hlim,
    cauchyFueterCutoff_of_le (by norm_num), sub_zero]

/-! ### The cutoff density -/

/-- The real density produced by differentiating the radial cutoff against the
Cauchy–Fueter kernel. Its value at the pole is zero. -/
noncomputable def cauchyFueterCutoffDensity (ε : ℝ) (q q₀ : ℍ) : ℝ :=
  ε⁻¹ * deriv cauchyFueterCutoff (‖q - q₀‖ / ε) * (‖q - q₀‖ ^ 3)⁻¹

theorem cauchyFueterCutoffDensity_apply (ε : ℝ) (q q₀ : ℍ) :
    cauchyFueterCutoffDensity ε q q₀ =
      ε⁻¹ * deriv cauchyFueterCutoff (‖q - q₀‖ / ε) * (‖q - q₀‖ ^ 3)⁻¹ :=
  (rfl)

@[simp]
theorem cauchyFueterCutoffDensity_self (ε : ℝ) (q₀ : ℍ) :
    cauchyFueterCutoffDensity ε q₀ q₀ = 0 := by
  simp [cauchyFueterCutoffDensity_apply]

/-- The cutoff density is nonnegative for positive cutoff radius. -/
theorem cauchyFueterCutoffDensity_nonneg {ε : ℝ} (hε : 0 < ε) (q q₀ : ℍ) :
    0 ≤ cauchyFueterCutoffDensity ε q q₀ := by
  rw [cauchyFueterCutoffDensity_apply]
  exact mul_nonneg (mul_nonneg (inv_nonneg.2 hε.le)
    monotone_cauchyFueterCutoff.deriv_nonneg) (inv_nonneg.2 (by positivity))

/-- Outside the closed annulus of radii $`\varepsilon / 2` and {lean}`ε`, the cutoff density
vanishes. -/
theorem cauchyFueterCutoffDensity_eq_zero {ε : ℝ} (hε : 0 < ε) {q q₀ : ℍ}
    (hq : ‖q - q₀‖ < ε / 2 ∨ ε < ‖q - q₀‖) :
    cauchyFueterCutoffDensity ε q q₀ = 0 := by
  rcases hq with hq | hq
  · have hd : deriv cauchyFueterCutoff (‖q - q₀‖ / ε) = 0 :=
      deriv_cauchyFueterCutoff_of_lt ((div_lt_iff₀ hε).2 (by linarith))
    simp [cauchyFueterCutoffDensity_apply, hd]
  · have hd : deriv cauchyFueterCutoff (‖q - q₀‖ / ε) = 0 :=
      deriv_cauchyFueterCutoff_of_one_lt ((lt_div_iff₀ hε).2 (by simpa using hq))
    simp [cauchyFueterCutoffDensity_apply, hd]

/-! ### The gradient of the cutoff against the kernel -/

/-- The cutoff $`q \mapsto \psi(\|q - q_0\| / \varepsilon)` is differentiable at every {lean}`q`,
with gradient $`\varepsilon^{-1} \psi'(\|q - q_0\| / \varepsilon) (q - q_0) / \|q - q_0\|`. At the
pole both sides vanish, since the cutoff is identically $`0` near {lean}`q₀` (on the ball of radius
$`\varepsilon / 2` when $`\varepsilon > 0`, everywhere otherwise). -/
theorem _root_.Quaternion.hasFDerivAt_cauchyFueterCutoff_norm_sub_div (q q₀ : ℍ) (ε : ℝ) :
    HasFDerivAt (fun p ↦ cauchyFueterCutoff (‖p - q₀‖ / ε))
      ((ε⁻¹ * deriv cauchyFueterCutoff (‖q - q₀‖ / ε) / ‖q - q₀‖) • innerSL ℝ (q - q₀)) q := by
  rcases eq_or_ne q q₀ with rfl | hq
  · simp only [sub_self, map_zero, smul_zero]
    refine (hasFDerivAt_const (0 : ℝ) q).congr_of_eventuallyEq ?_
    rcases le_or_gt ε 0 with hε | hε
    · exact Eventually.of_forall fun p ↦ cauchyFueterCutoff_of_le
        ((div_nonpos_of_nonneg_of_nonpos (norm_nonneg _) hε).trans (by norm_num))
    filter_upwards [Metric.ball_mem_nhds q (half_pos hε)] with p hp
    rw [Metric.mem_ball, dist_eq_norm] at hp
    exact cauchyFueterCutoff_of_le (by rw [div_le_iff₀ hε]; linarith)
  · have hr : ‖q - q₀‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hq)
    have h₁ : HasFDerivAt (fun p ↦ √(‖p - q₀‖ ^ 2))
        ((1 / (2 * √(‖q - q₀‖ ^ 2))) • (2 • innerSL ℝ (q - q₀))) q := by
      have := ((hasFDerivAt_id q).sub_const q₀).norm_sq.sqrt (pow_ne_zero 2 hr)
      simpa using this
    simp only [Real.sqrt_sq (norm_nonneg _)] at h₁
    have h₂ : HasDerivAt (fun s ↦ cauchyFueterCutoff (s / ε))
        (deriv cauchyFueterCutoff (‖q - q₀‖ / ε) * (1 / ε)) ‖q - q₀‖ :=
      (differentiable_cauchyFueterCutoff _).hasDerivAt.comp _ ((hasDerivAt_id _).div_const ε)
    refine (h₂.comp_hasFDerivAt q h₁).congr_fderiv ?_
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, smul_smul]
    congr 1
    push_cast
    field_simp

/-- The gradient of the cutoff, multiplied on the left by the kernel, is the real density
$`\varepsilon^{-1} \psi'(\|q - q_0\| / \varepsilon) \|q - q_0\|^{-3}`: here
$`\sum_i (\partial_i \psi) e_i` runs over the units $`e_i = 1, i, j, k`, and the identity uses
$`\sum_i (\partial_i \psi) e_i = \varepsilon^{-1} \psi'(\|r\| / \varepsilon) r / \|r\|` and
$`G(r) \cdot r = \|r\|^{-2}` for $`r = q - q_0`. This is the factor in the divergence of the cut-off
kernel-weighted field $`G(q - q_0) \cdot e_i \cdot f(q) \cdot \psi(\|q - q_0\| / \varepsilon)` that
does not involve the derivative of $`f`. -/
theorem _root_.Quaternion.cauchyFueterKernel_mul_sum_fderiv_cauchyFueterCutoff (q q₀ : ℍ) (ε : ℝ) :
    cauchyFueterKernel q q₀ * ∑ i : Fin 4,
        fderiv ℝ (fun p ↦ cauchyFueterCutoff (‖p - q₀‖ / ε)) q (dq (Pi.single i 1)) •
          dq (Pi.single i 1) =
      (cauchyFueterCutoffDensity ε q q₀ : ℍ) := by
  simp only [cauchyFueterCutoffDensity_apply,
    (_root_.Quaternion.hasFDerivAt_cauchyFueterCutoff_norm_sub_div q q₀ ε).fderiv,
    FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply, smul_eq_mul, mul_smul,
    ← Finset.smul_sum, _root_.Quaternion.sum_inner_dq_single_smul, mul_smul_comm,
    _root_.Quaternion.cauchyFueterKernel_mul_sub, ← _root_.Quaternion.coe_smul]
  congr 1
  ring

/-- The gradient of the cutoff, multiplied on the right by the kernel, is the same real density
$`\varepsilon^{-1} \psi'(\|q - q_0\| / \varepsilon) \|q - q_0\|^{-3}`, since also
$`r \cdot G(r) = \|r\|^{-2}`. This is the factor in the divergence of the cut-off right
kernel-weighted field $`f(q) \cdot e_i \cdot G(q - q_0) \cdot \psi(\|q - q_0\| / \varepsilon)` that
does not involve the derivative of $`f`. -/
theorem _root_.Quaternion.sum_fderiv_cauchyFueterCutoff_mul_cauchyFueterKernel
    (q q₀ : ℍ) (ε : ℝ) :
    (∑ i : Fin 4,
        fderiv ℝ (fun p ↦ cauchyFueterCutoff (‖p - q₀‖ / ε)) q (dq (Pi.single i 1)) •
          dq (Pi.single i 1)) * cauchyFueterKernel q q₀ =
      (cauchyFueterCutoffDensity ε q q₀ : ℍ) := by
  simp only [cauchyFueterCutoffDensity_apply,
    (_root_.Quaternion.hasFDerivAt_cauchyFueterCutoff_norm_sub_div q q₀ ε).fderiv,
    FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply, smul_eq_mul, mul_smul,
    ← Finset.smul_sum, _root_.Quaternion.sum_inner_dq_single_smul, smul_mul_assoc,
    _root_.Quaternion.sub_mul_cauchyFueterKernel, ← _root_.Quaternion.coe_smul]
  congr 1
  ring

/-! ### The cut-off field -/

/-- A quaternion field {lean}`F` with its pole {lean}`q₀` removed by the radial cutoff of radius
{lean}`ε`. It is applied to the left and right kernel-weighted fields
$`G(q - q_0) \cdot e_i \cdot f(q)` and $`f(q) \cdot e_i \cdot G(q - q_0)`. -/
noncomputable def cauchyFueterCutoffField (ε : ℝ) (q₀ : ℍ) (F : ℍ → ℍ) (q : ℍ) : ℍ :=
  cauchyFueterCutoff (‖q - q₀‖ / ε) • F q

/-- Evaluation of the cut-off field. -/
theorem cauchyFueterCutoffField_apply (ε : ℝ) (q₀ : ℍ) (F : ℍ → ℍ) (q : ℍ) :
    cauchyFueterCutoffField ε q₀ F q = cauchyFueterCutoff (‖q - q₀‖ / ε) • F q := (rfl)

/-- Inside the excised ball the field vanishes, regardless of {lean}`F`. -/
theorem cauchyFueterCutoffField_eq_zero {ε : ℝ} {q q₀ : ℍ}
    (hq : ‖q - q₀‖ ≤ ε / 2) (F : ℍ → ℍ) :
    cauchyFueterCutoffField ε q₀ F q = 0 := by
  rw [cauchyFueterCutoffField_apply, cauchyFueterCutoff_of_le, zero_smul]
  rcases le_or_gt ε 0 with hε | hε
  · exact (div_nonpos_of_nonneg_of_nonpos (norm_nonneg _) hε).trans (by norm_num)
  · rw [div_le_iff₀ hε]
    linarith

@[simp]
theorem cauchyFueterCutoffField_self (ε : ℝ) (q₀ : ℍ) (F : ℍ → ℍ) :
    cauchyFueterCutoffField ε q₀ F q₀ = 0 := by
  simp [cauchyFueterCutoffField_apply]

/-- Outside the cutoff radius the cut-off field is the original field. -/
theorem cauchyFueterCutoffField_of_le {ε : ℝ} (hε : 0 < ε) {q q₀ : ℍ}
    (hq : ε ≤ ‖q - q₀‖) (F : ℍ → ℍ) :
    cauchyFueterCutoffField ε q₀ F q = F q := by
  rw [cauchyFueterCutoffField_apply, cauchyFueterCutoff_of_one_le, one_smul]
  exact (le_div_iff₀ hε).2 (by simpa using hq)

/-- Near its pole the cut-off field is identically zero, for an arbitrary {lean}`F`. -/
theorem cauchyFueterCutoffField_eventuallyEq_zero (ε : ℝ) (q₀ : ℍ) (F : ℍ → ℍ) :
    cauchyFueterCutoffField ε q₀ F =ᶠ[𝓝 q₀] 0 := by
  rcases le_or_gt ε 0 with hε | hε
  · refine Eventually.of_forall fun q ↦ ?_
    rw [Pi.zero_apply, cauchyFueterCutoffField_apply, cauchyFueterCutoff_of_le, zero_smul]
    exact (div_nonpos_of_nonneg_of_nonpos (norm_nonneg _) hε).trans (by norm_num)
  · filter_upwards [Metric.ball_mem_nhds q₀ (half_pos hε)] with q hq
    exact cauchyFueterCutoffField_eq_zero
      (by simpa only [dist_eq_norm] using (Metric.mem_ball.mp hq).le) F

/-- The cutoff removes any singularity of {lean}`F` at the pole: only continuity of {lean}`F`
within the given set away from the pole is used. -/
theorem continuousOn_cauchyFueterCutoffField (ε : ℝ)
    {q₀ : ℍ} {F : ℍ → ℍ} {s : Set ℍ} (hF : ContinuousOn F (s \ {q₀})) :
    ContinuousOn (cauchyFueterCutoffField ε q₀ F) s := by
  intro q hq
  by_cases hp : q = q₀
  · subst q
    exact ((continuousAt_const.congr
      (cauchyFueterCutoffField_eventuallyEq_zero ε q₀ F).symm)).continuousWithinAt
  · exact (_root_.Quaternion.hasFDerivAt_cauchyFueterCutoff_norm_sub_div q q₀ ε).continuousAt
      |>.continuousWithinAt.smul (continuousWithinAt_sdiff_singleton.mp (hF q ⟨hq, hp⟩))

/-- Pointwise differentiability of the cut-off field. No differentiability of {lean}`F` is
needed at the pole. -/
theorem differentiableAt_cauchyFueterCutoffField (ε : ℝ)
    {q q₀ : ℍ} {F : ℍ → ℍ} (hF : q ≠ q₀ → DifferentiableAt ℝ F q) :
    DifferentiableAt ℝ (cauchyFueterCutoffField ε q₀ F) q := by
  by_cases hp : q = q₀
  · subst q
    exact ((hasFDerivAt_const (𝕜 := ℝ) (0 : ℍ) q₀).congr_of_eventuallyEq
      (cauchyFueterCutoffField_eventuallyEq_zero ε q₀ F)).differentiableAt
  · exact (_root_.Quaternion.hasFDerivAt_cauchyFueterCutoff_norm_sub_div q q₀ ε)
      |>.differentiableAt.smul (hF hp)

/-- The product rule for the cut-off field. No differentiability of {lean}`F` is needed at the
pole, where both sides vanish. -/
theorem fderiv_cauchyFueterCutoffField (ε : ℝ) {q q₀ : ℍ} {F : ℍ → ℍ}
    (hF : q ≠ q₀ → DifferentiableAt ℝ F q) :
    fderiv ℝ (cauchyFueterCutoffField ε q₀ F) q =
      cauchyFueterCutoff (‖q - q₀‖ / ε) • fderiv ℝ F q +
        (fderiv ℝ (fun p ↦ cauchyFueterCutoff (‖p - q₀‖ / ε)) q).smulRight (F q) := by
  by_cases hp : q = q₀
  · subst q
    rw [((hasFDerivAt_const (𝕜 := ℝ) (0 : ℍ) q₀).congr_of_eventuallyEq
      (cauchyFueterCutoffField_eventuallyEq_zero ε q₀ F)).fderiv,
      (_root_.Quaternion.hasFDerivAt_cauchyFueterCutoff_norm_sub_div q₀ q₀ ε).fderiv]
    simp only [sub_self, norm_zero, zero_div, div_zero, map_zero, smul_zero,
      ContinuousLinearMap.zero_smulRight, add_zero,
      cauchyFueterCutoff_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact (zero_smul ℝ (fderiv ℝ F q₀)).symm
  · exact fderiv_fun_smul
      (_root_.Quaternion.hasFDerivAt_cauchyFueterCutoff_norm_sub_div q q₀ ε).differentiableAt
      (hF hp)

/-! ### Divergence of the cut-off fields -/

/-- The divergence of the cut-off two-sided field $`g \cdot e_i \cdot f` is
$`g \cdot \left(\sum_i (\partial_i \psi) e_i\right) \cdot f` when {lean}`g` is right and {lean}`f`
is left Fueter regular away from the pole: the cutoff times the divergence of the uncut field
vanishes. -/
theorem sum_fderiv_cauchyFueterCutoffField_mul_mul {ε : ℝ}
    {q q₀ : ℍ} {g f : ℍ → ℍ} (hg : q ≠ q₀ → RightFueterAt g q)
    (hf : q ≠ q₀ → LeftFueterAt f q) :
    ∑ i : Fin 4, fderiv ℝ (cauchyFueterCutoffField ε q₀
        (fun p ↦ g p * dq (Pi.single i 1) * f p)) q (dq (Pi.single i 1)) =
      g q * (∑ i : Fin 4,
        fderiv ℝ (fun p ↦ cauchyFueterCutoff (‖p - q₀‖ / ε)) q (dq (Pi.single i 1)) •
          dq (Pi.single i 1)) * f q := by
  have hd (i : Fin 4) := fderiv_cauchyFueterCutoffField ε (q₀ := q₀)
    (F := fun p ↦ g p * dq (Pi.single i 1) * f p)
    fun hp ↦ ((hg hp).differentiableAt.mul_const _).mul (hf hp).differentiableAt
  have hzero : cauchyFueterCutoff (‖q - q₀‖ / ε) • ∑ i : Fin 4,
      fderiv ℝ (fun p ↦ g p * dq (Pi.single i 1) * f p) q (dq (Pi.single i 1)) = 0 := by
    by_cases hp : q = q₀
    · simp [hp]
    · have h := (hg hp).sum_fderiv_mul_leftFueterAt (hf hp)
      have he (i : Fin 4) : dq (Pi.single i 1) =
          QuaternionAlgebra.basisOneIJK (-1 : ℝ) 0 (-1) i := by simp
      simp only [← he] at h
      rw [h, smul_zero]
  simp only [hd, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    Finset.sum_add_distrib, ← Finset.smul_sum, hzero, zero_add, Finset.mul_sum, Finset.sum_mul,
    mul_smul_comm, smul_mul_assoc]

/-- The divergence of the cut-off left kernel-weighted field is the radial density times
the coefficient. Only pointwise left Fueter regularity away from the pole is assumed. -/
theorem sum_fderiv_cauchyFueterCutoffField_left {ε : ℝ}
    {q q₀ : ℍ} {f : ℍ → ℍ} (hf : q ≠ q₀ → LeftFueterAt f q) :
    ∑ i : Fin 4, fderiv ℝ (cauchyFueterCutoffField ε q₀
        (fun p ↦ cauchyFueterKernel p q₀ * dq (Pi.single i 1) * f p)) q (dq (Pi.single i 1)) =
      cauchyFueterCutoffDensity ε q q₀ • f q := by
  rw [sum_fderiv_cauchyFueterCutoffField_mul_mul rightFueterAt_cauchyFueterKernel hf,
    _root_.Quaternion.cauchyFueterKernel_mul_sum_fderiv_cauchyFueterCutoff,
    _root_.Quaternion.coe_mul_eq_smul]

/-- The divergence of the cut-off right kernel-weighted field is the radial density times
the coefficient. Only pointwise right Fueter regularity away from the pole is assumed. -/
theorem sum_fderiv_cauchyFueterCutoffField_right {ε : ℝ}
    {q q₀ : ℍ} {f : ℍ → ℍ} (hf : q ≠ q₀ → RightFueterAt f q) :
    ∑ i : Fin 4, fderiv ℝ (cauchyFueterCutoffField ε q₀
        (fun p ↦ f p * dq (Pi.single i 1) * cauchyFueterKernel p q₀)) q (dq (Pi.single i 1)) =
      cauchyFueterCutoffDensity ε q q₀ • f q := by
  rw [sum_fderiv_cauchyFueterCutoffField_mul_mul hf leftFueterAt_cauchyFueterKernel,
    mul_assoc, _root_.Quaternion.sum_fderiv_cauchyFueterCutoff_mul_cauchyFueterKernel,
    _root_.Quaternion.mul_coe_eq_smul]

/-! ### The mass of the cutoff density -/

/-- The mass of the cutoff density: for every $`\varepsilon > 0` and every pole {lean}`q₀`, the
integral of
$`\varepsilon^{-1} \psi'(\|\operatorname{dq}(x) - q_0\| / \varepsilon) \|\operatorname{dq}(x) - q_0\|^{-3}`
over the coordinate space is $`2\pi^2`, where {forward_lean}`ψ = cauchyFueterCutoff`. This is the
reciprocal of the normalization of the Cauchy–Fueter formula. -/
theorem _root_.Quaternion.integral_cauchyFueterCutoff_density (q₀ : ℍ) {ε : ℝ} (hε : 0 < ε) :
    ∫ x : Fin 4 → ℝ, cauchyFueterCutoffDensity ε (dq x) q₀ = 2 * π ^ 2 := by
  simp only [cauchyFueterCutoffDensity_apply]
  rw [Quaternion.integral_fun_norm_dq_sub
    (fun y ↦ ε⁻¹ * deriv cauchyFueterCutoff (y / ε) * (y ^ 3)⁻¹) q₀]
  have h : ∫ y in Ioi (0 : ℝ), y ^ 3 • (ε⁻¹ * deriv cauchyFueterCutoff (y / ε) * (y ^ 3)⁻¹) =
      ∫ y in Ioi (0 : ℝ), ε⁻¹ * deriv cauchyFueterCutoff (ε⁻¹ * y) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
    have : y ≠ 0 := ne_of_gt hy
    simp only [smul_eq_mul]
    field_simp
  rw [h, integral_const_mul, integral_comp_mul_left_Ioi _ _ (inv_pos.2 hε), mul_zero,
    integral_Ioi_deriv_cauchyFueterCutoff]
  simp [hε.ne']

/-- The cutoff density is integrable on the real coordinate space. -/
theorem integrable_cauchyFueterCutoffDensity {ε : ℝ} (hε : 0 < ε) (q₀ : ℍ) :
    Integrable (fun x : Fin 4 → ℝ ↦ cauchyFueterCutoffDensity ε (dq x) q₀) := by
  -- The nonzero mass rules out the nonintegrable junk value of the Bochner integral.
  apply Integrable.of_integral_ne_zero
  rw [_root_.Quaternion.integral_cauchyFueterCutoff_density q₀ hε]
  positivity

end TauCeti
