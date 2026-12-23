/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.FundamentalSolution.Planar.Basic
public import TauCeti.Analysis.Complex.Conformal.PseudoHyperbolic
import TauCeti.Analysis.PDE.FundamentalSolution.Planar.Gradient
import scripts.DocRoles

set_option doc.verso true

/-!
# The Green kernel of the planar unit disk

This file constructs the Dirichlet Green kernel of the complex unit disk from the logarithmic
Newtonian kernel.  For a pole $`a` in the disk, the reflected logarithmic term has no singularity
in the disk.  Subtracting it from the Newtonian kernel gives a function harmonic away from $`a`
and zero on the unit circle.

The kernel is the basic ingredient for representing solutions of the planar Dirichlet problem by
Green potentials. Its normalization agrees with
{forward_lean (ns := TauCeti)}`planarNewtonianKernel`, hence with the negative-Laplacian convention
used by the fundamental-solution development.

The construction is the standard method-of-images formula; see Evans, *Partial Differential
Equations*, Chapter 2, Section 2.2.

## Main declarations

* {forward}`TauCeti.planarGreenKernel`: the Dirichlet Green kernel of the unit disk.
* {forward}`TauCeti.planarGreenKernel_def`: its formula in terms of Newtonian kernels.
* {forward}`TauCeti.harmonicAt_planarGreenKernel`: harmonicity away from the pole in the disk.
* {forward}`TauCeti.planarGreenKernel_eq_zero_of_norm_eq_one`: vanishing on the unit circle.
* {forward}`TauCeti.planarGreenKernel_comm`: symmetry in the pole and the point.
* {forward}`TauCeti.measurable_planarGreenKernel`: joint measurability in the pole and the point.
* {forward}`TauCeti.planarGreenKernel_le`: on the closed disk, $`G(a, z) \le \Phi(z - a) - \Phi(2)`.
* {forward}`TauCeti.abs_planarGreenKernel_le`: off the diagonal of the disk,
  $`|G(a, z)| \le |\Phi(z - a)| + |\Phi(2)|`, so the Green kernel is as integrable as the Newtonian
  kernel.
* {forward}`TauCeti.planarGreenKernel_zero_left`: with its pole at the centre, the Green kernel is
  $`\Phi`.
* {forward}`TauCeti.planarGreenKernel_le_planarNewtonianKernel_sub_iff`: $`G(a, z) \le \Phi(z - a)`
  exactly when $`\|1 - \operatorname{conj}(a) \cdot z\| \le 1`.
* {forward}`TauCeti.planarNewtonianKernel_sub_lt_planarGreenKernel_neg`: for every pole $`a \ne 0`
  the domination $`G(a, z) \le \Phi(z - a)` fails at $`z = -a`, unlike the Green kernel of the unit
  ball of $`\mathbb{R}^n` for $`n \ge 3`.
-/

public section

noncomputable section

namespace TauCeti

open Complex InnerProductSpace Metric

/-- The Dirichlet Green kernel of the complex unit disk, with pole {lean}`a`.

For $`\|a\| < 1`, the second term is harmonic throughout the disk.  Thus the first term supplies the
Newtonian singularity at {lean}`a`, while the difference vanishes on the unit circle. -/
def planarGreenKernel (a z : ℂ) : ℝ :=
  planarNewtonianKernel (z - a) - planarNewtonianKernel (1 - starRingEnd ℂ a * z)

/-- The defining formula for the planar Green kernel. -/
theorem planarGreenKernel_def (a z : ℂ) :
    planarGreenKernel a z =
      planarNewtonianKernel (z - a) - planarNewtonianKernel (1 - starRingEnd ℂ a * z) := by
  rfl

/-- The reflected logarithmic term of the planar Green kernel is symmetric in the pole and the
point: $`|1 - \operatorname{conj}(a) \cdot z| = |1 - \operatorname{conj}(z) \cdot a|`. -/
theorem planarNewtonianKernel_one_sub_conj_mul_comm (a z : ℂ) :
    planarNewtonianKernel (1 - starRingEnd ℂ a * z) =
      planarNewtonianKernel (1 - starRingEnd ℂ z * a) :=
  planarNewtonianKernel_eq_of_norm_eq (Complex.norm_one_sub_conj_mul_comm z a)

/-- The planar Green kernel is symmetric in the pole and the point. -/
theorem planarGreenKernel_comm (a z : ℂ) : planarGreenKernel a z = planarGreenKernel z a := by
  rw [planarGreenKernel_def, planarGreenKernel_def, planarNewtonianKernel_sub_comm z a,
    planarNewtonianKernel_one_sub_conj_mul_comm]

/-- The planar Green kernel is jointly measurable in the pole and the point. -/
@[fun_prop]
theorem measurable_planarGreenKernel : Measurable (Function.uncurry planarGreenKernel) := by
  have h : Function.uncurry planarGreenKernel = fun p : ℂ × ℂ ↦
      planarNewtonianKernel (p.2 - p.1) - planarNewtonianKernel (1 - starRingEnd ℂ p.1 * p.2) :=
    funext fun p ↦ planarGreenKernel_def p.1 p.2
  rw [h]
  have hconj : Measurable (starRingEnd ℂ) := Complex.continuous_conj.measurable
  fun_prop

/-- The planar Green kernel is differentiable wherever neither of its logarithmic arguments
vanishes. -/
theorem differentiableAt_planarGreenKernel {a z : ℂ}
    (hza : z - a ≠ 0) (hca : 1 - starRingEnd ℂ a * z ≠ 0) :
    DifferentiableAt ℝ (planarGreenKernel a) z := by
  have h₁ := (hasFDerivAt_planarNewtonianKernel_sub (sub_ne_zero.mp hza)).differentiableAt
  have hinner : DifferentiableAt ℝ (fun w : ℂ => 1 - starRingEnd ℂ a * w) z := by
    fun_prop
  have h₂ := (hasFDerivAt_planarNewtonianKernel hca).differentiableAt.comp z hinner
  convert h₁.sub h₂ using 1
  ext w
  simp only [planarGreenKernel_def, Pi.sub_apply, Function.comp_def]

/-- The planar Green kernel is differentiable at a boundary point of the unit disk when its
pole lies inside the disk. -/
theorem differentiableAt_planarGreenKernel_boundary {a z : ℂ}
    (ha : ‖a‖ < 1) (hz : ‖z‖ = 1) :
    DifferentiableAt ℝ (planarGreenKernel a) z := by
  obtain ⟨hza, hca⟩ :=
    sub_ne_zero_and_one_sub_conj_mul_ne_zero_of_norm_lt_one_of_norm_eq_one ha hz
  exact differentiableAt_planarGreenKernel hza hca

/-- The reflected logarithmic term in {name}`planarGreenKernel` is harmonic at every point of the
unit disk when the pole lies in the disk. -/
theorem harmonicAt_planarNewtonianKernel_one_sub_conj_mul {a z : ℂ}
    (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    HarmonicAt (fun w : ℂ ↦ planarNewtonianKernel (1 - starRingEnd ℂ a * w)) z := by
  have hne : 1 - starRingEnd ℂ a * z ≠ 0 :=
    one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hz.le ha
  have hana : AnalyticAt ℂ (fun w : ℂ ↦ 1 - starRingEnd ℂ a * w) z := by
    fun_prop
  exact hana.harmonicAt_planarNewtonianKernel hne

/-- Away from its pole, the planar Green kernel is harmonic inside the unit disk. -/
theorem harmonicAt_planarGreenKernel {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1)
    (hza : z ≠ a) :
    HarmonicAt (planarGreenKernel a) z := by
  have hformula : planarGreenKernel a =
      (fun w : ℂ ↦ planarNewtonianKernel (w - a)) -
        (fun w : ℂ ↦ planarNewtonianKernel (1 - starRingEnd ℂ a * w)) := by
    funext w
    exact planarGreenKernel_def a w
  rw [hformula]
  exact (harmonicAt_planarNewtonianKernel_sub hza).sub
    (harmonicAt_planarNewtonianKernel_one_sub_conj_mul ha hz)

/-- The difference between the planar Green kernel and its Newtonian singular term is harmonic
throughout the unit disk. -/
theorem harmonicAt_planarGreenKernel_sub_newtonianKernel {a z : ℂ}
    (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    HarmonicAt (fun w : ℂ ↦ planarGreenKernel a w - planarNewtonianKernel (w - a)) z := by
  simpa only [planarGreenKernel_def, sub_sub_cancel_left, Pi.neg_def] using
    (harmonicAt_planarNewtonianKernel_one_sub_conj_mul ha hz).neg

/-- Away from its pole, the planar Green kernel is positive inside the unit disk. -/
theorem planarGreenKernel_pos {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1)
    (hza : z ≠ a) : 0 < planarGreenKernel a z := by
  have hnormpos : 0 < ‖z - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hza)
  have hdenpos : 0 < ‖1 - starRingEnd ℂ a * z‖ :=
    norm_pos_iff.mpr (one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hz.le ha)
  have hlog : Real.log ‖z - a‖ < Real.log ‖1 - starRingEnd ℂ a * z‖ :=
    Real.strictMonoOn_log hnormpos hdenpos
      (norm_sub_lt_norm_one_sub_conj_mul_of_norm_lt_one hz ha)
  have hc : 0 < (2 * Real.pi)⁻¹ := inv_pos.mpr (mul_pos (by norm_num) Real.pi_pos)
  rw [planarGreenKernel, planarNewtonianKernel_def, planarNewtonianKernel_def]
  nlinarith

/-- *The logarithmic bound on the planar Green kernel.* For {lean}`a` and {lean}`z` in the closed
unit disk, $`G(a, z) \le \Phi(z - a) - \Phi(2)`, because
$`\|1 - \operatorname{conj}(a) \cdot z\| \le 2` (and $`\Phi(0) = 0 \ge \Phi(2)`). -/
theorem planarGreenKernel_le {a z : ℂ} (ha : ‖a‖ ≤ 1) (hz : ‖z‖ ≤ 1) :
    planarGreenKernel a z ≤ planarNewtonianKernel (z - a) - planarNewtonianKernel 2 := by
  have hle : ‖1 - starRingEnd ℂ a * z‖ ≤ 2 := by
    calc ‖1 - starRingEnd ℂ a * z‖ ≤ ‖(1 : ℂ)‖ + ‖starRingEnd ℂ a * z‖ := norm_sub_le _ _
      _ = 1 + ‖a‖ * ‖z‖ := by simp
      _ ≤ 2 := by nlinarith [norm_nonneg a, norm_nonneg z]
  have hlog : Real.log ‖1 - starRingEnd ℂ a * z‖ ≤ Real.log 2 := by
    rcases (norm_nonneg (1 - starRingEnd ℂ a * z)).eq_or_lt with h0 | hpos
    · rw [← h0, Real.log_zero]
      exact Real.log_nonneg one_le_two
    · exact Real.log_le_log hpos hle
  have hc : 0 < (2 * Real.pi)⁻¹ := inv_pos.mpr (mul_pos (by norm_num) Real.pi_pos)
  rw [planarGreenKernel_def, sub_le_sub_iff_left, planarNewtonianKernel_def,
    planarNewtonianKernel_def, Complex.norm_two]
  nlinarith

/-- *The planar Green kernel is dominated by the Newtonian kernel.* At distinct points of the
unit disk, $`|G(a, z)| \le |\Phi(z - a)| + |\Phi(2)|`. Indeed $`G(a, z) > 0`
({name}`TauCeti.planarGreenKernel_pos`), and $`G(a, z) \le \Phi(z - a) - \Phi(2)`
({name}`TauCeti.planarGreenKernel_le`). -/
theorem abs_planarGreenKernel_le {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) (hza : z ≠ a) :
    |planarGreenKernel a z| ≤ |planarNewtonianKernel (z - a)| + |planarNewtonianKernel 2| := by
  rw [abs_of_pos (planarGreenKernel_pos ha hz hza)]
  linarith [planarGreenKernel_le ha.le hz.le, le_abs_self (planarNewtonianKernel (z - a)),
    neg_abs_le (planarNewtonianKernel 2)]

/-- With its pole at the centre, the planar Green kernel is the Newtonian kernel:
$`G(0, z) = \Phi(z)`, since the reflected term $`\Phi(1)` vanishes. -/
@[simp] theorem planarGreenKernel_zero_left (z : ℂ) :
    planarGreenKernel 0 z = planarNewtonianKernel z := by
  simp [planarGreenKernel_def, planarNewtonianKernel_def]

/-- *When the planar Green kernel is dominated by the Newtonian kernel.* $`G(a, z) \le \Phi(z - a)`
holds exactly when $`\|1 - \operatorname{conj}(a) \cdot z\| \le 1`, since
$`\Phi(z - a) - G(a, z) = \Phi(1 - \operatorname{conj}(a) \cdot z)` and $`\Phi` is nonnegative
exactly on the closed unit disk. -/
theorem planarGreenKernel_le_planarNewtonianKernel_sub_iff {a z : ℂ} :
    planarGreenKernel a z ≤ planarNewtonianKernel (z - a) ↔
      ‖1 - starRingEnd ℂ a * z‖ ≤ 1 := by
  rw [planarGreenKernel_def, sub_le_self_iff, planarNewtonianKernel_nonneg_iff]

/-- *The planar Green kernel is not dominated by the Newtonian kernel.* For every pole $`a \ne 0`,
$`\Phi(-a - a) < G(a, -a)`: the reflected point gives
$`\|1 - \operatorname{conj}(a) \cdot (-a)\| = 1 + \|a\|^2 > 1`. So, unlike the Green kernel of the
unit ball of $`\mathbb{R}^n` for $`n \ge 3`
({name (scope := "TauCeti.Analysis.PDE.GreenFunction.Ball")}`TauCeti.ballGreenKernel_le_newtonianKernel_sub`),
the Green kernel of the unit disk satisfies $`G(a, \cdot) \le \Phi(\cdot - a)` on the disk only for
the pole $`a = 0` ({name}`TauCeti.planarGreenKernel_zero_left`). For {lean}`a` and $`z` in the disk
the domination holds up to the constant $`-\Phi(2)`: $`G(a, z) \le \Phi(z - a) - \Phi(2)`
({name}`TauCeti.planarGreenKernel_le`). -/
theorem planarNewtonianKernel_sub_lt_planarGreenKernel_neg {a : ℂ} (ha : a ≠ 0) :
    planarNewtonianKernel (-a - a) < planarGreenKernel a (-a) := by
  rw [← not_le, planarGreenKernel_le_planarNewtonianKernel_sub_iff, not_le]
  have h : 1 - starRingEnd ℂ a * -a = ((1 + ‖a‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_neg, sub_neg_eq_add, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    ring
  rw [h, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have := norm_pos_iff.2 ha
  nlinarith

/-- The planar Green kernel satisfies the homogeneous Dirichlet boundary condition on the unit
 circle. -/
@[simp] theorem planarGreenKernel_eq_zero_of_norm_eq_one {a z : ℂ} (hz : ‖z‖ = 1) :
    planarGreenKernel a z = 0 := by
  have hmul : z * starRingEnd ℂ z = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
    norm_num
  have hfactor : z * (1 - starRingEnd ℂ z * a) = z - a := by
    calc
      z * (1 - starRingEnd ℂ z * a) = z - (z * starRingEnd ℂ z) * a := by ring
      _ = z - a := by rw [hmul, one_mul]
  have hnorm : ‖z - a‖ = ‖1 - starRingEnd ℂ a * z‖ := by
    calc
      ‖z - a‖ = ‖z * (1 - starRingEnd ℂ z * a)‖ := by rw [hfactor]
      _ = ‖1 - starRingEnd ℂ z * a‖ := by rw [norm_mul, hz, one_mul]
      _ = ‖starRingEnd ℂ (1 - starRingEnd ℂ z * a)‖ := (Complex.norm_conj _).symm
      _ = ‖1 - starRingEnd ℂ a * z‖ := by simp [mul_comm]
  rw [planarGreenKernel, planarNewtonianKernel_def, planarNewtonianKernel_def,
    hnorm, sub_self]

end TauCeti

end

end
