/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Conformal.Exhaustion
public import TauCeti.Geometry.Symplectic.Floer.Plane.Sobolev.Transfer
import scripts.DocRoles

set_option doc.verso true

/-!
# Maps with $`L^p` orthonormal jets lie in $`W^{1,p}` of a PSS plane

The Floer operator of a PSS plane is realized on the Sobolev space $`W^{1,p}(\mathbb{C}, V)` of the
metric $`\rho |dw|^2` for the cylindrical weight $`\rho(w) = (1 + |w|^2)^{-1}`
({name}`TauCeti.Floer.PSSPlane.cylindricalWeight`), the closure of the orthonormal jets of the
compactly supported test sections ({name}`TauCeti.ConformalSobolev.W1p` with values in $`V` on
$`U = \mathbb{C}`, weight $`\rho` and exponent $`p`). The gluing theorem for a Floer
cylinder glued to the end of a Floer plane describes the solutions $`w_R + \xi` near the pre-glued
plane $`w_R` through elements $`\xi` of this space
({name (scope := "TauCeti.Geometry.Symplectic.Floer.Plane.Pregluing.GluedSolution")}`TauCeti.Floer.PSSPlane.exists_pos_eventually_exists_rightInverse_ae_floerConformal_preglueEnd_add_sub_apply_eq`
in {module -checked}`TauCeti.Geometry.Symplectic.Floer.Plane.Pregluing.GluedSolution`). To apply it
to an actual solution $`w`, the difference $`w - w_R`, which is not compactly supported, must be
shown to be such an element. This file proves that every $`C^2` map with an $`L^p` orthonormal jet
is one, as {module -checked}`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Exhaustion` does
for the pair of pants.

* *The end cutoffs have bounded gradient in the metric.* The end cutoff $`\beta_T` =
  {name}`TauCeti.Floer.PSSPlane.endCutoff` $`T` is the radial cutoff $`\psi(e^{-4\pi T} |w|^2 - 1)`.
  Its derivative vanishes where $`|w|^2 \le e^{4\pi T}`, and $`|w| \|d\beta_T\|` is bounded
  uniformly in $`T` ({name}`TauCeti.Floer.PSSPlane.exists_endCutoff_bound`). For $`T \ge 0` the
  derivative is therefore supported where $`|w| \ge 1`, on which
  $`\rho^{-1/2} = \sqrt{1 + |w|^2} \le \sqrt{2} |w|`. So $`\rho^{-1/2} \|d\beta_T\|` is bounded on
  the plane uniformly in $`T \ge 0`
  ({forward}`TauCeti.Floer.PSSPlane.exists_forall_inv_sqrt_cylindricalWeight_mul_norm_fderiv_endCutoff_le`).
* *Membership.* The cutoffs $`1 - \beta_{n+1}` are compactly supported, equal to $`1` on the discs
  $`|w|^2 < e^{4\pi(n+1)}`, which exhaust the plane, and have gradients bounded in the metric. So
  for $`1 \le p < \infty` every $`C^2` map $`\xi` with orthonormal jet in
  $`L^p(\mathbb{C}, \rho ds dt)` has the class of that jet in $`W^{1,p}(\mathbb{C}, V)`
  ({forward}`TauCeti.Floer.PSSPlane.toLp_orthonormalJet_mem_W1p`, from
  {name}`TauCeti.ConformalSobolev.toLp_orthonormalJet_mem_W1p_of_exhaustion`).
* *Small elements.* Consequently, if $`C^2` maps $`f(k)` have orthonormal jets whose $`L^p` norms
  tend to zero, then for every $`r > 0` their jets are eventually elements of
  $`W^{1,p}(\mathbb{C}, V)` of norm at most $`r`
  ({name}`TauCeti.ConformalSobolev.eventually_exists_ae_eq_orthonormalJet_and_norm_le`, given this
  membership), the form of the hypothesis $`\|\xi\| \le r` of the gluing theorem.

## Main results

* {forward}`TauCeti.Floer.PSSPlane.exists_forall_inv_sqrt_cylindricalWeight_mul_norm_fderiv_endCutoff_le`:
  the end cutoffs have gradients bounded uniformly in the cylindrical metric.
* {forward}`TauCeti.Floer.PSSPlane.toLp_orthonormalJet_mem_W1p`: a $`C^2` map with an $`L^p`
  orthonormal jet lies in $`W^{1,p}` of the plane.

## References

* D. McDuff and D. Salamon, _J-holomorphic curves and symplectic topology_, 2nd ed., AMS
  Colloquium Publications 52 (2012), Section 3.1, on Sobolev spaces on punctured Riemann surfaces
  with cylindrical ends, and Chapter 10, on the surjectivity of gluing.
-/

public section

open MeasureTheory Set Filter Topology Real TauCeti.ConformalSobolev
open scoped ENNReal NNReal Real

namespace TauCeti.Floer.PSSPlane

/-- *The end cutoffs have bounded gradient in the cylindrical metric.* There is a constant $`B` such
that for every height $`T \ge 0` the derivative of the end cutoff $`\beta_T`, measured in the
cylindrical metric $`\rho |dw|^2` of the plane, is at most $`B` at every point:
$`\rho^{-1/2} \|d\beta_T\| \le B`. The derivative vanishes where $`|w|^2 < e^{4\pi T}`, and beyond
it $`\rho^{-1/2} \le \sqrt{2} |w|` while $`|w| \|d\beta_T\|` is bounded uniformly in $`T`. -/
theorem exists_forall_inv_sqrt_cylindricalWeight_mul_norm_fderiv_endCutoff_le :
    ∃ B : ℝ, ∀ T : ℝ, 0 ≤ T → ∀ z : ℝ × ℝ,
      (√(cylindricalWeight z))⁻¹ * ‖fderiv ℝ (endCutoff T) z‖ ≤ B := by
  obtain ⟨B, hB0, hB⟩ := exists_endCutoff_bound
  refine ⟨2 * B, fun T hT z ↦ ?_⟩
  set w := Complex.equivRealProdCLM.symm z
  by_cases ha : ‖w‖ ^ 2 < Real.exp (4 * π * T)
  · -- Below the height `T` the cutoff vanishes near `z`.
    rw [(endCutoff_eventuallyEq_zero_of_norm_sq_lt ha).fderiv_eq, fderiv_const_apply, norm_zero,
      mul_zero]
    positivity
  -- Beyond it `|w|² ≥ e^{4πT} ≥ 1`, so `ρ^(-1/2) = √(1 + |w|²) ≤ √2 |w| ≤ 2 |w|`.
  have hw1 : 1 ≤ ‖w‖ ^ 2 :=
    (Real.one_le_exp (mul_nonneg (by positivity) hT)).trans (not_lt.1 ha)
  have hw0 : w ≠ 0 := fun h ↦ by norm_num [h] at hw1
  have hρ : (√(cylindricalWeight z))⁻¹ ≤ 2 * ‖w‖ := by
    rw [cylindricalWeight_apply, Real.sqrt_inv, inv_inv]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    nlinarith [sq_nonneg ‖w‖]
  calc (√(cylindricalWeight z))⁻¹ * ‖fderiv ℝ (endCutoff T) z‖
      ≤ 2 * ‖w‖ * ‖fderiv ℝ (endCutoff T) z‖ := by gcongr
    _ = 2 * (‖w‖ * ‖fderiv ℝ (endCutoff T) z‖) := by ring
    _ ≤ 2 * B := by gcongr; exact (hB T z hw0).2.2

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- *Maps with $`L^p` orthonormal jets lie in $`W^{1,p}` of the plane.* For $`1 \le p < \infty`, if
a map {lean}`ξ` is $`C^2` on the plane and its orthonormal jet
$`(\xi, \rho^{-1/2} \partial s \xi, \rho^{-1/2} \partial t \xi)` for the cylindrical weight $`\rho`
of the plane lies in $`L^p(\mathbb{C}, \rho ds dt)`, then the class of that jet lies in
$`W^{1,p}(\mathbb{C}, V)`, although {lean}`ξ` need not be compactly supported. -/
theorem toLp_orthonormalJet_mem_W1p (hpt : p ≠ ∞) {ξ : ℝ × ℝ → V} (hξ : ContDiff ℝ 2 ξ)
    (hj : MemLp (orthonormalJet cylindricalWeight ξ) p (areaMeasure univ cylindricalWeight)) :
    hj.toLp (orthonormalJet cylindricalWeight ξ) ∈ W1p V univ cylindricalWeight p := by
  obtain ⟨B, hB⟩ := exists_forall_inv_sqrt_cylindricalWeight_mul_norm_fderiv_endCutoff_le
  refine toLp_orthonormalJet_mem_W1p_of_exhaustion isWeight_cylindricalWeight hpt
    (χ := fun n : ℕ ↦ fun z ↦ 1 - endCutoff (n + 1) z)
    (fun n ↦ contDiff_const.sub (contDiff_endCutoff _)) (fun n ↦ ?_) (fun n ↦ subset_univ _)
    (fun n z ↦ ⟨sub_nonneg.2 (endCutoff_le_one _ z), sub_le_self _ (endCutoff_nonneg _ z)⟩)
    (fun z _ ↦ ?_) (B := B) (fun n z _ ↦ ?_) hξ.contDiffOn hj
  · -- The cutoff `1 - β_T` vanishes where `|w|² ≥ 2 e^{4πT}`, outside a closed ball.
    set T : ℝ := n + 1
    refine HasCompactSupport.intro (isCompact_closedBall (0 : ℝ × ℝ) √(2 * Real.exp (4 * π * T)))
      fun z hz ↦ ?_
    set w := Complex.equivRealProdCLM.symm z
    have hzw : ‖z‖ ≤ ‖w‖ := norm_prod_le_iff.2
      ⟨by simpa [w] using Complex.abs_re_le_norm w, by simpa [w] using Complex.abs_im_le_norm w⟩
    have hr : √(2 * Real.exp (4 * π * T)) < ‖w‖ :=
      (lt_of_not_ge fun h ↦ hz (mem_closedBall_zero_iff.2 h)).trans_le hzw
    have h2 : 2 * Real.exp (4 * π * T) ≤ ‖w‖ ^ 2 :=
      (Real.sqrt_lt' (hr.trans_le' (Real.sqrt_nonneg _))).1 hr |>.le
    rw [endCutoff_eq_one_of_two_mul_exp_le_norm_sq h2, sub_self]
  · -- The cutoffs are `1` near `z` as soon as `|w|² < e^{4π(n+1)}`.
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop
      (‖Complex.equivRealProdCLM.symm z‖ ^ 2)] with n hn
    have hlt : ‖Complex.equivRealProdCLM.symm z‖ ^ 2 < Real.exp (4 * π * (n + 1)) :=
      calc ‖Complex.equivRealProdCLM.symm z‖ ^ 2 < (n : ℝ) + 1 := hn.trans (lt_add_one _)
        _ ≤ Real.exp ((n : ℝ) + 1) := by linarith [Real.add_one_le_exp ((n : ℝ) + 1)]
        _ ≤ Real.exp (4 * π * (n + 1)) :=
          Real.exp_le_exp.2 (by nlinarith [Real.two_le_pi, Nat.cast_nonneg (α := ℝ) n])
    filter_upwards [endCutoff_eventuallyEq_zero_of_norm_sq_lt hlt] with z' hz'
    rw [hz', sub_zero]
  · -- `d(1 - β_T) = -dβ_T`.
    have hd : fderiv ℝ (fun z ↦ 1 - endCutoff (n + 1) z) z = -fderiv ℝ (endCutoff (n + 1)) z := by
      rw [fderiv_const_sub]
    rw [hd, norm_neg]
    exact hB _ (by positivity) z

end TauCeti.Floer.PSSPlane
