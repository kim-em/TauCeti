/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Regularity.Boundary.LaplacianPerturbation
public import TauCeti.Analysis.PDE.Regularity.SlitDisc
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Harmonic.Isometry
import TauCeti.Analysis.InnerProductSpace.Harmonic.Weyl
import TauCeti.Analysis.PDE.WeakLaplacian
import TauCeti.Analysis.Sobolev.W1p.ContDiff
import TauCeti.Analysis.Sobolev.W1p.VanishingBoundary
import scripts.DocRoles

set_option doc.verso true

/-!
# The Laplacian is not $`W^{1,q}`-regular on the slit disc for $`q \ge 4`

Let $`\Omega = B(0, 1) \setminus [0, 1) \times \{0\}` be the slit disc, placed in $`\mathbb{R}^n` by
a linear isometry $`e : \mathbb{R}^n \simeq \mathbb{R}^2` (so $`n = 2`), and let
$`u = r^{1/2} \sin(\theta/2)` be the harmonic function of the slit plane
({name}`TauCeti.PDE.slitSolution`). The function

$`w = (1 - \|x\|^2) u`

lies in $`H^1_0(\Omega)`: it is continuous on the closed disc and vanishes on the unit circle and on
the slit. It solves $`-\Delta w = -\operatorname{div} H` against test functions on $`\Omega`, with
$`H = \nabla((1 - \|x\|^2) u - u)`, because $`u` is harmonic on $`\Omega`, and $`H` is bounded on
$`\Omega`. But $`\nabla w` differs from $`\nabla u` by $`H`, and $`|\nabla u| = 1 / (2 \sqrt{r})` is
not $`q`-integrable near the tip of the slit for $`q \ge 4`.

So the global estimate $`\|\nabla w\|_q \le K \|H\|_q` for the $`H^1_0(\Omega)` solutions of
$`-\Delta w = -\operatorname{div} H` fails on the slit disc for every $`q \ge 4` and every constant
$`K`: the Laplacian is not $`W^{1,q}`-regular there ({name}`TauCeti.PDE.LaplacianW1qRegular`), nor
$`W^{1,q}_0`-regular. The full range of exponents in the global $`W^{1,q}` theory of the Dirichlet
problem, which holds on bounded $`C^1` domains, needs a hypothesis on the boundary; the slit disc is
not even a Lipschitz domain ({name}`TauCeti.not_isLipschitzDomain_slitUnitDisc`).

## Main declarations

* {forward}`TauCeti.PDE.exists_mem_w1p0Submodule_one_sub_norm_sq_mul_slitSolution`: the function
  $`w = (1 - \|x\|^2) u \in H^1_0(\Omega)` solves $`-\Delta w = -\operatorname{div} H` with
  $`H \in L^{\infty}(\Omega)`, while $`\nabla w \notin L^q(\Omega)` for every $`q \ge 4`.
* {forward}`TauCeti.PDE.not_laplacianW1qRegular_comap_slitUnitDiscOpens`,
  {forward}`TauCeti.PDE.not_laplacianW1q0Regular_comap_slitUnitDiscOpens`: for $`q \ge 4` the
  Laplacian is neither $`W^{1,q}`-regular nor $`W^{1,q}_0`-regular on the slit disc, with any
  constant.

## References

* P. Grisvard, _Elliptic Problems in Nonsmooth Domains_, Chapter 4 (the singular solutions
  $`r^{\pi/\omega} \sin(\pi\theta/\omega)` at a corner of opening $`\omega`; here $`\omega = 2\pi`).
* N. G. Meyers, *An $`L^p`-estimate for the gradient of solutions of second order elliptic
  divergence equations*, Ann. Scuola Norm. Sup. Pisa *17* (1963), 189–206 (the global
  $`W^{1,q}` estimate for the Laplacian as the hypothesis of Theorem 1).
-/

public section

noncomputable section

open InnerProductSpace MeasureTheory Metric Set TopologicalSpace
open scoped NNReal ENNReal Gradient InnerProductSpace Distributions

namespace TauCeti

namespace PDE

variable {ι : Type*} [Fintype ι] (e : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] WithLp 2 (ℝ × ℝ))

/-! ### The slit disc and the singular solution in coordinates -/

/-- Membership in the slit disc pulled back along {lean}`e`. -/
private theorem mem_comap_slitUnitDiscOpens {x : EuclideanSpace ℝ ι} :
    x ∈ (Opens.comap ⟨e, e.continuous⟩ slitUnitDiscOpens :
      Set (EuclideanSpace ℝ ι)) ↔ ‖x‖ < 1 ∧ ((e x).fst < 0 ∨ (e x).snd ≠ 0) := by
  rw [Opens.coe_comap, coe_slitUnitDiscOpens, mem_preimage, slitUnitDisc_eq_ball_inter]
  simp [e.norm_map]

/-- The slit plane pulled back along {lean}`e` is open. -/
private theorem isOpen_setOf_fst_lt_zero_or_snd_ne_zero_comp :
    IsOpen {x : EuclideanSpace ℝ ι | (e x).fst < 0 ∨ (e x).snd ≠ 0} :=
  isOpen_setOf_fst_lt_zero_or_snd_ne_zero.preimage e.continuous

/-- The slit disc pulled back along {lean}`e` is bounded. -/
private theorem isBounded_comap_slitUnitDiscOpens :
    Bornology.IsBounded (Opens.comap ⟨e, e.continuous⟩
      slitUnitDiscOpens : Set (EuclideanSpace ℝ ι)) :=
  isBounded_ball.subset fun _ hx =>
    mem_ball_zero_iff.2 ((mem_comap_slitUnitDiscOpens e).1 hx).1

/-- The singular solution in coordinates is harmonic off the pulled-back ray. -/
private theorem harmonicAt_slitSolution_comp {x : EuclideanSpace ℝ ι}
    (hx : (e x).fst < 0 ∨ (e x).snd ≠ 0) : HarmonicAt (slitSolution ∘ e) x :=
  (harmonicAt_comp_linearIsometryEquiv_right_iff e).2 (harmonicAt_slitSolution hx)

/-- The singular solution in coordinates is $`C^1` off the pulled-back ray. -/
private theorem contDiffOn_slitSolution_comp :
    ContDiffOn ℝ 1 (slitSolution ∘ e) {x | (e x).fst < 0 ∨ (e x).snd ≠ 0} := fun _ hx =>
  ((harmonicAt_slitSolution_comp e hx).1.of_le (by norm_num)).contDiffWithinAt

/-- The gradient of the singular solution in coordinates has length $`1 / (2 \sqrt{\|}x\|)`. -/
private theorem norm_gradient_slitSolution_comp {x : EuclideanSpace ℝ ι}
    (hx : (e x).fst < 0 ∨ (e x).snd ≠ 0) :
    ‖∇ (slitSolution ∘ e) x‖ = ‖x‖ ^ (-(2⁻¹ : ℝ)) / 2 := by
  rw [gradient_comp_linearIsometryEquiv_right, LinearIsometryEquiv.norm_map,
    norm_gradient_slitSolution hx, e.norm_map]

/-! ### The correction term -/

/-- The gradient of $`-\|x\|^2 u` off the pulled-back ray. -/
private theorem gradient_neg_norm_sq_mul_slitSolution_comp {x : EuclideanSpace ℝ ι}
    (hx : (e x).fst < 0 ∨ (e x).snd ≠ 0) :
    ∇ (fun y => -‖y‖ ^ 2 * (slitSolution ∘ e) y) x =
      -‖x‖ ^ 2 • ∇ (slitSolution ∘ e) x + (slitSolution ∘ e) x • (-2 : ℝ) • x := by
  have hq : ∇ (fun y : EuclideanSpace ℝ ι => -‖y‖ ^ 2) x = (-2 : ℝ) • x := by
    rw [← gradient_mul_norm_sq_add (-2) 0 x]
    congr 1
    funext y
    ring
  rw [gradient_fun_mul ((contDiff_norm_sq ℝ (n := 1)).neg.differentiable one_ne_zero x)
    ((harmonicAt_slitSolution_comp e hx).1.differentiableAt (by norm_num)), hq]
  simp

/-- The gradient of $`-\|x\|^2 u` is bounded by $`3` on the slit disc. -/
private theorem norm_gradient_neg_norm_sq_mul_slitSolution_comp_le {x : EuclideanSpace ℝ ι}
    (hx : x ∈ (Opens.comap ⟨e, e.continuous⟩ slitUnitDiscOpens :
      Set (EuclideanSpace ℝ ι))) :
    ‖∇ (fun y => -‖y‖ ^ 2 * (slitSolution ∘ e) y) x‖ ≤ 3 := by
  obtain ⟨hx1, hx⟩ := (mem_comap_slitUnitDiscOpens e).1 hx
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp at hx
  set s := √‖x‖ with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 (norm_pos_iff.2 hx0)
  have hs1 : s ≤ 1 := Real.sqrt_le_one.2 hx1.le
  have hss : s ^ 2 = ‖x‖ := Real.sq_sqrt (norm_nonneg x)
  have hv0 : 0 ≤ (slitSolution ∘ e) x := slitSolution_nonneg _
  have hv : (slitSolution ∘ e) x ≤ s :=
    (slitSolution_le_sqrt_norm (e x)).trans_eq (by rw [e.norm_map])
  have hr : ‖x‖ ^ (-(2⁻¹ : ℝ)) = s⁻¹ := by
    rw [Real.rpow_neg (norm_nonneg x), hs, Real.sqrt_eq_rpow, one_div]
  -- `‖x‖² |∇u| = s⁴ s⁻¹ / 2 ≤ 1 / 2` and `|u| · 2 ‖x‖ ≤ 2`.
  have h1 : ‖-‖x‖ ^ 2 • ∇ (slitSolution ∘ e) x‖ ≤ 1 / 2 := by
    rw [norm_smul, norm_neg, norm_pow, norm_norm, norm_gradient_slitSolution_comp e hx, hr, ← hss]
    calc (s ^ 2) ^ 2 * (s⁻¹ / 2) = s ^ 3 / 2 := by field_simp
      _ ≤ 1 / 2 := by gcongr; exact pow_le_one₀ hs0.le hs1
  have h2 : ‖(slitSolution ∘ e) x • (-2 : ℝ) • x‖ ≤ 2 := by
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hv0, norm_neg, Real.norm_ofNat]
    calc (slitSolution ∘ e) x * (2 * ‖x‖) ≤ 1 * (2 * 1) := by
          gcongr
          exact hv.trans hs1
      _ = 2 := by norm_num
  rw [gradient_neg_norm_sq_mul_slitSolution_comp e hx]
  linarith [norm_add_le (-‖x‖ ^ 2 • ∇ (slitSolution ∘ e) x) ((slitSolution ∘ e) x • (-2 : ℝ) • x)]

/-- The correction term $`-\|x\|^2 u` is $`C^1` off the pulled-back ray. -/
private theorem contDiffOn_neg_norm_sq_mul_slitSolution_comp :
    ContDiffOn ℝ 1 (fun y => -‖y‖ ^ 2 * (slitSolution ∘ e) y)
      {x | (e x).fst < 0 ∨ (e x).snd ≠ 0} :=
  (contDiff_norm_sq ℝ).neg.contDiffOn.mul (contDiffOn_slitSolution_comp e)

/-! ### Integrability on the slit disc -/

/-- The slit disc pulled back along {lean}`e` lies in the pulled-back slit plane. -/
private theorem comap_slitUnitDiscOpens_subset :
    (Opens.comap ⟨e, e.continuous⟩ slitUnitDiscOpens : Set (EuclideanSpace ℝ ι)) ⊆
      {x | (e x).fst < 0 ∨ (e x).snd ≠ 0} :=
  fun _ hx => ((mem_comap_slitUnitDiscOpens e).1 hx).2

/-- The slit disc pulled back along {lean}`e` has finite measure. -/
private theorem isFiniteMeasure_restrict_comap_slitUnitDiscOpens :
    IsFiniteMeasure (volume.restrict
      (Opens.comap ⟨e, e.continuous⟩ slitUnitDiscOpens : Set (EuclideanSpace ℝ ι))) :=
  isFiniteMeasure_restrict.2 ((isBounded_comap_slitUnitDiscOpens e).measure_lt_top).ne

/-- The singular solution in coordinates is bounded on the slit disc. -/
private theorem memLp_slitSolution_comp (p : ℝ≥0∞) :
    MemLp (slitSolution ∘ e) p (volume.restrict
      (Opens.comap ⟨e, e.continuous⟩ slitUnitDiscOpens : Set (EuclideanSpace ℝ ι))) := by
  have := isFiniteMeasure_restrict_comap_slitUnitDiscOpens e
  refine MemLp.of_bound (continuous_slitSolution.comp e.continuous).aestronglyMeasurable 1 ?_
  filter_upwards [ae_restrict_mem (Opens.isOpen _).measurableSet] with x hx
  rw [Function.comp_apply, Real.norm_of_nonneg (slitSolution_nonneg _)]
  exact (slitSolution_le_sqrt_norm _).trans (Real.sqrt_le_one.2
    (by rw [e.norm_map]; exact ((mem_comap_slitUnitDiscOpens e).1 hx).1.le))

/-- The correction term $`-\|x\|^2 u` is bounded on the slit disc. -/
private theorem memLp_neg_norm_sq_mul_slitSolution_comp (p : ℝ≥0∞) :
    MemLp (fun y => -‖y‖ ^ 2 * (slitSolution ∘ e) y) p (volume.restrict
      (Opens.comap ⟨e, e.continuous⟩ slitUnitDiscOpens : Set (EuclideanSpace ℝ ι))) := by
  refine (memLp_slitSolution_comp e p).of_le_mul (c := 1)
    ((continuous_norm.pow 2).neg.mul
      (continuous_slitSolution.comp e.continuous)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (Opens.isOpen _).measurableSet] with x hx
  rw [norm_mul, norm_neg, norm_pow, norm_norm, one_mul]
  have hx1 := ((mem_comap_slitUnitDiscOpens e).1 hx).1
  exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hx1.le)

/-- The gradient of the correction term $`-\|x\|^2 u` is bounded on the slit disc. -/
private theorem memLp_gradient_neg_norm_sq_mul_slitSolution_comp :
    MemLp (∇ (fun y => -‖y‖ ^ 2 * (slitSolution ∘ e) y)) ⊤ (volume.restrict
      (Opens.comap ⟨e, e.continuous⟩ slitUnitDiscOpens : Set (EuclideanSpace ℝ ι))) := by
  have := isFiniteMeasure_restrict_comap_slitUnitDiscOpens e
  refine MemLp.of_bound ((((contDiffOn_neg_norm_sq_mul_slitSolution_comp e).gradient_of_isOpen
    (isOpen_setOf_fst_lt_zero_or_snd_ne_zero_comp e) (m := 0) (by simp)).continuousOn.mono
      (comap_slitUnitDiscOpens_subset e)).aestronglyMeasurable (Opens.isOpen _).measurableSet) 3 ?_
  filter_upwards [ae_restrict_mem (Opens.isOpen _).measurableSet] with x hx
  exact norm_gradient_neg_norm_sq_mul_slitSolution_comp_le e hx

/-- The gradient of the singular solution in coordinates is {lean}`p`-integrable on the pulled-back
slit disc exactly when the gradient of the singular solution is {lean}`p`-integrable on the slit
disc: {lean}`e` preserves volume and $`\nabla(u \circ e) = e^{-1} \circ \nabla u \circ e`. -/
private theorem memLp_gradient_slitSolution_comp_iff {p : ℝ≥0∞} :
    MemLp (∇ (slitSolution ∘ e)) p (volume.restrict
        (Opens.comap ⟨e, e.continuous⟩ slitUnitDiscOpens : Set (EuclideanSpace ℝ ι))) ↔
      MemLp (∇ slitSolution) p (volume.restrict slitUnitDisc) := by
  have hmp : MeasurePreserving e (volume.restrict
      (Opens.comap ⟨e, e.continuous⟩ slitUnitDiscOpens : Set (EuclideanSpace ℝ ι)))
      (volume.restrict slitUnitDisc) := by
    rw [Opens.coe_comap, coe_slitUnitDiscOpens]
    exact e.measurePreserving.restrict_preimage isOpen_slitUnitDisc.measurableSet
  have hu := measurable_gradient (𝕜 := ℝ) slitSolution
  rw [memLp_iff, memLp_iff, ← inhmgELpNorm_comp_measurePreserving hu.aestronglyMeasurable hmp,
    inhmgELpNorm_congr_norm_ae (measurable_gradient (𝕜 := ℝ) _).aestronglyMeasurable
      (hu.comp e.continuous.measurable).aestronglyMeasurable (ae_of_all _ fun x => ?_)]
  rw [gradient_comp_linearIsometryEquiv_right, LinearIsometryEquiv.norm_map, Function.comp_apply]

/-- The gradient of the singular solution in coordinates is square integrable on the slit disc. -/
private theorem memLp_gradient_slitSolution_comp_two :
    MemLp (∇ (slitSolution ∘ e)) 2 (volume.restrict
      (Opens.comap ⟨e, e.continuous⟩ slitUnitDiscOpens : Set (EuclideanSpace ℝ ι))) :=
  (memLp_gradient_slitSolution_comp_iff e).2 (memLp_gradient_slitSolution two_ne_zero
    (by norm_num) isOpen_slitUnitDisc.measurableSet (isBounded_ball.subset slitUnitDisc_subset_ball)
    slitUnitDisc_subset_setOf_fst_lt_zero_or_snd_ne_zero)

/-- The gradient of the singular solution in coordinates is not $`4`-integrable on the slit disc. -/
private theorem not_memLp_gradient_slitSolution_comp_four :
    ¬ MemLp (∇ (slitSolution ∘ e)) 4 (volume.restrict
      (Opens.comap ⟨e, e.continuous⟩ slitUnitDiscOpens : Set (EuclideanSpace ℝ ι))) := fun h =>
  lt_irrefl _ (lt_four_of_memLp_gradient_slitSolution (by norm_num) (by norm_num)
    ((memLp_gradient_slitSolution_comp_iff e).1 h))

/-! ### The counterexample -/

/-- $`w = (1 - \|x\|^2) u` vanishes on the frontier of the slit disc: on the unit circle the first
factor vanishes, and on the slit $`u` does. -/
private theorem one_sub_norm_sq_mul_slitSolution_eq_zero {x : EuclideanSpace ℝ ι}
    (hx : x ∈ frontier
      (Opens.comap ⟨e, e.continuous⟩ slitUnitDiscOpens : Set (EuclideanSpace ℝ ι))) :
    (1 - ‖x‖ ^ 2) * slitSolution (e x) = 0 := by
  rw [(Opens.isOpen _).frontier_eq] at hx
  obtain ⟨hcl, hnot⟩ := hx
  have hle : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.1 (closure_ball_subset_closedBall
    (closure_mono (fun _ hy => mem_ball_zero_iff.2 ((mem_comap_slitUnitDiscOpens e).1 hy).1) hcl))
  rcases hle.lt_or_eq with hlt | heq
  · have h : ¬((e x).fst < 0 ∨ (e x).snd ≠ 0) := fun h =>
      hnot ((mem_comap_slitUnitDiscOpens e).2 ⟨hlt, h⟩)
    push Not at h
    rw [slitSolution_eq_zero_iff.2 h, mul_zero]
  · simp [heq]

variable [DecidableEq ι]

/-- *The global $`W^{1,q}` estimate fails on the slit disc for $`q \ge 4`.* Let $`\Omega` be the
slit disc $`B(0, 1) \setminus [0, 1) \times \{0\}`, pulled back to $`\mathbb{R}^n` along a linear
isometry $`e : \mathbb{R}^n \simeq \mathbb{R}^2`, and let $`u = r^{1/2} \sin(\theta/2)`
({name}`TauCeti.PDE.slitSolution`). Then $`w = (1 - \|x\|^2) u` lies in $`H^1_0(\Omega)` and solves
$`-\Delta w = -\operatorname{div} H` against test functions on $`\Omega` for a bounded field $`H`,
namely $`H = \nabla(-\|x\|^2 u)`, while $`\nabla w` is not $`q`-integrable on $`\Omega` for any
$`q \ge 4`, including $`q = \infty`. -/
theorem exists_mem_w1p0Submodule_one_sub_norm_sq_mul_slitSolution :
    ∃ w : W1p volume (Opens.comap ⟨e, e.continuous⟩ slitUnitDiscOpens) 2,
      w ∈ w1p0Submodule volume (Opens.comap ⟨e, e.continuous⟩ slitUnitDiscOpens) 2 ∧
      W1p.value w =ᵐ[volume.restrict
          (Opens.comap ⟨e, e.continuous⟩ slitUnitDiscOpens : Set (EuclideanSpace ℝ ι))]
        (fun x => (1 - ‖x‖ ^ 2) * slitSolution (e x)) ∧
      ∃ H : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι,
        MemLp H ⊤ (volume.restrict
          (Opens.comap ⟨e, e.continuous⟩ slitUnitDiscOpens : Set (EuclideanSpace ℝ ι))) ∧
        (∀ φ : 𝓓(Opens.comap ⟨e, e.continuous⟩ slitUnitDiscOpens, ℝ),
          energyFormH1 (fun _ => (1 : Matrix ι ι ℝ)) 0 0 w
              (W1p.ofTestFunctionₗ volume (Opens.comap ⟨e, e.continuous⟩ slitUnitDiscOpens) 2 φ) =
            ∫ x in (Opens.comap ⟨e, e.continuous⟩ slitUnitDiscOpens : Set (EuclideanSpace ℝ ι)),
              ⟪H x, ∇ (φ : EuclideanSpace ℝ ι → ℝ) x⟫_ℝ) ∧
        ∀ q : ℝ≥0∞, 4 ≤ q → ¬ MemLp (W1p.gradient w) q (volume.restrict
          (Opens.comap ⟨e, e.continuous⟩ slitUnitDiscOpens : Set (EuclideanSpace ℝ ι))) := by
  have := isFiniteMeasure_restrict_comap_slitUnitDiscOpens e
  have hH := memLp_gradient_neg_norm_sq_mul_slitSolution_comp e
  -- `w = u + h` with `u` harmonic and `h = -‖x‖² u`, both in `W^{1,2}` of the slit disc.
  obtain ⟨V, hVv, hVg⟩ := W1p.exists_value_gradient_ae_eq_of_contDiffOn
    ((contDiffOn_slitSolution_comp e).mono (comap_slitUnitDiscOpens_subset e))
    (memLp_slitSolution_comp e 2) (memLp_gradient_slitSolution_comp_two e)
  obtain ⟨W, hWv, hWg⟩ := W1p.exists_value_gradient_ae_eq_of_contDiffOn
    ((contDiffOn_neg_norm_sq_mul_slitSolution_comp e).mono (comap_slitUnitDiscOpens_subset e))
    (memLp_neg_norm_sq_mul_slitSolution_comp e 2) (hH.mono_exponent le_top)
  have hval : W1p.value (V + W) =ᵐ[volume.restrict
      (Opens.comap ⟨e, e.continuous⟩ slitUnitDiscOpens : Set (EuclideanSpace ℝ ι))]
      fun x => (1 - ‖x‖ ^ 2) * slitSolution (e x) := by
    filter_upwards [W1p.value_add_ae V W, hVv, hWv] with x h1 h2 h3
    rw [h1, Pi.add_apply, h2, h3, Function.comp_apply]
    ring
  refine ⟨V + W, W1p.mem_w1p0Submodule_of_continuousOn_closure ENNReal.ofNat_ne_top
    (isBounded_comap_slitUnitDiscOpens e) ((continuous_const.sub (continuous_norm.pow 2)).mul
      (continuous_slitSolution.comp e.continuous)).continuousOn
    (fun x hx => one_sub_norm_sq_mul_slitSolution_eq_zero e hx) hval, hval, _, hH,
    fun φ => ?_, fun q hq hmem => ?_⟩
  · -- The harmonic part contributes nothing against test functions.
    rw [energyFormH1_add_left (memLp_energyIntegrand_const_zero_zero 1),
      energyFormH1_one_zero_zero_ofTestFunctionₗ_eq_neg_integral_laplacian_smul hVv,
      (InnerProductSpace.HarmonicOnNhd.weaklyHarmonicOn fun x hx => harmonicAt_slitSolution_comp e
        (comap_slitUnitDiscOpens_subset e hx)).integral_laplacian_smul_eq_zero,
      neg_zero, zero_add, energyFormH1_one_zero_zero_eq_inner, L2.inner_def,
      W1p.setIntegral_inner_gradient_ofTestFunctionₗ]
    refine integral_congr_ae ?_
    filter_upwards [hWg] with x hx
    rw [hx]
  · -- Otherwise `∇u = ∇w - ∇h` would be `4`-integrable.
    refine not_memLp_gradient_slitSolution_comp_four e
      (((hmem.mono_exponent hq).sub (hH.mono_exponent le_top)).ae_eq ?_)
    filter_upwards [W1p.gradient_add_ae V W, hVg, hWg] with x h1 h2 h3
    rw [Pi.sub_apply, h1, Pi.add_apply, h2, h3, add_sub_cancel_right]

/-- *The Laplacian is not $`W^{1,q}`-regular on the slit disc for $`q \ge 4`.* For the slit disc
$`B(0, 1) \setminus [0, 1) \times \{0\}`, pulled back to $`\mathbb{R}^n` along a linear isometry
$`e : \mathbb{R}^n \simeq \mathbb{R}^2`, no constant {lean}`K` bounds $`\|\nabla w\|_q` by
$`K \|H\|_q` for the $`H^1_0` solutions $`w` of $`-\Delta w = -\operatorname{div} H`. So the global
$`W^{1,q}` estimate, which holds for every finite $`q > 2` on bounded $`C^1` domains, depends on the
boundary. -/
theorem not_laplacianW1qRegular_comap_slitUnitDiscOpens {q : ℝ≥0∞} (hq : 4 ≤ q) (K : ℝ≥0) :
    ¬ LaplacianW1qRegular volume (Opens.comap ⟨e, e.continuous⟩ slitUnitDiscOpens) q K := by
  have := isFiniteMeasure_restrict_comap_slitUnitDiscOpens e
  obtain ⟨w, hw, -, H, hH, hφ, hgrad⟩ :=
    exists_mem_w1p0Submodule_one_sub_norm_sq_mul_slitSolution e
  intro hreg
  have hHq := hH.mono_exponent (le_top : q ≤ ⊤)
  have hq0 : q ≠ 0 := ((by norm_num : (0 : ℝ≥0∞) < 4).trans_le hq).ne'
  exact hgrad q hq ((memLp_iff_eLpNorm_of_ne_zero hq0).2
    ((laplacianW1qRegular_iff.1 hreg w hw H hφ hHq).trans_lt
      (ENNReal.mul_lt_top ENNReal.coe_lt_top hHq.eLpNorm_lt_top)))

/-- *The Laplacian is not $`W^{1,q}_0`-regular on the slit disc for $`q \ge 4`*, since it is not
even $`W^{1,q}`-regular there ({name}`TauCeti.PDE.not_laplacianW1qRegular_comap_slitUnitDiscOpens`).
-/
theorem not_laplacianW1q0Regular_comap_slitUnitDiscOpens {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : 4 ≤ q)
    (K : ℝ≥0) :
    ¬ LaplacianW1q0Regular volume (Opens.comap ⟨e, e.continuous⟩ slitUnitDiscOpens) q K :=
  fun h => not_laplacianW1qRegular_comap_slitUnitDiscOpens e hq K (laplacianW1q0Regular_iff.1 h).1

end PDE

end TauCeti
