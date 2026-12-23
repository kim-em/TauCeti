/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Harmonic.Superharmonic
public import TauCeti.Analysis.PDE.GreenFunction.Greenian
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Basic
import TauCeti.Analysis.Normed.Module.Ball
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.BallPotential
import TauCeti.MeasureTheory.Integral.Average.Ball
import TauCeti.MeasureTheory.Integral.Lebesgue.Semicontinuity
import scripts.DocRoles

set_option doc.verso true

/-!
# Green potentials on a ball are superharmonic

Let $`B = B(c, R)` be a ball in $`\mathbb{R}^n`, $`n \ge 3`, and let
{forward_lean}`G = TauCeti.greenFunction B` be its Green function, with values in $`[0, \infty]`. On
the ball it is $`G(x, y) = \Phi(x - y) - \varphi(x, y)`, with $`\Phi` $`=`
{name}`TauCeti.fundamentalSolution` $`n` the fundamental solution of $`-\Delta`, equal to $`\top` at
the origin, and $`\varphi` $`=` {name}`TauCeti.rescaledBallGreenCorrector` $`n`, $`c`, $`R` the
harmonic corrector of the ball ({name}`TauCeti.greenFunction_ball_eq`); so $`G(x, x) = \top`
({name}`TauCeti.greenFunction_ball_self`), and off the diagonal $`G` is the real Green kernel
{forward_lean}`TauCeti.rescaledBallGreenKernel n c R`. This file proves that for every measure
$`\nu` finite on $`B` the *Green potential*

$`x \mapsto \int_B G(x, y)\, d\nu(y)`

is superharmonic on $`B` in the sense of {name}`TauCeti.IsSuperharmonicOn`
({forward}`TauCeti.isSuperharmonicOn_setLIntegral_greenFunction_ball`). For $`\nu = \delta_y` this
says that the Green function is superharmonic in its pole
({forward}`TauCeti.isSuperharmonicOn_greenFunction_ball`).

This is the regularity of the Green potential that the Riesz representation of a subharmonic
function $`u` on a ball needs, $`u = P[u] - \int_B G(\cdot, y)\, d\mu_u(y)` with $`\mu_u = \Delta u`
its Riesz measure. Approximating $`u` by smooth functions gives the formula almost everywhere, and
both sides are superharmonic functions (up to sign), so the formula holds at every point because
superharmonic functions equal almost everywhere are equal
({name}`TauCeti.IsSuperharmonicOn.eqOn_of_ae_eq`). Off the atoms of $`\nu`, which form a Lebesgue
null set, the potential is the integral of the real Green kernel
({forward}`TauCeti.setLIntegral_greenFunction_ball_eq_ofReal`), the form in which Green potentials
of measures appear in {module -checked}`TauCeti.Analysis.PDE.GreenFunction.Representation.L1`.

## The argument

* *Lower semicontinuity.* For a pole $`y \in B`, $`G(\cdot, y)` is continuous on $`B` as a function
  into $`[0, \infty]` ({forward}`TauCeti.continuousOn_greenFunction_ball`): off $`y` it is the real
  kernel, and at $`y` it tends to $`\top = G(y, y)` because $`\Phi` does at the origin
  ({name}`TauCeti.continuous_fundamentalSolution`). Fatou's lemma then makes the potential lower
  semicontinuous ({name}`TauCeti.lowerSemicontinuousAt_lintegral`).
* *The super-mean-value inequality.* For $`\operatorname{closedBall}(x, r) \subseteq B`, the average
  of $`G(\cdot, y)` over $`B(x, r)` is at most $`G(x, y)`
  ({forward}`TauCeti.setLIntegral_ball_greenFunction_ball_le`). Off the pole this is the
  super-mean-value property of the real kernel
  ({forward}`TauCeti.setAverage_ball_rescaledBallGreenKernel_le`): the Newtonian part satisfies it
  by Newton's computation of the potential of a uniform ball
  ({name}`TauCeti.setAverage_ball_newtonianKernel_sub_le`), and the corrector, harmonic in $`B`, has
  the mean-value property. By Tonelli's theorem the potential inherits the inequality, which bounds
  its ball means ({name}`TauCeti.ballMean_coe_ennreal_le_setLAverage`).
* *Finiteness somewhere.* Since $`G(z, y) \le \Phi(z - y)` and Newton's potential of the ball is
  bounded on it, the integral of $`G(\cdot, y)` over $`B` is bounded uniformly in $`y \in B`, so by
  Tonelli's theorem the potential is integrable on $`B`, hence finite at some point of the
  connected set $`B`.

In dimension one $`\Phi` is bounded near the origin, so the value $`\top` of $`G` on the diagonal is
not lower semicontinuous there. In the plane the Green kernel of a disc is the logarithmic
{name (scope := "TauCeti.Analysis.PDE.GreenFunction.Disk")}`TauCeti.planarGreenKernelDisk` on
$`\mathbb{C}`, and {name}`TauCeti.greenFunction_ball_eq` does not apply. Hence $`n \ge 3`.

## References

* D. H. Armitage and S. J. Gardiner, _Classical Potential Theory_, Springer Monographs in
  Mathematics, Springer, 2001, Chapter 4 (Green functions and Green potentials).
* J.-P. Demailly, _Complex Analytic and Differential Geometry_, Chapter I, §4, Proposition 4.22
  (the Riesz representation on balls).
-/

public section

namespace TauCeti

open InnerProductSpace MeasureTheory Metric Set Filter Topology
open scoped ENNReal

variable {n : ℕ} {c x y : EuclideanSpace ℝ (Fin n)} {R r : ℝ}

/-! ### The Green function of a ball in its pole -/

/-- The right side of {name}`TauCeti.greenFunction_ball_eq`, as a function on the whole space. It
agrees with the Green function of the ball on the ball, and unlike it, it is visibly jointly
measurable. -/
private noncomputable def greenKernelAux (n : ℕ) (c : EuclideanSpace ℝ (Fin n)) (R : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) : ℝ≥0∞ :=
  (fundamentalSolution n (x - y) - rescaledBallGreenCorrector n c R x y).toENNReal

private theorem measurable_greenKernelAux (hn : 2 ≤ n) :
    Measurable (Function.uncurry (greenKernelAux n c R)) := by
  simp only [Function.uncurry_def, greenKernelAux, sub_eq_add_neg (fundamentalSolution n _),
    ← EReal.coe_neg]
  refine Measurable.ereal_toENNReal (Measurable.add ?_ ?_)
  · exact (continuous_fundamentalSolution hn).measurable.comp measurable_sub
  · exact (measurable_rescaledBallGreenCorrector n c R).neg.coe_real_ereal

private theorem greenFunction_ball_eq_greenKernelAux (hn : 3 ≤ n) (hx : x ∈ ball c R)
    (hy : y ∈ ball c R) : greenFunction (ball c R) x y = greenKernelAux n c R x y :=
  greenFunction_ball_eq (by omega) (by omega) hx hy

private theorem setLIntegral_greenFunction_ball_eq_greenKernelAux (hn : 3 ≤ n)
    (ν : Measure (EuclideanSpace ℝ (Fin n))) (hx : x ∈ ball c R) :
    ∫⁻ y in ball c R, greenFunction (ball c R) x y ∂ν =
      ∫⁻ y in ball c R, greenKernelAux n c R x y ∂ν :=
  setLIntegral_congr_fun measurableSet_ball fun _ hy ↦
    greenFunction_ball_eq_greenKernelAux hn hx hy

/-- For a pole {lean}`y` in the ball, {lean}`(greenKernelAux n c R · y)` is continuous at every
point of the ball, including {lean}`y`, where it tends to $`\top` with $`\Phi`. -/
private theorem continuousAt_greenKernelAux (hn : 3 ≤ n) (hx : x ∈ ball c R)
    (hy : y ∈ ball c R) : ContinuousAt (fun x ↦ greenKernelAux n c R x y) x := by
  simp only [greenKernelAux, sub_eq_add_neg (fundamentalSolution n _), ← EReal.coe_neg]
  -- The corrector is continuous at `(x, y)`, since `‖x - c‖ ‖y - c‖ < R²`.
  have hφ : ContinuousAt (fun x ↦ rescaledBallGreenCorrector n c R x y) x :=
    (continuousAt_rescaledBallGreenCorrector
      (norm_sub_mul_norm_sub_lt_sq (ball_subset_closedBall hx) hy).ne).comp
      (f := fun z ↦ (z, y)) (by fun_prop)
  have hΦ : ContinuousAt (fun x ↦ fundamentalSolution n (x - y)) x :=
    ((continuous_fundamentalSolution (by omega)).comp (continuous_sub_right y)).continuousAt
  refine EReal.continuous_toENNReal.continuousAt.comp ?_
  exact (EReal.continuousAt_add (.inr (EReal.coe_ne_bot _)) (.inr (EReal.coe_ne_top _))).comp
    (hΦ.prodMk (continuous_coe_real_ereal.continuousAt.comp hφ.neg))

/-- *The Green function of a ball is continuous in its pole.* For $`n \ge 3` and {lean}`y` in the
ball $`B(c, R)`, the map $`x \mapsto G(x, y)` into $`[0, \infty]` is continuous on the ball, with
value $`\top` at $`x = y`. -/
theorem continuousOn_greenFunction_ball (hn : 3 ≤ n) (hy : y ∈ ball c R) :
    ContinuousOn (fun x ↦ greenFunction (ball c R) x y) (ball c R) :=
  ContinuousOn.congr (f := fun x ↦ greenKernelAux n c R x y)
    (fun _ hx ↦ (continuousAt_greenKernelAux hn hx hy).continuousWithinAt)
    fun _ hx ↦ greenFunction_ball_eq_greenKernelAux hn hx hy

private theorem integrableOn_ball_rescaledBallGreenCorrector (hxr : closedBall x r ⊆ ball c R)
    (hy : ‖y - c‖ ≤ R) :
    IntegrableOn (fun z ↦ rescaledBallGreenCorrector n c R z y) (ball x r) :=
  (((harmonicOnNhd_rescaledBallGreenCorrector_left hy).mono
    hxr).continuousOn.integrableOn_compact (isCompact_closedBall x r)).mono_set
    ball_subset_closedBall

/-- *The Green kernel of a ball has the super-mean-value property in its pole.* For a pole {lean}`y`
of the closed ball $`\|y - c\| \le R` and a closed ball
$`\operatorname{closedBall}(x, r) \subseteq B(c, R)` of positive radius not centred at {lean}`y`,
the average of $`G_{c,R}(\cdot, y)` over $`B(x, r)` is at most $`G_{c,R}(x, y)`. In dimension two
the Newtonian part {lean}`TauCeti.newtonianKernel 2` vanishes and this is the mean-value property of
the corrector. -/
theorem setAverage_ball_rescaledBallGreenKernel_le (hr : 0 < r)
    (hxr : closedBall x r ⊆ ball c R) (hy : ‖y - c‖ ≤ R) (hxy : x ≠ y) :
    ⨍ z in ball x r, rescaledBallGreenKernel n c R z y ≤ rescaledBallGreenKernel n c R x y := by
  -- Newton's computation for the Newtonian part, the mean-value property for the corrector.
  simp_rw [rescaledBallGreenKernel_def]
  rw [setAverage_fun_sub (integrableOn_ball_newtonianKernel_sub y x r)
      (integrableOn_ball_rescaledBallGreenCorrector hxr hy),
    ((harmonicOnNhd_rescaledBallGreenCorrector_left hy).mono hxr).setAverage_ball_eq hr]
  exact sub_le_sub_right (setAverage_ball_newtonianKernel_sub_le hxy.symm hr) _

/-- *The super-mean-value inequality of the Green function in its pole.* For $`n \ne 2`, a pole
{lean}`y` of the ball $`B(c, R)` and a closed ball
$`\operatorname{closedBall}(x, r) \subseteq B(c, R)`,
$`\int_{B(x, r)} G(z, y) dz \le |B(x, r)| G(x, y)`. In dimension zero the space is a point and this
is an equality. -/
theorem setLIntegral_ball_greenFunction_ball_le (hn2 : n ≠ 2)
    (hxr : closedBall x r ⊆ ball c R) (hy : y ∈ ball c R) :
    ∫⁻ z in ball x r, greenFunction (ball c R) z y ≤
      volume (ball x r) * greenFunction (ball c R) x y := by
  rcases le_or_gt r 0 with hr | hr
  · simp [ball_eq_empty.2 hr]
  rcases eq_or_ne n 0 with rfl | hn0
  · rw [setLIntegral_congr_fun (g := fun _ ↦ greenFunction (ball c R) x y) measurableSet_ball
      fun z _ ↦ by rw [Subsingleton.elim z x], setLIntegral_const, mul_comm]
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn0⟩⟩
  have hx : x ∈ ball c R := hxr (mem_closedBall_self hr.le)
  rcases eq_or_ne x y with rfl | hxy
  · rw [greenFunction_ball_self hn2 hn0 hx,
      ENNReal.mul_top (measure_ball_pos volume x hr).ne']
    exact le_top
  -- Off the pole the integrand is the real kernel, which is nonnegative there.
  have hae : ∀ᵐ z ∂volume.restrict (ball x r),
      greenFunction (ball c R) z y = ENNReal.ofReal (rescaledBallGreenKernel n c R z y) ∧
        0 ≤ rescaledBallGreenKernel n c R z y := by
    filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.2 (measure_singleton y)),
      ae_restrict_mem measurableSet_ball] with z hzy hz
    have hz' := hxr (ball_subset_closedBall hz)
    refine ⟨greenFunction_ball hn2 hz' hy hzy, ?_⟩
    exact (rescaledBallGreenKernel_pos hn2 (mem_ball_iff_norm.1 hz') (mem_ball_iff_norm.1 hy)
      (Ne.symm hzy)).le
  have hint : IntegrableOn (fun z ↦ rescaledBallGreenKernel n c R z y) (ball x r) := by
    simp_rw [rescaledBallGreenKernel_def]
    exact (integrableOn_ball_newtonianKernel_sub y x r).sub
      (integrableOn_ball_rescaledBallGreenCorrector hxr (mem_ball_iff_norm.1 hy).le)
  rw [lintegral_congr_ae (hae.mono fun _ h ↦ h.1),
    ← ofReal_integral_eq_lintegral_ofReal hint (hae.mono fun _ h ↦ h.2),
    greenFunction_ball hn2 hx hy hxy, ← ENNReal.ofReal_toReal measure_ball_lt_top.ne,
    ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, ← measureReal_def]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← measure_smul_setAverage _ measure_ball_lt_top.ne, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left
    (setAverage_ball_rescaledBallGreenKernel_le hr hxr (mem_ball_iff_norm.1 hy).le hxy)
    measureReal_nonneg

/-! ### Green potentials -/

/-- Off the atoms of {lean}`ν`, the Green potential on a ball is the integral of the real Green
kernel {lean}`rescaledBallGreenKernel n c R`: outside dimension two, for {lean}`x` in the ball
$`B(c, R)` with {lean}`ν {x} = 0`, $`\int_B G(x, y)\, d\nu(y) = \int_B G_{c,R}(x, y)^+\, d\nu(y)`.
-/
theorem setLIntegral_greenFunction_ball_eq_ofReal (hn : n ≠ 2)
    {ν : Measure (EuclideanSpace ℝ (Fin n))} (hx : x ∈ ball c R) (hνx : ν {x} = 0) :
    ∫⁻ y in ball c R, greenFunction (ball c R) x y ∂ν =
      ∫⁻ y in ball c R, ENNReal.ofReal (rescaledBallGreenKernel n c R x y) ∂ν := by
  refine setLIntegral_congr_fun_ae measurableSet_ball ?_
  filter_upwards [compl_mem_ae_iff.2 hνx] with y hxy hy
  exact greenFunction_ball hn hx hy (Ne.symm hxy)

/-- The Green potential is lower semicontinuous on the ball, by Fatou's lemma. -/
private theorem lowerSemicontinuousOn_setLIntegral_greenFunction_ball (hn : 3 ≤ n)
    (ν : Measure (EuclideanSpace ℝ (Fin n))) :
    LowerSemicontinuousOn (fun x ↦ ∫⁻ y in ball c R, greenFunction (ball c R) x y ∂ν)
      (ball c R) := by
  intro x hx
  have h := lowerSemicontinuousAt_lintegral (ρ := ν.restrict (ball c R))
    (F := greenKernelAux n c R) (x₀ := x)
    (fun _ ↦ ((measurable_greenKernelAux (by omega)).comp measurable_prodMk_left).aemeasurable)
    ((ae_restrict_mem measurableSet_ball).mono fun y hy ↦
      (continuousAt_greenKernelAux hn hx hy).lowerSemicontinuousAt)
  exact (h.lowerSemicontinuousWithinAt _).congr_of_eventuallyEq hx
    (eventually_nhdsWithin_of_forall fun x' hx' ↦
      (setLIntegral_greenFunction_ball_eq_greenKernelAux hn ν hx').symm)

/-- The Green potential satisfies the super-mean-value inequality, in integral form, by Tonelli's
theorem and {name}`TauCeti.setLIntegral_ball_greenFunction_ball_le`. -/
private theorem setLIntegral_ball_setLIntegral_greenFunction_ball_le (hn : 3 ≤ n)
    {ν : Measure (EuclideanSpace ℝ (Fin n))} [SFinite (ν.restrict (ball c R))]
    (hxr : closedBall x r ⊆ ball c R) :
    ∫⁻ z in ball x r, ∫⁻ y in ball c R, greenFunction (ball c R) z y ∂ν ≤
      (∫⁻ y in ball c R, greenFunction (ball c R) x y ∂ν) * volume (ball x r) := by
  have hK := measurable_greenKernelAux (n := n) (c := c) (R := R) (by omega)
  calc ∫⁻ z in ball x r, ∫⁻ y in ball c R, greenFunction (ball c R) z y ∂ν
      = ∫⁻ z in ball x r, ∫⁻ y in ball c R, greenKernelAux n c R z y ∂ν :=
        setLIntegral_congr_fun measurableSet_ball fun z hz ↦
          setLIntegral_greenFunction_ball_eq_greenKernelAux hn ν (hxr (ball_subset_closedBall hz))
    _ = ∫⁻ y in ball c R, (∫⁻ z in ball x r, greenKernelAux n c R z y) ∂ν :=
        lintegral_lintegral_swap hK.aemeasurable
    _ ≤ ∫⁻ y in ball c R, volume (ball x r) * greenFunction (ball c R) x y ∂ν := by
        refine setLIntegral_mono' measurableSet_ball fun y hy ↦ ?_
        rw [← setLIntegral_congr_fun measurableSet_ball fun z hz ↦
          greenFunction_ball_eq_greenKernelAux hn (hxr (ball_subset_closedBall hz)) hy]
        exact setLIntegral_ball_greenFunction_ball_le (by omega) hxr hy
    _ = (∫⁻ y in ball c R, greenFunction (ball c R) x y ∂ν) * volume (ball x r) := by
        rw [lintegral_const_mul' _ _ measure_ball_lt_top.ne, mul_comm]

/-- The Green potential of a measure finite on the ball has finite integral over the ball: since
$`G(z, y) \le \Phi(z - y)`, the integral of $`G(\cdot, y)` over the ball is at most Newton's
potential of the ball at $`y` ({name}`TauCeti.setIntegral_ball_newtonianKernel_sub_of_norm_sub_le`),
which is bounded uniformly in $`y`. -/
private theorem setLIntegral_setLIntegral_greenFunction_ball_ne_top (hn : 3 ≤ n)
    {ν : Measure (EuclideanSpace ℝ (Fin n))} (hν : ν (ball c R) ≠ ∞) :
    ∫⁻ z in ball c R, ∫⁻ y in ball c R, greenFunction (ball c R) z y ∂ν ≠ ∞ := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have : IsFiniteMeasure (ν.restrict (ball c R)) := isFiniteMeasure_restrict.2 hν
  rcases le_or_gt R 0 with hR | hR
  · simp [ball_eq_empty.2 hR]
  have hbound : ∀ y ∈ ball c R, ∫⁻ z in ball c R, greenKernelAux n c R z y ≤
      ENNReal.ofReal (R ^ 2 / (n * (n - 2)) + R ^ 2 / (2 * n)) := by
    intro y hy
    calc ∫⁻ z in ball c R, greenKernelAux n c R z y
        ≤ ∫⁻ z in ball c R, ENNReal.ofReal (newtonianKernel n (z - y)) := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_restrict_mem measurableSet_ball,
            ae_restrict_of_ae (compl_mem_ae_iff.2 (measure_singleton y))] with z hz hzy
          rw [← greenFunction_ball_eq_greenKernelAux hn hz hy,
            greenFunction_ball (by omega) hz hy hzy, newtonianKernel_sub_comm]
          exact ENNReal.ofReal_le_ofReal
            (rescaledBallGreenKernel_le_newtonianKernel_sub (by omega) c hR.le z y)
      _ = ENNReal.ofReal (R ^ 2 / (n * (n - 2)) + (R ^ 2 - ‖y - c‖ ^ 2) / (2 * n)) := by
          simp_rw [newtonianKernel_sub_comm n _ y]
          rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_ball_newtonianKernel_sub y c R)
              (ae_of_all _ fun _ ↦ newtonianKernel_nonneg n hn _),
            setIntegral_ball_newtonianKernel_sub_of_norm_sub_le (by omega)
              (mem_ball_iff_norm.1 hy).le]
      _ ≤ ENNReal.ofReal (R ^ 2 / (n * (n - 2)) + R ^ 2 / (2 * n)) := by
          gcongr
          nlinarith [norm_nonneg (y - c)]
  rw [setLIntegral_congr_fun measurableSet_ball fun z hz ↦
      setLIntegral_greenFunction_ball_eq_greenKernelAux hn ν hz,
    lintegral_lintegral_swap (measurable_greenKernelAux (by omega)).aemeasurable]
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hν)
    ((setLIntegral_mono' measurableSet_ball hbound).trans_eq (setLIntegral_const _ _))

/-- *Green potentials on a ball are superharmonic.* For $`n \ge 3` and a measure {lean}`ν` finite on
the ball $`B = B(c, R)`, the Green potential $`x \mapsto \int_B G(x, y)\, d\nu(y)` of {lean}`ν`,
with $`G` the Green function of $`B`, is superharmonic on $`B`. -/
theorem isSuperharmonicOn_setLIntegral_greenFunction_ball (hn : 3 ≤ n)
    {ν : Measure (EuclideanSpace ℝ (Fin n))} (hν : ν (ball c R) ≠ ∞) :
    IsSuperharmonicOn
      (fun x ↦ ((∫⁻ y in ball c R, greenFunction (ball c R) x y ∂ν : ℝ≥0∞) : EReal))
      (ball c R) := by
  have : IsFiniteMeasure (ν.restrict (ball c R)) := isFiniteMeasure_restrict.2 hν
  refine ⟨continuous_coe_ennreal_ereal.comp_lowerSemicontinuousOn
      (lowerSemicontinuousOn_setLIntegral_greenFunction_ball hn ν)
      fun _ _ h ↦ EReal.coe_ennreal_le_coe_ennreal_iff.2 h,
    fun x _ ↦ EReal.coe_ennreal_ne_bot _, fun x r hr hxr ↦ ?_, fun x hx ↦ ?_⟩
  · -- The ball mean is at most the lower average, which is at most the value at the centre.
    refine (ballMean_coe_ennreal_le_setLAverage _).trans
      (EReal.coe_ennreal_le_coe_ennreal_iff.2 ?_)
    rw [setLAverage_eq, ENNReal.div_le_iff (measure_ball_pos volume x hr).ne'
      measure_ball_lt_top.ne]
    exact setLIntegral_ball_setLIntegral_greenFunction_ball_le hn hxr
  · -- A potential that is `⊤` on the whole ball would have infinite integral over it.
    rw [(convex_ball c R).isPreconnected.connectedComponentIn hx]
    by_contra! htop
    refine setLIntegral_setLIntegral_greenFunction_ball_ne_top hn hν ?_
    rw [setLIntegral_congr_fun (g := fun _ ↦ ∞) measurableSet_ball fun z hz ↦
        EReal.coe_ennreal_eq_top_iff.1 (htop z hz),
      setLIntegral_const, ENNReal.top_mul (measure_ball_pos volume c (pos_of_mem_ball hx)).ne']

/-- *The Green function of a ball is superharmonic in its pole.* For $`n \ge 3` and {lean}`y` in the
ball $`B(c, R)`, the function $`x \mapsto G(x, y)`, equal to $`\top` at $`x = y`, is superharmonic
on the ball. This is the Green potential of the point mass $`\delta_y`. -/
theorem isSuperharmonicOn_greenFunction_ball (hn : 3 ≤ n) (hy : y ∈ ball c R) :
    IsSuperharmonicOn (fun x ↦ (greenFunction (ball c R) x y : EReal)) (ball c R) := by
  classical
  refine (isSuperharmonicOn_setLIntegral_greenFunction_ball hn (ν := Measure.dirac y)
    (measure_ne_top _ _)).congr fun x _ ↦ ?_
  simp only [setLIntegral_dirac, hy, ite_true]

end TauCeti
