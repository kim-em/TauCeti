/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.GreenFunction.Rescaled
public import TauCeti.Analysis.PDE.GreenFunction.Representation.Basic
public import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.DirichletBall
import TauCeti.Analysis.InnerProductSpace.Harmonic.Analytic
import TauCeti.Analysis.InnerProductSpace.Laplacian.ParametricIntegral
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.BallPotential
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Distribution
import TauCeti.MeasureTheory.Integral.Kernel.Potential
import TauCeti.Topology.Algebra.Support
import TauCeti.Analysis.Normed.Module.Ball
import TauCeti.MeasureTheory.Integral.Dilation
import scripts.DocRoles

set_option doc.verso true

/-!
# Green's representation formula on a ball of any centre and radius

Let $`B = B(c, R)`, $`R > 0`, be a ball in $`\mathbb{R}^n`, $`n = 1` or $`n \ge 3`, and let $`G`,
given by {name}`TauCeti.rescaledBallGreenKernel` applied to $`n`, $`c` and $`R` be its Dirichlet
Green kernel, $`G(x, y) = \Phi(y - x) - \varphi(x, y)`, with $`\Phi` the Newtonian kernel and
$`\varphi` the corrector {forward_lean}`TauCeti.rescaledBallGreenCorrector n c R`. The weak solution
$`u \in H^1_0(B)` of $`-\Delta u = f` in $`B`, $`u = 0` on $`\partial B`, is the Green potential

$`u(x) = \int_B G(x, y) f(y) dy`

for almost every $`x \in B`, for every $`f \in L^2(B)`
({forward}`TauCeti.PDE.IsWeakSolutionDirichlet.value_ae_eq_setIntegral_rescaledBallGreenKernel_mul`).

For $`f` continuous with $`\operatorname{tsupport}(f) \subseteq B`, the harmonic correction
$`h(x) = \int \varphi(x, y) f(y) \, dy` is harmonic in $`B`
({forward}`TauCeti.harmonicOnNhd_integral_rescaledBallGreenCorrector_mul`), continuous on the closed
ball ({forward}`TauCeti.continuousOn_integral_rescaledBallGreenCorrector_mul`) and equal to the
Newtonian potential $`\Phi \star f` on the sphere
({forward}`TauCeti.integral_rescaledBallGreenCorrector_mul_eq_convolution`), because
$`\varphi(x, \cdot) = \Phi(\cdot - x)` for $`\|x - c\| = R`. So on the closed ball

$`\int G(x, y) f(y) \, dy = (\Phi \star f)(x) - h(x)`

({forward}`TauCeti.integral_rescaledBallGreenKernel_mul_eq_sub`): the Green potential is the
Newtonian potential corrected by the harmonic function with the same boundary values. For $`f` of
class $`C^2` the comparison of classical and weak solutions on a ball
({name}`TauCeti.PDE.IsWeakSolutionDirichlet.value_ae_eq_newtonianKernel_convolution_sub`) identifies
the Green potential with the weak solution
({forward}`TauCeti.PDE.IsWeakSolutionDirichlet.value_ae_eq_integral_rescaledBallGreenKernel_mul`).
For $`f \in L^2(B)` the representation follows by duality
({name}`TauCeti.PDE.IsWeakSolutionDirichlet.value_ae_eq_setIntegral_mul_of_forall_contDiff`): the
kernel is symmetric and $`|G(x, y)| \le |\Phi(x - y)| + C` on the ball
({name}`TauCeti.exists_abs_rescaledBallGreenKernel_le`), so the Green operator acts on $`L^1(B)`
({forward}`TauCeti.integrable_rescaledBallGreenKernel_mul`). For a pole in the closed ball,
$`G(x, \cdot)` is itself integrable on $`B`
({forward}`TauCeti.integrableOn_rescaledBallGreenKernel`). In the coordinates $`y = c + R \cdot z`
of the unit ball, the Green potential on $`B` is $`R^2` times a Green potential of
{name}`TauCeti.ballGreenKernel` ({forward}`TauCeti.setIntegral_rescaledBallGreenKernel_mul_eq`).

For $`c = 0` and $`R = 1` these are the statements of
{module -checked}`TauCeti.Analysis.PDE.GreenFunction.Representation.Ball.Basic` for
{name}`TauCeti.ballGreenKernel` ({name}`TauCeti.rescaledBallGreenKernel_zero_one`).

## References

* L. C. Evans, _Partial Differential Equations_, 2nd ed., Section 2.2.4 (Green's function, and
  Theorem 12 on the representation formula).
* D. Gilbarg, N. S. Trudinger, _Elliptic Partial Differential Equations of Second Order_,
  Sections 2.4 and 2.5.
-/

public section

namespace TauCeti

open InnerProductSpace Laplacian _root_.MeasureTheory Metric Set Filter Topology
open scoped Convolution

/-! ### The Green operator on $`L^1` of the ball -/

section Integrals

variable {n : ℕ}

/-- *The Green operator on $`L^1` of the ball $`B(c, R)`.* For {lean}`g` integrable on the ball, the
function $`(x, y) \mapsto G(x, y) g(y)` is integrable on the square of the ball. -/
theorem integrable_rescaledBallGreenKernel_mul {c : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ}
    {g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hg : IntegrableOn g (ball c R)) :
    Integrable (Function.uncurry fun x y => rescaledBallGreenKernel (n + 1) c R x y * g y)
      ((volume.restrict (ball c R)).prod (volume.restrict (ball c R))) := by
  obtain ⟨C, hC⟩ := exists_abs_rescaledBallGreenKernel_le (n + 1) c R
  exact (locallyIntegrable_newtonianKernel (n + 1)).integrable_uncurry_mul_of_abs_le
    measurableSet_ball isBounded_ball
    (measurable_rescaledBallGreenKernel _ c R).aestronglyMeasurable hC hg

/-- For a pole in the closed ball $`\|x - c\| \le R`, the Green kernel of $`B(c, R)` is integrable
on the ball. -/
theorem integrableOn_rescaledBallGreenKernel {c x : EuclideanSpace ℝ (Fin n)} {R : ℝ}
    (hx : ‖x - c‖ ≤ R) :
    IntegrableOn (rescaledBallGreenKernel n c R x) (ball c R) := by
  rcases hx.lt_or_eq with hx | hx
  swap
  · -- For a pole on the sphere the kernel vanishes; for `R = 0` the ball is empty.
    rcases (hx ▸ norm_nonneg (x - c) : 0 ≤ R).eq_or_lt with rfl | hR
    · simp
    simp_rw [funext (rescaledBallGreenKernel_eq_zero_of_norm_sub_eq_left hR hx)]
    exact integrableOn_zero
  -- Off the sphere, the kernel is the Newtonian kernel minus a corrector continuous on the closed
  -- ball.
  have hcorr : ContinuousOn (rescaledBallGreenCorrector n c R x) (closedBall c R) := fun y hy =>
    ((continuousAt_rescaledBallGreenCorrector (x := x) (y := y) (by
      rw [mul_comm]
      exact (norm_sub_mul_norm_sub_lt_sq hy (mem_ball_iff_norm.2 hx)).ne)).comp
      (Continuous.prodMk_right x).continuousAt).continuousWithinAt
  simp_rw [funext (rescaledBallGreenKernel_def c R x), newtonianKernel_sub_comm n _ x]
  exact (integrableOn_ball_newtonianKernel_sub x c R).sub
    ((hcorr.integrableOn_compact (isCompact_closedBall c R)).mono_set ball_subset_closedBall)

/-- *The Green potential of {lean}`ball c R` in the coordinates of the unit ball.* For $`0 \le R`,
the substitution $`y = c + R \cdot z` turns the Green potential of {lean}`g` on {lean}`ball c R`
into $`R^2` times the Green potential on the unit ball $`B` of $`z \mapsto g (c + R \cdot z)`:

$`\int_{B(c,R)} G_{c,R}(x, y) g(y) dy = R^2 \int_B G(R^{-1} \cdot (x - c), z) g(c + R \cdot z) dz`,

where $`G_{c,R}` $`=` {lean}`TauCeti.rescaledBallGreenKernel n c R` and $`G` $`=`
{lean}`TauCeti.ballGreenKernel n`. No integrability of {lean}`g` is needed. -/
theorem setIntegral_rescaledBallGreenKernel_mul_eq {c : EuclideanSpace ℝ (Fin n)} {R : ℝ}
    (hR : 0 ≤ R) (g : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ∫ y in ball c R, rescaledBallGreenKernel n c R x y * g y =
      R ^ 2 * ∫ z in ball 0 1, ballGreenKernel n (R⁻¹ • (x - c)) z * g (c + R • z) := by
  rcases hR.eq_or_lt with rfl | hR
  · simp
  set F : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ rescaledBallGreenKernel n c R x y * g y
  have hsub := Measure.setIntegral_ball_comp_add_smul volume F c hR 1
  have hF (z : EuclideanSpace ℝ (Fin n)) : F (c + R • z) =
      R ^ (2 - (n : ℝ)) * (ballGreenKernel n (R⁻¹ • (x - c)) z * g (c + R • z)) := by
    simp only [F, rescaledBallGreenKernel_eq_rpow_mul_ballGreenKernel c hR, add_sub_cancel_left,
      inv_smul_smul₀ hR.ne', mul_assoc]
  simp only [hF, integral_const_mul, smul_eq_mul, mul_one, finrank_euclideanSpace_fin] at hsub
  have hRn : (R ^ n : ℝ) ≠ 0 := pow_ne_zero n hR.ne'
  rw [eq_inv_mul_iff_mul_eq₀ hRn] at hsub
  rw [← hsub, ← mul_assoc, ← Real.rpow_natCast, ← Real.rpow_add hR, add_sub_cancel,
    Real.rpow_two]

end Integrals

/-! ### The harmonic correction for data supported in the ball -/

section Smooth

variable {n : ℕ} {c : EuclideanSpace ℝ (Fin n)} {R : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}

/-- The integrand $`\varphi(x, y) f(y)` of the harmonic correction is continuous on
$`\operatorname{closedBall}(c, R) \times \mathbb{R}^n`. -/
private theorem continuousOn_rescaledBallGreenCorrector_mul (hf : Continuous f)
    (hsupp : tsupport f ⊆ ball c R) :
    ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
      rescaledBallGreenCorrector n c R p.1 p.2 * f p.2) (closedBall c R ×ˢ univ) := by
  simpa only [smul_eq_mul] using hf.continuousOn_smul_comp_snd_of_continuousAt fun x hx y hy =>
    continuousAt_rescaledBallGreenCorrector (norm_sub_mul_norm_sub_lt_sq hx (hsupp hy)).ne

/-- *The harmonic correction is continuous up to the boundary.* For {lean}`f` continuous with
{lean}`tsupport f` inside $`B(c, R)`, $`x \mapsto \int \varphi(x, y) f(y) \, dy` is continuous on
the closed ball. -/
theorem continuousOn_integral_rescaledBallGreenCorrector_mul (hf : Continuous f)
    (hsupp : tsupport f ⊆ ball c R) :
    ContinuousOn (fun x => ∫ y, rescaledBallGreenCorrector n c R x y * f y) (closedBall c R) :=
  continuousOn_integral_of_compact_support (HasCompactSupport.of_tsupport_subset_ball hsupp)
    (continuousOn_rescaledBallGreenCorrector_mul hf hsupp) fun _ _ _ hy => by
      rw [image_eq_zero_of_notMem_tsupport hy, mul_zero]

/-- *The harmonic correction is harmonic.* For {lean}`f` continuous with {lean}`tsupport f` inside
$`B(c, R)`, $`x \mapsto \int \varphi(x, y) f(y) \, dy` is harmonic in $`B(c, R)`. -/
theorem harmonicOnNhd_integral_rescaledBallGreenCorrector_mul (hf : Continuous f)
    (hsupp : tsupport f ⊆ ball c R) :
    HarmonicOnNhd (fun x => ∫ y, rescaledBallGreenCorrector n c R x y * f y) (ball c R) :=
  harmonicOnNhd_integral_mul_of_contDiffOn
    (F := fun p => rescaledBallGreenCorrector n c R p.1 p.2) hf
    (HasCompactSupport.of_tsupport_subset_ball hsupp) (isOpen_ne_fun (by fun_prop) continuous_const)
    (contDiffOn_rescaledBallGreenCorrector c R) isOpen_ball
    (fun x hx y hy => (norm_sub_mul_norm_sub_lt_sq (ball_subset_closedBall hx) (hsupp hy)).ne)
    fun y hy => harmonicOnNhd_rescaledBallGreenCorrector_left
      (by rw [← dist_eq_norm]; exact (mem_ball.1 (hsupp hy)).le)

/-- *Boundary values of the harmonic correction.* On the sphere $`\|x - c\| = R` the corrector is
the Newtonian kernel, so the harmonic correction equals the Newtonian potential $`\Phi \star f`
there. -/
theorem integral_rescaledBallGreenCorrector_mul_eq_convolution (hR : 0 < R)
    {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x - c‖ = R) :
    ∫ y, rescaledBallGreenCorrector n c R x y * f y = (newtonianKernel n ⋆ f) x := by
  rw [convolution_eq_swap]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [rescaledBallGreenCorrector_eq_newtonianKernel_sub_of_norm_sub_eq_left hR hx,
    newtonianKernel_sub_comm _ x y, ContinuousLinearMap.lsmul_apply, smul_eq_mul]

/-- *The Green potential is the corrected Newtonian potential.* For {lean}`f` continuous with
{lean}`tsupport f` inside $`B(c, R)` and {lean}`x` in the closed ball,
$`\int G(x, y) f(y) \, dy = (\Phi \star f)(x) - \int \varphi(x, y) f(y) \, dy`. The subtracted term
is harmonic in the ball, continuous on its closure and equal to $`\Phi \star f` on the sphere. -/
theorem integral_rescaledBallGreenKernel_mul_eq_sub (hf : Continuous f)
    (hsupp : tsupport f ⊆ ball c R) {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x - c‖ ≤ R) :
    ∫ y, rescaledBallGreenKernel n c R x y * f y =
      (newtonianKernel n ⋆ f) x - ∫ y, rescaledBallGreenCorrector n c R x y * f y := by
  have hc : HasCompactSupport f := HasCompactSupport.of_tsupport_subset_ball hsupp
  have h1 : Integrable fun y => newtonianKernel n (x - y) * f y := by
    simpa using (hc.convolutionExists_right (ContinuousLinearMap.lsmul ℝ ℝ)
      (locallyIntegrable_newtonianKernel n) hf x).integrable_swap
  have h2 : Integrable fun y => rescaledBallGreenCorrector n c R x y * f y := by
    refine Continuous.integrable_of_hasCompactSupport ?_ hc.mul_left
    exact (continuousOn_rescaledBallGreenCorrector_mul hf hsupp).comp_continuous
      (continuous_const.prodMk continuous_id) fun _ =>
        ⟨by rwa [mem_closedBall, dist_eq_norm], mem_univ _⟩
  rw [convolution_eq_swap]
  simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  rw [← integral_sub h1 h2]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [rescaledBallGreenKernel_def, newtonianKernel_sub_comm _ x y, sub_mul]

/-- *The Green potential is smooth in the ball.* For {lean}`f` of class $`C^k` with
{lean}`tsupport f` inside $`B(c, R)`, $`x \mapsto \int G(x, y) f(y) \, dy` is of class $`C^k` in the
ball: it is the Newtonian potential $`\Phi \star f`, of class $`C^k`, minus a harmonic, hence
analytic, correction. -/
theorem contDiffOn_integral_rescaledBallGreenKernel_mul {k : ℕ∞} (hf : ContDiff ℝ k f)
    (hsupp : tsupport f ⊆ ball c R) :
    ContDiffOn ℝ k (fun x => ∫ y, rescaledBallGreenKernel n c R x y * f y) (ball c R) :=
  ((contDiff_newtonianKernel_convolution hf
    (HasCompactSupport.of_tsupport_subset_ball hsupp)).contDiffOn.sub
    ((harmonicOnNhd_integral_rescaledBallGreenCorrector_mul hf.continuous
      hsupp).analyticOnNhd.contDiffOn isOpen_ball.uniqueDiffOn)).congr fun _ hx =>
    integral_rescaledBallGreenKernel_mul_eq_sub hf.continuous hsupp
      (by rw [← dist_eq_norm]; exact (mem_ball.1 hx).le)

/-- *The Green potential is continuous up to the boundary.* For {lean}`f` continuous with
{lean}`tsupport f` inside $`B(c, R)`, $`x \mapsto \int G(x, y) f(y) \, dy` is continuous on the
closed ball. It vanishes on the sphere, by
{forward}`TauCeti.integral_rescaledBallGreenKernel_mul_eq_zero_of_norm_sub_eq`. -/
theorem continuousOn_integral_rescaledBallGreenKernel_mul (hf : Continuous f)
    (hsupp : tsupport f ⊆ ball c R) :
    ContinuousOn (fun x => ∫ y, rescaledBallGreenKernel n c R x y * f y) (closedBall c R) :=
  (((HasCompactSupport.of_tsupport_subset_ball hsupp).continuous_convolution_right
    (ContinuousLinearMap.lsmul ℝ ℝ) (locallyIntegrable_newtonianKernel n) hf).continuousOn.sub
    (continuousOn_integral_rescaledBallGreenCorrector_mul hf hsupp)).congr fun _ hx =>
    integral_rescaledBallGreenKernel_mul_eq_sub hf hsupp
      (by rw [← dist_eq_norm]; exact mem_closedBall.1 hx)

/-- *The Green potential vanishes on the boundary.* For every {lean}`f`, the Green potential
$`x \mapsto \int G(x, y) f(y) \, dy` is zero on the sphere $`\|x - c\| = R`, since
$`G(x, \cdot) = 0` there. -/
theorem integral_rescaledBallGreenKernel_mul_eq_zero_of_norm_sub_eq (hR : 0 < R)
    {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x - c‖ = R) :
    ∫ y, rescaledBallGreenKernel n c R x y * f y = 0 := by
  simp [rescaledBallGreenKernel_eq_zero_of_norm_sub_eq_left hR hx]

/-- *The Green potential solves Poisson's equation.* For $`n = 1` or $`n \ge 3` and {lean}`f` of
class $`C^2` with {lean}`tsupport f` inside the ball $`B(c, R)` of $`\mathbb{R}^n`, the Green
potential $`v(x) = \int G(x, y) f(y) \, dy` satisfies $`-\Delta v = f` in the ball. With
{name}`TauCeti.contDiffOn_integral_rescaledBallGreenKernel_mul`,
{name}`TauCeti.continuousOn_integral_rescaledBallGreenKernel_mul` and
{name}`TauCeti.integral_rescaledBallGreenKernel_mul_eq_zero_of_norm_sub_eq`, $`v` is the classical
solution of the Dirichlet problem $`-\Delta v = f` in the ball, $`v = 0` on the sphere. -/
theorem laplacian_integral_rescaledBallGreenKernel_mul (hn : n ≠ 2) (hn0 : n ≠ 0)
    (hf : ContDiff ℝ 2 f) (hsupp : tsupport f ⊆ ball c R) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ ball c R) :
    Δ (fun x => ∫ y, rescaledBallGreenKernel n c R x y * f y) x = -f x := by
  have hc := HasCompactSupport.of_tsupport_subset_ball hsupp
  have hh := harmonicOnNhd_integral_rescaledBallGreenCorrector_mul hf.continuous hsupp x hx
  have heq : (fun x => ∫ y, rescaledBallGreenKernel n c R x y * f y) =ᶠ[𝓝 x]
      newtonianKernel n ⋆ f - fun x => ∫ y, rescaledBallGreenCorrector n c R x y * f y := by
    filter_upwards [isOpen_ball.mem_nhds hx] with z hz
    exact integral_rescaledBallGreenKernel_mul_eq_sub hf.continuous hsupp
      (by rw [← dist_eq_norm]; exact (mem_ball.1 hz).le)
  rw [(laplacian_congr_nhds heq).self_of_nhds,
    (contDiff_newtonianKernel_convolution hf hc).contDiffAt.laplacian_sub hh.1,
    laplacian_newtonianKernel_convolution hn hn0 hf hc, hh.2.eq_of_nhds, Pi.zero_apply, sub_zero,
    Pi.neg_apply]

end Smooth

/-! ### Weak solutions of the Dirichlet problem -/

namespace PDE

open TopologicalSpace

section Weak

variable {n : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
  {c : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ}

/-- *Green's representation formula on $`B(c, R)` for smooth data.* Let $`n \ne 1`, so that the
dimension $`n + 1` is $`1` or at least $`3`, and let {lean}`f` be of class $`C^2` with
{lean}`tsupport f` inside the ball $`B = B(c, R)`. The weak solution $`u \in H^1_0(B)` of
$`-\Delta u = f` in $`B`, $`u = 0` on $`\partial B`, is the Green potential of {lean}`f`:
$`u(x) = \int G(x, y) f(y) \, dy` for almost every $`x \in B`. -/
theorem IsWeakSolutionDirichlet.value_ae_eq_integral_rescaledBallGreenKernel_mul (hn : n ≠ 1)
    {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hf : ContDiff ℝ 2 f)
    (hsupp : tsupport f ⊆ ball c R)
    (hΩ : (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) = ball c R)
    {g : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))}
    (hg : g =ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))] f)
    {u : W1p0 volume Omega 2} (hu : IsWeakSolutionDirichlet (fun _ => 1) 0 0 g u) :
    W1p.value (u : W1p volume Omega 2)
      =ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))]
        fun x => ∫ y, rescaledBallGreenKernel (n + 1) c R x y * f y := by
  rcases le_or_gt R 0 with hR | hR
  · -- A ball of nonpositive radius is empty.
    refine (ae_restrict_iff' Omega.isOpen.measurableSet).2 (Eventually.of_forall fun x hx => ?_)
    rw [hΩ, ball_eq_empty.2 hR] at hx
    exact hx.elim
  refine (hu.value_ae_eq_newtonianKernel_convolution_sub hn hf
    (HasCompactSupport.of_tsupport_subset_ball hsupp)
    (harmonicOnNhd_integral_rescaledBallGreenCorrector_mul hf.continuous hsupp)
    (continuousOn_integral_rescaledBallGreenCorrector_mul hf.continuous hsupp)
    (fun x hx => integral_rescaledBallGreenCorrector_mul_eq_convolution hR
      (by rwa [← dist_eq_norm, ← mem_sphere]))
    hΩ hg).trans ?_
  filter_upwards [ae_restrict_mem Omega.isOpen.measurableSet] with x hx
  rw [hΩ, mem_ball, dist_eq_norm] at hx
  exact (integral_rescaledBallGreenKernel_mul_eq_sub hf.continuous hsupp hx.le).symm

/-- *Green's representation formula on $`B(c, R)`.* Let $`n \ne 1`, so that the dimension $`n + 1`
is $`1` or at least $`3`, and let $`B = B(c, R)` with $`R > 0`. For every $`f \in L^2(B)`, the weak
solution $`u \in H^1_0(B)` of $`-\Delta u = f` in $`B`, $`u = 0` on $`\partial B`, is the Green
potential of {lean}`f`:

$`u(x) = \int_B G(x, y) f(y) dy` for almost every $`x \in B`. -/
theorem IsWeakSolutionDirichlet.value_ae_eq_setIntegral_rescaledBallGreenKernel_mul (hn : n ≠ 1)
    (hΩ : (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) = ball c R)
    {f : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))}
    {u : W1p0 volume Omega 2} (hu : IsWeakSolutionDirichlet (fun _ => 1) 0 0 f u) :
    W1p.value (u : W1p volume Omega 2)
      =ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))]
        fun x => ∫ y in ball c R, rescaledBallGreenKernel (n + 1) c R x y * f y := by
  have : IsFiniteMeasure (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
    isFiniteMeasure_restrict.2 (hΩ ▸ measure_ball_lt_top.ne)
  have hf : IntegrableOn f (ball c R) := by
    rw [← hΩ]
    exact (Lp.memLp f).integrable one_le_two
  have hGf := integrable_rescaledBallGreenKernel_mul hf
  rw [← hΩ] at hGf ⊢
  exact hu.value_ae_eq_setIntegral_mul_of_forall_contDiff hΩ.le (rescaledBallGreenKernel_comm c R)
    (fun ψ hψ _ hψsupp g hg w hw => hw.value_ae_eq_integral_rescaledBallGreenKernel_mul hn
      (hψ.of_le (by simp)) (hΩ ▸ hψsupp) hΩ hg) hGf

end Weak

end PDE

end TauCeti
