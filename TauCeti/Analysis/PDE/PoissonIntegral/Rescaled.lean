/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.PoissonIntegral.Ball
import TauCeti.Analysis.InnerProductSpace.Harmonic.Ball
import TauCeti.Analysis.Normed.Module.Ball
import TauCeti.Analysis.Normed.Module.Ball.Rescale
import scripts.DocRoles

set_option doc.verso true

/-!
# The Poisson integral of a Euclidean ball of any centre and radius

For a ball $`B(c, R)` of $`\mathbb{R}^n`, $`0 < R`, and boundary data $`g`, the *Poisson integral*

$`P_{c,R}[g](x) = \int_S K(R^{-1} \cdot (x - c), \theta)\, g(c + R \cdot \theta)\, d\sigma(\theta)`

is the Poisson integral {name}`TauCeti.ballPoissonIntegral` of the unit ball, read in the
coordinates $`x \mapsto R^{-1} \cdot (x - c)`. Here {forward_lean}`K = TauCeti.ballPoissonKernel`
and $`\sigma` = {name}`MeasureTheory.Measure.toSphere` of {name}`MeasureTheory.volume` is the
surface measure of the unit sphere $`S`, which parametrizes $`\operatorname{sphere}(c, R)` by
$`\theta \mapsto c + R \cdot \theta`; this is the parametrization in which Tau Ceti states sphere
means, as in
{name (scope := "TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Basic")}`InnerProductSpace.HarmonicOnNhd.integral_toSphere_eq`.
In the variable $`y = c + R \cdot \theta` the kernel against $`\sigma` is
$`\frac{R^{n - 2} (R^2 - \|x - c\|^2)}{n \omega_n \|x - y\|^n}`, where $`\omega_n` is the volume of
the unit ball ({forward}`TauCeti.rescaledBallPoissonIntegral_eq_integral`): the classical kernel
$`\frac{R^2 - \|x - c\|^2}{n \omega_n R \|x - y\|^n}` against the surface measure of
$`\operatorname{sphere}(c, R)`, times the Jacobian $`R^{n - 1}` of
$`\theta \mapsto c + R \cdot \theta`.

The boundary data are a function on the whole space, of which only the values on
$`\operatorname{sphere}(c, R)` enter ({forward}`TauCeti.rescaledBallPoissonIntegral_congr`), and
they need only be integrable on the sphere, not continuous. This is the generality in which the
Poisson integral represents the harmonic part of a subharmonic function on a ball, whose boundary
values are merely integrable.

The properties of the unit-ball Poisson integral transfer along the rescaling: $`P_{c,R}[g]` is
harmonic off the sphere, positive, linear and preserves constants in the ball, is continuous in
the boundary data for $`L^1` and for dominated pointwise convergence, attains continuous boundary
values, and represents every function harmonic in the ball and continuous on its closure.

## Main declarations

* {forward}`TauCeti.rescaledBallPoissonIntegral`: the Poisson integral of the ball
  $`\operatorname{ball}(c, R)`.
* {forward}`TauCeti.ballPoissonKernel_inv_smul_sub`: the Poisson kernel of the unit ball in the
  coordinates of $`\operatorname{ball}(c, R)`.
* {forward}`TauCeti.rescaledBallPoissonIntegral_eq_integral`: the kernel formula against $`\sigma`.
* {forward}`TauCeti.harmonicOnNhd_rescaledBallPoissonIntegral`: the Poisson integral is harmonic off
  the sphere.
* {forward}`TauCeti.rescaledBallPoissonIntegral_const`,
  {forward}`TauCeti.rescaledBallPoissonIntegral_add`,
  {forward}`TauCeti.rescaledBallPoissonIntegral_smul`,
  {forward}`TauCeti.rescaledBallPoissonIntegral_mono`: it is a positive linear operator preserving
  constants.
* {forward}`TauCeti.tendsto_rescaledBallPoissonIntegral_of_tendsto_lintegral`,
  {forward}`TauCeti.tendsto_rescaledBallPoissonIntegral_of_dominated`: continuity in the boundary
  data.
* {forward}`TauCeti.tendsto_rescaledBallPoissonIntegral`: the Poisson integral of continuous
  boundary data attains the boundary values.
* {forward}`TauCeti.eqOn_rescaledBallPoissonIntegral_of_harmonicOnNhd`: the Poisson representation
  of a function harmonic in $`\operatorname{ball}(c, R)` and continuous on
  $`\operatorname{closedBall}(c, R)`.

## References

* L. C. Evans, _Partial Differential Equations_, Section 2.2.4, Theorem 15.
* D. Gilbarg, N. S. Trudinger, _Elliptic Partial Differential Equations of Second Order_,
  Section 2.5, Theorem 2.6.
-/

public section

noncomputable section

namespace TauCeti

open InnerProductSpace MeasureTheory Metric Set Filter

open scoped Topology

variable {n : ℕ}

/-- The Poisson integral of the ball {lean}`ball c R` of $`\mathbb{R}^n`,

$`P_{c,R}[g](x) = \int_S K(R^{-1} \cdot (x - c), \theta)\, g(c + R \cdot \theta)\, d\sigma(\theta)`,

the unit-ball Poisson integral {name}`TauCeti.ballPoissonIntegral` of the data
$`\theta \mapsto g (c + R \cdot \theta)` evaluated at $`R^{-1} \cdot (x - c)`. For $`0 \le R`, only
the values of {lean}`g` on {lean}`sphere c R` matter
({forward}`TauCeti.rescaledBallPoissonIntegral_congr`). For $`0 < R` the kernel is
$`\frac{R^{n - 2} (R^2 - \|x - c\|^2)}{n \omega_n \|x - (c + R \cdot \theta)\|^n}`
({forward}`TauCeti.rescaledBallPoissonIntegral_eq_integral`). -/
def rescaledBallPoissonIntegral (c : EuclideanSpace ℝ (Fin n)) (R : ℝ)
    (g : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ballPoissonIntegral (fun θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ g (c + R • (θ : _)))
    (R⁻¹ • (x - c))

/-- The Poisson integral of {lean}`ball c R` is the unit-ball Poisson integral in the coordinates
$`x \mapsto R^{-1} \cdot (x - c)`. -/
theorem rescaledBallPoissonIntegral_def (c : EuclideanSpace ℝ (Fin n)) (R : ℝ)
    (g : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    rescaledBallPoissonIntegral c R g x =
      ballPoissonIntegral
        (fun θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ g (c + R • (θ : _)))
        (R⁻¹ • (x - c)) := by
  rw [rescaledBallPoissonIntegral]

/-- On the unit ball the Poisson integral is {name}`TauCeti.ballPoissonIntegral`. -/
@[simp]
theorem rescaledBallPoissonIntegral_zero_one (g : EuclideanSpace ℝ (Fin n) → ℝ) :
    rescaledBallPoissonIntegral 0 1 g =
      ballPoissonIntegral fun θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ g θ := by
  ext x
  simp [rescaledBallPoissonIntegral_def]

/-- The Poisson integral of {lean}`ball c R` depends only on the values of the data on
{lean}`sphere c R`. -/
theorem rescaledBallPoissonIntegral_congr {c : EuclideanSpace ℝ (Fin n)} {R : ℝ} (hR : 0 ≤ R)
    {g₁ g₂ : EuclideanSpace ℝ (Fin n) → ℝ} (h : EqOn g₁ g₂ (sphere c R)) :
    rescaledBallPoissonIntegral c R g₁ = rescaledBallPoissonIntegral c R g₂ := by
  ext x
  simp only [rescaledBallPoissonIntegral_def]
  congr 1
  ext θ
  exact h (add_smul_mem_sphere_one hR θ.property)

/-- *The Poisson kernel of the unit ball in the coordinates of {lean}`ball c R`.* For $`0 < R`,

$`K(R^{-1} \cdot (x - c), R^{-1} \cdot (y - c)) = \frac{R^{n - 2} (R^2 - \|x - c\|^2)}{n \omega_n \|x - y\|^n}`,

where $`\omega_n` is the volume of the unit ball. For {lean}`y` on {lean}`sphere c R` this is the
Poisson kernel of {lean}`ball c R` against the surface measure of the unit sphere. -/
theorem ballPoissonKernel_inv_smul_sub {R : ℝ} (hR : 0 < R) (c x y : EuclideanSpace ℝ (Fin n)) :
    ballPoissonKernel n (R⁻¹ • (x - c)) (R⁻¹ • (y - c)) =
      R ^ ((n : ℤ) - 2) * (R ^ 2 - ‖x - c‖ ^ 2) /
        ((n : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) * ‖x - y‖ ^ n) := by
  have hsub : R⁻¹ • (x - c) - R⁻¹ • (y - c) = R⁻¹ • (x - y) := by
    rw [← smul_sub, sub_sub_sub_cancel_right]
  rw [ballPoissonKernel_def, hsub, norm_inv_smul_of_nonneg hR.le,
    norm_inv_smul_of_nonneg hR.le, zpow_sub₀ hR.ne', zpow_natCast]
  simp only [div_pow]
  field_simp

/-- *The Poisson kernel formula on {lean}`ball c R`.* For $`0 < R`, the Poisson integral of
{lean}`ball c R` integrates $`g (c + R \cdot \theta)` over the unit sphere against the kernel
$`\frac{R^{n - 2} (R^2 - \|x - c\|^2)}{n \omega_n \|x - (c + R \cdot \theta)\|^n}`. -/
theorem rescaledBallPoissonIntegral_eq_integral {c : EuclideanSpace ℝ (Fin n)} {R : ℝ}
    (hR : 0 < R) (g : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    rescaledBallPoissonIntegral c R g x =
      ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        R ^ ((n : ℤ) - 2) * (R ^ 2 - ‖x - c‖ ^ 2) /
          ((n : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) *
            ‖x - (c + R • (θ : EuclideanSpace ℝ (Fin n)))‖ ^ n) * g (c + R • (θ : _))
        ∂volume.toSphere := by
  rw [rescaledBallPoissonIntegral_def, ballPoissonIntegral_def]
  refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
  have hθ : R⁻¹ • (c + R • (θ : EuclideanSpace ℝ (Fin n)) - c) = θ := by
    rw [add_sub_cancel_left, inv_smul_smul₀ hR.ne']
  simp only
  rw [← ballPoissonKernel_inv_smul_sub hR, hθ]

/-- The Poisson integral of {lean}`ball c R` with data that are not integrable on the sphere is the
junk value zero. -/
@[simp]
theorem rescaledBallPoissonIntegral_eq_zero_of_not_integrable {c : EuclideanSpace ℝ (Fin n)}
    {R : ℝ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ¬Integrable (fun θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ g (c + R • (θ : _)))
      volume.toSphere)
    (x : EuclideanSpace ℝ (Fin n)) : rescaledBallPoissonIntegral c R g x = 0 := by
  rw [rescaledBallPoissonIntegral_def, ballPoissonIntegral_eq_zero_of_not_integrable hg]

/-- *The Poisson integral of {lean}`ball c R` is harmonic* off the sphere {lean}`sphere c R`, for
$`0 \le R`; in particular it is harmonic throughout the open ball. -/
theorem harmonicOnNhd_rescaledBallPoissonIntegral (c : EuclideanSpace ℝ (Fin n)) {R : ℝ}
    (hR : 0 ≤ R) (g : EuclideanSpace ℝ (Fin n) → ℝ) :
    HarmonicOnNhd (rescaledBallPoissonIntegral c R g) (sphere c R)ᶜ := by
  rcases hR.eq_or_lt with rfl | hR
  · -- For `R = 0` the rescaling is the constant map to `0`.
    have hconst : rescaledBallPoissonIntegral c 0 g = fun _ ↦
        ballPoissonIntegral (fun _ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ g c) 0 := by
      ext x
      simp [rescaledBallPoissonIntegral_def]
    rw [hconst]
    exact harmonicOnNhd_const _
  have h := (harmonicOnNhd_comp_const_add_smul_iff (-(R⁻¹ • c)) (inv_ne_zero hR.ne')
    (f := ballPoissonIntegral
      (fun θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ g (c + R • (θ : _))))
    (s := (sphere (0 : EuclideanSpace ℝ (Fin n)) 1)ᶜ)).2 harmonicOnNhd_ballPoissonIntegral
  have hfun : (fun x ↦ ballPoissonIntegral
      (fun θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ g (c + R • (θ : _)))
        (-(R⁻¹ • c) + R⁻¹ • x)) = rescaledBallPoissonIntegral c R g := by
    ext x
    rw [rescaledBallPoissonIntegral_def, smul_sub, neg_add_eq_sub]
  have hpre : (fun x : EuclideanSpace ℝ (Fin n) ↦ -(R⁻¹ • c) + R⁻¹ • x) ⁻¹'
      (sphere (0 : EuclideanSpace ℝ (Fin n)) 1)ᶜ = (sphere c R)ᶜ := by
    ext x
    rw [mem_preimage, mem_compl_iff, mem_compl_iff, neg_add_eq_sub, ← smul_sub,
      inv_smul_sub_mem_sphere_zero_iff hR, mul_one]
  rwa [hfun, hpre] at h

/-- The Poisson integral of {lean}`ball c R` of zero data is zero. -/
@[simp]
theorem rescaledBallPoissonIntegral_zero (c : EuclideanSpace ℝ (Fin n)) (R : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : rescaledBallPoissonIntegral c R 0 x = 0 := by
  simp [rescaledBallPoissonIntegral_def]

/-- The Poisson integral of {lean}`ball c R` is additive in data integrable on the sphere. -/
theorem rescaledBallPoissonIntegral_add {c : EuclideanSpace ℝ (Fin n)} {R : ℝ}
    {g₁ g₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg₁ : Integrable (fun θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ g₁ (c + R • (θ : _)))
      volume.toSphere)
    (hg₂ : Integrable (fun θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ g₂ (c + R • (θ : _)))
      volume.toSphere) (x : EuclideanSpace ℝ (Fin n)) :
    rescaledBallPoissonIntegral c R (g₁ + g₂) x =
      rescaledBallPoissonIntegral c R g₁ x + rescaledBallPoissonIntegral c R g₂ x := by
  simp only [rescaledBallPoissonIntegral_def]
  exact ballPoissonIntegral_add hg₁ hg₂

/-- The Poisson integral of {lean}`ball c R` commutes with real scalar multiplication of the data.
-/
@[simp]
theorem rescaledBallPoissonIntegral_smul (c : EuclideanSpace ℝ (Fin n)) (R a : ℝ)
    (g : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    rescaledBallPoissonIntegral c R (a • g) x = a • rescaledBallPoissonIntegral c R g x := by
  simp only [rescaledBallPoissonIntegral_def]
  exact ballPoissonIntegral_smul a _ _

/-- The Poisson integral of {lean}`ball c R` preserves constant data at every point of the open
ball, $`n \ne 0`. -/
@[simp]
theorem rescaledBallPoissonIntegral_const (hn : n ≠ 0) {c x : EuclideanSpace ℝ (Fin n)} {R : ℝ}
    (hx : x ∈ ball c R) (a : ℝ) :
    rescaledBallPoissonIntegral c R (fun _ ↦ a) x = a := by
  rw [rescaledBallPoissonIntegral_def]
  exact ballPoissonIntegral_const hn (mem_ball_zero_iff.1 (inv_smul_sub_mem_ball_zero_one hx)) a

/-- The Poisson integral of {lean}`ball c R` preserves order between data integrable on the sphere,
at every point of the open ball. -/
theorem rescaledBallPoissonIntegral_mono {c x : EuclideanSpace ℝ (Fin n)} {R : ℝ}
    {g₁ g₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg₁ : Integrable (fun θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ g₁ (c + R • (θ : _)))
      volume.toSphere)
    (hg₂ : Integrable (fun θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ g₂ (c + R • (θ : _)))
      volume.toSphere)
    (hle : ∀ y ∈ sphere c R, g₁ y ≤ g₂ y) (hx : x ∈ ball c R) :
    rescaledBallPoissonIntegral c R g₁ x ≤ rescaledBallPoissonIntegral c R g₂ x := by
  have hR : 0 < R := pos_of_mem_ball hx
  simp only [rescaledBallPoissonIntegral_def]
  exact ballPoissonIntegral_mono hg₁ hg₂ (fun θ ↦ hle _ (add_smul_mem_sphere_one hR.le θ.property))
    (mem_ball_zero_iff.1 (inv_smul_sub_mem_ball_zero_one hx))

/-- Data nonnegative on {lean}`sphere c R` have a nonnegative Poisson integral in {lean}`ball c R`.
-/
theorem rescaledBallPoissonIntegral_nonneg {c x : EuclideanSpace ℝ (Fin n)} {R : ℝ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ∀ y ∈ sphere c R, 0 ≤ g y) (hx : x ∈ ball c R) :
    0 ≤ rescaledBallPoissonIntegral c R g x := by
  have hR : 0 < R := pos_of_mem_ball hx
  rw [rescaledBallPoissonIntegral_def]
  exact ballPoissonIntegral_nonneg (fun θ ↦ hg _ (add_smul_mem_sphere_one hR.le θ.property))
    (mem_ball_zero_iff.1 (inv_smul_sub_mem_ball_zero_one hx))

/-- *Continuity of the Poisson integral of {lean}`ball c R` in the data, for $`L^1` convergence on
the sphere.* If $`\theta \mapsto g_i (c + R \cdot \theta)` tends to
$`\theta \mapsto g (c + R \cdot \theta)` in $`L^1` of the unit sphere, then
$`P_{c,R}[g_i](x) \to P_{c,R}[g](x)` at every {lean}`x`. -/
theorem tendsto_rescaledBallPoissonIntegral_of_tendsto_lintegral {ι : Type*} {l : Filter ι}
    {c : EuclideanSpace ℝ (Fin n)} {R : ℝ} {g : ι → EuclideanSpace ℝ (Fin n) → ℝ}
    {g₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ∀ i, Integrable (fun θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      g i (c + R • (θ : _))) volume.toSphere)
    (hg₀ : Integrable (fun θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ g₀ (c + R • (θ : _)))
      volume.toSphere)
    (h : Tendsto (fun i ↦ ∫⁻ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      ‖g i (c + R • (θ : _)) - g₀ (c + R • (θ : _))‖ₑ ∂volume.toSphere) l (𝓝 0))
    (x : EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun i ↦ rescaledBallPoissonIntegral c R (g i) x) l
      (𝓝 (rescaledBallPoissonIntegral c R g₀ x)) := by
  simp only [rescaledBallPoissonIntegral_def]
  exact tendsto_ballPoissonIntegral_of_tendsto_lintegral hg hg₀ h _

/-- *Dominated convergence for the Poisson integral of {lean}`ball c R`.* If the data converge
almost everywhere on the sphere, parametrized by $`\theta \mapsto c + R \cdot \theta`, and are
dominated there by an integrable function, then $`P_{c,R}[g_i](x) \to P_{c,R}[g](x)` at every
{lean}`x`. This covers monotone approximation of the boundary values of an upper semicontinuous
function by continuous ones. -/
theorem tendsto_rescaledBallPoissonIntegral_of_dominated {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {c : EuclideanSpace ℝ (Fin n)} {R : ℝ}
    {g : ι → EuclideanSpace ℝ (Fin n) → ℝ} {g₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    {bound : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hmeas : ∀ᶠ i in l, AEStronglyMeasurable (fun θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      g i (c + R • (θ : _))) volume.toSphere)
    (hbound : ∀ᶠ i in l, ∀ᵐ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ∂volume.toSphere,
      ‖g i (c + R • (θ : _))‖ ≤ bound θ)
    (hint : Integrable bound volume.toSphere)
    (hlim : ∀ᵐ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ∂volume.toSphere,
      Tendsto (fun i ↦ g i (c + R • (θ : _))) l (𝓝 (g₀ (c + R • (θ : _)))))
    (x : EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun i ↦ rescaledBallPoissonIntegral c R (g i) x) l
      (𝓝 (rescaledBallPoissonIntegral c R g₀ x)) := by
  simp only [rescaledBallPoissonIntegral_def]
  exact tendsto_ballPoissonIntegral_of_dominated hmeas hbound hint hlim _

/-- *The Poisson integral of {lean}`ball c R` attains continuous boundary values.* For data
{lean}`g` continuous on {lean}`sphere c R` and a point {lean}`z` of the sphere, $`P_{c,R}[g](x)`
tends to {lean}`g z` as $`x` tends to {lean}`z` through the open ball. -/
theorem tendsto_rescaledBallPoissonIntegral {c : EuclideanSpace ℝ (Fin n)} {R : ℝ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContinuousOn g (sphere c R))
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ sphere c R) :
    Tendsto (rescaledBallPoissonIntegral c R g) (𝓝[ball c R] z) (𝓝 (g z)) := by
  rcases le_or_gt R 0 with hR | hR
  · -- For `R ≤ 0` the ball is empty, so the filter is trivial.
    rw [ball_eq_empty.2 hR, nhdsWithin_empty]
    exact tendsto_bot
  have hg' : Continuous fun θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ g (c + R • (θ : _)) :=
    hg.comp_continuous (by fun_prop) fun θ ↦ add_smul_mem_sphere_one hR.le θ.property
  have hz' : R⁻¹ • (z - c) ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
    (inv_smul_sub_mem_sphere_zero_iff hR).2 (by rwa [mul_one])
  have h := tendsto_ballPoissonIntegral hg' ⟨_, hz'⟩
  have hgz : g (c + R • R⁻¹ • (z - c)) = g z := by
    rw [smul_inv_smul₀ hR.ne', add_sub_cancel]
  rw [Subtype.coe_mk, hgz] at h
  -- The rescaling `x ↦ R⁻¹ • (x - c)` maps `ball c R` into the unit ball and `z` to the
  -- boundary point `R⁻¹ • (z - c)`.
  have hA : Tendsto (fun x : EuclideanSpace ℝ (Fin n) ↦ R⁻¹ • (x - c)) (𝓝[ball c R] z)
      (𝓝[ball 0 1] (R⁻¹ • (z - c))) := by
    refine tendsto_nhdsWithin_iff.2 ⟨((by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin n)
      ↦ R⁻¹ • (x - c)).tendsto z).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact inv_smul_sub_mem_ball_zero_one hx
  simpa only [Function.comp_def, ← rescaledBallPoissonIntegral_def] using h.comp hA

/-- *Poisson representation of harmonic functions on {lean}`ball c R`.* For $`n \ne 0`, a function
harmonic in {lean}`ball c R` and continuous on {lean}`closedBall c R` is the Poisson integral of its
values on {lean}`sphere c R` throughout the open ball. -/
theorem eqOn_rescaledBallPoissonIntegral_of_harmonicOnNhd (hn : n ≠ 0)
    {c : EuclideanSpace ℝ (Fin n)} {R : ℝ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hc : ContinuousOn u (closedBall c R)) (hu : HarmonicOnNhd u (ball c R)) :
    EqOn u (rescaledBallPoissonIntegral c R u) (ball c R) := by
  rcases le_or_gt R 0 with hR | hR
  · -- For `R ≤ 0` the ball is empty.
    rw [ball_eq_empty.2 hR]
    exact eqOn_empty _ _
  -- The rescaled function `v y = u (c + R • y)` is harmonic in the unit ball and continuous on
  -- its closure, so it is the unit-ball Poisson integral of its boundary values.
  have hvc : ContinuousOn (fun y : EuclideanSpace ℝ (Fin n) ↦ u (c + R • y)) (closedBall 0 1) :=
    hc.comp (by fun_prop) fun y hy ↦ by
      simpa only [mul_one] using add_smul_mem_closedBall (c := c) hR.le hy
  have hv := eqOn_ballPoissonIntegral_of_harmonicOnNhd hn hvc
    ((harmonicOnNhd_comp_const_add_smul_ball_iff c hR).2 hu)
  intro x hx
  have h := hv (inv_smul_sub_mem_ball_zero_one hx)
  dsimp only at h
  rw [smul_inv_smul₀ hR.ne', add_sub_cancel] at h
  rw [h, rescaledBallPoissonIntegral_def]

end TauCeti
