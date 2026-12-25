/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Laplacian.ParametricIntegral
public import TauCeti.Analysis.PDE.FundamentalSolution.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import TauCeti.Analysis.InnerProductSpace.Harmonic.Basic
import TauCeti.MeasureTheory.Integral.DistRpow
import TauCeti.MeasureTheory.Integral.Kernel.Potential
import TauCeti.MeasureTheory.Measure.Typeclasses.Finite
import scripts.DocRoles

set_option doc.verso true

/-!
# The layer potentials of the Laplace equation

Let $`\Phi` = {name}`TauCeti.laplaceFundamentalSolution` applied to $`F` be the fundamental solution
of the negative Laplacian on a real inner product space $`F` of dimension $`m = 2` (the plane) or
$`m = 3` (space), and $`G` = {name}`TauCeti.divergenceKernel` applied to
{name}`MeasureTheory.volume` the field $`z / (\omega \|z\|^m)`, $`\omega` the area of the unit
sphere, so that $`\nabla\Phi = -G`. This file defines the double-layer kernel

$`\frac{\partial\Phi(x - y)}{\partial\nu(y)} = \langle \nu(y), G(x - y)\rangle = \frac{\langle \nu(y), x - y\rangle}{\omega \|x - y\|^m}`,

the derivative of $`\Phi(x - y)` at the source point $`y` in the direction of a vector field $`\nu`
(the normal of a surface), and the single- and double-layer potentials of a density $`\varphi`
against a measure $`\sigma` (the surface measure of a boundary):

$`S\varphi(x) = \int \Phi(x - y) \varphi(y) \, d\sigma(y)`,
$`D\varphi(x) = \int \frac{\partial\Phi(x - y)}{\partial\nu(y)} \varphi(y) \, d\sigma(y)`.

The kernels vanish at coincident points ($`\log 0 = 0` and $`0^{-1} = 0`). The main results are that
both potentials are harmonic off every compact set carrying $`\sigma`, and that the single-layer
potential is continuous on the whole space, across the carrier as well, when the balls of radius
$`r` centred on the carrier have mass at most $`C r^{\alpha}` with $`\alpha > m - 2` and the density
is bounded. The surface measure of a bounded $`C^2` boundary satisfies this growth bound with
$`\alpha = m - 1`. These are the starting point of the jump relations and of the boundary integral
equations of potential theory, where $`\sigma` is the surface measure of a bounded boundary.

The continuity is proved by truncating $`\Phi` at radius $`\delta` to the continuous kernel
$`\Phi_{\delta}(z) = \Phi(z')` with $`\|z'\| = \max \|z\| \delta`. By the growth bound the
$`L^1(\sigma)` distance between $`\Phi(x - \cdot)` and $`\Phi_{\delta}(x - \cdot)` is
$`O(\delta^{\alpha - s})` uniformly in $`x`, for any $`m - 2 < s < \alpha`, so $`S \varphi` is a
uniform limit of continuous potentials.

## Main declarations

* {forward}`TauCeti.doubleLayerKernel`: the double-layer kernel;
  {forward}`TauCeti.doubleLayerKernel_eq_inner_div`: its explicit form, and
  {forward}`TauCeti.doubleLayerKernel_eq_fderiv`: it is the derivative of $`\Phi(x - \cdot)` at the
  source point.
* {forward}`TauCeti.singleLayerPotential`, {forward}`TauCeti.doubleLayerPotential`: the layer
  potentials, and {forward}`TauCeti.adjointDoubleLayer`: the adjoint double-layer operator, with the
  transposed kernel.
* {forward}`TauCeti.harmonicOnNhd_singleLayerPotential`,
  {forward}`TauCeti.harmonicOnNhd_doubleLayerPotential`: the potentials are harmonic off a compact
  set carrying the measure.
* {forward}`TauCeti.integrable_laplaceFundamentalSolution_sub_mul`: under a growth bound on the
  measure the single-layer integrand is integrable at every point, including points of the carrier.
* {forward}`TauCeti.continuous_singleLayerPotential`: under the same bound the single-layer
  potential is continuous on the whole space.

## References

* R. Kress, _Linear Integral Equations_, 3rd ed., Springer, 2014: Definition 6.14 and the remark
  after it (the potentials are harmonic off the boundary), Theorem 6.15 (continuity of the
  single-layer potential), Theorem 6.19 (the jump relation of the normal derivative of the
  single-layer potential, the purpose of the adjoint double-layer operator).
* S. A. Sauter and C. Schwab, _Boundary Element Methods_, Springer, 2011, (3.4)–(3.5).
-/

public section

noncomputable section

namespace TauCeti

open InnerProductSpace MeasureTheory Metric Module Real Set
open scoped ENNReal NNReal RealInnerProductSpace

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-! ### The double-layer kernel -/

section DoubleLayerKernel

variable [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

/-- *The double-layer kernel*
$`\frac{\partial\Phi(x - y)}{\partial\nu(y)} = \langle \nu(y), G(x - y)\rangle`, with $`G` =
{name}`TauCeti.divergenceKernel` applied to {name}`MeasureTheory.volume`; explicitly
$`\langle \nu(y), x - y\rangle / (\omega \|x - y\|^m)`
({forward}`TauCeti.doubleLayerKernel_eq_inner_div`), the dipole in the direction {lean}`ν y`
evaluated at $`x - y`. In the plane and in space it is the derivative of the fundamental solution
$`\Phi(x - \cdot)` at the source point {lean}`y` in the direction {lean}`ν y`
({forward}`TauCeti.doubleLayerKernel_eq_fderiv`). For {lean}`ν` the outer normal of a surface it is
the kernel of the double-layer potential; exchanging {lean}`x` and {lean}`y` gives the kernel of its
adjoint, with the normal taken at the target point. It vanishes at coincident points. -/
def doubleLayerKernel (ν : F → F) (x y : F) : ℝ :=
  ⟪ν y, divergenceKernel volume (x - y)⟫

theorem doubleLayerKernel_def (ν : F → F) (x y : F) :
    doubleLayerKernel ν x y = ⟪ν y, divergenceKernel volume (x - y)⟫ := by
  rw [doubleLayerKernel]

/-- *The explicit double-layer kernel* $`\langle \nu(y), x - y\rangle / (\omega \|x - y\|^m)`, where
$`\omega` is the area of the unit sphere: $`2\pi` in the plane and $`4\pi` in space
({name}`TauCeti.roundSphereVolume_one`, {name}`TauCeti.roundSphereVolume_two`). -/
theorem doubleLayerKernel_eq_inner_div [Nontrivial F] (ν : F → F) (x y : F) :
    doubleLayerKernel ν x y =
      ⟪ν y, x - y⟫ / (roundSphereVolume (finrank ℝ F - 1) * ‖x - y‖ ^ finrank ℝ F) := by
  rw [doubleLayerKernel, divergenceKernel_apply, finrank_mul_volume_real_ball_eq_roundSphereVolume]
  simp [inner_smul_right, Real.rpow_neg (norm_nonneg _), div_eq_mul_inv]
  ring

/-- The double-layer kernel takes the junk value $`0` at coincident points. -/
@[simp]
theorem doubleLayerKernel_self (ν : F → F) (x : F) : doubleLayerKernel ν x x = 0 := by
  simp [doubleLayerKernel]

/-- *The double-layer kernel is the normal derivative of the fundamental solution at the source
point*: $`\partial\Phi(x - y)/\partial\nu(y)` is the derivative of $`\Phi(x - \cdot)` at {lean}`y`
in the direction {lean}`ν y`. -/
theorem doubleLayerKernel_eq_fderiv (hF : finrank ℝ F = 2 ∨ finrank ℝ F = 3) (ν : F → F)
    {x y : F} (hxy : x ≠ y) :
    doubleLayerKernel ν x y =
      fderiv ℝ (fun y' ↦ laplaceFundamentalSolution F (x - y')) y (ν y) := by
  have h : HasFDerivAt (fun y' ↦ laplaceFundamentalSolution F (x - y')) _ y :=
    (hasFDerivAt_laplaceFundamentalSolution hF (sub_ne_zero.2 hxy)).comp y
      ((hasFDerivAt_id y).const_sub x)
  rw [h.fderiv, doubleLayerKernel]
  simp [real_inner_comm (ν y)]

/-- The double-layer kernel $`\partial\Phi(x - y)/\partial\nu(y)` is the dipole in the fixed
direction {lean}`ν y`, evaluated at $`x - y`. -/
private theorem doubleLayerKernel_eq_const_sub (ν : F → F) (x y : F) :
    doubleLayerKernel ν x y = doubleLayerKernel (fun _ ↦ ν y) (x - y) 0 := by
  simp only [doubleLayerKernel, sub_zero]

/-- For a fixed direction {lean}`n`, the dipole $`z \mapsto \langle n, z\rangle / (\omega \|z\|^m)`
is harmonic off the origin.
-/
private theorem harmonicAt_doubleLayerKernel_const (n : F) {z : F} (hz : z ≠ 0) :
    HarmonicAt (fun z ↦ doubleLayerKernel (fun _ ↦ n) z 0) z := by
  have h := (harmonicAt_inner_mul_norm_rpow_neg_finrank n hz).const_smul
    (c := ((finrank ℝ F : ℝ) * volume.real (ball (0 : F) 1))⁻¹)
  convert h using 1
  ext w
  rw [Pi.smul_apply, smul_eq_mul, doubleLayerKernel, sub_zero, divergenceKernel_apply,
    inner_smul_right, inner_smul_right]
  ring

/-- *The double-layer kernel is harmonic in the target point* off the source point, in every
dimension. -/
theorem harmonicOnNhd_doubleLayerKernel (ν : F → F) (y : F) :
    HarmonicOnNhd (fun x ↦ doubleLayerKernel ν x y) {y}ᶜ := by
  intro x hx
  have h := harmonicAt_comp_sub_right_iff.2
    (harmonicAt_doubleLayerKernel_const (ν y) (sub_ne_zero.2 hx))
  convert h using 1
  ext w
  exact doubleLayerKernel_eq_const_sub ν w y

/-- *The double-layer potential*
$`D\varphi(x) = \int \frac{\partial\Phi(x - y)}{\partial\nu(y)} \varphi(y) \, d\sigma(y)` of a
density {lean}`φ` against a measure {lean}`σ`, for a vector field {lean}`ν`, typically the outer
normal of a boundary carrying the surface measure {lean}`σ` (Kress, Definition 6.14). -/
def doubleLayerPotential (σ : Measure F) (ν : F → F) (φ : F → ℝ) (x : F) : ℝ :=
  ∫ y, doubleLayerKernel ν x y * φ y ∂σ

theorem doubleLayerPotential_def (σ : Measure F) (ν : F → F) (φ : F → ℝ) (x : F) :
    doubleLayerPotential σ ν φ x = ∫ y, doubleLayerKernel ν x y * φ y ∂σ := by
  rw [doubleLayerPotential]

/-- *The adjoint double-layer operator*
$`\varphi \mapsto \int \frac{\partial\Phi(x - y)}{\partial\nu(x)} \varphi(y) \, d\sigma(y)`, the
double-layer kernel with the two points exchanged, so that the normal is taken at the target point
{lean}`x`. Its kernel is the transpose of the kernel of {name}`TauCeti.doubleLayerPotential`, of
which it is the formal adjoint. Kress's operator $`K'` has an additional factor $`2`, so this
operator is $`K' / 2`.

It is meant for the surface measure {lean}`σ` and the outer unit normal {lean}`ν` of a compact
$`C^2` boundary. In that setting Kress, Theorem 6.19, shows that the normal derivative of the
single-layer potential of a continuous density {lean}`φ` has the limits
{lean}`adjointDoubleLayer σ ν φ - φ / 2` from the outside and
{lean}`adjointDoubleLayer σ ν φ + φ / 2` from the inside. This jump relation is not proved here. -/
def adjointDoubleLayer (σ : Measure F) (ν : F → F) (φ : F → ℝ) (x : F) : ℝ :=
  ∫ y, doubleLayerKernel ν y x * φ y ∂σ

theorem adjointDoubleLayer_def (σ : Measure F) (ν : F → F) (φ : F → ℝ) (x : F) :
    adjointDoubleLayer σ ν φ x = ∫ y, doubleLayerKernel ν y x * φ y ∂σ := by
  rw [adjointDoubleLayer]

end DoubleLayerKernel

/-! ### The single-layer potential -/

/-- *The single-layer potential* $`S\varphi(x) = \int \Phi(x - y) \varphi(y) \, d\sigma(y)` of a
density {lean}`φ` against a measure {lean}`σ`, typically the surface measure of a boundary (Kress,
Definition 6.14). -/
def singleLayerPotential [MeasurableSpace F] (σ : Measure F) (φ : F → ℝ) (x : F) : ℝ :=
  ∫ y, laplaceFundamentalSolution F (x - y) * φ y ∂σ

theorem singleLayerPotential_def [MeasurableSpace F] (σ : Measure F) (φ : F → ℝ) (x : F) :
    singleLayerPotential σ φ x = ∫ y, laplaceFundamentalSolution F (x - y) * φ y ∂σ := by
  rw [singleLayerPotential]

/-! ### Harmonicity off the boundary -/

section Harmonic

variable [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] {σ : Measure F} {K : Set F}

/-- *The single-layer potential is harmonic off the boundary* in the plane and in space: for a
measure {lean}`σ` carried by a compact set {lean}`K` and an integrable density {lean}`φ`, the
potential $`S \varphi` is harmonic on the complement of {lean}`K` (Kress, the remark after
Definition 6.14). -/
theorem harmonicOnNhd_singleLayerPotential (hF : finrank ℝ F = 2 ∨ finrank ℝ F = 3)
    (hK : IsCompact K) (hσ : σ Kᶜ = 0) {φ : F → ℝ} (hφ : Integrable φ σ) :
    HarmonicOnNhd (singleLayerPotential σ φ) Kᶜ :=
  harmonicOnNhd_integral_comp_sub_mul (fun _ hz ↦ harmonicAt_laplaceFundamentalSolution hF hz)
    hK hσ hφ

/-- The double-layer kernel against a density, expanded in an orthonormal basis {lean}`b` into
dipoles in the fixed directions $`b(i)`:
$`\frac{\partial\Phi(x - y)}{\partial\nu(y)} \varphi(y) = \sum_i \frac{\partial\Phi(x - y)}{\partial b_i} \langle b(i), \varphi(y) \cdot \nu(y)\rangle`.
-/
private theorem doubleLayerKernel_mul_eq_sum {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ F)
    (ν : F → F) (φ : F → ℝ) (x y : F) :
    doubleLayerKernel ν x y * φ y =
      ∑ i, doubleLayerKernel (fun _ ↦ b i) (x - y) 0 * ⟪b i, φ y • ν y⟫ := by
  simp only [doubleLayerKernel, sub_zero, inner_smul_right]
  rw [← b.sum_inner_mul_inner (ν y) (divergenceKernel volume (x - y)), Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_comm (ν y) (b i)]
  ring

/-- *The double-layer potential is harmonic off the boundary*: for a measure {lean}`σ` carried by a
compact set {lean}`K`, a density {lean}`φ` and a vector field {lean}`ν` with $`\varphi \cdot \nu`
integrable, the potential $`D \varphi` is harmonic on the complement of {lean}`K` (Kress, the remark
after Definition 6.14). This holds in every dimension. -/
theorem harmonicOnNhd_doubleLayerPotential (hK : IsCompact K) (hσ : σ Kᶜ = 0) {φ : F → ℝ}
    {ν : F → F} (hφν : Integrable (fun y ↦ φ y • ν y) σ) :
    HarmonicOnNhd (doubleLayerPotential σ ν φ) Kᶜ := by
  let b := stdOrthonormalBasis ℝ F
  -- The dipoles in the fixed directions `b i` are harmonic off the origin.
  have hk : ∀ i, ∀ z ≠ 0, HarmonicAt (fun z ↦ doubleLayerKernel (fun _ ↦ b i) z 0) z :=
    fun i _ hz ↦ harmonicAt_doubleLayerKernel_const (b i) hz
  -- The weights `⟪b i, φ y • ν y⟫` are integrable.
  have hg : ∀ i, Integrable (fun y ↦ ⟪b i, φ y • ν y⟫) σ := fun i ↦
    (innerSL ℝ (b i)).integrable_comp hφν
  -- Off `K` the potential is a finite sum of potentials of these dipoles.
  have hD : EqOn (doubleLayerPotential σ ν φ)
      (fun x ↦ ∑ i, ∫ y, doubleLayerKernel (fun _ ↦ b i) (x - y) 0 * ⟪b i, φ y • ν y⟫ ∂σ) Kᶜ :=
    fun x hx ↦ by
      rw [doubleLayerPotential]
      simp only [doubleLayerKernel_mul_eq_sum b]
      exact integral_finsetSum _ fun i _ ↦
        (hg i).integrable_comp_sub_mul_of_continuousAt (fun z hz ↦ (hk i z hz).1.continuousAt) hK
          hσ hx
  have hsum : HarmonicOnNhd
      (fun x ↦ ∑ i, ∫ y, doubleLayerKernel (fun _ ↦ b i) (x - y) 0 * ⟪b i, φ y • ν y⟫ ∂σ) Kᶜ :=
    HarmonicOnNhd.sum fun i _ ↦ harmonicOnNhd_integral_comp_sub_mul (hk i) hK hσ (hg i)
  intro x hx
  exact (harmonicAt_congr_nhds (hD.eventuallyEq_of_mem
    (hK.isClosed.isOpen_compl.mem_nhds hx))).2 (hsum x hx)

end Harmonic

/-! ### Continuity of the single-layer potential -/

section Continuity

open Filter
open scoped Topology

variable (F) in
/-- The radial profile of the fundamental solution, $`\Phi(z)` = {name}`laplaceProfile` applied to
$`F` and $`\|z\|`. -/
private def laplaceProfile (r : ℝ) : ℝ :=
  if finrank ℝ F = 2 then -(2 * π)⁻¹ * Real.log r else (4 * π * r)⁻¹

private theorem laplaceFundamentalSolution_eq_laplaceProfile (z : F) :
    laplaceFundamentalSolution F z = laplaceProfile F ‖z‖ := by
  rw [laplaceFundamentalSolution_def, laplaceProfile]

private theorem continuousOn_laplaceProfile : ContinuousOn (laplaceProfile F) (Ioi 0) := by
  unfold laplaceProfile
  split_ifs
  · exact continuousOn_const.mul (Real.continuousOn_log.mono fun r (hr : 0 < r) ↦ hr.ne')
  · exact (continuousOn_const.mul continuousOn_id).inv₀ fun r (hr : 0 < r) ↦
      mul_ne_zero (by positivity) hr.ne'

/-- Near the pole the profile of the fundamental solution is at most a multiple of $`r^{-s}`
for every $`s > m - 2`. -/
private theorem exists_abs_laplaceProfile_le (hF : finrank ℝ F = 2 ∨ finrank ℝ F = 3) {s : ℝ}
    (hs : (finrank ℝ F : ℝ) - 2 < s) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ r, 0 < r → r ≤ 1 → |laplaceProfile F r| ≤ A * r ^ (-s) := by
  obtain ⟨A, hA, hΦ⟩ := exists_abs_laplaceFundamentalSolution_le hF hs
  have : Nontrivial F := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  refine ⟨A, hA, fun r hr hr1 ↦ ?_⟩
  obtain ⟨z, rfl⟩ := exists_norm_eq F hr.le
  rw [← laplaceFundamentalSolution_eq_laplaceProfile]
  exact hΦ z hr1

/-- The fundamental solution truncated at radius {lean}`δ`,
$`\Phi_{\delta} z = \psi (\max \|z\| \delta)` for the radial profile $`\psi`: for $`\delta > 0` it
is continuous and it agrees with $`\Phi` off the ball of radius {lean}`δ`. -/
private def truncatedLaplace (δ : ℝ) (z : F) : ℝ := laplaceProfile F (max ‖z‖ δ)

private theorem continuous_truncatedLaplace {δ : ℝ} (hδ : 0 < δ) :
    Continuous (truncatedLaplace (F := F) δ) :=
  continuousOn_laplaceProfile.comp_continuous (by fun_prop) fun _ ↦ lt_max_of_lt_right hδ

variable [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] {σ : Measure F} {K : Set F}

omit [FiniteDimensional ℝ F] in
/-- *The truncation error is uniformly small.* If the balls of radius at most {lean}`ρ` have mass at
most $`C r^{\alpha}` and the profile is at most $`A r^{-s}` near the pole, $`0 \le s < \alpha`, then
for every $`0 < \delta \le \min \rho 1` the kernels $`\Phi` and $`\Phi_{\delta}` differ by at most
$`C A (c + 1) \delta^{\alpha - s}` in $`L^1(\sigma)` with pole at any point, where
$`c = 2^s / (1 - 2^{s - \alpha})`. -/
private theorem lintegral_enorm_sub_truncatedLaplace_le {C : ℝ≥0∞} {A s α ρ δ : ℝ}
    (hA : 0 ≤ A) (hprof : ∀ r, 0 < r → r ≤ 1 → |laplaceProfile F r| ≤ A * r ^ (-s))
    (hs : 0 ≤ s) (hsα : s < α)
    (hball : ∀ x : F, ∀ r, 0 < r → r ≤ ρ → σ (closedBall x r) ≤ C * ENNReal.ofReal (r ^ α))
    (hδ : 0 < δ) (hδρ : δ ≤ ρ) (hδ1 : δ ≤ 1) (x : F) :
    ∫⁻ y, ‖laplaceFundamentalSolution F (x - y) - truncatedLaplace δ (x - y)‖ₑ ∂σ ≤
      C * ENNReal.ofReal (A * (2 ^ s / (1 - 2 ^ (s - α)) + 1) * δ ^ (α - s)) := by
  have hdist (y : F) : dist y x = ‖x - y‖ := by rw [dist_comm, dist_eq_norm]
  -- Off `B(x, δ)` the two kernels agree; on it they are at most `A ‖x - y‖^(-s)` and `A δ^(-s)`.
  have hpt (y : F) : ‖laplaceFundamentalSolution F (x - y) - truncatedLaplace δ (x - y)‖ₑ ≤
      (ball x δ).indicator (fun y ↦ ENNReal.ofReal A * ENNReal.ofReal (dist y x ^ (-s)) +
        ENNReal.ofReal (A * δ ^ (-s))) y := by
    by_cases hy : y ∈ ball x δ
    · rw [mem_ball, hdist] at hy
      rw [indicator_of_mem (by rwa [mem_ball, hdist]), ← ENNReal.ofReal_mul hA,
        ← ENNReal.ofReal_add (by positivity) (by positivity), Real.eNorm_eq_ofReal_abs]
      refine ENNReal.ofReal_le_ofReal ((abs_sub _ _).trans (add_le_add ?_ ?_))
      · rcases eq_or_ne x y with rfl | hxy
        · simp only [sub_self, laplaceFundamentalSolution_zero, abs_zero, dist_self]
          positivity
        · rw [laplaceFundamentalSolution_eq_laplaceProfile, hdist]
          exact hprof _ (norm_pos_iff.2 (sub_ne_zero.2 hxy)) (by linarith)
      · rw [truncatedLaplace, max_eq_right hy.le]
        exact hprof δ hδ hδ1
    · rw [mem_ball, hdist, not_lt] at hy
      rw [indicator_of_notMem (by rwa [mem_ball, hdist, not_lt]), truncatedLaplace,
        max_eq_left hy, ← laplaceFundamentalSolution_eq_laplaceProfile, sub_self, eNorm_zero]
  have hc : 0 ≤ (2 : ℝ) ^ s / (1 - (2 : ℝ) ^ (s - α)) := div_nonneg (by positivity)
    (sub_nonneg.2 (Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith)))
  have hpow : δ ^ (-s) * δ ^ α = δ ^ (α - s) := by
    rw [← Real.rpow_add hδ]
    ring_nf
  have hsum : A * (2 ^ s / (1 - 2 ^ (s - α)) * δ ^ (α - s)) + A * δ ^ (-s) * δ ^ α =
      A * (2 ^ s / (1 - 2 ^ (s - α)) + 1) * δ ^ (α - s) := by
    rw [← hpow]
    ring
  calc _ ≤ ∫⁻ y, (ball x δ).indicator (fun y ↦ ENNReal.ofReal A *
          ENNReal.ofReal (dist y x ^ (-s)) + ENNReal.ofReal (A * δ ^ (-s))) y ∂σ :=
        lintegral_mono hpt
    _ = ENNReal.ofReal A * ∫⁻ y in ball x δ, ENNReal.ofReal (dist y x ^ (-s)) ∂σ +
          ENNReal.ofReal (A * δ ^ (-s)) * σ (ball x δ) := by
        rw [lintegral_indicator measurableSet_ball, lintegral_add_right _ measurable_const,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, setLIntegral_const]
    _ ≤ ENNReal.ofReal A * (C * ENNReal.ofReal (2 ^ s / (1 - 2 ^ (s - α)) * δ ^ (α - s))) +
          ENNReal.ofReal (A * δ ^ (-s)) * (C * ENNReal.ofReal (δ ^ α)) := by
        gcongr
        · simpa using setLIntegral_ball_ofReal_dist_rpow_neg_mul_le (μ := σ) (g := 1)
            (fun r hr hrδ ↦ by simpa using hball x r hr (hrδ.trans hδρ)) hs hsα hδ
        · exact (measure_mono ball_subset_closedBall).trans (hball x δ hδ hδρ)
    _ = C * (ENNReal.ofReal A * ENNReal.ofReal (2 ^ s / (1 - 2 ^ (s - α)) * δ ^ (α - s)) +
          ENNReal.ofReal (A * δ ^ (-s)) * ENNReal.ofReal (δ ^ α)) := by ring
    _ = _ := by
        rw [← ENNReal.ofReal_mul hA, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (mul_nonneg hA (mul_nonneg hc (by positivity))) (by positivity),
          hsum]

omit [FiniteDimensional ℝ F] in
/-- *The truncated kernels approximate the fundamental solution uniformly* against a bounded density
and a measure with a growth bound of order $`\alpha > m - 2` on its balls centred in a compact
carrier: for every $`\varepsilon > 0` and all small $`\delta > 0`, the $`L^1(\sigma)` truncation
error is below {lean}`ε` with pole at every point. -/
private theorem eventually_lintegral_enorm_sub_truncatedLaplace_mul_lt
    (hF : finrank ℝ F = 2 ∨ finrank ℝ F = 3) (hσ : σ Kᶜ = 0) {C : ℝ≥0} {α R : ℝ}
    (hα : (finrank ℝ F : ℝ) - 2 < α) (hR : 0 < R)
    (hball : ∀ x ∈ K, ∀ r, 0 < r → r ≤ R → σ (closedBall x r) ≤ C * ENNReal.ofReal (r ^ α))
    {φ : F → ℝ} (hφ : MemLp φ ∞ σ) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ x, ∫⁻ y, ‖(laplaceFundamentalSolution F (x - y) -
      truncatedLaplace δ (x - y)) * φ y‖ₑ ∂σ < ε := by
  -- Compare the kernel with `‖z‖^(-s)` for an exponent `m - 2 < s < α`.
  set s := ((finrank ℝ F : ℝ) - 2 + α) / 2 with hs
  have hm : (2 : ℝ) ≤ finrank ℝ F := by rcases hF with h | h <;> rw [h] <;> norm_num
  have hms : (finrank ℝ F : ℝ) - 2 < s := by rw [hs]; linarith
  have hsα : s < α := by rw [hs]; linarith
  obtain ⟨A, hA, hprof⟩ := exists_abs_laplaceProfile_le hF hms
  set c : ℝ := 2 ^ s / (1 - 2 ^ (s - α))
  have hM : eLpNormEssSup φ σ ≠ ⊤ :=
    eLpNorm_exponent_top hφ.aestronglyMeasurable ▸ hφ.eLpNorm_ne_top
  set M := eLpNormEssSup φ σ
  -- The error bound `2ᵅ C A (c + 1) δ^(α - s) M` tends to `0` with `δ`.
  have hlim : Tendsto (fun δ : ℝ ↦ ENNReal.ofReal (2 ^ α) * C *
      ENNReal.ofReal (A * (c + 1) * δ ^ (α - s)) * M) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun δ : ℝ ↦ A * (c + 1) * δ ^ (α - s)) (𝓝[>] 0) (𝓝 0) := by
      have h := ((Real.continuousAt_rpow_const 0 (α - s) (Or.inr (by linarith))).tendsto).const_mul
        (A * (c + 1))
      rw [Real.zero_rpow (by linarith), mul_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    simpa using ENNReal.Tendsto.mul_const (ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal h0)
      (Or.inr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.coe_ne_top))) (Or.inr hM)
  filter_upwards [(tendsto_order.1 hlim).2 ε hε,
    Ioc_mem_nhdsGT (lt_min (half_pos hR) one_pos)] with δ hδε hδ x
  calc ∫⁻ y, ‖(laplaceFundamentalSolution F (x - y) - truncatedLaplace δ (x - y)) * φ y‖ₑ ∂σ
      ≤ ∫⁻ y, ‖laplaceFundamentalSolution F (x - y) - truncatedLaplace δ (x - y)‖ₑ * M ∂σ :=
        lintegral_mono_ae (ae_le_eLpNormEssSup.mono fun y hy ↦ by rw [eNorm_mul]; gcongr)
    _ = (∫⁻ y, ‖laplaceFundamentalSolution F (x - y) - truncatedLaplace δ (x - y)‖ₑ ∂σ) * M :=
        lintegral_mul_const' _ _ hM
    _ ≤ ENNReal.ofReal (2 ^ α) * C * ENNReal.ofReal (A * (c + 1) * δ ^ (α - s)) * M := by
        gcongr
        exact lintegral_enorm_sub_truncatedLaplace_le hA hprof (by linarith) hsα
          (fun x r hr hrR ↦ measure_closedBall_le_of_forall_mem hσ hball x hr hrR) hδ.1
          (hδ.2.trans (min_le_left _ _)) (hδ.2.trans (min_le_right _ _)) x
    _ < ε := hδε

omit [FiniteDimensional ℝ F] in
/-- The truncated kernel against a bounded density is integrable with pole at every point. -/
private theorem integrable_truncatedLaplace_mul (hK : IsCompact K) (hσ : σ Kᶜ = 0)
    [IsFiniteMeasure σ] {φ : F → ℝ} (hφ : MemLp φ ∞ σ) {δ : ℝ} (hδ : 0 < δ) (x : F) :
    Integrable (fun y ↦ truncatedLaplace δ (x - y) * φ y) σ := by
  have hcont : Continuous fun y ↦ truncatedLaplace δ (x - y) :=
    (continuous_truncatedLaplace hδ).comp (by fun_prop)
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hcont.continuousOn
  exact (hφ.integrable le_top).bdd_mul hcont.aestronglyMeasurable
    ((measure_eq_zero_iff_ae_notMem.1 hσ).mono fun y hy ↦ hB y (by simpa using hy))

/-- The potential of the truncated kernel against a bounded density is continuous. -/
private theorem continuous_integral_truncatedLaplace_mul (hK : IsCompact K) (hσ : σ Kᶜ = 0)
    [IsFiniteMeasure σ] {φ : F → ℝ} (hφ : MemLp φ ∞ σ) {δ : ℝ} (hδ : 0 < δ) :
    Continuous fun x ↦ ∫ y, truncatedLaplace δ (x - y) * φ y ∂σ := by
  have hcont := continuous_truncatedLaplace (F := F) hδ
  refine continuous_iff_continuousAt.2 fun x₀ ↦ ?_
  -- Near `x₀`, the integrand is bounded by the bound of `Φ_δ` on `B(x₀, 1) × K` times `‖φ‖_∞`.
  obtain ⟨B, hB⟩ := ((isCompact_closedBall x₀ 1).prod hK).exists_bound_of_continuousOn
    (hcont.comp (continuous_fst.sub continuous_snd)).continuousOn
  refine continuousAt_of_dominated (bound := fun _ ↦ B * lpNorm φ ∞ σ)
    (.of_forall fun x ↦
      (hcont.comp (by fun_prop)).aestronglyMeasurable.mul hφ.aestronglyMeasurable) ?_
    (integrable_const _)
    (.of_forall fun y ↦ ((hcont.comp (by fun_prop)).mul continuous_const).continuousAt)
  filter_upwards [closedBall_mem_nhds x₀ one_pos] with x hx
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hσ, ae_le_lpNorm_exponent_top hφ]
    with y hyK hy
  have hxy := hB (x, y) ⟨hx, by simpa using hyK⟩
  rw [norm_mul]
  exact mul_le_mul hxy hy (norm_nonneg _) ((norm_nonneg _).trans hxy)

/-- *The single-layer integrand is integrable at every point*, on the boundary as well as off it:
for a bounded density {lean}`φ` and a measure {lean}`σ` carried by a compact set {lean}`K` whose
balls centred in {lean}`K` of radius $`0 < r \le R` have mass at most $`C r^{\alpha}`, with
$`\alpha > m - 2`, the function $`y \mapsto \Phi(x - y) \varphi y` is {lean}`σ`-integrable for every
{lean}`x`, in the plane and in space. The surface measure of a $`C^2` boundary satisfies the growth
bound with $`\alpha = m - 1` (Kress, Theorem 6.15). -/
theorem integrable_laplaceFundamentalSolution_sub_mul (hF : finrank ℝ F = 2 ∨ finrank ℝ F = 3)
    (hK : IsCompact K) (hσ : σ Kᶜ = 0) {C : ℝ≥0} {α R : ℝ} (hα : (finrank ℝ F : ℝ) - 2 < α)
    (hR : 0 < R)
    (hball : ∀ x ∈ K, ∀ r, 0 < r → r ≤ R → σ (closedBall x r) ≤ C * ENNReal.ofReal (r ^ α))
    {φ : F → ℝ} (hφ : MemLp φ ∞ σ) (x : F) :
    Integrable (fun y ↦ laplaceFundamentalSolution F (x - y) * φ y) σ := by
  have := hK.isFiniteMeasure_of_measure_closedBall_le hσ ENNReal.coe_ne_top hR hball
  obtain ⟨δ, hδ, hδ0⟩ := ((eventually_lintegral_enorm_sub_truncatedLaplace_mul_lt hF hσ hα hR
    hball hφ one_pos).and self_mem_nhdsWithin).exists
  have hdiff : Integrable (fun y ↦ (laplaceFundamentalSolution F (x - y) -
      truncatedLaplace δ (x - y)) * φ y) σ :=
    ⟨((measurable_laplaceFundamentalSolution.comp (measurable_const.sub measurable_id)).sub
      ((continuous_truncatedLaplace hδ0).comp (by fun_prop)).measurable).aestronglyMeasurable.mul
      hφ.aestronglyMeasurable, (hδ x).trans ENNReal.one_lt_top⟩
  refine (hdiff.add (integrable_truncatedLaplace_mul hK hσ hφ hδ0 x)).congr (.of_forall fun y ↦ ?_)
  simp only [Pi.add_apply]
  ring

/-- *The single-layer potential is continuous on the whole space*, across its carrier as well as off
it, in the plane and in space: for a bounded density {lean}`φ` and a measure {lean}`σ` carried by a
compact set {lean}`K` whose balls centred in {lean}`K` of radius $`0 < r \le R` have mass at most
$`C r^{\alpha}`, with $`\alpha > m - 2`, the potential $`S \varphi` is continuous. The surface
measure of a $`C^2` boundary satisfies the growth bound with $`\alpha = m - 1`, and this is Kress,
Theorem 6.15.
-/
theorem continuous_singleLayerPotential (hF : finrank ℝ F = 2 ∨ finrank ℝ F = 3)
    (hK : IsCompact K) (hσ : σ Kᶜ = 0) {C : ℝ≥0} {α R : ℝ} (hα : (finrank ℝ F : ℝ) - 2 < α)
    (hR : 0 < R)
    (hball : ∀ x ∈ K, ∀ r, 0 < r → r ≤ R → σ (closedBall x r) ≤ C * ENNReal.ofReal (r ^ α))
    {φ : F → ℝ} (hφ : MemLp φ ∞ σ) :
    Continuous (singleLayerPotential σ φ) := by
  have := hK.isFiniteMeasure_of_measure_closedBall_le hσ ENNReal.coe_ne_top hR hball
  -- `S φ` is the uniform limit of the continuous potentials of the truncated kernels.
  refine TendstoUniformly.continuous (p := 𝓝[>] (0 : ℝ))
    (F := fun δ x ↦ ∫ y, truncatedLaplace δ (x - y) * φ y ∂σ) ?_
    (Eventually.frequently (eventually_mem_nhdsWithin.mono fun δ hδ ↦
      continuous_integral_truncatedLaplace_mul hK hσ hφ hδ))
  refine EMetric.tendstoUniformly_iff.2 fun ε hε ↦ ?_
  filter_upwards [eventually_lintegral_enorm_sub_truncatedLaplace_mul_lt hF hσ hα hR hball hφ hε,
    self_mem_nhdsWithin] with δ hδ (hδ0 : 0 < δ) x
  rw [eDist_eq_eNorm_sub, singleLayerPotential, ← integral_sub
    (integrable_laplaceFundamentalSolution_sub_mul hF hK hσ hα hR hball hφ x)
    (integrable_truncatedLaplace_mul hK hσ hφ hδ0 x)]
  simp_rw [← sub_mul]
  exact (eNorm_integral_le_lintegral_eNorm _).trans_lt (hδ x)

end Continuity

end TauCeti
