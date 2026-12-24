/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.HomologyPeriod
public import TauCeti.Geometry.Symplectic.JHolomorphic.Energy.Disc
public import TauCeti.Geometry.Symplectic.JHolomorphic.Energy.Integral
public import TauCeti.Geometry.Symplectic.Lagrangian.Exact
import TauCeti.Analysis.Calculus.FDeriv.Integrable.Basic
import TauCeti.Geometry.Symplectic.Area.PuncturedDisc
import TauCeti.Geometry.Symplectic.CompatibleMetric
import TauCeti.Geometry.Symplectic.Duality
import TauCeti.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import scripts.DocRoles

set_option doc.verso true

/-!
# The energy of a disc with a forcing term

Let $`\omega` be a linear symplectic form on a finite-dimensional real vector space $`V`, invariant
under a linear complex structure $`J`, with the associated form $`|v|^2 = \omega(v, J v)`, and let
$`u` be a map which is $`C^2` on the open disc $`D = \{\|z - z_0\| < b\}` of
$`\mathbb{C} = \{s + i t\}` and $`C^1` up to its boundary circle. Its Cauchy–Riemann defect is
$`\partial_s u + J \partial_t u`: the map is $`J`-holomorphic when the defect vanishes, and it
solves the forced equation $`\partial_s u + J \partial_t u = G` with forcing term $`G`, for instance
the inhomogeneous Cauchy–Riemann equation $`\partial_s u + i \partial_t u = \nabla_w H(z, u)` on
$`\mathbb{C}^n` for a Hamiltonian $`H`.

Completing the square gives
$`|\partial_s u|^2 + |\partial_t u|^2 = 2 \omega(\partial_s u, \partial_t u) + |\partial_s u + J \partial_t u|^2`
pointwise ({name}`TauCeti.SymplecticForm.Invariant.associatedBilinForm_add_apply_self`), and Stokes'
formula turns the symplectic area of $`u` into the boundary period of the radial primitive
$`\lambda` of $`\omega`, $`d\lambda = \omega`. So the energy of the disc is

$`E(u) = \frac{1}{2} \int_D |du|^2 = \oint_{\partial D} u^* \lambda + \frac{1}{2} \int_D |\partial_s u + J \partial_t u|^2`

({forward}`TauCeti.SymplecticForm.integral_associatedBilinForm_fderiv_ball_eq`). The symplectic area
is signed here: it can be negative for a solution of a forced equation. For a compatible pair the
energy {name}`TauCeti.SymplecticForm.stdComplexLineEnergy`, the integral of the nonnegative energy
density, is this real integral ({forward}`TauCeti.SymplecticForm.stdComplexLineEnergy_ball_eq`). A
forcing term with $`|G|^2 \le C` on the disc therefore bounds the energy by the boundary period plus
$`\pi b^2 C / 2` ({forward}`TauCeti.SymplecticForm.stdComplexLineEnergy_ball_le`).

The boundary period vanishes when the boundary of the disc lies on an isotropic submanifold and
bounds there in homology. Let $`i : N \to V` be a smooth map with isotropic tangent images, such as
a Lagrangian embedding, and let the boundary loop of $`u` lift along $`i` to a $`C^1` curve $`c` in
$`N` tracing a loop whose class in $`H_1(N; \mathbb{Z})`, or only in real homology
$`H_1(N; \mathbb{R})`, vanishes, for instance a null-homotopic loop. Then $`i^* \lambda` is closed,
its periods factor through these homology groups, and so the boundary period of $`u` is zero
({forward}`TauCeti.SymplecticForm.pathIntegral_radialPrimitive_circleMap_eq_zero_of_loopClass_eq_zero`).
For such a disc the energy is bounded by the forcing alone, $`E(u) \le \pi b^2 C / 2`
({forward}`TauCeti.SymplecticForm.stdComplexLineEnergy_ball_le_of_loopClass_eq_zero`), and a
holomorphic disc with such boundary, for a target structure tamed by $`\omega`, is constant
({forward}`TauCeti.SymplecticForm.exists_eqOn_const_of_loopClass_eq_zero`).

These are the energy estimates of Gromov's proof that a compact Lagrangian submanifold of
$`\mathbb{C}^n` bounds a nonconstant holomorphic disc: the solutions of a forced equation whose
boundary loops bound on the Lagrangian have energy bounded by the forcing, and at zero forcing they
are constant.

## Main results

In the namespace {name}`TauCeti.SymplecticForm`:

* {forward (full := TauCeti.SymplecticForm.integral_associatedBilinForm_fderiv_ball_eq)}`integral_associatedBilinForm_fderiv_ball_eq`:
  the energy identity
  $`\frac{1}{2} \int_D |du|^2 = \oint_{\partial D} u^* \lambda + \frac{1}{2} \int_D |\partial_s u + J \partial_t u|^2`.
* {forward (full := TauCeti.SymplecticForm.stdComplexLineEnergy_ball_eq)}`stdComplexLineEnergy_ball_eq`:
  the same identity for the energy {name}`TauCeti.SymplecticForm.stdComplexLineEnergy`.
* {forward (full := TauCeti.SymplecticForm.stdComplexLineEnergy_ball_le)}`stdComplexLineEnergy_ball_le`:
  the energy bound for a bounded Cauchy–Riemann defect.
* {forward (full := TauCeti.SymplecticForm.pathIntegral_radialPrimitive_circleMap_eq_zero_of_loopClass_eq_zero)}`pathIntegral_radialPrimitive_circleMap_eq_zero_of_loopClass_eq_zero`:
  the boundary period of a disc vanishes when its boundary lifts to a loop on an isotropic
  submanifold bounding in $`H_1`.
* {forward (full := TauCeti.SymplecticForm.stdComplexLineEnergy_ball_le_of_loopClass_eq_zero)}`stdComplexLineEnergy_ball_le_of_loopClass_eq_zero`:
  such a disc has energy at most $`\pi b^2 C / 2`.
* {forward (full := TauCeti.SymplecticForm.exists_eqOn_const_of_loopClass_eq_zero)}`exists_eqOn_const_of_loopClass_eq_zero`:
  such a holomorphic disc is constant.

## References

* M. Gromov, _Pseudo holomorphic curves in symplectic manifolds_, Invent. Math. *82* (1985),
  307–347 (compact Lagrangian submanifolds of $`\mathbb{C}^n` bound holomorphic discs).
* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, 2nd ed., AMS
  Colloquium Publications *52*, 2012, §2.2 (the energy identity).
-/

public section

open Complex MeasureTheory Metric Set
open scoped Real Manifold

namespace TauCeti

namespace SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {J : AlmostComplexStructure V} {u : ℂ → V} {z₀ : ℂ} {b : ℝ}

/-- The squared length $`\omega(L du, J L du)` of a continuous function {lean}`L` of the derivative
of a map which is $`C^1` on a closed disc is integrable on the open disc. -/
private theorem integrableOn_associatedBilinForm_comp_fderiv_ball {L : (ℂ →L[ℝ] V) → V}
    (hL : Continuous L) (hu₁ : ContDiffOn ℝ 1 u (closedBall z₀ b)) :
    IntegrableOn (fun z ↦ ω.associatedBilinForm J (L (fderiv ℝ u z)) (L (fderiv ℝ u z)))
      (ball z₀ b) := by
  refine integrableOn_ball_comp_fderiv_of_contDiffOn (F := fun A ↦ ω.associatedBilinForm J (L A)
    (L A)) ?_ hu₁
  simpa [associatedBilinForm_apply] using
    ω.continuous_apply_comp hL (J.toLinearMap.continuous_of_finiteDimensional.comp hL)

/-- *The energy identity for a disc with a forcing term.* For a {lean}`J`-invariant {lean}`ω` and a
map {lean}`u` which is $`C^2` on the open disc $`D = \{\|z - z_0\| < b\}` and $`C^1` up to its
boundary circle,
$`\frac{1}{2} \int_D (|\partial_s u|^2 + |\partial_t u|^2) = \oint_{\partial D} u^* \lambda + \frac{1}{2} \int_D |\partial_s u + J \partial_t u|^2`,
where $`|v|^2 = \omega(v, J v)` and $`\lambda` is the radial primitive of {lean}`ω`. -/
theorem integral_associatedBilinForm_fderiv_ball_eq (hinv : ω.Invariant J) (hb : 0 ≤ b)
    (hu : ∀ z ∈ ball z₀ b, ContDiffAt ℝ 2 u z) (hu₁ : ContDiffOn ℝ 1 u (closedBall z₀ b)) :
    (∫ z in ball z₀ b, (ω.associatedBilinForm J (fderiv ℝ u z 1) (fderiv ℝ u z 1) +
        ω.associatedBilinForm J (fderiv ℝ u z I) (fderiv ℝ u z I))) / 2 =
      pathIntegral ω.radialPrimitive.val (fun θ ↦ u (circleMap z₀ b θ)) (-π) π +
        (∫ z in ball z₀ b, ω.associatedBilinForm J (fderiv ℝ u z 1 + J (fderiv ℝ u z I))
          (fderiv ℝ u z 1 + J (fderiv ℝ u z I))) / 2 := by
  have hdefect := integrableOn_associatedBilinForm_comp_fderiv_ball (ω := ω) (J := J)
    (L := fun A ↦ A 1 + J (A I)) (by fun_prop) hu₁
  have harea := ω.integrableOn_fderiv_apply_ball_of_contDiffOn z₀ hu₁
  have hsq (a c : V) : ω.associatedBilinForm J a a + ω.associatedBilinForm J c c =
      2 * ω a c + ω.associatedBilinForm J (a + J c) (a + J c) := by
    rw [hinv.associatedBilinForm_add_apply_self]
    ring
  simp_rw [hsq]
  rw [← ω.integral_fderiv_apply_ball_eq_pathIntegral_radialPrimitive z₀ hb hu hu₁,
    integral_add (harea.const_mul 2) hdefect, integral_const_mul]
  ring

/-- *The energy of a disc with a forcing term.* For a compatible pair $`(\omega, J)` and a map
{lean}`u` which is $`C^2` on the open disc $`D = \{\|z - z_0\| < b\}` and $`C^1` up to its boundary
circle, the energy of {lean}`u` on $`D`, read in the real coordinates
$`\mathbb{R} \times \mathbb{R}` of $`\mathbb{C}`, is
$`\oint_{\partial D} u^* \lambda + \frac{1}{2} \int_D |\partial_s u + J \partial_t u|^2`. Since the
energy density is nonnegative and integrable, the energy is finite and equal to the real integral of
{name}`TauCeti.SymplecticForm.integral_associatedBilinForm_fderiv_ball_eq`. -/
theorem stdComplexLineEnergy_ball_eq (hcompat : ω.Compatible J) (hb : 0 ≤ b)
    (hu : ∀ z ∈ ball z₀ b, ContDiffAt ℝ 2 u z) (hu₁ : ContDiffOn ℝ 1 u (closedBall z₀ b)) :
    ω.stdComplexLineEnergy J
        (fun z ↦ ((fderiv ℝ u z).comp (equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ) :
          (ℝ × ℝ) →ₗ[ℝ] V))
        (volume.restrict (ball z₀ b)) =
      ENNReal.ofReal (pathIntegral ω.radialPrimitive.val (fun θ ↦ u (circleMap z₀ b θ)) (-π) π +
        (∫ z in ball z₀ b, ω.associatedBilinForm J (fderiv ℝ u z 1 + J (fderiv ℝ u z I))
          (fderiv ℝ u z 1 + J (fderiv ℝ u z I))) / 2) := by
  have hs := integrableOn_associatedBilinForm_comp_fderiv_ball (ω := ω) (J := J)
    (L := fun A ↦ A 1) (by fun_prop) hu₁
  have ht := integrableOn_associatedBilinForm_comp_fderiv_ball (ω := ω) (J := J)
    (L := fun A ↦ A I) (by fun_prop) hu₁
  have hint : IntegrableOn (fun z ↦ (ω.associatedBilinForm J (fderiv ℝ u z 1) (fderiv ℝ u z 1) +
      ω.associatedBilinForm J (fderiv ℝ u z I) (fderiv ℝ u z I)) / 2) (ball z₀ b) :=
    (hs.add ht).div_const 2
  rw [← integral_associatedBilinForm_fderiv_ball_eq hcompat.invariant hb hu hu₁,
    ← integral_div, ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun z ↦ div_nonneg (add_nonneg
        (hcompat.associatedBilinForm_self_nonneg _) (hcompat.associatedBilinForm_self_nonneg _))
        zero_le_two),
    stdComplexLineEnergy_def]
  simp [stdComplexLineEnergyDensity_def]

/-- *Bounded forcing bounds the energy.* For a compatible pair $`(\omega, J)` and a map {lean}`u`
which is $`C^2` on the open disc $`D = \{\|z - z_0\| < b\}` and $`C^1` up to its boundary circle, if
the Cauchy–Riemann defect satisfies $`|\partial_s u + J \partial_t u|^2 \le C` on $`D`, then the
energy of {lean}`u` on $`D` is at most $`\oint_{\partial D} u^* \lambda + \pi b^2 C / 2`. -/
theorem stdComplexLineEnergy_ball_le (hcompat : ω.Compatible J)
    (hu : ∀ z ∈ ball z₀ b, ContDiffAt ℝ 2 u z) (hu₁ : ContDiffOn ℝ 1 u (closedBall z₀ b))
    {C : ℝ} (hC : ∀ z ∈ ball z₀ b, ω.associatedBilinForm J (fderiv ℝ u z 1 + J (fderiv ℝ u z I))
      (fderiv ℝ u z 1 + J (fderiv ℝ u z I)) ≤ C) :
    ω.stdComplexLineEnergy J
        (fun z ↦ ((fderiv ℝ u z).comp (equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ) :
          (ℝ × ℝ) →ₗ[ℝ] V))
        (volume.restrict (ball z₀ b)) ≤
      ENNReal.ofReal (pathIntegral ω.radialPrimitive.val (fun θ ↦ u (circleMap z₀ b θ)) (-π) π +
        π * b ^ 2 * C / 2) := by
  rcases lt_or_ge b 0 with hb | hb
  · -- A disc of negative radius is empty, so the energy vanishes.
    simp [ball_eq_empty.mpr hb.le]
  rw [stdComplexLineEnergy_ball_eq hcompat hb hu hu₁]
  refine ENNReal.ofReal_le_ofReal ((add_le_add_iff_left _).2
    (div_le_div_of_nonneg_right ?_ zero_le_two))
  have hdefect := integrableOn_associatedBilinForm_comp_fderiv_ball (ω := ω) (J := J)
    (L := fun A ↦ A 1 + J (A I)) (by fun_prop) hu₁
  refine (setIntegral_mono_on hdefect (integrableOn_const measure_ball_lt_top.ne)
    measurableSet_ball hC).trans_eq ?_
  -- The disc has area `π b²`.
  rw [setIntegral_const, Complex.volume_real_ball z₀ hb, smul_eq_mul]

section IsotropicBoundary

/- The scoped `ContDiff` notation makes `ω` a notation, so the symplectic form is called `σ` in
this section. -/
open scoped ContDiff
open TauCeti.HurewiczOne

variable {σ : SymplecticForm V} {E' H' : Type*} {N : Type} [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  [TopologicalSpace N] [ChartedSpace H' N] [T2Space N] [IsManifold I' ∞ N] {i : N → V} {c : ℝ → N}
  {R : Type} [Ring R] [Module R ℝ]

/-- *Boundaries bounding on an isotropic submanifold have zero period.* Let $`i : N \to V` be a
smooth map with isotropic tangent images, and let the boundary loop of a disc {lean}`u` lift along
{lean}`i` to a $`C^1` curve {lean}`c` in {lean}`N`, $`u(z_0 + b e^{i\theta}) = i(c(\theta))` for
$`\theta \in [-\pi, \pi]`, which traces a loop {lean}`γ` whose class in $`H_1(N; R)` vanishes, for a
coefficient ring {lean}`R` acting on $`\mathbb{R}` such as $`\mathbb{Z}` or $`\mathbb{R}`. Then the
boundary period $`\oint u^* \lambda` of the radial primitive vanishes. -/
theorem pathIntegral_radialPrimitive_circleMap_eq_zero_of_loopClass_eq_zero
    (hi : ContMDiff I' 𝓘(ℝ, V) ∞ i) (hiso : (isNondegenerate_constSmooth σ).IsIsotropicMap I' i)
    (hc : ContMDiff 𝓘(ℝ, ℝ) I' 1 c) (hbd : ∀ θ ∈ uIcc (-π) π, u (circleMap z₀ b θ) = i (c θ))
    {x : N} {γ : Path x x} (hγ : ∀ t : unitInterval, γ t = c (2 * π * t - π))
    (h0 : loopClass R (X := .of N) γ = 0) :
    pathIntegral σ.radialPrimitive.val (fun θ ↦ u (circleMap z₀ b θ)) (-π) π = 0 := by
  obtain ⟨hsmooth, hclosed⟩ :=
    σ.isSmoothForm_mpullback_radialPrimitive_and_mextDeriv_eq_zero hi hiso
  rw [pathIntegral_congr_of_eqOn_uIoo (γ' := i ∘ c) fun θ hθ ↦ hbd θ (uIoo_subset_uIcc_self hθ),
    ← pathIntegral_mpullback _ (fun θ _ ↦ (hi (c θ)).mdifferentiableAt (by simp))
      fun θ _ ↦ (hc θ).mdifferentiableAt one_ne_zero]
  refine pathIntegral_eq_zero_of_loopClass_eq_zero hsmooth hclosed hc (fun t ↦ ?_) h0
  rw [hγ t]
  ring_nf

/-- *The energy of a disc bounding on an isotropic submanifold.* For a compatible pair
$`(\sigma, J)`, let {lean}`u` be $`C^2` on the open disc $`D = \{\|z - z_0\| < b\}` and $`C^1` up to
its boundary circle, with Cauchy–Riemann defect $`|\partial_s u + J \partial_t u|^2 \le C` on $`D`.
If the boundary loop of {lean}`u` lifts along a smooth isotropic map $`i : N \to V` to a $`C^1`
curve tracing a loop whose class in $`H_1(N; R)` vanishes, for a coefficient ring {lean}`R` acting
on $`\mathbb{R}`, then the energy of {lean}`u` on $`D` is at most $`\pi b^2 C / 2`. -/
theorem stdComplexLineEnergy_ball_le_of_loopClass_eq_zero (hcompat : σ.Compatible J)
    (hu : ∀ z ∈ ball z₀ b, ContDiffAt ℝ 2 u z) (hu₁ : ContDiffOn ℝ 1 u (closedBall z₀ b))
    {C : ℝ} (hC : ∀ z ∈ ball z₀ b, σ.associatedBilinForm J (fderiv ℝ u z 1 + J (fderiv ℝ u z I))
      (fderiv ℝ u z 1 + J (fderiv ℝ u z I)) ≤ C)
    (hi : ContMDiff I' 𝓘(ℝ, V) ∞ i) (hiso : (isNondegenerate_constSmooth σ).IsIsotropicMap I' i)
    (hc : ContMDiff 𝓘(ℝ, ℝ) I' 1 c) (hbd : ∀ θ ∈ uIcc (-π) π, u (circleMap z₀ b θ) = i (c θ))
    {x : N} {γ : Path x x} (hγ : ∀ t : unitInterval, γ t = c (2 * π * t - π))
    (h0 : loopClass R (X := .of N) γ = 0) :
    σ.stdComplexLineEnergy J
        (fun z ↦ ((fderiv ℝ u z).comp (equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ) :
          (ℝ × ℝ) →ₗ[ℝ] V))
        (volume.restrict (ball z₀ b)) ≤
      ENNReal.ofReal (π * b ^ 2 * C / 2) := by
  simpa [pathIntegral_radialPrimitive_circleMap_eq_zero_of_loopClass_eq_zero hi hiso hc hbd hγ h0]
    using stdComplexLineEnergy_ball_le hcompat hu hu₁ hC

/-- *Holomorphic discs bounding on an isotropic submanifold are constant.* Let {lean}`u` be a
holomorphic disc, $`C^2` on the open disc $`\|z - z_0\| < b` and $`C^1` up to its boundary circle,
whose target structure is tamed by {lean}`σ` along its image. If its boundary loop lifts along a
smooth isotropic map $`i : N \to V` to a $`C^1` curve tracing a loop whose class in $`H_1(N; R)`
vanishes, for a coefficient ring {lean}`R` acting on $`\mathbb{R}` such as $`\mathbb{Z}` or
$`\mathbb{R}`, then {lean}`u` is constant on the closed disc. So the boundary loop of a nonconstant
such disc is nonzero in real homology $`H_1(N; \mathbb{R})`. -/
theorem exists_eqOn_const_of_loopClass_eq_zero {J : V → AlmostComplexStructure V}
    (hu : ∀ z ∈ ball z₀ b, ContDiffAt ℝ 2 u z) (hu₁ : ContDiffOn ℝ 1 u (closedBall z₀ b))
    (hhol : ∀ z ∈ ball z₀ b,
      IsJHolomorphicAt (fun _ ↦ AlmostComplexStructure.ofComplexModule ℂ) J u z)
    (htame : ∀ z ∈ ball z₀ b, σ.Tames (J (u z)))
    (hi : ContMDiff I' 𝓘(ℝ, V) ∞ i) (hiso : (isNondegenerate_constSmooth σ).IsIsotropicMap I' i)
    (hc : ContMDiff 𝓘(ℝ, ℝ) I' 1 c) (hbd : ∀ θ ∈ uIcc (-π) π, u (circleMap z₀ b θ) = i (c θ))
    {x : N} {γ : Path x x} (hγ : ∀ t : unitInterval, γ t = c (2 * π * t - π))
    (h0 : loopClass R (X := .of N) γ = 0) :
    ∃ x, EqOn u (fun _ ↦ x) (closedBall z₀ b) := by
  rcases le_or_gt b 0 with hb | hb
  · -- A closed disc of nonpositive radius is at most a point.
    exact (Function.IsConstOn.of_subsingleton (subsingleton_closedBall z₀ hb) u).exists_eqOn_const
  exact (pathIntegral_radialPrimitive_circleMap_eq_zero_iff hb.le hu hu₁ hhol htame).mp
    (pathIntegral_radialPrimitive_circleMap_eq_zero_of_loopClass_eq_zero hi hiso hc hbd hγ h0)

end IsotropicBoundary

end SymplecticForm

end TauCeti
