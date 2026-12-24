/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Capping.Perturbation
import TauCeti.Algebra.Ring.Periodic
import TauCeti.Geometry.Manifold.ContMDiff.Pi
import TauCeti.Geometry.Manifold.ContMDiff.Prod
import TauCeti.Geometry.Symplectic.Floer.Manifold.Integral
import TauCeti.Geometry.Symplectic.Floer.Manifold.Pullback
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Curvature
import TauCeti.Geometry.Symplectic.JHolomorphic.RealChart
import scripts.DocRoles

set_option doc.verso true

/-!
# Curvature bounds and energy identities for capping with PSS planes

The perturbation data for the positive plane, negative plane and their plumbing families are
constructed in {module}`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Capping.Perturbation`. Here
the curvature and energy estimates of the pair of pants are transferred to the capped surfaces.

## Main results

* {forward}`TauCeti.SmoothTwoForm.lintegral_enorm_hamiltonianCurvature_negativePlanePerturbation_le`:
  the integrated curvature of {forward_lean (ns := TauCeti.Floer)}`negativePlanePerturbation H`
  along any map into a manifold is at most a bound for $`|H|`.
* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_negativePlanePerturbation_closedBall)}`SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_negativePlanePerturbation_closedBall`:
  the energy identity over the disc bounded by the circle $`s = -R` of the end, for a manifold
  target.
* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.abs_integral_floerEnergyDensity_negativePlanePerturbation_closedBall_sub_le)}`IsNondegenerate.abs_integral_floerEnergyDensity_negativePlanePerturbation_closedBall_sub_le`:
  the resulting energy bound, uniform in $`R`.
* {forward (full := TauCeti.SymplecticForm.isComplexLinearMap_perturbedFDeriv_comp_realChart_plumbingMap_single_inf)}`SymplecticForm.isComplexLinearMap_perturbedFDeriv_comp_realChart_plumbingMap_single_inf`:
  on the inserted plane outside the circle $`s_{\infty} = -L/2` of its end, composing with the
  plumbing chart takes a solution of the capped Floer equation to a solution of the negative-plane
  equation for a vector space target.
* {forward (full := TauCeti.SymplecticForm.integral_floerEnergyDensity_image_plumbingMap_single_inf)}`SymplecticForm.integral_floerEnergyDensity_image_plumbingMap_single_inf`:
  the energy over the image of a region of the inserted plane is the plane energy over the region.
* {forward (full := TauCeti.SmoothTwoForm.isComplexLinearMap_perturbedMFDeriv_comp_realChart_plumbingMap_single_inf)}`SmoothTwoForm.isComplexLinearMap_perturbedMFDeriv_comp_realChart_plumbingMap_single_inf`
  and
  {forward (full := TauCeti.SmoothTwoForm.integral_floerEnergyDensity_image_plumbingMap_single_inf)}`SmoothTwoForm.integral_floerEnergyDensity_image_plumbingMap_single_inf`:
  the same two statements for a manifold target.
* {forward}`TauCeti.SmoothTwoForm.lintegral_enorm_hamiltonianCurvature_plumbedPerturbation_single_inf_le`:
  the integrated curvature of the capping family is bounded uniformly in the neck length.
* {forward}`TauCeti.SmoothTwoForm.lintegral_enorm_hamiltonianCurvature_positivePlanePerturbation_le`:
  the integrated curvature of {forward_lean (ns := TauCeti.Floer)}`positivePlanePerturbation H`
  along any map into a manifold is at most a bound for $`|H|`.
* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_positivePlanePerturbation_closedBall_sdiff_ball)}`IsNondegenerate.integral_floerEnergyDensity_positivePlanePerturbation_closedBall_sdiff_ball`:
  the energy identity over the annulus whose inner boundary is the circle $`s = R` of the end, for a
  manifold target.
* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.abs_integral_floerEnergyDensity_positivePlanePerturbation_closedBall_sdiff_ball_sub_le)}`abs_integral_floerEnergyDensity_positivePlanePerturbation_closedBall_sdiff_ball_sub_le`,
  in {name (full := TauCeti.SmoothTwoForm.IsNondegenerate)}`SmoothTwoForm.IsNondegenerate`: the
  resulting energy bound, uniform in $`R` and in the outer radius of the annulus.
* {forward}`TauCeti.SmoothTwoForm.lintegral_enorm_hamiltonianCurvature_plumbedPerturbation_single_zero_le`:
  the integrated curvature of the output-capping family is bounded uniformly in the neck length.

The four curvature bounds hold for Hamiltonians on a manifold $`M` with a smooth two-form, such as a
closed symplectic manifold. The energy identities on discs and annuli, and the energy bounds they
give, hold on a finite-dimensional manifold with a nondegenerate two-form, with the intrinsic area
density $`u^*\omega` on $`T_{u(z)} M`. On the truncation $`S_R` of the pair of pants they are the
energy identity of the pair of pants with zero inputs or with a single input; the rest of the disc
or annulus lies where the perturbation vanishes, and there the energy density is the area density
and the curvature vanishes. A symplectic vector space is the case of the constant form
{name}`TauCeti.SymplecticForm.constSmooth`, and the {name}`TauCeti.SymplecticForm` versions of the
curvature bounds, energy identities and energy bounds are derived from the manifold ones in this
way.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in _Contact and symplectic geometry_, Publ. Newton Inst. 8 (1996), 171–200, on the
  perturbed planes of the PSS maps and the unit of the pair-of-pants product.
* M. Schwarz, _Cohomology operations from S¹-cobordisms in Floer homology_, PhD thesis,
  ETH Zürich (1995), on capping inputs of the pair of pants and gluing perturbation data.
-/

public noncomputable section

open Set Real Manifold Topology Function
open TauCeti.ThricePuncturedSphere TauCeti.ThricePuncturedSphere.Puncture
open TauCeti.Complex (realChart)

namespace TauCeti.Floer

variable {M : Type*} {H : ℝ → M → ℝ}

/-- A bound $`|H| \le B` gives the bounds {lean}`(Pi.single p B : Puncture → ℝ)` for the family that
is {lean}`H` at the end {lean}`p` and zero at the other two ends. -/
private theorem abs_single_le (p : Puncture) {B : ℝ} (hB : ∀ t x, |H t x| ≤ B) (r : Puncture)
    (t : ℝ) (x : M) :
    |(Pi.single p H : Puncture → ℝ → M → ℝ) r t x| ≤ (Pi.single p B : Puncture → ℝ) r := by
  rcases eq_or_ne r p with rfl | hr
  · simpa using hB t x
  · simp [Pi.single_eq_of_ne hr]

end TauCeti.Floer

namespace TauCeti.SmoothTwoForm

open Floer MeasureTheory

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M]
  {H : ℝ → M → ℝ} {Hb : Puncture → ℝ → M → ℝ} {q : Puncture} {L : ℝ}

/-- *The integrated curvature of the negative plane, for a manifold target.* Let $`K` be the
negative plane perturbation of a period-one $`C^1` Hamiltonian {lean}`H` on a manifold {lean}`M`
with a two-form {lean}`ω`, with $`|H| \le B`, and write its components in the global coordinate
$`z = s + i t` of $`\mathbb{C}` as $`K_s(z) = K(z)(1)` and $`K_t(z) = K(z)(i)`. Then for every map
{lean}`u` into {lean}`M`, the integral of $`|R_K(z, u(z))|` over the plane is at most {lean}`B`. -/
theorem lintegral_enorm_hamiltonianCurvature_negativePlanePerturbation_le (ω : SmoothTwoForm I M)
    (hH : Periodic H 1) (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry H)) {B : ℝ}
    (hB : ∀ t x, |H t x| ≤ B) (u : ℝ × ℝ → M) :
    ∫⁻ z, ‖ω.hamiltonianCurvature
        (fun z x ↦ negativePlanePerturbation H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ negativePlanePerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
        z (u z)‖ₑ ≤ ENNReal.ofReal B := by
  have h := ω.lintegral_enorm_hamiltonianCurvature_pairOfPantsPerturbation_le
    (hH.piSingle_apply inf)
    (hHs.uncurry_piSingle_apply inf)
    (abs_single_le inf hB) u
  rwa [pairOfPantsPerturbation_single_inf, Fintype.sum_eq_single inf fun r hr => by
    simp [Pi.single_eq_of_ne hr], Pi.single_eq_same] at h

/-- *The integrated curvature of the capping family, for a manifold target.* Plumb the negative
plane with Hamiltonian {lean}`Hb q` into the input end {lean}`q` of the pair of pants with
period-one $`C^1` Hamiltonians {lean}`Hb` on a manifold {lean}`M` with a two-form {lean}`ω`, along a
neck of length $`L > 4`. If $`|\operatorname{Hb}(r)| \le \operatorname{Bb}(r)`, then for every map
{lean}`u` into {lean}`M` the integral of $`|R_K(z, u(z))|` over the plane is at most
{lean}`Bb q + ∑ r, Bb r`, which does not depend on {lean}`L`. -/
theorem lintegral_enorm_hamiltonianCurvature_plumbedPerturbation_single_inf_le
    (ω : SmoothTwoForm I M) (hq : q ≠ inf) (hHb : ∀ r, Periodic (Hb r) 1)
    (hHbs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (Hb r))) (hL : 4 < L)
    {Bb : Puncture → ℝ} (hBb : ∀ r t x, |Hb r t x| ≤ Bb r) (u : ℝ × ℝ → M) :
    ∫⁻ z, ‖ω.hamiltonianCurvature
        (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q L
          (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q L
          (Complex.equivRealProdCLM.symm z) x Complex.I)
        z (u z)‖ₑ ≤ ENNReal.ofReal (Bb q) + ∑ r, ENNReal.ofReal (Bb r) := by
  have h := ω.lintegral_enorm_hamiltonianCurvature_plumbedPerturbation_le hq
    ((hHb q).piSingle_apply inf) hHb
    ((hHbs q).uncurry_piSingle_apply inf) hHbs
    (by simp) hL (abs_single_le inf (hBb q)) hBb u
  rwa [Fintype.sum_eq_single inf fun r hr => by simp [Pi.single_eq_of_ne hr],
    Pi.single_eq_same] at h

/-- *The integrated curvature of the positive plane, for a manifold target.* Let $`K` be the
positive plane perturbation of a period-one $`C^1` Hamiltonian {lean}`H` on a manifold {lean}`M`
with a two-form {lean}`ω`, with $`|H| \le B`, and write its components in the global coordinate
$`z = s + i t` of $`\mathbb{C}` as $`K_s(z) = K(z)(1)` and $`K_t(z) = K(z)(i)`. Then for every map
{lean}`u` into {lean}`M`, the integral of $`|R_K(z, u(z))|` over the plane is at most {lean}`B`. -/
theorem lintegral_enorm_hamiltonianCurvature_positivePlanePerturbation_le (ω : SmoothTwoForm I M)
    (hH : Periodic H 1) (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry H)) {B : ℝ}
    (hB : ∀ t x, |H t x| ≤ B) (u : ℝ × ℝ → M) :
    ∫⁻ z, ‖ω.hamiltonianCurvature
        (fun z x ↦ positivePlanePerturbation H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ positivePlanePerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
        z (u z)‖ₑ ≤ ENNReal.ofReal B := by
  have h := ω.lintegral_enorm_hamiltonianCurvature_pairOfPantsPerturbation_le
    (hH.piSingle_apply zero)
    (hHs.uncurry_piSingle_apply zero)
    (abs_single_le zero hB) u
  rwa [pairOfPantsPerturbation_single_zero, Fintype.sum_eq_single zero fun r hr => by
    simp [Pi.single_eq_of_ne hr], Pi.single_eq_same] at h

/-- *The integrated curvature of the output-capping family, for a manifold target.* Plumb the output
end of the pair of pants with period-one $`C^1` Hamiltonians {lean}`Ha` on a manifold {lean}`M` with
a two-form {lean}`ω` into the input end of the positive plane with Hamiltonian {lean}`Ha inf`, along
a neck of length $`L > 4`. If $`|\operatorname{Ha}(r)| \le \operatorname{Ba}(r)`, then for every map
{lean}`u` into {lean}`M` the integral of $`|R_K(z, u(z))|` over the plane is at most
{lean}`∑ r, Ba r + Ba inf`, which does not depend on {lean}`L`.
-/
theorem lintegral_enorm_hamiltonianCurvature_plumbedPerturbation_single_zero_le
    (ω : SmoothTwoForm I M) {Ha : Puncture → ℝ → M → ℝ} (hHa : ∀ r, Periodic (Ha r) 1)
    (hHas : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (Ha r))) (hL : 4 < L)
    {Ba : Puncture → ℝ} (hBa : ∀ r t x, |Ha r t x| ≤ Ba r) (u : ℝ × ℝ → M) :
    ∫⁻ z, ‖ω.hamiltonianCurvature
        (fun z x ↦ plumbedPerturbation Ha (Pi.single zero (Ha inf)) zero L
          (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ plumbedPerturbation Ha (Pi.single zero (Ha inf)) zero L
          (Complex.equivRealProdCLM.symm z) x Complex.I)
        z (u z)‖ₑ ≤ ∑ r, ENNReal.ofReal (Ba r) + ENNReal.ofReal (Ba inf) := by
  have h := ω.lintegral_enorm_hamiltonianCurvature_plumbedPerturbation_le (q := zero) (by decide)
    hHa ((hHa inf).piSingle_apply zero) hHas
    ((hHas inf).uncurry_piSingle_apply zero)
    (by simp) hL hBa (abs_single_le zero (hBa inf)) u
  have hs : ∑ r, ENNReal.ofReal ((Pi.single zero (Ba inf) : Puncture → ℝ) r) =
      ENNReal.ofReal (Ba inf) := by
    rw [Fintype.sum_eq_single zero fun r hr => by simp [Pi.single_eq_of_ne hr], Pi.single_eq_same]
  rwa [hs] at h

/-! ### The energy identities of the planes, for a manifold target -/

/-- A point of the truncation $`S_R` outside the annulus $`\exp(-2\pi R) / 2 \le \|w\| \le \rho`
lies outside the circle $`\|w\| = \rho`, hence in the region $`\|w\| > \exp (-2\pi) / 2` when
$`\rho \ge \exp (-2\pi) / 2`. -/
private theorem lt_norm_of_mem_truncation_of_notMem_annulus {R ρ : ℝ}
    (hρ : Real.exp (-(2 * π)) / 2 ≤ ρ) {w : ℂ} (hT : w ∈ truncation R)
    (hD : w ∉ Metric.closedBall 0 ρ \ Metric.ball 0 (Real.exp (-(2 * π * R)) / 2)) :
    Real.exp (-(2 * π)) / 2 < ‖w‖ := by
  rw [truncation_eq] at hT
  have hlt : ρ < ‖w‖ := by
    by_contra! h
    exact hD ⟨by simpa using h, by simpa using hT.1.1⟩
  linarith

/-- For $`R \ge 0`, a point of the annulus $`\exp(-2\pi R) / 2 \le \|w\| \le \rho` outside the
truncation $`S_R` lies near $`1` or outside the circle $`\|w\| = 2 \exp(2\pi R)`, hence in the
region $`\|w\| > \exp (-2\pi) / 2`. -/
private theorem lt_norm_of_mem_annulus_of_notMem_truncation {R ρ : ℝ} (hR : 0 ≤ R) {w : ℂ}
    (hD : w ∈ Metric.closedBall 0 ρ \ Metric.ball 0 (Real.exp (-(2 * π * R)) / 2))
    (hT : w ∉ truncation R) : Real.exp (-(2 * π)) / 2 < ‖w‖ := by
  have he : Real.exp (-(2 * π * R)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [Real.pi_pos])
  have he' : Real.exp (-(2 * π)) < 1 := Real.exp_lt_one_iff.2 (by linarith [Real.pi_pos])
  have h1 : 1 ≤ Real.exp (2 * π * R) := Real.one_le_exp (by nlinarith [Real.pi_pos])
  have hD' : Real.exp (-(2 * π * R)) / 2 ≤ ‖w‖ := by simpa using hD.2
  rw [truncation_eq] at hT
  have hnorm : 1 - ‖w‖ ≤ ‖w - 1‖ := by simpa [norm_sub_rev] using norm_sub_norm_le (1 : ℂ) w
  by_cases h₁ : Real.exp (-(2 * π * R)) / 2 ≤ ‖w - 1‖
  · -- Away from `1`, the point lies outside the outer circle of the truncation.
    have h₂ : 2 * Real.exp (2 * π * R) < ‖w‖ := by
      by_contra! h
      exact hT ⟨⟨hD', h₁⟩, by simpa using h⟩
    linarith
  · linarith

namespace IsNondegenerate

/-- *The energy identity on discs of the negative plane, for a manifold target.* Let $`K` be the
negative plane perturbation of a period-one $`C^1` Hamiltonian {lean}`H` on a finite-dimensional
manifold {lean}`M` with a nondegenerate two-form {lean}`ω`, with components $`K_s(z) = K(z)(1)` and
$`K_t(z) = K(z)(i)` in the global coordinate $`z = s + i t` of $`\mathbb{C}`, and let {lean}`u` be a
$`C^1` map into {lean}`M`. For $`R \ge 1`, over the disc $`\|w\| \le 2 \exp(2\pi R)`, bounded by the
circle $`s = -R` of the end, the Floer energy of {lean}`u` is its symplectic area, minus
$`\beta(R - 1)` times the integral of $`H(t)` along the boundary circle, minus the integrated
curvature:

$`\int_{D_R} E = \int_{D_R} u^*\omega - \beta(R - 1) \int_0^1 H(t, u(\varphi(-R + i t)))\, dt - \int_{D_R} R_K(u)`.

Here $`u^*\omega` is the intrinsic area density on $`T_{u(z)} M`, $`\varphi` is the end lift
$`z \mapsto 2 \exp(-2\pi z)` and {forward_lean}`β = smoothTransition`, so $`\beta(R - 1) = 1` for
$`R \ge 2`. The energy, area and curvature densities are integrable over the disc automatically. -/
theorem integral_floerEnergyDensity_negativePlanePerturbation_closedBall
    [FiniteDimensional ℝ E] {ω : SmoothTwoForm I M} (hω : ω.IsNondegenerate) (hH : Periodic H 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry H)) {u : ℝ × ℝ → M}
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u) {R : ℝ} (hR : 1 ≤ R) :
    ∫ z in Complex.equivRealProdCLM.symm ⁻¹' Metric.closedBall 0 (2 * Real.exp (2 * π * R)),
        ω.floerEnergyDensity
          (fun z x ↦ negativePlanePerturbation H (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ negativePlanePerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
          u z =
      (∫ z in Complex.equivRealProdCLM.symm ⁻¹' Metric.closedBall 0 (2 * Real.exp (2 * π * R)),
          (SmoothBundleForm.eval₂ ω (u z) (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)) -
        smoothTransition (R - 1) * (∫ t in (0 : ℝ)..1,
          H t (u (Complex.equivRealProdCLM (inf.cylindricalEndLift (-R + t * Complex.I))))) -
        ∫ z in Complex.equivRealProdCLM.symm ⁻¹' Metric.closedBall 0 (2 * Real.exp (2 * π * R)),
          ω.hamiltonianCurvature
            (fun z x ↦ negativePlanePerturbation H (Complex.equivRealProdCLM.symm z) x 1)
            (fun z x ↦ negativePlanePerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
            z (u z) := by
  have hHi := hH.piSingle_apply inf
  have hHsi := hHs.uncurry_piSingle_apply inf
  -- On the truncation, this is the energy identity of the pair of pants with zero inputs.
  have hT := hω.integral_floerEnergyDensity_pairOfPantsPerturbation_truncation hHi hHsi
    isOpen_univ (subset_univ _) hu.contMDiffOn hR
  rw [pairOfPantsPerturbation_single_inf, Fintype.sum_eq_single inf fun r hr => by
    simp [Pi.single_eq_of_ne hr]] at hT
  simp only [Pi.single_eq_same, endSign_inf, neg_one_mul, Complex.ofReal_neg] at hT
  set D := Complex.equivRealProdCLM.symm ⁻¹' Metric.closedBall (0 : ℂ) (2 * Real.exp (2 * π * R))
  set T := Complex.equivRealProdCLM.symm ⁻¹' truncation R
  -- The disc is the truncation of the pair of pants together with small discs about `0` and
  -- `1`, which lie in the pole disc where the perturbation vanishes.
  have hTD : T ⊆ D := fun z hz => by
    rw [mem_preimage, truncation_eq] at hz
    exact hz.2
  have hD : IsCompact D :=
    Complex.equivRealProdCLM.symm.toHomeomorph.isCompact_preimage.2 (isCompact_closedBall _ _)
  have hK₀ (v : ℂ) (z : ℝ × ℝ) (hz : z ∈ D \ T) :
      (fun z x ↦ negativePlanePerturbation H (Complex.equivRealProdCLM.symm z) x v) =ᶠ[𝓝 z] 0 :=
    (Complex.equivRealProdCLM.symm.continuous.continuousAt.eventually
      (eventually_negativePlanePerturbation_eq_zero (H := H)
        (mem_ball_zero_iff.1 (closedBall_sdiff_truncation_subset_ball hz)))).mono
      fun _ h ↦ funext fun _ ↦ by simp [h]
  -- The perturbation is `C¹` on the whole plane.
  have hK (v : ℂ) : ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1
      (uncurry fun z x ↦ negativePlanePerturbation H (Complex.equivRealProdCLM.symm z) x v)
      (univ ×ˢ univ) :=
    (contMDiff_negativePlanePerturbation_apply hH hHs v).contMDiffOn
  -- The curvature is integrable over the truncation and vanishes on the rest of the disc.
  have hRi : IntegrableOn (fun z ↦ ω.hamiltonianCurvature
      (fun z x ↦ negativePlanePerturbation H (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ negativePlanePerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
      z (u z)) D := by
    have h := integrableOn_hamiltonianCurvature_pairOfPantsPerturbation ω hHi hHsi
      hu.continuous.continuousOn
    rw [pairOfPantsPerturbation_single_inf] at h
    refine (h.mono_set (preimage_truncation_subset_thricePuncturedSphereReal R))
      |>.of_forall_sdiff_eq_zero hD.isClosed.measurableSet fun z hz => ?_
    rw [ω.hamiltonianCurvature_congr_of_eventuallyEq (hK₀ 1 z hz) (hK₀ Complex.I z hz)]
    exact ω.hamiltonianCurvature_zero z (u z)
  have hA : IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)) D :=
    ω.integrableOn_eval₂_mfderiv isOpen_univ hu.contMDiffOn hD (subset_univ D) _ _
  have hE := hω.integrableOn_floerEnergyDensity isOpen_univ hu.contMDiffOn (hK 1) (hK Complex.I)
    hD (subset_univ D) hRi
  have h := integral_floerEnergyDensity_sub_add_eq_of_eventuallyEq_zero
    hD.isClosed.measurableSet hTD (hK₀ 1) (hK₀ Complex.I) hE hA hRi
  linarith

/-- *The energy bound on discs of the negative plane, for a manifold target.* If $`|H| \le B`, then
for every $`R \ge 1` the Floer energy over the disc $`\|w\| \le 2 \exp(2\pi R)` differs from the
symplectic area minus the Hamiltonian boundary term by at most {lean}`B`, uniformly in {lean}`R`. -/
theorem abs_integral_floerEnergyDensity_negativePlanePerturbation_closedBall_sub_le
    [FiniteDimensional ℝ E] {ω : SmoothTwoForm I M} (hω : ω.IsNondegenerate) (hH : Periodic H 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry H)) {B : ℝ} (hB : ∀ t x, |H t x| ≤ B)
    {u : ℝ × ℝ → M} (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u) {R : ℝ} (hR : 1 ≤ R) :
    |(∫ z in Complex.equivRealProdCLM.symm ⁻¹' Metric.closedBall 0 (2 * Real.exp (2 * π * R)),
        ω.floerEnergyDensity
          (fun z x ↦ negativePlanePerturbation H (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ negativePlanePerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
          u z) -
      (∫ z in Complex.equivRealProdCLM.symm ⁻¹' Metric.closedBall 0 (2 * Real.exp (2 * π * R)),
          (SmoothBundleForm.eval₂ ω (u z) (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)) +
        smoothTransition (R - 1) * (∫ t in (0 : ℝ)..1,
          H t (u (Complex.equivRealProdCLM (inf.cylindricalEndLift (-R + t * Complex.I)))))| ≤
      B := by
  have hsub (a b c : ℝ) : a - b - c - a + b = -c := by ring
  rw [hω.integral_floerEnergyDensity_negativePlanePerturbation_closedBall hH hHs hu hR, hsub,
    abs_neg]
  have hB₀ : 0 ≤ B := (abs_nonneg _).trans (hB 0 (u 0))
  rw [← ENNReal.ofReal_le_ofReal_iff hB₀, ← Real.eNorm_eq_ofReal_abs]
  exact (eNorm_integral_le_lintegral_eNorm _).trans ((setLIntegral_le_lintegral _ _).trans
    (ω.lintegral_enorm_hamiltonianCurvature_negativePlanePerturbation_le hH hHs hB u))

/-- *The energy identity on annuli of the positive plane, for a manifold target.* Let $`K` be the
positive plane perturbation of a period-one $`C^1` Hamiltonian {lean}`H` on a finite-dimensional
manifold {lean}`M` with a nondegenerate two-form {lean}`ω`, with components $`K_s(z) = K(z)(1)` and
$`K_t(z) = K(z)(i)` in the global coordinate $`z = s + i t` of $`\mathbb{C}`, and let {lean}`u` be a
map into {lean}`M` which is $`C^1` on $`\mathbb{C} \setminus \{0\}`. For $`R \ge 1` and
$`\rho \ge \exp (-2\pi) / 2`, over the closed annulus
$`A = \{\exp(-2\pi R) / 2 \le \|w\| \le \rho\}`, whose inner boundary is the circle $`s = R` of the
input end at $`0`, the Floer energy of {lean}`u` is its symplectic area, plus $`\beta(R - 1)` times
the integral of $`H(t)` along the inner boundary circle, minus the integrated curvature:

$`\int_A E = \int_A u^*\omega + \beta(R - 1) \int_0^1 H(t, u(\varphi(R + i t)))\, dt - \int_A R_K(u)`.

Here $`u^*\omega` is the intrinsic area density on $`T_{u(z)} M`, $`\varphi` is the end lift
$`z \mapsto \exp(-2\pi z) / 2` and {forward_lean}`β = smoothTransition`, so $`\beta(R - 1) = 1` for
$`R \ge 2`. The perturbation vanishes where $`\|w\| \ge \exp (-2\pi) / 2`, so the outer radius
{lean}`ρ` only changes the region where the energy is the area, and the outer circle contributes no
boundary term. The energy, area and curvature densities are integrable over the annulus
automatically. -/
theorem integral_floerEnergyDensity_positivePlanePerturbation_closedBall_sdiff_ball
    [FiniteDimensional ℝ E] {ω : SmoothTwoForm I M} (hω : ω.IsNondegenerate) (hH : Periodic H 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry H)) {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u {z | Complex.equivRealProdCLM.symm z ≠ 0}) {R ρ : ℝ}
    (hR : 1 ≤ R) (hρ : Real.exp (-(2 * π)) / 2 ≤ ρ) :
    ∫ z in Complex.equivRealProdCLM.symm ⁻¹'
        (Metric.closedBall 0 ρ \ Metric.ball 0 (Real.exp (-(2 * π * R)) / 2)),
        ω.floerEnergyDensity
          (fun z x ↦ positivePlanePerturbation H (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ positivePlanePerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
          u z =
      (∫ z in Complex.equivRealProdCLM.symm ⁻¹'
          (Metric.closedBall 0 ρ \ Metric.ball 0 (Real.exp (-(2 * π * R)) / 2)),
          (SmoothBundleForm.eval₂ ω (u z) (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)) +
        smoothTransition (R - 1) * (∫ t in (0 : ℝ)..1,
          H t (u (Complex.equivRealProdCLM (zero.cylindricalEndLift (R + t * Complex.I))))) -
        ∫ z in Complex.equivRealProdCLM.symm ⁻¹'
          (Metric.closedBall 0 ρ \ Metric.ball 0 (Real.exp (-(2 * π * R)) / 2)),
          ω.hamiltonianCurvature
            (fun z x ↦ positivePlanePerturbation H (Complex.equivRealProdCLM.symm z) x 1)
            (fun z x ↦ positivePlanePerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
            z (u z) := by
  set P := {z : ℝ × ℝ | Complex.equivRealProdCLM.symm z ≠ 0}
  have hHi := hH.piSingle_apply zero
  have hHsi := hHs.uncurry_piSingle_apply zero
  have huS : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u thricePuncturedSphereReal :=
    hu.mono fun z hz => (mem_thricePuncturedSphereReal_iff.1 hz).1
  -- On the truncation, this is the energy identity of the pair of pants with one input.
  have hT := hω.integral_floerEnergyDensity_pairOfPantsPerturbation_truncation hHi hHsi
    isOpen_thricePuncturedSphereReal (preimage_truncation_subset_thricePuncturedSphereReal R) huS hR
  rw [pairOfPantsPerturbation_single_zero, Fintype.sum_eq_single zero fun r hr => by
    simp [Pi.single_eq_of_ne hr]] at hT
  simp only [Pi.single_eq_same, endSign_zero, one_mul] at hT
  set D := Complex.equivRealProdCLM.symm ⁻¹' (Metric.closedBall (0 : ℂ) ρ \
    Metric.ball 0 (Real.exp (-(2 * π * R)) / 2))
  set T := Complex.equivRealProdCLM.symm ⁻¹' truncation R
  have hDc : IsCompact D := Complex.equivRealProdCLM.symm.toHomeomorph.isCompact_preimage.2
    ((isCompact_closedBall _ _).diff Metric.isOpen_ball)
  have hTc : IsCompact T := isCompact_preimage_truncation R
  -- Both the annulus and the truncation avoid the puncture `0`.
  have hDP : D ∪ T ⊆ P := by
    rintro z (hz | hz) h₀
    · exact hz.2 (by rw [h₀]; exact Metric.mem_ball_self (by positivity))
    · exact (mem_truncation.1 (show Complex.equivRealProdCLM.symm z ∈ truncation R from hz)).1 h₀
  have hP : IsOpen P := isOpen_ne_fun Complex.equivRealProdCLM.symm.continuous continuous_const
  -- The perturbation is `C¹` on `ℂ ∖ {0}`, which contains the compact set `D ∪ T`.
  have hK (v : ℂ) : ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1
      (uncurry fun z x ↦ positivePlanePerturbation H (Complex.equivRealProdCLM.symm z) x v)
      (P ×ˢ univ) := by
    rintro ⟨z, x⟩ ⟨hz, -⟩
    have hφ : ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) (𝓘(ℝ, ℂ).prod I) 1
        (fun p : (ℝ × ℝ) × M ↦ (Complex.equivRealProdCLM.symm p.1, p.2)) (z, x) :=
      (Complex.equivRealProdCLM.symm.contDiff.contMDiff.contMDiffAt.comp _
        contMDiffAt_fst).prodMk contMDiffAt_snd
    exact (((contMDiffAt_positivePlanePerturbation hH hHs hz x).comp (z, x) hφ).clm_apply
      contMDiffAt_const).contMDiffWithinAt
  -- The annulus and the truncation differ only where `‖w‖ > exp (-2π) / 2`, where the
  -- perturbation vanishes.
  have hK₀ (v : ℂ) {z : ℝ × ℝ}
      (hz : Real.exp (-(2 * π)) / 2 < ‖Complex.equivRealProdCLM.symm z‖) :
      (fun z x ↦ positivePlanePerturbation H (Complex.equivRealProdCLM.symm z) x v) =ᶠ[𝓝 z] 0 :=
    (Complex.equivRealProdCLM.symm.continuous.continuousAt.eventually
      (eventually_positivePlanePerturbation_eq_zero (H := H) hz)).mono
      fun _ h ↦ funext fun _ ↦ by simp [h]
  have hDT {z : ℝ × ℝ} (hz : z ∈ (D ∪ T) \ T) :
      Real.exp (-(2 * π)) / 2 < ‖Complex.equivRealProdCLM.symm z‖ :=
    lt_norm_of_mem_annulus_of_notMem_truncation (by linarith) (hz.1.resolve_right hz.2) hz.2
  have hTD {z : ℝ × ℝ} (hz : z ∈ (D ∪ T) \ D) :
      Real.exp (-(2 * π)) / 2 < ‖Complex.equivRealProdCLM.symm z‖ :=
    lt_norm_of_mem_truncation_of_notMem_annulus hρ (hz.1.resolve_left hz.2) hz.2
  have hm : MeasurableSet (D ∪ T) := (hDc.union hTc).isClosed.measurableSet
  -- The curvature is integrable over the truncation and vanishes on the rest of `D ∪ T`.
  have hRi : IntegrableOn (fun z ↦ ω.hamiltonianCurvature
      (fun z x ↦ positivePlanePerturbation H (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ positivePlanePerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
      z (u z)) (D ∪ T) := by
    have h := integrableOn_hamiltonianCurvature_pairOfPantsPerturbation ω hHi hHsi huS.continuousOn
    rw [pairOfPantsPerturbation_single_zero] at h
    refine (h.mono_set (preimage_truncation_subset_thricePuncturedSphereReal R))
      |>.of_forall_sdiff_eq_zero hm fun z hz => ?_
    rw [ω.hamiltonianCurvature_congr_of_eventuallyEq (hK₀ 1 (hDT hz)) (hK₀ Complex.I (hDT hz))]
    exact ω.hamiltonianCurvature_zero z (u z)
  have hA : IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)) (D ∪ T) :=
    ω.integrableOn_eval₂_mfderiv hP hu (hDc.union hTc) hDP _ _
  have hE := hω.integrableOn_floerEnergyDensity hP hu (hK 1) (hK Complex.I) (hDc.union hTc) hDP
    hRi
  have h₁ := integral_floerEnergyDensity_sub_add_eq_of_eventuallyEq_zero hm subset_union_right
    (fun z hz => hK₀ 1 (hDT hz)) (fun z hz => hK₀ Complex.I (hDT hz)) hE hA hRi
  have h₂ := integral_floerEnergyDensity_sub_add_eq_of_eventuallyEq_zero hm subset_union_left
    (fun z hz => hK₀ 1 (hTD hz)) (fun z hz => hK₀ Complex.I (hTD hz)) hE hA hRi
  linarith

/-- *The energy bound on annuli of the positive plane, for a manifold target.* If $`|H| \le B`, then
for every $`R \ge 1` and $`\rho \ge \exp (-2\pi) / 2` the Floer energy over the annulus
$`\exp(-2\pi R) / 2 \le \|w\| \le \rho` differs from the symplectic area plus the Hamiltonian
boundary term by at most {lean}`B`, uniformly in {lean}`R` and {lean}`ρ`. -/
theorem abs_integral_floerEnergyDensity_positivePlanePerturbation_closedBall_sdiff_ball_sub_le
    [FiniteDimensional ℝ E] {ω : SmoothTwoForm I M} (hω : ω.IsNondegenerate) (hH : Periodic H 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry H)) {B : ℝ} (hB : ∀ t x, |H t x| ≤ B)
    {u : ℝ × ℝ → M} (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u {z | Complex.equivRealProdCLM.symm z ≠ 0})
    {R ρ : ℝ} (hR : 1 ≤ R) (hρ : Real.exp (-(2 * π)) / 2 ≤ ρ) :
    |(∫ z in Complex.equivRealProdCLM.symm ⁻¹'
        (Metric.closedBall 0 ρ \ Metric.ball 0 (Real.exp (-(2 * π * R)) / 2)),
        ω.floerEnergyDensity
          (fun z x ↦ positivePlanePerturbation H (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ positivePlanePerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
          u z) -
      (∫ z in Complex.equivRealProdCLM.symm ⁻¹'
          (Metric.closedBall 0 ρ \ Metric.ball 0 (Real.exp (-(2 * π * R)) / 2)),
          (SmoothBundleForm.eval₂ ω (u z) (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)) -
        smoothTransition (R - 1) * (∫ t in (0 : ℝ)..1,
          H t (u (Complex.equivRealProdCLM (zero.cylindricalEndLift (R + t * Complex.I)))))| ≤
      B := by
  have hsub (a b c : ℝ) : a + b - c - a - b = -c := by ring
  rw [hω.integral_floerEnergyDensity_positivePlanePerturbation_closedBall_sdiff_ball hH hHs hu hR
    hρ, hsub, abs_neg]
  have hB₀ : 0 ≤ B := (abs_nonneg _).trans (hB 0 (u 0))
  rw [← ENNReal.ofReal_le_ofReal_iff hB₀, ← Real.eNorm_eq_ofReal_abs]
  exact (eNorm_integral_le_lintegral_eNorm _).trans ((setLIntegral_le_lintegral _ _).trans
    (ω.lintegral_enorm_hamiltonianCurvature_positivePlanePerturbation_le hH hHs hB u))

end IsNondegenerate

/-! ### The capped datum read through the plumbing chart, for a manifold target -/

section PlumbingChart

open _root_.Complex (equivRealProdCLM)
open TauCeti.Complex (equivRealProdCLM_symm_realChart realChart_injective)

/-- *The inserted plane solves its Floer equation*, for a manifold target. Let {lean}`u` solve the
Floer equation $`(du - X_K)^{0,1} = 0` of the capping datum $`K` of the finite end {lean}`q` with
neck length $`L > 4` at the image $`\psi_L(w)` of a point {lean}`w` of the inserted plane outside
the circle $`s_{\infty} = -L/2` of its end, where $`\psi_L` is the plumbing chart of the end
{lean}`q`. Then $`u \circ \psi_L` solves the Floer equation of the negative plane datum of
{lean}`Hb q` at {lean}`w`, for the same almost complex structure, because the plumbing map is
holomorphic. This includes the pole $`0` of the plane and the point $`1`, which the capping fills
in. The vector-space case is
{forward}`SymplecticForm.isComplexLinearMap_perturbedFDeriv_comp_realChart_plumbingMap_single_inf`.
-/
theorem isComplexLinearMap_perturbedMFDeriv_comp_realChart_plumbingMap_single_inf
    (ω : SmoothTwoForm I M) (hq : q ≠ inf) (hHb : ∀ r, Periodic (Hb r) 1)
    (hHbs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (Hb r))) (hL : 4 < L)
    {w : ℝ × ℝ} (hwL : inf.endSign * (inf.endCoord (equivRealProdCLM.symm w)).re ≤ L / 2)
    {u : ℝ × ℝ → M} (hu : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u (realChart (q.plumbingMap L) w))
    {J : AlmostComplexStructure (TangentSpace I (u (realChart (q.plumbingMap L) w)))}
    (h : IsComplexLinearMap (AlmostComplexStructure.product ℝ) J (ω.perturbedMFDeriv
      (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q L
        (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q L
        (equivRealProdCLM.symm z) x Complex.I)
      u (realChart (q.plumbingMap L) w)).toLinearMap) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ) J (ω.perturbedMFDeriv
      (fun z x ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm z) x Complex.I)
      (u ∘ realChart (q.plumbingMap L)) w).toLinearMap := by
  have htgt (v : ℂ) := mdifferentiableAt_plumbedPerturbation_single_inf hq hHb hHbs hL
    (w := equivRealProdCLM.symm (realChart (q.plumbingMap L) w))
    (equivRealProdCLM_symm_realChart_plumbingMap_eq_endCenter_or hq (by linarith) hwL)
    v (u (realChart (q.plumbingMap L) w))
  have h' := ω.isComplexLinearMap_perturbedMFDeriv_perturbationPullback
    ((contDiff_realChart_plumbingMap q L (n := 1)).differentiable one_ne_zero w) hu (htgt 1)
    (htgt Complex.I) (isComplexLinearMap_fderiv_realChart (q.hasDerivAt_plumbingMap L _)) h
  -- The pulled-back datum is the negative plane datum.
  rwa [ω.perturbedMFDeriv_congr_perturbation
    (Ks' := fun z x ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm z) x 1)
    (Kt' := fun z x ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm z) x Complex.I) _
    (funext fun x ↦ by
      rw [perturbationPullback_realChart_plumbedPerturbation_single_inf hq hL hwL,
        equivRealProdCLM_symm_stdComplexLineReal])
    (funext fun x ↦ by
      rw [perturbationPullback_realChart_plumbedPerturbation_single_inf hq hL hwL,
        equivRealProdCLM_symm_stdComplexLineImag])] at h'

/-- *The energy along the plumbing chart of the capping family*, for a manifold target. On a
measurable set {lean}`B` of the inserted plane outside the circle $`s_{\infty} = -L/2` of its end,
which may contain the pole $`0` and the point $`1`, the energy of a map {lean}`u` over $`\psi_L(B)`
for the capping datum of the finite end {lean}`q` with neck length $`L > 4` is the energy of
$`u \circ \psi_L` over {lean}`B` for the negative plane datum of {lean}`Hb q`, where $`\psi_L` is
the plumbing chart of the end {lean}`q`, as soon as {lean}`u` is differentiable on $`\psi_L(B)`. The
vector-space case is
{forward}`SymplecticForm.integral_floerEnergyDensity_image_plumbingMap_single_inf`. -/
theorem integral_floerEnergyDensity_image_plumbingMap_single_inf (ω : SmoothTwoForm I M)
    (hq : q ≠ inf) (hHb : ∀ r, Periodic (Hb r) 1)
    (hHbs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (Hb r))) (hL : 4 < L)
    {B : Set (ℝ × ℝ)} (hBm : MeasurableSet B)
    (hB : ∀ w ∈ B, inf.endSign * (inf.endCoord (equivRealProdCLM.symm w)).re ≤ L / 2)
    {u : ℝ × ℝ → M}
    (hu : ∀ w ∈ B, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u (realChart (q.plumbingMap L) w)) :
    ∫ z in realChart (q.plumbingMap L) '' B, ω.floerEnergyDensity
        (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q L
          (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q L
          (equivRealProdCLM.symm z) x Complex.I) u z =
      ∫ w in B, ω.floerEnergyDensity
        (fun z x ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm z) x Complex.I)
        (u ∘ realChart (q.plumbingMap L)) w := by
  have htgt {w : ℝ × ℝ} (hw : w ∈ B) (v : ℂ) (x : M) :=
    mdifferentiableAt_plumbedPerturbation_single_inf hq hHb hHbs hL
      (w := equivRealProdCLM.symm (realChart (q.plumbingMap L) w))
      (equivRealProdCLM_symm_realChart_plumbingMap_eq_endCenter_or hq (by linarith) (hB w hw))
      v x
  rw [ω.integral_floerEnergyDensity_image hBm
    (realChart_injective (q.plumbingMap_injective _)).injOn
    (fun w _ ↦ (contDiff_realChart_plumbingMap q L (n := 1)).differentiable one_ne_zero w)
    (fun w _ ↦ det_fderiv_realChart_plumbingMap_nonneg q _ w) hu (fun w hw ↦ htgt hw 1 _)
    fun w hw ↦ htgt hw Complex.I _]
  -- The pulled-back datum is the negative plane datum.
  exact setIntegral_congr_fun hBm fun w hw ↦ ω.floerEnergyDensity_congr_perturbation _
    (funext fun x ↦ by
      rw [perturbationPullback_realChart_plumbedPerturbation_single_inf hq hL (hB w hw),
        equivRealProdCLM_symm_stdComplexLineReal])
    (funext fun x ↦ by
      rw [perturbationPullback_realChart_plumbedPerturbation_single_inf hq hL (hB w hw),
        equivRealProdCLM_symm_stdComplexLineImag])

end PlumbingChart

end TauCeti.SmoothTwoForm

namespace TauCeti.SymplecticForm

open Floer MeasureTheory

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {H : ℝ → V → ℝ} {Hb : Puncture → ℝ → V → ℝ} {q : Puncture} {L : ℝ}

/-- *The integrated curvature of the negative plane.* Let $`K` be the negative plane perturbation of
a period-one $`C^1` Hamiltonian {lean}`H` with $`|H| \le B`, with components $`K_s(z) = K(z)(1)` and
$`K_t(z) = K(z)(i)` in the global coordinate $`z = s + i t` of $`\mathbb{C}`. Then for every map
{lean}`u` into the target, the integral of $`|R_K(z, u(z))|` over the plane is at most {lean}`B`. -/
theorem lintegral_enorm_hamiltonianCurvature_negativePlanePerturbation_le (ω : SymplecticForm V)
    (hH : Periodic H 1) (hHs : ContDiff ℝ 1 (uncurry H)) {B : ℝ} (hB : ∀ t x, |H t x| ≤ B)
    (u : ℝ × ℝ → V) :
    ∫⁻ z, ‖ω.hamiltonianCurvature
        (fun z x ↦ negativePlanePerturbation H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ negativePlanePerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
        z (u z)‖ₑ ≤ ENNReal.ofReal B := by
  simpa using ω.constSmooth.lintegral_enorm_hamiltonianCurvature_negativePlanePerturbation_le hH
    (contMDiff_prod_modelWithCornersSelf_iff.2 hHs.contMDiff) hB u

/-- *The energy identity on discs of the negative plane.* Let $`K` be the negative plane
perturbation of a period-one $`C^1` Hamiltonian {lean}`H`, with components $`K_s(z) = K(z)(1)` and
$`K_t(z) = K(z)(i)` in the global coordinate $`z = s + i t` of $`\mathbb{C}`, and let {lean}`u` be a
$`C^1` map. For $`R \ge 1`, over the disc $`\|w\| \le 2 \exp(2\pi R)`, bounded by the circle
$`s = -R` of the end, the Floer energy of {lean}`u` is its symplectic area, minus $`\beta(R - 1)`
times the integral of $`H(t)` along the boundary circle, minus the integrated curvature:

$`\int_{D_R} E = \int_{D_R} u^*\omega - \beta(R - 1) \int_0^1 H(t, u(\varphi(-R + i t)))\, dt - \int_{D_R} R_K(u)`.

Here $`\varphi` is the end lift $`z \mapsto 2 \exp(-2\pi z)` and
{forward_lean}`β = smoothTransition`, so $`\beta(R - 1) = 1` for $`R \ge 2`. This is the
constant-form case of
{name}`SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_negativePlanePerturbation_closedBall`.
-/
theorem integral_floerEnergyDensity_negativePlanePerturbation_closedBall (ω : SymplecticForm V)
    (hH : Periodic H 1) (hHs : ContDiff ℝ 1 (uncurry H)) {u : ℝ × ℝ → V} (hu : ContDiff ℝ 1 u)
    {R : ℝ} (hR : 1 ≤ R) :
    ∫ z in Complex.equivRealProdCLM.symm ⁻¹' Metric.closedBall 0 (2 * Real.exp (2 * π * R)),
        ω.floerEnergyDensity
          (fun z x ↦ negativePlanePerturbation H (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ negativePlanePerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
          u z =
      (∫ z in Complex.equivRealProdCLM.symm ⁻¹' Metric.closedBall 0 (2 * Real.exp (2 * π * R)),
          ω (fderiv ℝ u z stdComplexLineReal) (fderiv ℝ u z stdComplexLineImag)) -
        smoothTransition (R - 1) * (∫ t in (0 : ℝ)..1,
          H t (u (Complex.equivRealProdCLM (inf.cylindricalEndLift (-R + t * Complex.I))))) -
        ∫ z in Complex.equivRealProdCLM.symm ⁻¹' Metric.closedBall 0 (2 * Real.exp (2 * π * R)),
          ω.hamiltonianCurvature
            (fun z x ↦ negativePlanePerturbation H (Complex.equivRealProdCLM.symm z) x 1)
            (fun z x ↦ negativePlanePerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
            z (u z) := by
  have hω := isNondegenerate_constSmooth ω
  simpa only [floerEnergyDensity_constSmooth, hamiltonianCurvature_constSmooth,
    eval₂_constSmooth_mfderiv_stdComplexLine] using
    hω.integral_floerEnergyDensity_negativePlanePerturbation_closedBall
      hH (contMDiff_prod_modelWithCornersSelf_iff.2 hHs.contMDiff) hu.contMDiff hR

/-- *The energy bound on discs of the negative plane.* If $`|H| \le B`, then for every $`R \ge 1`
the Floer energy over the disc $`\|w\| \le 2 \exp(2\pi R)` differs from the symplectic area minus
the Hamiltonian boundary term by at most {lean}`B`, uniformly in {lean}`R`. -/
theorem abs_integral_floerEnergyDensity_negativePlanePerturbation_closedBall_sub_le
    (ω : SymplecticForm V) (hH : Periodic H 1) (hHs : ContDiff ℝ 1 (uncurry H)) {B : ℝ}
    (hB : ∀ t x, |H t x| ≤ B) {u : ℝ × ℝ → V} (hu : ContDiff ℝ 1 u) {R : ℝ} (hR : 1 ≤ R) :
    |(∫ z in Complex.equivRealProdCLM.symm ⁻¹' Metric.closedBall 0 (2 * Real.exp (2 * π * R)),
        ω.floerEnergyDensity
          (fun z x ↦ negativePlanePerturbation H (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ negativePlanePerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
          u z) -
      (∫ z in Complex.equivRealProdCLM.symm ⁻¹' Metric.closedBall 0 (2 * Real.exp (2 * π * R)),
          ω (fderiv ℝ u z stdComplexLineReal) (fderiv ℝ u z stdComplexLineImag)) +
        smoothTransition (R - 1) * (∫ t in (0 : ℝ)..1,
          H t (u (Complex.equivRealProdCLM (inf.cylindricalEndLift (-R + t * Complex.I)))))| ≤
      B := by
  have hω := isNondegenerate_constSmooth ω
  simpa only [floerEnergyDensity_constSmooth, eval₂_constSmooth_mfderiv_stdComplexLine] using
    hω.abs_integral_floerEnergyDensity_negativePlanePerturbation_closedBall_sub_le
      hH (contMDiff_prod_modelWithCornersSelf_iff.2 hHs.contMDiff) hB hu.contMDiff hR

/-- *The integrated curvature of the capping family is bounded uniformly in the neck length.* Plumb
the negative plane with Hamiltonian {lean}`Hb q` into the input end {lean}`q` of the pair of pants
with period-one $`C^1` Hamiltonians {lean}`Hb`, along a neck of length $`L > 4`. If
$`|\operatorname{Hb}(r)| \le \operatorname{Bb}(r)`, then for every map {lean}`u` into the target the
integral of $`|R_K(z, u(z))|` over the plane is at most {lean}`Bb q + ∑ r, Bb r`, which does not
depend on {lean}`L`. -/
theorem lintegral_enorm_hamiltonianCurvature_plumbedPerturbation_single_inf_le
    (ω : SymplecticForm V) (hq : q ≠ inf) (hHb : ∀ r, Periodic (Hb r) 1)
    (hHbs : ∀ r, ContDiff ℝ 1 (uncurry (Hb r))) (hL : 4 < L) {Bb : Puncture → ℝ}
    (hBb : ∀ r t x, |Hb r t x| ≤ Bb r) (u : ℝ × ℝ → V) :
    ∫⁻ z, ‖ω.hamiltonianCurvature
        (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q L
          (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q L
          (Complex.equivRealProdCLM.symm z) x Complex.I)
        z (u z)‖ₑ ≤ ENNReal.ofReal (Bb q) + ∑ r, ENNReal.ofReal (Bb r) := by
  simpa using ω.constSmooth.lintegral_enorm_hamiltonianCurvature_plumbedPerturbation_single_inf_le
    hq hHb (fun r ↦ contMDiff_prod_modelWithCornersSelf_iff.2 (hHbs r).contMDiff) hL hBb u


/-! ### The positive plane and capping the output -/

/-- *The integrated curvature of the positive plane.* Let $`K` be the positive plane perturbation of
a period-one $`C^1` Hamiltonian {lean}`H` with $`|H| \le B`, with components $`K_s(z) = K(z)(1)` and
$`K_t(z) = K(z)(i)` in the global coordinate $`z = s + i t` of $`\mathbb{C}`. Then for every map
{lean}`u` into the target, the integral of $`|R_K(z, u(z))|` over the plane is at most {lean}`B`. -/
theorem lintegral_enorm_hamiltonianCurvature_positivePlanePerturbation_le (ω : SymplecticForm V)
    (hH : Periodic H 1) (hHs : ContDiff ℝ 1 (uncurry H)) {B : ℝ} (hB : ∀ t x, |H t x| ≤ B)
    (u : ℝ × ℝ → V) :
    ∫⁻ z, ‖ω.hamiltonianCurvature
        (fun z x ↦ positivePlanePerturbation H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ positivePlanePerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
        z (u z)‖ₑ ≤ ENNReal.ofReal B := by
  simpa using ω.constSmooth.lintegral_enorm_hamiltonianCurvature_positivePlanePerturbation_le hH
    (contMDiff_prod_modelWithCornersSelf_iff.2 hHs.contMDiff) hB u

/-- *The energy identity on annuli of the positive plane.* Let $`K` be the positive plane
perturbation of a period-one $`C^1` Hamiltonian {lean}`H`, with components $`K_s(z) = K(z)(1)` and
$`K_t(z) = K(z)(i)` in the global coordinate $`z = s + i t` of $`\mathbb{C}`, and let {lean}`u` be a
map which is $`C^1` on $`\mathbb{C} \setminus \{0\}`. For $`R \ge 1` and
$`\rho \ge \exp (-2\pi) / 2`, over the closed annulus
$`A = \{\exp(-2\pi R) / 2 \le \|w\| \le \rho\}`, whose inner boundary is the circle $`s = R` of the
input end at $`0`, the Floer energy of {lean}`u` is its symplectic area, plus $`\beta(R - 1)` times
the integral of $`H(t)` along the inner boundary circle, minus the integrated curvature:

$`\int_A E = \int_A u^*\omega + \beta(R - 1) \int_0^1 H(t, u(\varphi(R + i t)))\, dt - \int_A R_K(u)`.

Here $`\varphi` is the end lift $`z \mapsto \exp(-2\pi z) / 2` and
{forward_lean}`β = smoothTransition`, so $`\beta(R - 1) = 1` for $`R \ge 2`. The perturbation
vanishes where $`\|w\| \ge \exp (-2\pi) / 2`, so the outer radius {lean}`ρ` only changes the region
where the energy is the area, and the outer circle contributes no boundary term. This is the
constant-form case of the manifold identity of the same name in
{name}`SmoothTwoForm.IsNondegenerate`. -/
theorem integral_floerEnergyDensity_positivePlanePerturbation_closedBall_sdiff_ball
    (ω : SymplecticForm V) (hH : Periodic H 1) (hHs : ContDiff ℝ 1 (uncurry H)) {u : ℝ × ℝ → V}
    (hu : ContDiffOn ℝ 1 u {z | Complex.equivRealProdCLM.symm z ≠ 0}) {R ρ : ℝ} (hR : 1 ≤ R)
    (hρ : Real.exp (-(2 * π)) / 2 ≤ ρ) :
    ∫ z in Complex.equivRealProdCLM.symm ⁻¹'
        (Metric.closedBall 0 ρ \ Metric.ball 0 (Real.exp (-(2 * π * R)) / 2)),
        ω.floerEnergyDensity
          (fun z x ↦ positivePlanePerturbation H (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ positivePlanePerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
          u z =
      (∫ z in Complex.equivRealProdCLM.symm ⁻¹'
          (Metric.closedBall 0 ρ \ Metric.ball 0 (Real.exp (-(2 * π * R)) / 2)),
          ω (fderiv ℝ u z stdComplexLineReal) (fderiv ℝ u z stdComplexLineImag)) +
        smoothTransition (R - 1) * (∫ t in (0 : ℝ)..1,
          H t (u (Complex.equivRealProdCLM (zero.cylindricalEndLift (R + t * Complex.I))))) -
        ∫ z in Complex.equivRealProdCLM.symm ⁻¹'
          (Metric.closedBall 0 ρ \ Metric.ball 0 (Real.exp (-(2 * π * R)) / 2)),
          ω.hamiltonianCurvature
            (fun z x ↦ positivePlanePerturbation H (Complex.equivRealProdCLM.symm z) x 1)
            (fun z x ↦ positivePlanePerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
            z (u z) := by
  have hω := isNondegenerate_constSmooth ω
  simpa only [floerEnergyDensity_constSmooth, hamiltonianCurvature_constSmooth,
    eval₂_constSmooth_mfderiv_stdComplexLine] using
    hω.integral_floerEnergyDensity_positivePlanePerturbation_closedBall_sdiff_ball
      hH (contMDiff_prod_modelWithCornersSelf_iff.2 hHs.contMDiff)
      (contMDiffOn_iff_contDiffOn.mpr hu) hR hρ

/-- *The energy bound on annuli of the positive plane.* If $`|H| \le B`, then for every $`R \ge 1`
and $`\rho \ge \exp (-2\pi) / 2` the Floer energy over the annulus
$`\exp(-2\pi R) / 2 \le \|w\| \le \rho` differs from the symplectic area plus the Hamiltonian
boundary term by at most {lean}`B`, uniformly in {lean}`R` and {lean}`ρ`. -/
theorem abs_integral_floerEnergyDensity_positivePlanePerturbation_closedBall_sdiff_ball_sub_le
    (ω : SymplecticForm V) (hH : Periodic H 1) (hHs : ContDiff ℝ 1 (uncurry H)) {B : ℝ}
    (hB : ∀ t x, |H t x| ≤ B) {u : ℝ × ℝ → V}
    (hu : ContDiffOn ℝ 1 u {z | Complex.equivRealProdCLM.symm z ≠ 0}) {R ρ : ℝ} (hR : 1 ≤ R)
    (hρ : Real.exp (-(2 * π)) / 2 ≤ ρ) :
    |(∫ z in Complex.equivRealProdCLM.symm ⁻¹'
        (Metric.closedBall 0 ρ \ Metric.ball 0 (Real.exp (-(2 * π * R)) / 2)),
        ω.floerEnergyDensity
          (fun z x ↦ positivePlanePerturbation H (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ positivePlanePerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
          u z) -
      (∫ z in Complex.equivRealProdCLM.symm ⁻¹'
          (Metric.closedBall 0 ρ \ Metric.ball 0 (Real.exp (-(2 * π * R)) / 2)),
          ω (fderiv ℝ u z stdComplexLineReal) (fderiv ℝ u z stdComplexLineImag)) -
        smoothTransition (R - 1) * (∫ t in (0 : ℝ)..1,
          H t (u (Complex.equivRealProdCLM (zero.cylindricalEndLift (R + t * Complex.I)))))| ≤
      B := by
  have hω := isNondegenerate_constSmooth ω
  simpa only [floerEnergyDensity_constSmooth, eval₂_constSmooth_mfderiv_stdComplexLine] using
    hω.abs_integral_floerEnergyDensity_positivePlanePerturbation_closedBall_sdiff_ball_sub_le
      hH (contMDiff_prod_modelWithCornersSelf_iff.2 hHs.contMDiff) hB
      (contMDiffOn_iff_contDiffOn.mpr hu) hR hρ

/-- *The integrated curvature of the output-capping family is bounded uniformly in the neck length.*
Plumb the output end of the pair of pants with period-one $`C^1` Hamiltonians {lean}`Ha` into the
input end of the positive plane with Hamiltonian {lean}`Ha inf`, along a neck of length $`L > 4`. If
$`|\operatorname{Ha}(r)| \le \operatorname{Ba}(r)`, then for every map {lean}`u` into the target the
integral of $`|R_K(z, u(z))|` over the plane is at most {lean}`∑ r, Ba r + Ba inf`, which does not
depend on {lean}`L`. -/
theorem lintegral_enorm_hamiltonianCurvature_plumbedPerturbation_single_zero_le
    (ω : SymplecticForm V) {Ha : Puncture → ℝ → V → ℝ} (hHa : ∀ r, Periodic (Ha r) 1)
    (hHas : ∀ r, ContDiff ℝ 1 (uncurry (Ha r))) (hL : 4 < L) {Ba : Puncture → ℝ}
    (hBa : ∀ r t x, |Ha r t x| ≤ Ba r) (u : ℝ × ℝ → V) :
    ∫⁻ z, ‖ω.hamiltonianCurvature
        (fun z x ↦ plumbedPerturbation Ha (Pi.single zero (Ha inf)) zero L
          (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ plumbedPerturbation Ha (Pi.single zero (Ha inf)) zero L
          (Complex.equivRealProdCLM.symm z) x Complex.I)
        z (u z)‖ₑ ≤ ∑ r, ENNReal.ofReal (Ba r) + ENNReal.ofReal (Ba inf) := by
  simpa using
    ω.constSmooth.lintegral_enorm_hamiltonianCurvature_plumbedPerturbation_single_zero_le hHa
      (fun r ↦ contMDiff_prod_modelWithCornersSelf_iff.2 (hHas r).contMDiff) hL hBa u

/-! ### The capped datum read through the plumbing chart -/

section PlumbingChart

open _root_.Complex (equivRealProdCLM I)
open TauCeti.Complex (equivRealProdCLM_symm_realChart realChart_injective)

omit [FiniteDimensional ℝ V] in
/-- At the image under $`\psi_L` of a point of the inserted plane outside the circle
$`s_{\infty} = -L/2`, the capped datum is differentiable in the target point. -/
private theorem differentiableAt_plumbedPerturbation_single_inf_realChart (hq : q ≠ inf)
    (hHb : ∀ r, Periodic (Hb r) 1) (hHbs : ∀ r, ContDiff ℝ 1 (uncurry (Hb r))) (hL : 4 < L)
    {w : ℝ × ℝ}
    (hwL : inf.endSign * (inf.endCoord (equivRealProdCLM.symm w)).re ≤ L / 2) (x : V) (v : ℂ) :
    DifferentiableAt ℝ (fun y ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q L
      (equivRealProdCLM.symm (realChart (q.plumbingMap L) w)) y v) x := by
  have h := (contDiffAt_uncurry_plumbedPerturbation_single_inf (n := 1) hq hHb hHbs hL
    (y := realChart (q.plumbingMap L) w)
    (equivRealProdCLM_symm_realChart_plumbingMap_eq_endCenter_or hq (by linarith) hwL)
    x v).differentiableAt one_ne_zero
  exact h.comp x ((differentiableAt_const _).prodMk differentiableAt_id)

/-- *The inserted plane solves its Floer equation.* Let {lean}`u` solve the Floer equation
$`(du - X_K)^{0,1} = 0` of the capping datum $`K` of the finite end {lean}`q` with neck length
$`L > 4` at the image $`\psi_L(w)` of a point {lean}`w` of the inserted plane outside the circle
$`s_{\infty} = -L/2` of its end, where $`\psi_L` is the plumbing chart of the end {lean}`q`. Then
$`u \circ \psi_L` solves the Floer equation of the negative plane datum of {lean}`Hb q` at
{lean}`w`, for the same almost complex structure, because the plumbing map is holomorphic. This
includes the pole $`0` of the plane and the point $`1`, which the capping fills in. -/
theorem isComplexLinearMap_perturbedFDeriv_comp_realChart_plumbingMap_single_inf
    (ω : SymplecticForm V) (hq : q ≠ inf) (hHb : ∀ r, Periodic (Hb r) 1)
    (hHbs : ∀ r, ContDiff ℝ 1 (uncurry (Hb r))) (hL : 4 < L) {w : ℝ × ℝ}
    (hwL : inf.endSign * (inf.endCoord (equivRealProdCLM.symm w)).re ≤ L / 2) {u : ℝ × ℝ → V}
    (hu : DifferentiableAt ℝ u (realChart (q.plumbingMap L) w)) {J : AlmostComplexStructure V}
    (h : IsComplexLinearMap (AlmostComplexStructure.product ℝ) J (ω.perturbedFDeriv
      (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q L
        (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q L
        (equivRealProdCLM.symm z) x I)
      u (realChart (q.plumbingMap L) w) : ℝ × ℝ →ₗ[ℝ] V)) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ) J (ω.perturbedFDeriv
      (fun z x ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm z) x I)
      (u ∘ realChart (q.plumbingMap L)) w : ℝ × ℝ →ₗ[ℝ] V) := by
  have htgt (v : ℂ) := differentiableAt_plumbedPerturbation_single_inf_realChart hq hHb hHbs hL
    hwL (u (realChart (q.plumbingMap L) w)) v
  have h' := ω.isComplexLinearMap_perturbedFDeriv_perturbationPullback
    ((contDiff_realChart_plumbingMap q L (n := 1)).differentiable one_ne_zero w) hu (htgt 1)
    (htgt I) (isComplexLinearMap_fderiv_realChart (q.hasDerivAt_plumbingMap L _)) h
  -- The pulled-back datum is the negative plane datum.
  rwa [ω.perturbedFDeriv_congr
    (Ks' := fun z x ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm z) x 1)
    (Kt' := fun z x ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm z) x I) _
    (funext fun x ↦ by
      rw [perturbationPullback_realChart_plumbedPerturbation_single_inf hq hL hwL,
        equivRealProdCLM_symm_stdComplexLineReal])
    (funext fun x ↦ by
      rw [perturbationPullback_realChart_plumbedPerturbation_single_inf hq hL hwL,
        equivRealProdCLM_symm_stdComplexLineImag])] at h'

/-- *The energy along the plumbing chart of the capping family.* On a measurable set {lean}`B` of
the inserted plane outside the circle $`s_{\infty} = -L/2` of its end, which may contain the pole
$`0` and the point $`1`, the energy of a map {lean}`u` over $`\psi_L(B)` for the capping datum of
the finite end {lean}`q` with neck length $`L > 4` is the energy of $`u \circ \psi_L` over {lean}`B`
for the negative plane datum of {lean}`Hb q`, where $`\psi_L` is the plumbing chart of the end
{lean}`q`. Here {lean}`u` is differentiable on the capped plane: at the capped puncture $`c_q` and
on $`\mathbb{C} \setminus \{0, 1\}`. -/
theorem integral_floerEnergyDensity_image_plumbingMap_single_inf (ω : SymplecticForm V)
    (hq : q ≠ inf) (hHb : ∀ r, Periodic (Hb r) 1) (hHbs : ∀ r, ContDiff ℝ 1 (uncurry (Hb r)))
    (hL : 4 < L) {B : Set (ℝ × ℝ)} (hBm : MeasurableSet B)
    (hB : ∀ w ∈ B, inf.endSign * (inf.endCoord (equivRealProdCLM.symm w)).re ≤ L / 2)
    {u : ℝ × ℝ → V} (hu : DifferentiableOn ℝ u {z | equivRealProdCLM.symm z = q.endCenter ∨
      equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1}) :
    ∫ z in realChart (q.plumbingMap L) '' B, ω.floerEnergyDensity
        (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q L
          (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q L
          (equivRealProdCLM.symm z) x I) u z =
      ∫ w in B, ω.floerEnergyDensity
        (fun z x ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm z) x I)
        (u ∘ realChart (q.plumbingMap L)) w := by
  set P : Set (ℝ × ℝ) := {z | equivRealProdCLM.symm z = q.endCenter ∨
    equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1}
  have hpb (v : ℂ) {w : ℝ × ℝ} (hw : w ∈ B) (a : ℝ × ℝ) (ha : equivRealProdCLM.symm a = v) :
      perturbationPullback (realChart (q.plumbingMap L))
          (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q L
            (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q L
            (equivRealProdCLM.symm z) x I) a w =
        fun x ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm w) x v :=
    funext fun x ↦ by
      rw [perturbationPullback_realChart_plumbedPerturbation_single_inf hq hL (hB w hw), ha]
  have hψ {w : ℝ × ℝ} (hw : w ∈ B) : realChart (q.plumbingMap L) w ∈ P :=
    equivRealProdCLM_symm_realChart_plumbingMap_eq_endCenter_or hq (by linarith) (hB w hw)
  have hP : IsOpen P := isOpen_setOf_eq_endCenter_or_ne_zero_and_ne_one q
  rw [ω.integral_floerEnergyDensity_image hBm
    (realChart_injective (q.plumbingMap_injective _)).injOn
    (fun w _ ↦ (contDiff_realChart_plumbingMap q L (n := 1)).differentiable one_ne_zero w)
    (fun w _ ↦ det_fderiv_realChart_plumbingMap_nonneg q _ w)
    (fun w hw ↦ (hu _ (hψ hw)).differentiableAt (hP.mem_nhds (hψ hw)))
    (fun w hw ↦
      differentiableAt_plumbedPerturbation_single_inf_realChart hq hHb hHbs hL (hB w hw) _ 1)
    fun w hw ↦
      differentiableAt_plumbedPerturbation_single_inf_realChart hq hHb hHbs hL (hB w hw) _ I]
  exact setIntegral_congr_fun hBm fun w hw ↦ ω.floerEnergyDensity_congr_perturbation _
    (hpb 1 hw _ equivRealProdCLM_symm_stdComplexLineReal)
    (hpb I hw _ equivRealProdCLM_symm_stdComplexLineImag)

end PlumbingChart

end TauCeti.SymplecticForm
