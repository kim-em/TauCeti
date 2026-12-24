/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Action
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.MovingEnds
import TauCeti.Geometry.Symplectic.Area.ThricePuncturedSphere
import TauCeti.Geometry.Manifold.ContMDiff.Prod
import TauCeti.Topology.Separation.Basic
import TauCeti.MeasureTheory.Measure.Lebesgue.Complex
import scripts.DocRoles

set_option doc.verso true

/-!
# The energy of a sphere with moving input ends in terms of the actions of its ends

The associativity of the pair-of-pants product compares the two products $`(x_1 x_2) x_3` and
$`x_1 (x_2 x_3)` through a family of four-punctured spheres whose input ends sit at moving punctures
of $`\mathbb{C}`. An input end $`i` has a center $`c(i)`, a nonzero scale $`a(i)` and the end lift
$`\varphi_i(z) = c i + a i \varphi_0(z)`, and the output end at $`\infty` keeps the end lift
$`\varphi_{\infty}`; the sphere carries the datum $`K` =
{name}`TauCeti.Floer.puncturedSpherePerturbation` of $`c`, $`a`, $`H` and $`Hout`, which is
$`H_i(t) dt` far out on the input end $`i` and $`\mathrm{Hout}(t)\,dt` far out on the output end.
Suppose the discs $`\|w - c i\| < \|a i\| / 2` are pairwise disjoint and lie in the disc
$`\|w\| \le 2 \exp (2\pi)`.

For a map $`u` into a symplectic vector space $`(V, \omega)`, write
$`\mathcal{l}_i(R)(t) = u(\varphi_i(R + i t))` and
$`\mathcal{l}_{\infty}(R)(t) = u(\varphi_{\infty}(-R + i t))` for its loops along the boundary
circles of the truncation $`\Sigma_R`
({name}`TauCeti.ThricePuncturedSphere.puncturedSphereTruncation`). This file rewrites the energy
identity of {module}`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.MovingEnds.Truncation`
with the Hamiltonian actions $`A_H(x) = a(x) + \int_0^1 H(t, x(t))\,dt`
({name}`TauCeti.SymplecticForm.hamiltonianAction`):

$`\int_{\Sigma_R} E = \sum_i A_{H_i}(\ell_i(R)) - A_{\mathrm{Hout}}(\ell_{\infty}(R)) - \int_{\Sigma_R} R_K(u)`

for $`R \ge 2` and $`u` of class $`C^2` near $`\Sigma_R`
({forward (full := TauCeti.SymplecticForm.integral_floerEnergyDensity_puncturedSpherePerturbation_truncation_eq_sum_hamiltonianAction)}`integral_floerEnergyDensity_puncturedSpherePerturbation_truncation_eq_sum_hamiltonianAction`,
in the namespace {name}`TauCeti.SymplecticForm`). The symplectic area over $`\Sigma_R`, a disc with
holes, is the sum of the loop areas of the input loops minus that of the output loop by Stokes'
formula
({name (full := TauCeti.SymplecticForm.integral_fderiv_apply_closedBall_sdiff_iUnion_ball_eq_sum_loopArea_sub)}`SymplecticForm.integral_fderiv_apply_closedBall_sdiff_iUnion_ball_eq_sum_loopArea_sub`),
and the cutoff $`\beta(R - 1)` of the Hamiltonian terms is $`1` for $`R \ge 2`.

If $`|H_i| \le B_i` and $`|\mathrm{Hout}| \le \mathrm{Bout}`, the energy over $`\Sigma_R` therefore
differs from $`\sum_i A_{H_i}(\ell_i(R)) - A_{\mathrm{Hout}}(\ell_{\infty}(R))` by at most
$`\sum_i B_i + \mathrm{Bout}`, uniformly in $`R` and in the configuration of the input ends
({forward (full := TauCeti.SymplecticForm.abs_integral_floerEnergyDensity_puncturedSpherePerturbation_truncation_sub_sum_le)}`abs_integral_floerEnergyDensity_puncturedSpherePerturbation_truncation_sub_sum_le`,
in the same namespace). For a solution of the Floer equation with tame almost complex structures the
energy density is nonnegative, which gives the action bound

$`A_{\mathrm{Hout}}(\ell_{\infty}(R)) \le \sum_i A_{H_i}(\ell_i(R)) + \left(\sum_i B_i + \mathrm{Bout}\right)`

on every truncation
({forward (full := TauCeti.SymplecticForm.hamiltonianAction_le_sum_add_sum_add_of_puncturedSpherePerturbation)}`SymplecticForm.hamiltonianAction_le_sum_add_sum_add_of_puncturedSpherePerturbation`),
and its limit $`a_{\infty} \le \sum_i a_i + \left(\sum_i B_i + \mathrm{Bout}\right)` when the
actions of the end loops converge to $`a_i` and $`a_{\infty}`
({forward (full := TauCeti.SymplecticForm.le_sum_add_sum_add_of_tendsto_hamiltonianAction_puncturedSpherePerturbation)}`le_sum_add_sum_add_of_tendsto_hamiltonianAction_puncturedSpherePerturbation`,
in the same namespace). This is the potential bound that the counts of such solutions need as the
coefficients of a kernel of completed Novikov combinations, as for the pair of pants
({name (scope := "TauCeti.Geometry.Symplectic.Floer.PairOfPants.Action")}`TauCeti.SymplecticForm.le_add_add_sum_of_tendsto_hamiltonianAction`).

For a solution on the whole sphere minus its punctures, the points of the plane other than the
centers $`c(i)`, the energy is then

$`E(u) = \sum_i a_i - a_{\infty} - \int R_K(u)`

({forward (full := TauCeti.SymplecticForm.lintegral_floerEnergyDensity_puncturedSpherePerturbation_eq)}`SymplecticForm.lintegral_floerEnergyDensity_puncturedSpherePerturbation_eq`):
the truncations exhaust the sphere minus its punctures, the energy over them converges to the energy
by monotone convergence, and the curvature is integrable. In particular
$`E(u) \le \sum_i a_i - a_{\infty} + \left(\sum_i B_i + \mathrm{Bout}\right)`
({forward (full := TauCeti.SymplecticForm.lintegral_floerEnergyDensity_puncturedSpherePerturbation_le)}`SymplecticForm.lintegral_floerEnergyDensity_puncturedSpherePerturbation_le`).
These are the energy identity and energy bound $`E = A_1 + A_2 + A_3 - A_0 - \int R_K` of the
associativity family on its part $`0 \le \tau \le 1`, where its datum is that of the moving input
ends
({name (scope := "TauCeti.Geometry.Symplectic.Floer.PairOfPants.Associativity")}`TauCeti.Floer.associativityPerturbation_of_mem_Icc`),
for a vector space target, on which every sphere has zero area.

## References

* M. Schwarz, _Cohomology operations from S¹-cobordisms in Floer homology_, PhD thesis,
  ETH Zürich (1995), on the energy estimate for operations on punctured spheres.
* D. McDuff and D. Salamon, _J-holomorphic curves and symplectic topology_, Section 8.1, on the
  energy identity for Hamiltonian perturbations on punctured surfaces.
-/

public section

open Set Real Function MeasureTheory Filter TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped Topology

namespace TauCeti.SymplecticForm

open Floer

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ι : Type*} [Fintype ι] {c a : ι → ℂ} {H : ι → ℝ → V → ℝ} {Hout : ℝ → V → ℝ}

/-- *Stokes' formula on the truncated sphere with moving input ends, in real coordinates.* For a map
{lean}`u` which is $`C^2` on an open set containing the truncation $`\Sigma_R`, $`R \ge 1`, the
symplectic area of {lean}`u` over $`\Sigma_R` is the sum of the loop areas of the input end loops
minus the loop area of the output end loop. -/
private theorem integral_symplecticForm_fderiv_puncturedSphereTruncation (ω : SymplecticForm V)
    (ha : ∀ i, a i ≠ 0) (hsep : Pairwise fun i j => ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π)) {u : ℝ × ℝ → V} {R : ℝ}
    {U : Set (ℝ × ℝ)} (hUo : IsOpen U)
    (hTU : Complex.equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation c a R ⊆ U)
    (hu : ContDiffOn ℝ 2 u U) (hR : 1 ≤ R) :
    ∫ z in Complex.equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation c a R,
        ω (fderiv ℝ u z stdComplexLineReal) (fderiv ℝ u z stdComplexLineImag) =
      ∑ i, ω.loopArea (fun t ↦ u (Complex.equivRealProdCLM
          (c i + a i * zero.cylindricalEndLift (↑R + ↑t * Complex.I)))) -
        ω.loopArea (fun t ↦ u (Complex.equivRealProdCLM
          (inf.cylindricalEndLift (↑(-R) + ↑t * Complex.I)))) := by
  have h := ω.integral_fderiv_apply_closedBall_sdiff_iUnion_ball_eq_sum_loopArea_sub ha hsep hout
    (u := u ∘ Complex.equivRealProdCLM) hR fun w hw ↦ by
      rw [closedBall_sdiff_iUnion_ball_eq_puncturedSphereTruncation] at hw
      have hwU : Complex.equivRealProdCLM w ∈ U :=
        hTU (by rwa [mem_preimage, ContinuousLinearEquiv.symm_apply_apply])
      exact (hu.contDiffAt (hUo.mem_nhds hwU)).comp w
        Complex.equivRealProdCLM.contDiff.contDiffAt
  rw [closedBall_sdiff_iUnion_ball_eq_puncturedSphereTruncation] at h
  simp only [Function.comp_apply, ContinuousLinearEquiv.comp_right_fderiv,
    ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, equivRealProdCLM_one,
    equivRealProdCLM_I] at h
  rw [Complex.setIntegral_preimage_equivRealProdCLM_symm, Complex.ofReal_neg, ← h]

/-- *The energy identity on the truncated sphere with moving input ends, in terms of actions.* Let
$`K` be the datum {lean}`puncturedSpherePerturbation c a H Hout` of input ends with centers $`c(i)`,
nonzero scales $`a(i)` and period-one $`C^1` Hamiltonians $`H(i)`, and of the output end at
$`\infty` with the period-one $`C^1` Hamiltonian {lean}`Hout`, with components $`K_s(z) = K(z)(1)`
and $`K_t(z) = K(z)(i)` in the global coordinate $`z = s + i t` of $`\mathbb{C}`. Suppose the discs
$`\|w - c i\| < \|a i\| / 2` are pairwise disjoint and lie in the disc $`\|w\| \le 2 \exp (2\pi)`.
For a map {lean}`u` which is $`C^2` on an open set containing the truncation $`\Sigma_R`,
$`R \ge 2`, the Floer energy over $`\Sigma_R` is the sum of the Hamiltonian actions of the input
loops $`\mathcal{l}_i(t) = u(c i + a i \varphi_0(R + i t))`, minus the action of the output loop
$`\mathcal{l}_{\infty}(t) = u(\varphi_{\infty}(-R + i t))`, minus the integrated curvature:

$`\int_{\Sigma_R} E = \sum_i A_{H_i}(\ell_i) - A_{\mathrm{Hout}}(\ell_{\infty}) - \int_{\Sigma_R} R_K(u)`.
-/
theorem integral_floerEnergyDensity_puncturedSpherePerturbation_truncation_eq_sum_hamiltonianAction
    (ω : SymplecticForm V) (hH : ∀ i, Periodic (H i) 1) (hHs : ∀ i, ContDiff ℝ 1 (uncurry (H i)))
    (hHout : Periodic Hout 1) (hHouts : ContDiff ℝ 1 (uncurry Hout)) (ha : ∀ i, a i ≠ 0)
    (hsep : Pairwise fun i j => ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π)) {u : ℝ × ℝ → V} {R : ℝ}
    {U : Set (ℝ × ℝ)} (hUo : IsOpen U)
    (hTU : Complex.equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation c a R ⊆ U)
    (hu : ContDiffOn ℝ 2 u U) (hR : 2 ≤ R) :
    ∫ z in Complex.equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation c a R, ω.floerEnergyDensity
        (fun z x ↦ puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z) x
          Complex.I) u z =
      (∑ i, ω.hamiltonianAction (H i) (fun t ↦ u (Complex.equivRealProdCLM
          (c i + a i * zero.cylindricalEndLift (↑R + ↑t * Complex.I))))) -
        ω.hamiltonianAction Hout (fun t ↦ u (Complex.equivRealProdCLM
          (inf.cylindricalEndLift (↑(-R) + ↑t * Complex.I)))) -
        ∫ z in Complex.equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation c a R,
          ω.hamiltonianCurvature
            (fun z x ↦ puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z) x 1)
            (fun z x ↦ puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z) x
              Complex.I) z (u z) := by
  rw [integral_floerEnergyDensity_puncturedSpherePerturbation_truncation ω hH hHs hHout hHouts ha
      hsep hout hUo hTU (hu.of_le one_le_two) (by linarith),
    integral_symplecticForm_fderiv_puncturedSphereTruncation ω ha hsep hout hUo hTU hu
      (by linarith), smoothTransition.one_of_one_le (by linarith : (1 : ℝ) ≤ R - 1), one_mul]
  simp only [hamiltonianAction_def, Finset.sum_add_distrib]
  ring

/-- *The energy and the actions on a truncated sphere with moving input ends.* Under the hypotheses
of
{name}`integral_floerEnergyDensity_puncturedSpherePerturbation_truncation_eq_sum_hamiltonianAction`,
if the Hamiltonians are bounded, $`|H i| \le B i` and $`|\mathrm{Hout}| \le \mathrm{Bout}`, then the
Floer energy over the truncation $`\Sigma_R`, $`R \ge 2`, differs from
$`\sum_i A_{H_i}(\ell_i) - A_{\mathrm{Hout}}(\ell_{\infty})` by at most {lean}`∑ i, B i + Bout`,
uniformly in {lean}`R` and in the configuration of the input ends. -/
theorem abs_integral_floerEnergyDensity_puncturedSpherePerturbation_truncation_sub_sum_le
    (ω : SymplecticForm V) (hH : ∀ i, Periodic (H i) 1) (hHs : ∀ i, ContDiff ℝ 1 (uncurry (H i)))
    (hHout : Periodic Hout 1) (hHouts : ContDiff ℝ 1 (uncurry Hout)) (ha : ∀ i, a i ≠ 0)
    (hsep : Pairwise fun i j => ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π)) {B : ι → ℝ} {Bout : ℝ}
    (hB : ∀ i t x, |H i t x| ≤ B i) (hBout : ∀ t x, |Hout t x| ≤ Bout) {u : ℝ × ℝ → V} {R : ℝ}
    {U : Set (ℝ × ℝ)} (hUo : IsOpen U)
    (hTU : Complex.equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation c a R ⊆ U)
    (hu : ContDiffOn ℝ 2 u U) (hR : 2 ≤ R) :
    |(∫ z in Complex.equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation c a R,
        ω.floerEnergyDensity
          (fun z x ↦ puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z) x
            Complex.I) u z) -
      ((∑ i, ω.hamiltonianAction (H i) (fun t ↦ u (Complex.equivRealProdCLM
          (c i + a i * zero.cylindricalEndLift (↑R + ↑t * Complex.I))))) -
        ω.hamiltonianAction Hout (fun t ↦ u (Complex.equivRealProdCLM
          (inf.cylindricalEndLift (↑(-R) + ↑t * Complex.I)))))| ≤ ∑ i, B i + Bout := by
  have h := ω.abs_integral_floerEnergyDensity_puncturedSpherePerturbation_truncation_sub_le hH hHs
    hHout hHouts ha hsep hout hB hBout hUo hTU (hu.of_le one_le_two) (by linarith)
  rw [integral_symplecticForm_fderiv_puncturedSphereTruncation ω ha hsep hout hUo hTU hu
      (by linarith), smoothTransition.one_of_one_le (by linarith : (1 : ℝ) ≤ R - 1), one_mul] at h
  convert h using 2
  simp only [hamiltonianAction_def, Finset.sum_add_distrib]
  ring

/-- *The action bound on a truncated sphere with moving input ends.* Under the hypotheses of
{name}`SymplecticForm.abs_integral_floerEnergyDensity_puncturedSpherePerturbation_truncation_sub_sum_le`,
let {lean}`u` solve the Floer equation $`(du - X_K)^{0,1} = 0` on the truncation $`\Sigma_R`,
$`R \ge 2`, for almost complex structures $`J(z)` tamed by {lean}`ω`. Then the action of the output
loop $`\mathcal{l}_{\infty}(t) = u(\varphi_{\infty}(-R + i t))` is at most the sum of the actions of
the input loops $`\mathcal{l}_i(t) = u(c i + a i \varphi_0(R + i t))` plus {lean}`∑ i, B i + Bout`:

$`A_{\mathrm{Hout}}(\ell_{\infty}) \le \sum_i A_{H_i}(\ell_i) + \left(\sum_i B(i) + \mathrm{Bout}\right)`.

The bound does not depend on {lean}`R` or on the configuration of the input ends, and no convergence
of the actions as $`R \to \infty` is assumed. -/
theorem hamiltonianAction_le_sum_add_sum_add_of_puncturedSpherePerturbation
    (ω : SymplecticForm V) (hH : ∀ i, Periodic (H i) 1) (hHs : ∀ i, ContDiff ℝ 1 (uncurry (H i)))
    (hHout : Periodic Hout 1) (hHouts : ContDiff ℝ 1 (uncurry Hout)) (ha : ∀ i, a i ≠ 0)
    (hsep : Pairwise fun i j => ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π)) {B : ι → ℝ} {Bout : ℝ}
    (hB : ∀ i t x, |H i t x| ≤ B i) (hBout : ∀ t x, |Hout t x| ≤ Bout) {u : ℝ × ℝ → V} {R : ℝ}
    {U : Set (ℝ × ℝ)} (hUo : IsOpen U)
    (hTU : Complex.equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation c a R ⊆ U)
    (hu : ContDiffOn ℝ 2 u U) (hR : 2 ≤ R) {J : ℝ × ℝ → AlmostComplexStructure V}
    (hJ : ∀ z ∈ Complex.equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation c a R,
      ω.Tames (J z))
    (hfloer : ∀ z ∈ Complex.equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation c a R,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
        (ω.perturbedFDeriv
          (fun z x ↦ puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z) x
            Complex.I) u z : ℝ × ℝ →ₗ[ℝ] V)) :
    ω.hamiltonianAction Hout (fun t ↦ u (Complex.equivRealProdCLM
        (inf.cylindricalEndLift (↑(-R) + ↑t * Complex.I)))) ≤
      (∑ i, ω.hamiltonianAction (H i) (fun t ↦ u (Complex.equivRealProdCLM
          (c i + a i * zero.cylindricalEndLift (↑R + ↑t * Complex.I))))) +
        (∑ i, B i + Bout) := by
  -- The energy over `Σ_R` is nonnegative.
  have hE := setIntegral_nonneg (μ := volume)
    (isCompact_preimage_puncturedSphereTruncation c a R).isClosed.measurableSet fun z hz ↦
      ω.floerEnergyDensity_nonneg (hJ z hz) (hfloer z hz)
  have h := (abs_le.1
    (abs_integral_floerEnergyDensity_puncturedSpherePerturbation_truncation_sub_sum_le ω hH hHs
      hHout hHouts ha hsep hout hB hBout hUo hTU hu hR)).2
  linarith

/-- *The action bound for a sphere with moving input ends.* Let {lean}`u` be a map which is $`C^2`
on the sphere minus its punctures, the points of the plane other than the centers $`c(i)`, and
solves the Floer equation $`(du - X_K)^{0,1} = 0` there for almost complex structures $`J(z)` tamed
by {lean}`ω`, under the hypotheses of
{name}`SymplecticForm.abs_integral_floerEnergyDensity_puncturedSpherePerturbation_truncation_sub_sum_le`
on the Hamiltonians and the configuration. If the actions of the input loops
$`\mathcal{l}_i(R)(t) = u(c i + a i \varphi_0(R + i t))` converge to $`a'(i)` and the actions of the
output loops $`\mathcal{l}_{\infty}(R)(t) = u(\varphi_{\infty}(-R + i t))` converge to {lean}`aout`
as $`R \to \infty`, then

{lean}`aout ≤ ∑ i, a' i + (∑ i, B i + Bout)`.

This is the limit $`R \to \infty` of
{name}`SymplecticForm.hamiltonianAction_le_sum_add_sum_add_of_puncturedSpherePerturbation`. -/
theorem le_sum_add_sum_add_of_tendsto_hamiltonianAction_puncturedSpherePerturbation
    (ω : SymplecticForm V) (hH : ∀ i, Periodic (H i) 1) (hHs : ∀ i, ContDiff ℝ 1 (uncurry (H i)))
    (hHout : Periodic Hout 1) (hHouts : ContDiff ℝ 1 (uncurry Hout)) (ha : ∀ i, a i ≠ 0)
    (hsep : Pairwise fun i j => ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π)) {B : ι → ℝ} {Bout : ℝ}
    (hB : ∀ i t x, |H i t x| ≤ B i) (hBout : ∀ t x, |Hout t x| ≤ Bout) {u : ℝ × ℝ → V}
    (hu : ContDiffOn ℝ 2 u {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i})
    {J : ℝ × ℝ → AlmostComplexStructure V}
    (hJ : ∀ z ∈ {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}, ω.Tames (J z))
    (hfloer : ∀ z ∈ {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i},
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
        (ω.perturbedFDeriv
          (fun z x ↦ puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z) x
            Complex.I) u z : ℝ × ℝ →ₗ[ℝ] V))
    {a' : ι → ℝ} {aout : ℝ}
    (ha' : ∀ i, Tendsto (fun R : ℝ ↦ ω.hamiltonianAction (H i) (fun t ↦ u (Complex.equivRealProdCLM
      (c i + a i * zero.cylindricalEndLift (↑R + ↑t * Complex.I))))) atTop (𝓝 (a' i)))
    (haout : Tendsto (fun R : ℝ ↦ ω.hamiltonianAction Hout (fun t ↦ u (Complex.equivRealProdCLM
      (inf.cylindricalEndLift (↑(-R) + ↑t * Complex.I))))) atTop (𝓝 aout)) :
    aout ≤ ∑ i, a' i + (∑ i, B i + Bout) := by
  have hTS := preimage_puncturedSphereTruncation_subset (c := c) ha
  exact le_of_tendsto_of_tendsto haout
    ((tendsto_finsetSum _ fun i _ ↦ ha' i).add_const _) <| eventually_atTop.2
      ⟨2, fun R hR ↦ hamiltonianAction_le_sum_add_sum_add_of_puncturedSpherePerturbation ω hH hHs
        hHout hHouts ha hsep hout hB hBout
        (isOpen_forall_ne Complex.equivRealProdCLM.symm.continuous) (hTS R) hu hR
        (fun z hz ↦ hJ z (hTS R hz)) fun z hz ↦ hfloer z (hTS R hz)⟩

/-- The energy of a solution over the truncations $`\Sigma_R` of the sphere with moving input ends
converges to its energy over the sphere minus its punctures, by monotone convergence. Over each
$`\Sigma_R` it is the real energy integral, the energy density being nonnegative and integrable
there. -/
private theorem tendsto_ofReal_integral_floerEnergyDensity_puncturedSphereTruncation
    (ω : SymplecticForm V) (hH : ∀ i, Periodic (H i) 1) (hHs : ∀ i, ContDiff ℝ 1 (uncurry (H i)))
    (hHout : Periodic Hout 1) (hHouts : ContDiff ℝ 1 (uncurry Hout)) (ha : ∀ i, a i ≠ 0)
    {u : ℝ × ℝ → V}
    (hu : ContDiffOn ℝ 1 u {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i})
    (he : ∀ z ∈ {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i},
      0 ≤ ω.floerEnergyDensity
        (fun z x ↦ puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z) x
          Complex.I) u z) :
    Tendsto (fun R : ℝ ↦ ENNReal.ofReal
        (∫ z in Complex.equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation c a R,
          ω.floerEnergyDensity
            (fun z x ↦ puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z) x 1)
            (fun z x ↦ puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z) x
              Complex.I) u z)) atTop
      (𝓝 (∫⁻ z in {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}, ENNReal.ofReal
        (ω.floerEnergyDensity
          (fun z x ↦ puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z) x
            Complex.I) u z))) := by
  have hTsub := preimage_puncturedSphereTruncation_subset (c := c) ha
  refine (tendsto_setLIntegral_puncturedSphereTruncation ha volume _).congr fun R ↦ ?_
  have hTm := (isCompact_preimage_puncturedSphereTruncation c a R).isClosed.measurableSet
  rw [ofReal_integral_eq_lintegral_ofReal
    (ω.integrableOn_floerEnergyDensity_puncturedSpherePerturbation_truncation hH hHs hHout hHouts
      (isOpen_forall_ne Complex.equivRealProdCLM.symm.continuous) (hTsub R) hu)
    ((ae_restrict_iff' hTm).2 (Eventually.of_forall fun z hz ↦ he z (hTsub R hz)))]

/-- *The energy of a sphere with moving input ends.* Let {lean}`u` be a map which is $`C^2` on the
sphere minus its punctures, the points of the plane other than the centers $`c(i)`, and solves the
Floer equation $`(du - X_K)^{0,1} = 0` there for almost complex structures $`J(z)` tamed by
{lean}`ω`, under the hypotheses of
{name}`SymplecticForm.abs_integral_floerEnergyDensity_puncturedSpherePerturbation_truncation_sub_sum_le`
on the Hamiltonians and the configuration. If the actions of the input loops
$`\mathcal{l}_i(R)(t) = u(c i + a i \varphi_0(R + i t))` converge to $`a'(i)` and the actions of the
output loops $`\mathcal{l}_{\infty}(R)(t) = u(\varphi_{\infty}(-R + i t))` converge to {lean}`aout`
as $`R \to \infty`, then the energy of {lean}`u` is

$`E(u) = \sum_i a'(i) - \mathrm{aout} - \int R_K(u)`,

the curvature being integrable over the sphere minus its punctures. In particular the energy is
finite. -/
theorem lintegral_floerEnergyDensity_puncturedSpherePerturbation_eq (ω : SymplecticForm V)
    (hH : ∀ i, Periodic (H i) 1) (hHs : ∀ i, ContDiff ℝ 1 (uncurry (H i)))
    (hHout : Periodic Hout 1) (hHouts : ContDiff ℝ 1 (uncurry Hout)) (ha : ∀ i, a i ≠ 0)
    (hsep : Pairwise fun i j => ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π)) {B : ι → ℝ} {Bout : ℝ}
    (hB : ∀ i t x, |H i t x| ≤ B i) (hBout : ∀ t x, |Hout t x| ≤ Bout) {u : ℝ × ℝ → V}
    (hu : ContDiffOn ℝ 2 u {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i})
    {J : ℝ × ℝ → AlmostComplexStructure V}
    (hJ : ∀ z ∈ {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}, ω.Tames (J z))
    (hfloer : ∀ z ∈ {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i},
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
        (ω.perturbedFDeriv
          (fun z x ↦ puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z) x
            Complex.I) u z : ℝ × ℝ →ₗ[ℝ] V))
    {a' : ι → ℝ} {aout : ℝ}
    (ha' : ∀ i, Tendsto (fun R : ℝ ↦ ω.hamiltonianAction (H i) (fun t ↦ u (Complex.equivRealProdCLM
      (c i + a i * zero.cylindricalEndLift (↑R + ↑t * Complex.I))))) atTop (𝓝 (a' i)))
    (haout : Tendsto (fun R : ℝ ↦ ω.hamiltonianAction Hout (fun t ↦ u (Complex.equivRealProdCLM
      (inf.cylindricalEndLift (↑(-R) + ↑t * Complex.I))))) atTop (𝓝 aout)) :
    ∫⁻ z in {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}, ENNReal.ofReal
        (ω.floerEnergyDensity
          (fun z x ↦ puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z) x
            Complex.I) u z) =
      ENNReal.ofReal ((∑ i, a' i) - aout -
        ∫ z in {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i},
          ω.hamiltonianCurvature
            (fun z x ↦ puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z) x 1)
            (fun z x ↦ puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z) x
              Complex.I) z (u z)) := by
  set S := {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}
  set T : ℝ → Set (ℝ × ℝ) :=
    fun R ↦ Complex.equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation c a R
  have hSo : IsOpen S := isOpen_forall_ne Complex.equivRealProdCLM.symm.continuous
  have hTm (R : ℝ) : MeasurableSet (T R) :=
    (isCompact_preimage_puncturedSphereTruncation c a R).isClosed.measurableSet
  have hTsub : ∀ R, T R ⊆ S := preimage_puncturedSphereTruncation_subset ha
  have hTS : ⋃ R, T R = S := iUnion_preimage_puncturedSphereTruncation ha
  -- The curvature is integrable over `S`, so its integrals over the truncations converge.
  have hR : IntegrableOn (fun z ↦ ω.hamiltonianCurvature
      (fun z x ↦ puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z) x
        Complex.I) z (u z)) S := by
    simpa only [hamiltonianCurvature_constSmooth] using
      ω.constSmooth.integrableOn_hamiltonianCurvature_puncturedSpherePerturbation hH
        (fun i ↦ contMDiff_prod_modelWithCornersSelf_iff.2 (hHs i).contMDiff) hHout
        (contMDiff_prod_modelWithCornersSelf_iff.2 hHouts.contMDiff) ha hsep hout hB hBout
        hu.continuousOn
  have hRlim : Tendsto (fun R ↦ ∫ z in T R, ω.hamiltonianCurvature
      (fun z x ↦ puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z) x
        Complex.I) z (u z)) atTop (𝓝 (∫ z in S, ω.hamiltonianCurvature
      (fun z x ↦ puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z) x
        Complex.I) z (u z))) := by
    simpa only [hTS] using tendsto_setIntegral_of_monotone hTm
      (fun _ _ h ↦ preimage_mono (puncturedSphereTruncation_mono h)) (hTS ▸ hR)
  -- Both sides of the identity on the truncations converge as `R → ∞`.
  refine tendsto_nhds_unique (tendsto_ofReal_integral_floerEnergyDensity_puncturedSphereTruncation
    ω hH hHs hHout hHouts ha (hu.of_le one_le_two) fun z hz ↦
      ω.floerEnergyDensity_nonneg (hJ z hz) (hfloer z hz)) ?_
  refine (ENNReal.continuous_ofReal.tendsto _).comp
    (((tendsto_finsetSum _ fun i _ ↦ ha' i).sub haout).sub hRlim) |>.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with R hR2
  rw [comp_apply,
    integral_floerEnergyDensity_puncturedSpherePerturbation_truncation_eq_sum_hamiltonianAction
      ω hH hHs hHout hHouts ha hsep hout hSo (hTsub R) hu hR2]

/-- *The energy bound for a sphere with moving input ends.* Under the hypotheses of
{name}`SymplecticForm.lintegral_floerEnergyDensity_puncturedSpherePerturbation_eq`, the energy of
{lean}`u` is at most {lean}`∑ i, a' i - aout + (∑ i, B i + Bout)`. -/
theorem lintegral_floerEnergyDensity_puncturedSpherePerturbation_le (ω : SymplecticForm V)
    (hH : ∀ i, Periodic (H i) 1) (hHs : ∀ i, ContDiff ℝ 1 (uncurry (H i)))
    (hHout : Periodic Hout 1) (hHouts : ContDiff ℝ 1 (uncurry Hout)) (ha : ∀ i, a i ≠ 0)
    (hsep : Pairwise fun i j => ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π)) {B : ι → ℝ} {Bout : ℝ}
    (hB : ∀ i t x, |H i t x| ≤ B i) (hBout : ∀ t x, |Hout t x| ≤ Bout) {u : ℝ × ℝ → V}
    (hu : ContDiffOn ℝ 2 u {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i})
    {J : ℝ × ℝ → AlmostComplexStructure V}
    (hJ : ∀ z ∈ {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}, ω.Tames (J z))
    (hfloer : ∀ z ∈ {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i},
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
        (ω.perturbedFDeriv
          (fun z x ↦ puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z) x
            Complex.I) u z : ℝ × ℝ →ₗ[ℝ] V))
    {a' : ι → ℝ} {aout : ℝ}
    (ha' : ∀ i, Tendsto (fun R : ℝ ↦ ω.hamiltonianAction (H i) (fun t ↦ u (Complex.equivRealProdCLM
      (c i + a i * zero.cylindricalEndLift (↑R + ↑t * Complex.I))))) atTop (𝓝 (a' i)))
    (haout : Tendsto (fun R : ℝ ↦ ω.hamiltonianAction Hout (fun t ↦ u (Complex.equivRealProdCLM
      (inf.cylindricalEndLift (↑(-R) + ↑t * Complex.I))))) atTop (𝓝 aout)) :
    ∫⁻ z in {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}, ENNReal.ofReal
        (ω.floerEnergyDensity
          (fun z x ↦ puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z) x
            Complex.I) u z) ≤
      ENNReal.ofReal ((∑ i, a' i) - aout + (∑ i, B i + Bout)) := by
  have hTsub := preimage_puncturedSphereTruncation_subset (c := c) ha
  -- The energy over each truncation is at most the signed sum of the actions plus the bound.
  refine le_of_tendsto_of_tendsto
    (tendsto_ofReal_integral_floerEnergyDensity_puncturedSphereTruncation ω hH hHs hHout hHouts ha
      (hu.of_le one_le_two) fun z hz ↦ ω.floerEnergyDensity_nonneg (hJ z hz) (hfloer z hz))
    ((ENNReal.continuous_ofReal.tendsto _).comp
      (((tendsto_finsetSum _ fun i _ ↦ ha' i).sub haout).add_const _)) ?_
  filter_upwards [eventually_ge_atTop 2] with R hR2
  have h := (abs_le.1
    (abs_integral_floerEnergyDensity_puncturedSpherePerturbation_truncation_sub_sum_le ω hH hHs
      hHout hHouts ha hsep hout hB hBout
      (isOpen_forall_ne Complex.equivRealProdCLM.symm.continuous) (hTsub R) hu hR2)).2
  exact ENNReal.ofReal_le_ofReal (by linarith)

end TauCeti.SymplecticForm
