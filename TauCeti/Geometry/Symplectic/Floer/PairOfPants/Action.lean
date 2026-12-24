/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Action
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Curvature
import TauCeti.Geometry.Symplectic.Area.ThricePuncturedSphere
import TauCeti.Geometry.Symplectic.Floer.Manifold.Pullback
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.Identity
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import scripts.DocRoles

set_option doc.verso true

/-!
# The energy of a pair of pants in terms of the actions of its ends

Let $`K` be the pair-of-pants perturbation {name}`TauCeti.Floer.pairOfPantsPerturbation` of
period-one Hamiltonians $`H_q` on the three ends of $`S = \mathbb{C} \setminus \{0, 1\}`, with
values in a symplectic vector space $`(V, \omega)`, and let $`u` be a map which is $`C^2` on $`S`.
For a truncation $`S_R` of $`S` ({name}`TauCeti.ThricePuncturedSphere.truncation`), write
$`\mathcal{l}_q(R)` for the loop $`t \mapsto u(\varphi_q(\pm R + i t))` along the boundary circle
$`\pm s = R` of the end $`q`, where $`\varphi_q` is the end lift
{name (full := TauCeti.ThricePuncturedSphere.Puncture.cylindricalEndLift)}`Puncture.cylindricalEndLift`.
This file rewrites the energy identity of
{module}`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Curvature` with Hamiltonian actions
$`A_H(x) = a(x) + \int_0^1 H(t, x(t))\, dt` ({name}`TauCeti.SymplecticForm.hamiltonianAction`):

$`\int_{S_R} E = A_{H_0}(\mathcal{l}_0(R)) + A_{H_1}(\mathcal{l}_1(R)) - A_{H_{\infty}}(\mathcal{l}_{\infty}(R)) - \int_S R_K(u)`

for $`R \ge 2`
({forward (full := TauCeti.SymplecticForm.integral_floerEnergyDensity_pairOfPantsPerturbation_truncation_eq_sum_hamiltonianAction)}`integral_floerEnergyDensity_pairOfPantsPerturbation_truncation_eq_sum_hamiltonianAction`).
The symplectic area over $`S_R` becomes the signed sum of the loop areas of the boundary circles by
Stokes' formula {name}`TauCeti.SymplecticForm.integral_fderiv_apply_truncation`, and the curvature
integral over $`S_R` is the curvature integral over all of $`S`, because the curvature vanishes on
the cylindrical parts $`\pm s > 2` of the ends
({name (full := TauCeti.SymplecticForm.hamiltonianCurvature_pairOfPantsPerturbation_eq_zero_of_two_lt)}`SymplecticForm.hamiltonianCurvature_pairOfPantsPerturbation_eq_zero_of_two_lt`);
no bound on the Hamiltonians is needed for this. If $`|H_q| \le B_q`, then
$`|\int_S R_K| \le B_0 + B_1 + B_{\infty}`, so the energy over $`S_R` differs from the signed sum of
the actions by at most $`B_0 + B_1 + B_{\infty}`, uniformly in $`R`
({forward (full := TauCeti.SymplecticForm.abs_integral_floerEnergyDensity_pairOfPantsPerturbation_truncation_sub_sum_le)}`SymplecticForm.abs_integral_floerEnergyDensity_pairOfPantsPerturbation_truncation_sub_sum_le`).
For a solution of the Floer equation on $`S_R` with tame almost complex structures the energy over
$`S_R` is nonnegative, which gives the action bound
$`A_{H_{\infty}}(\mathcal{l}_{\infty}(R)) \le A_{H_0}(\mathcal{l}_0(R)) + A_{H_1}(\mathcal{l}_1(R)) + B_0 + B_1 + B_{\infty}`
for every $`R \ge 2`
({forward (full := TauCeti.SymplecticForm.hamiltonianAction_le_add_add_sum)}`SymplecticForm.hamiltonianAction_le_add_add_sum`).

For a solution of the Floer equation $`(du - X_K)^{0,1} = 0` with tame almost complex structures
the energy density is nonnegative. If the actions of the three end loops converge to limits $`a_q`
as $`R \to \infty`, then the energy of the solution over all of $`S` is

$`E(u) = a_0 + a_1 - a_{\infty} - \int_S R_K(u)`

({forward (full := TauCeti.SymplecticForm.lintegral_floerEnergyDensity_pairOfPantsPerturbation_eq)}`SymplecticForm.lintegral_floerEnergyDensity_pairOfPantsPerturbation_eq`,
an instance of
{name (full := TauCeti.SymplecticForm.lintegral_floerEnergyDensity_eq_of_eq_smul_endAngularForm)}`SymplecticForm.lintegral_floerEnergyDensity_eq_of_eq_smul_endAngularForm`).
This is the energy identity $`E = A_1 + A_2 - A_0 + \omega(A) - \int R_K` of the pair-of-pants
product for a vector space target, on which every sphere has zero area. If $`|H_q| \le B_q`, the
curvature bound gives the energy bound $`E(u) \le a_0 + a_1 - a_{\infty} + B_0 + B_1 + B_{\infty}`
({forward (full := TauCeti.SymplecticForm.lintegral_floerEnergyDensity_pairOfPantsPerturbation_le)}`SymplecticForm.lintegral_floerEnergyDensity_pairOfPantsPerturbation_le`)
and the action bound $`a_{\infty} \le a_0 + a_1 + B_0 + B_1 + B_{\infty}` for the output, the limit
of the action bounds on the truncations
({forward (full := TauCeti.SymplecticForm.le_add_add_sum_of_tendsto_hamiltonianAction)}`SymplecticForm.le_add_add_sum_of_tendsto_hamiltonianAction`):
the potential bound under which the counts of such solutions form a supported product kernel
({name (scope := "TauCeti.RingTheory.NovikovModule.Bilinear")}`TauCeti.NovikovModule.kernelProduct`).

The constant $`B_0 + B_1 + B_{\infty}` can be replaced by the one-sided constant
$`-\int_0^1 h_0 - \int_0^1 h_1 + \int_0^1 h_{\infty}` for any functions of time, integrable over one
period, with $`h_q \le H_q` on the inputs and $`H_{\infty} \le h_{\infty}` on the output, and then
no bound on $`|H_q|` is needed
({name (full := TauCeti.SymplecticForm.sum_mul_integral_le_setIntegral_hamiltonianCurvature_pairOfPantsPerturbation)}`SymplecticForm.sum_mul_integral_le_setIntegral_hamiltonianCurvature_pairOfPantsPerturbation`).
This gives the action bounds
$`A_{H_{\infty}}(\mathcal{l}_{\infty}(R)) \le A_{H_0}(\mathcal{l}_0(R)) + A_{H_1}(\mathcal{l}_1(R)) - \int_0^1 h_0 - \int_0^1 h_1 + \int_0^1 h_{\infty}`
on each truncation
({forward (full := TauCeti.SymplecticForm.hamiltonianAction_le_add_add_sub_sum)}`SymplecticForm.hamiltonianAction_le_add_add_sub_sum`)
and its limit $`a_{\infty} \le a_0 + a_1 - \int_0^1 h_0 - \int_0^1 h_1 + \int_0^1 h_{\infty}`
({forward (full := TauCeti.SymplecticForm.le_add_add_sub_sum_of_tendsto_hamiltonianAction)}`SymplecticForm.le_add_add_sub_sum_of_tendsto_hamiltonianAction`),
with the corresponding energy bounds. A change of normalization $`H_q \mapsto H_q + c_q(t)`,
$`h_q \mapsto h_q + c_q(t)` changes the actions and the constant by the same amounts
$`\int_0^1 c_q`, so these bounds are invariant under it.

When the pair of pants is a piece of a larger domain, glued along the end $`q`, the map is only
defined on part of that end. Cutting $`S_R` along the circle $`\pm s = c` of the end $`q`,
$`2 \le c \le R`, the energy over the part $`\pm s \le c` of $`S_R` of a map which is $`C^2` only on
the part $`\pm s < c + 1` of $`S` is

$`\sum_{r \ne q} \pm A_{H_r}(\mathcal{l}_r(R)) + \pm A_{H_q}(\mathcal{l}_q(c)) - \int R_K(u)`,

with the curvature integrated over the same part, by
{forward (full := TauCeti.SymplecticForm.integral_floerEnergyDensity_pairOfPantsPerturbation_inter_eq_sum_hamiltonianAction)}`SymplecticForm.integral_floerEnergyDensity_pairOfPantsPerturbation_inter_eq_sum_hamiltonianAction`.
It follows from the identity on $`S_R` for $`u` cut off beyond the circle $`\pm s = c + 3/4`: on the
outer part $`c < \pm s \le R` of the end $`q`, where the perturbation is $`H_q(t) dt`, the energy of
the cut-off map is the change of action from the circle $`\pm s = c` to the circle $`\pm s = R`,
whatever the cut-off map is there.

## References

* D. McDuff and D. Salamon, _J-holomorphic curves and symplectic topology_, Section 8.1, on the
  energy identity for Hamiltonian perturbations.
* M. Schwarz, _Cohomology operations from S¹-cobordisms in Floer homology_, PhD thesis,
  ETH Zürich (1995), on the energy estimate for the pair-of-pants product.
-/

public section

open Set Real Function MeasureTheory Filter TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped Topology

namespace TauCeti

/-- For the constants $`h_q = \mp B_q`, the one-sided constant $`\sum_q \varepsilon_q \int_0^1 h_q`
of the action bounds is $`-(B_0 + B_1 + B_{\infty})`. -/
theorem ThricePuncturedSphere.Puncture.sum_endSign_mul_integral_neg_endSign_mul
    (B : Puncture → ℝ) :
    ∑ q, q.endSign * ∫ _ in (0 : ℝ)..1, -(q.endSign * B q) = -∑ q, B q := by
  simp_rw [intervalIntegral.integral_const, sub_zero, one_smul]
  exact sum_endSign_mul_neg_endSign_mul B

namespace SymplecticForm

open Floer

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {H : Puncture → ℝ → V → ℝ}

/-- Stokes' formula {name}`TauCeti.SymplecticForm.integral_fderiv_apply_truncation` in the real
coordinates $`\mathbb{R} \times \mathbb{R} \simeq \mathbb{C}` of the energy identity. -/
private theorem integral_symplecticForm_fderiv_truncation (ω : SymplecticForm V) {u : ℝ × ℝ → V}
    (hu : ContDiffOn ℝ 2 u {z : ℝ × ℝ | Complex.equivRealProdCLM.symm z ≠ 0 ∧
      Complex.equivRealProdCLM.symm z ≠ 1}) {R : ℝ} (hR : 1 ≤ R) :
    ∫ z in Complex.equivRealProdCLM.symm ⁻¹' truncation R,
        ω (fderiv ℝ u z stdComplexLineReal) (fderiv ℝ u z stdComplexLineImag) =
      ∑ q : Puncture, q.endSign * ω.loopArea (fun t ↦ u (Complex.equivRealProdCLM
        (q.cylindricalEndLift (↑(q.endSign * R) + ↑t * Complex.I)))) := by
  have hv : ContDiffOn ℝ 2 (u ∘ Complex.equivRealProdCLM) {w : ℂ | w ≠ 0 ∧ w ≠ 1} :=
    hu.comp Complex.equivRealProdCLM.contDiff.contDiffOn fun w hw ↦ by
      rw [mem_ofPred_eq, ContinuousLinearEquiv.symm_apply_apply]
      exact hw
  have h := ω.integral_fderiv_apply_truncation hv hR
  simp only [Function.comp_apply] at h
  rw [← h]
  simp only [ContinuousLinearEquiv.comp_right_fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, equivRealProdCLM_one, equivRealProdCLM_I]
  have hpre : Complex.measurableEquivRealProd ⁻¹'
      (Complex.equivRealProdCLM.symm ⁻¹' truncation R) = truncation R := by
    ext w
    simp [Complex.measurableEquivRealProd]
  rw [← Complex.volume_preserving_equiv_real_prod.setIntegral_preimage_emb
    Complex.measurableEquivRealProd.measurableEmbedding _ _, hpre]
  rfl

/-- The curvature of the pair-of-pants perturbation vanishes on $`S` outside the truncation $`S_R`
for $`R \ge 2`, which contains the collars $`1 \le \pm s \le 2` of the ends. So along any map
{lean}`u`, the integrated curvature over $`S` is the integrated curvature over $`S_R`. -/
theorem setIntegral_hamiltonianCurvature_pairOfPantsPerturbation_eq_truncation
    (ω : SymplecticForm V) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContDiff ℝ 1 (uncurry (H q))) (u : ℝ × ℝ → V) {R : ℝ} (hR : 2 ≤ R) :
    ∫ z in {z : ℝ × ℝ | Complex.equivRealProdCLM.symm z ≠ 0 ∧
        Complex.equivRealProdCLM.symm z ≠ 1}, ω.hamiltonianCurvature
          (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
          z (u z) =
      ∫ z in Complex.equivRealProdCLM.symm ⁻¹' truncation R, ω.hamiltonianCurvature
          (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
          z (u z) :=
  setIntegral_thricePuncturedSphereReal_eq_setIntegral_truncation fun z hz q hq ↦
    ω.hamiltonianCurvature_pairOfPantsPerturbation_eq_zero_of_two_lt hH hHs hz (by linarith) _

/-- *The energy identity on the truncated pair of pants, in terms of actions.* Let $`K` be the
pair-of-pants perturbation of period-one $`C^1` Hamiltonians $`H_q` on the three ends of
$`S = \mathbb{C} \setminus \{0, 1\}`, with components $`K_s(z) = K(z)(1)` and $`K_t(z) = K(z)(i)` in
the global coordinate $`z = s + i t` of $`\mathbb{C}`, and let {lean}`u` be a map which is $`C^2` on
$`S`. For $`R \ge 2`, the Floer energy of {lean}`u` over the truncation $`S_R` is the signed sum of
the Hamiltonian actions of the loops $`\mathcal{l}_q(t) = u(\varphi_q(\pm R + i t))` along its three
boundary circles, minus the integrated curvature over $`S`:

$`\int_{S_R} E = \sum_q \pm A_{H_q}(\mathcal{l}_q) - \int_S R_K(u)`,

with the sign $`+` on the input ends $`0` and $`1` and $`-` on the output end $`\infty`. -/
theorem integral_floerEnergyDensity_pairOfPantsPerturbation_truncation_eq_sum_hamiltonianAction
    (ω : SymplecticForm V) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContDiff ℝ 1 (uncurry (H q))) {u : ℝ × ℝ → V}
    (hu : ContDiffOn ℝ 2 u {z : ℝ × ℝ | Complex.equivRealProdCLM.symm z ≠ 0 ∧
      Complex.equivRealProdCLM.symm z ≠ 1})
    {R : ℝ} (hR : 2 ≤ R) :
    ∫ z in Complex.equivRealProdCLM.symm ⁻¹' truncation R, ω.floerEnergyDensity
        (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
        u z =
      (∑ q, q.endSign * ω.hamiltonianAction (H q) (fun t ↦ u (Complex.equivRealProdCLM
          (q.cylindricalEndLift (↑(q.endSign * R) + ↑t * Complex.I))))) -
        ∫ z in {z : ℝ × ℝ | Complex.equivRealProdCLM.symm z ≠ 0 ∧
            Complex.equivRealProdCLM.symm z ≠ 1}, ω.hamiltonianCurvature
          (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
          z (u z) := by
  rw [setIntegral_hamiltonianCurvature_pairOfPantsPerturbation_eq_truncation ω hH hHs u hR,
    integral_floerEnergyDensity_pairOfPantsPerturbation_truncation ω hH hHs
      (hu.of_le one_le_two) (by linarith : (1 : ℝ) ≤ R),
    integral_symplecticForm_fderiv_truncation ω hu (by linarith),
    smoothTransition.one_of_one_le (by linarith : (1 : ℝ) ≤ R - 1), one_mul]
  simp only [hamiltonianAction_def, mul_add, Finset.sum_add_distrib]

/-- *The energy of a pair of pants.* Let $`K` be the pair-of-pants perturbation of period-one $`C^1`
Hamiltonians $`H_q` on the three ends of $`S = \mathbb{C} \setminus \{0, 1\}`, and let {lean}`u` be
a map which is $`C^2` on $`S` and solves the Floer equation $`(du - X_K)^{0,1} = 0` there for almost
complex structures $`J(z)` tamed by {lean}`ω`. If the actions of the loops
$`\mathcal{l}_q(t) = u(\varphi_q(\pm R + i t))` along the circles $`\pm s = R` of the ends converge
to $`a_q` as $`R \to \infty`, then the energy of {lean}`u` is

$`E(u) = a_0 + a_1 - a_{\infty} - \int_S R_K(u)`. -/
theorem lintegral_floerEnergyDensity_pairOfPantsPerturbation_eq (ω : SymplecticForm V)
    (hH : ∀ q, Periodic (H q) 1) (hHs : ∀ q, ContDiff ℝ 1 (uncurry (H q))) {u : ℝ × ℝ → V}
    (hu : ContDiffOn ℝ 2 u {z : ℝ × ℝ | Complex.equivRealProdCLM.symm z ≠ 0 ∧
      Complex.equivRealProdCLM.symm z ≠ 1})
    {J : ℝ × ℝ → AlmostComplexStructure V}
    (hJ : ∀ z ∈ {z : ℝ × ℝ | Complex.equivRealProdCLM.symm z ≠ 0 ∧
      Complex.equivRealProdCLM.symm z ≠ 1}, ω.Tames (J z))
    (hfloer : ∀ z ∈ {z : ℝ × ℝ | Complex.equivRealProdCLM.symm z ≠ 0 ∧
      Complex.equivRealProdCLM.symm z ≠ 1}, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J z) (ω.perturbedFDeriv
          (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
          u z : ℝ × ℝ →ₗ[ℝ] V))
    {a : Puncture → ℝ}
    (ha : ∀ q, Tendsto (fun R ↦ ω.hamiltonianAction (H q) (fun t ↦ u (Complex.equivRealProdCLM
      (q.cylindricalEndLift (↑(q.endSign * R) + ↑t * Complex.I))))) atTop (𝓝 (a q))) :
    ∫⁻ z in {z : ℝ × ℝ | Complex.equivRealProdCLM.symm z ≠ 0 ∧
        Complex.equivRealProdCLM.symm z ≠ 1}, ENNReal.ofReal (ω.floerEnergyDensity
          (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
          u z) =
      ENNReal.ofReal ((∑ q, q.endSign * a q) -
        ∫ z in {z : ℝ × ℝ | Complex.equivRealProdCLM.symm z ≠ 0 ∧
            Complex.equivRealProdCLM.symm z ≠ 1}, ω.hamiltonianCurvature
          (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
          z (u z)) := by
  -- This is the energy identity for data cylindrical beyond the height `2`, after discarding the
  -- null complement of `S`.
  have hS : volume.restrict {z : ℝ × ℝ | Complex.equivRealProdCLM.symm z ≠ 0 ∧
      Complex.equivRealProdCLM.symm z ≠ 1} = volume :=
    Measure.restrict_eq_self_of_ae_mem ae_mem_thricePuncturedSphereReal
  have hR := integrableOn_hamiltonianCurvature_pairOfPantsPerturbation ω hH hHs hu.continuousOn
  rw [IntegrableOn, hS] at hR
  rw [hS]
  exact ω.lintegral_floerEnergyDensity_eq_of_eq_smul_endAngularForm
    (fun _ hz x v ↦ contDiffAt_uncurry_pairOfPantsPerturbation hH hHs hz x v)
    (fun _ _ x hw ↦ pairOfPantsPerturbation_eq_smul_endAngularForm hw x) hH
    (fun q ↦ (hHs q).continuous) hu
    (fun z hz ↦ ω.floerEnergyDensity_nonneg (hJ z hz) (hfloer z hz)) hR
    (by simpa only [endChart_mk] using ha)

/-- *The energy and the actions on a truncated pair of pants.* If the end Hamiltonians are bounded,
$`|H_q| \le B_q`, then for every $`R \ge 2` the Floer energy of {lean}`u` over the truncation $`S_R`
differs from the signed sum
$`A_{H_0}(\mathcal{l}_0) + A_{H_1}(\mathcal{l}_1) - A_{H_{\infty}}(\mathcal{l}_{\infty})` of the
actions of its boundary loops by at most $`B_0 + B_1 + B_{\infty}`, uniformly in {lean}`R`. -/
theorem abs_integral_floerEnergyDensity_pairOfPantsPerturbation_truncation_sub_sum_le
    (ω : SymplecticForm V) (hH : ∀ q, Periodic (H q) 1) (hHs : ∀ q, ContDiff ℝ 1 (uncurry (H q)))
    {B : Puncture → ℝ} (hB : ∀ q t x, |H q t x| ≤ B q) {u : ℝ × ℝ → V}
    (hu : ContDiffOn ℝ 2 u {z : ℝ × ℝ | Complex.equivRealProdCLM.symm z ≠ 0 ∧
      Complex.equivRealProdCLM.symm z ≠ 1})
    {R : ℝ} (hR : 2 ≤ R) :
    |(∫ z in Complex.equivRealProdCLM.symm ⁻¹' truncation R, ω.floerEnergyDensity
        (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
        u z) -
      ∑ q, q.endSign * ω.hamiltonianAction (H q) (fun t ↦ u (Complex.equivRealProdCLM
        (q.cylindricalEndLift (↑(q.endSign * R) + ↑t * Complex.I))))| ≤ ∑ q, B q := by
  rw [integral_floerEnergyDensity_pairOfPantsPerturbation_truncation_eq_sum_hamiltonianAction
    ω hH hHs hu hR, sub_sub_cancel_left, abs_neg]
  exact abs_setIntegral_hamiltonianCurvature_pairOfPantsPerturbation_le ω hH hHs hB u _

/-! ### One-sided action bounds -/

/-- *The one-sided energy bound on a truncated pair of pants.* Let $`h_q` be functions of time,
integrable over one period, with $`h_q \le H_q` on the input ends and $`H_{\infty} \le h_{\infty}`
on the output end, that is $`\pm h_q(t) \le \pm H_q(t, x)`. Then for every $`R \ge 2` the Floer
energy of {lean}`u` over the truncation $`S_R` is at most the signed sum of the actions of its
boundary loops minus $`\int_0^1 h_0 + \int_0^1 h_1 - \int_0^1 h_{\infty}`:

$`\int_{S_R} E \le A_{H_0}(\mathcal{l}_0) + A_{H_1}(\mathcal{l}_1) - A_{H_{\infty}}(\mathcal{l}_{\infty}) - \int_0^1 h_0 - \int_0^1 h_1 + \int_0^1 h_{\infty}`.
-/
theorem integral_floerEnergyDensity_pairOfPantsPerturbation_truncation_le_sum_sub_sum
    (ω : SymplecticForm V) (hH : ∀ q, Periodic (H q) 1) (hHs : ∀ q, ContDiff ℝ 1 (uncurry (H q)))
    {h : Puncture → ℝ → ℝ} (hh : ∀ q, IntervalIntegrable (h q) volume 0 1)
    (hhH : ∀ q t x, q.endSign * h q t ≤ q.endSign * H q t x) {u : ℝ × ℝ → V}
    (hu : ContDiffOn ℝ 2 u {z : ℝ × ℝ | Complex.equivRealProdCLM.symm z ≠ 0 ∧
      Complex.equivRealProdCLM.symm z ≠ 1})
    {R : ℝ} (hR : 2 ≤ R) :
    ∫ z in Complex.equivRealProdCLM.symm ⁻¹' truncation R, ω.floerEnergyDensity
        (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
        u z ≤
      (∑ q, q.endSign * ω.hamiltonianAction (H q) (fun t ↦ u (Complex.equivRealProdCLM
          (q.cylindricalEndLift (↑(q.endSign * R) + ↑t * Complex.I))))) -
        ∑ q, q.endSign * ∫ t in (0 : ℝ)..1, h q t := by
  rw [integral_floerEnergyDensity_pairOfPantsPerturbation_truncation_eq_sum_hamiltonianAction
    ω hH hHs hu hR]
  exact sub_le_sub_left
    (sum_mul_integral_le_setIntegral_hamiltonianCurvature_pairOfPantsPerturbation
      ω hH hHs hh hhH hu.continuousOn) _

/-- *The one-sided action bound on a truncated pair of pants.* Let {lean}`u` be a map which is
$`C^2` on $`S = \mathbb{C} \setminus \{0, 1\}` and solves the Floer equation $`(du - X_K)^{0,1} = 0`
on the truncation $`S_R`, $`R \ge 2`, for almost complex structures $`J(z)` tamed by {lean}`ω`,
where $`K` is the pair-of-pants perturbation of period-one $`C^1` Hamiltonians $`H_q`. If $`h_q` are
functions of time, integrable over one period, with $`h_q \le H_q` on the input ends and
$`H_{\infty} \le h_{\infty}` on the output end, then

$`A_{H_{\infty}}(\mathcal{l}_{\infty}) \le A_{H_0}(\mathcal{l}_0) + A_{H_1}(\mathcal{l}_1) - \int_0^1 h_0 - \int_0^1 h_1 + \int_0^1 h_{\infty}`

for the loops $`\mathcal{l}_q(t) = u(\varphi_q(\pm R + i t))` on the boundary of $`S_R`. The
constant only depends on lower bounds for the input Hamiltonians and an upper bound for the output
Hamiltonian, and it shifts by $`\int_0^1 c_q` exactly as the actions do under a change of
normalization $`H_q \mapsto H_q + c_q(t)`. -/
theorem hamiltonianAction_le_add_add_sub_sum (ω : SymplecticForm V)
    (hH : ∀ q, Periodic (H q) 1) (hHs : ∀ q, ContDiff ℝ 1 (uncurry (H q)))
    {h : Puncture → ℝ → ℝ} (hh : ∀ q, IntervalIntegrable (h q) volume 0 1)
    (hhH : ∀ q t x, q.endSign * h q t ≤ q.endSign * H q t x) {u : ℝ × ℝ → V}
    (hu : ContDiffOn ℝ 2 u {z : ℝ × ℝ | Complex.equivRealProdCLM.symm z ≠ 0 ∧
      Complex.equivRealProdCLM.symm z ≠ 1})
    {R : ℝ} (hR : 2 ≤ R) {J : ℝ × ℝ → AlmostComplexStructure V}
    (hJ : ∀ z ∈ Complex.equivRealProdCLM.symm ⁻¹' truncation R, ω.Tames (J z))
    (hfloer : ∀ z ∈ Complex.equivRealProdCLM.symm ⁻¹' truncation R,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
        (ω.perturbedFDeriv
          (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
          u z : ℝ × ℝ →ₗ[ℝ] V)) :
    ω.hamiltonianAction (H inf) (fun t ↦ u (Complex.equivRealProdCLM
        (inf.cylindricalEndLift (↑(-R) + ↑t * Complex.I)))) ≤
      ω.hamiltonianAction (H zero) (fun t ↦ u (Complex.equivRealProdCLM
          (zero.cylindricalEndLift (↑R + ↑t * Complex.I)))) +
        ω.hamiltonianAction (H one) (fun t ↦ u (Complex.equivRealProdCLM
          (one.cylindricalEndLift (↑R + ↑t * Complex.I)))) -
        ∑ q, q.endSign * ∫ t in (0 : ℝ)..1, h q t := by
  -- The energy over `S_R` is nonnegative.
  have hE := setIntegral_nonneg (μ := volume) (measurableSet_preimage_truncation R) fun z hz ↦
    ω.floerEnergyDensity_nonneg (hJ z hz) (hfloer z hz)
  have hle := integral_floerEnergyDensity_pairOfPantsPerturbation_truncation_le_sum_sub_sum
    ω hH hHs hh hhH hu hR
  simp only [sum_univ, endSign_zero, endSign_one, endSign_inf, one_mul, neg_one_mul] at hle ⊢
  linarith

/-- *The one-sided energy bound for a pair of pants.* Under the hypotheses of
{name}`SymplecticForm.lintegral_floerEnergyDensity_pairOfPantsPerturbation_eq`, if $`h_q` are
functions of time, integrable over one period, with $`h_q \le H_q` on the input ends and
$`H_{\infty} \le h_{\infty}` on the output end, then

$`E(u) \le a_0 + a_1 - a_{\infty} - \int_0^1 h_0 - \int_0^1 h_1 + \int_0^1 h_{\infty}`. -/
theorem lintegral_floerEnergyDensity_pairOfPantsPerturbation_le_sum_sub_sum
    (ω : SymplecticForm V) (hH : ∀ q, Periodic (H q) 1) (hHs : ∀ q, ContDiff ℝ 1 (uncurry (H q)))
    {h : Puncture → ℝ → ℝ} (hh : ∀ q, IntervalIntegrable (h q) volume 0 1)
    (hhH : ∀ q t x, q.endSign * h q t ≤ q.endSign * H q t x) {u : ℝ × ℝ → V}
    (hu : ContDiffOn ℝ 2 u {z : ℝ × ℝ | Complex.equivRealProdCLM.symm z ≠ 0 ∧
      Complex.equivRealProdCLM.symm z ≠ 1})
    {J : ℝ × ℝ → AlmostComplexStructure V}
    (hJ : ∀ z ∈ {z : ℝ × ℝ | Complex.equivRealProdCLM.symm z ≠ 0 ∧
      Complex.equivRealProdCLM.symm z ≠ 1}, ω.Tames (J z))
    (hfloer : ∀ z ∈ {z : ℝ × ℝ | Complex.equivRealProdCLM.symm z ≠ 0 ∧
      Complex.equivRealProdCLM.symm z ≠ 1}, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J z) (ω.perturbedFDeriv
          (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
          u z : ℝ × ℝ →ₗ[ℝ] V))
    {a : Puncture → ℝ}
    (ha : ∀ q, Tendsto (fun R ↦ ω.hamiltonianAction (H q) (fun t ↦ u (Complex.equivRealProdCLM
      (q.cylindricalEndLift (↑(q.endSign * R) + ↑t * Complex.I))))) atTop (𝓝 (a q))) :
    ∫⁻ z in {z : ℝ × ℝ | Complex.equivRealProdCLM.symm z ≠ 0 ∧
        Complex.equivRealProdCLM.symm z ≠ 1}, ENNReal.ofReal (ω.floerEnergyDensity
          (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
          u z) ≤
      ENNReal.ofReal ((∑ q, q.endSign * a q) - ∑ q, q.endSign * ∫ t in (0 : ℝ)..1, h q t) := by
  rw [lintegral_floerEnergyDensity_pairOfPantsPerturbation_eq ω hH hHs hu hJ hfloer ha]
  exact ENNReal.ofReal_le_ofReal (sub_le_sub_left
    (sum_mul_integral_le_setIntegral_hamiltonianCurvature_pairOfPantsPerturbation
      ω hH hHs hh hhH hu.continuousOn) _)

/-- *The one-sided action bound for a pair of pants.* Under the hypotheses of
{name}`SymplecticForm.lintegral_floerEnergyDensity_pairOfPantsPerturbation_eq`, if $`h_q` are
functions of time, integrable over one period, with $`h_q \le H_q` on the input ends and
$`H_{\infty} \le h_{\infty}` on the output end, then the limiting actions of the ends satisfy

$`a_{\infty} \le a_0 + a_1 - \int_0^1 h_0 - \int_0^1 h_1 + \int_0^1 h_{\infty}`.

This is the limit $`R \to \infty` of {name}`SymplecticForm.hamiltonianAction_le_add_add_sub_sum`. -/
theorem le_add_add_sub_sum_of_tendsto_hamiltonianAction (ω : SymplecticForm V)
    (hH : ∀ q, Periodic (H q) 1) (hHs : ∀ q, ContDiff ℝ 1 (uncurry (H q)))
    {h : Puncture → ℝ → ℝ} (hh : ∀ q, IntervalIntegrable (h q) volume 0 1)
    (hhH : ∀ q t x, q.endSign * h q t ≤ q.endSign * H q t x) {u : ℝ × ℝ → V}
    (hu : ContDiffOn ℝ 2 u {z : ℝ × ℝ | Complex.equivRealProdCLM.symm z ≠ 0 ∧
      Complex.equivRealProdCLM.symm z ≠ 1})
    {J : ℝ × ℝ → AlmostComplexStructure V}
    (hJ : ∀ z ∈ {z : ℝ × ℝ | Complex.equivRealProdCLM.symm z ≠ 0 ∧
      Complex.equivRealProdCLM.symm z ≠ 1}, ω.Tames (J z))
    (hfloer : ∀ z ∈ {z : ℝ × ℝ | Complex.equivRealProdCLM.symm z ≠ 0 ∧
      Complex.equivRealProdCLM.symm z ≠ 1}, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J z) (ω.perturbedFDeriv
          (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
          u z : ℝ × ℝ →ₗ[ℝ] V))
    {a : Puncture → ℝ}
    (ha : ∀ q, Tendsto (fun R ↦ ω.hamiltonianAction (H q) (fun t ↦ u (Complex.equivRealProdCLM
      (q.cylindricalEndLift (↑(q.endSign * R) + ↑t * Complex.I))))) atTop (𝓝 (a q))) :
    a inf ≤ a zero + a one - ∑ q, q.endSign * ∫ t in (0 : ℝ)..1, h q t := by
  have h₀ := ha zero
  have h₁ := ha one
  have hinf := ha inf
  simp only [endSign_zero, endSign_one, endSign_inf, one_mul, neg_one_mul] at h₀ h₁ hinf
  exact le_of_tendsto_of_tendsto hinf ((h₀.add h₁).sub_const _) <| eventually_atTop.2
    ⟨2, fun R hR ↦ hamiltonianAction_le_add_add_sub_sum ω hH hHs hh hhH hu hR
      (fun z hz ↦ hJ z (preimage_truncation_subset_thricePuncturedSphereReal R hz))
      fun z hz ↦ hfloer z (preimage_truncation_subset_thricePuncturedSphereReal R hz)⟩

/-! ### Action bounds for bounded Hamiltonians

If $`|H_q| \le B_q`, the constants $`h_q = \mp B_q` satisfy the one-sided bounds
$`\pm h_q \le \pm H_q`, and the one-sided constant
$`-\int_0^1 h_0 - \int_0^1 h_1 + \int_0^1 h_{\infty}` becomes $`B_0 + B_1 + B_{\infty}`. -/

/-- *The energy bound for a pair of pants.* Under the hypotheses of
{name}`SymplecticForm.lintegral_floerEnergyDensity_pairOfPantsPerturbation_eq`, if moreover
$`|H_q| \le B_q`, then the energy of {lean}`u` is at most
$`a_0 + a_1 - a_{\infty} + B_0 + B_1 + B_{\infty}`. -/
theorem lintegral_floerEnergyDensity_pairOfPantsPerturbation_le (ω : SymplecticForm V)
    (hH : ∀ q, Periodic (H q) 1) (hHs : ∀ q, ContDiff ℝ 1 (uncurry (H q)))
    {B : Puncture → ℝ} (hB : ∀ q t x, |H q t x| ≤ B q) {u : ℝ × ℝ → V}
    (hu : ContDiffOn ℝ 2 u {z : ℝ × ℝ | Complex.equivRealProdCLM.symm z ≠ 0 ∧
      Complex.equivRealProdCLM.symm z ≠ 1})
    {J : ℝ × ℝ → AlmostComplexStructure V}
    (hJ : ∀ z ∈ {z : ℝ × ℝ | Complex.equivRealProdCLM.symm z ≠ 0 ∧
      Complex.equivRealProdCLM.symm z ≠ 1}, ω.Tames (J z))
    (hfloer : ∀ z ∈ {z : ℝ × ℝ | Complex.equivRealProdCLM.symm z ≠ 0 ∧
      Complex.equivRealProdCLM.symm z ≠ 1}, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J z) (ω.perturbedFDeriv
          (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
          u z : ℝ × ℝ →ₗ[ℝ] V))
    {a : Puncture → ℝ}
    (ha : ∀ q, Tendsto (fun R ↦ ω.hamiltonianAction (H q) (fun t ↦ u (Complex.equivRealProdCLM
      (q.cylindricalEndLift (↑(q.endSign * R) + ↑t * Complex.I))))) atTop (𝓝 (a q))) :
    ∫⁻ z in {z : ℝ × ℝ | Complex.equivRealProdCLM.symm z ≠ 0 ∧
        Complex.equivRealProdCLM.symm z ≠ 1}, ENNReal.ofReal (ω.floerEnergyDensity
          (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
          u z) ≤
      ENNReal.ofReal ((∑ q, q.endSign * a q) + ∑ q, B q) := by
  have h := lintegral_floerEnergyDensity_pairOfPantsPerturbation_le_sum_sub_sum ω hH hHs
    (h := fun q _ ↦ -(q.endSign * B q)) (fun _ ↦ intervalIntegrable_const)
    (endSign_mul_neg_endSign_mul_le hB) hu hJ hfloer ha
  rwa [sum_endSign_mul_integral_neg_endSign_mul, sub_neg_eq_add] at h

/-- *The action bound on a truncated pair of pants.* Let $`K` be the pair-of-pants perturbation of
period-one $`C^1` Hamiltonians $`H_q` with $`|H_q| \le B_q`, and let {lean}`u` be a map which is
$`C^2` on $`S = \mathbb{C} \setminus \{0, 1\}` and solves the Floer equation $`(du - X_K)^{0,1} = 0`
on the truncation $`S_R`, $`R \ge 2`, for almost complex structures $`J(z)` tamed by {lean}`ω`. Then
the action of the output loop $`\mathcal{l}_{\infty}(t) = u(\varphi_{\infty}(-R + i t))` is at most
the sum of the actions of the input loops $`\mathcal{l}_q(t) = u(\varphi_q(R + i t))` plus
$`B_0 + B_1 + B_{\infty}`:

$`A_{H_{\infty}}(\mathcal{l}_{\infty}) \le A_{H_0}(\mathcal{l}_0) + A_{H_1}(\mathcal{l}_1) + B_0 + B_1 + B_{\infty}`.

No convergence of the actions as $`R \to \infty` is assumed. -/
theorem hamiltonianAction_le_add_add_sum (ω : SymplecticForm V)
    (hH : ∀ q, Periodic (H q) 1) (hHs : ∀ q, ContDiff ℝ 1 (uncurry (H q)))
    {B : Puncture → ℝ} (hB : ∀ q t x, |H q t x| ≤ B q) {u : ℝ × ℝ → V}
    (hu : ContDiffOn ℝ 2 u {z : ℝ × ℝ | Complex.equivRealProdCLM.symm z ≠ 0 ∧
      Complex.equivRealProdCLM.symm z ≠ 1})
    {R : ℝ} (hR : 2 ≤ R) {J : ℝ × ℝ → AlmostComplexStructure V}
    (hJ : ∀ z ∈ Complex.equivRealProdCLM.symm ⁻¹' truncation R, ω.Tames (J z))
    (hfloer : ∀ z ∈ Complex.equivRealProdCLM.symm ⁻¹' truncation R,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
        (ω.perturbedFDeriv
          (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
          u z : ℝ × ℝ →ₗ[ℝ] V)) :
    ω.hamiltonianAction (H inf) (fun t ↦ u (Complex.equivRealProdCLM
        (inf.cylindricalEndLift (↑(-R) + ↑t * Complex.I)))) ≤
      ω.hamiltonianAction (H zero) (fun t ↦ u (Complex.equivRealProdCLM
          (zero.cylindricalEndLift (↑R + ↑t * Complex.I)))) +
        ω.hamiltonianAction (H one) (fun t ↦ u (Complex.equivRealProdCLM
          (one.cylindricalEndLift (↑R + ↑t * Complex.I)))) + ∑ q, B q := by
  have h := hamiltonianAction_le_add_add_sub_sum ω hH hHs
    (h := fun q _ ↦ -(q.endSign * B q)) (fun _ ↦ intervalIntegrable_const)
    (endSign_mul_neg_endSign_mul_le hB) hu hR hJ hfloer
  rwa [sum_endSign_mul_integral_neg_endSign_mul, sub_neg_eq_add] at h

/-- *The action bound for a pair of pants.* Under the hypotheses of
{name}`SymplecticForm.lintegral_floerEnergyDensity_pairOfPantsPerturbation_eq`, if moreover
$`|H_q| \le B_q`, then the limiting action of the output end is at most the sum of the limiting
actions of the input ends plus $`B_0 + B_1 + B_{\infty}`:

$`a_{\infty} \le a_0 + a_1 + B_0 + B_1 + B_{\infty}`.

This is the limit $`R \to \infty` of {name}`SymplecticForm.hamiltonianAction_le_add_add_sum`. -/
theorem le_add_add_sum_of_tendsto_hamiltonianAction (ω : SymplecticForm V)
    (hH : ∀ q, Periodic (H q) 1) (hHs : ∀ q, ContDiff ℝ 1 (uncurry (H q)))
    {B : Puncture → ℝ} (hB : ∀ q t x, |H q t x| ≤ B q) {u : ℝ × ℝ → V}
    (hu : ContDiffOn ℝ 2 u {z : ℝ × ℝ | Complex.equivRealProdCLM.symm z ≠ 0 ∧
      Complex.equivRealProdCLM.symm z ≠ 1})
    {J : ℝ × ℝ → AlmostComplexStructure V}
    (hJ : ∀ z ∈ {z : ℝ × ℝ | Complex.equivRealProdCLM.symm z ≠ 0 ∧
      Complex.equivRealProdCLM.symm z ≠ 1}, ω.Tames (J z))
    (hfloer : ∀ z ∈ {z : ℝ × ℝ | Complex.equivRealProdCLM.symm z ≠ 0 ∧
      Complex.equivRealProdCLM.symm z ≠ 1}, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J z) (ω.perturbedFDeriv
          (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
          u z : ℝ × ℝ →ₗ[ℝ] V))
    {a : Puncture → ℝ}
    (ha : ∀ q, Tendsto (fun R ↦ ω.hamiltonianAction (H q) (fun t ↦ u (Complex.equivRealProdCLM
      (q.cylindricalEndLift (↑(q.endSign * R) + ↑t * Complex.I))))) atTop (𝓝 (a q))) :
    a inf ≤ a zero + a one + ∑ q, B q := by
  have h := le_add_add_sub_sum_of_tendsto_hamiltonianAction ω hH hHs
    (h := fun q _ ↦ -(q.endSign * B q)) (fun _ ↦ intervalIntegrable_const)
    (endSign_mul_neg_endSign_mul_le hB) hu hJ hfloer ha
  rwa [sum_endSign_mul_integral_neg_endSign_mul, sub_neg_eq_add] at h

/-! ### Truncations with one end cut short -/

/-- *The energy identity on a rectangle of an end.* Let {lean}`u` be $`C^2` on an open set {lean}`U`
containing the image under the end chart $`\varphi_q` of the rectangle $`[a, b] \times [0, 1]`, for
instance on $`S` when $`[a, b]` lies in the part $`\pm s > 0` of the end {lean}`q`. For the
cylindrical datum $`h(t)\, dt` of a $`C^1` Hamiltonian {lean}`h` of period one, the energy of
$`u \circ \varphi_q` over the rectangle in the end coordinates is the change of action
$`A_h(u \circ \varphi_q(b, \cdot)) - A_h(u \circ \varphi_q(a, \cdot))`. -/
theorem integral_floerEnergyDensity_endChart_eq_hamiltonianAction_sub (ω : SymplecticForm V)
    {h : ℝ → V → ℝ} (hh : ContDiff ℝ 1 (uncurry h)) {u : ℝ × ℝ → V} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U) (q : Puncture) {a b : ℝ} (hab : a ≤ b)
    (hUq : ∀ w ∈ Icc a b ×ˢ Icc (0 : ℝ) 1, endChart q w ∈ U) :
    ∫ w in Icc a b ×ˢ Icc 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ h w.2)
        (u ∘ endChart q) w =
      ω.hamiltonianAction h (fun t ↦ u (endChart q (b, t))) -
        ω.hamiltonianAction h (fun t ↦ u (endChart q (a, t))) := by
  refine ω.integral_floerEnergyDensity_eq_hamiltonianAction_sub hh
    (hU.preimage (contDiff_endChart q 0).continuous)
    (hu.comp (contDiff_endChart q 2).contDiffOn fun _ hw ↦ hw) hab hUq fun s _ ↦ ?_
  -- The end loops close up: `φ_q(s + i) = φ_q(s)`.
  simpa using congrArg u (endChart_add_one q s 0)

/-- *The energy identity on a cylindrical part of an end.* On the part $`c < \pm s \le R` of the end
{lean}`q`, with $`c \ge 2`, where the pair-of-pants perturbation is $`H_q(t) dt`, the energy of a
map {lean}`u` which is $`C^2` on $`S` is the signed change
$`\pm(A_{H_q}(\mathcal{l}_q(R)) - A_{H_q}(\mathcal{l}_q(c)))` of the actions of the loops
$`\mathcal{l}_q(r)(t) = u(\varphi_q(\pm r + i t))`. -/
private theorem integral_floerEnergyDensity_image_endChart_eq (ω : SymplecticForm V)
    (hH : ∀ q, Periodic (H q) 1) (hHs : ∀ q, ContDiff ℝ 1 (uncurry (H q))) {u : ℝ × ℝ → V}
    (hu : ContDiffOn ℝ 2 u thricePuncturedSphereReal) (q : Puncture) {c R : ℝ} (hc : 2 ≤ c)
    (hcR : c ≤ R) :
    ∫ z in endChart q '' ({s : ℝ | c < q.endSign * s ∧ q.endSign * s ≤ R} ×ˢ Ico 0 1),
        ω.floerEnergyDensity
          (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
          u z =
      q.endSign * (ω.hamiltonianAction (H q) (fun t ↦ u (Complex.equivRealProdCLM
          (q.cylindricalEndLift (↑(q.endSign * R) + ↑t * Complex.I)))) -
        ω.hamiltonianAction (H q) (fun t ↦ u (Complex.equivRealProdCLM
          (q.cylindricalEndLift (↑(q.endSign * c) + ↑t * Complex.I))))) := by
  set P : Set ℝ := {s : ℝ | c < q.endSign * s ∧ q.endSign * s ≤ R}
  set U : Set (ℝ × ℝ) := {z | 1 / 2 < q.endSign * z.1}
  have hS {z : ℝ × ℝ} (hz : z ∈ U) : endChart q z ∈ thricePuncturedSphereReal :=
    endChart_mem_thricePuncturedSphereReal (by have h : 1 / 2 < q.endSign * z.1 := hz; linarith)
  have hmemU {z : ℝ × ℝ} (h : 1 / 2 < q.endSign * z.1) : z ∈ U := h
  have hPU {z : ℝ × ℝ} (hz : z.1 ∈ P) : z ∈ U := hmemU (by linarith [hz.1])
  have hm : MeasurableSet (P ×ˢ Ico (0 : ℝ) 1) :=
    ((measurableSet_lt measurable_const (measurable_const.mul measurable_id)).inter
      (measurableSet_le (measurable_const.mul measurable_id) measurable_const)).prod
      measurableSet_Ico
  have hud {w : ℝ × ℝ} (hw : w ∈ U) : DifferentiableAt ℝ u (endChart q w) :=
    (hu.differentiableOn two_ne_zero _ (hS hw)).differentiableAt
      (isOpen_thricePuncturedSphereReal.mem_nhds (hS hw))
  rw [ω.integral_floerEnergyDensity_image hm
      ((injOn_endChart_univ_prod_Ico q 0).mono (prod_mono (subset_univ _) (by norm_num)))
      (fun w _ ↦ (hasFDerivAt_endChart q w).differentiableAt)
      (fun w _ ↦ det_fderiv_endChart_nonneg q w) (fun w hw ↦ hud (hPU hw.1))
      (fun w hw ↦ differentiableAt_pairOfPantsPerturbation_target hH hHs (hS (hPU hw.1)) _ 1)
      (fun w hw ↦ differentiableAt_pairOfPantsPerturbation_target hH hHs (hS (hPU hw.1)) _ _),
    perturbationPullback_endChart, perturbationPullback_endChart,
    equivRealProdCLM_symm_stdComplexLineReal, equivRealProdCLM_symm_stdComplexLineImag]
  -- Where `±s ≥ 2` the datum in the cylinder coordinates of the end is `H_q(t) dt`, so the energy
  -- over a rectangle `[a, b] × [0, 1]` there is the change of action.
  have key {a b : ℝ} (hab : a ≤ b) (h2 : ∀ s ∈ Icc a b, 2 ≤ q.endSign * s) :
      ∫ w in Icc a b ×ˢ Icc 0 1, ω.floerEnergyDensity (pairOfPantsEndComponent H q 1)
          (pairOfPantsEndComponent H q Complex.I) (u ∘ endChart q) w =
        ω.hamiltonianAction (H q) (fun t ↦ (u ∘ endChart q) (b, t)) -
          ω.hamiltonianAction (H q) (fun t ↦ (u ∘ endChart q) (a, t)) := by
    rw [setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) fun w hw ↦
      ω.floerEnergyDensity_congr_perturbation (Ks' := fun _ _ ↦ 0) (Kt' := fun w ↦ H q w.2) _
        (funext (pairOfPantsEndComponent_one_of_pos (by linarith [h2 w.1 hw.1])))
        (pairOfPantsEndComponent_I_of_two_le (hH q) (h2 w.1 hw.1))]
    exact ω.integral_floerEnergyDensity_endChart_eq_hamiltonianAction_sub (hHs q)
      isOpen_thricePuncturedSphereReal hu q hab fun w hw ↦
        endChart_mem_thricePuncturedSphereReal (by linarith [h2 w.1 hw.1])
  simp only [← endChart_mk]
  rcases endSign_eq_one_or_eq_neg_one q with h | h
  · have hP : P = Ioc c R := by ext s; simp [P, h]
    have hae : P ×ˢ Ico (0 : ℝ) 1 =ᵐ[volume] Icc c R ×ˢ Icc 0 1 := by
      rw [hP, Measure.volume_eq_prod]
      exact Measure.set_prod_ae_eq Ioc_ae_eq_Icc Ico_ae_eq_Icc
    rw [setIntegral_congr_set hae, key hcR fun s hs ↦ by rw [h, one_mul]; exact hc.trans hs.1, h]
    simp
  · have hP : P = Ico (-R) (-c) := by
      ext s
      simp only [P, h, mem_ofPred_eq, mem_Ico, neg_one_mul]
      constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
    have hae : P ×ˢ Ico (0 : ℝ) 1 =ᵐ[volume] Icc (-R) (-c) ×ˢ Icc 0 1 := by
      rw [hP, Measure.volume_eq_prod]
      exact Measure.set_prod_ae_eq Ico_ae_eq_Icc Ico_ae_eq_Icc
    rw [setIntegral_congr_set hae, key (neg_le_neg hcR) fun s hs ↦ by
      rw [h]; linarith [hs.2], h]
    simp only [comp_apply, neg_one_mul]
    ring

omit [FiniteDimensional ℝ V] in
/-- A map which is $`C^2` on the part $`\pm s < c + 1` of $`S`, with $`\pm s` the signed
longitudinal coordinate of the end {lean}`q`, agrees near the part $`\pm s < c + 1/4` with a map
which is $`C^2` on all of $`S`: cut it off beyond the circle $`\pm s = c + 3/4`. -/
private theorem exists_contDiffOn_eventuallyEq (q : Puncture) {c : ℝ} {u : ℝ × ℝ → V}
    (hu : ContDiffOn ℝ 2 u {z : ℝ × ℝ | Complex.equivRealProdCLM.symm z ≠ 0 ∧
      Complex.equivRealProdCLM.symm z ≠ 1 ∧ (positiveEndCoord q z).1 < c + 1}) :
    ∃ v : ℝ × ℝ → V, ContDiffOn ℝ 2 v thricePuncturedSphereReal ∧
      (∀ z, (positiveEndCoord q z).1 ≤ c + 1 / 4 → v z = u z) ∧
      ∀ z ∈ thricePuncturedSphereReal, (positiveEndCoord q z).1 < c + 1 / 4 → v =ᶠ[𝓝 z] u := by
  have hsmooth {z : ℝ × ℝ} (hz : z ∈ thricePuncturedSphereReal) :
      ContDiffAt ℝ 2 (fun w ↦ (positiveEndCoord q w).1) z :=
    contDiffAt_fst_positiveEndCoord_of_mem q hz
  set v : ℝ × ℝ → V :=
    fun z ↦ (1 - smoothTransition (2 * ((positiveEndCoord q z).1 - c) - 1 / 2)) • u z
  have hv_eq {z : ℝ × ℝ} (hz : (positiveEndCoord q z).1 ≤ c + 1 / 4) : v z = u z := by
    simp only [v, smoothTransition.zero_of_nonpos
      (by linarith : 2 * ((positiveEndCoord q z).1 - c) - 1 / 2 ≤ 0), sub_zero, one_smul]
  refine ⟨v, fun z hz ↦ ContDiffAt.contDiffWithinAt ?_, fun z ↦ hv_eq,
    fun z hz hzc ↦ ((hsmooth hz).continuousAt.eventually (gt_mem_nhds hzc)).mono fun _ h ↦
      hv_eq h.le⟩
  by_cases hzc : (positiveEndCoord q z).1 < c + 1
  · -- Inside the circle `±s = c + 1` both factors are `C²`.
    have hn : {z : ℝ × ℝ | Complex.equivRealProdCLM.symm z ≠ 0 ∧
        Complex.equivRealProdCLM.symm z ≠ 1 ∧ (positiveEndCoord q z).1 < c + 1} ∈ 𝓝 z := by
      filter_upwards [isOpen_thricePuncturedSphereReal.mem_nhds hz,
        (hsmooth hz).continuousAt.eventually (gt_mem_nhds hzc)] with w hw hw'
      exact ⟨hw.1, hw.2, hw'⟩
    exact (contDiffAt_const.sub (smoothTransition.contDiff.contDiffAt.comp z
      ((contDiffAt_const.mul ((hsmooth hz).sub contDiffAt_const)).sub contDiffAt_const))).smul
        (hu.contDiffAt hn)
  · -- Beyond the circle `±s = c + 3/4` the cut-off map vanishes.
    refine (contDiffAt_const (c := (0 : V))).congr_of_eventuallyEq ?_
    filter_upwards [(hsmooth hz).continuousAt.eventually (lt_mem_nhds
      (by linarith : c + 3 / 4 < (positiveEndCoord q z).1))] with w hw
    simp only [v, smoothTransition.one_of_one_le
      (by linarith : 1 ≤ 2 * ((positiveEndCoord q w).1 - c) - 1 / 2), sub_self, zero_smul]

/-- The curvature of the pair-of-pants perturbation along any map vanishes on $`S` outside the
part $`\pm s \le c` of the end {lean}`q` of the truncation $`S_R`, for $`2 \le c` and $`2 \le R`. -/
private theorem setIntegral_hamiltonianCurvature_eq_inter (ω : SymplecticForm V)
    (hH : ∀ q, Periodic (H q) 1) (hHs : ∀ q, ContDiff ℝ 1 (uncurry (H q))) (q : Puncture)
    {c R : ℝ} (hc : 2 ≤ c) (hR : 2 ≤ R) (v : ℝ × ℝ → V) :
    ∫ z in {z : ℝ × ℝ | Complex.equivRealProdCLM.symm z ≠ 0 ∧
        Complex.equivRealProdCLM.symm z ≠ 1}, ω.hamiltonianCurvature
          (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
          z (v z) =
      ∫ z in Complex.equivRealProdCLM.symm ⁻¹' truncation R ∩
          {z | q.endSign * (q.endCoord (Complex.equivRealProdCLM.symm z)).re ≤ c},
        ω.hamiltonianCurvature
          (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
          z (v z) := by
  have hsub : Complex.equivRealProdCLM.symm ⁻¹' truncation R ∩
      {z | q.endSign * (q.endCoord (Complex.equivRealProdCLM.symm z)).re ≤ c} ⊆
        {z : ℝ × ℝ | Complex.equivRealProdCLM.symm z ≠ 0 ∧ Complex.equivRealProdCLM.symm z ≠ 1} :=
    fun z hz ↦ truncation_subset _ hz.1
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
    isOpen_thricePuncturedSphereReal.measurableSet hsub fun z hz ↦ ?_
  obtain ⟨r, hr⟩ : ∃ r : Puncture,
      2 < r.endSign * (r.endCoord (Complex.equivRealProdCLM.symm z)).re := by
    by_contra! h
    exact hz.2 ⟨mem_truncation.2 ⟨hz.1.1, hz.1.2, fun r ↦ (h r).trans hR⟩, (h q).trans hc⟩
  exact ω.hamiltonianCurvature_pairOfPantsPerturbation_eq_zero_of_two_lt hH hHs hz.1
    (hr.trans_eq (fst_positiveEndCoord r z).symm) _

/-- *The energy identity on a truncated pair of pants with one end cut short.* Let $`K` be the
pair-of-pants perturbation of period-one $`C^1` Hamiltonians $`H_r`, and let $`2 \le c \le R`. Cut
the truncation $`S_R` along the circle $`\pm s = c` of the end {lean}`q`, keeping the part
$`\pm s \le c`. For a map {lean}`u` which is $`C^2` on the part $`\pm s < c + 1` of $`S`, the energy
over this region is

$`\sum_{r \ne q} \pm A_{H_r}(\mathcal{l}_r(R)) + \pm A_{H_q}(\mathcal{l}_q(c)) - \int R_K(u)`,

where $`\mathcal{l}_r(R)(t) = u(\varphi_r(\pm R + i t))` are the loops along the circles
$`\pm s = R` of the other two ends, $`\mathcal{l}_q(c)(t) = u(\varphi_q(\pm c + i t))` is the loop
along the cut, and the curvature is integrated over the same region. Nothing is assumed about
{lean}`u` beyond the circle $`\pm s = c + 1` of the end {lean}`q`, which is how this applies to a
pair of pants glued into a larger domain along that end. -/
theorem integral_floerEnergyDensity_pairOfPantsPerturbation_inter_eq_sum_hamiltonianAction
    (ω : SymplecticForm V) (hH : ∀ q, Periodic (H q) 1) (hHs : ∀ q, ContDiff ℝ 1 (uncurry (H q)))
    (q : Puncture) {c R : ℝ} (hc : 2 ≤ c) (hcR : c ≤ R) {u : ℝ × ℝ → V}
    (hu : ContDiffOn ℝ 2 u {z : ℝ × ℝ | Complex.equivRealProdCLM.symm z ≠ 0 ∧
      Complex.equivRealProdCLM.symm z ≠ 1 ∧
      q.endSign * (q.endCoord (Complex.equivRealProdCLM.symm z)).re < c + 1}) :
    ∫ z in Complex.equivRealProdCLM.symm ⁻¹' truncation R ∩
        {z | q.endSign * (q.endCoord (Complex.equivRealProdCLM.symm z)).re ≤ c},
        ω.floerEnergyDensity
          (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
          u z =
      (∑ r ∈ Finset.univ.erase q, r.endSign * ω.hamiltonianAction (H r)
          (fun t ↦ u (Complex.equivRealProdCLM
            (r.cylindricalEndLift (↑(r.endSign * R) + ↑t * Complex.I))))) +
        q.endSign * ω.hamiltonianAction (H q) (fun t ↦ u (Complex.equivRealProdCLM
          (q.cylindricalEndLift (↑(q.endSign * c) + ↑t * Complex.I)))) -
        ∫ z in Complex.equivRealProdCLM.symm ⁻¹' truncation R ∩
            {z | q.endSign * (q.endCoord (Complex.equivRealProdCLM.symm z)).re ≤ c},
          ω.hamiltonianCurvature
            (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
            z (u z) := by
  set T := Complex.equivRealProdCLM.symm ⁻¹' truncation R with hT
  set A := T ∩ {z | q.endSign * (q.endCoord (Complex.equivRealProdCLM.symm z)).re ≤ c} with hA
  obtain ⟨v, hv, hv_eq, hv_eventually⟩ :=
    exists_contDiffOn_eventuallyEq q (by simpa only [← fst_positiveEndCoord] using hu)
  -- The energy identity on `S_R` for the cut-off map `v`.
  have hid :=
    integral_floerEnergyDensity_pairOfPantsPerturbation_truncation_eq_sum_hamiltonianAction
      ω hH hHs hv (hc.trans hcR)
  rw [← hT, setIntegral_hamiltonianCurvature_eq_inter ω hH hHs q hc (hc.trans hcR), ← hT,
    ← hA] at hid
  -- Split `S_R` along the circle `±s = c`; the outer part is a cylindrical part of the end `q`,
  -- where the energy of `v` is the change of action.
  have hTm : MeasurableSet T := measurableSet_preimage_truncation R
  have hAm : MeasurableSet A := measurableSet_preimage_truncation_inter q R c
  have hTAB : T = A ∪
      (T ∩ {z | c < q.endSign * (q.endCoord (Complex.equivRealProdCLM.symm z)).re}) := by
    rw [← inter_union_distrib_left, ← ofPred_or]
    simp only [le_or_gt, ofPred_true, inter_univ]
  have hdisj : Disjoint A
      (T ∩ {z | c < q.endSign * (q.endCoord (Complex.equivRealProdCLM.symm z)).re}) :=
    Set.disjoint_left.2 fun z hz hB ↦ by
      have h₁ : q.endSign * (q.endCoord (Complex.equivRealProdCLM.symm z)).re ≤ c := hz.2
      have h₂ : c < q.endSign * (q.endCoord (Complex.equivRealProdCLM.symm z)).re := hB.2
      linarith
  obtain ⟨hE, -, -⟩ := integrableOn_truncation_pairOfPantsPerturbation ω hH hHs
    (hv.of_le one_le_two) R
  rw [hTAB, setIntegral_union hdisj
      (hTm.inter (measurableSet_lt measurable_const ((measurable_re_endCoord q).const_mul _)))
      (hE.mono_set inter_subset_left) (hE.mono_set inter_subset_left),
    preimage_truncation_inter_eq_image_endChart q (by linarith) R,
    integral_floerEnergyDensity_image_endChart_eq ω hH hHs hv q hc hcR] at hid
  -- On the inner part, and on its boundary loops, the cut-off map is `u`.
  have hSA {z : ℝ × ℝ} (hz : z ∈ A) : z ∈ thricePuncturedSphereReal :=
    truncation_subset _ hz.1
  have hA_le {z : ℝ × ℝ} (hz : z ∈ A) : (positiveEndCoord q z).1 ≤ c :=
    (fst_positiveEndCoord q z).trans_le hz.2
  have hEA : ∫ z in A, ω.floerEnergyDensity
      (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) v z =
      ∫ z in A, ω.floerEnergyDensity
        (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) u z :=
    setIntegral_congr_fun hAm fun z hz ↦ ω.floerEnergyDensity_congr_of_eventuallyEq _ _
      (hv_eventually z (hSA hz) ((hA_le hz).trans_lt (by linarith)))
  have hRA : ∫ z in A, ω.hamiltonianCurvature
      (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
      z (v z) = ∫ z in A, ω.hamiltonianCurvature
        (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
        z (u z) :=
    setIntegral_congr_fun hAm fun z hz ↦ by
      rw [hv_eq z ((hA_le hz).trans (by linarith))]
  have hloop_q : (fun t : ℝ ↦ v (Complex.equivRealProdCLM
      (q.cylindricalEndLift (↑(q.endSign * c) + ↑t * Complex.I)))) =
      fun t : ℝ ↦ u (Complex.equivRealProdCLM
        (q.cylindricalEndLift (↑(q.endSign * c) + ↑t * Complex.I))) := by
    funext t
    refine hv_eq _ ?_
    rw [← endChart_mk, fst_positiveEndCoord_endChart, ← mul_assoc, endSign_mul_self, one_mul]
    linarith
  have hloop {r : Puncture} (hr : r ∈ Finset.univ.erase q) :
      (fun t : ℝ ↦ v (Complex.equivRealProdCLM
        (r.cylindricalEndLift (↑(r.endSign * R) + ↑t * Complex.I)))) =
      fun t : ℝ ↦ u (Complex.equivRealProdCLM
        (r.cylindricalEndLift (↑(r.endSign * R) + ↑t * Complex.I))) := by
    funext t
    refine hv_eq _ ?_
    rw [← endChart_mk]
    linarith [fst_positiveEndCoord_nonpos_of_ne (Finset.ne_of_mem_erase hr) (q := r) (r := q)
      (z := endChart r (r.endSign * R, t))
      (by rw [fst_positiveEndCoord_endChart, ← mul_assoc, endSign_mul_self, one_mul]; linarith)]
  rw [hEA, hRA, ← Finset.add_sum_erase _ _ (Finset.mem_univ q), hloop_q,
    Finset.sum_congr rfl fun r hr ↦ by rw [hloop hr]] at hid
  linarith

end SymplecticForm

end TauCeti
