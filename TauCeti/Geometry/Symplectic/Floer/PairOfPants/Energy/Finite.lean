/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Action
import TauCeti.Geometry.Symplectic.Floer.Manifold.Pullback
import TauCeti.Topology.Order.Monotone.Convergence
import scripts.DocRoles

set_option doc.verso true

/-!
# Finite-energy pairs of pants have limiting end actions

Let $`K` be the pair-of-pants perturbation {name}`TauCeti.Floer.pairOfPantsPerturbation` of
period-one Hamiltonians $`H_q` on the three ends of $`S = \mathbb{C} \setminus \{0, 1\}`, with
values in a symplectic vector space $`(V, \omega)`, and let $`u` be a $`C^2` solution of the Floer
equation $`(du - X_K)^{0,1} = 0` on $`S` for almost complex structures $`J(z)` tamed by $`\omega`.
Write $`A_q(R)` for the Hamiltonian action $`A_{H_q}`
({name}`TauCeti.SymplecticForm.hamiltonianAction`) of the end loop
$`\mathcal{l}_q(R)(t) = u(\varphi_q(\pm R + i t))` on the circle $`\pm s = R` of the end $`q`, where
$`\varphi_q` is the end lift
{name (full := TauCeti.ThricePuncturedSphere.Puncture.cylindricalEndLift)}`Puncture.cylindricalEndLift`,
the sign is $`+` on the input ends $`0` and $`1`, and $`-` on the output end $`\infty`.

The energy identities of {module}`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Action` express the
energy of $`u` through the limits of the actions $`A_q(R)` as $`R \to \infty`, and take the
existence of these limits as a hypothesis. This file shows that the limits exist as soon as the
energy is finite, so that the energy identity $`E(u) = a_0 + a_1 - a_{\infty} - \int_S R_K(u)` holds
for every finite-energy solution.

On the part $`\pm s \ge 2` of the end $`q` the perturbation is the cylindrical datum $`H_q(t) dt`,
so in the end coordinates the energy over a rectangle $`[c, d] \times [0, 1]` is the change of
action ({name}`TauCeti.SymplecticForm.integral_floerEnergyDensity_eq_hamiltonianAction_sub`), and
the energy density is nonnegative. Hence the action of the end loops increases with the end
coordinate $`s`, and $`\pm A_q(R)` increases with $`R`. The truncated energy identity bounds the
signed sum $`\sum_q \pm A_q(R)` by the total energy plus the integrated curvature, so each $`A_q(R)`
is monotone and bounded, and converges. Conversely, convergent end actions give finite energy by the
energy identity. Thus a Floer solution on the pair of pants has finite energy exactly when its end
actions converge, and then each end action approaches its limit monotonically: from below on the
input ends and from above on the output end.

## Main results

* {forward (full := TauCeti.SymplecticForm.monotoneOn_hamiltonianAction_endChart)}`SymplecticForm.monotoneOn_hamiltonianAction_endChart`:
  on the part $`\pm s \ge 2` of an end, the action of the end loops of a Floer solution increases
  with the end coordinate $`s`; this only needs the solution near that part of the end
  ({forward (full := TauCeti.SymplecticForm.monotoneOn_endSign_mul_hamiltonianAction)}`SymplecticForm.monotoneOn_endSign_mul_hamiltonianAction`
  for the signed form).
* {forward (full := TauCeti.SymplecticForm.lintegral_floerEnergyDensity_pairOfPantsPerturbation_ne_top_iff)}`SymplecticForm.lintegral_floerEnergyDensity_pairOfPantsPerturbation_ne_top_iff`:
  a Floer solution has finite energy exactly when the actions of its end loops converge.
* {forward (full := TauCeti.SymplecticForm.sum_endSign_mul_hamiltonianAction_le)}`SymplecticForm.sum_endSign_mul_hamiltonianAction_le`:
  for $`R \ge 2`, the signed sum of the end actions of a finite-energy Floer solution is at most its
  energy plus the integrated curvature.
* {forward (full := TauCeti.SymplecticForm.endSign_mul_hamiltonianAction_le_of_tendsto)}`SymplecticForm.endSign_mul_hamiltonianAction_le_of_tendsto`:
  for $`R \ge 2`, the action of an end loop is at most its limit on the input ends and at least its
  limit on the output end.

## References

* D. McDuff and D. Salamon, _J-holomorphic curves and symplectic topology_, Section 8.1 and the
  chapter on Floer homology, on the action functional and the energy identity.
* M. Schwarz, _Cohomology operations from S¹-cobordisms in Floer homology_, PhD thesis,
  ETH Zürich (1995), on the energy estimate for the pair-of-pants product.
-/

public section

open Set Real Function MeasureTheory Filter TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped Topology

namespace TauCeti

namespace SymplecticForm

open Floer

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {H : Puncture → ℝ → V → ℝ} {u : ℝ × ℝ → V}

/-- On the part $`\pm s \ge 2` of the end {lean}`q`, the energy density of a Floer solution, read in
the end coordinates, is the energy density of the cylindrical datum $`H_q(t) dt`, and it is
nonnegative. -/
private theorem floerEnergyDensity_endChart_nonneg (ω : SymplecticForm V)
    (hH : ∀ q, Periodic (H q) 1) (hHs : ∀ q, ContDiff ℝ 1 (uncurry (H q)))
    {J : AlmostComplexStructure V} {q : Puncture} {ζ : ℝ × ℝ}
    (hu : DifferentiableAt ℝ u (endChart q ζ)) (hζ : 2 ≤ q.endSign * ζ.1) (hJ : ω.Tames J)
    (hfloer : IsComplexLinearMap (AlmostComplexStructure.product ℝ) J (ω.perturbedFDeriv
      (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
      u (endChart q ζ) : ℝ × ℝ →ₗ[ℝ] V)) :
    0 ≤ ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H q w.2) (u ∘ endChart q) ζ := by
  have hpos : 0 < q.endSign * ζ.1 := by linarith
  have hS := endChart_mem_thricePuncturedSphereReal hpos.le
  have hpb := ω.floerEnergyDensity_perturbationPullback
    (Ks := fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1)
    (Kt := fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
    (hasFDerivAt_endChart q ζ).differentiableAt hu
    (differentiableAt_pairOfPantsPerturbation_target hH hHs hS _ 1)
    (differentiableAt_pairOfPantsPerturbation_target hH hHs hS _ Complex.I)
  -- In the end coordinates, the pulled-back datum is `H_q(t) dt` at `ζ`.
  have hKs : perturbationPullback (endChart q)
      (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
      stdComplexLineReal ζ = fun _ ↦ 0 := by
    funext x
    rw [perturbationPullback_endChart, equivRealProdCLM_symm_stdComplexLineReal,
      pairOfPantsEndComponent_one_of_pos hpos]
  have hKt : perturbationPullback (endChart q)
      (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
      stdComplexLineImag ζ = H q ζ.2 := by
    rw [perturbationPullback_endChart, equivRealProdCLM_symm_stdComplexLineImag,
      pairOfPantsEndComponent_I_of_two_le (hH q) hζ]
  have heq : ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H q w.2) (u ∘ endChart q) ζ =
      ω.floerEnergyDensity
        (perturbationPullback (endChart q)
          (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
          stdComplexLineReal)
        (perturbationPullback (endChart q)
          (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
          stdComplexLineImag)
        (u ∘ endChart q) ζ :=
    ω.floerEnergyDensity_congr_perturbation _ hKs.symm hKt.symm
  rw [heq, hpb]
  exact mul_nonneg (det_fderiv_endChart_nonneg q ζ) (ω.floerEnergyDensity_nonneg hJ hfloer)

/-- *The end actions increase along the ends.* Let {lean}`u` be $`C^2` on an open set {lean}`U`
containing the part $`\pm s \ge 2` of the end {lean}`q`, for instance on
$`S = \mathbb{C} \setminus \{0, 1\}`, and solve the Floer equation $`(du - X_K)^{0,1} = 0` for the
pair-of-pants perturbation $`K` and almost complex structures $`J(z)` tamed by {lean}`ω`, at the
points of that part. Then on that part the action of the end loop $`t \mapsto u(\varphi_q(s + i t))`
is a monotone function of $`s`. -/
theorem monotoneOn_hamiltonianAction_endChart (ω : SymplecticForm V)
    (hH : ∀ q, Periodic (H q) 1) (hHs : ∀ q, ContDiff ℝ 1 (uncurry (H q))) {q : Puncture}
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U)
    (hUq : ∀ ζ : ℝ × ℝ, 2 ≤ q.endSign * ζ.1 → endChart q ζ ∈ U)
    {J : ℝ × ℝ → AlmostComplexStructure V}
    (hJ : ∀ ζ : ℝ × ℝ, 2 ≤ q.endSign * ζ.1 → ω.Tames (J (endChart q ζ)))
    (hfloer : ∀ ζ : ℝ × ℝ, 2 ≤ q.endSign * ζ.1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (endChart q ζ)) (ω.perturbedFDeriv
        (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
        u (endChart q ζ) : ℝ × ℝ →ₗ[ℝ] V)) :
    MonotoneOn (fun s ↦ ω.hamiltonianAction (H q) (fun t ↦ u (endChart q (s, t))))
      {s | 2 ≤ q.endSign * s} := by
  intro c hc d hd hcd
  -- Every point of the rectangle `[c, d] × [0, 1]` lies in the part `±s ≥ 2` of the end.
  have hmem {s : ℝ} (hs : s ∈ Icc c d) : 2 ≤ q.endSign * s := by
    rw [mem_ofPred_eq] at hc hd
    rcases endSign_eq_one_or_eq_neg_one q with h | h <;> rw [h] at hc hd ⊢ <;> linarith [hs.1, hs.2]
  -- The energy over the rectangle is the change of action, and it is nonnegative.
  have h := ω.integral_floerEnergyDensity_endChart_eq_hamiltonianAction_sub (hHs q) hU hu q hcd
    fun ζ hζ ↦ hUq ζ (hmem hζ.1)
  have hnonneg := setIntegral_nonneg (μ := volume) (measurableSet_Icc.prod measurableSet_Icc)
    fun ζ (hζ : ζ ∈ Icc c d ×ˢ Icc 0 1) ↦ floerEnergyDensity_endChart_nonneg ω hH hHs
      ((hu.contDiffAt (hU.mem_nhds (hUq ζ (hmem hζ.1)))).differentiableAt two_ne_zero) (hmem hζ.1)
      (hJ ζ (hmem hζ.1)) (hfloer ζ (hmem hζ.1))
  linarith

/-- *The signed end actions increase with the height.* Under the hypotheses of
{name}`SymplecticForm.monotoneOn_hamiltonianAction_endChart`, in the parametrization
$`R \mapsto \pm R` of the end {lean}`q` by its signed longitudinal coordinate, the signed action
$`\pm A_{H_q}(\mathcal{l}_q(R))` of the end loop $`\mathcal{l}_q(R)(t) = u(\varphi_q(\pm R + i t))`
increases with $`R \ge 2`. -/
theorem monotoneOn_endSign_mul_hamiltonianAction (ω : SymplecticForm V)
    (hH : ∀ q, Periodic (H q) 1) (hHs : ∀ q, ContDiff ℝ 1 (uncurry (H q))) {q : Puncture}
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U)
    (hUq : ∀ ζ : ℝ × ℝ, 2 ≤ q.endSign * ζ.1 → endChart q ζ ∈ U)
    {J : ℝ × ℝ → AlmostComplexStructure V}
    (hJ : ∀ ζ : ℝ × ℝ, 2 ≤ q.endSign * ζ.1 → ω.Tames (J (endChart q ζ)))
    (hfloer : ∀ ζ : ℝ × ℝ, 2 ≤ q.endSign * ζ.1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (endChart q ζ)) (ω.perturbedFDeriv
        (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
        u (endChart q ζ) : ℝ × ℝ →ₗ[ℝ] V)) :
    MonotoneOn (fun R ↦ q.endSign * ω.hamiltonianAction (H q) (fun t ↦ u (Complex.equivRealProdCLM
      (q.cylindricalEndLift (↑(q.endSign * R) + ↑t * Complex.I))))) (Ici 2) := by
  intro R₁ hR₁ R₂ _ hR
  have hR₁' : (2 : ℝ) ≤ R₁ := hR₁
  have hle := ω.monotoneOn_hamiltonianAction_endChart hH hHs hU hu hUq hJ hfloer
  simp only [← endChart_mk]
  rcases endSign_eq_one_or_eq_neg_one q with h | h
  · simp only [h, one_mul]
    exact hle (by rw [mem_ofPred_eq, h]; linarith) (by rw [mem_ofPred_eq, h]; linarith) hR
  · simp only [h, neg_one_mul, neg_le_neg_iff]
    exact hle (by rw [mem_ofPred_eq, h]; linarith) (by rw [mem_ofPred_eq, h]; linarith)
      (neg_le_neg hR)

/-- *The end actions are bounded by the energy.* Let {lean}`u` be $`C^2` on
$`S = \mathbb{C} \setminus \{0, 1\}` and solve the Floer equation $`(du - X_K)^{0,1} = 0` for the
pair-of-pants perturbation $`K` and almost complex structures $`J(z)` tamed by {lean}`ω`. If the
energy of {lean}`u` is finite, then for every $`R \ge 2` the signed sum $`\sum_q \pm A_q(R)` of the
actions of the end loops $`\mathcal{l}_q(t) = u(\varphi_q(\pm R + i t))` is at most the energy of
{lean}`u` plus the integrated curvature $`\int_S R_K(u)`. -/
theorem sum_endSign_mul_hamiltonianAction_le (ω : SymplecticForm V)
    (hH : ∀ q, Periodic (H q) 1) (hHs : ∀ q, ContDiff ℝ 1 (uncurry (H q)))
    (hu : ContDiffOn ℝ 2 u thricePuncturedSphereReal) {J : ℝ × ℝ → AlmostComplexStructure V}
    (hJ : ∀ z ∈ thricePuncturedSphereReal, ω.Tames (J z))
    (hfloer : ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z) (ω.perturbedFDeriv
        (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
        u z : ℝ × ℝ →ₗ[ℝ] V))
    (hE : ∫⁻ z in thricePuncturedSphereReal, ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
        u z) ≠ ⊤)
    {R : ℝ} (hR : 2 ≤ R) :
    ∑ q, q.endSign * ω.hamiltonianAction (H q) (fun t ↦ u (Complex.equivRealProdCLM
        (q.cylindricalEndLift (↑(q.endSign * R) + ↑t * Complex.I)))) ≤
      (∫⁻ z in thricePuncturedSphereReal, ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
        u z)).toReal +
      ∫ z in thricePuncturedSphereReal, ω.hamiltonianCurvature
        (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
        z (u z) := by
  have hTS := preimage_truncation_subset_thricePuncturedSphereReal R
  have hTm := measurableSet_preimage_truncation R
  -- The signed sum of the end actions is the energy over the truncation `S_R` plus the
  -- integrated curvature.
  have hid : ∫ z in Complex.equivRealProdCLM.symm ⁻¹' truncation R, ω.floerEnergyDensity
        (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
        u z =
      (∑ q, q.endSign * ω.hamiltonianAction (H q) (fun t ↦ u (Complex.equivRealProdCLM
          (q.cylindricalEndLift (↑(q.endSign * R) + ↑t * Complex.I))))) -
        ∫ z in thricePuncturedSphereReal, ω.hamiltonianCurvature
          (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
          z (u z) :=
    ω.integral_floerEnergyDensity_pairOfPantsPerturbation_truncation_eq_sum_hamiltonianAction
      hH hHs hu hR
  -- The energy over `S_R` is at most the total energy, since the energy density is nonnegative.
  have hint : ∫ z in Complex.equivRealProdCLM.symm ⁻¹' truncation R, ω.floerEnergyDensity
        (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
        u z ≤
      (∫⁻ z in thricePuncturedSphereReal, ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
        u z)).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_restrict_of_forall_mem hTm fun z hz ↦
        ω.floerEnergyDensity_nonneg (hJ z (hTS hz)) (hfloer z (hTS hz)))
      ((integrableOn_truncation_pairOfPantsPerturbation ω hH hHs (hu.of_le one_le_two)
        R).1.aestronglyMeasurable)]
    exact ENNReal.toReal_mono hE (lintegral_mono_set hTS)
  linarith

/-- *Finite energy is equivalent to convergence of the end actions.* Let $`K` be the pair-of-pants
perturbation of period-one $`C^1` Hamiltonians $`H_q` on the three ends of
$`S = \mathbb{C} \setminus \{0, 1\}`, and let {lean}`u` be a map which is $`C^2` on $`S` and solves
the Floer equation $`(du - X_K)^{0,1} = 0` there for almost complex structures $`J(z)` tamed by
{lean}`ω`. Then the energy of {lean}`u` is finite if and only if, on every end $`q`, the actions of
the loops $`\mathcal{l}_q(t) = u(\varphi_q(\pm R + i t))` along the circles $`\pm s = R` converge as
$`R \to \infty`. In that case the energy is given by
{name}`SymplecticForm.lintegral_floerEnergyDensity_pairOfPantsPerturbation_eq`. -/
theorem lintegral_floerEnergyDensity_pairOfPantsPerturbation_ne_top_iff (ω : SymplecticForm V)
    (hH : ∀ q, Periodic (H q) 1) (hHs : ∀ q, ContDiff ℝ 1 (uncurry (H q)))
    (hu : ContDiffOn ℝ 2 u thricePuncturedSphereReal) {J : ℝ × ℝ → AlmostComplexStructure V}
    (hJ : ∀ z ∈ thricePuncturedSphereReal, ω.Tames (J z))
    (hfloer : ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z) (ω.perturbedFDeriv
        (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
        u z : ℝ × ℝ →ₗ[ℝ] V)) :
    ∫⁻ z in thricePuncturedSphereReal, ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
        u z) ≠ ⊤ ↔
      ∃ a : Puncture → ℝ, ∀ q, Tendsto (fun R ↦ ω.hamiltonianAction (H q)
        (fun t ↦ u (Complex.equivRealProdCLM
          (q.cylindricalEndLift (↑(q.endSign * R) + ↑t * Complex.I))))) atTop (𝓝 (a q)) := by
  set e : ℝ × ℝ → ℝ := ω.floerEnergyDensity
    (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1)
    (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) u
  set A : Puncture → ℝ → ℝ := fun q R ↦ ω.hamiltonianAction (H q)
    (fun t ↦ u (Complex.equivRealProdCLM
      (q.cylindricalEndLift (↑(q.endSign * R) + ↑t * Complex.I))))
  refine ⟨fun hE ↦ ?_, fun ⟨a, ha⟩ ↦ ?_⟩
  swap
  · exact (ω.lintegral_floerEnergyDensity_pairOfPantsPerturbation_eq hH hHs hu hJ hfloer
      ha).trans_ne ENNReal.ofReal_ne_top
  set C : ℝ := (∫⁻ z in thricePuncturedSphereReal, ENNReal.ofReal (e z)).toReal +
    ∫ z in thricePuncturedSphereReal, ω.hamiltonianCurvature
      (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
      z (u z)
  -- Every end loop with `±s ≥ 2` lies in `S`, where the hypotheses hold.
  have hS {q : Puncture} {ζ : ℝ × ℝ} (hζ : 2 ≤ q.endSign * ζ.1) :
      endChart q ζ ∈ thricePuncturedSphereReal :=
    endChart_mem_thricePuncturedSphereReal (by linarith)
  have hmono (q : Puncture) := ω.monotoneOn_endSign_mul_hamiltonianAction hH hHs (q := q)
    isOpen_thricePuncturedSphereReal hu (fun _ hζ ↦ hS hζ) (fun _ hζ ↦ hJ _ (hS hζ))
    (fun _ hζ ↦ hfloer _ (hS hζ))
  have hsum {R : ℝ} (hR : 2 ≤ R) : ∑ q, q.endSign * A q R ≤ C :=
    ω.sum_endSign_mul_hamiltonianAction_le hH hHs hu hJ hfloer hE hR
  -- Each signed end action is increasing and bounded above, so it converges.
  have hconv (q : Puncture) : ∃ b, Tendsto (fun R ↦ q.endSign * A q R) atTop (𝓝 b) :=
    exists_tendsto_of_monotoneOn_Ici_of_sum_le (f := fun r R ↦ r.endSign * A r R)
      (fun r _ ↦ hmono r) (fun _ hR ↦ hsum hR) (Finset.mem_univ q)
  choose b hb using hconv
  refine ⟨fun q ↦ q.endSign * b q, fun q ↦ ((hb q).const_mul q.endSign).congr fun R ↦ ?_⟩
  rw [← mul_assoc, endSign_mul_self, one_mul]

/-- *The end actions approach their limits monotonically.* Let {lean}`u` be $`C^2` on an open set
{lean}`U` containing the part $`\pm s \ge 2` of the end {lean}`q`, for instance on
$`S = \mathbb{C} \setminus \{0, 1\}`, and solve the Floer equation $`(du - X_K)^{0,1} = 0` for the
pair-of-pants perturbation $`K` and almost complex structures $`J(z)` tamed by {lean}`ω`, at the
points of that part. If the actions of the loops $`\mathcal{l}_q(t) = u(\varphi_q(\pm R + i t))` of
the end {lean}`q` tend to {lean}`a` as $`R \to \infty`, then $`\pm A_{H_q}(\mathcal{l}_q) \le \pm a`
for every $`R \ge 2`: the actions of the input loops are at most their limits, and the action of the
output loop is at least its limit.
-/
theorem endSign_mul_hamiltonianAction_le_of_tendsto (ω : SymplecticForm V)
    (hH : ∀ q, Periodic (H q) 1) (hHs : ∀ q, ContDiff ℝ 1 (uncurry (H q))) {q : Puncture}
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U)
    (hUq : ∀ ζ : ℝ × ℝ, 2 ≤ q.endSign * ζ.1 → endChart q ζ ∈ U)
    {J : ℝ × ℝ → AlmostComplexStructure V}
    (hJ : ∀ ζ : ℝ × ℝ, 2 ≤ q.endSign * ζ.1 → ω.Tames (J (endChart q ζ)))
    (hfloer : ∀ ζ : ℝ × ℝ, 2 ≤ q.endSign * ζ.1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (endChart q ζ)) (ω.perturbedFDeriv
        (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
        u (endChart q ζ) : ℝ × ℝ →ₗ[ℝ] V))
    {a : ℝ}
    (ha : Tendsto (fun R ↦ ω.hamiltonianAction (H q) (fun t ↦ u (Complex.equivRealProdCLM
      (q.cylindricalEndLift (↑(q.endSign * R) + ↑t * Complex.I))))) atTop (𝓝 a))
    {R : ℝ} (hR : 2 ≤ R) :
    q.endSign * ω.hamiltonianAction (H q) (fun t ↦ u (Complex.equivRealProdCLM
      (q.cylindricalEndLift (↑(q.endSign * R) + ↑t * Complex.I)))) ≤ q.endSign * a := by
  have hmono := ω.monotoneOn_endSign_mul_hamiltonianAction hH hHs hU hu hUq hJ hfloer
  refine ge_of_tendsto (ha.const_mul q.endSign) ?_
  filter_upwards [eventually_ge_atTop R] with R' hR'
  exact hmono (mem_Ici.2 hR) (mem_Ici.2 (hR.trans hR')) hR'

end SymplecticForm

end TauCeti
