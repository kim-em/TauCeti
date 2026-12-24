/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Plane.Continuation
public import TauCeti.Geometry.Symplectic.Floer.Plane.Pregluing
public import TauCeti.Geometry.Symplectic.Floer.Plane.Sobolev.EndLift
public import TauCeti.Geometry.Symplectic.Floer.Plane.Sobolev.Gluing.Index
import TauCeti.Analysis.Sobolev.Conformal.BandChart.Restriction
import TauCeti.Geometry.Symplectic.Floer.Plane.Continuation.Pregluing
import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.Topology.UniformSpace.UniformConvergence.Translate
import scripts.DocRoles

set_option doc.verso true

/-!
# Index additivity for a continuation cylinder glued into the end of a PSS plane

The index of the linearized operator along a PSS plane depends only on the Hamiltonian of its end
and on the asymptotic orbit, and changing the Hamiltonian changes it by the index of a continuation
cylinder. This file proves the analytic step of that statement: gluing the operator of a
continuation cylinder into the end of the operator of a PSS plane along a long neck adds the
indices. It is the plane counterpart of the same step for an end of the pair of pants
({forward (full := TauCeti.Floer.PSSPlane.eventually_isFredholm_and_index_floerConformalSobolevOperator_preglueEnd_continuation)}`eventually_isFredholm_and_index_floerConformalSobolevOperator_preglueEnd_continuation`,
in the namespace {name}`TauCeti.SymplecticForm`).

The datum with the continuation neck at the height $`L` is
{forward_lean}`TauCeti.Floer.PSSPlane.continuationPerturbation G H L`, from
{module}`TauCeti.Geometry.Symplectic.Floer.Plane.Continuation`: it is the perturbation of $`G` below
the neck and of $`H` beyond it.

*Index additivity.* Let $`u` be a map of the positive plane with $`u \circ \varphi = x` beyond a
height $`T_0` of the end lift $`\varphi(s, t) = \exp(2\pi (s + i t))`, and $`v` a map of the
cylinder with $`v = x` for $`s \le 0`, for a common loop $`x`. The pre-glued plane
$`w_R = \operatorname{preglueEnd}(x, u, v, R)` ({name}`TauCeti.Floer.PSSPlane.preglueEnd`) is then
exactly $`u` below the height $`2R` ({name}`TauCeti.Floer.PSSPlane.preglueEnd_of_le_two_mul`) and
exactly the translate $`v(s - 2R, t)` beyond $`T_0`
({name}`TauCeti.Floer.PSSPlane.preglueEnd_realChart_of_le`). If beyond $`T_0` the structures are a
loop $`J_e(t)` that does not depend on the target point, the coefficient field on conformal jets of
the linearized operator $`D_{w_R}` of the datum with the continuation neck at $`2R` along $`w_R` is

* below the height $`2R`, that of the operator $`D_u` of the perturbation of $`G` along $`u`
  ({forward}`TauCeti.Floer.PSSPlane.floerConformalJetCoeff_continuationPerturbation_preglueEnd_eq`);
* read in the end lift beyond $`T_0`, the coefficient field of the continuation cylinder from $`G`
  to $`H` along $`v`, at $`(s - 2R, t)`, followed by the rotation
  $`\cos(2\pi t) + \sin(2\pi t) J_e(t)` of the end lift ({name}`TauCeti.Floer.PSSPlane.endRotation`)
  (in the namespace {name}`TauCeti.Floer.PSSPlane`,
  {forward (full := TauCeti.Floer.PSSPlane.floerConformalJetCoeff_continuationPerturbation_preglueEnd_comp_transferCoeff)}`floerConformalJetCoeff_continuationPerturbation_preglueEnd_comp_transferCoeff`).
  At each point this is the reading of the operator of a plane in its end lift (in the namespace
  {name}`TauCeti.SymplecticForm`,
  {name (full := TauCeti.SymplecticForm.norm_floerConformalJetCoeff_endLift_comp_transferCoeff_sub_le)}`norm_floerConformalJetCoeff_endLift_comp_transferCoeff_sub_le`)
  for the frozen Hamiltonian, whose error term vanishes because $`J_e` has no target derivative, so
  no Floer equation is needed.

These are, with no error term, the hypotheses of the additivity of the index under gluing a cylinder
operator into the end of the operator of a plane,
{name}`TauCeti.Floer.PSSPlane.exists_forall_ge_isFredholm_and_index_jetOperator_endGluing_eq`; both
fields read in the end lift are eventually the same stationary field, as $`s \to \infty` and as
$`s \to -\infty` ({name}`TauCeti.tendstoUniformlyOn_of_eq_translate`). In the form the linear gluing
theorems take, within every $`\delta > 0`, this is (in the namespace {name}`TauCeti.Floer.PSSPlane`)
{forward (full := TauCeti.Floer.PSSPlane.exists_forall_pos_eventually_floerConformalJetCoeff_preglueEnd_continuation_glued)}`exists_forall_pos_eventually_floerConformalJetCoeff_preglueEnd_continuation_glued`.
The rotation is invertible, so it changes neither the Fredholm property nor the index of the
continuation cylinder. Hence if $`D_u` and the operator $`D_v` of the continuation cylinder are
Fredholm, then for every large $`R` so is $`D_{w_R}`, and
$`\operatorname{ind}(D_{w_R}) = \operatorname{ind}(D_u) + \operatorname{ind}(D_v)` (in the namespace
{name}`TauCeti.Floer.PSSPlane`,
{forward (full := TauCeti.Floer.PSSPlane.eventually_isFredholm_and_index_floerConformalSobolevOperator_preglueEnd_continuation)}`eventually_isFredholm_and_index_floerConformalSobolevOperator_preglueEnd_continuation`).

Far out on the end the datum with the continuation neck is the perturbation of $`H`, and the index
of the operator of a plane does not see the perturbation over a disc
({name (scope := "TauCeti.Geometry.Symplectic.Floer.Plane.Invariance")}`TauCeti.SymplecticForm.isFredholm_floerConformalSobolevOperator_and_index_eq_of_pssPlane_perturbation`,
in the namespace {name}`TauCeti.SymplecticForm`), while the index of a continuation cylinder is a
difference of Conley–Zehnder indices (in the namespace {name}`TauCeti.SymplecticForm`,
{name (scope := "TauCeti.Geometry.Symplectic.Floer.Continuation.SobolevRealization")}`TauCeti.SymplecticForm.index_floerSobolevOperator_continuationHomotopy_eq_orbitConleyZehnderIndex_sub`).
This is the step that compares the indices of PSS planes with different end Hamiltonians, from the
reference value of the quadratic model plane
({name (scope := "TauCeti.Geometry.Symplectic.Floer.Plane.Index")}`TauCeti.SymplecticForm.index_floerConformalSobolevOperator_positive_div_two_mul_norm_sq`).

The end lift is that of the positive plane. For the negative plane given by a Hamiltonian $`H`,
whose datum read in this end lift is the datum of the positive plane for $`-H(-t)`
({name}`TauCeti.Floer.PSSPlane.perturbation_negative`), the results apply to that reversed
Hamiltonian.

## Main results

* {forward (full := TauCeti.Floer.PSSPlane.eventually_isFredholm_and_index_floerConformalSobolevOperator_preglueEnd_continuation)}`eventually_isFredholm_and_index_floerConformalSobolevOperator_preglueEnd_continuation`,
  in the namespace {name}`TauCeti.Floer.PSSPlane`: for every large $`R` the operator along the
  pre-glued plane with the continuation neck at $`2R` is Fredholm, of index
  $`\operatorname{ind}(D_u) + \operatorname{ind}(D_v)`.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in _Contact and symplectic geometry_, Publ. Newton Inst. 8 (1996), 171–200, on the
  PSS planes, their Fredholm theory and the gluing of cylinders to their ends.
* M. Schwarz, _Cohomology operations from S¹-cobordisms in Floer homology_, PhD thesis,
  ETH Zürich (1995), on gluing continuation cylinders to the ends of punctured spheres and the
  additivity of the index.
* D. McDuff and D. Salamon, _J-holomorphic curves and symplectic topology_, 2nd ed., Section 3.1
  and Chapter 10, on the index of glued Cauchy–Riemann operators.
-/

public section

noncomputable section

open Set Function Filter Topology MeasureTheory Real
open TauCeti.Complex (realChart contDiff_realChart)
open scoped ENNReal

/-! ### The linearized operator along the pre-glued plane with a continuation neck -/

namespace TauCeti.Floer.PSSPlane

open SymplecticForm ContinuousLinearMap
open StripSobolev (stripMeasure)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {G H : ℝ → V → ℝ} {J : ℝ × ℝ → V → AlmostComplexStructure V} {Je : ℝ → AlmostComplexStructure V}
  {x : ℝ → V} {u v : ℝ × ℝ → V} {T₀ R : ℝ}

/-- *Below the neck the glued operator is the operator of the plane of {lean}`G`.* Let
$`u \circ \varphi` be the loop {lean}`x` beyond the height $`T_0 \ge 0` of the end lift $`\varphi`
of the positive plane, and let {lean}`v` be {lean}`x` for $`s \le 0`. For $`R \ge T_0 + 1`, at every
point of height less than $`2R`, the coefficient field on conformal jets of the datum with the
continuation neck at $`2R` along the pre-glued plane {lean}`preglueEnd x u v R` is that of the
perturbation of {lean}`G` along {lean}`u`. -/
theorem floerConformalJetCoeff_continuationPerturbation_preglueEnd_eq (ω : SymplecticForm V)
    (hT₀ : 0 ≤ T₀)
    (hux : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → u (realChart positive.cylindricalEndLift ζ) = x ζ.2)
    (hvx : ∀ ζ : ℝ × ℝ, ζ.1 ≤ 0 → v ζ = x ζ.2) (hR : T₀ + 1 ≤ R) {z : ℝ × ℝ}
    (h : (endLiftCoord z).1 < 2 * R) :
    ω.floerConformalJetCoeff cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ positive.continuationPerturbation G H (2 * R)
          (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ positive.continuationPerturbation G H (2 * R)
          (Complex.equivRealProdCLM.symm z) y Complex.I)
        (preglueEnd x u v R) z =
      ω.floerConformalJetCoeff cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ positive.perturbation G (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ positive.perturbation G (Complex.equivRealProdCLM.symm z) y Complex.I) u z := by
  have hev : preglueEnd x u v R =ᶠ[𝓝 z] u := by
    by_cases hz : Complex.equivRealProdCLM.symm z = 0
    · obtain rfl : z = 0 := by simpa using hz
      exact preglueEnd_eventuallyEq_nhds_zero (by linarith)
    · have hc : ContinuousAt (fun w : ℝ × ℝ ↦ (endLiftCoord w).1) z := by
        simp only [endLiftCoord_apply]
        exact (positive.contDiffAt_re_endCoord hz (n := 0)).continuousAt.comp
          Complex.equivRealProdCLM.symm.continuous.continuousAt
      filter_upwards [hc.eventually_lt continuousAt_const h] with w hw
      exact preglueEnd_of_le_two_mul hT₀ hux hvx hR
        (by simpa only [endLiftCoord_apply] using hw.le)
  have hσ : positive.endSign * (positive.endCoord (Complex.equivRealProdCLM.symm z)).re ≤
      2 * R := by
    rw [endSign_positive, one_mul]
    exact (by simpa only [endLiftCoord_apply] using h.le)
  rw [ω.floerConformalJetCoeff_congr_of_eventuallyEq _ _ _ _ hev]
  exact ω.floerConformalJetCoeff_congr_data _ u rfl
    (funext fun y ↦ by rw [continuationPerturbation_of_le hσ])
    (funext fun y ↦ by rw [continuationPerturbation_of_le hσ])

/-- *Beyond the height {lean}`T₀` the glued operator is the translated continuation cylinder.* Let
$`u \circ \varphi` be the loop {lean}`x` beyond the height $`T_0 \ge 2` of the end lift $`\varphi`
of the positive plane, let {lean}`v` be {lean}`x` for $`s \le 0`, of period one in $`t`, and let the
structures beyond {lean}`T₀` be the target-independent loop $`J_e(t)`. For $`R \ge T_0 + 1` and
$`\zeta = (s, t)` with $`s > T_0`, the coefficient field on conformal jets of the datum with the
continuation neck at $`2R` along the pre-glued plane $`w_R = \operatorname{preglueEnd}(x, u, v, R)`,
at $`\varphi(\zeta)` and composed with the jet coefficient of the transfer, is the rotation
$`\cos(2\pi t) + \sin(2\pi t) J_e(t)` of the end lift ({name}`TauCeti.Floer.PSSPlane.endRotation`)
composed with the coefficient field on jets of the continuation cylinder from {lean}`G` to {lean}`H`
along {lean}`v`, at $`(s - 2R, t)`. No Floer equation is needed: $`J_e` does not depend on the
target point. -/
theorem floerConformalJetCoeff_continuationPerturbation_preglueEnd_comp_transferCoeff
    (ω : SymplecticForm V) (hG : Periodic G 1) (hH : Periodic H 1)
    (hGs : ContDiff ℝ 2 (uncurry G)) (hHs : ContDiff ℝ 2 (uncurry H)) (hT₀ : 2 ≤ T₀)
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (realChart positive.cylindricalEndLift ζ) = fun _ ↦ Je ζ.2)
    (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hux : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → u (realChart positive.cylindricalEndLift ζ) = x ζ.2)
    (hvx : ∀ ζ : ℝ × ℝ, ζ.1 ≤ 0 → v ζ = x ζ.2) (hR : T₀ + 1 ≤ R) {ζ : ℝ × ℝ} (hζ : T₀ < ζ.1)
    (hw : DifferentiableAt ℝ (preglueEnd x u v R) (realChart positive.cylindricalEndLift ζ)) :
    (ω.floerConformalJetCoeff cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ positive.continuationPerturbation G H (2 * R)
          (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ positive.continuationPerturbation G H (2 * R)
          (Complex.equivRealProdCLM.symm z) y Complex.I)
        (preglueEnd x u v R) (realChart positive.cylindricalEndLift ζ)).comp
          (endLiftBandChart.transferCoeff cylindricalWeight (fun _ ↦ 1) ζ) =
      (endRotation (Je ζ.2) ζ.2).comp
        (ω.floerJetCoeff (fun p _ ↦ (Je p.2).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          (continuationHomotopy G H) v (ζ.1 - 2 * R, ζ.2)) := by
  -- Read in the end lift, the operator of the plane is the rotated operator of the translated
  -- continuation datum, with no error term since `J_e` does not depend on the target point.
  have key := norm_floerConformalJetCoeff_continuationPerturbation_comp_transferCoeff_sub_le ω hG
    hH hGs hHs R (Je := fun t _ ↦ Je t) (by linarith) (hJeq ζ hζ.le) hw
  simp only [fderiv_const_apply, norm_zero, mul_zero, zero_mul] at key
  rw [sub_eq_zero.1 (norm_le_zero_iff.1 key)]
  congr 1
  -- Beyond `T₀` the map `w_R ∘ φ` is the translate `v(s - 2R, t)`.
  have hv : preglueEnd x u v R ∘ realChart positive.cylindricalEndLift =ᶠ[𝓝 ζ]
      fun ζ' ↦ v (ζ' - (2 * R, 0)) :=
    (continuousAt_const.eventually_lt continuous_fst.continuousAt hζ).mono fun ζ' hζ' ↦
      (preglueEnd_realChart_of_le hvp (by linarith) hux hvx hR (le_of_lt hζ')).trans
        (congrArg v (Prod.ext rfl (sub_zero _).symm))
  rw [ω.floerJetCoeff_congr_of_eventuallyEq _ _ _ hv]
  exact ω.floerJetCoeff_translate_comp_sub (fun t _ ↦ (Je t).toLinearMap.toContinuousLinearMap)
    (continuationHomotopy G H) v (2 * R) ζ

/-- *The coefficient field along the pre-glued plane is essentially bounded.* Let {lean}`G`,
{lean}`H` be period-one, jointly $`C^2` Hamiltonians, let the structures {lean}`J` be $`C^1` and,
beyond the height $`T_0 \ge 2` of the end lift $`\varphi`, the target-independent loop $`J_e(t)`,
let $`u \circ \varphi` be the loop {lean}`x` beyond {lean}`T₀`, and let {lean}`v`, of period one in
$`t`, be {lean}`x` for $`s \le 0`, with the coefficient field of the continuation cylinder along
{lean}`v` bounded by $`B_v`. If the coefficient field of $`D_u` is essentially bounded by $`B_M`,
then for $`R \ge T_0 + 1`, with $`w_R = \operatorname{preglueEnd}(x, u, v, R)` of class $`C^1`, the
coefficient field of the datum with the continuation neck at $`2R` along $`w_R` is essentially
bounded by $`\max B_M (2 (1 + B_v) B_v)`. -/
private theorem memLp_and_ae_norm_floerConformalJetCoeff_preglueEnd_continuation_le
    (ω : SymplecticForm V) (hG : Periodic G 1) (hH : Periodic H 1)
    (hGs : ContDiff ℝ 2 (uncurry G)) (hHs : ContDiff ℝ 2 (uncurry H))
    (hJ : ContDiff ℝ 1 fun q : (ℝ × ℝ) × V ↦ (J q.1 q.2).toLinearMap.toContinuousLinearMap)
    (hT₀ : 2 ≤ T₀)
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (realChart positive.cylindricalEndLift ζ) = fun _ ↦ Je ζ.2)
    (hux : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → u (realChart positive.cylindricalEndLift ζ) = x ζ.2)
    (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1) (hvx : ∀ ζ : ℝ × ℝ, ζ.1 ≤ 0 → v ζ = x ζ.2)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p _ ↦ (Je p.2).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (continuationHomotopy G H) v ζ‖ ≤ Bv)
    {BM : ℝ} (hMae : ∀ᵐ z ∂volume.restrict (univ : Set (ℝ × ℝ)),
      ‖ω.floerConformalJetCoeff cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ positive.perturbation G (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ positive.perturbation G (Complex.equivRealProdCLM.symm z) y Complex.I) u z‖ ≤
        BM)
    (hR : T₀ + 1 ≤ R) (hw : ContDiff ℝ 1 (preglueEnd x u v R)) :
    MemLp (ω.floerConformalJetCoeff cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ positive.continuationPerturbation G H (2 * R)
          (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ positive.continuationPerturbation G H (2 * R)
          (Complex.equivRealProdCLM.symm z) y Complex.I)
        (preglueEnd x u v R)) ∞ (volume.restrict (univ : Set (ℝ × ℝ))) ∧
    ∀ᵐ z ∂volume.restrict (univ : Set (ℝ × ℝ)),
      ‖ω.floerConformalJetCoeff cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ positive.continuationPerturbation G H (2 * R)
          (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ positive.continuationPerturbation G H (2 * R)
          (Complex.equivRealProdCLM.symm z) y Complex.I)
        (preglueEnd x u v R) z‖ ≤ max BM (2 * ((1 + Bv) * Bv)) := by
  -- The rotated field of the continuation cylinder is bounded by `(1 + B_v) B_v`.
  have hNB (ζ : ℝ × ℝ) : ‖(endRotation (Je ζ.2) ζ.2).comp
      (ω.floerJetCoeff (fun p _ ↦ (Je p.2).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (continuationHomotopy G H) v ζ)‖ ≤ (1 + Bv) * Bv := by
    simpa only [endRotation_def] using ω.norm_rotation_comp_floerJetCoeff_le
      (Jq := fun t _ ↦ Je t) (Real.cos_sq_add_sin_sq _) (hvB ζ)
  have hK (w : ℂ) := contDiff_uncurry_continuationPerturbation (p := positive) hG hH hGs hHs
    (2 * R) w
  have hc := ω.continuousOn_floerConformalJetCoeff isWeight_cylindricalWeight
    (J := fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ hJ.contDiffAt)
    (fun _ _ ↦ (hK 1).contDiffAt) (fun _ _ ↦ (hK Complex.I).contDiffAt) hw.contDiffOn
  refine (fun hB ↦ ⟨memLp_top_of_bound (hc.aestronglyMeasurable MeasurableSet.univ) _ hB, hB⟩) ?_
  filter_upwards [hMae] with z hMz
  -- Below the height `R` the field is that of `D_u`; beyond it, read in the end lift, it is the
  -- rotated field of the continuation cylinder.
  rcases lt_or_ge (endLiftCoord z).1 R with h | h
  · rw [floerConformalJetCoeff_continuationPerturbation_preglueEnd_eq ω (by linarith) hux hvx hR
      (by linarith)]
    exact le_max_of_le_left hMz
  · have hz : Complex.equivRealProdCLM.symm z ≠ 0 := fun h₀ ↦ by
      rw [endLiftCoord_apply, h₀, endCoord_zero, Complex.zero_re] at h
      linarith
    have hζ : (endBandCoord z).1 = (endLiftCoord z).1 := by rw [endBandCoord_apply]
    rw [← realChart_positive_endBandCoord hz]
    refine (endLiftBandChart.norm_le_two_mul_norm_comp_transferCoeff_one
      (one_le_endLiftBandChart_scale_mul_sqrt_cylindricalWeight (by linarith)) _).trans ?_
    rw [floerConformalJetCoeff_continuationPerturbation_preglueEnd_comp_transferCoeff ω hG hH hGs
      hHs hT₀ hJeq hvp hux hvx hR (by linarith)
      ((hw.differentiable one_ne_zero) _)]
    exact le_max_of_le_right (by linarith [hNB ((endBandCoord z).1 - 2 * R, (endBandCoord z).2)])

/-- *The linearized operator along the pre-glued plane with a continuation neck is glued.* Under the
hypotheses of
{forward}`eventually_isFredholm_and_index_floerConformalSobolevOperator_preglueEnd_continuation`,
without its Fredholm assumptions, let $`N` be the coefficient field of the continuation cylinder
from {lean}`G` to {lean}`H` along {lean}`v` followed by the rotation
$`\cos(2\pi t) + \sin(2\pi t) J_e(t)` of the end lift ({name}`TauCeti.Floer.PSSPlane.endRotation`).
Then $`N` is essentially bounded, the coefficient field of $`D_u` read in the end lift as
$`s \to \infty` and $`N` as $`s \to -\infty` both converge uniformly to the field
$`N(-T_0 - 2, \cdot)`, and there is a bound $`B` such that for every large $`R` the coefficient
field of the datum with the continuation neck at $`2R` along
$`w_R = \operatorname{preglueEnd}(x, u, v, R)` is essentially bounded by $`B`, equals that of $`D_u`
below the height $`R`, and, read in the end lift, equals the translate $`N(s - 2R, t)` beyond it:
the hypotheses of the linear gluing theorems at the end of the plane, with no error term. -/
theorem exists_eventually_floerConformalJetCoeff_preglueEnd_continuation_glued
    (ω : SymplecticForm V) (hG : Periodic G 1) (hH : Periodic H 1)
    (hGs : ContDiff ℝ 2 (uncurry G)) (hHs : ContDiff ℝ 2 (uncurry H))
    (hJ : ContDiff ℝ 1 fun q : (ℝ × ℝ) × V ↦ (J q.1 q.2).toLinearMap.toContinuousLinearMap)
    (hJe : ContDiff ℝ 1 fun t ↦ (Je t).toLinearMap.toContinuousLinearMap) (hT₀ : 2 ≤ T₀)
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (realChart positive.cylindricalEndLift ζ) = fun _ ↦ Je ζ.2)
    (hu : ContDiff ℝ 1 u)
    (hux : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → u (realChart positive.cylindricalEndLift ζ) = x ζ.2)
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvx : ∀ ζ : ℝ × ℝ, ζ.1 ≤ 0 → v ζ = x ζ.2)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p _ ↦ (Je p.2).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (continuationHomotopy G H) v ζ‖ ≤ Bv)
    (hM : MemLp (ω.floerConformalJetCoeff cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ positive.perturbation G (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ positive.perturbation G (Complex.equivRealProdCLM.symm z) y Complex.I) u) ∞
        (volume.restrict (univ : Set (ℝ × ℝ)))) :
    MemLp (fun ζ : ℝ × ℝ ↦ (endRotation (Je ζ.2) ζ.2).comp
        (ω.floerJetCoeff (fun p _ ↦ (Je p.2).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          (continuationHomotopy G H) v ζ)) ∞ stripMeasure ∧
    TendstoUniformlyOn (fun s t ↦ (ω.floerConformalJetCoeff cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ positive.perturbation G (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ positive.perturbation G (Complex.equivRealProdCLM.symm z) y Complex.I) u
        (realChart positive.cylindricalEndLift (s, t))).comp
          (endLiftBandChart.transferCoeff cylindricalWeight (fun _ ↦ 1) (s, t)))
      (fun t ↦ (endRotation (Je t) t).comp
        (ω.floerJetCoeff (fun p _ ↦ (Je p.2).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          (continuationHomotopy G H) v (-T₀ - 2, t))) atTop (Icc 0 1) ∧
    TendstoUniformlyOn (Function.curry fun ζ ↦ (endRotation (Je ζ.2) ζ.2).comp
        (ω.floerJetCoeff (fun p _ ↦ (Je p.2).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          (continuationHomotopy G H) v ζ))
      (fun t ↦ (endRotation (Je t) t).comp
        (ω.floerJetCoeff (fun p _ ↦ (Je p.2).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          (continuationHomotopy G H) v (-T₀ - 2, t))) atBot (Icc 0 1) ∧
    ∃ B, ∀ᶠ R in atTop,
      MemLp (ω.floerConformalJetCoeff cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z y ↦ positive.continuationPerturbation G H (2 * R)
            (Complex.equivRealProdCLM.symm z) y 1)
          (fun z y ↦ positive.continuationPerturbation G H (2 * R)
            (Complex.equivRealProdCLM.symm z) y Complex.I)
          (preglueEnd x u v R)) ∞ (volume.restrict (univ : Set (ℝ × ℝ))) ∧
      (∀ᵐ z ∂volume.restrict (univ : Set (ℝ × ℝ)),
        ‖ω.floerConformalJetCoeff cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z y ↦ positive.continuationPerturbation G H (2 * R)
            (Complex.equivRealProdCLM.symm z) y 1)
          (fun z y ↦ positive.continuationPerturbation G H (2 * R)
            (Complex.equivRealProdCLM.symm z) y Complex.I)
          (preglueEnd x u v R) z‖ ≤ B) ∧
      (∀ z : ℝ × ℝ, (endLiftCoord z).1 < R →
        ω.floerConformalJetCoeff cylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
            (fun z y ↦ positive.continuationPerturbation G H (2 * R)
              (Complex.equivRealProdCLM.symm z) y 1)
            (fun z y ↦ positive.continuationPerturbation G H (2 * R)
              (Complex.equivRealProdCLM.symm z) y Complex.I)
            (preglueEnd x u v R) z =
          ω.floerConformalJetCoeff cylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
            (fun z y ↦ positive.perturbation G (Complex.equivRealProdCLM.symm z) y 1)
            (fun z y ↦ positive.perturbation G (Complex.equivRealProdCLM.symm z) y Complex.I)
            u z) ∧
      ∀ ζ : ℝ × ℝ, R ≤ ζ.1 →
        (ω.floerConformalJetCoeff cylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
            (fun z y ↦ positive.continuationPerturbation G H (2 * R)
              (Complex.equivRealProdCLM.symm z) y 1)
            (fun z y ↦ positive.continuationPerturbation G H (2 * R)
              (Complex.equivRealProdCLM.symm z) y Complex.I)
            (preglueEnd x u v R) (realChart positive.cylindricalEndLift ζ)).comp
              (endLiftBandChart.transferCoeff cylindricalWeight (fun _ ↦ 1) ζ) =
          (endRotation (Je ζ.2) ζ.2).comp
            (ω.floerJetCoeff (fun p _ ↦ (Je p.2).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
              (continuationHomotopy G H) v (ζ.1 - 2 * R, ζ.2)) := by
  -- The loop `x = v(0, ·)` is `C¹` and of period one, so the pre-glued planes are `C¹`.
  have hxv : x = fun t ↦ v (0, t) := funext fun t ↦ (hvx (0, t) le_rfl).symm
  have hw (R : ℝ) (hR : T₀ + 1 ≤ R) : ContDiff ℝ 1 (preglueEnd x u v R) :=
    contDiff_preglueEnd (hxv ▸ hv.comp (contDiff_prodMk_right 0)) (hxv ▸ hvp 0) hu hv hvp
      (by linarith)
  obtain ⟨hRot, -, hFv⟩ := memLp_endRotation_and_floerJetCoeff ω (Je := fun t _ ↦ Je t)
    (contDiff_uncurry_continuationHomotopy hGs hHs) (hJe.comp contDiff_fst) hv hvB
  have hchart (R : ℝ) (hR : T₀ + 1 ≤ R) (ζ : ℝ × ℝ) (hζ : T₀ < ζ.1) :=
    floerConformalJetCoeff_continuationPerturbation_preglueEnd_comp_transferCoeff ω hG hH hGs hHs
      hT₀ hJeq hvp hux hvx hR hζ ((hw R hR).differentiable one_ne_zero _)
  -- Read in the end lift, the coefficient field of `D_u` between `T₀` and `2R` is that of the
  -- continuation cylinder at `s - 2R`, for every `R ≥ T₀ + 1`.
  have hMN (R : ℝ) (hR : T₀ + 1 ≤ R) (ζ : ℝ × ℝ) (hζ : T₀ < ζ.1) (hζR : ζ.1 < 2 * R) :
      (ω.floerConformalJetCoeff cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ positive.perturbation G (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ positive.perturbation G (Complex.equivRealProdCLM.symm z) y Complex.I) u
        (realChart positive.cylindricalEndLift ζ)).comp
          (endLiftBandChart.transferCoeff cylindricalWeight (fun _ ↦ 1) ζ) =
        (endRotation (Je ζ.2) ζ.2).comp
          (ω.floerJetCoeff (fun p _ ↦ (Je p.2).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
            (continuationHomotopy G H) v (ζ.1 - 2 * R, ζ.2)) := by
    rw [← floerConformalJetCoeff_continuationPerturbation_preglueEnd_eq ω (by linarith) hux hvx hR
      (by rwa [endLiftCoord_apply, re_endCoord_realChart_cylindricalEndLift])]
    exact hchart R hR ζ hζ
  -- Both fields are eventually the stationary end field `N(-T₀ - 2, t)`.
  obtain ⟨hMG, hNG⟩ := tendstoUniformlyOn_of_eq_translate
    (M := fun ζ ↦ (ω.floerConformalJetCoeff cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ positive.perturbation G (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ positive.perturbation G (Complex.equivRealProdCLM.symm z) y Complex.I) u
      (realChart positive.cylindricalEndLift ζ)).comp
        (endLiftBandChart.transferCoeff cylindricalWeight (fun _ ↦ 1) ζ))
    (N := fun ζ ↦ (endRotation (Je ζ.2) ζ.2).comp
      (ω.floerJetCoeff (fun p _ ↦ (Je p.2).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (continuationHomotopy G H) v ζ)) (by linarith) hMN
  obtain ⟨BM, hMae⟩ : ∃ BM, ∀ᵐ z ∂volume.restrict (univ : Set (ℝ × ℝ)),
      ‖ω.floerConformalJetCoeff cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ positive.perturbation G (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ positive.perturbation G (Complex.equivRealProdCLM.symm z) y Complex.I) u z‖ ≤
        BM :=
    ⟨_, ae_le_lpNorm_exponent_top hM⟩
  refine ⟨hRot.clm_comp ∞ hFv, hMG, hNG, max BM (2 * ((1 + Bv) * Bv)), ?_⟩
  filter_upwards [eventually_ge_atTop (T₀ + 1)] with R hR
  obtain ⟨hM', hM'B⟩ := memLp_and_ae_norm_floerConformalJetCoeff_preglueEnd_continuation_le ω hG
    hH hGs hHs hJ hT₀ hJeq hux hvp hvx hvB hMae hR (hw R hR)
  exact ⟨hM', hM'B, fun z h ↦
    floerConformalJetCoeff_continuationPerturbation_preglueEnd_eq ω (by linarith) hux hvx hR
      (by linarith), fun ζ hζ ↦ hchart R hR ζ (by linarith)⟩

/-- *The linearized operator along the pre-glued plane with a continuation neck is glued, within
every $`\delta > 0`.* Under the hypotheses of
{name}`exists_eventually_floerConformalJetCoeff_preglueEnd_continuation_glued`, the coefficient
field of $`D_u` read in the end lift as $`s \to \infty` and the rotated coefficient field $`N` of
the continuation cylinder as $`s \to -\infty` converge uniformly to the same limit, and there is a
bound $`B` such that, for every $`\delta > 0` and every large $`R`, the coefficient field of the
datum with the continuation neck at $`2R` along $`w_R = \operatorname{preglueEnd}(x, u, v, R)` is
essentially bounded by $`B`, within $`\delta` of that of $`D_u` below the height $`R`, and, read in
the end lift, within $`\delta` of the translate $`N(s - 2R, t)` beyond it: the glued hypothesis of
the linear gluing theorems at the end of the plane, such as
{name (scope := "TauCeti.Geometry.Symplectic.Floer.Plane.Pregluing.Kernel")}`TauCeti.Floer.PSSPlane.eventually_forall_projKerOfRightInverse_endPreglue_bijective_of_glued`.
-/
theorem exists_forall_pos_eventually_floerConformalJetCoeff_preglueEnd_continuation_glued
    (ω : SymplecticForm V) (hG : Periodic G 1) (hH : Periodic H 1)
    (hGs : ContDiff ℝ 2 (uncurry G)) (hHs : ContDiff ℝ 2 (uncurry H))
    (hJ : ContDiff ℝ 1 fun q : (ℝ × ℝ) × V ↦ (J q.1 q.2).toLinearMap.toContinuousLinearMap)
    (hJe : ContDiff ℝ 1 fun t ↦ (Je t).toLinearMap.toContinuousLinearMap) (hT₀ : 2 ≤ T₀)
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (realChart positive.cylindricalEndLift ζ) = fun _ ↦ Je ζ.2)
    (hu : ContDiff ℝ 1 u)
    (hux : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → u (realChart positive.cylindricalEndLift ζ) = x ζ.2)
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvx : ∀ ζ : ℝ × ℝ, ζ.1 ≤ 0 → v ζ = x ζ.2)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p _ ↦ (Je p.2).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (continuationHomotopy G H) v ζ‖ ≤ Bv)
    (hM : MemLp (ω.floerConformalJetCoeff cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ positive.perturbation G (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ positive.perturbation G (Complex.equivRealProdCLM.symm z) y Complex.I) u) ∞
        (volume.restrict (univ : Set (ℝ × ℝ)))) :
    TendstoUniformlyOn (fun s t ↦ (ω.floerConformalJetCoeff cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ positive.perturbation G (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ positive.perturbation G (Complex.equivRealProdCLM.symm z) y Complex.I) u
        (realChart positive.cylindricalEndLift (s, t))).comp
          (endLiftBandChart.transferCoeff cylindricalWeight (fun _ ↦ 1) (s, t)))
      (fun t ↦ (endRotation (Je t) t).comp
        (ω.floerJetCoeff (fun p _ ↦ (Je p.2).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          (continuationHomotopy G H) v (-T₀ - 2, t))) atTop (Icc 0 1) ∧
    TendstoUniformlyOn (Function.curry fun ζ ↦ (endRotation (Je ζ.2) ζ.2).comp
        (ω.floerJetCoeff (fun p _ ↦ (Je p.2).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          (continuationHomotopy G H) v ζ))
      (fun t ↦ (endRotation (Je t) t).comp
        (ω.floerJetCoeff (fun p _ ↦ (Je p.2).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          (continuationHomotopy G H) v (-T₀ - 2, t))) atBot (Icc 0 1) ∧
    ∃ B, ∀ δ > 0, ∀ᶠ R in atTop,
      MemLp (ω.floerConformalJetCoeff cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z y ↦ positive.continuationPerturbation G H (2 * R)
            (Complex.equivRealProdCLM.symm z) y 1)
          (fun z y ↦ positive.continuationPerturbation G H (2 * R)
            (Complex.equivRealProdCLM.symm z) y Complex.I)
          (preglueEnd x u v R)) ∞ (volume.restrict (univ : Set (ℝ × ℝ))) ∧
      (∀ᵐ z ∂volume.restrict (univ : Set (ℝ × ℝ)),
        ‖ω.floerConformalJetCoeff cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z y ↦ positive.continuationPerturbation G H (2 * R)
            (Complex.equivRealProdCLM.symm z) y 1)
          (fun z y ↦ positive.continuationPerturbation G H (2 * R)
            (Complex.equivRealProdCLM.symm z) y Complex.I)
          (preglueEnd x u v R) z‖ ≤ B) ∧
      (∀ᵐ z ∂volume.restrict (univ : Set (ℝ × ℝ)), (endLiftCoord z).1 < R →
        ‖ω.floerConformalJetCoeff cylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
            (fun z y ↦ positive.continuationPerturbation G H (2 * R)
              (Complex.equivRealProdCLM.symm z) y 1)
            (fun z y ↦ positive.continuationPerturbation G H (2 * R)
              (Complex.equivRealProdCLM.symm z) y Complex.I)
            (preglueEnd x u v R) z -
          ω.floerConformalJetCoeff cylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
            (fun z y ↦ positive.perturbation G (Complex.equivRealProdCLM.symm z) y 1)
            (fun z y ↦ positive.perturbation G (Complex.equivRealProdCLM.symm z) y Complex.I)
            u z‖ ≤ δ) ∧
      (∀ᵐ ζ ∂stripMeasure, R ≤ ζ.1 →
        ‖(ω.floerConformalJetCoeff cylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
            (fun z y ↦ positive.continuationPerturbation G H (2 * R)
              (Complex.equivRealProdCLM.symm z) y 1)
            (fun z y ↦ positive.continuationPerturbation G H (2 * R)
              (Complex.equivRealProdCLM.symm z) y Complex.I)
            (preglueEnd x u v R) (realChart positive.cylindricalEndLift ζ)).comp
              (endLiftBandChart.transferCoeff cylindricalWeight (fun _ ↦ 1) ζ) -
          (endRotation (Je ζ.2) ζ.2).comp
            (ω.floerJetCoeff (fun p _ ↦ (Je p.2).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
              (continuationHomotopy G H) v (ζ.1 - 2 * R, ζ.2))‖ ≤ δ) := by
  obtain ⟨-, hMG, hNG, B, hglued⟩ :=
    exists_eventually_floerConformalJetCoeff_preglueEnd_continuation_glued ω hG hH hGs hHs hJ hJe
      hT₀ hJeq hu hux hv hvp hvx hvB hM
  -- The coefficient field along `w_R` is glued from those along `u` and `v` with no error term,
  -- so within every `δ > 0`.
  exact ⟨hMG, hNG, B, fun δ hδ ↦ hglued.mono fun R ⟨hM', hM'B, hcore, hend⟩ ↦
    ⟨hM', hM'B, .of_forall fun z hz ↦ (norm_sub_eq_zero_iff.2 (hcore z hz)).le.trans hδ.le,
      .of_forall fun ζ hζ ↦ (norm_sub_eq_zero_iff.2 (hend ζ hζ)).le.trans hδ.le⟩⟩

/-- *Index additivity for a continuation cylinder glued into the end of a PSS plane.* Let {lean}`G`
and {lean}`H` be period-one, jointly $`C^2` Hamiltonians. Let {lean}`J` be a $`C^1` family of almost
complex structures on the positive PSS plane which beyond the height $`T_0 \ge 2` of the end lift
$`\varphi(s, t) = \exp(2\pi (s + i t))` is a $`C^1` loop $`J_e(t)` not depending on the target
point. Let {lean}`u` be a $`C^1` map of the plane with $`u \circ \varphi = x` beyond the height
{lean}`T₀`, for a loop {lean}`x`, and {lean}`v` a $`C^1` map of the cylinder, of period one in $`t`,
with $`v = x` for $`s \le 0`, along which the coefficient field of the continuation cylinder from
{lean}`G` to {lean}`H` with the structures $`J_e(t)` is bounded. If the realization
$`D_u : W^{1,2}(\mathbb{C}) \to L^2(\mathbb{C})` of the linearized operator of the perturbation of
the plane given by {lean}`G`, whose coefficients are essentially bounded, and the realization
$`D_v : W^{1,2}(\mathbb{R} \times S^1) \to L^2` of the linearized operator of the continuation
cylinder are Fredholm, then for every large $`R` the realization of the linearized operator of the
datum with the continuation neck at $`2R` ({name}`TauCeti.Floer.PSSPlane.continuationPerturbation`)
along the pre-glued plane $`\operatorname{preglueEnd}(x, u, v, R)` is Fredholm, of index
$`\operatorname{ind}(D_u) + \operatorname{ind}(D_v)`. -/
theorem eventually_isFredholm_and_index_floerConformalSobolevOperator_preglueEnd_continuation
    (ω : SymplecticForm V) (hG : Periodic G 1) (hH : Periodic H 1)
    (hGs : ContDiff ℝ 2 (uncurry G)) (hHs : ContDiff ℝ 2 (uncurry H))
    (hJ : ContDiff ℝ 1 fun q : (ℝ × ℝ) × V ↦ (J q.1 q.2).toLinearMap.toContinuousLinearMap)
    (hJe : ContDiff ℝ 1 fun t ↦ (Je t).toLinearMap.toContinuousLinearMap) (hT₀ : 2 ≤ T₀)
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (realChart positive.cylindricalEndLift ζ) = fun _ ↦ Je ζ.2)
    (hu : ContDiff ℝ 1 u)
    (hux : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → u (realChart positive.cylindricalEndLift ζ) = x ζ.2)
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvx : ∀ ζ : ℝ × ℝ, ζ.1 ≤ 0 → v ζ = x ζ.2)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p _ ↦ (Je p.2).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (continuationHomotopy G H) v ζ‖ ≤ Bv)
    (hM : MemLp (ω.floerConformalJetCoeff cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ positive.perturbation G (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ positive.perturbation G (Complex.equivRealProdCLM.symm z) y Complex.I) u) ∞
        (volume.restrict (univ : Set (ℝ × ℝ))))
    (hDu : (ω.floerConformalSobolevOperator univ cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ positive.perturbation G (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ positive.perturbation G (Complex.equivRealProdCLM.symm z) y Complex.I)
      u).IsFredholm)
    (hDv : (ω.floerSobolevOperator 2 (fun p _ ↦ (Je p.2).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (continuationHomotopy G H) v).IsFredholm) :
    ∀ᶠ R in atTop,
      (ω.floerConformalSobolevOperator univ cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z y ↦ positive.continuationPerturbation G H (2 * R)
            (Complex.equivRealProdCLM.symm z) y 1)
          (fun z y ↦ positive.continuationPerturbation G H (2 * R)
            (Complex.equivRealProdCLM.symm z) y Complex.I)
          (preglueEnd x u v R)).IsFredholm ∧
        (ω.floerConformalSobolevOperator univ cylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
            (fun z y ↦ positive.continuationPerturbation G H (2 * R)
              (Complex.equivRealProdCLM.symm z) y 1)
            (fun z y ↦ positive.continuationPerturbation G H (2 * R)
              (Complex.equivRealProdCLM.symm z) y Complex.I)
            (preglueEnd x u v R)).index =
          (ω.floerConformalSobolevOperator univ cylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
            (fun z y ↦ positive.perturbation G (Complex.equivRealProdCLM.symm z) y 1)
            (fun z y ↦ positive.perturbation G (Complex.equivRealProdCLM.symm z) y Complex.I)
            u).index +
          (ω.floerSobolevOperator 2 (fun p _ ↦ (Je p.2).toLinearMap.toContinuousLinearMap)
            (fun _ _ ↦ 0) (continuationHomotopy G H) v).index := by
  obtain ⟨hN, hMG, hNG, B, hglued⟩ :=
    exists_eventually_floerConformalJetCoeff_preglueEnd_continuation_glued ω hG hH hGs hHs hJ hJe
      hT₀ hJeq hu hux hv hvp hvx hvB hM
  obtain ⟨hRot, hRot', hFv⟩ := memLp_endRotation_and_floerJetCoeff ω (Je := fun t _ ↦ Je t)
    (contDiff_uncurry_continuationHomotopy hGs hHs) (hJe.comp contDiff_fst) hv hvB
  rw [floerConformalSobolevOperator_def] at hDu
  rw [floerSobolevOperator_def] at hDv
  -- The rotation of the end lift is invertible, so rotating `D_v` keeps it Fredholm of the same
  -- index.
  obtain ⟨hDv', hindv⟩ := isFredholm_and_index_jetOperator_endRotation_comp hRot hRot' hFv hDv
  -- The index additivity of the linear gluing at the end of the plane, with no error term.
  obtain ⟨δ, hδ, R₀, hglue⟩ :=
    exists_forall_ge_isFredholm_and_index_jetOperator_endGluing_eq hM hN hMG hNG hDu hDv' B
  filter_upwards [hglued, eventually_ge_atTop R₀] with R ⟨hM', hM'B, hcore, hend⟩ hR
  obtain ⟨hF, hind⟩ := hglue R hR _ hM' hM'B
    (.of_forall fun z hzR ↦ by
      rw [hcore z hzR, sub_self, norm_zero]
      exact hδ.le)
    (.of_forall fun ζ hζR ↦ by
      rw [hend ζ hζR, sub_self, norm_zero]
      exact hδ.le)
  rw [hindv] at hind
  simp only [floerConformalSobolevOperator_def, floerSobolevOperator_def]
  exact ⟨hF, hind⟩

end TauCeti.Floer.PSSPlane
