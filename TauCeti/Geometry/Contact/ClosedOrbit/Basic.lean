/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Contact.Flow
public import TauCeti.Geometry.Contact.StableHamiltonian.ClosedOrbit.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.AddCircle
public import TauCeti.Geometry.Manifold.VectorField.AddCircle
import scripts.DocRoles

set_option doc.verso true

/-!
# Closed Reeb orbits

Let $`\alpha` be a contact form on a boundaryless smooth manifold $`M`, with contact distribution
$`\xi = \ker \alpha` ({name}`TauCeti.SmoothForm.kerDistribution`), Reeb vector field $`R_{\alpha}`
({name}`TauCeti.SmoothForm.reebVectorField`) and complete Reeb flow
{name (full := TauCeti.SmoothForm.IsContactForm.reebFlow)}`IsContactForm.reebFlow` (from
{module}`TauCeti.Geometry.Contact.Flow`). The Reeb flow is the characteristic flow of the stable
Hamiltonian structure $`(\alpha, d\alpha)`
({name}`TauCeti.SmoothForm.IsContactForm.isStableHamiltonian`), and
{name (full := TauCeti.SmoothForm.IsContactForm.reebFlow)}`IsContactForm.reebFlow` is reducible to
it, so its periodic trajectories, their linearized return maps, nondegeneracy and finiteness below
an action bound are those of {module}`TauCeti.Geometry.Contact.StableHamiltonian.ClosedOrbit.Basic`,
applied to {name}`TauCeti.SmoothForm.IsContactForm.isStableHamiltonian` of hα: a closed Reeb orbit
$`\gamma` in {name}`Flow.ClosedOrbit` of the Reeb flow
{name (full := TauCeti.SmoothForm.IsContactForm.reebFlow)}`reebFlow` of hα and hc is nondegenerate
when {name}`TauCeti.SmoothForm.IsStableHamiltonian.IsNondegenerateOrbit` holds for it and
{name}`TauCeti.SmoothForm.IsContactForm.isStableHamiltonian` of hα, the completeness proof being
read off from the type of $`\gamma`. The action of a closed Reeb orbit is the contact action, and
equals its period
({name}`TauCeti.SmoothForm.IsStableHamiltonian.pathIntegral_periodicTrajectory`).

The comparison of the linearized Reeb return map with the normal return derivative of a Poincaré
section is likewise the general
{name (full := TauCeti.SmoothForm.IsStableHamiltonian.kerSectionEquivKerDistribution_conj_normalReturnDerivative)}`IsStableHamiltonian.kerSectionEquivKerDistribution_conj_normalReturnDerivative`,
applied to {name}`TauCeti.SmoothForm.IsContactForm.isStableHamiltonian` of hα.

This file adds what is specific to contact forms.

* *Circle witness* ({forward}`AddCircle.isContactForm_timeForm`,
  {forward}`AddCircle.isNondegenerateOrbit_timeForm`,
  {forward}`AddCircle.multiplicity_mk_primitiveTrajectory`): on the $`1`-dimensional circle
  $`\operatorname{AddCircle}(p)` ($`p > 0`), $`\operatorname{timeForm}(p)` is a contact form with
  trivial contact hyperplane $`\bot`, Reeb field
  {forward_lean (ns := AddCircle)}`AddCircle.timeVectorField p`, Reeb flow
  {forward_lean}`AddCircle.translationFlow p` ({forward}`AddCircle.reebFlow_timeForm`; it is also
  the characteristic flow of $`(dt_p, d(dt_p))`, {forward}`AddCircle.characteristicFlow_timeForm`),
  and every closed Reeb orbit (primitive of period $`p` and all $`k`-fold covers of period
  $`k \cdot p`) is nondegenerate.

## References

* F. Bourgeois, Y. Eliashberg, H. Hofer, K. Wysocki, and E. Zehnder,
  _Compactness results in Symplectic Field Theory_, Geom. Topol. 7 (2003), 799–888, Section 2.3.
* Y. Eliashberg, A. Givental, and H. Hofer, _Introduction to Symplectic Field Theory_,
  GAFA 2000, Visions in Mathematics, Part II, 560–673, Section 1.2.
* H. Geiges, _An Introduction to Contact Topology_, Cambridge University Press, 2008,
  Sections 1.1 and 2.3.
-/

public section

noncomputable section

open Function Manifold Module Set Filter
open scoped ContDiff Manifold Topology

/-! ### Non-vacuity model: the contact circle {forward_lean}`AddCircle (p : ℝ)` -/

namespace AddCircle

open TauCeti TauCeti.SmoothForm

variable (p : ℝ) [Fact (0 < p)]

/-- On the circle {lean}`AddCircle p`, the contact hyperplane $`\ker(\operatorname{timeForm}(p))` is
trivial ($`\bot`). -/
@[simp]
theorem kerDistribution_timeForm (x : AddCircle p) :
    (timeForm p).kerDistribution x = ⊥ :=
  Submodule.ext fun v ↦ by
    rw [mem_kerDistribution, Submodule.mem_bot, timeForm_apply, Matrix.cons_val_zero]
    rfl

/-- The time form $`dt_p` on {lean}`AddCircle p` ($`p > 0`) is a contact form in dimension $`1`: it
vanishes nowhere, and $`d(dt_p) = 0` is vacuously nondegenerate on $`\ker (dt_p) = \bot`. -/
theorem isContactForm_timeForm : (timeForm p).IsContactForm :=
  isContactForm_iff.2 fun x ↦ ⟨⟨(1 : ℝ), by simp⟩, fun v hv _ ↦ by
    have hv0 : v ∈ (timeForm p).kerDistribution x := mem_kerDistribution.2 hv
    rwa [kerDistribution_timeForm, Submodule.mem_bot] at hv0⟩

/-- The Reeb vector field of {lean}`AddCircle.timeForm p` is the unit vector field $`\partial_t`. -/
@[simp]
theorem reebVectorField_timeForm : (timeForm p).reebVectorField = timeVectorField p := by
  funext x
  symm
  rw [(isContactForm_timeForm p).eq_reebVectorField_iff_kerDistribution]
  refine ⟨by simp, fun w hw ↦ ?_⟩
  have hw0 : w = 0 := by
    have hm : w ∈ (timeForm p).kerDistribution x := mem_kerDistribution.2 hw
    rwa [kerDistribution_timeForm, Submodule.mem_bot] at hm
  rw [hw0]
  exact ((mextDeriv (timeForm p).val) x).map_coord_zero 1 rfl

/-- The global Reeb flow of {lean}`AddCircle.timeForm p` is the translation flow of
{lean}`AddCircle p`. -/
@[simp]
theorem reebFlow_timeForm (hc : IsCompleteVectorField (timeForm p).reebVectorField) :
    (isContactForm_timeForm p).reebFlow hc = translationFlow p :=
  Flow.ext fun t x ↦ by
    rw [IsContactForm.reebFlow_apply]
    have hγ : IsMIntegralCurve (fun s ↦ translationFlow p s x) (timeForm p).reebVectorField := by
      rw [reebVectorField_timeForm]
      exact isMIntegralCurve_translationFlow p x
    simpa using flowOf_eq_of_isMIntegralCurve
      ((isContactForm_timeForm p).contMDiff_reebVectorField.of_le (by simp)) hγ t

/-- The characteristic flow of the contact form $`dt` on {lean}`AddCircle p`, with
$`\omega = d(dt)`, is the translation flow. -/
@[simp]
theorem characteristicFlow_timeForm
    (hc : IsCompleteVectorField
      ((timeForm p).characteristicVectorField (mextDerivₗ 𝓘(ℝ) 1 (timeForm p)))) :
    (isContactForm_timeForm p).isStableHamiltonian.characteristicFlow hc = translationFlow p :=
  reebFlow_timeForm p (characteristicVectorField_mextDerivₗ (timeForm p) ▸ hc)

/-- Every closed Reeb orbit of {lean}`AddCircle.timeForm p` (primitive and multiply covered alike)
is nondegenerate, since the contact hyperplane $`\bot` has no nonzero vectors. -/
theorem isNondegenerateOrbit_timeForm (hc : IsCompleteVectorField (timeForm p).reebVectorField)
    (γ : Flow.ClosedOrbit ((isContactForm_timeForm p).reebFlow hc)) :
    (isContactForm_timeForm p).isStableHamiltonian.IsNondegenerateOrbit _ γ := by
  induction γ using Flow.ClosedOrbit.ind with | h δ => ?_
  refine (IsStableHamiltonian.isNondegenerateOrbit_mk_iff _ _ δ).2 fun h1 ↦ ?_
  obtain ⟨v, hv⟩ := h1.exists_hasEigenvector
  have hv0 : v.val ∈ (⊥ : Submodule ℝ (TangentSpace 𝓘(ℝ) δ.point)) :=
    kerDistribution_timeForm p δ.point ▸ v.property
  exact hv.2 (Subtype.ext ((Submodule.mem_bot ℝ).1 hv0))

/-- The canonical primitive periodic trajectory of {lean}`AddCircle.translationFlow p` starting at
$`0` with period {lean}`p`. Together with its $`k`-fold iterates
({name}`Flow.PeriodicTrajectory.iterate`), it witnesses that closed Reeb orbits of arbitrary
multiplicity $`k : \mathbb{N}+` exist and satisfy
{name}`IsStableHamiltonian.finite_closedOrbit_period_le` on {lean}`AddCircle p`. -/
def primitiveTrajectory : Flow.PeriodicTrajectory (translationFlow p) where
  point := 0
  period := p
  period_pos := Fact.out
  apply_period := by simp
  exists_apply_ne := ⟨p / 2, by simpa using period_div_two_coe_ne_zero (p := p)⟩

@[simp]
theorem primitiveTrajectory_point : (primitiveTrajectory p).point = 0 := by
  unfold primitiveTrajectory
  rfl

@[simp]
theorem primitiveTrajectory_period : (primitiveTrajectory p).period = p := by
  unfold primitiveTrajectory
  rfl

/-- The canonical trajectory of period {lean}`p` on {lean}`AddCircle p` has covering multiplicity
$`1`. -/
@[simp]
theorem multiplicity_mk_primitiveTrajectory :
    (Flow.ClosedOrbit.mk (primitiveTrajectory p)).multiplicity = 1 := by
  have hp0 : (0 : ℝ) < p := Fact.out
  have hmin : (translationFlow p).minimalPeriod (0 : AddCircle p) = p := by
    refine le_antisymm ((translationFlow p).minimalPeriod_le (by simp) hp0) ?_
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1
      ((translationFlow_apply_eq_self_iff p).1 ((translationFlow p).apply_minimalPeriod 0))
    have hmpos : 0 < (translationFlow p).minimalPeriod (0 : AddCircle p) := by
      simpa using (primitiveTrajectory p).minimalPeriod_pos
    have hk1 : 1 ≤ k := by
      by_contra! hk0
      have hk0' : k ≤ 0 := by omega
      have hnonpos := mul_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.2 hk0') hp0.le
      rw [zsmul_eq_mul] at hk
      linarith
    have hk1' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    rw [zsmul_eq_mul] at hk
    nlinarith
  have hm := (Flow.ClosedOrbit.mk (primitiveTrajectory p)).multiplicity_mul_minimalPeriod
  rw [Flow.ClosedOrbit.minimalPeriod_mk, Flow.ClosedOrbit.period_mk, primitiveTrajectory_point,
    primitiveTrajectory_period, hmin] at hm
  have hcast : (((Flow.ClosedOrbit.mk (primitiveTrajectory p)).multiplicity : ℕ) : ℝ) = 1 := by
    nlinarith
  exact PNat.coe_injective (by exact_mod_cast hcast)

end AddCircle
