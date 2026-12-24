/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.Probability.Gibbs.Specification
public import TauCeti.Probability.Gibbs.Extreme
public import TauCeti.MeasureTheory.Group.ErgodicExtreme
public import TauCeti.Algebra.Group.TypeTags.Countable
import TauCeti.Dynamics.Ergodic.Action.TimeMap
import TauCeti.Probability.Process.Tail.ProperAction
import scripts.DocRoles

set_option doc.verso true

/-!
# Checks for the face property of invariant Gibbs measures

On the subshift $`X_0` of the two constant configurations
{forward (full := TauCeti.Examples.GibbsExtreme.zeroBar)}`zeroBar` and
{forward (full := TauCeti.Examples.GibbsExtreme.oneBar)}`oneBar` of {lean}`ℤ → Bool`, with the
identity specification $`\gamma_{\Lambda}(\cdot | \omega) = \delta_{\omega}`
({name}`TauCeti.Examples.GibbsSpecification.idSpec`), the shift fixes both points of $`X_0`, so
every probability measure on $`X_0` is invariant and Gibbs:
$`\mathcal{G}_{\mathrm{inv}}(\gamma) = \mathfrak{P}_{\mathrm{inv}}(X_0)`
({forward (full := TauCeti.Examples.GibbsExtreme.gibbsInvariant_idSpec)}`gibbsInvariant_idSpec`),
and the face property of {name}`TauCeti.Specification.isExtreme_gibbsInvariant` holds trivially. The
Dirac masses at {forward (full := TauCeti.Examples.GibbsExtreme.zeroBar)}`zeroBar` and
{forward (full := TauCeti.Examples.GibbsExtreme.oneBar)}`oneBar` are ergodic, hence extreme in
$`\mathcal{G}_{\mathrm{inv}}(\gamma)`; their midpoint gives the invariant event
{forward_lean (ns := TauCeti.Examples.GibbsExtreme)}`({oneBar} : Set _)` measure $`1/2`, so it is
not ergodic and not extreme.

The hypothesis of the face property, that the translations of $`\mathbb{Z}` move every finite set
off every finite set, is {name}`TauCeti.Probability.exists_forall_smul_notMem_self`.
-/

open MeasureTheory Set TauCeti.MeasureTheory
open scoped ENNReal

public noncomputable section

namespace TauCeti.Examples.GibbsExtreme

open TauCeti TauCeti.Examples.GibbsSpecification

/-- The shift fixes every point of {name}`X₀`. -/
theorem smul_X₀ (g : Multiplicative ℤ) (ω : X₀) : g • ω = ω :=
  Subtype.ext (by rw [Subshift.coe_smul]; exact funext fun i => X₀_val_apply_eq ω _ i)

/-- Every measure on {name}`X₀` is invariant under the shift. -/
instance smulInvariantMeasure_X₀ (μ : Measure X₀) :
    SMulInvariantMeasure (Multiplicative ℤ) X₀ μ :=
  ⟨fun g s _ => by simp only [smul_X₀, preimage_id']⟩

/-- *$`\mathcal{G}_{\mathrm{inv}} = \mathfrak{P}_{\mathrm{inv}}` for the identity specification.*
Every invariant probability measure on {name}`X₀` is Gibbs for the identity specification. -/
theorem gibbsInvariant_idSpec :
    idSpec.gibbsInvariant = invariantMeasuresOfMeasureUnivEq (Multiplicative ℤ) X₀ 1 := by
  ext μ
  exact ⟨fun h => (Specification.mem_gibbsInvariant_iff.1 h).1, fun h =>
    Specification.mem_gibbsInvariant_iff.2 ⟨h, isGibbs_idSpec μ⟩⟩

/-- The constant configuration {name}`zeroBar`. -/
def zeroBar : X₀ := ⟨fun _ => false, (mem_X₀_iff _).2 fun _ _ => rfl⟩

/-- The constant configuration {name}`oneBar`. -/
def oneBar : X₀ := ⟨fun _ => true, (mem_X₀_iff _).2 fun _ _ => rfl⟩

/-- The two constant configurations differ. -/
theorem zeroBar_ne_oneBar : zeroBar ≠ oneBar := fun h => by
  simpa [zeroBar, oneBar] using congrFun (congrArg Subtype.val h) 1

/-- The Dirac masses at {name}`zeroBar` and {name}`oneBar` are extreme invariant Gibbs measures for
the identity specification. -/
theorem dirac_mem_extremePoints_gibbsInvariant (ω : X₀) :
    Measure.dirac ω ∈ extremePoints ℝ≥0∞ idSpec.gibbsInvariant := by
  have hmem : Measure.dirac ω ∈ idSpec.gibbsInvariant := by
    rw [gibbsInvariant_idSpec]
    exact mem_invariantMeasuresOfMeasureUnivEq_iff.2 ⟨inferInstance, by simp⟩
  exact (idSpec.mem_extremePoints_gibbsInvariant_iff_ergodicSMul
    Probability.exists_forall_smul_notMem_self hmem).2 (ergodicSMul_dirac ω)

/-- The midpoint of the Dirac masses at {name}`zeroBar` and {name}`oneBar`. -/
def diracMidpoint : Measure X₀ :=
  (2 : ℝ≥0∞)⁻¹ • Measure.dirac zeroBar + (2 : ℝ≥0∞)⁻¹ • Measure.dirac oneBar

/-- The invariant event {forward_lean (ns := TauCeti.Examples.GibbsExtreme)}`({oneBar} : Set X₀)`
has measure $`1/2` under the midpoint. -/
theorem diracMidpoint_singleton_oneBar : diracMidpoint {oneBar} = 2⁻¹ := by
  simp [diracMidpoint, zeroBar_ne_oneBar]

/-- The midpoint is a probability measure. -/
theorem diracMidpoint_univ : diracMidpoint univ = 1 := by
  simp [diracMidpoint, ENNReal.inv_two_add_inv_two]

/-- The midpoint is an invariant Gibbs measure. -/
theorem diracMidpoint_mem_gibbsInvariant : diracMidpoint ∈ idSpec.gibbsInvariant := by
  rw [gibbsInvariant_idSpec]
  exact mem_invariantMeasuresOfMeasureUnivEq_iff.2 ⟨inferInstance, diracMidpoint_univ⟩

/-- *The midpoint is not ergodic*: the invariant event
{forward_lean (ns := TauCeti.Examples.GibbsExtreme)}`({oneBar} : Set X₀)` has measure $`1/2`. -/
theorem not_ergodicSMul_diracMidpoint : ¬ ErgodicSMul (Multiplicative ℤ) X₀ diracMidpoint :=
  not_ergodicSMul_of_forall_smul_eq smul_X₀ (measurableSet_singleton oneBar).nullMeasurableSet
    (by simp [diracMidpoint_singleton_oneBar])
    (by rw [measure_compl (measurableSet_singleton _) (by simp [diracMidpoint_singleton_oneBar]),
      diracMidpoint_univ, diracMidpoint_singleton_oneBar]; norm_num)

/-- The midpoint is not extreme among the invariant Gibbs measures. -/
theorem diracMidpoint_notMem_extremePoints_gibbsInvariant :
    diracMidpoint ∉ extremePoints ℝ≥0∞ idSpec.gibbsInvariant := fun h =>
  not_ergodicSMul_diracMidpoint ((idSpec.mem_extremePoints_gibbsInvariant_iff_ergodicSMul
    Probability.exists_forall_smul_notMem_self diracMidpoint_mem_gibbsInvariant).1 h)

end TauCeti.Examples.GibbsExtreme
