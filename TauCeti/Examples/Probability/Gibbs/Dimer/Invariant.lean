/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.Probability.Gibbs.Dimer.Basic
import TauCeti.Dynamics.Ergodic.Action.TimeMap
import scripts.DocRoles

set_option doc.verso true

/-!
# Checks for invariant, non-invariant and ergodic dimer Gibbs measures

On the nearest-neighbour graph of $`\mathbb{Z}` with $`2\mathbb{Z}` acting by translations
($`\operatorname{ofAdd}(n)` translating by $`2n`), the subshift $`\mathfrak{X}(\mathbb{Z})` =
{name (full := TauCeti.Examples.DimerConfiguration.dimerSubshiftInt)}`dimerSubshiftInt` has the two
points {name (full := TauCeti.Examples.DimerConfiguration.evenPt)}`evenPt`,
{name (full := TauCeti.Examples.DimerConfiguration.oddPt)}`oddPt` of the even and the odd edges, and
$`2\mathbb{Z}` fixes both
({name (full := TauCeti.Examples.DimerConfiguration.smul_eq_self_dimerSubshiftInt)}`smul_eq_self_dimerSubshiftInt`).
The file also treats the line under translation by one, and the hexagon $`C_6` under the trivial
group.

* Every measure on $`\mathfrak{X}(\mathbb{Z})` is invariant, and Gibbs for the dimer specification
  (on the line every completion set is a singleton), so $`\mathcal{G}_{\mathrm{inv}}` is the set of
  all probability measures, and $`\delta_{\mathrm{even}}`, $`\delta_{\mathrm{odd}}` and their
  midpoint lie in $`\mathcal{G}_{\mathrm{inv}}`
  ({forward (full := TauCeti.Examples.DimerGibbsInvariant.dirac_evenPt_mem_gibbsInvariant)}`dirac_evenPt_mem_gibbsInvariant`,
  {forward (full := TauCeti.Examples.DimerGibbsInvariant.dirac_oddPt_mem_gibbsInvariant)}`dirac_oddPt_mem_gibbsInvariant`,
  {forward (full := TauCeti.Examples.DimerGibbsInvariant.diracMidpoint_mem_gibbsInvariant)}`diracMidpoint_mem_gibbsInvariant`).
* $`\delta_{\mathrm{even}}` and $`\delta_{\mathrm{odd}}` are ergodic
  ({name}`TauCeti.ergodicSMul_dirac`, which applies since every measure on
  $`\mathfrak{X}(\mathbb{Z})` is invariant), while the midpoint is not
  ({forward (full := TauCeti.Examples.DimerGibbsInvariant.not_ergodicSMul_diracMidpoint)}`not_ergodicSMul_diracMidpoint`):
  the event "the edge $`\{0, 1\}` is present", the point
  {name (full := TauCeti.Examples.DimerConfiguration.evenPt)}`evenPt`, is $`2\mathbb{Z}`-invariant
  of measure $`1/2`.
* *Gibbs measures need not be invariant.* Translation by one, the pushforward under
  $`\omega \mapsto (e \mapsto \omega(\operatorname{shift}(1)^{-1} \cdot e))`, swaps the even and the
  odd edges
  ({name (full := TauCeti.Examples.DimerConfiguration.evenConfig_shift_inv_smul_of_odd)}`evenConfig_shift_inv_smul_of_odd`),
  so it does not fix $`\delta_{\mathrm{even}}`, which is dimer Gibbs
  ({name (full := TauCeti.Examples.DimerGibbs.isDimerGibbs_dirac_evenConfig)}`isDimerGibbs_dirac_evenConfig`,
  {forward (full := TauCeti.Examples.DimerGibbsInvariant.map_shift_one_dirac_evenConfig_ne)}`map_shift_one_dirac_evenConfig_ne`).
* *A finite-group counterexample to the face property.* Let the trivial group act on the hexagon
  $`C_6` through the trivial homomorphism to its automorphism group, and on configurations by
  $`(g \cdot \omega) e = \omega (g^{-1} \cdot e)`; being finite, it acts properly, and every
  probability measure is invariant. With unit weights, the only dimer Gibbs measure
  $`(\delta_{M_a} + \delta_{M_b})/2` is the midpoint of the invariant probability measures
  $`\delta_{M_a}` and $`\delta_{M_b}`, which are not dimer Gibbs
  ({name (full := TauCeti.Examples.DimerGibbs.not_isDimerGibbs_one_dirac_hexConfig)}`not_isDimerGibbs_one_dirac_hexConfig`):
  the invariant dimer Gibbs measures do not form a face of the invariant probability measures
  ({forward (full := TauCeti.Examples.DimerGibbsInvariant.not_isExtreme_inter_setOf_isDimerGibbs_one_hexagon)}`not_isExtreme_inter_setOf_isDimerGibbs_one_hexagon`).
-/

public section

noncomputable section

open SimpleGraph MeasureTheory Set Function TauCeti
open scoped ENNReal

namespace TauCeti.Examples.DimerGibbsInvariant

open TauCeti.Examples.DimerConfiguration TauCeti.Examples.DimerGibbs

/-- Every measure on $`\mathfrak{X}(\mathbb{Z})` is invariant under $`2\mathbb{Z}`. -/
instance smulInvariantMeasure_dimerSubshiftInt (μ : Measure dimerSubshiftInt) :
    SMulInvariantMeasure (Multiplicative ℤ) dimerSubshiftInt μ :=
  ⟨fun g s _ => by simp only [smul_eq_self_dimerSubshiftInt, preimage_id']⟩

/-- On $`\mathfrak{X}(\mathbb{Z})`, a probability measure is an invariant Gibbs measure of the dimer
specification. -/
theorem mem_gibbsInvariant_of_isProbabilityMeasure {w : (nnGraph ℤ).edgeSet → ℝ}
    (hw : ∀ e, 0 < w e) (μ : Measure dimerSubshiftInt) [IsProbabilityMeasure μ] :
    μ ∈ ((nnGraph ℤ).dimerSpecification (Multiplicative ℤ)
      (Iso.exists_compHom_smul_eq_mapEdgeSet (zpowersHom _ (shift 2))) hw).gibbsInvariant :=
  Specification.mem_gibbsInvariant_iff.2
    ⟨TauCeti.MeasureTheory.mem_invariantMeasuresOfMeasureUnivEq_iff.2
      ⟨inferInstance, measure_univ⟩, isGibbs_dimerSpecification_int hw μ⟩

/-- $`\delta_{\mathrm{even}}` is an invariant Gibbs measure. -/
theorem dirac_evenPt_mem_gibbsInvariant {w : (nnGraph ℤ).edgeSet → ℝ} (hw : ∀ e, 0 < w e) :
    Measure.dirac evenPt ∈ ((nnGraph ℤ).dimerSpecification (Multiplicative ℤ)
      (Iso.exists_compHom_smul_eq_mapEdgeSet (zpowersHom _ (shift 2))) hw).gibbsInvariant :=
  mem_gibbsInvariant_of_isProbabilityMeasure hw _

/-- $`\delta_{\mathrm{odd}}` is an invariant Gibbs measure. -/
theorem dirac_oddPt_mem_gibbsInvariant {w : (nnGraph ℤ).edgeSet → ℝ} (hw : ∀ e, 0 < w e) :
    Measure.dirac oddPt ∈ ((nnGraph ℤ).dimerSpecification (Multiplicative ℤ)
      (Iso.exists_compHom_smul_eq_mapEdgeSet (zpowersHom _ (shift 2))) hw).gibbsInvariant :=
  mem_gibbsInvariant_of_isProbabilityMeasure hw _

/-- The midpoint $`(\delta_{\mathrm{even}} + \delta_{\mathrm{odd}})/2` of the two point masses. -/
def diracMidpoint : Measure dimerSubshiftInt :=
  (2 : ℝ≥0∞)⁻¹ • Measure.dirac evenPt + (2 : ℝ≥0∞)⁻¹ • Measure.dirac oddPt

/-- The invariant event {lean}`({evenPt} : Set dimerSubshiftInt)` has measure $`1/2` under the
midpoint. -/
theorem diracMidpoint_singleton_evenPt : diracMidpoint {evenPt} = 2⁻¹ := by
  simp [diracMidpoint, Measure.dirac_apply' _ (measurableSet_singleton _), evenPt_ne_oddPt.symm]

/-- The complement of {lean}`({evenPt} : Set dimerSubshiftInt)` has measure $`1/2` under the
midpoint. -/
theorem diracMidpoint_compl_singleton_evenPt : diracMidpoint {evenPt}ᶜ = 2⁻¹ := by
  simp [diracMidpoint, Measure.dirac_apply' _ (measurableSet_singleton _).compl,
    evenPt_ne_oddPt.symm]

instance : IsProbabilityMeasure diracMidpoint :=
  ⟨by simp [diracMidpoint, ENNReal.inv_two_add_inv_two]⟩

/-- The midpoint $`(\delta_{\mathrm{even}} + \delta_{\mathrm{odd}})/2` is an invariant Gibbs
measure. -/
theorem diracMidpoint_mem_gibbsInvariant {w : (nnGraph ℤ).edgeSet → ℝ} (hw : ∀ e, 0 < w e) :
    diracMidpoint ∈ ((nnGraph ℤ).dimerSpecification (Multiplicative ℤ)
      (Iso.exists_compHom_smul_eq_mapEdgeSet (zpowersHom _ (shift 2))) hw).gibbsInvariant :=
  mem_gibbsInvariant_of_isProbabilityMeasure hw _

/-- *The midpoint is not ergodic*: the point {name}`evenPt` (the event "the edge $`\{0, 1\}` is
present") is $`2\mathbb{Z}`-invariant and has measure $`1/2`. -/
theorem not_ergodicSMul_diracMidpoint :
    ¬ ErgodicSMul (Multiplicative ℤ) dimerSubshiftInt diracMidpoint :=
  not_ergodicSMul_of_forall_smul_eq smul_eq_self_dimerSubshiftInt
    (measurableSet_singleton evenPt).nullMeasurableSet
    (by simp [diracMidpoint_singleton_evenPt]) (by simp [diracMidpoint_compl_singleton_evenPt])

/-! ## Gibbs measures need not be invariant -/

/-- *Gibbs measures need not be invariant*: translation by one does not fix the dimer Gibbs
measure $`\delta_{\mathrm{even}}` ({name}`isDimerGibbs_dirac_evenConfig`). -/
theorem map_shift_one_dirac_evenConfig_ne :
    (Measure.dirac evenConfig).map (fun ω e => ω ((shift 1)⁻¹ • e)) ≠
      Measure.dirac evenConfig := by
  rw [Measure.map_dirac' (Measurable.of_eval fun e => measurable_pi_apply _)]
  simpa only [evenConfig_shift_inv_smul_of_odd odd_one] using
    dirac_ne_dirac evenConfig_ne_oddConfig.symm

/-! ### A finite-group counterexample to the face property -/

/-- The trivial group acts on the edges of the hexagon through the trivial homomorphism to the
automorphism group of the hexagon. -/
local instance : MulAction Unit (nnGraph (ZMod 6)).edgeSet :=
  MulAction.compHom _ (1 : Unit →* (nnGraph (ZMod 6) ≃g nnGraph (ZMod 6)))

/-- The trivial group acts on the configurations of the hexagon by
$`(g \cdot \omega) e = \omega (g^{-1} \cdot e)`. -/
local instance : MulAction Unit ((nnGraph (ZMod 6)).edgeSet → Bool) :=
  arrowAction

/-- *The invariant dimer Gibbs measures need not be a face when the group is finite.* With unit
weights on the hexagon and the trivial group, the invariant dimer Gibbs measures are not a face of
the invariant probability measures: the Gibbs measure $`(\delta_{M_a} + \delta_{M_b})/2` lies in the
open segment between the invariant probability measures $`\delta_{M_a}` and $`\delta_{M_b}`, which
are not Gibbs ({name}`not_isDimerGibbs_one_dirac_hexConfig`). -/
theorem not_isExtreme_inter_setOf_isDimerGibbs_one_hexagon :
    ¬ IsExtreme ℝ≥0∞
      (TauCeti.MeasureTheory.invariantMeasuresOfMeasureUnivEq Unit
        ((nnGraph (ZMod 6)).edgeSet → Bool) 1)
      (TauCeti.MeasureTheory.invariantMeasuresOfMeasureUnivEq Unit
        ((nnGraph (ZMod 6)).edgeSet → Bool) 1 ∩ {μ | (nnGraph (ZMod 6)).IsDimerGibbs 1 μ}) :=
  fun h => by
    have hmem (μ : Measure ((nnGraph (ZMod 6)).edgeSet → Bool)) (hμ : IsProbabilityMeasure μ) :
        μ ∈ TauCeti.MeasureTheory.invariantMeasuresOfMeasureUnivEq Unit
          ((nnGraph (ZMod 6)).edgeSet → Bool) 1 :=
      TauCeti.MeasureTheory.mem_invariantMeasuresOfMeasureUnivEq_iff.2
        ⟨⟨fun g s _ => by rw [Subsingleton.elim g 1]; simp⟩, measure_univ⟩
    exact not_isDimerGibbs_one_dirac_hexConfig true
      (h.left_mem_of_mem_openSegment (hmem _ inferInstance) (hmem _ inferInstance)
        ⟨hmem _ isDimerGibbs_one_hexConfig.isProbabilityMeasure, isDimerGibbs_one_hexConfig⟩
        ⟨2⁻¹, 2⁻¹, by simp, by simp, ENNReal.inv_two_add_inv_two, rfl⟩).2

end TauCeti.Examples.DimerGibbsInvariant
