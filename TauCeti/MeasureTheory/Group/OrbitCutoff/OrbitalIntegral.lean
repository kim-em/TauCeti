/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.Coset.Conjugacy
public import TauCeti.MeasureTheory.Group.OrbitCutoff.Scaling
public import TauCeti.MeasureTheory.Group.Conjugation
public import TauCeti.MeasureTheory.Measure.Support
import TauCeti.MeasureTheory.Group.Arithmetic

set_option doc.verso true

/-!
# Orbital integrals with centralizer Haar measure

Let $`H` be a closed subgroup centralizing $`\gamma` in a locally compact group $`G`. For Haar
measures $`\mu` on $`G` and $`\nu` on $`H`, integration on the conjugacy class is defined by pushing
the quotient measure on $`H \setminus G` forward along $`H x \mapsto x^{-1} \gamma x`. In
particular, one may take $`H` to be the points of the connected algebraic centralizer, even if the
full centralizer contains further components.

The quotient measure here is the projection of $`\operatorname{cutoffMeasure}_\nu(\mu)` to the right
cosets. Suppose inversion on $`H` and the action of $`H` on $`G` are measurable, both measures are
s-finite, $`\nu` is inversion invariant and $`\mu` is $`H`-invariant. Given an orbit cutoff for
$`\nu`, {name}`MeasureTheory.measurePreserving_cutoffMeasure` fixes the normalization by unfolding
the product of {name}`MeasureTheory.Measure.cutoffMeasure` of ν and μ with ν to $`\mu` along
$`(x, h) \mapsto h \cdot x`. For right Haar measure on a closed subgroup of a second countable
locally compact Hausdorff group, such a cutoff exists by
{name (scope := "TauCeti.MeasureTheory.Group.OrbitCutoff.Discrete")}`MeasureTheory.Subgroup.hasOrbitCutoff_of_isClosed`
in {module -checked}`TauCeti.MeasureTheory.Group.OrbitCutoff.Discrete`.

With bi-invariant ambient Haar and unimodular centralizer Haar, the resulting orbital
measure is invariant under conjugation. Scaling the centralizer Haar measure by a
positive finite scalar scales the orbital measure by its inverse. Integrating against this
measure gives the unweighted orbital integral. Its support in $`G` is the closure of
the conjugacy class.

## References

* J. Arthur, _An introduction to the trace formula_, §18, pp. 102–104.
-/

public section

open QuotientGroup MeasureTheory
open scoped ENNReal

namespace MeasureTheory.Measure

open _root_.Subgroup (conj_smul_eq_of_le_centralizer)

variable {G : Type*} [Group G] {H : Subgroup G} {γ : G} [MeasurableSpace G]

/-- The orbital measure for {lean}`γ` obtained from the quotient by {lean}`H`, with {lean}`μ` the
ambient measure and {lean}`ν` the subgroup measure. The definition uses the chosen weight
{name}`MeasureTheory.Measure.orbitCutoff` of {lean}`ν`. Unfolding gives the normalization when
{lean}`ν` admits an orbit cutoff, inversion on {lean}`H` and the action of {lean}`H` on {lean}`G`
are measurable, both measures are s-finite, {lean}`ν` is inversion invariant and {lean}`μ` is
{lean}`H`-invariant. -/
noncomputable def orbitalMeasure (μ : Measure G) (ν : Measure H)
    (hH : H ≤ Subgroup.centralizer {γ}) : Measure G :=
  ((ν.cutoffMeasure μ).map (Quotient.mk (rightRel H))).map (H.conjugacyOrbitMap hH)

/-- The orbital measure is the image of the measure on right cosets. -/
theorem orbitalMeasure_def (μ : Measure G) (ν : Measure H) (hH : H ≤ Subgroup.centralizer {γ}) :
    μ.orbitalMeasure ν hH =
      ((ν.cutoffMeasure μ).map (Quotient.mk (rightRel H))).map (H.conjugacyOrbitMap hH) :=
  (rfl)

/-- Orbital measure is s-finite when the ambient measure is s-finite. -/
instance instSFiniteOrbitalMeasure (μ : Measure G) [SFinite μ] (ν : Measure H)
    (hH : H ≤ Subgroup.centralizer {γ}) : SFinite (μ.orbitalMeasure ν hH) := by
  rw [orbitalMeasure_def]
  infer_instance

/-- The zero ambient measure gives the zero orbital measure. -/
@[simp]
theorem orbitalMeasure_zero (ν : Measure H) (hH : H ≤ Subgroup.centralizer {γ}) :
    (0 : Measure G).orbitalMeasure ν hH = 0 := by
  simp [orbitalMeasure_def]

/-- For a central element with the whole group as centralizer, matching the ambient measure
to the subgroup measure gives the unit point mass. In particular its orbital integral is
evaluation at the element. -/
@[simp]
theorem orbitalMeasure_top_eq_dirac (ν : Measure (⊤ : Subgroup G)) [HasOrbitCutoff ν G]
    (hγ : (⊤ : Subgroup G) ≤ Subgroup.centralizer {γ}) :
    (ν.map Subtype.val).orbitalMeasure ν hγ = dirac γ := by
  have hβ := ν.isOrbitCutoff_orbitCutoff (X := G)
  have hmass : (ν.cutoffMeasure (ν.map Subtype.val)) Set.univ = 1 := by
    rw [cutoffMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      lintegral_map hβ.measurable measurable_subtypeVal]
    simpa only [Subgroup.smul_def, smul_eq_mul, mul_one] using hβ.lintegral_smul (1 : G)
  have hconst : (⊤ : Subgroup G).conjugacyOrbitMap hγ = fun _ ↦ γ := by
    funext q
    induction q using Quotient.inductionOn with
    | _ x =>
      rw [Subgroup.conjugacyOrbitMap_mk]
      exact (Subgroup.mem_centralizer_singleton_iff.mp (hγ (Subgroup.mem_top x))).inv_mul_cancel
  rw [orbitalMeasure_def, hconst, map_const, map_apply measurable_quotient_mk'' MeasurableSet.univ,
    Set.preimage_univ, hmass, one_smul]

section MeasurableGroup

variable [MeasurableMul₂ G] [MeasurableInv G] (μ : Measure G) (ν : Measure H)
  (hH : H ≤ Subgroup.centralizer {γ})

/-- On representatives the orbital measure is the law of $`x^{-1} \gamma x` for the cutoff measure.
-/
theorem orbitalMeasure_eq_map :
    μ.orbitalMeasure ν hH = (ν.cutoffMeasure μ).map fun x : G ↦ x⁻¹ * γ * x := by
  rw [orbitalMeasure_def,
    map_map (Subgroup.measurable_conjugacyOrbitMap hH) measurable_quotient_mk'']
  simp only [Function.comp_def, Subgroup.conjugacyOrbitMap_mk]

/-- The orbital mass of a measurable set is the cutoff mass of its preimage under conjugation. -/
@[simp]
theorem orbitalMeasure_apply {s : Set G} (hs : MeasurableSet s) :
    μ.orbitalMeasure ν hH s = ν.cutoffMeasure μ ((fun x : G ↦ x⁻¹ * γ * x) ⁻¹' s) := by
  rw [orbitalMeasure_eq_map, map_apply (by fun_prop) hs]

/-- A nonnegative orbital integral can be computed on representatives with the cutoff measure. -/
theorem lintegral_orbitalMeasure {f : G → ℝ≥0∞} (hf : AEMeasurable f (μ.orbitalMeasure ν hH)) :
    ∫⁻ z, f z ∂μ.orbitalMeasure ν hH = ∫⁻ x, f (x⁻¹ * γ * x) ∂ν.cutoffMeasure μ := by
  rw [orbitalMeasure_eq_map] at hf ⊢
  exact lintegral_map' hf (by fun_prop)

/-- A Bochner orbital integral can be computed on representatives with the cutoff measure. -/
theorem integral_orbitalMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : G → E}
    (hf : AEStronglyMeasurable f (μ.orbitalMeasure ν hH)) :
    ∫ z, f z ∂μ.orbitalMeasure ν hH = ∫ x, f (x⁻¹ * γ * x) ∂ν.cutoffMeasure μ := by
  rw [orbitalMeasure_eq_map] at hf ⊢
  exact integral_map (by fun_prop) hf

/-- Orbital measure is additive in the ambient measure. -/
@[simp]
theorem orbitalMeasure_add (μ' : Measure G) :
    (μ + μ').orbitalMeasure ν hH = μ.orbitalMeasure ν hH + μ'.orbitalMeasure ν hH := by
  simp only [orbitalMeasure_eq_map, cutoffMeasure_add]
  exact Measure.map_add _ _ (by fun_prop)

/-- Scaling the ambient measure scales the orbital measure by the same factor. -/
@[simp]
theorem orbitalMeasure_smul (c : ℝ≥0∞) :
    (c • μ).orbitalMeasure ν hH = c • μ.orbitalMeasure ν hH := by
  simp only [orbitalMeasure_eq_map, cutoffMeasure_smul]
  exact Measure.map_smul _ (by fun_prop)

variable [SFinite μ] [SFinite ν] [ν.IsInvInvariant] [HasOrbitCutoff ν G]

/-- Scaling the subgroup Haar by {lean}`c` scales orbital measure by $`c^{-1}`. -/
@[simp]
theorem orbitalMeasure_smul_subgroup [SMulInvariantMeasure H G μ] (c : ℝ≥0∞ˣ) :
    μ.orbitalMeasure ((c : ℝ≥0∞) • ν) hH = (↑c⁻¹ : ℝ≥0∞) • μ.orbitalMeasure ν hH := by
  simp only [orbitalMeasure_eq_map]
  exact ν.map_smul_cutoffMeasure μ c (by fun_prop) (conj_smul_eq_of_le_centralizer hH)

/-- Conjugation preserves orbital measure when the ambient measure is right invariant. -/
instance instSMulInvariantMeasureConjActOrbitalMeasure [SMulInvariantMeasure H G μ]
    [μ.IsMulRightInvariant] : SMulInvariantMeasure (ConjAct G) G (μ.orbitalMeasure ν hH) where
  measure_preimage_smul y s hs := by
    have hp : MeasurePreserving (fun z : G ↦ y • z) (μ.orbitalMeasure ν hH)
        (μ.orbitalMeasure ν hH) := by
      refine ⟨measurable_const_smul _, ?_⟩
      rw [orbitalMeasure_eq_map, map_map (measurable_const_smul _) (by fun_prop)]
      simpa [ConjAct.smul_def, Function.comp_def, mul_assoc] using
        (identDistrib_cutoffMeasure_mul_right (ν := ν) (μ := μ) (ConjAct.ofConjAct y)⁻¹
          (F := fun x : G ↦ x⁻¹ * γ * x) (by fun_prop) (conj_smul_eq_of_le_centralizer hH)).map_eq
    exact hp.measure_preimage hs.nullMeasurableSet

/-- Conjugating the representative and transporting its subgroup Haar by the same conjugation
preserves the orbital measure. Left translation by the conjugating element identifies the two
spaces of right cosets. -/
theorem orbitalMeasure_conj [μ.IsMulLeftInvariant] (y : G) :
    μ.orbitalMeasure (ν.map ((MulAut.conj y).subgroupMap H))
      (Subgroup.map_conj_le_centralizer hH y) =
      μ.orbitalMeasure ν hH := by
  let e := (MulAut.conj y).subgroupMap H
  have he : Measurable e := by
    have hcoe : Measurable fun h : H ↦ (e h : G) := by
      simp only [e, MulEquiv.coe_subgroupMap_apply, MulAut.conj_apply]
      fun_prop
    exact hcoe.subtype_mk
  have htrans (h : H) (x : G) : y * (h • x) = e h • (y * x) := by
    simp [e, Subgroup.smul_def, MulAut.conj_apply, mul_assoc]
  have hβ := ν.isOrbitCutoff_orbitCutoff (X := G)
  have := (hβ.map he (MeasurableEquiv.mulLeft y) htrans).hasOrbitCutoff
  have hdist := identDistrib_cutoffMeasure_comp (ν := ν) (μ := μ)
    (MeasurePreserving.mk he rfl) (measurePreserving_mul_left μ y) htrans
    (F := fun x : G ↦ x⁻¹ * (y * γ * y⁻¹) * x) (by fun_prop)
    (conj_smul_eq_of_le_centralizer (Subgroup.map_conj_le_centralizer hH y))
  simpa [orbitalMeasure_eq_map, e, Function.comp_def, mul_assoc] using hdist.map_eq.symm

end MeasurableGroup

/-- If the inversion-invariant subgroup measure admits an orbit cutoff and the {lean}`H`-invariant
ambient measure is positive on nonempty open sets, the orbital measure has support equal to
the closure of the conjugacy class. -/
theorem support_orbitalMeasure [TopologicalSpace G] [IsTopologicalGroup G] [BorelSpace G]
    [MeasurableMul₂ G] (μ : Measure G) [SFinite μ] [μ.IsOpenPosMeasure]
    [SMulInvariantMeasure H G μ] (ν : Measure H) [SFinite ν] [ν.IsInvInvariant]
    [HasOrbitCutoff ν G] (hH : H ≤ Subgroup.centralizer {γ}) :
    (μ.orbitalMeasure ν hH).support = closure (conjugatesOf γ) := by
  let F (x : G) := x⁻¹ * γ * x
  have hF : Continuous F := by
    dsimp [F]
    fun_prop
  have hlaw := ν.map_eq_smul_map_cutoffMeasure μ hF.measurable (conj_smul_eq_of_le_centralizer hH)
  have hmap : μ.map F ≠ 0 := (map_ne_zero_iff hF.measurable.aemeasurable).2 (NeZero.ne μ)
  have hν := left_ne_zero_of_smul (hlaw.symm.trans_ne hmap)
  have hrange : Set.range F = conjugatesOf γ := by
    rw [← H.range_conjugacyOrbitMap hH,
      ← (Quotient.mk_surjective (s := rightRel H)).range_comp (H.conjugacyOrbitMap hH)]
    simp only [Function.comp_def, Subgroup.conjugacyOrbitMap_mk, F]
  rw [orbitalMeasure_eq_map, ← hrange, ← μ.support_map_eq_closure_range μ.support_eq_univ hF,
    hlaw, support_smul_measure _ _ hν]

end MeasureTheory.Measure
