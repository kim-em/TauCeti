/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Gibbs.Dimer.Lozenge.Frozen.Mixture
public import TauCeti.Examples.Probability.Gibbs.Dimer.Lozenge.Slope
public import TauCeti.Probability.Gibbs.Dimer.Lozenge.Slope.Edge.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Checks for the extreme points of slope fibres

For $`\nu_3 = (\delta_{M_1} + \delta_{M_2} + \delta_{M_3}) / 3`
({name}`TauCeti.Examples.LozengeFrozen.frozenAverage`, which lies in $`\mathcal{G}_{\mathrm{inv}}`,
is not ergodic and gives the invariant event $`\{M_1\}` mass $`1/3`, Checks in the file of
{name}`TauCeti.Examples.LozengeFrozen.frozenAverage`, and has slope $`(1/3, 1/3)`,
{name}`TauCeti.Examples.LozengeSlope.lozengeSlope_frozenAverage`):

* $`\nu_3` is an extreme point of the slope fibre over $`(1/3, 1/3)`
  ({forward (full := TauCeti.Examples.LozengeFrozenMixture.frozenAverage_mem_extremePoints_setOf_lozengeSlope_eq)}`frozenAverage_mem_extremePoints_setOf_lozengeSlope_eq`);
* but $`\nu_3` is not an extreme point of $`\mathcal{G}_{\mathrm{inv}}`
  ({forward (full := TauCeti.Examples.LozengeFrozenMixture.frozenAverage_notMem_extremePoints_lozengeGibbsInvariant)}`frozenAverage_notMem_extremePoints_lozengeGibbsInvariant`).

On the edge $`t = 0`, for the alternating sequence $`\varepsilon(x) = [x \text{ even}]`
({forward (full := TauCeti.Examples.LozengeFrozenMixture.alternating)}`alternating`), the average of
the point masses at $`M_{\varepsilon}` and $`M_{\sigma\varepsilon}`
({forward (full := TauCeti.Examples.LozengeFrozenMixture.alternatingRowAverage)}`alternatingRowAverage`)
is invariant and Gibbs, of slope $`(1/2, 0)`, and ergodic
({forward (full := TauCeti.Examples.LozengeFrozenMixture.alternatingRowAverage_mem_lozengeGibbsInvariant)}`alternatingRowAverage_mem_lozengeGibbsInvariant`,
{forward (full := TauCeti.Examples.LozengeFrozenMixture.lozengeSlope_alternatingRowAverage)}`lozengeSlope_alternatingRowAverage`,
{forward (full := TauCeti.Examples.LozengeFrozenMixture.ergodicVAdd_alternatingRowAverage)}`ergodicVAdd_alternatingRowAverage`):
it is the image under {forward_lean (ns := TauCeti.Examples.LozengeFrozenMixture)}`rowTiling` of the
average $`\nu` of the point masses on the two-point $`\sigma`-orbit of $`\varepsilon`
({forward (full := TauCeti.Examples.LozengeFrozenMixture.alternatingRowAverage_eq_map)}`alternatingRowAverage_eq_map`),
on which $`\sigma` acts transitively, so $`\nu` is $`\sigma`-ergodic
({forward (full := TauCeti.Examples.LozengeFrozenMixture.ergodic_shift_alternatingOrbitMeasure)}`ergodic_shift_alternatingOrbitMeasure`),
and {name}`TauCeti.ergodicVAdd_iff_ergodic_map_rowCode` applies.
-/

public section

noncomputable section

open MeasureTheory Set SymbolicDynamics.FullShift
open scoped ENNReal

namespace TauCeti.Examples.LozengeFrozenMixture

open LozengeFrozen

/-- $`\nu_3` is carried by the frozen tilings. -/
theorem ae_exists_eq_decide_k_eq_frozenAverage :
    ∀ᵐ ω ∂frozenAverage, ∃ k : Fin 3, ω = fun e => decide (e.k = k) := by
  rw [frozenAverage_def, Measure.ae_ennreal_smul_measure_iff (by simp), ae_add_measure_iff,
    ae_add_measure_iff, ae_dirac_eq, ae_dirac_eq, ae_dirac_eq]
  exact ⟨⟨⟨0, rfl⟩, ⟨1, rfl⟩⟩, ⟨2, rfl⟩⟩

/-- $`\nu_3` is an extreme point of the slope fibre over $`(1/3, 1/3)`. -/
theorem frozenAverage_mem_extremePoints_setOf_lozengeSlope_eq :
    frozenAverage ∈ extremePoints ℝ≥0∞
      {ν | ν ∈ lozengeGibbsInvariant ∧ lozengeSlope ν = (1 / 3, 1 / 3)} := by
  have := (mem_lozengeGibbsInvariant_iff.1
    frozenAverage_mem_lozengeGibbsInvariant).1.isProbabilityMeasure
  exact LozengeSlope.lozengeSlope_frozenAverage ▸
    mem_extremePoints_setOf_lozengeSlope_eq_of_ae_exists_eq_decide_k_eq
      ae_exists_eq_decide_k_eq_frozenAverage

/-- $`\nu_3` is not an extreme point of $`\mathcal{G}_{\mathrm{inv}}`, since it is not ergodic. -/
theorem frozenAverage_notMem_extremePoints_lozengeGibbsInvariant :
    frozenAverage ∉ extremePoints ℝ≥0∞ lozengeGibbsInvariant := fun h =>
  not_ergodicVAdd_frozenAverage ((mem_extremePoints_lozengeGibbsInvariant_iff_ergodicVAdd
    frozenAverage_mem_lozengeGibbsInvariant).1 h)

/-! ## The alternating row tiling -/

/-- The alternating sequence $`\varepsilon(x) = [x \text{ even}]`. -/
def alternating (x : ℤ) : Bool :=
  decide (Even x)

/-- $`\sigma` has order two on the alternating sequence. -/
theorem shift_shift_alternating : shift (-1) (shift (-1) alternating) = alternating := by
  funext x
  simp [alternating, ← add_assoc, Int.even_add, parity_simps]

/-- A measurable map sends a weighted sum of two point masses to the same weighted sum of the
point masses at the images. -/
private theorem map_smul_dirac_add_dirac {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : α → β} (hf : Measurable f) (c : ℝ≥0∞) (a b : α) :
    (c • (Measure.dirac a + Measure.dirac b)).map f =
      c • (Measure.dirac (f a) + Measure.dirac (f b)) := by
  rw [Measure.map_smul _ hf.aemeasurable, Measure.map_add _ _ hf, Measure.map_dirac' hf,
    Measure.map_dirac' hf]

/-- The average of the point masses on the two-point $`\sigma`-orbit of the alternating sequence. -/
def alternatingOrbitMeasure : Measure (ℤ → Bool) :=
  (2 : ℝ≥0∞)⁻¹ • (Measure.dirac alternating + Measure.dirac (shift (-1) alternating))

theorem alternatingOrbitMeasure_def :
    alternatingOrbitMeasure =
      (2 : ℝ≥0∞)⁻¹ • (Measure.dirac alternating + Measure.dirac (shift (-1) alternating)) :=
  (rfl)

instance : IsProbabilityMeasure alternatingOrbitMeasure :=
  ⟨by simp [alternatingOrbitMeasure_def, ENNReal.inv_two_add_inv_two]⟩

/-- $`\sigma` acts transitively on the orbit, so the average of its point masses is
$`\sigma`-ergodic. -/
theorem ergodic_shift_alternatingOrbitMeasure :
    Ergodic (shift (A := Bool) (-1)) alternatingOrbitMeasure := by
  have hmp : MeasurePreserving (shift (A := Bool) (-1)) alternatingOrbitMeasure
      alternatingOrbitMeasure := by
    refine ⟨measurable_shift _, ?_⟩
    rw [alternatingOrbitMeasure_def, map_smul_dirac_add_dirac (measurable_shift _),
      shift_shift_alternating, add_comm]
  refine ⟨hmp, PreErgodic.of_preimage_eq_of_measurable (measurable_shift _)
    hmp.quasiMeasurePreserving fun A _ hinv => ?_⟩
  have hiff : shift (-1) alternating ∈ A ↔ alternating ∈ A := by
    rw [← mem_preimage, hinv]
  rw [Filter.eventuallyEmptyOrUniv_iff, alternatingOrbitMeasure_def,
    Measure.ae_ennreal_smul_measure_iff (by simp), Measure.ae_ennreal_smul_measure_iff (by simp),
    ae_add_measure_iff, ae_add_measure_iff, ae_dirac_eq, ae_dirac_eq]
  simp only [Filter.eventually_pure, hiff]
  tauto

/-- The alternating orbit measure has density $`1/2`. -/
theorem alternatingOrbitMeasure_real_apply_eq_true :
    alternatingOrbitMeasure.real {ε | ε 0 = true} = 1 / 2 := by
  rw [alternatingOrbitMeasure_def, measureReal_ennreal_smul_apply, measureReal_add_apply]
  simp [alternating]

/-- The average $`(\delta_{M_\varepsilon} + \delta_{M_{\sigma\varepsilon}}) / 2` of the point masses
at the row tilings of the alternating sequence and of its shift. -/
def alternatingRowAverage : Measure (TriEdge → Bool) :=
  (2 : ℝ≥0∞)⁻¹ • (Measure.dirac (rowTiling alternating) +
    Measure.dirac (rowTiling (shift (-1) alternating)))

theorem alternatingRowAverage_def :
    alternatingRowAverage = (2 : ℝ≥0∞)⁻¹ • (Measure.dirac (rowTiling alternating) +
      Measure.dirac (rowTiling (shift (-1) alternating))) :=
  (rfl)

/-- $`(\delta_{M_\varepsilon} + \delta_{M_{\sigma\varepsilon}}) / 2` is the image of the alternating
orbit measure under {name}`rowTiling`. -/
theorem alternatingRowAverage_eq_map :
    alternatingRowAverage = alternatingOrbitMeasure.map rowTiling := by
  rw [alternatingRowAverage_def, alternatingOrbitMeasure_def,
    map_smul_dirac_add_dirac continuous_rowTiling.measurable]

/-- The invariant Gibbs measure of slope $`(1/2, 0)` whose row code is the alternating orbit
measure. -/
private theorem exists_alternating :
    ∃ μ ∈ lozengeGibbsInvariant, lozengeSlope μ = (1 / 2, 0) ∧
      (∀ᵐ ω ∂μ, ω ∈ typeTwoFreeTilings) ∧ μ.map rowCode = alternatingOrbitMeasure ∧
        μ = alternatingRowAverage := by
  obtain ⟨μ, hμ, hν⟩ := (bijOn_map_rowCode (1 / 2)).surjOn (a := alternatingOrbitMeasure)
    ⟨inferInstance, ergodic_shift_alternatingOrbitMeasure.toMeasurePreserving,
      alternatingOrbitMeasure_real_apply_eq_true⟩
  have hΦ := ((lozengeSlope_eq_mk_zero_iff_of_mem_lozengeGibbsInvariant hμ.1 _).1 hμ.2).1
  refine ⟨μ, hμ.1, hμ.2, hΦ, hν, ?_⟩
  rw [alternatingRowAverage_eq_map, ← hν, map_rowTiling_map_rowCode hΦ]

/-- $`(\delta_{M_\varepsilon} + \delta_{M_{\sigma\varepsilon}}) / 2` is an invariant lozenge Gibbs
measure. -/
theorem alternatingRowAverage_mem_lozengeGibbsInvariant :
    alternatingRowAverage ∈ lozengeGibbsInvariant := by
  obtain ⟨μ, hμ, -, -, -, rfl⟩ := exists_alternating
  exact hμ

/-- $`(\delta_{M_\varepsilon} + \delta_{M_{\sigma\varepsilon}}) / 2` has slope $`(1/2, 0)`. -/
theorem lozengeSlope_alternatingRowAverage : lozengeSlope alternatingRowAverage = (1 / 2, 0) := by
  obtain ⟨μ, -, hs, -, -, rfl⟩ := exists_alternating
  exact hs

/-- $`(\delta_{M_\varepsilon} + \delta_{M_{\sigma\varepsilon}}) / 2` is ergodic under the
translations. -/
theorem ergodicVAdd_alternatingRowAverage :
    ErgodicVAdd (ℤ × ℤ) (TriEdge → Bool) alternatingRowAverage := by
  obtain ⟨μ, hμ, -, hΦ, hν, rfl⟩ := exists_alternating
  have := (mem_lozengeGibbsInvariant_iff.1 hμ).2
  exact (ergodicVAdd_iff_ergodic_map_rowCode hΦ).2 (hν ▸ ergodic_shift_alternatingOrbitMeasure)

end TauCeti.Examples.LozengeFrozenMixture
