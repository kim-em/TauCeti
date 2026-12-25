/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
public import TauCeti.InformationTheory.KullbackLeibler.ChangeOfReference
public import TauCeti.MeasureTheory.Measure.Decomposition.Lebesgue
public import TauCeti.MeasureTheory.Measure.WithDensity
import scripts.DocRoles

set_option doc.verso true

/-!
# Relative-entropy projection onto a prescribed law

Let $`\pi` be a finite measure on $`\Omega`, let $`f : \Omega \to X` be measurable and let $`\mu` be
a finite measure on $`X`. Reweighting $`\pi` along the fibres of $`f` gives
$`\operatorname{fitLaw}(\pi, f, \mu) = \operatorname{withDensity}\left(\pi, \omega \mapsto \frac{d\mu}{d(f_+\pi)}(f(\omega))\right)`.
When $`\mu \ll f_+\pi`, $`f` has law $`\mu` under this measure, and among the measures $`\sigma` on
$`\Omega` with $`f_+\sigma = \mu` it is the one closest to $`\pi` in relative entropy: the
relative-entropy projection (Csiszár's I-projection) onto the linear family
$`\{\sigma \mid f_+\sigma = \mu\}`. Without that hypothesis the law of $`f` under
$`\operatorname{fitLaw}(\pi, f, \mu)` is only the part of $`\mu` absolutely continuous with respect
to $`f_+\pi`, and the family contains no measure of finite relative entropy with respect to $`\pi`.
With $`f` a coordinate projection of a product it fits one marginal of a measure on a product, which
is the half-step of iterative proportional fitting.

The measure $`\operatorname{fitLaw}(\pi, f, \mu)` satisfies a Pythagorean identity: for every finite
measure $`\sigma` with $`f_+\sigma = \mu`,
$`\operatorname{klDiv}(\sigma, \pi) = \operatorname{klDiv}(\mu, f_+\pi) + \operatorname{klDiv}(\sigma, \operatorname{fitLaw}(\pi, f, \mu))`.
It holds in $`\mathbb{R}\ge0\infty` with no absolute-continuity or integrability hypothesis. When
$`\mu \ll f_+\pi`, it gives minimality of the projection, and uniqueness when the minimum relative
entropy is finite. The first summand is the error of the law of $`f` under $`\pi`; the second
measures how far $`\sigma` is from $`\operatorname{fitLaw}(\pi, f, \mu)`.

## Main definitions

* $`\operatorname{fitLaw}(\pi, f, \mu)`: the measure $`\pi` reweighted along $`f` so that, when
  $`\mu \ll f_+\pi`, the law of $`f` becomes $`\mu`.

## Main statements

* {forward}`MeasureTheory.Measure.map_fitLaw_of_absolutelyContinuous`: if $`\mu \ll f_+\pi`, then
  $`f` has law $`\mu` under $`\operatorname{fitLaw}(\pi, f, \mu)`.
* {forward}`MeasureTheory.Measure.fitLaw_eq_self`: a measure under which $`f` already has law $`\mu`
  is its own projection.
* {forward}`MeasureTheory.Measure.rnDeriv_fitLaw` and
  {forward}`MeasureTheory.Measure.fitLaw_withDensity`: the projection has density
  $`\frac{d\mu}{d(f_+\pi)} \circ f` against $`\pi`, so a law with density $`g` against $`f_+\pi` is
  fitted by the density $`g \circ f`.
* {forward}`MeasureTheory.Measure.fitLaw_apply_singleton`: when the target has measurable
  singletons, the projection multiplies the mass of each point $`\omega` by
  $`\mu(\{f(\omega)\}) / (f_+\pi)(\{f(\omega)\})`;
  {forward}`MeasureTheory.Measure.fitLaw_real_singleton` is the same for real masses.
* {forward}`TauCeti.klDiv_eq_klDiv_map_add_klDiv_fitLaw`: the Pythagorean identity above.
* {forward}`TauCeti.klDiv_fitLaw`: if $`\mu \ll f_+\pi`, the projection lies at relative entropy
  $`\operatorname{klDiv}(\mu, f_+\pi)` from $`\pi`.
* {forward}`TauCeti.klDiv_fitLaw_le`:
  $`\operatorname{klDiv}(\operatorname{fitLaw}(\pi, f, \mu), \pi) \le \operatorname{klDiv}(\sigma, \pi)`
  whenever $`f_+\sigma = \mu`. When $`\mu \ll f_+\pi` the projection itself has law $`\mu`, so it
  minimises $`\operatorname{klDiv}(\cdot, \pi)` over the measures under which $`f` has law $`\mu`.
* {forward}`TauCeti.eq_fitLaw_of_klDiv_le`: a measure under which $`f` has law $`\mu`, of finite
  relative entropy no larger than that of the projection, is the projection; so the projection is
  the only minimiser of finite relative entropy.

## References

* I. Csiszár, _I-divergence geometry of probability distributions and minimization problems_,
  Ann. Probability 3 (1975), 146–158, for I-projections onto linear families and their
  Pythagorean identity.
* M. Nutz, _Introduction to Entropic Optimal Transport_, lecture notes, Columbia University, 2021,
  for the marginal projections of iterative proportional fitting.
-/

public section

noncomputable section

open MeasureTheory InformationTheory Set
open scoped ENNReal

namespace MeasureTheory.Measure

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X] {π σ : Measure Ω} {f : Ω → X}
  {μ : Measure X}

/-- The measure {lean}`π` reweighted along {lean}`f` by the density $`\frac{d\mu}{d(f_+\pi)}` of
{lean}`μ` against the law of {lean}`f` under {lean}`π`. When {lean}`μ ≪ π.map f` and {lean}`μ` has a
Lebesgue decomposition with respect to {lean}`π.map f`, the law of {lean}`f` under
{lean}`π.fitLaw f μ` is {lean}`μ`
({forward}`MeasureTheory.Measure.map_fitLaw_of_absolutelyContinuous`). For finite measures, it is
closest to {lean}`π` in relative entropy among all measures with this law
({forward}`TauCeti.klDiv_fitLaw_le`). -/
def fitLaw (π : Measure Ω) (f : Ω → X) (μ : Measure X) : Measure Ω :=
  π.withDensity fun ω ↦ μ.rnDeriv (π.map f) (f ω)

theorem fitLaw_def (π : Measure Ω) (f : Ω → X) (μ : Measure X) :
    π.fitLaw f μ = π.withDensity fun ω ↦ μ.rnDeriv (π.map f) (f ω) :=
  (rfl)

/-- The projection only reweights {lean}`π`, so it is absolutely continuous with respect to
{lean}`π`. -/
theorem fitLaw_absolutelyContinuous : π.fitLaw f μ ≪ π :=
  withDensity_absolutelyContinuous _ _

/-- The density of the projection against {lean}`π` is the density of {lean}`μ` against the law of
{lean}`f`, evaluated at {lean}`f`. -/
theorem rnDeriv_fitLaw [SigmaFinite π] (hf : Measurable f) :
    (π.fitLaw f μ).rnDeriv π =ᵐ[π] fun ω ↦ μ.rnDeriv (π.map f) (f ω) := by
  rw [fitLaw_def]
  exact rnDeriv_withDensity _ ((measurable_rnDeriv _ _).comp hf)

/-- Projecting onto a law with density {lean}`g` against the law of {lean}`f` reweights {lean}`π` by
$`g \circ f`. -/
theorem fitLaw_withDensity [SigmaFinite (π.map f)] (hf : Measurable f) {g : X → ℝ≥0∞}
    (hg : AEMeasurable g (π.map f)) :
    π.fitLaw f ((π.map f).withDensity g) = π.withDensity fun ω ↦ g (f ω) := by
  rw [fitLaw_def]
  exact withDensity_congr_ae (ae_of_ae_map hf.aemeasurable (rnDeriv_withDensity₀ _ hg))

/-- The law of {lean}`f` under {lean}`π.fitLaw f μ` is the law of {lean}`f` under {lean}`π`
reweighted by $`\frac{d\mu}{d(f_+\pi)}`, which is the absolutely continuous part of {lean}`μ` when
{lean}`μ` has a Lebesgue decomposition with respect to {lean}`π.map f`. -/
theorem map_fitLaw (hf : Measurable f) :
    (π.fitLaw f μ).map f = (π.map f).withDensity (μ.rnDeriv (π.map f)) := by
  rw [fitLaw_def]
  exact map_withDensity_comp hf.aemeasurable (measurable_rnDeriv _ _).aemeasurable

/-- If {lean}`μ ≪ π.map f` and {lean}`μ` has a Lebesgue decomposition with respect to
{lean}`π.map f`, then {lean}`f` has law {lean}`μ` under {lean}`π.fitLaw f μ`. -/
@[simp]
theorem map_fitLaw_of_absolutelyContinuous [μ.HaveLebesgueDecomposition (π.map f)]
    (hf : Measurable f) (hμ : μ ≪ π.map f) : (π.fitLaw f μ).map f = μ := by
  rw [map_fitLaw hf, withDensity_rnDeriv_eq _ _ hμ]

/-- The projection of any measure onto a finite law is finite: its total mass is that of the part
of {lean}`μ` absolutely continuous with respect to {lean}`π.map f`. -/
theorem isFiniteMeasure_fitLaw [IsFiniteMeasure μ] (hf : Measurable f) :
    IsFiniteMeasure (π.fitLaw f μ) where
  measure_univ_lt_top := by
    rw [← preimage_univ (f := f), ← map_apply hf MeasurableSet.univ, map_fitLaw hf,
      withDensity_apply _ MeasurableSet.univ, restrict_univ]
    exact lintegral_rnDeriv_le.trans_lt (measure_lt_top μ univ)

/-- A measure under which {lean}`f` already has law {lean}`μ` is its own projection. -/
@[simp]
theorem fitLaw_eq_self [SigmaFinite μ] (hf : Measurable f) (h : π.map f = μ) :
    π.fitLaw f μ = π := by
  subst h
  rw [fitLaw_def]
  conv_rhs => rw [← withDensity_one (μ := π)]
  exact withDensity_congr_ae (ae_of_ae_map hf.aemeasurable (rnDeriv_self _))

/-- On spaces with measurable singletons for the target, the projection reweights the mass of each
point {lean}`ω` by the ratio of the masses that {lean}`μ` and the law of {lean}`f` under {lean}`π`
give to {lean}`f ω`. -/
theorem fitLaw_apply_singleton [MeasurableSingletonClass X]
    [SigmaFinite (π.map f)] [μ.HaveLebesgueDecomposition (π.map f)]
    (hf : Measurable f) (ω : Ω) :
    π.fitLaw f μ {ω} = μ {f ω} / π.map f {f ω} * π {ω} := by
  have hg : Measurable fun a ↦ μ.rnDeriv (π.map f) (f a) :=
    (measurable_rnDeriv _ _).comp hf
  have hω : π.fitLaw f μ {ω} = μ.rnDeriv (π.map f) (f ω) * π {ω} := by
    have := SigmaFinite.of_map π hf.aemeasurable ‹SigmaFinite (π.map f)›
    rw [fitLaw_def, withDensity_apply' _ {ω}, lintegral_singleton' hg ω]
  rw [hω]
  rcases eq_or_ne (π {ω}) 0 with h | h
  · rw [h, mul_zero, mul_zero]
  have hle : π {ω} ≤ π.map f {f ω} := by
    rw [map_apply hf (measurableSet_singleton _)]
    exact measure_mono (Set.singleton_subset_iff.2 rfl)
  rw [rnDeriv_eq_measure_singleton_div (ne_bot_of_le_ne_bot h hle) measure_singleton_lt_top.ne]

/-- The real-mass form of {name}`MeasureTheory.Measure.fitLaw_apply_singleton`: the projection
reweights the real mass of each point {lean}`ω` by {lean}`μ.real {f ω} / (π.map f).real {f ω}`. -/
theorem fitLaw_real_singleton [MeasurableSingletonClass X]
    [SigmaFinite (π.map f)] [μ.HaveLebesgueDecomposition (π.map f)]
    (hf : Measurable f) (ω : Ω) :
    (π.fitLaw f μ).real {ω} = μ.real {f ω} / (π.map f).real {f ω} * π.real {ω} := by
  rw [measureReal_def, fitLaw_apply_singleton hf, ENNReal.toReal_mul, ENNReal.toReal_div]
  rfl

/-- A measure under which {lean}`f` has law {lean}`μ` is absolutely continuous with respect to the
projection {lean}`π.fitLaw f μ` exactly when it is absolutely continuous with respect to {lean}`π`.
If $`\sigma \ll \pi`, then {lean}`μ ≪ π.map f`, so {lean}`σ` does not charge the fibres where the
reweighting vanishes. -/
@[simp]
theorem absolutelyContinuous_fitLaw_iff [μ.HaveLebesgueDecomposition (π.map f)]
    (hf : Measurable f) (hσ : σ.map f = μ) : σ ≪ π.fitLaw f μ ↔ σ ≪ π := by
  refine ⟨fun h ↦ h.trans fitLaw_absolutelyContinuous, fun h ↦ ?_⟩
  have hμ : μ ≪ π.map f := hσ ▸ h.map hf
  refine AbsolutelyContinuous.mk fun s hs hs0 ↦ ?_
  rw [fitLaw_def, withDensity_apply _ hs,
    setLIntegral_eq_zero_iff hs (f := fun ω ↦ μ.rnDeriv (π.map f) (f ω))
      ((measurable_rnDeriv _ _).comp hf)] at hs0
  have hpos : ∀ᵐ x ∂(σ.map f), 0 < μ.rnDeriv (π.map f) x := by
    rw [hσ]
    exact rnDeriv_pos hμ
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [h.ae_le hs0, ae_of_ae_map hf.aemeasurable hpos] with ω h0 hω hωs
  exact hω.ne' (h0 hωs)

end MeasureTheory.Measure

namespace TauCeti

open Measure

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X] {π σ : Measure Ω} {f : Ω → X}
  {μ : Measure X}

/-- Along the projection, the log-likelihood ratio of {lean}`σ` against {lean}`π` splits as that of
the target measure {lean}`μ` against $`f_+\pi`, evaluated at {lean}`f`, plus that of {lean}`σ`
against the projection. This needs only {lean}`σ ≪ π.fitLaw f μ`: {lean}`f` need not have law
{lean}`μ` under {lean}`σ`, and {lean}`μ` need not be absolutely continuous with respect to
$`f_+\pi`. -/
private theorem llr_ae_eq_llr_comp_add [IsFiniteMeasure π] [IsFiniteMeasure σ]
    [IsFiniteMeasure μ] (hf : Measurable f) (h : σ ≪ π.fitLaw f μ) :
    llr σ π =ᵐ[σ] fun ω ↦ llr μ (π.map f) (f ω) + llr σ (π.fitLaw f μ) ω := by
  have := isFiniteMeasure_fitLaw (π := π) (μ := μ) hf
  have hσπ : σ ≪ π := h.trans fitLaw_absolutelyContinuous
  filter_upwards [llr_add_llr h hσπ, hσπ.ae_le (rnDeriv_fitLaw (π := π) (μ := μ) hf)]
    with ω hω hd
  rw [← hω, Pi.add_apply, add_comm]
  simp only [llr_def, hd]

/-- *Pythagorean identity for the relative-entropy projection onto a prescribed law.* If {lean}`f`
has law {lean}`μ` under a finite measure {lean}`σ`, then
{lean}`klDiv σ π = klDiv μ (π.map f) + klDiv σ (π.fitLaw f μ)`. The identity holds in
$`\mathbb{R}\ge0\infty` with no absolute-continuity or integrability hypothesis: each side is
infinite exactly when the other is. -/
theorem klDiv_eq_klDiv_map_add_klDiv_fitLaw [IsFiniteMeasure π] [IsFiniteMeasure σ]
    (hf : Measurable f) (hσ : σ.map f = μ) :
    klDiv σ π = klDiv μ (π.map f) + klDiv σ (π.fitLaw f μ) := by
  have : IsFiniteMeasure μ := hσ ▸ isFiniteMeasure_map σ f
  have := isFiniteMeasure_fitLaw (π := π) (μ := μ) hf
  -- If the law of `f` already has infinite relative entropy, so does `σ`, by data processing.
  by_cases hμ : klDiv μ (π.map f) = ∞
  · rw [hμ, _root_.top_add, ← top_le_iff, ← hμ, ← hσ]
    exact klDiv_map_le σ π hf
  obtain ⟨hac, hint⟩ := klDiv_ne_top_iff.1 hμ
  -- Otherwise `σ ≪ π` and `σ ≪ π.fitLaw f μ` are equivalent.
  by_cases hσπ : σ ≪ π
  swap
  · rw [klDiv_of_not_ac hσπ, klDiv_of_not_ac fun h ↦ hσπ (h.trans fitLaw_absolutelyContinuous),
      _root_.add_top]
  have hσπ' := (absolutelyContinuous_fitLaw_iff hf hσ).2 hσπ
  have hllr := llr_ae_eq_llr_comp_add hf hσπ'
  have hint_comp : Integrable (fun ω ↦ llr μ (π.map f) (f ω)) σ :=
    (integrable_map_measure (measurable_llr _ _).aestronglyMeasurable hf.aemeasurable).1
      (hσ ▸ hint)
  -- And the two log-likelihood ratios differ by an integrable function.
  by_cases hint' : Integrable (llr σ (π.fitLaw f μ)) σ
  swap
  · refine (klDiv_of_not_integrable fun h ↦ hint' ?_).trans (by rw [klDiv_of_not_integrable hint',
      _root_.add_top])
    refine (h.sub hint_comp).congr ?_
    filter_upwards [hllr] with ω hω
    simp [hω]
  have hint_σπ : Integrable (llr σ π) σ := (hint_comp.add hint').congr hllr.symm
  rw [klDiv_of_ac_of_integrable hσπ hint_σπ, klDiv_of_ac_of_integrable hac hint,
    klDiv_of_ac_of_integrable hσπ' hint',
    ← ENNReal.ofReal_add (integral_llr_add_sub_measure_univ_nonneg hac hint)
      (integral_llr_add_sub_measure_univ_nonneg hσπ' hint')]
  congr 1
  have hmass : (π.fitLaw f μ).real univ = μ.real univ := by
    conv_rhs => rw [← map_fitLaw_of_absolutelyContinuous hf hac]
    rw [map_measureReal_apply hf MeasurableSet.univ, preimage_univ]
  rw [integral_congr_ae hllr, integral_add hint_comp hint', hmass,
    ← integral_map hf.aemeasurable (measurable_llr _ _).aestronglyMeasurable, hσ,
    map_measureReal_apply hf MeasurableSet.univ, preimage_univ, ← hσ,
    map_measureReal_apply hf MeasurableSet.univ, preimage_univ]
  ring

/-- The projection {lean}`π.fitLaw f μ` lies at relative entropy {lean}`klDiv μ (π.map f)` from
{lean}`π`: fitting the law of {lean}`f` costs exactly the relative entropy of the target law against
the current one. -/
theorem klDiv_fitLaw [IsFiniteMeasure π] [IsFiniteMeasure μ] (hf : Measurable f)
    (hμ : μ ≪ π.map f) : klDiv (π.fitLaw f μ) π = klDiv μ (π.map f) := by
  have := isFiniteMeasure_fitLaw (π := π) (μ := μ) hf
  rw [klDiv_eq_klDiv_map_add_klDiv_fitLaw hf (map_fitLaw_of_absolutelyContinuous hf hμ),
    klDiv_self, add_zero]

/-- *Minimality of the relative-entropy projection.* The relative entropy of {lean}`π.fitLaw f μ` to
{lean}`π` is at most that of any finite measure under which {lean}`f` has law {lean}`μ`. When
{lean}`μ ≪ π.map f` the reweighted measure has law {lean}`μ` itself
({name}`map_fitLaw_of_absolutelyContinuous`), so it is a minimiser over that family; otherwise every
such measure has infinite relative entropy to {lean}`π`. -/
theorem klDiv_fitLaw_le [IsFiniteMeasure π] [IsFiniteMeasure σ] (hf : Measurable f)
    (hσ : σ.map f = μ) : klDiv (π.fitLaw f μ) π ≤ klDiv σ π := by
  have : IsFiniteMeasure μ := hσ ▸ isFiniteMeasure_map σ f
  rw [klDiv_eq_klDiv_map_add_klDiv_fitLaw hf hσ]
  by_cases hμ : μ ≪ π.map f
  · exact (klDiv_fitLaw hf hμ).trans_le le_self_add
  · simp [hμ]

/-- *Uniqueness of the relative-entropy projection.* A finite measure under which {lean}`f` has law
{lean}`μ`, at finite relative entropy from {lean}`π` no larger than that of the projection, is the
projection.
-/
theorem eq_fitLaw_of_klDiv_le [IsFiniteMeasure π] [IsFiniteMeasure σ] (hf : Measurable f)
    (hσ : σ.map f = μ) (h : klDiv σ π ≤ klDiv (π.fitLaw f μ) π) (hne : klDiv σ π ≠ ∞) :
    σ = π.fitLaw f μ := by
  have : IsFiniteMeasure μ := hσ ▸ isFiniteMeasure_map σ f
  have := isFiniteMeasure_fitLaw (π := π) (μ := μ) hf
  have hdecomp := klDiv_eq_klDiv_map_add_klDiv_fitLaw (π := π) hf hσ
  have hμ : μ ≪ π.map f := by
    by_contra hμ
    simp [hdecomp, hμ] at hne
  rw [klDiv_fitLaw hf hμ] at h
  have hfin : klDiv μ (π.map f) ≠ ∞ := ne_top_of_le_ne_top hne (hdecomp ▸ le_self_add)
  refine (klDiv_eq_zero_iff (μ := σ) (ν := π.fitLaw f μ)).1 ?_
  rw [hdecomp] at h
  exact nonpos_iff_eq_zero.1 (ENNReal.le_of_add_le_add_left hfin (h.trans_eq (add_zero _).symm))

end TauCeti
