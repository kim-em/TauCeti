/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.MeasureTheory.Measure.Support
public import TauCeti.MeasureTheory.Measure.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import scripts.DocRoles

set_option doc.verso true

/-!
# Pushing a weighted measure forward

A weight travels with the measure it weights: along a measurable equivalence $`e`, the image of
$`f \cdot \mu` is the image of $`\mu` weighted by $`f \circ e^{-1}`. Mathlib has this only for the
special case of a Radon–Nikodym derivative, in
{name (scope := "Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym")}`MeasurableEmbedding.map_withDensity_rnDeriv`.

The lemma {forward}`MeasurableEquiv.haveLebesgueDecomposition_map` transports existence of a
Lebesgue decomposition. The lemmas {forward}`MeasurableEquiv.singularPart_map` and
{forward}`MeasurableEquiv.rnDeriv_map` describe how its components transform.

Combined with a rescaling law for the measure itself, such as
{name}`MeasureTheory.Measure.map_linearMap_addHaar_eq_smul_addHaar` on a finite-dimensional real
normed space, this gives the change-of-variables formula for a density under an invertible affine
map. That is the shape a location–scale family needs: it turns a density for the standard member of
the family into a density for every other member.

A map that is injective only on part of the line admits the same change of variables there, at the
price of restricting Lebesgue measure to that part and inserting the absolute derivative into the
weight. The substitution $`x = t^2` on the positive half-line is the case a square-root law needs.

A weight $`\exp \circ g` whose exponent is bounded above almost everywhere keeps a finite measure
finite. A weight equal to one on a measurable set leaves the mass of that set unchanged. A measure
restricted to a measurable set and then weighted still lives on that set.

The topological support of a weighted measure is also computed: an almost-everywhere nonzero
density preserves it, and, when the reference measure is positive on nonempty open sets, a density
positive on an open set and zero off its closure gives that closure as support. A measure is
absolutely continuous with respect to itself weighted by an almost-everywhere positive density, and
continuous nonnegative real densities presenting the same weighted measure against a sigma-finite
measure that is positive on nonempty open sets are equal. Two densities presenting the same
sigma-finite weighted measure agree almost everywhere against the reference measure, without
requiring the reference measure itself to be sigma-finite.

## Main statements

* {forward}`MeasurableEquiv.map_withDensity`: the image of a weighted measure along a measurable
  equivalence is the image measure weighted by the transported weight.
* {forward}`MeasureTheory.Measure.neg_withDensity`: reflecting a weighted measure reflects the base
  measure and the weight.
* {forward}`TauCeti.Probability.map_abs_withDensity`: the image of a weighted Lebesgue measure under
  absolute value has the folded density.
* {forward}`MeasureTheory.Measure.map_withDensity_eq_withDensity`: an almost-everywhere
  factorization of one weight through a map whose Jacobian identity is already known transports that
  weight to the image.
* {forward}`MeasureTheory.Measure.map_withDensity_comp`: the image of a measure weighted by a
  pulled-back weight is the image measure weighted by that weight.
* {forward}`MeasurableEmbedding.map_withDensity_comp`: the same along a measurable embedding, with
  no measurability of the weight.
* {forward}`MeasureTheory.Measure.quasiMeasurePreserving_of_map_eq_withDensity`: a map sending
  $`\mu` to a measure with a density with respect to $`\nu` is quasi-measure-preserving from $`\mu`
  to $`\nu`.
* {forward}`MeasureTheory.MeasurePreserving.withDensity_comp`: a measure-preserving map carries a
  measure weighted by a pulled-back weight to the target measure weighted by that weight.
* {forward}`MeasureTheory.Measure.withDensity_withDensity_inv_of_monoidHom` cancels a character
  weight by evaluating the character at inverse elements.
* {forward}`MeasureTheory.Measure.isMulRightInvariant_withDensity_of_map` produces a right invariant
  measure when a character gives the scale factors for right translations.
* {forward}`MeasureTheory.Measure.map_add_right_withDensity`: translating a weighted right-invariant
  measure translates the weight.
* {forward}`MeasureTheory.Measure.map_affine_withDensity`: the image of a weighted Haar measure
  under an invertible affine map is that Haar measure weighted by the substituted density, rescaled
  by the constant Jacobian factor.
* {forward}`MeasureTheory.Measure.rnDeriv_map_affine`: the Radon–Nikodym derivative of an affine
  image is obtained by the same substitution and Jacobian factor.
* {forward}`MeasureTheory.Measure.support_withDensity_eq`: weighting a measure by an
  almost-everywhere nonzero density preserves its topological support.
* {forward}`MeasureTheory.Measure.support_withDensity_eq_closure_of_subset`: for a measure positive
  on nonempty open sets, a density positive on an open set and zero off its closure has topological
  support equal to that closure.
* {forward}`MeasureTheory.Measure.support_withDensity_eq_closure`: the special case where the
  function support is exactly the open set.
* {forward}`MeasureTheory.Measure.support_withDensity_ofReal`: for a measure positive on nonempty
  open sets, a continuous nonnegative real density has the same topological support as the measure
  it defines.
* {forward}`MeasureTheory.withDensity_apply_eq_self_of_eqOn_one`: a weight equal to one on a
  measurable set does not change the mass of that set.
* {forward}`MeasureTheory.absolutelyContinuous_withDensity_ofReal`: a measure is absolutely
  continuous with respect to itself weighted by an almost-everywhere positive real density.
* {forward}`MeasureTheory.absolutelyContinuous_withDensity_coe`: the same for an almost-everywhere
  positive density in $`\mathbb{R}\ge0`.
* {forward}`MeasureTheory.ae_of_forall_lintegral_ne_top_ae_restrict`: weighted σ-finite localization
  principle reducing a global a.e. goal to restrictions of finite weighted mass.
* {forward}`MeasureTheory.withDensity_eq_iff_of_sigmaFinite_withDensity`: two a.e. measurable
  densities presenting the same sigma-finite weighted measure agree almost everywhere against the
  reference measure.
* {forward}`MeasureTheory.withDensity_le_withDensity_iff`: an a.e. finitely strongly measurable
  density (a.e. measurable and vanishing almost everywhere off a measurable set on which the
  reference measure is σ-finite) gives a weighted measure below another exactly when it is below the
  other density almost everywhere.
* {forward}`MeasureTheory.withDensity_eq_iff_of_continuous`: continuous densities presenting the
  same weighted measure against a sigma-finite measure positive on nonempty open sets are equal.
* {forward}`MeasureTheory.continuous_eq_of_withDensity_ofReal_eq`: continuous nonnegative real
  densities presenting the same weighted measure against a sigma-finite measure positive on nonempty
  open sets are equal pointwise.
* {forward}`MeasureTheory.isFiniteMeasure_withDensity_ofReal_exp`: a finite measure weighted by
  $`\exp \circ g`, with $`g` bounded above almost everywhere, is finite.
* {forward}`MeasureTheory.withDensity_eq_iff_eq_withDensity_inv`: an equation $`f \cdot \mu = \nu`
  is equivalent to $`\mu = f^{-1} \cdot \nu` when $`f` is a.e. nonzero for $`\mu` and a.e. finite
  for $`\nu`.
* {forward}`MeasureTheory.eq_withDensity_div_of_eq_withDensity_mul`: if $`P \ll L` where $`L` is
  σ-finite, and $`P`, $`L` have $`\mathbb{R}\ge0\infty`-densities $`g \cdot h` and $`G \cdot h`
  against $`\mu`, then $`P = (g / G) \cdot L`.
* {forward}`MeasureTheory.Measure.restrict_withDensity_restrict`: restricting a weighted restriction
  to the same set leaves it unchanged.
* {forward}`MeasureTheory.withDensity_restrict_apply_compl`: a measure restricted to a measurable
  set and then weighted gives no mass to the complement of the set.
* {forward}`TauCeti.MeasureTheory.map_withDensity_abs_deriv_mul`: the change of variables on the
  real line along a map injective and differentiable on a measurable set.
* {forward}`TauCeti.MeasureTheory.map_sq_withDensity_restrict_Ioi`: its instance for squaring on the
  positive half-line.

-/
public section

open MeasureTheory

open scoped ENNReal NNReal

namespace MeasurableEmbedding

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- *A pulled-back weight is pushed forward along a measurable embedding.* Unlike
{forward}`MeasureTheory.Measure.map_withDensity_comp`, no measurability of the weight {lean}`g` is
needed. -/
theorem map_withDensity_comp {μ : Measure α} {f : α → β}
    (hf : MeasurableEmbedding f) (g : β → ℝ≥0∞) :
    (μ.withDensity (g ∘ f)).map f = (μ.map f).withDensity g := by
  ext s hs
  rw [Measure.map_apply hf.measurable hs, withDensity_apply _ (hf.measurable hs),
    withDensity_apply _ hs, ← lintegral_indicator (hf.measurable hs), ← lintegral_indicator hs,
    hf.lintegral_map]
  exact lintegral_congr fun x ↦ Set.indicator_comp_right f

end MeasurableEmbedding

namespace MeasurableEquiv

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- *A weight travels with the measure it weights.* Pushing {lean}`μ.withDensity f` forward along a
measurable equivalence {lean}`e` gives the pushforward of {lean}`μ` weighted by {lean}`f ∘ e.symm`.
The weight {lean}`f` is arbitrary; no measurability of it is required. -/
theorem map_withDensity (e : α ≃ᵐ β) (μ : Measure α) (f : α → ℝ≥0∞) :
    (μ.withDensity f).map e = (μ.map e).withDensity fun y => f (e.symm y) := by
  simpa [Function.comp_def] using e.measurableEmbedding.map_withDensity_comp (μ := μ) (f ∘ e.symm)

/-- The transported singular part and Radon–Nikodym density witness a Lebesgue decomposition of
{lean}`μ.map e` with respect to {lean}`ν.map e` whenever {lean}`μ` has a decomposition with respect
to {lean}`ν`. -/
theorem haveLebesgueDecomposition_map_spec (e : α ≃ᵐ β) (μ ν : Measure α)
    [μ.HaveLebesgueDecomposition ν] :
    Measurable (fun y ↦ μ.rnDeriv ν (e.symm y)) ∧ (μ.singularPart ν).map e ⟂ₘ ν.map e ∧
      μ.map e = (μ.singularPart ν).map e +
        (ν.map e).withDensity (fun y ↦ μ.rnDeriv ν (e.symm y)) := by
  obtain ⟨hf, hs, hadd⟩ := Measure.haveLebesgueDecomposition_spec μ ν
  refine ⟨hf.comp e.symm.measurable, e.measurableEmbedding.mutuallySingular_map hs, ?_⟩
  rw [← e.map_withDensity, ← Measure.map_add _ _ e.measurable, ← hadd]

/-- If {lean}`μ` has a Lebesgue decomposition with respect to {lean}`ν`, then {lean}`μ.map e` has
one with respect to {lean}`ν.map e`. See {forward}`MeasurableEquiv.singularPart_map` and
{forward}`MeasurableEquiv.rnDeriv_map` for the transport formulas. -/
theorem haveLebesgueDecomposition_map (e : α ≃ᵐ β) {μ ν : Measure α}
    [μ.HaveLebesgueDecomposition ν] : (μ.map e).HaveLebesgueDecomposition (ν.map e) := by
  obtain ⟨hf, hs, hadd⟩ := e.haveLebesgueDecomposition_map_spec μ ν
  exact ⟨⟨⟨(μ.singularPart ν).map e, μ.rnDeriv ν ∘ e.symm⟩, hf, hs, hadd⟩⟩

/-- A Lebesgue decomposition exists after mapping both measures by a measurable equivalence
exactly when it exists before mapping. -/
theorem haveLebesgueDecomposition_map_iff (e : α ≃ᵐ β) {μ ν : Measure α} :
    (μ.map e).HaveLebesgueDecomposition (ν.map e) ↔ μ.HaveLebesgueDecomposition ν := by
  refine ⟨fun h ↦ ?_, fun h ↦ e.haveLebesgueDecomposition_map⟩
  simpa only [e.map_symm_map] using
    (e.symm.haveLebesgueDecomposition_map (μ := μ.map e) (ν := ν.map e))

/-- The singular part commutes with pushforward by a measurable equivalence. -/
theorem singularPart_map (e : α ≃ᵐ β) (μ ν : Measure α) :
    (μ.map e).singularPart (ν.map e) = (μ.singularPart ν).map e := by
  by_cases h : μ.HaveLebesgueDecomposition ν
  · obtain ⟨hf, hs, hadd⟩ := e.haveLebesgueDecomposition_map_spec μ ν
    exact (Measure.eq_singularPart hf hs hadd).symm
  · have hm := mt e.haveLebesgueDecomposition_map_iff.mp h
    simp only [Measure.singularPart_of_not_haveLebesgueDecomposition h,
      Measure.singularPart_of_not_haveLebesgueDecomposition hm, Measure.map_zero]

/-- The Radon–Nikodym derivative after pushforward by a measurable equivalence pulls back to the
original derivative almost everywhere against the σ-finite reference measure. -/
theorem rnDeriv_map (e : α ≃ᵐ β) (μ ν : Measure α) [SigmaFinite ν] :
    (fun x ↦ (μ.map e).rnDeriv (ν.map e) (e x)) =ᵐ[ν] μ.rnDeriv ν := by
  have he : MeasurableEmbedding e := e.measurableEmbedding
  have : SigmaFinite (ν.map e) := he.sigmaFinite_map
  by_cases h : μ.HaveLebesgueDecomposition ν
  · obtain ⟨hf, hs, hadd⟩ := e.haveLebesgueDecomposition_map_spec μ ν
    have hd : (fun y ↦ μ.rnDeriv ν (e.symm y)) =ᵐ[ν.map e] (μ.map e).rnDeriv (ν.map e) :=
      Measure.eq_rnDeriv hf hs hadd
    simpa only [Filter.EventuallyEq, e.symm_apply_apply] using
      he.ae_map_iff.mp hd.symm
  · have hm := mt e.haveLebesgueDecomposition_map_iff.mp h
    simp only [Measure.rnDeriv_of_not_haveLebesgueDecomposition h,
      Measure.rnDeriv_of_not_haveLebesgueDecomposition hm]
    exact Filter.EventuallyEq.rfl

end MeasurableEquiv

namespace MeasureTheory.Measure

/-- *Reflecting a weighted measure reflects its weight.* The reflection of {lean}`μ.withDensity g`
is the reflection of {lean}`μ` weighted by $`x \mapsto g (-x)`; when {lean}`μ` is invariant under
negation, {name}`Measure.neg_eq_self` turns the right-hand side into
{lean}`μ.withDensity fun x => g (-x)`. -/
@[simp]
theorem neg_withDensity {G : Type*} [MeasurableSpace G] [InvolutiveNeg G] [MeasurableNeg G]
    (μ : Measure G) (g : G → ℝ≥0∞) :
    (μ.withDensity g).neg = μ.neg.withDensity fun x => g (-x) := by
  simpa [Measure.neg_def] using MeasurableEquiv.map_withDensity (MeasurableEquiv.neg G) μ g

end MeasureTheory.Measure

namespace TauCeti.Probability

open Set

/-- *The folded density.* If $`\mu` has density {lean}`f` with respect to Lebesgue measure, then the
folded law has density {lean}`fun x => f x + f (-x)` on the positive half-line and $`0` elsewhere.
-/
theorem map_abs_withDensity {f : ℝ → ℝ≥0∞} (hf : AEMeasurable f) :
    (volume.withDensity f).map (|·|) =
      volume.withDensity ((Ioi 0).indicator fun x => f x + f (-x)) := by
  obtain ⟨g, hg, hfg⟩ := hf
  have hfg' : (fun x => f (-x)) =ᵐ[volume] fun x => g (-x) :=
    (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae_eq_comp hfg
  have hind : (Ioi (0 : ℝ)).indicator (fun x => f x + f (-x)) =ᵐ[volume]
      (Ioi 0).indicator fun x => g x + g (-x) := by
    filter_upwards [hfg, hfg'] with x h h'
    simp only [Set.indicator, h, h']
  rw [withDensity_congr_ae hfg, withDensity_congr_ae hind]
  rw [(volume.withDensity g).map_abs_eq_restrict_add_restrict, Measure.neg_withDensity,
    Measure.neg_eq_self, restrict_withDensity measurableSet_Ici,
    restrict_withDensity measurableSet_Ioi, Measure.restrict_congr_set Ioi_ae_eq_Ici.symm,
    ← withDensity_indicator measurableSet_Ioi, ← withDensity_indicator measurableSet_Ioi,
    ← withDensity_add_left (hg.indicator measurableSet_Ioi)]
  congr 1
  ext x
  by_cases hx : x ∈ Ioi 0 <;> simp [hx]

end TauCeti.Probability

namespace MeasureTheory.Measure

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- Weighting a measure by an almost-everywhere nonzero density preserves its topological support.
-/
theorem support_withDensity_eq {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {μ : Measure X} {f : X → ℝ≥0∞} (hf : AEMeasurable f μ) (hf_ne_zero : ∀ᵐ x ∂μ, f x ≠ 0) :
    (μ.withDensity f).support = μ.support :=
  Set.Subset.antisymm (withDensity_absolutelyContinuous μ f).support_mono
    (withDensity_absolutelyContinuous' hf hf_ne_zero).support_mono

/-- If a measurable density is positive on an open set and zero off its closure, then its weighted
measure has topological support equal to that closure, provided the reference measure is positive
on nonempty open sets.

This form allows the density to take arbitrary values on the boundary. -/
theorem support_withDensity_eq_closure_of_subset {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] {μ : Measure X} [μ.IsOpenPosMeasure]
    {f : X → ℝ≥0∞} {U : Set X} (hf : Measurable f) (hU : IsOpen U)
    (hU_support : U ⊆ Function.support f)
    (hsupport_closure : Function.support f ⊆ closure U) :
    (μ.withDensity f).support = closure U := by
  apply Set.Subset.antisymm
  · apply support_subset_of_isClosed isClosed_closure
    rw [← Filter.eventually_mem_set, ae_withDensity_iff hf]
    exact ae_of_all _ fun _ hx ↦ hsupport_closure hx
  · rw [support_eq_forall_isOpen]
    intro x hx V hxV hV
    obtain ⟨y, hyV, hyU⟩ := mem_closure_iff.mp hx V hV hxV
    refine lt_of_lt_of_le ?_ (withDensity_apply_le f V)
    rw [setLIntegral_pos_iff hf]
    exact ((hU.inter hV).measure_pos μ ⟨y, hyU, hyV⟩).trans_le
      (measure_mono fun _ hz ↦ ⟨hU_support hz.1, hz.2⟩)

/-- If a measurable density is positive exactly on an open set, then its weighted measure has
topological support equal to the closure of that set, provided the reference measure is positive
on nonempty open sets. -/
theorem support_withDensity_eq_closure {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {μ : Measure X} [μ.IsOpenPosMeasure] {f : X → ℝ≥0∞}
    {U : Set X} (hf : Measurable f) (hU : IsOpen U) (hsupp : Function.support f = U) :
    (μ.withDensity f).support = closure U :=
  support_withDensity_eq_closure_of_subset hf hU hsupp.ge (hsupp.le.trans subset_closure)

/-- The support of a measure with continuous nonnegative real density is the topological support
of that density, provided the reference measure is positive on nonempty open sets. -/
theorem support_withDensity_ofReal {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {μ : Measure X} [μ.IsOpenPosMeasure] {f : X → ℝ}
    (hf : Continuous f) (hf0 : 0 ≤ f) :
    (μ.withDensity (fun x ↦ ENNReal.ofReal (f x))).support = tsupport f := by
  apply support_withDensity_eq_closure hf.measurable.ennreal_ofReal hf.isOpen_support
  ext x
  simp only [Function.mem_support, ne_eq, ENNReal.ofReal_eq_zero]
  exact not_congr ⟨fun h ↦ le_antisymm h (hf0 x), fun h ↦ h.le⟩

/-- The measurable case of {forward}`map_withDensity_eq_withDensity`. -/
private theorem map_withDensity_eq_withDensity_of_measurable {μ : Measure α} {ν : Measure β}
    {f : α → β} {jac h : α → ℝ≥0∞} {g : β → ℝ≥0∞} (hf : Measurable f)
    (hjac : AEMeasurable jac μ) (hg : Measurable g) (hmap : (μ.withDensity jac).map f = ν)
    (hh : ∀ᵐ z ∂μ, jac z * g (f z) = h z) :
    (μ.withDensity h).map f = ν.withDensity g := by
  ext q hq
  have hcomp : Measurable fun z => q.indicator g (f z) := (hg.indicator hq).comp hf
  rw [Measure.map_apply hf hq, withDensity_apply _ (hf hq), withDensity_apply _ hq,
    ← lintegral_indicator (hf hq), ← lintegral_indicator hq, ← hmap,
    lintegral_map (hg.indicator hq) hf,
    lintegral_withDensity_eq_lintegral_mul₀ hjac hcomp.aemeasurable]
  refine lintegral_congr_ae ?_
  filter_upwards [hh] with z hz
  by_cases hzq : f z ∈ q
  · rw [Set.indicator_of_mem (Set.mem_preimage.mpr hzq), Pi.mul_apply,
      Set.indicator_of_mem hzq, hz]
  · rw [Set.indicator_of_notMem (Set.mem_preimage.not.mpr hzq), Pi.mul_apply,
      Set.indicator_of_notMem hzq, mul_zero]

/-- *A Jacobian identity transports a weight.* Suppose {lean}`f` carries {lean}`μ` weighted by
{lean}`jac` to {lean}`ν`, which is the Jacobian formula for {lean}`f` when {lean}`μ` and {lean}`ν`
are the restrictions of a Haar measure to the two regions {lean}`f` maps onto each other. If a
weight {lean}`h` upstairs factors almost everywhere as {lean}`jac` times a weight {lean}`g`
downstairs, then {lean}`f` carries {lean}`μ.withDensity h` to {lean}`ν.withDensity g`: the change of
variables for measures upgrades to one for densities.

This is the step that turns a pointwise density computation into an identity of measures, so the
work in an application is the factorization hypothesis alone. The map {lean}`f` is only required to
be {lean}`μ`-almost everywhere measurable and the weight {lean}`g` almost everywhere measurable for
the image measure {lean}`ν`. -/
theorem map_withDensity_eq_withDensity {μ : Measure α} {ν : Measure β} {f : α → β}
    {jac h : α → ℝ≥0∞} {g : β → ℝ≥0∞} (hf : AEMeasurable f μ)
    (hjac : AEMeasurable jac μ) (hg : AEMeasurable g ν) (hmap : (μ.withDensity jac).map f = ν)
    (hh : ∀ᵐ z ∂μ, jac z * g (f z) = h z) :
    (μ.withDensity h).map f = ν.withDensity g := by
  obtain ⟨f', hf', hff'⟩ := hf
  obtain ⟨g', hg', hgg'⟩ := hg
  have hmap' : (μ.withDensity jac).map f' = ν :=
    (Measure.map_congr ((withDensity_absolutelyContinuous μ jac).ae_eq hff')).symm.trans hmap
  have hgf : ∀ᵐ z ∂μ, jac z ≠ 0 → g (f' z) = g' (f' z) :=
    (ae_withDensity_iff' hjac).1 (ae_of_ae_map hf'.aemeasurable (hmap' ▸ hgg'))
  rw [Measure.map_congr ((withDensity_absolutelyContinuous μ h).ae_eq hff'),
    withDensity_congr_ae hgg']
  refine map_withDensity_eq_withDensity_of_measurable hf' hjac hg' hmap' ?_
  filter_upwards [hh, hgf, hff'] with z hz hz' hz''
  by_cases hj : jac z = 0
  · rw [hj, zero_mul, ← hz, hj, zero_mul]
  · rw [← hz, hz'', hz' hj]

/-- *A pulled-back weight is pushed forward.* If {lean}`f` is {lean}`μ`-almost everywhere measurable
and {lean}`g` is almost everywhere measurable with respect to {lean}`μ.map f`, the image under
{lean}`f` of {lean}`μ` weighted by $`g \circ f` is the image of {lean}`μ` weighted by {lean}`g`.
This is the case of {name}`map_withDensity_eq_withDensity` with trivial Jacobian. -/
theorem map_withDensity_comp {μ : Measure α} {f : α → β} {g : β → ℝ≥0∞}
    (hf : AEMeasurable f μ) (hg : AEMeasurable g (μ.map f)) :
    (μ.withDensity (g ∘ f)).map f = (μ.map f).withDensity g :=
  map_withDensity_eq_withDensity (jac := fun _ => 1) hf aemeasurable_const hg (by simp) (by simp)

/-- An almost everywhere measurable map {lean}`f` that sends {lean}`μ` to a measure with a density
with respect to {lean}`ν` is quasi-measure-preserving from {lean}`μ` to {lean}`ν`. -/
theorem quasiMeasurePreserving_of_map_eq_withDensity {μ : Measure α} {ν : Measure β}
    {f : α → β} {j : β → ℝ≥0∞} (hf : AEMeasurable f μ) (hμ : μ.map f = ν.withDensity j) :
    QuasiMeasurePreserving f μ ν := by
  refine ⟨hf, ?_⟩
  rw [hμ]
  exact withDensity_absolutelyContinuous ν j

/-- Weighting by a character and then by its value at the inverse restores the measure. -/
theorem withDensity_withDensity_inv_of_monoidHom {G : Type*} [Group G] [MeasurableSpace G]
    (μ : Measure G) {c : G →* ℝ≥0} (hc : AEMeasurable c μ) :
    (μ.withDensity fun x ↦ (c x : ℝ≥0∞)).withDensity (fun x ↦ (c x⁻¹ : ℝ≥0∞)) = μ := by
  have h0 (x : G) : c x ≠ 0 := ((Group.isUnit x).map c).ne_zero
  have hinv : (fun x ↦ (c x⁻¹ : ℝ≥0∞)) = fun x ↦ (c x : ℝ≥0∞)⁻¹ := by
    funext x
    rw [map_inv, ENNReal.coe_inv (h0 x)]
  rw [hinv]
  exact withDensity_inv_same₀ (measurable_coe_nnreal_ennreal.comp_aemeasurable hc)
    (.of_forall fun x ↦ ENNReal.coe_ne_zero.mpr (h0 x)) (.of_forall fun _ ↦ ENNReal.coe_ne_top)

/-- If a character gives the scale factors for right translations, weighting the measure
by this character gives a right invariant measure. The character need not be measurable. -/
theorem isMulRightInvariant_withDensity_of_map {G : Type*} [Group G] [MeasurableSpace G]
    [MeasurableMul G] (μ : Measure G) {c : G →* ℝ≥0}
    (hμ : ∀ g : G, map (· * g) μ = c g • μ) :
    (μ.withDensity fun x ↦ (c x : ℝ≥0∞)).IsMulRightInvariant := by
  refine ⟨fun g ↦ ?_⟩
  have h := MeasurableEquiv.map_withDensity (MeasurableEquiv.mulRight g) μ
    fun x ↦ (c x : ℝ≥0∞)
  simp only [MeasurableEquiv.coe_mulRight, MeasurableEquiv.symm_mulRight] at h
  rw [h, hμ g, ENNReal.smul_def, withDensity_smul_measure,
    ← withDensity_smul' _ _ ENNReal.coe_ne_top]
  congr with x
  simp only [Pi.smul_apply, smul_eq_mul, ← ENNReal.coe_mul]
  rw [map_mul, mul_left_comm, ← map_mul, mul_inv_cancel, map_one, mul_one]

/-- *Translating a weighted invariant measure translates its weight.* If {lean}`μ` is invariant
under right translation, then pushing {lean}`μ.withDensity f` forward along $`x \mapsto x + y` gives
{lean}`μ` weighted by $`x \mapsto f (x - y)`. This is how the location parameter of a location
family on the line moves under translation. -/
@[simp]
theorem map_add_right_withDensity {G : Type*} [MeasurableSpace G] [AddGroup G] [MeasurableAdd G]
    (μ : Measure G) [μ.IsAddRightInvariant] (f : G → ℝ≥0∞) (y : G) :
    (μ.withDensity f).map (· + y) = μ.withDensity fun x => f (x - y) := by
  rw [← MeasurableEquiv.coe_addRight y, MeasurableEquiv.map_withDensity]
  simp only [MeasurableEquiv.coe_addRight, MeasurableEquiv.symm_addRight, map_add_right_eq_self,
    sub_eq_add_neg]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E]

/-- *Change of variables for a density under an invertible affine map.* The image of
{lean}`μ.withDensity g` under $`x \mapsto c + A x` is {lean}`μ` weighted by the substituted density
$`y \mapsto g (A^{-1} (y - c))`, scaled by the constant Jacobian factor $`|\det A|^{-1}`. -/
theorem map_affine_withDensity (μ : Measure E) [μ.IsAddHaarMeasure] (A : E ≃L[ℝ] E) (c : E)
    (g : E → ℝ≥0∞) :
    (μ.withDensity g).map (fun x => c + A x) =
      μ.withDensity fun y =>
        ENNReal.ofReal |(LinearMap.det (A : E →ₗ[ℝ] E))⁻¹| * g (A.symm (y - c)) := by
  let e : E ≃ᵐ E := A.toHomeomorph.toMeasurableEquiv.trans (MeasurableEquiv.addLeft c)
  have he : (e : E → E) = fun x ↦ c + A x := by funext x; simp [e]
  rw [← he, MeasurableEquiv.map_withDensity, he, Measure.map_affine_addHaar_eq_smul,
    withDensity_smul_measure, ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  funext y
  simp [e, neg_add_eq_sub]

/-- *Radon–Nikodym derivative under an invertible affine map.* The derivative of the image of a
measure with a Lebesgue decomposition under $`x \mapsto c + A x`, relative to an additive Haar
measure, is obtained by substituting the inverse affine map and multiplying by the reciprocal
absolute determinant. -/
theorem rnDeriv_map_affine (μ : Measure E) [μ.IsAddHaarMeasure] (A : E ≃L[ℝ] E) (c : E)
    (ν : Measure E) [ν.HaveLebesgueDecomposition μ] :
    (ν.map fun x ↦ c + A x).rnDeriv μ =ᵐ[μ]
      fun y ↦ ENNReal.ofReal |(LinearMap.det (A : E →ₗ[ℝ] E))⁻¹| *
        ν.rnDeriv μ (A.symm (y - c)) := by
  let e : E ≃ᵐ E := A.toHomeomorph.toMeasurableEquiv.trans (MeasurableEquiv.addLeft c)
  have he : (e : E → E) = fun x ↦ c + A x := by
    funext x
    simp [e]
  have hemb : MeasurableEmbedding (fun x ↦ c + A x) := by
    rw [← he]
    exact e.measurableEmbedding
  let r : ℝ≥0∞ := ENNReal.ofReal |(LinearMap.det (A : E →ₗ[ℝ] E))⁻¹|
  have hdet : LinearMap.det (A : E →ₗ[ℝ] E) ≠ 0 := ((A : E ≃ₗ[ℝ] E).isUnit_det').ne_zero
  have hr : r ≠ 0 := by simp [r, hdet]
  have hmapμ : μ.map (fun x ↦ c + A x) = r • μ := Measure.map_affine_addHaar_eq_smul μ A c
  have hsing : (ν.singularPart μ).map (fun x ↦ c + A x) ⟂ₘ μ := by
    have h := hemb.mutuallySingular_map (Measure.mutuallySingular_singularPart ν μ)
    rw [hmapμ] at h
    exact h.mono_ac Measure.AbsolutelyContinuous.rfl (Measure.absolutelyContinuous_smul hr)
  have hadd : ν.map (fun x ↦ c + A x) =
      (ν.singularPart μ).map (fun x ↦ c + A x) +
        μ.withDensity (fun y ↦ r * ν.rnDeriv μ (A.symm (y - c))) := by
    calc
      ν.map (fun x ↦ c + A x) =
          (ν.singularPart μ + μ.withDensity (ν.rnDeriv μ)).map
            (fun x ↦ c + A x) := congrArg (fun ρ : Measure E ↦
              ρ.map (fun x ↦ c + A x)) (Measure.haveLebesgueDecomposition_add ν μ)
      _ = (ν.singularPart μ).map (fun x ↦ c + A x) +
          (μ.withDensity (ν.rnDeriv μ)).map (fun x ↦ c + A x) := by
            rw [Measure.map_add _ _ (by fun_prop)]
      _ = (ν.singularPart μ).map (fun x ↦ c + A x) +
          μ.withDensity (fun y ↦ r * ν.rnDeriv μ (A.symm (y - c))) := by
            rw [map_affine_withDensity μ A c]
  exact (Measure.eq_rnDeriv₀ (by fun_prop) hsing hadd).symm

end MeasureTheory.Measure

namespace MeasureTheory

/-- *A measure-preserving map preserves pulled-back weights.* If {lean}`f` carries {lean}`μ` to
{lean}`ν` and {lean}`g` is almost everywhere measurable for {lean}`ν`, then {lean}`f` carries
{lean}`μ` weighted by $`g \circ f` to {lean}`ν` weighted by {lean}`g`. -/
theorem MeasurePreserving.withDensity_comp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {f : α → β} (hf : MeasurePreserving f μ ν) {g : β → ℝ≥0∞}
    (hg : AEMeasurable g ν) :
    MeasurePreserving f (μ.withDensity (g ∘ f)) (ν.withDensity g) :=
  ⟨hf.measurable, by
    rw [Measure.map_withDensity_comp hf.aemeasurable (hf.map_eq ▸ hg), hf.map_eq]⟩

/-- An almost everywhere measurable map remains so after weighting the source measure. -/
theorem _root_.AEMeasurable.withDensity {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {f : α → β} (hf : AEMeasurable f μ) (w : α → ℝ≥0∞) :
    AEMeasurable f (μ.withDensity w) :=
  hf.mono_ac (withDensity_absolutelyContinuous _ _)

/-- Weighting by a fixed density preserves domination of measures. -/
@[gcongr]
theorem withDensity_mono_measure {α : Type*} [MeasurableSpace α] {μ ν : Measure α}
    {f : α → ℝ≥0∞} (h : μ ≤ ν) : μ.withDensity f ≤ ν.withDensity f := by
  refine Measure.le_iff.2 fun t ht ↦ ?_
  rw [withDensity_apply _ ht, withDensity_apply _ ht]
  exact lintegral_mono' (Measure.restrict_mono_measure h t) le_rfl

/-- A weight equal to one on a measurable set {lean}`s` does not change the mass of {lean}`s`. -/
theorem withDensity_apply_eq_self_of_eqOn_one {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ≥0∞} {s : Set α} (hs : MeasurableSet s) (hf : Set.EqOn f 1 s) :
    μ.withDensity f s = μ s := by
  rw [withDensity_apply _ hs, setLIntegral_congr_fun hs hf, Pi.one_def, setLIntegral_one]

/-- A measure is absolutely continuous with respect to itself weighted by an almost-everywhere
positive real density: the weight {lean}`ENNReal.ofReal ∘ w` vanishes only on a null set, so
weighting destroys no null sets. -/
theorem absolutelyContinuous_withDensity_ofReal {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {w : α → ℝ} (hwm : AEMeasurable w μ) (hwpos : ∀ᵐ x ∂μ, 0 < w x) :
    μ ≪ μ.withDensity fun x => ENNReal.ofReal (w x) :=
  withDensity_absolutelyContinuous' hwm.ennreal_ofReal (by simpa using hwpos)

/-- A measure is absolutely continuous with respect to itself weighted by an almost everywhere
positive density in $`\mathbb{R}\ge0`. -/
theorem absolutelyContinuous_withDensity_coe {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ρ : α → ℝ≥0} (hρ : AEMeasurable ρ μ) (hpos : ∀ᵐ x ∂μ, 0 < ρ x) :
    μ ≪ μ.withDensity fun x ↦ (ρ x : ℝ≥0∞) :=
  withDensity_absolutelyContinuous' hρ.coe_nnreal_ennreal
    (hpos.mono fun _ hx ↦ ENNReal.coe_ne_zero.2 hx.ne')

/-- *Weighted σ-finite localization principle.* To prove a property {lean}`p` holds {lean}`μ`-almost
everywhere, it suffices to prove it on every measurable set $`s` on which {lean}`w` has finite
Lebesgue integral ({lean}`fun s : Set α => ∫⁻ x, w x ∂μ.restrict s ≠ ∞`), provided
{lean}`μ.withDensity w` is σ-finite. -/
theorem ae_of_forall_lintegral_ne_top_ae_restrict {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {w : α → ℝ≥0∞} [SigmaFinite (μ.withDensity w)] {p : α → Prop}
    (hp : ∀ s : Set α, MeasurableSet s → ∫⁻ x, w x ∂μ.restrict s ≠ ∞ → ∀ᵐ x ∂μ.restrict s, p x) :
    ∀ᵐ x ∂μ, p x := by
  have hae_n : ∀ n, ∀ᵐ x ∂μ.restrict (spanningSets (μ.withDensity w) n), p x := fun n ↦ by
    have hs := measurableSet_spanningSets (μ.withDensity w) n
    refine hp _ hs ?_
    rw [← withDensity_apply w hs]
    exact (measure_spanningSets_lt_top (μ.withDensity w) n).ne
  rw [← Measure.restrict_univ (μ := μ), ← iUnion_spanningSets (μ.withDensity w)]
  exact (ae_restrict_iUnion_iff _ _).2 hae_n

/-- Two a.e. measurable $`\mathbb{R}\ge0\infty`-valued densities define the same σ-finite weighted
measure if and only if they agree almost everywhere with respect to the reference measure {lean}`μ`.

Unlike Mathlib's {name}`MeasureTheory.withDensity_eq_iff_of_sigmaFinite`, this requires σ-finiteness
of the weighted measure {lean}`μ.withDensity f` rather than of the reference measure {lean}`μ` (for
example, when {lean}`μ` is only s-finite and {lean}`μ.withDensity f` is finite). -/
theorem withDensity_eq_iff_of_sigmaFinite_withDensity {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f g : α → ℝ≥0∞} [SigmaFinite (μ.withDensity f)]
    (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) :
    μ.withDensity f = μ.withDensity g ↔ f =ᵐ[μ] g := by
  refine ⟨fun hfg ↦ ae_of_forall_lintegral_ne_top_ae_restrict (w := f) fun s hs hfin ↦ ?_,
    withDensity_congr_ae⟩
  have heq : (μ.restrict s).withDensity f = (μ.restrict s).withDensity g := by
    rw [← restrict_withDensity hs, ← restrict_withDensity hs]
    exact congrArg (·.restrict s) hfg
  exact (withDensity_eq_iff hf.restrict hg.restrict hfin).mp heq

/-- *Comparison of weighted measures.* If {lean}`f` is {lean}`μ`-a.e. finitely strongly measurable,
so that it vanishes almost everywhere off a measurable set on which {lean}`μ` is σ-finite, then
{lean}`μ.withDensity f ≤ μ.withDensity k` exactly when $`f \le k` holds {lean}`μ`-almost everywhere.
Neither {lean}`μ` nor {lean}`k` needs any further hypothesis. An a.e. measurable {lean}`f` with
finite lintegral is a.e. finitely strongly measurable by
{name (scope := "Mathlib.MeasureTheory.Function.StronglyMeasurable.ENNReal")}`ENNReal.aefinStronglyMeasurable_of_aemeasurable`.
-/
theorem withDensity_le_withDensity_iff {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f k : α → ℝ≥0∞} (hf : AEFinStronglyMeasurable f μ) :
    μ.withDensity f ≤ μ.withDensity k ↔ f ≤ᵐ[μ] k := by
  refine ⟨fun h => ?_, withDensity_mono⟩
  -- `f` vanishes almost everywhere outside a measurable set `t` on which `μ` is σ-finite, and on
  -- `t` the bound follows by comparing set integrals.
  obtain ⟨t, ht, hft, _⟩ := hf.exists_set_sigmaFinite
  refine ae_of_ae_restrict_of_ae_restrict_compl t ?_ (hft.mono fun x hx => by simp [hx])
  refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite₀ hf.aemeasurable.restrict fun s hs _ => ?_
  rw [Measure.restrict_restrict hs, ← withDensity_apply _ (hs.inter ht),
    ← withDensity_apply _ (hs.inter ht)]
  exact Measure.le_iff'.1 h _

/-- *Continuous densities are unique.* For a σ-finite measure that charges every nonempty open
set, two continuous densities that define the same measure are equal. -/
theorem withDensity_eq_iff_of_continuous {α : Type*} [TopologicalSpace α]
    [MeasurableSpace α] [OpensMeasurableSpace α] {μ : Measure α} [SigmaFinite μ]
    [μ.IsOpenPosMeasure]
    {f g : α → ℝ≥0∞} (hf : Continuous f) (hg : Continuous g) :
    μ.withDensity f = μ.withDensity g ↔ f = g := by
  rw [withDensity_eq_iff_of_sigmaFinite hf.measurable.aemeasurable hg.measurable.aemeasurable,
    hf.ae_eq_iff_eq μ hg]

/-- Continuous nonnegative real densities that present the same measure are equal pointwise, with
respect to a σ-finite reference measure that is positive on nonempty open sets. -/
theorem continuous_eq_of_withDensity_ofReal_eq {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {ν : Measure X} [SigmaFinite ν]
    [ν.IsOpenPosMeasure] {p q : X → ℝ} (hp : Continuous p) (hq : Continuous q)
    (hp0 : 0 ≤ p) (hq0 : 0 ≤ q)
    (h : ν.withDensity (fun x ↦ ENNReal.ofReal (p x)) =
      ν.withDensity (fun x ↦ ENNReal.ofReal (q x))) :
    p = q :=
  funext fun x ↦ (ENNReal.ofReal_eq_ofReal_iff (hp0 x) (hq0 x)).1 <| congrFun
    ((withDensity_eq_iff_of_continuous (ENNReal.continuous_ofReal.comp hp)
      (ENNReal.continuous_ofReal.comp hq)).1 h) x

/-- A measure with log-density bounded above almost everywhere against a finite measure is
finite. -/
theorem isFiniteMeasure_withDensity_ofReal_exp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {g : α → ℝ} {M : ℝ} (hgM : ∀ᵐ x ∂μ, g x ≤ M) :
    IsFiniteMeasure (μ.withDensity fun x ↦ ENNReal.ofReal (Real.exp (g x))) := by
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  refine lt_of_le_of_lt (lintegral_mono_ae (g := fun _ ↦ ENNReal.ofReal (Real.exp M))
    (hgM.mono fun x hx ↦ ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 hx))) ?_
  rw [lintegral_const]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

/-- *Dividing a measure equation by a density*: if {lean}`f` is almost everywhere nonzero with
respect to {lean}`μ` and almost everywhere finite with respect to {lean}`ν`, then
{lean}`μ.withDensity f = ν` if and only if {lean}`μ = ν.withDensity f⁻¹`. -/
theorem withDensity_eq_iff_eq_withDensity_inv {α : Type*} [MeasurableSpace α]
    {μ ν : Measure α} {f : α → ℝ≥0∞} (hμ : AEMeasurable f μ) (hν : AEMeasurable f ν)
    (h0 : ∀ᵐ x ∂μ, f x ≠ 0) (ht : ∀ᵐ x ∂ν, f x ≠ ∞) :
    μ.withDensity f = ν ↔ μ = ν.withDensity fun x ↦ (f x)⁻¹ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · -- `f` is finite `μ`-a.e. where it is nonzero, since `ν = μ.withDensity f`.
    have hμt : ∀ᵐ x ∂μ, f x ≠ ∞ := by
      rw [← h, ae_withDensity_iff' hμ] at ht
      filter_upwards [ht, h0] with x hx hx0 using hx hx0
    rw [← h, withDensity_inv_same₀ hμ h0 hμt]
  · -- `f` is nonzero `ν`-a.e. where it is finite, since `μ = ν.withDensity f⁻¹`.
    have hν0 : ∀ᵐ x ∂ν, f x ≠ 0 := by
      rw [h, ae_withDensity_iff' hν.fun_inv] at h0
      filter_upwards [h0, ht] with x hx hxt using hx (ENNReal.inv_ne_zero.2 hxt)
    have hinv := withDensity_inv_same₀ hν.fun_inv
      (ht.mono fun x hx ↦ ENNReal.inv_ne_zero.2 hx) (hν0.mono fun x hx ↦ ENNReal.inv_ne_top.2 hx)
    simpa only [inv_inv, ← h] using hinv

/-- If $`P \ll L` where {lean}`L` is σ-finite, and {lean}`P`, {lean}`L` have
$`\mathbb{R}\ge0\infty`-valued densities $`g \cdot h` and $`G \cdot h` with respect to {lean}`μ`,
then {lean}`P` has {lean}`L`-density $`g / G`. -/
theorem eq_withDensity_div_of_eq_withDensity_mul {α : Type*} [MeasurableSpace α]
    {P L μ : Measure α} [SigmaFinite L] {g G h : α → ℝ≥0∞}
    (hg : AEMeasurable g μ) (hG : AEMeasurable G μ) (hh : AEMeasurable h μ) (hPL : P ≪ L)
    (hP : P = μ.withDensity fun x ↦ g x * h x)
    (hL : L = μ.withDensity fun x ↦ G x * h x) :
    P = L.withDensity fun x ↦ g x / G x := by
  have hLm : AEMeasurable (fun x ↦ G x * h x) μ := hG.mul hh
  have hPm : AEMeasurable (fun x ↦ g x * h x) μ := hg.mul hh
  -- σ-finiteness of `L` ensures `G x * h x < ∞` `μ`-almost everywhere.
  have : SigmaFinite (μ.withDensity fun x ↦ G x * h x) := hL ▸ inferInstance
  have hLlt : ∀ᵐ x ∂μ, G x * h x < ∞ :=
    ae_of_forall_lintegral_ne_top_ae_restrict (w := fun x ↦ G x * h x) fun _ _ hfin ↦
      ae_lt_top' hLm.restrict hfin
  -- `G` is nonzero `L`-a.e., hence `P`-a.e., so `G x = 0` forces `g x * h x = 0` `μ`-a.e.
  have hZ : ∀ᵐ x ∂μ, G x = 0 → g x * h x = 0 := by
    have hLG : ∀ᵐ x ∂L, G x ≠ 0 := by
      rw [hL, ae_withDensity_iff' hLm]
      exact ae_of_all _ fun _ hx ↦ left_ne_zero_of_mul hx
    have hPG : ∀ᵐ x ∂P, G x ≠ 0 := hPL.ae_le hLG
    rw [hP, ae_withDensity_iff' hPm] at hPG
    exact hPG.mono fun _ hx hG0 ↦ not_not.mp fun hne ↦ hx hne hG0
  rw [hP, hL, ← withDensity_mul₀ (g := fun x ↦ g x / G x) hLm (hg.div hG)]
  refine withDensity_congr_ae ?_
  filter_upwards [hLlt, hZ] with x hxlt hxZ
  simp only [Pi.mul_apply]
  by_cases hh0 : h x = 0
  · simp [hh0]
  · by_cases hG0 : G x = 0
    · rw [hxZ hG0, hG0, zero_mul, zero_mul]
    · have hGtop : G x ≠ ∞ := by
        intro htop
        rw [htop, ENNReal.top_mul hh0] at hxlt
        exact lt_irrefl _ hxlt
      calc g x * h x
        _ = (g x / G x) * G x * h x := by rw [ENNReal.div_mul_cancel hG0 hGtop]
        _ = G x * h x * (g x / G x) := by ac_rfl

/-- Weighting a measure restricted to {lean}`s` and restricting it again to {lean}`s` leaves the
weighted measure unchanged. -/
@[simp]
theorem Measure.restrict_withDensity_restrict {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Set α) (f : α → ℝ≥0∞) :
    ((μ.restrict s).withDensity f).restrict s = (μ.restrict s).withDensity f := by
  refine le_antisymm Measure.restrict_le_self (Measure.le_iff.2 fun t ht ↦ ?_)
  rw [Measure.restrict_apply ht, withDensity_apply _ ht]
  calc
    (∫⁻ x in t, f x ∂μ.restrict s) = ∫⁻ x in t ∩ s, f x ∂μ.restrict s := by
      rw [Measure.restrict_restrict ht, Measure.restrict_restrict_of_subset Set.inter_subset_right]
    _ ≤ (μ.restrict s).withDensity f (t ∩ s) := withDensity_apply_le _ _

/-- A measure restricted to a measurable set {lean}`s` and then weighted gives no mass to the
complement of {lean}`s`. The weight {lean}`f` is arbitrary; no measurability of it is required. -/
theorem withDensity_restrict_apply_compl {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set α} (hs : MeasurableSet s) (f : α → ℝ≥0∞) :
    (μ.restrict s).withDensity f sᶜ = 0 :=
  withDensity_absolutelyContinuous _ _ <| by
    rw [Measure.restrict_apply hs.compl, Set.compl_inter_self, measure_empty]

end MeasureTheory

namespace TauCeti.MeasureTheory

open Set

variable {s : Set ℝ} {φ φ' : ℝ → ℝ} {f : ℝ → ℝ≥0∞}

/-- *Change of variables for a weighted Lebesgue measure on the real line.* If {lean}`φ` is
injective and differentiable on a measurable set {lean}`s`, then weighting Lebesgue measure on
{lean}`s` by $`|\varphi'(t)| \cdot f(\varphi(t))` and pushing forward along {lean}`φ` gives Lebesgue
measure on the image $`\varphi '' s` weighted by {lean}`f`.

This is the measure-level form of Mathlib's
{name}`MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul`, and it carries a weight where
{name}`MeasureTheory.map_withDensity_abs_det_fderiv_eq_addHaar` has none: its one-dimensional
instance is the case $`f = 1`. Unlike
{name}`MeasurableEquiv.withDensity_ofReal_map_symm_apply_eq_integral_abs_deriv_mul`, it does not ask
{lean}`φ` to be injective off {lean}`s`, which is what a substitution on a half-line needs. The
weight {lean}`f` is arbitrary; no measurability of it is required. -/
theorem map_withDensity_abs_deriv_mul (hs : MeasurableSet s)
    (hφ' : ∀ x ∈ s, HasDerivWithinAt φ (φ' x) s x) (hinj : InjOn φ s) :
    ((volume.restrict s).withDensity fun t ↦ ENNReal.ofReal |φ' t| * f (φ t)).map φ =
      (volume.restrict (φ '' s)).withDensity f := by
  have hφ : AEMeasurable φ (volume.restrict s) :=
    ContinuousOn.aemeasurable (fun x hx ↦ (hφ' x hx).continuousWithinAt) hs
  ext A hA
  rw [Measure.map_apply_of_aemeasurable (hφ.mono_ac (withDensity_absolutelyContinuous _ _)) hA,
    withDensity_apply' _ _, withDensity_apply _ hA,
    ← lintegral_indicator₀ (hφ.nullMeasurableSet_preimage hA), ← lintegral_indicator hA,
    lintegral_image_eq_lintegral_abs_deriv_mul hs hφ' hinj]
  congr 1
  funext t
  by_cases ht : φ t ∈ A <;> simp [ht]

/-- *The substitution $`x = t^2` on the positive half-line.* Weighting Lebesgue measure on
{lean}`Ioi 0` by $`2 \cdot t \cdot f(t^2)` and pushing forward along squaring gives Lebesgue measure
on {lean}`Ioi 0` weighted by {lean}`f`. -/
theorem map_sq_withDensity_restrict_Ioi (f : ℝ → ℝ≥0∞) :
    ((volume.restrict (Ioi (0 : ℝ))).withDensity fun t ↦
        ENNReal.ofReal (2 * t) * f (t ^ 2)).map (fun t ↦ t ^ 2) =
      (volume.restrict (Ioi (0 : ℝ))).withDensity f := by
  have himage : (fun t : ℝ ↦ t ^ 2) '' Ioi 0 = Ioi 0 :=
    Real.sqPartialHomeomorph.image_source_eq_target
  have hinj : InjOn (fun t : ℝ ↦ t ^ 2) (Ioi 0) := Real.sqPartialHomeomorph.injOn
  have hweight : (fun t : ℝ ↦ ENNReal.ofReal (2 * t) * f (t ^ 2)) =ᵐ[volume.restrict (Ioi 0)]
      fun t ↦ ENNReal.ofReal |2 * t| * f (t ^ 2) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [abs_of_pos (by simpa using ht : (0 : ℝ) < 2 * t)]
  have hderiv : ∀ t : ℝ, HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * t) t := fun t ↦ by
    simpa using hasDerivAt_pow 2 t
  rw [withDensity_congr_ae hweight, map_withDensity_abs_deriv_mul measurableSet_Ioi
    (fun t _ ↦ (hderiv t).hasDerivWithinAt) hinj, himage]

end TauCeti.MeasureTheory
