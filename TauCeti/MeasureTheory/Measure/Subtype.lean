/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

import TauCeti.MeasureTheory.Measure.Comap
import scripts.DocRoles

set_option doc.verso true

/-!
# Pullbacks of measures to subtypes

For a subset $`s : \operatorname{Set}(\alpha)` (or any predicate
$`p : \alpha \to \operatorname{Prop}`), the pullback
$`\operatorname{comap}((\uparrow) : s \to \alpha)(\mu)` views the ambient measure $`\mu` as a
measure on the subtype $`s` itself rather than on $`\alpha` via the restriction
{name}`MeasureTheory.Measure.restrict` of $`\mu` to $`s`. Working on the subtype $`s` is essential
when $`s` carries structure of its own — for instance when $`s` is an open subgroup $`H` of a
topological group $`G`, so that $`H` is a topological group in its own right and
$`\operatorname{comap}((\uparrow))(\mu)` is a Haar measure on $`H`.

This file records the basic functoriality, finiteness, σ-finiteness, and inner-regularity properties
of $`\operatorname{comap}((\uparrow))(\mu)`:

* For any measurable map $`f`, $`(\operatorname{comap}(f)(\mu))(f^{-1}(v)) \le \mu(v)` with no
  measurability assumption on $`v` or injectivity assumption on $`f`
  ({forward}`MeasureTheory.Measure.comap_preimage_le`).
* For $`s \subseteq t` with $`t` measurable, pulling back from $`\alpha` to $`t` and then along
  {name}`Set.inclusion` hst to $`s` recovers the direct pullback to $`s`.
* Pulling $`\mu` back to a measurable subtype of $`\mu`-mass $`1` yields a probability measure
  ({forward}`MeasureTheory.Measure.isProbabilityMeasure_comap_subtype`).
* For a measurable set $`s` and a map $`f` almost everywhere measurable on $`s`, pushing
  $`\operatorname{comap}((\uparrow) : s \to \alpha)(\mu)` forward along {name}`Set.domRestrict` of
  $`f` to $`s` agrees with pushing the restriction {name}`MeasureTheory.Measure.restrict` of $`\mu`
  to $`s` forward along $`f`.
* Local finiteness and finiteness on compact sets pass from $`\mu` to the pullback of $`\mu` along
  {name}`Subtype.val` for every subtype {forward_lean}`Subtype p`, with no measurability or
  separation assumptions; in particular, if $`s` is σ-compact and $`\mu` is finite on compacts,
  $`\operatorname{comap}((\uparrow) : s \to \alpha)(\mu)` is σ-finite
  ({forward}`IsSigmaCompact.sigmaFinite_comap`).
* Inner regularity for compact sets on sets of finite measure
  ({name (full := MeasureTheory.Measure.InnerRegularCompactLTTop)}`InnerRegularCompactLTTop`) passes
  from $`\mu` to $`\operatorname{comap}((\uparrow) : s \to \alpha)(\mu)` for every measurable set
  $`s`.
* $`\operatorname{comap}((\uparrow) : s \to \alpha)(\mu)` is finite when $`\mu s` is, so a locally
  finite measure pulls back to a finite measure on every bounded interval, and a measure charging
  every nonempty open set pulls back to one on every open interval, on every measurable set in the
  closure of its interior, and so on every nondegenerate closed interval of a densely ordered space.
* For a measurable set $`s`, {name}`Prod.map` {name}`id` $`(\uparrow)` carries
  $`\operatorname{prod}(\mu, \operatorname{comap}((\uparrow))(\nu))` on $`\alpha \times s` to the
  restriction of $`\operatorname{prod}(\mu, \nu)` to $`\operatorname{univ} \times s`.
* Two functions agreeing off a measurable set $`s` agree almost everywhere exactly when their
  restrictions to $`s` agree almost everywhere for $`\operatorname{comap}((\uparrow))(\mu)`.
* On a measurable conull set $`s`, $`\operatorname{comap}((\uparrow))(\mu)` gives each preimage
  $`(\uparrow)^{-1}(B)` the mass $`\mu B`, so a map between measurable conull sets preserving the
  pulled-back measures extends to a measure-preserving map of the whole spaces.
* A map between subtypes preserves the pulled-back measures when the ambient map it lifts carries
  the pushforward of one to the pushforward of the other.

## Main declarations

* {forward}`MeasurableSet.measurableEmbedding_inclusion`: {name}`Set.inclusion` hst $`: s \to t` is
  a measurable embedding when $`s` is measurable in $`\alpha`.
* {forward}`MeasureTheory.Measure.comap_preimage_le`:
  $`(\operatorname{comap}(f)(\mu))(f^{-1}(v)) \le \mu(v)` for measurable $`f`.
* {forward}`MeasureTheory.Measure.comap_inclusion_comap_subtype_coe`: compatibility of
  {name (full := MeasureTheory.Measure.comap)}`Measure.comap` along nested subtypes $`s \subseteq t`
  with $`t` measurable.
* {forward}`MeasureTheory.Measure.isProbabilityMeasure_comap_subtype`: pulling $`\mu` back to a
  measurable subtype of $`\mu`-mass $`1` yields a probability measure.
* {forward}`MeasureTheory.Measure.isFiniteMeasure_comap_subtype_coe`: finiteness of
  $`\operatorname{comap}((\uparrow) : s \to \alpha)(\mu)` when $`\mu s < \infty`.
* {forward}`MeasureTheory.Measure.map_comap_subtype_coe_eq_self` and
  {forward}`MeasureTheory.Measure.map_subtype_coe_compl_eq_zero`: pushing and pulling measures
  concentrated on a measurable subtype $`s`.
* {forward}`MeasureTheory.Measure.map_domRestrict_comap_subtypeVal`: pushing the pullback to a
  measurable subtype $`s` forward along {name}`Set.domRestrict` of $`f` to $`s` is pushing the
  restriction {name}`MeasureTheory.Measure.restrict` of $`\mu` to $`s` forward along $`f`.
* {forward}`MeasureTheory.Measure.instIsLocallyFiniteMeasureComapSubtype`,
  {forward}`MeasureTheory.Measure.instIsFiniteMeasureOnCompactsComapSubtype`: local finiteness and
  finiteness on compact sets for the pullback of $`\mu` along {name}`Subtype.val`.
* {forward}`IsSigmaCompact.sigmaFinite_comap`: σ-finiteness of
  $`\operatorname{comap}((\uparrow) : s \to \alpha)(\mu)` on σ-compact $`s`.
* {forward}`MeasureTheory.Measure.InnerRegularCompactLTTop.comap_subtype_coe`: compact inner
  regularity on finite-measure sets for $`\operatorname{comap}((\uparrow) : s \to \alpha)(\mu)` when
  $`s` is measurable.
* {forward}`MeasureTheory.Measure.instIsFiniteMeasureComapSubtypeIoo`,
  {name}`MeasureTheory.Measure`, the analogous instance for $`(a, b]`: finiteness of the pullback of
  a locally finite measure to a bounded interval (the closed case $`[a, b]` follows from compactness
  and
  {forward (full := MeasureTheory.Measure.instIsFiniteMeasureOnCompactsComapSubtype)}`instIsFiniteMeasureOnCompactsComapSubtype`).
* {forward}`MeasureTheory.Measure.instIsOpenPosMeasureComapSubtypeIoo`: the pullback to an open
  interval of a measure charging every nonempty open set charges every nonempty open set.
* {forward}`MeasureTheory.Measure.isOpenPosMeasure_comap_subtype_of_subset_closure_interior`: the
  same for a measurable set that lies in the closure of its interior, and
  {forward}`MeasureTheory.Measure.isOpenPosMeasure_comap_subtype_Icc` for a closed interval
  $`[a, b]` with $`a < b` in a densely ordered space.
* {forward}`MeasureTheory.measurePreserving_prodMap_subtype_coe`: the inclusion
  $`\alpha \times s \to \alpha \times \beta` is measure preserving from
  $`\operatorname{prod}(\mu, \operatorname{comap}((\uparrow))(\nu))` to
  $`\operatorname{restrict}(\operatorname{prod}(\mu, \nu), \operatorname{univ} \times s)`.
* {forward}`MeasureTheory.MeasurePreserving.of_comp_eq_comp`: a map $`g` with
  $`\iota' \circ g = F \circ \iota`, for a measurable $`\iota` and a measurable embedding $`\iota'`
  such as a subtype inclusion, carries $`\mu` to $`\nu` when $`F` carries
  $`\operatorname{map}(\iota)(\mu)` to $`\operatorname{map}(\iota')(\nu)`.
* {forward}`MeasureTheory.ae_eq_iff_comap_subtypeVal_of_eqOn_compl`: functions agreeing off a
  measurable set $`s` agree almost everywhere exactly when their restrictions to the subtype $`s`
  do.
* {forward}`MeasureTheory.comap_subtypeVal_preimage_of_conull`: on a measurable conull set $`s`,
  $`\operatorname{comap}((\uparrow))(\mu)((\uparrow)^{-1}(B)) = \mu(B)`.
* {forward}`MeasureTheory.MeasurePreserving.extend_subtypeVal`: extending a map between measurable
  conull sets that preserves the pulled-back measures gives a measure-preserving map of the whole
  spaces.
* {forward}`MeasureTheory.lintegral_map_of_measurableEmbedding_domRestrict`: pushforward integral
  along a map that is a measurable embedding on a full-measure carrier, for any nonnegative
  integrand without measurability assumptions.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal

/-- For a measurable set $`s \subseteq t`, the inclusion {lean}`Set.inclusion hst : s → t` is a
measurable embedding. No measurability assumption on {lean}`t` is needed. -/
theorem MeasurableSet.measurableEmbedding_inclusion {α : Type*} [MeasurableSpace α]
    {s t : Set α} (hs : MeasurableSet s) (hst : s ⊆ t) :
    MeasurableEmbedding (Set.inclusion hst) :=
  ⟨Set.inclusion_injective hst, measurable_inclusion hst, fun _ hu ↦ hs.image_inclusion hst hu⟩

namespace MeasureTheory.Measure

section Measurable

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- For any measurable map {lean}`f`, the pullback measure of {lean}`f ⁻¹' v` is bounded by
{lean}`μ v`, with no measurability assumption on {lean}`v` or injectivity assumption on {lean}`f`.
-/
theorem comap_preimage_le {f : α → β} (hf : Measurable f) (μ : Measure β) (v : Set β) :
    (μ.comap f) (f ⁻¹' v) ≤ μ v := by
  have hT : MeasurableSet (f ⁻¹' toMeasurable μ v) := hf (measurableSet_toMeasurable μ v)
  exact (measure_mono (preimage_mono (subset_toMeasurable μ v))).trans <|
    ((comap_apply_le f μ hT.nullMeasurableSet).trans
      (measure_mono (image_preimage_subset f _))).trans_eq (measure_toMeasurable v)

/-- Pulling {lean}`μ` back to a measurable subtype {lean}`t` and then along
{lean}`Set.inclusion hst` to a subset $`s \subseteq t` agrees with pulling {lean}`μ` back directly
to {lean}`s`. -/
theorem comap_inclusion_comap_subtype_coe {s t : Set α} (ht : MeasurableSet t) (hst : s ⊆ t)
    (μ : Measure α) :
    (μ.comap ((↑) : t → α)).comap (Set.inclusion hst) = μ.comap ((↑) : s → α) :=
  (MeasurableEmbedding.subtypeVal ht).comap_comap (Set.inclusion hst) μ

/-- Pulling a measure {lean}`μ` back to a measurable subtype {lean}`{x // p x}` of mass $`1` yields
a probability measure. -/
theorem isProbabilityMeasure_comap_subtype {p : α → Prop} (hp : MeasurableSet {x | p x})
    (μ : Measure α) (hμ : μ {x | p x} = 1) :
    IsProbabilityMeasure (μ.comap (Subtype.val : Subtype p → α)) :=
  ⟨((MeasurableEmbedding.subtypeVal hp).comap_apply μ univ).trans
    (by rw [Subtype.coe_image_univ, hμ])⟩

/-- Pulling {lean}`μ` back to a subtype {lean}`s` of finite measure yields a finite measure, with no
measurability assumption on {lean}`s`. -/
theorem isFiniteMeasure_comap_subtype_coe (μ : Measure α) {s : Set α} (hs : μ s ≠ ∞) :
    IsFiniteMeasure (μ.comap ((↑) : s → α)) :=
  ⟨by
    convert (comap_preimage_le measurable_subtypeVal μ s).trans_lt hs.lt_top
    exact (eq_univ_of_forall Subtype.prop).symm⟩

/-- Pushing the pullback of a measure concentrated on a measurable set {lean}`s` back along subtype
inclusion recovers the ambient measure. -/
theorem map_comap_subtype_coe_eq_self (μ : Measure α) {s : Set α} (hs : MeasurableSet s)
    (hμ : μ sᶜ = 0) :
    (μ.comap ((↑) : s → α)).map (↑) = μ := by
  rw [map_comap_subtypeVal hs, restrict_eq_self_of_ae_mem (ae_iff.mpr hμ)]

/-- The pushforward of a measure on a measurable subtype assigns measure zero to the complement of
the subtype. -/
theorem map_subtype_coe_compl_eq_zero {s : Set α} (ν : Measure s) (hs : MeasurableSet s) :
    (ν.map ((↑) : s → α)) sᶜ = 0 := by
  rw [Measure.map_apply measurable_subtypeVal hs.compl]
  simp

/-- Pushing the pullback of {lean}`μ` to a measurable subtype {lean}`s` forward along the
restriction of {lean}`f` to {lean}`s` agrees with pushing {lean}`μ` restricted to {lean}`s` forward
along {lean}`f`. -/
theorem map_domRestrict_comap_subtypeVal (μ : Measure α) {s : Set α} (hs : MeasurableSet s)
    {f : α → β} (hf : AEMeasurable f (μ.restrict s)) :
    (μ.comap ((↑) : s → α)).map (s.domRestrict f) = (μ.restrict s).map f := by
  rw [Set.domRestrict_eq, ← AEMeasurable.map_map_of_aemeasurable _
    measurable_subtypeVal.aemeasurable, map_comap_subtypeVal hs]
  rwa [map_comap_subtypeVal hs]

end Measurable

section Topological

variable {α : Type*} [MeasurableSpace α] [TopologicalSpace α] {μ : Measure α}

/-- Pulling a locally finite measure back to any subtype yields a locally finite measure. -/
instance instIsLocallyFiniteMeasureComapSubtype (μ : Measure α) [IsLocallyFiniteMeasure μ]
    (p : α → Prop) : IsLocallyFiniteMeasure (μ.comap (Subtype.val : Subtype p → α)) where
  finiteAtNhds x := by
    obtain ⟨v, hv, hμv⟩ := μ.finiteAt_nhds (x : α)
    exact ⟨Subtype.val ⁻¹' v, continuous_subtypeVal.continuousAt hv,
      (comap_preimage_le measurable_subtypeVal μ v).trans_lt hμv⟩

/-- Pulling a measure that is finite on compact sets back to any subtype yields a measure that is
finite on compact sets. -/
instance instIsFiniteMeasureOnCompactsComapSubtype (μ : Measure α) [IsFiniteMeasureOnCompacts μ]
    (p : α → Prop) : IsFiniteMeasureOnCompacts (μ.comap (Subtype.val : Subtype p → α)) where
  lt_top_of_isCompact K hK :=
    ((measure_mono (subset_preimage_image Subtype.val K)).trans
      (comap_preimage_le measurable_subtypeVal μ _)).trans_lt
      (hK.image continuous_subtypeVal).measure_lt_top

/-- A measure that is finite on compact sets pulls back to a σ-finite measure on every σ-compact
set, with no separation or measurability assumptions on the ambient space. -/
theorem _root_.IsSigmaCompact.sigmaFinite_comap [IsFiniteMeasureOnCompacts μ] {s : Set α}
    (hs : IsSigmaCompact s) : SigmaFinite (μ.comap ((↑) : s → α)) := by
  have := isSigmaCompact_iff_sigmaCompactSpace.1 hs
  infer_instance

/-- Pulling a measure with {name}`InnerRegularCompactLTTop` back to a measurable subtype preserves
{name}`InnerRegularCompactLTTop`. -/
theorem InnerRegularCompactLTTop.comap_subtype_coe [μ.InnerRegularCompactLTTop] {s : Set α}
    (hs : MeasurableSet s) : (μ.comap ((↑) : s → α)).InnerRegularCompactLTTop := by
  refine ⟨InnerRegularCompactLTTop.innerRegular.comap (MeasurableEmbedding.subtypeVal hs)
    (fun U hU ↦ ⟨(MeasurableEmbedding.subtypeVal hs).measurableSet_image' hU.1, ?_⟩)
    (fun K hKrange hK ↦ IsInducing.subtypeVal.isCompact_preimage' hK hKrange)⟩
  rw [← comap_subtypeVal_apply hs]
  exact hU.2

/-- Pulling a measure that charges every nonempty open set back to a measurable set {lean}`s` that
lies in the closure of its interior yields a measure that charges every nonempty open set. -/
theorem isOpenPosMeasure_comap_subtype_of_subset_closure_interior [IsOpenPosMeasure μ] {s : Set α}
    (hs : MeasurableSet s) (h : s ⊆ closure (interior s)) :
    (μ.comap ((↑) : s → α)).IsOpenPosMeasure := by
  refine ⟨fun U hU ⟨x, hx⟩ ↦ ?_⟩
  obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.1 hU
  obtain ⟨y, hy⟩ : (V ∩ interior s).Nonempty := mem_closure_iff.1 (h x.property) V hV hx
  rw [comap_subtypeVal_apply hs]
  refine ((hV.inter isOpen_interior).measure_pos μ ⟨y, hy⟩).trans_le (measure_mono ?_) |>.ne'
  rintro z ⟨hzV, hz⟩
  exact ⟨⟨z, interior_subset hz⟩, hzV, rfl⟩

end Topological

section Interval

variable {α : Type*} [MeasurableSpace α] [TopologicalSpace α] [Preorder α] (μ : Measure α)
  (a b : α)

/-- Pulling a locally finite measure back to a bounded open interval yields a finite measure. -/
instance instIsFiniteMeasureComapSubtypeIoo [CompactIccSpace α] [IsLocallyFiniteMeasure μ] :
    IsFiniteMeasure (μ.comap ((↑) : Ioo a b → α)) :=
  isFiniteMeasure_comap_subtype_coe μ measure_Ioo_lt_top.ne

/-- Pulling a locally finite measure back to a bounded half-open interval $`[a, b)` yields a finite
measure. -/
instance instIsFiniteMeasureComapSubtypeIco [CompactIccSpace α] [IsLocallyFiniteMeasure μ] :
    IsFiniteMeasure (μ.comap ((↑) : Ico a b → α)) :=
  isFiniteMeasure_comap_subtype_coe μ measure_Ico_lt_top.ne

/-- Pulling a locally finite measure back to a bounded half-open interval $`(a, b]` yields a finite
measure. -/
instance instIsFiniteMeasureComapSubtypeIoc [CompactIccSpace α] [IsLocallyFiniteMeasure μ] :
    IsFiniteMeasure (μ.comap ((↑) : Ioc a b → α)) :=
  isFiniteMeasure_comap_subtype_coe μ measure_Ioc_lt_top.ne

/-- Pulling a measure that charges every nonempty open set back to an open interval yields a
measure that charges every nonempty open set. -/
instance instIsOpenPosMeasureComapSubtypeIoo {α : Type*} [MeasurableSpace α] [TopologicalSpace α]
    [LinearOrder α] [OrderClosedTopology α] [BorelSpace α] (μ : Measure α) [IsOpenPosMeasure μ]
    (a b : α) : (μ.comap ((↑) : Ioo a b → α)).IsOpenPosMeasure :=
  .comap μ isOpen_Ioo.isOpenEmbedding_subtypeVal

/-- Pulling a measure that charges every nonempty open set back to a nondegenerate closed interval
of a densely ordered space yields a measure that charges every nonempty open set. -/
theorem isOpenPosMeasure_comap_subtype_Icc {α : Type*} [MeasurableSpace α] [TopologicalSpace α]
    [LinearOrder α] [OrderTopology α] [DenselyOrdered α] [OpensMeasurableSpace α] (μ : Measure α)
    [IsOpenPosMeasure μ] {a b : α} (hab : a < b) :
    (μ.comap ((↑) : Icc a b → α)).IsOpenPosMeasure :=
  isOpenPosMeasure_comap_subtype_of_subset_closure_interior measurableSet_Icc <|
    (closure_Ioo hab.ne).ge.trans (closure_mono (interior_maximal Ioo_subset_Icc_self isOpen_Ioo))

end Interval

end MeasureTheory.Measure

namespace MeasureTheory

/-- For a measurable set {lean}`s`, the inclusion {lean}`Prod.map id (↑) : α × s → α × β` carries
the product of {lean}`μ` with the pullback of {lean}`ν` to {lean}`s` to the restriction of
{lean}`μ.prod ν` to {lean}`univ ×ˢ s`. -/
theorem measurePreserving_prodMap_subtype_coe {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (μ : Measure α) (ν : Measure β) [SFinite μ] [SFinite ν] {s : Set β}
    (hs : MeasurableSet s) :
    MeasurePreserving (Prod.map id ((↑) : s → β)) (μ.prod (ν.comap (↑)))
      ((μ.prod ν).restrict (univ ×ˢ s)) := by
  have := (MeasurePreserving.id μ).prod (measurePreserving_subtypeVal (μa := ν) hs)
  rwa [← Measure.prod_restrict, Measure.restrict_univ]

/-- *Measure preservation through measurable embeddings.* Let $`\iota : \alpha \to \gamma` be
measurable and $`\iota' : \beta \to \delta` a measurable embedding, such as subtype inclusions. If
$`g : \alpha \to \beta` lifts $`F : \gamma \to \delta` ($`\iota' \circ g = F \circ \iota`) and
{lean}`F` carries {lean}`μ.map ι` to {lean}`ν.map ι'`, then {lean}`g` carries {lean}`μ` to
{lean}`ν`. -/
theorem MeasurePreserving.of_comp_eq_comp {α β γ δ : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ] {μ : Measure α} {ν : Measure β}
    {ι : α → γ} {ι' : β → δ} {g : α → β} {F : γ → δ} (hι : Measurable ι)
    (hι' : MeasurableEmbedding ι') (hF : MeasurePreserving F (μ.map ι) (ν.map ι'))
    (hcomm : ι' ∘ g = F ∘ ι) : MeasurePreserving g μ ν := by
  have hg : Measurable g := hι'.measurable_comp_iff.1 (hcomm ▸ hF.measurable.comp hι)
  refine ⟨hg, ?_⟩
  rw [← hι'.comap_map (μ.map g), Measure.map_map hι'.measurable hg, hcomm,
    ← Measure.map_map hF.measurable hι, hF.map_eq, hι'.comap_map]

section AEEq

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {s : Set α}

/-- Two functions that agree off a measurable set {lean}`s` agree {lean}`μ`-almost everywhere if and
only if their restrictions to the subtype {lean}`s` agree {lean}`μ.comap ((↑) : s → α)`-almost
everywhere. -/
theorem ae_eq_iff_comap_subtypeVal_of_eqOn_compl {β : Type*} (hs : MeasurableSet s) {f g : α → β}
    (hfg : Set.EqOn f g sᶜ) :
    f =ᵐ[μ] g ↔ (fun x : s ↦ f x) =ᵐ[μ.comap ((↑) : s → α)] fun x ↦ g x := by
  refine ⟨fun h ↦ (ae_restrict_iff_subtype hs (p := fun x ↦ f x = g x)).1 (ae_restrict_of_ae h),
    fun h ↦ ?_⟩
  filter_upwards [(ae_restrict_iff' hs).1 ((ae_restrict_iff_subtype hs (p := fun x ↦ f x = g x)).2
    h)] with x hx
  by_cases hxs : x ∈ s
  · exact hx hxs
  · exact hfg hxs

end AEEq

section Conull

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
  {s : Set α} {t : Set β}

/-- On a measurable conull set {lean}`s`, the pullback of {lean}`μ` to {lean}`s` gives the preimage
of any set {lean}`B` the mass {lean}`μ B`. -/
theorem comap_subtypeVal_preimage_of_conull (hs : MeasurableSet s) (hμs : μ sᶜ = 0) (B : Set α) :
    μ.comap ((↑) : s → α) ((↑) ⁻¹' B) = μ B := by
  rw [comap_subtypeVal_apply hs, Subtype.image_preimage_coe, inter_comm, measure_inter_conull hμs]

/-- Extending a map between measurable conull sets that preserves the pulled-back measures by a
measurable map off the source gives a measure-preserving map of the whole spaces. -/
theorem MeasurePreserving.extend_subtypeVal {g : s → t}
    (hg : MeasurePreserving g (μ.comap (↑)) (ν.comap (↑))) (hs : MeasurableSet s)
    (ht : MeasurableSet t) (hμs : μ sᶜ = 0) (hνt : ν tᶜ = 0) {j : α → β} (hj : Measurable j) :
    MeasurePreserving (Function.extend (↑) (fun x ↦ (g x : β)) j) μ ν := by
  set F : α → β := Function.extend (↑) (fun x ↦ (g x : β)) j
  have hF : Measurable F := (MeasurableEmbedding.subtypeVal hs).measurable_extend
    (measurable_subtypeVal.comp hg.measurable) hj
  refine ⟨hF, Measure.ext fun B hB ↦ ?_⟩
  have hFg : ((↑) : s → α) ⁻¹' (F ⁻¹' B) = g ⁻¹' ((↑) ⁻¹' B) := by
    rw [← preimage_comp, Function.extend_comp Subtype.val_injective]
    rfl
  rw [Measure.map_apply hF hB, ← comap_subtypeVal_preimage_of_conull hs hμs, hFg,
    hg.measure_preimage (measurable_subtypeVal hB).nullMeasurableSet,
    comap_subtypeVal_preimage_of_conull ht hνt]

end Conull

/-- *Pushforward integral along a map that is a measurable embedding on a full-measure carrier*,
for an arbitrary nonnegative integrand {lean}`g` without measurability assumptions. -/
theorem lintegral_map_of_measurableEmbedding_domRestrict
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {ν : Measure α} {s : Set α} (hν : ∀ᵐ x ∂ν, x ∈ s)
    {f : α → β} (hf : MeasurableEmbedding (s.domRestrict f)) (g : β → ℝ≥0∞) :
    ∫⁻ y, g y ∂ν.map f = ∫⁻ x, g (f x) ∂ν := by
  obtain ⟨t, ht, ht_meas, hts⟩ :=
    Filter.IsMeasurablyGenerated.exists_measurable_subset (Filter.eventually_mem_set.mp hν)
  have hres : ν.restrict t = ν :=
    Measure.restrict_eq_self_of_ae_mem (Filter.eventually_mem_set.mpr ht)
  have ht_emb : MeasurableEmbedding (t.domRestrict f) :=
    hf.comp (ht_meas.measurableEmbedding_inclusion hts)
  have hf_ae : AEMeasurable f (ν.restrict t) :=
    aemeasurable_restrict_of_measurable_subtype ht_meas ht_emb.measurable
  rw [← hres, ← Measure.map_domRestrict_comap_subtypeVal ν ht_meas hf_ae, ht_emb.lintegral_map]
  simp only [Set.domRestrict_apply]
  rw [lintegral_subtype_comap ht_meas (fun x ↦ g (f x)), hres]

end MeasureTheory
