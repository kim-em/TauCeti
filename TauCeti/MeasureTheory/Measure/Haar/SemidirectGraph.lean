/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Measure.Prod
public import TauCeti.Topology.Algebra.Group.SemidirectGraph
import scripts.DocRoles

set_option doc.verso true

/-!
# Haar measures on semidirect graph subgroups

Given topological groups $`G` and $`H`, a continuous group homomorphism $`\iota` from $`H` to $`G`,
and a subgroup $`U \le G` normalized by the image of $`\iota`, pushing a product measure
$`\mu_U \times \mu_H` forward along {name}`Subgroup.semidirectGraphHomeomorph` yields:

* a right-invariant measure when $`\mu_U` and $`\mu_H` are right-invariant and the conjugation
  action $`\operatorname{semidirectGraphAction}_U(\iota, hU, h)` preserves $`\mu_U`
  ({forward}`TauCeti.isMulRightInvariant_map_semidirectGraphHomeomorph`), with no s-finiteness
  assumption on $`\mu_U` or $`\mu_H`;
* a left-invariant measure when $`\mu_U` and $`\mu_H` are left-invariant, $`\mu_U` is s-finite, and
  the skewed left action is measurable
  ({forward}`TauCeti.isMulLeftInvariant_map_semidirectGraphHomeomorph`);
* a (left) Haar measure when $`\mu_U` and $`\mu_H` are s-finite Haar measures
  ({forward}`TauCeti.isHaarMeasure_map_semidirectGraphHomeomorph`; s-finiteness of $`\mu_H` is
  required because $`\mu_U \times \mu_H` is zero by definition when $`\mu_H` is not s-finite).
  Bi-invariance follows when the additional hypotheses of
  {forward}`TauCeti.isMulRightInvariant_map_semidirectGraphHomeomorph` hold.

Additive counterparts ({forward}`TauCeti.isAddRightInvariant_map_semidirectGraphHomeomorph`,
{forward}`TauCeti.isAddLeftInvariant_map_semidirectGraphHomeomorph` and
{forward}`TauCeti.isAddHaarMeasure_map_semidirectGraphHomeomorph`) are provided via
{attr}`@[to_additive]`.

## Provenance

Adapted from grh-lean ([https://github.com/lsernau/grh-lean][grhlean], Apache 2.0, Copyright 2026
Anthropic PBC),
[grh/src/New/Spanning/Bessel/Average.lean](https://github.com/lsernau/grh-lean/blob/main/grh/src/New/Spanning/Bessel/Average.lean)
(the source's Bessel graph measure definition), generalized here from
$`\operatorname{besselU} \rtimes U(\kappa)` to an arbitrary subgroup $`U \le G` normalized by
a continuous homomorphism $`\iota` from $`H` to $`G` between topological groups, with arbitrary
factor measures $`\mu_U` and $`\mu_H`.

[grhlean]: https://github.com/lsernau/grh-lean
-/

public section

namespace TauCeti

open MeasureTheory

variable {G H : Type*} [Group G] [Group H] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace H] {U : Subgroup G} {ι : H →* G}
  (hU : ∀ h : H, ι h ∈ Subgroup.normalizer (U : Set G)) (hι : Continuous ι)
  [MeasurableSpace U] [MeasurableSpace H] [MeasurableSpace (U.semidirectGraph ι hU)]
  [BorelSpace (U.semidirectGraph ι hU)]

/-- Pushing forward {lean}`μU.prod μH` along {lean}`U.semidirectGraphHomeomorph ι hU hι` gives a
right-invariant measure when {lean}`μU` and {lean}`μH` are right-invariant and conjugation
$`\operatorname{semidirectGraphAction}_U(\iota, hU, h)` preserves {lean}`μU` for every $`h : H`. -/
@[to_additive
/-- Pushing forward `μU.prod μH` along `U.semidirectGraphHomeomorph ι hU hι` gives a
right-translation-invariant measure when `μU` and `μH` are right-translation-invariant and
conjugation `U.semidirectGraphAction ι hU h` preserves `μU` for every `h : H`. -/]
theorem isMulRightInvariant_map_semidirectGraphHomeomorph [OpensMeasurableSpace (U × H)]
    [MeasurableMul U] [MeasurableMul H] [MeasurableMul (U.semidirectGraph ι hU)]
    (μU : Measure U) (μH : Measure H)
    [μU.IsMulRightInvariant] [μH.IsMulRightInvariant]
    (hconj : ∀ h : H, MeasurePreserving (U.semidirectGraphAction ι hU h) μU μU) :
    ((μU.prod μH).map (U.semidirectGraphHomeomorph ι hU hι)).IsMulRightInvariant := by
  by_cases hH : SFinite μH
  swap
  · rw [Measure.prod_eq_zero_of_not_sfinite hH, Measure.map_zero]
    exact ⟨fun _ ↦ Measure.map_zero _⟩
  let e := U.semidirectGraphHomeomorph ι hU hι
  refine ⟨e.surjective.forall.2 fun ⟨u', h'⟩ ↦ ?_⟩
  have h_left : MeasurePreserving (fun u : U ↦ U.semidirectGraphAction ι hU h'⁻¹ u * u') μU μU :=
    (hconj h'⁻¹).mul_right _ u'
  have h_right : MeasurePreserving (· * h') μH μH := measurePreserving_mul_right μH h'
  -- Avoid `MeasurePreserving.prod`, which needs `SFinite μU`; `map_prod_map` needs only
  -- `SFinite μH`.
  have h_prod :
      MeasurePreserving (Prod.map (fun u : U ↦ U.semidirectGraphAction ι hU h'⁻¹ u * u') (· * h'))
        (μU.prod μH) (μU.prod μH) :=
    ⟨h_left.measurable.prodMap h_right.measurable, by
      rw [← Measure.map_prod_map _ _ h_left.measurable h_right.measurable, h_left.map_eq,
        h_right.map_eq]⟩
  have h_semiconj : Function.Semiconj e
      (Prod.map (fun u : U ↦ U.semidirectGraphAction ι hU h'⁻¹ u * u') (· * h'))
      (· * e (u', h')) :=
    fun q ↦ (Subgroup.semidirectGraphHomeomorph_mul q (u', h')).symm
  exact ((e.measurable.measurePreserving _).of_semiconj h_prod h_semiconj
    (measurable_mul_const _)).map_eq

/-- Pushing forward {lean}`μU.prod μH` along {lean}`U.semidirectGraphHomeomorph ι hU hι` gives a
left-invariant measure when {lean}`μU` and {lean}`μH` are left-invariant, {lean}`μU` is s-finite,
and the skewed left action
$`(h, u) \mapsto \operatorname{semidirectGraphAction}_U(\iota, hU, h^{-1})(u') \cdot u` is
measurable for every $`u' : U`. -/
@[to_additive
/-- Pushing forward `μU.prod μH` along `U.semidirectGraphHomeomorph ι hU hι` gives a
left-translation-invariant measure when `μU` and `μH` are left-translation-invariant, `μU` is
s-finite, and the skewed left action `(h, u) ↦ U.semidirectGraphAction ι hU (-h) u' + u` is
measurable for every `u' : U`. -/]
theorem isMulLeftInvariant_map_semidirectGraphHomeomorph [OpensMeasurableSpace (U × H)]
    [MeasurableMul H] [MeasurableMul (U.semidirectGraph ι hU)]
    (μU : Measure U) (μH : Measure H) [SFinite μU]
    [μU.IsMulLeftInvariant] [μH.IsMulLeftInvariant]
    (hmeas : ∀ u' : U,
      Measurable fun q : H × U ↦ U.semidirectGraphAction ι hU q.1⁻¹ u' * q.2) :
    ((μU.prod μH).map (U.semidirectGraphHomeomorph ι hU hι)).IsMulLeftInvariant := by
  by_cases hH : SFinite μH
  swap
  · rw [Measure.prod_eq_zero_of_not_sfinite hH, Measure.map_zero]
    exact ⟨fun _ ↦ Measure.map_zero _⟩
  let e := U.semidirectGraphHomeomorph ι hU hι
  refine ⟨e.surjective.forall.2 fun ⟨u', h'⟩ ↦ ?_⟩
  have h_skew :
      MeasurePreserving (fun q : H × U ↦ (h' * q.1, U.semidirectGraphAction ι hU q.1⁻¹ u' * q.2))
        (μH.prod μU) (μH.prod μU) :=
    (measurePreserving_mul_left μH h').skew_product (hmeas u')
      (Filter.Eventually.of_forall fun k ↦
        map_mul_left_eq_self μU (U.semidirectGraphAction ι hU k⁻¹ u'))
  have h_semiconj : Function.Semiconj e
      (fun q : U × H ↦ (U.semidirectGraphAction ι hU q.2⁻¹ u' * q.1, h' * q.2))
      (e (u', h') * ·) :=
    fun q ↦ (Subgroup.semidirectGraphHomeomorph_mul (u', h') q).symm
  exact ((e.measurable.measurePreserving _).of_semiconj
    (Measure.measurePreserving_swap.comp (h_skew.comp Measure.measurePreserving_swap)) h_semiconj
    (measurable_const_mul _)).map_eq

include hι in
@[to_additive]
private theorem measurableMul_of_semidirectGraph [BorelSpace (U × H)]
    [MeasurableMul (U.semidirectGraph ι hU)] : MeasurableMul H := by
  let e := U.semidirectGraphHomeomorph ι hU hι
  have htrans {f : U.semidirectGraph ι hU → U.semidirectGraph ι hU} (hf : Measurable f)
      {g : H → H} (hfg : ∀ h : H, g h = (e.symm (f (e (1, h)))).2) : Measurable g := by
    have : g = fun h ↦ (e.symm (f (e (1, h)))).2 := funext hfg
    rw [this]
    exact measurable_snd.comp (e.symm.measurable.comp
      (hf.comp (e.measurable.comp (measurable_const.prodMk measurable_id))))
  exact
    { measurable_const_mul := fun h' ↦ htrans (measurable_const_mul (e (1, h'))) fun h ↦ by
        simp [e]
      measurable_mul_const := fun h' ↦ htrans (measurable_mul_const (e (1, h'))) fun h ↦ by
        simp [e] }

include hι in
/-- For a Borel product $`U \times H` and measurable multiplication on
{lean}`U.semidirectGraph ι hU`, the skewed left action
$`(h, u) \mapsto \operatorname{semidirectGraphAction}_U(\iota, hU, h^{-1})(u') \cdot u` is
measurable for every $`u' : U`. -/
@[to_additive
/-- For a Borel product `U × H` and measurable addition on `U.semidirectGraph ι hU`, the skewed
left action `(h, u) ↦ U.semidirectGraphAction ι hU (-h) u' + u` is measurable for every
`u' : U`. -/]
theorem _root_.Subgroup.measurable_semidirectGraphAction_inv_apply_mul [BorelSpace (U × H)]
    [MeasurableMul (U.semidirectGraph ι hU)] (u' : U) :
    Measurable fun q : H × U ↦ U.semidirectGraphAction ι hU q.1⁻¹ u' * q.2 := by
  let e := U.semidirectGraphHomeomorph ι hU hι
  have h_eq : (fun q : H × U ↦ U.semidirectGraphAction ι hU q.1⁻¹ u' * q.2) =
      fun q ↦ (e.symm (e (u', 1) * e (q.2, q.1))).1 := by
    ext q
    simp [e]
  rw [h_eq]
  exact measurable_fst.comp (e.symm.measurable.comp ((measurable_const_mul (e (u', 1))).comp
    (e.measurable.comp measurable_swap)))

/-- Pushing forward a product of s-finite Haar measures along
{lean}`U.semidirectGraphHomeomorph ι hU hι` gives a Haar measure on {lean}`U.semidirectGraph ι hU`.
S-finiteness of {lean}`μH` is required because {lean}`μU.prod μH` is zero by definition when
{lean}`μH` is not s-finite. -/
@[to_additive
/-- Pushing forward a product of s-finite additive Haar measures along
`U.semidirectGraphHomeomorph ι hU hι` gives an additive Haar measure on `U.semidirectGraph ι hU`.
S-finiteness of `μH` is required because `μU.prod μH` is zero by definition when `μH` is not
s-finite. -/]
theorem isHaarMeasure_map_semidirectGraphHomeomorph [BorelSpace (U × H)]
    [MeasurableMul (U.semidirectGraph ι hU)]
    (μU : Measure U) (μH : Measure H) [SFinite μU] [SFinite μH]
    [μU.IsHaarMeasure] [μH.IsHaarMeasure] :
    ((μU.prod μH).map (U.semidirectGraphHomeomorph ι hU hι)).IsHaarMeasure :=
  let e := U.semidirectGraphHomeomorph ι hU hι
  have := measurableMul_of_semidirectGraph hU hι
  have := e.continuous.isOpenPosMeasure_map (μ := μU.prod μH) e.surjective
  have := Measure.IsFiniteMeasureOnCompacts.map (μU.prod μH) e
  have := isMulLeftInvariant_map_semidirectGraphHomeomorph hU hι μU μH
    (Subgroup.measurable_semidirectGraphAction_inv_apply_mul hU hι)
  {}

end TauCeti
