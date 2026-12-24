/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Foliation.LeafwisePath
public import Mathlib.Topology.UnitInterval
public import TauCeti.Geometry.Manifold.Foliation.Transversal
import scripts.DocRoles

set_option doc.verso true

/-!
# Slidings of leafwise paths between transversals

Let $`\gamma` be a leafwise path of a foliation $`F` from a point $`\iota_0 z_0` of a transversal
$`\iota_0 : N_0 \to M` to a point of a transversal $`\iota_1 : N_1 \to M`. A sliding of $`\gamma`
from $`\iota_0` to $`\iota_1` is a continuous family $`\Gamma z` of leafwise paths, for $`z` in an
open neighbourhood $`U` of $`z_0`, with $`\Gamma z_0 = \gamma` on $`[0, 1]` and $`\Gamma z` running
from $`\iota_0 z` to a point $`\iota_1(h(z))`. The endpoint map $`h` slides the points of $`\iota_0`
near $`z_0` along the leaves to points of $`\iota_1`, and its germ at $`z_0` is the holonomy germ of
$`\gamma` (Connes; Kordyukov). In the holonomy file,
{name (scope := "TauCeti.Geometry.Manifold.Foliation.Holonomy")}`TauCeti.Foliation.IsSliding.germ_eq_of_isSliding`
proves that two slidings of the same path from $`\iota_0` to $`\iota_1` have equal endpoint germs
under its regularity hypotheses. General existence of slidings remains to be proved. For a good
foliation cover, the endpoint-map file proves that the endpoint map between boundaryless
transversals is a local diffeomorphism throughout $`U`.

Each sliding joins $`\iota_0 z` and $`\iota_1(h(z))` by a leafwise path, so these points lie on one
leaf. When $`\iota_1` is an inducing map, the endpoint map is continuous; when $`\iota_1` is
injective, it takes $`z_0` to the point of $`\iota_1` at which $`\gamma` ends. Transversals are
both. A sliding restricts to smaller open neighbourhoods of $`z_0`, and the constant path at a point
of a continuous $`\iota` slides from $`\iota` to itself with the identity as endpoint map. Slidings
of two consecutive leafwise paths concatenate, when the first endpoint map is continuous, to a
sliding of the concatenated path whose endpoint map is the composite of the two endpoint maps; this
is the functoriality of holonomy,
$`\operatorname{hol}(\gamma_2 \cdot \gamma_1) = \operatorname{hol}(\gamma_2) \circ \operatorname{hol}(\gamma_1)`,
at the level of slidings.

For the foliation of a normed space by the translates of a subspace $`S`, a straight leafwise path
slides between two parallel affine transversals by translating it, and the endpoint map is a
translation. For the lines of slope $`\theta` in $`\mathbb{R}^2`, this computes the holonomy of the
leaf segment from the vertical axis to the line $`\{1\} \times \mathbb{R}` as
$`v \mapsto v + \theta` ({forward}`TauCeti.Foliation.isSliding_slope`).

## Main definitions

* {forward}`TauCeti.Foliation.IsSliding`, applied to
  $`F, \iota_0, \iota_1, \gamma, z_0, U, \Gamma, h`: the family $`\Gamma` of leafwise paths, over
  the open neighbourhood $`U` of $`z_0`, slides $`\gamma` from $`\iota_0` to $`\iota_1` with
  endpoint map $`h`.

## Main results

* {forward}`TauCeti.Foliation.IsSliding.sameLeaf`: a sliding moves points along leaves.
* {forward}`TauCeti.Foliation.IsSliding.continuousOn`: the endpoint map of a sliding into an
  inducing map is continuous.
* {forward}`TauCeti.Foliation.IsSliding.apply_eq_of_injective`: the endpoint map of a sliding into
  an injective map sends $`z_0` to the point at which $`\gamma` ends.
* {forward}`TauCeti.Foliation.IsSliding.trans`: slidings of two consecutive leafwise paths
  concatenate to a sliding of the concatenated path, whose endpoint map is the composite of the two
  endpoint maps.
* {forward}`TauCeti.Foliation.IsSliding.eventually_apply_mem`: at a fixed time, the slid path stays
  in any given neighbourhood of the base path's point for parameters near $`z_0`.
* {forward}`TauCeti.Foliation.IsSliding.eventually_snd_eq`: near a time when the base path lies in a
  foliation chart, the slid paths have the same transverse coordinate as at the original time
  for parameters sufficiently close to $`z_0`.
* {forward}`TauCeti.Foliation.IsFoliationChart.exists_isSliding_of_snd_eq`: horizontal segments
  slide between continuous families of points with matching transverse coordinates.
* {forward}`TauCeti.Foliation.isSliding_const`: constant paths slide with the identity endpoint map.
* {forward}`TauCeti.Foliation.isSliding_ofSubmodule_add_smul`: straight leafwise paths slide between
  parallel affine transversals with a translation as endpoint map.
* {forward}`TauCeti.Foliation.isSliding_slope`: the holonomy of the lines of slope $`\theta` from
  the vertical axis to the line $`\{1\} \times \mathbb{R}` is $`v \mapsto v + \theta`.

## References

* A. Connes, _Noncommutative Geometry_, Academic Press (1994), Chapter II, §8.α, p. 123.
* Yu. A. Kordyukov, _Noncommutative geometry of foliations_, J. K-Theory 2 (2008), §2.2;
  arXiv:math/0504095v2, p. 8.
-/

public section

noncomputable section

open Filter Set Topology
open scoped Manifold ContDiff Topology

namespace TauCeti

namespace Foliation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {n : ℕ∞ω}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {k : ℕ} [IsManifold I (n + 1) M]
  (F : Foliation I n M k)
  {N₀ N₁ : Type*} [TopologicalSpace N₀]

/-- A sliding of the leafwise path {lean}`γ` from {lean}`ι₀` to {lean}`ι₁` over {lean}`U`: {lean}`U`
is an open neighbourhood of {lean}`z₀`, and {lean}`Γ` is a family of leafwise paths, jointly
continuous on $`U \times [0, 1]`, with $`\Gamma z` running from $`\iota_0 z` to $`\iota_1(h(z))` and
{lean}`Γ z₀ = γ` on $`[0, 1]`. When {lean}`ι₀` and {lean}`ι₁` are transversals, the germ of the
endpoint map {lean}`h` at {lean}`z₀` is the holonomy germ of {lean}`γ`. -/
structure IsSliding (ι₀ : N₀ → M) (ι₁ : N₁ → M) (γ : ℝ → M) (z₀ : N₀) (U : Set N₀)
    (Γ : N₀ → ℝ → M) (h : N₀ → N₁) : Prop where
  /-- The parameter set of a sliding is open. -/
  isOpen : IsOpen U
  /-- The parameter set of a sliding contains the base point. -/
  mem : z₀ ∈ U
  /-- The paths of a sliding depend jointly continuously on the parameter and the time. -/
  continuousOn_uncurry : ContinuousOn (Function.uncurry Γ) (U ×ˢ Icc 0 1)
  /-- The paths of a sliding are leafwise. -/
  isLeafwisePath : ∀ z ∈ U, F.IsLeafwisePath (Γ z)
  /-- The path {lean}`Γ z` of a sliding starts at {lean}`ι₀ z`. -/
  apply_zero : ∀ z ∈ U, Γ z 0 = ι₀ z
  /-- The path {lean}`Γ z` of a sliding ends at {lean}`ι₁ (h z)`. -/
  apply_one : ∀ z ∈ U, Γ z 1 = ι₁ (h z)
  /-- The path of a sliding at the base point is {lean}`γ` on $`[0, 1]`. -/
  eqOn : EqOn (Γ z₀) γ (Icc 0 1)

variable {F} {ι₀ : N₀ → M} {ι₁ : N₁ → M} {γ : ℝ → M} {z₀ : N₀} {U : Set N₀}
  {Γ : N₀ → ℝ → M} {h : N₀ → N₁}

namespace IsSliding

/-- Any path of a sliding can serve as its base path, with the same family and endpoint map. -/
theorem recenter (hs : F.IsSliding ι₀ ι₁ γ z₀ U Γ h) {z : N₀} (hz : z ∈ U) :
    F.IsSliding ι₀ ι₁ (Γ z) z U Γ h where
  isOpen := hs.isOpen
  mem := hz
  continuousOn_uncurry := hs.continuousOn_uncurry
  isLeafwisePath := hs.isLeafwisePath
  apply_zero := hs.apply_zero
  apply_one := hs.apply_one
  eqOn := eqOn_refl _ _

/-- A path that has a sliding is a leafwise path. -/
theorem isLeafwisePath_path (hs : F.IsSliding ι₀ ι₁ γ z₀ U Γ h) : F.IsLeafwisePath γ :=
  (hs.isLeafwisePath z₀ hs.mem).congr fun _ ht ↦ (hs.eqOn ht).symm

/-- A path that has a sliding from {lean}`ι₀` starts at {lean}`ι₀ z₀`. -/
theorem path_zero (hs : F.IsSliding ι₀ ι₁ γ z₀ U Γ h) : γ 0 = ι₀ z₀ :=
  (hs.eqOn (left_mem_Icc.2 zero_le_one)).symm.trans (hs.apply_zero z₀ hs.mem)

/-- A path that has a sliding to {lean}`ι₁` ends at the image under {lean}`ι₁` of the endpoint map
at {lean}`z₀`. -/
theorem path_one (hs : F.IsSliding ι₀ ι₁ γ z₀ U Γ h) : γ 1 = ι₁ (h z₀) :=
  (hs.eqOn (right_mem_Icc.2 zero_le_one)).symm.trans (hs.apply_one z₀ hs.mem)

/-- When {lean}`ι₁` is injective, the endpoint map of a sliding sends {lean}`z₀` to the point of
{lean}`ι₁` at which the path ends. -/
theorem apply_eq_of_injective (hs : F.IsSliding ι₀ ι₁ γ z₀ U Γ h)
    (hι₁ : Function.Injective ι₁) {z₁ : N₁} (h₁ : γ 1 = ι₁ z₁) : h z₀ = z₁ :=
  hι₁ (hs.path_one.symm.trans h₁)

/-- A sliding moves points along the leaves: {lean}`ι₀ z` and {lean}`ι₁ (h z)` lie on one leaf. -/
theorem sameLeaf (hs : F.IsSliding ι₀ ι₁ γ z₀ U Γ h) {z : N₀} (hz : z ∈ U) :
    F.SameLeaf (ι₀ z) (ι₁ (h z)) := by
  rw [← hs.apply_zero z hz, ← hs.apply_one z hz]
  exact (hs.isLeafwisePath z hz).sameLeaf (left_mem_Icc.2 zero_le_one)
    (right_mem_Icc.2 zero_le_one)

/-- The endpoint of the path $`\Gamma z` depends continuously on $`z`. -/
theorem continuousOn_apply_one (hs : F.IsSliding ι₀ ι₁ γ z₀ U Γ h) :
    ContinuousOn (fun z ↦ Γ z 1) U :=
  hs.continuousOn_uncurry.comp (continuousOn_id.prodMk continuousOn_const) fun _ hz ↦
    ⟨hz, right_mem_Icc.2 zero_le_one⟩

/-- When {lean}`ι₁` is an inducing map, for instance an embedding or a transversal, the endpoint map
of a sliding is continuous on its parameter set. -/
theorem continuousOn [TopologicalSpace N₁] (hs : F.IsSliding ι₀ ι₁ γ z₀ U Γ h)
    (hι₁ : IsInducing ι₁) : ContinuousOn h U :=
  hι₁.continuousOn_iff.2 <| hs.continuousOn_apply_one.congr fun z hz ↦ (hs.apply_one z hz).symm

/-- A sliding restricts to every smaller open neighbourhood of its base point. -/
theorem mono (hs : F.IsSliding ι₀ ι₁ γ z₀ U Γ h) {V : Set N₀} (hV : IsOpen V) (hz₀ : z₀ ∈ V)
    (hVU : V ⊆ U) : F.IsSliding ι₀ ι₁ γ z₀ V Γ h where
  isOpen := hV
  mem := hz₀
  continuousOn_uncurry := hs.continuousOn_uncurry.mono (prod_mono hVU subset_rfl)
  isLeafwisePath z hz := hs.isLeafwisePath z (hVU hz)
  apply_zero z hz := hs.apply_zero z (hVU hz)
  apply_one z hz := hs.apply_one z (hVU hz)
  eqOn := hs.eqOn

/-- *Slidings compose.* Let {lean}`Γ` slide the leafwise path {lean}`γ` from {lean}`ι₀` to
{lean}`ι₁` over {lean}`U` with endpoint map {lean}`h`, and let {lean}`Γ₂` slide {lean}`γ₂` from
{lean}`ι₁`, starting at the point {lean}`h z₀` where {lean}`γ` ends, to {lean}`ι₂` with endpoint map
{lean}`h₂`. If {lean}`h` is continuous on {lean}`U`, which holds when {lean}`ι₁` is an inducing map
such as a transversal ({name}`TauCeti.Foliation.IsSliding.continuousOn`), then the concatenations
{lean}`fun z ↦ TauCeti.curveConcatIcc (Γ z) (Γ₂ (h z))` slide the concatenation
{lean}`TauCeti.curveConcatIcc γ γ₂` from {lean}`ι₀` to {lean}`ι₂` over {lean}`U ∩ h ⁻¹' U₂`, with
the composite $`h_2 \circ h` as endpoint map. Once holonomy germs are known not to depend on the
sliding, this is the functoriality of holonomy,
$`\operatorname{hol}(\gamma_2 \cdot \gamma) = \operatorname{hol}(\gamma_2) \circ \operatorname{hol}(\gamma)`.
-/
theorem trans {N₂ : Type*} [TopologicalSpace N₁] {ι₂ : N₂ → M} {γ₂ : ℝ → M} {U₂ : Set N₁}
    {Γ₂ : N₁ → ℝ → M} {h₂ : N₁ → N₂} (hs₁ : F.IsSliding ι₀ ι₁ γ z₀ U Γ h)
    (hs₂ : F.IsSliding ι₁ ι₂ γ₂ (h z₀) U₂ Γ₂ h₂) (hh : ContinuousOn h U) :
    F.IsSliding ι₀ ι₂ (curveConcatIcc γ γ₂) z₀ (U ∩ h ⁻¹' U₂)
      (fun z ↦ curveConcatIcc (Γ z) (Γ₂ (h z))) (h₂ ∘ h) := by
  have hjoin (z : N₀) (hz : z ∈ U ∩ h ⁻¹' U₂) : Γ z 1 = Γ₂ (h z) 0 :=
    (hs₁.apply_one z hz.1).trans (hs₂.apply_zero (h z) hz.2).symm
  -- The second family, with parameter `z`, is the composite of `Γ₂` with `(z, t) ↦ (h z, t)`.
  have hΓ₂ : ContinuousOn (Function.uncurry fun z ↦ Γ₂ (h z)) ((U ∩ h ⁻¹' U₂) ×ˢ Icc 0 1) :=
    hs₂.continuousOn_uncurry.comp
      (((hh.mono inter_subset_left).comp continuousOn_fst mapsTo_fst_prod).prodMk
        continuousOn_snd)
      fun _ hp ↦ ⟨hp.1.2, hp.2⟩
  exact
    { isOpen := hh.isOpen_inter_preimage hs₁.isOpen hs₂.isOpen
      mem := ⟨hs₁.mem, hs₂.mem⟩
      continuousOn_uncurry :=
        ((hs₁.continuousOn_uncurry.mono (prod_mono inter_subset_left subset_rfl)).curveConcatIcc
          hΓ₂ hjoin).mono (prod_mono subset_rfl (subset_univ _))
      isLeafwisePath z hz := (hs₁.isLeafwisePath z hz.1).curveConcatIcc
        (hs₂.isLeafwisePath (h z) hz.2) (hjoin z hz)
      apply_zero z hz := by rw [curveConcatIcc_zero, hs₁.apply_zero z hz.1]
      apply_one z hz := by rw [curveConcatIcc_one, hs₂.apply_one (h z) hz.2, Function.comp_apply]
      eqOn := by rw [curveConcatIcc_congr hs₁.eqOn hs₂.eqOn]; exact eqOn_refl _ _ }

-- The sliding locality lemmas below adapt the argument in Tau Ceti PR #56723:
-- https://github.com/TauCetiProject/TauCeti/pull/56723
/-- Near any fixed time, a sliding sends nearby parameters and times into a prescribed
neighbourhood of the corresponding point on the base path. -/
theorem exists_pos_eventually_mapsTo_ball
    (hs : F.IsSliding ι₀ ι₁ γ z₀ U Γ h) (t : unitInterval) {W : Set M} (hW : W ∈ 𝓝 (γ t)) :
    ∃ r > 0, ∀ᶠ z in 𝓝 z₀, z ∈ U ∧ MapsTo (Γ z) (Metric.ball (t : ℝ) r ∩ unitInterval) W := by
  have ht : (z₀, (t : ℝ)) ∈ U ×ˢ unitInterval := ⟨hs.mem, t.property⟩
  have he : (Function.uncurry Γ) ⁻¹' W ∈ 𝓝[U ×ˢ unitInterval] (z₀, (t : ℝ)) :=
    (hs.continuousOn_uncurry _ ht) (by simpa only [Function.uncurry_apply_pair, hs.eqOn t.property]
      using hW)
  obtain ⟨A, hA, B, hB, hsub⟩ := mem_nhdsWithin_prod_iff.1 he
  obtain ⟨C, hC, hCB⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hB
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hC
  rw [nhdsWithin_eq_nhds.2 (hs.isOpen.mem_nhds hs.mem)] at hA
  refine ⟨r, hr, ?_⟩
  filter_upwards [hA, hs.isOpen.mem_nhds hs.mem] with z hz hzU
  exact ⟨hzU, fun u hu ↦ mem_preimage.1 (hsub (mk_mem_prod hz (hCB ⟨hball hu.1, hu.2⟩)))⟩

/-- At a fixed time, the points of a sliding over nearby parameters lie in any prescribed
neighbourhood of the point on the base path. -/
theorem eventually_apply_mem (hs : F.IsSliding ι₀ ι₁ γ z₀ U Γ h)
    (t : unitInterval) {W : Set M} (hW : W ∈ 𝓝 (γ t)) : ∀ᶠ z in 𝓝 z₀, Γ z t ∈ W := by
  obtain ⟨r, hr, he⟩ := hs.exists_pos_eventually_mapsTo_ball t hW
  exact he.mono fun z hz ↦ hz.2 ⟨Metric.mem_ball_self hr, t.property⟩

/-- Near a time when the base path of a sliding lies in a foliation chart, the slid paths
over nearby parameters have the same transverse coordinate as at the original time. -/
theorem eventually_snd_eq
    {P Q : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] {m : ℕ∞ω} (hs : F.IsSliding ι₀ ι₁ γ z₀ U Γ h)
    {φ : PartialDiffeomorph I 𝓘(ℝ, P × Q) M (P × Q) m}
    (hφ : F.IsFoliationChart φ) (hm : m ≠ 0) {t : unitInterval} (ht : γ t ∈ φ.source) :
    ∀ᶠ s : unitInterval in 𝓝 t, ∀ᶠ z in 𝓝 z₀, (φ (Γ z s)).2 = (φ (Γ z t)).2 := by
  obtain ⟨r, hr, he⟩ := hs.exists_pos_eventually_mapsTo_ball t (φ.open_source.mem_nhds ht)
  filter_upwards [continuous_subtypeVal.continuousAt (Metric.ball_mem_nhds (t : ℝ) hr)]
    with s hsball
  have hsball' : (s : ℝ) ∈ Metric.ball (t : ℝ) r := hsball
  have hsub : uIcc (s : ℝ) t ⊆ unitInterval := uIcc_subset_Icc s.property t.property
  have hball : uIcc (s : ℝ) t ⊆ Metric.ball (t : ℝ) r :=
    (convex_ball (t : ℝ) r).ordConnected.uIcc_subset hsball' (Metric.mem_ball_self hr)
  filter_upwards [he] with z hz
  have hsrc := hz.2.mono_left (subset_inter hball hsub)
  obtain hst | hts := le_total (s : ℝ) t
  · rw [uIcc_of_le hst] at hsub hsrc
    exact hφ.snd_eq_of_isLeafwisePath hm (hs.isLeafwisePath z hz.1) hsub hsrc hst
  · rw [uIcc_comm, uIcc_of_le hts] at hsub hsrc
    exact (hφ.snd_eq_of_isLeafwisePath hm (hs.isLeafwisePath z hz.1) hsub hsrc hts).symm

end IsSliding

/-- If two locally continuous families of points lie in the same plaque for each parameter
near {lean}`z₀`, horizontal segments in the chart give a sliding with endpoint map {lean}`f`. -/
theorem IsFoliationChart.exists_isSliding_of_snd_eq
    {P Q : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] {m : ℕ∞ω}
    {φ : PartialDiffeomorph I 𝓘(ℝ, P × Q) M (P × Q) m} {f : N₀ → N₁}
    (hφ : F.IsFoliationChart φ) (hm : 1 ≤ m)
    (h₀ : ∀ᶠ z in 𝓝 z₀, ContinuousAt ι₀ z) (h₁ : ∀ᶠ z in 𝓝 z₀, ContinuousAt (ι₁ ∘ f) z)
    (he : ∀ᶠ z in 𝓝 z₀, ι₀ z ∈ φ.source ∧ ι₁ (f z) ∈ φ.source ∧
      (φ (ι₀ z)).2 = (φ (ι₁ (f z))).2) :
    ∃ γ U Γ, F.IsSliding ι₀ ι₁ γ z₀ U Γ f := by
  obtain ⟨U, hU, ho, hz₀⟩ := eventually_nhds_iff.mp (he.and (h₀.and h₁))
  simp only [forall_and] at hU
  obtain ⟨⟨hsrc₀, hsrc₁, hsnd⟩, hc₀, hc₁⟩ := hU
  let a := φ ∘ ι₀
  let b := φ ∘ (ι₁ ∘ f)
  have ha : ContinuousOn a U := φ.contMDiffOn.continuousOn.comp
    (fun z hz ↦ (hc₀ z hz).continuousWithinAt) hsrc₀
  have hb : ContinuousOn b U := φ.contMDiffOn.continuousOn.comp
    (fun z hz ↦ (hc₁ z hz).continuousWithinAt) hsrc₁
  have hseg (z) (hz : z ∈ U) : segment ℝ (a z) (b z) ⊆ φ.target :=
    hφ.segment_subset_target_of_snd_eq (φ.map_source (hsrc₀ z hz)) (φ.map_source (hsrc₁ z hz))
      (hsnd z hz)
  let Δ (z : N₀) := φ.symm ∘ AffineMap.lineMap (a z) (b z) (k := ℝ)
  refine ⟨Δ z₀, U, Δ, ho, hz₀, ?_, fun z hz ↦
    hφ.isLeafwisePath_symm_comp_lineMap hm (hsnd z hz) (hseg z hz),
    ?_, ?_, eqOn_refl _ _⟩
  · have hline : ContinuousOn (fun p : N₀ × ℝ ↦ AffineMap.lineMap (a p.1) (b p.1) p.2)
        (U ×ˢ Icc 0 1) :=
      (ha.comp continuousOn_fst mapsTo_fst_prod).lineMap
        (hb.comp continuousOn_fst mapsTo_fst_prod) continuousOn_snd
    exact φ.symm.contMDiffOn.continuousOn.comp hline
      (fun p hp ↦ hseg p.1 hp.1 (lineMap_mem_segment ℝ _ _ hp.2))
  · intro z hz
    simp [Δ, a, hsrc₀ z hz]
  · intro z hz
    simp [Δ, b, hsrc₁ z hz]

variable (F) in
/-- *Constant paths slide with the identity.* The constant path at a point {lean}`ι z₀` of a
continuous map {lean}`ι` slides from {lean}`ι` to itself through the constant paths at the points of
{lean}`ι`, with the identity as endpoint map. -/
theorem isSliding_const {ι : N₀ → M} (hι : Continuous ι) (z₀ : N₀) :
    F.IsSliding ι ι (fun _ ↦ ι z₀) z₀ univ (fun z _ ↦ ι z) id where
  isOpen := isOpen_univ
  mem := mem_univ z₀
  continuousOn_uncurry := (hι.comp continuous_fst).continuousOn
  isLeafwisePath z _ := isLeafwisePath_const F (ι z)
  apply_zero _ _ := rfl
  apply_one _ _ := rfl
  eqOn _ _ := rfl

section ofSubmodule

variable (S : Submodule ℝ E) [FiniteDimensional ℝ S] (hn : 1 ≤ n)
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- *Translation holonomy of a linear foliation.* In the foliation of {lean}`E` by the translates of
{lean}`S`, let $`\iota_0 z = c_0 + L z` and $`\iota_1 z = c_1 + L z` be parallel affine maps, and
let $`v \in S` and {lean}`w` satisfy {lean}`c₀ + v = c₁ + L w`. Then the straight leafwise path
$`t \mapsto \iota_0 z_0 + t \cdot v` slides from $`\iota_0` to $`\iota_1` through the parallel paths
$`t \mapsto \iota_0 z + t \cdot v`, with the translation $`z \mapsto z + w` as endpoint map. -/
theorem isSliding_ofSubmodule_add_smul (L : G →L[ℝ] E) {c₀ c₁ v : E} (hv : v ∈ S) {w : G}
    (hw : c₀ + v = c₁ + L w) (z₀ : G) :
    (ofSubmodule S hn).IsSliding (fun z ↦ c₀ + L z) (fun z ↦ c₁ + L z)
      (fun t ↦ c₀ + L z₀ + t • v) z₀ univ (fun z t ↦ c₀ + L z + t • v) (fun z ↦ z + w) where
  isOpen := isOpen_univ
  mem := mem_univ z₀
  continuousOn_uncurry := by
    rw [Function.uncurry_def]
    fun_prop
  isLeafwisePath z _ := (isLeafwisePath_ofSubmodule_add_smul_iff S hn _ v).2 hv
  apply_zero _ _ := by simp
  apply_one z _ := by
    rw [one_smul, map_add, add_right_comm, hw]
    abel
  eqOn _ _ := rfl

end ofSubmodule

section slope

variable (hn : 1 ≤ n)

/-- *Holonomy of the lines of slope {lean}`θ`.* On $`\mathbb{R}^2` foliated by the lines of slope
{lean}`θ`, the leaf segment $`t \mapsto (t, v_0 + \theta t)` from $`(0, v_0)` to
$`(1, v_0 + \theta)` slides from the vertical axis $`\{0\} \times \mathbb{R}` to the line
$`\{1\} \times \mathbb{R}` through the parallel segments $`t \mapsto (t, v + \theta t)`, with
endpoint map $`v \mapsto v + \theta`. -/
theorem isSliding_slope (θ v₀ : ℝ) :
    (ofSubmodule (Submodule.span ℝ {((1 : ℝ), θ)}) hn).IsSliding
      (fun v : ℝ ↦ ((0 : ℝ), v)) (fun v : ℝ ↦ ((1 : ℝ), v)) (fun t ↦ (t, v₀ + θ * t)) v₀ univ
      (fun v t ↦ (t, v + θ * t)) (fun v ↦ v + θ) := by
  have hs := isSliding_ofSubmodule_add_smul _ hn (ContinuousLinearMap.inr ℝ ℝ ℝ) (c₀ := 0)
    (c₁ := (1, 0)) (Submodule.mem_span_singleton_self ((1 : ℝ), θ)) (w := θ)
    (by ext <;> simp) v₀
  convert hs using 2 <;> (try funext v) <;> ext <;> simp [mul_comm]

end slope

end Foliation

end TauCeti
