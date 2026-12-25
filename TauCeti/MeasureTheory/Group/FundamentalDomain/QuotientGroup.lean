/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.FundamentalDomain
public import TauCeti.MeasureTheory.Group.QuotientGroup
import TauCeti.MeasureTheory.Function.LusinN.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Fundamental domains in a quotient by a normal subgroup

Let $`N` be a countable normal subgroup of a group $`G` with a left invariant measure $`\mu`, and
let $`\Gamma` be a subgroup containing $`N`. Give $`G / N` the quotient σ-algebra and the
push-forward measure of $`\mu` along {name}`QuotientGroup.mk`. The image of a fundamental domain
$`s` of the left action of $`\Gamma` on $`G` is a fundamental domain of the left action of the
image of $`\Gamma` on $`G / N`, and its measure is that of the saturation
$`\bigcup n \in N, n \cdot s`, a union of almost disjoint translates of $`s`. When $`N` is finite,
$`\Gamma` is countable and $`\Gamma` has a fundamental domain, the covolume of the image of
$`\Gamma` is therefore {forward_lean}`Nat.card N` times the covolume of $`\Gamma`.

This is the comparison of covolumes along a finite quotient such as
$`\operatorname{SL}(2, \mathbb{R}) \to \operatorname{PSL}(2, \mathbb{R})`, where the image of
$`\operatorname{SL}(2, \mathbb{Z})` has twice the covolume of $`\operatorname{SL}(2, \mathbb{Z})`.

## Main results

* {forward}`QuotientGroup.preimage_image_mk_eq_iUnion_smul`: for normal $`N`, the saturation of $`s`
  is $`\bigcup n \in N, n \cdot s`.
* {forward}`QuotientGroup.smul_image_mk`: left multiplication by the image of $`\gamma` carries the
  image of $`s` to the image of $`\gamma \cdot s`.
* {forward}`QuotientGroup.measurableSet_image_mk`: for countable normal $`N`, the image of a
  measurable set is measurable.
* {forward}`QuotientGroup.measure_preimage_image_mk_eq_zero`: for countable normal $`N` and a left
  invariant measure, the saturation of a null set is null.
* {forward}`QuotientGroup.map_mk_apply_eq_zero`: a set in $`G / N` is null for the push-forward
  measure if its preimage is null.
* {forward}`MeasureTheory.IsFundamentalDomain.image_mk`: the image of a fundamental domain of
  $`\Gamma` is a fundamental domain of its image under {name}`QuotientGroup.mk'`.
* {forward}`MeasureTheory.IsFundamentalDomain.map_mk_image`: it has measure
  {forward_lean}`Nat.card N` times $`\mu(s)`.
* {forward}`MeasureTheory.covolume_map_mk'`: the covolume of the image of $`\Gamma` is
  {forward_lean}`Nat.card N` times the covolume of $`\Gamma`, when $`\Gamma` has a fundamental
  domain.
-/

public section

open MeasureTheory Measure Set

open scoped Pointwise ENNReal

variable {G : Type*} [Group G] [MeasurableSpace G]

namespace QuotientGroup

variable {N : Subgroup G} [N.Normal]

omit [MeasurableSpace G] in
/-- For a normal subgroup {lean}`N`, the saturation $`mk^{-1}(mk '' s)` of a set {lean}`s` is the
union of its left translates by the elements of {lean}`N`: it is $`s \cdot N`, and
$`s \cdot N = N \cdot s` by normality. -/
theorem preimage_image_mk_eq_iUnion_smul (s : Set G) :
    mk ⁻¹' ((mk : G → G ⧸ N) '' s) = ⋃ n : N, (n : G) • s := by
  rw [preimage_image_mk_eq_iUnion_image]
  ext x
  simp only [mem_iUnion, mem_image, mem_smul_set, smul_eq_mul]
  constructor
  · rintro ⟨n, y, hy, rfl⟩
    exact ⟨⟨y * n * y⁻¹, ‹N.Normal›.conj_mem n n.property y⟩, y, hy, inv_mul_cancel_right _ _⟩
  · rintro ⟨n, y, hy, rfl⟩
    refine ⟨⟨y⁻¹ * n * y, ?_⟩, y, hy, by group⟩
    simpa using ‹N.Normal›.conj_mem n n.property y⁻¹

omit [MeasurableSpace G] in
/-- Left multiplication by the image of {lean}`γ` carries the image of {lean}`s` in $`G / N` to the
image of $`\gamma \cdot s`. -/
theorem smul_image_mk (γ : G) (s : Set G) :
    (γ : G ⧸ N) • ((mk : G → G ⧸ N) '' s) = mk '' (γ • s) := by
  simpa using (image_smul_distrib (mk' N) γ s).symm

variable [MeasurableMul G] [Countable N]

/-- For a countable normal subgroup {lean}`N`, the image in $`G / N` of a measurable set is
measurable: its preimage is the countable union of the translates $`n \cdot s`, $`n \in N`. -/
theorem measurableSet_image_mk {s : Set G} (hs : MeasurableSet s) :
    MeasurableSet ((mk : G → G ⧸ N) '' s) := by
  refine measurableSet_quotient.mpr ?_
  rw [preimage_image_mk_eq_iUnion_smul]
  exact .iUnion fun n ↦ hs.const_smul _

variable {μ : Measure G} [μ.IsMulLeftInvariant]

/-- For a countable normal subgroup {lean}`N` and a left invariant measure {lean}`μ`, the saturation
$`mk^{-1}(mk '' s)` of a {lean}`μ`-null set {lean}`s` is {lean}`μ`-null: it is a countable union of
translates of {lean}`s`. -/
theorem measure_preimage_image_mk_eq_zero {s : Set G} (hs : μ s = 0) :
    μ (mk ⁻¹' ((mk : G → G ⧸ N) '' s)) = 0 := by
  rw [preimage_image_mk_eq_iUnion_smul]
  exact measure_iUnion_null fun n ↦ by rw [measure_smul]; exact hs

/-- For a countable normal subgroup {lean}`N` and a left invariant measure {lean}`μ`, a set in
$`G / N` whose preimage is {lean}`μ`-null is null for the push-forward measure: the saturation of a
measurable null hull of the preimage is a measurable null saturated set. -/
theorem map_mk_apply_eq_zero {t : Set (G ⧸ N)} (ht : μ (mk ⁻¹' t) = 0) : μ.map mk t = 0 := by
  set u := toMeasurable μ (mk ⁻¹' t)
  have hu : μ u = 0 := by rwa [measure_toMeasurable]
  refine measure_mono_null (show t ⊆ (mk : G → G ⧸ N) '' u from fun y hy ↦ ?_) ?_
  · obtain ⟨x, rfl⟩ := mk_surjective y
    exact ⟨x, subset_toMeasurable μ _ hy, rfl⟩
  · rw [map_apply measurable_coe (measurableSet_image_mk (measurableSet_toMeasurable _ _))]
    exact measure_preimage_image_mk_eq_zero hu

/-- For a countable normal subgroup {lean}`N` and a left invariant measure {lean}`μ`, the image of a
{lean}`μ`-null set is null for the push-forward measure on $`G / N`. -/
theorem map_mk_image_eq_zero {s : Set G} (hs : μ s = 0) :
    μ.map mk ((mk : G → G ⧸ N) '' s) = 0 :=
  map_mk_apply_eq_zero (measure_preimage_image_mk_eq_zero hs)

end QuotientGroup

namespace MeasureTheory

open QuotientGroup

variable [MeasurableMul G] {N Γ : Subgroup G} [N.Normal] [Countable N] {μ : Measure G}
  [μ.IsMulLeftInvariant] {s : Set G}

/-- *Fundamental domains descend along a quotient.* If {lean}`N` is a countable normal subgroup of
{lean}`G` contained in {lean}`Γ` and {lean}`μ` is left invariant, the image in $`G / N` of a
fundamental domain of the left action of {lean}`Γ` on {lean}`G` is a fundamental domain of the left
action of the image of {lean}`Γ`, for the push-forward measure. -/
theorem IsFundamentalDomain.image_mk (hNΓ : N ≤ Γ) (hs : IsFundamentalDomain Γ s μ) :
    IsFundamentalDomain (Γ.map (QuotientGroup.mk' N)) ((QuotientGroup.mk : G → G ⧸ N) '' s)
      (μ.map QuotientGroup.mk) where
  nullMeasurableSet := by
    have hn : TauCeti.HasLusinN (QuotientGroup.mk : G → G ⧸ N) (toMeasurable μ s) μ
        (μ.map QuotientGroup.mk) :=
      TauCeti.hasLusinN_def.mpr fun _ _ ↦ map_mk_image_eq_zero
    exact (measurableSet_image_mk (measurableSet_toMeasurable μ s)).nullMeasurableSet.congr
      (hn.image_ae_eq_image_of_subset (subset_toMeasurable μ s)
        hs.nullMeasurableSet.toMeasurable_ae_eq.symm).symm
  ae_covers := by
    refine ae_iff.mpr (map_mk_apply_eq_zero (measure_mono_null ?_ (ae_iff.mp hs.ae_covers)))
    intro x hx ⟨γ, hγ⟩
    refine hx ⟨⟨QuotientGroup.mk γ, γ, γ.property, rfl⟩, ?_⟩
    exact ⟨γ • x, hγ, rfl⟩
  aedisjoint := by
    rintro ⟨_, γ, hγ, rfl⟩ ⟨_, γ', hγ', rfl⟩ hne
    simp only [Function.onFun, AEDisjoint, Subgroup.smul_def, QuotientGroup.coe_mk']
    refine map_mk_apply_eq_zero ?_
    rw [preimage_inter, smul_image_mk, smul_image_mk, preimage_image_mk_eq_iUnion_smul,
      preimage_image_mk_eq_iUnion_smul, iUnion_inter_iUnion]
    refine measure_iUnion_null fun n ↦ measure_iUnion_null fun m ↦ ?_
    rw [smul_smul, smul_smul]
    have hne' : (⟨n * γ, Γ.mul_mem (hNΓ n.property) hγ⟩ : Γ) ≠
        ⟨m * γ', Γ.mul_mem (hNΓ m.property) hγ'⟩ := by
      intro h
      apply hne
      have h' : (QuotientGroup.mk (n * γ) : G ⧸ N) = QuotientGroup.mk (m * γ') :=
        congrArg (fun g : Γ ↦ QuotientGroup.mk (g : G)) h
      exact Subtype.ext (by
        simpa [mk_mul, (eq_one_iff (n : G)).mpr n.property, (eq_one_iff (m : G)).mpr m.property]
          using h')
    exact hs.aedisjoint hne'

/-- *Measure of a descended fundamental domain.* For a finite normal subgroup {lean}`N` contained in
{lean}`Γ` and a left invariant {lean}`μ`, the image in $`G / N` of a fundamental domain {lean}`s` of
{lean}`Γ` has push-forward measure {lean}`Nat.card N * μ s`: its preimage is the almost disjoint
union of the $`|N|` translates $`n \cdot s`, $`n \in N`. -/
theorem IsFundamentalDomain.map_mk_image [Finite N] (hNΓ : N ≤ Γ)
    (hs : IsFundamentalDomain Γ s μ) :
    μ.map QuotientGroup.mk ((QuotientGroup.mk : G → G ⧸ N) '' s) = Nat.card N * μ s := by
  rw [map_apply₀ measurable_coe.aemeasurable (hs.image_mk hNΓ).nullMeasurableSet,
    preimage_image_mk_eq_iUnion_smul, measure_iUnion₀]
  · simp [measure_smul, ENNReal.tsum_const, ENat.card_eq_coe_natCard]
  · intro n m hnm
    have hne : (⟨n, hNΓ n.property⟩ : Γ) ≠ ⟨m, hNΓ m.property⟩ := fun h ↦
      hnm (Subtype.ext (congrArg (fun g : Γ ↦ (g : G)) h))
    exact hs.aedisjoint hne
  · exact fun n ↦ hs.nullMeasurableSet.smul _

/-- *Covolume along a finite quotient.* For a countable subgroup {lean}`Γ` of {lean}`G` containing a
finite normal subgroup {lean}`N`, and a left invariant {lean}`μ`, the covolume of the image of
{lean}`Γ` in $`G / N` for the push-forward measure is {lean}`Nat.card N` times the covolume of
{lean}`Γ`, provided {lean}`Γ` has a fundamental domain. -/
theorem covolume_map_mk' [Finite N] [Countable Γ] (hNΓ : N ≤ Γ) (h : HasFundamentalDomain Γ G μ) :
    covolume (Γ.map (QuotientGroup.mk' N)) (G ⧸ N) (μ.map QuotientGroup.mk) =
      Nat.card N * covolume Γ G μ := by
  obtain ⟨s, hs⟩ := h.ExistsIsFundamentalDomain
  have : Countable (Γ.map (QuotientGroup.mk' N)) :=
    Function.Surjective.countable (f := fun γ : Γ ↦ ⟨QuotientGroup.mk' N γ, γ, γ.property, rfl⟩)
      fun ⟨_, γ, hγ, h⟩ ↦ ⟨⟨γ, hγ⟩, Subtype.ext h⟩
  have := isMulLeftInvariant_map_mk N μ
  rw [(hs.image_mk hNΓ).covolume_eq_volume, hs.map_mk_image hNΓ, hs.covolume_eq_volume]

end MeasureTheory
