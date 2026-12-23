/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Fuchsian.LevelOne.Basic
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Index
import scripts.DocRoles

set_option doc.verso true

/-!
# The hyperbolic measure on the quotient $`\Gamma \backslash \mathbb{H}`

For a subgroup $`\Gamma \le \operatorname{SL}(2, \mathbb{Z})`, this file puts the hyperbolic area
measure on the orbit quotient $`\Gamma \backslash \mathbb{H}`, that is
{forward_lean}`MulAction.orbitRel.Quotient (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ))
UpperHalfPlane`, of the upper half-plane by the Möbius action of $`\Gamma`. It is the push-forward
along the quotient map of the invariant measure $`dx dy / y^2` of $`\mathbb{H}`, restricted to a
measurable fundamental domain.

A fundamental domain is taken for the _effective_ image {forward_lean}`Subgroup.map sl2zToPSL2R Γ`
of $`\Gamma` in $`\operatorname{PSL}(2, \mathbb{R})`, not for $`\Gamma` itself: when
$`-I \in \Gamma` the element $`-I` acts trivially on $`\mathbb{H}`, so no set is a fundamental
domain for $`\Gamma`. Both groups have the same orbits
({name}`Subgroup.orbitRel_map_sl2zToPSL2R_iff`), so the measure lives on the quotient by $`\Gamma`
itself, where $`\Gamma`-invariant functions on $`\mathbb{H}` descend. The measure does not depend
on the choice of fundamental domain ({forward}`Subgroup.quotientVolume_eq_map_restrict`), and its
total mass is the covolume of the effective image ({forward}`Subgroup.quotientVolume_univ`). For
$`\Gamma` of finite index, in particular for every congruence subgroup
({name}`CongruenceSubgroup.IsCongruenceSubgroup.finiteIndex`), the total mass is
$`[\operatorname{SL}(2, \mathbb{Z}) : \pm\Gamma] \cdot \pi / 3`, counting the index of $`\Gamma`
with $`-I` adjoined. At level one this is $`\pi / 3`, and at level two $`6 \cdot \pi / 3 = 2\pi`.

This measure is the base measure for the $`L^2` space of $`\Gamma \backslash \mathbb{H}`, on which
the hyperbolic Laplacian of a congruence quotient acts; integrals against it are integrals over a
fundamental domain ({forward}`Subgroup.lintegral_quotientVolume`,
{forward}`Subgroup.integral_quotientVolume`).

## Main declarations

* {forward}`Subgroup.quotientVolume`: the hyperbolic measure on $`\Gamma \backslash \mathbb{H}`.
* {forward}`Subgroup.quotientMk_smul`: the quotient map {forward_lean}`ℍ → Γ \ ℍ` absorbs the action
  of the effective image of $`\Gamma`.
* {forward}`Subgroup.quotientVolume_eq_map_restrict`: it is the push-forward of
  {name (full := MeasureTheory.MeasureSpace.volume)}`volume` restricted to any fundamental domain of
  the effective image of $`\Gamma`.
* {forward}`Subgroup.quotientVolume_univ`: its total mass is the covolume of the effective image.
* {forward}`Subgroup.quotientVolume_image_quotientMk_le`: the image in
  $`\Gamma \backslash \mathbb{H}` of a set of $`\mathbb{H}` has at most its hyperbolic area; in
  particular compact sets of $`\mathbb{H}` have images of finite measure.
* {forward}`Subgroup.instIsOpenPosMeasureQuotientVolume`: nonempty open sets of
  $`\Gamma \backslash \mathbb{H}` have positive measure, so continuous functions on
  $`\Gamma \backslash \mathbb{H}` that agree almost everywhere agree.
* {forward}`Subgroup.quotientVolume_univ_eq_withCenter_index_mul`: for $`\Gamma` of finite index,
  the total mass is $`[\operatorname{SL}(2, \mathbb{Z}) : \pm\Gamma] \cdot \pi / 3`, which is
  $`[\operatorname{SL}(2, \mathbb{Z}) : \Gamma] \cdot \pi / 3` when $`-I \in \Gamma`
  ({forward}`Subgroup.quotientVolume_univ_eq_index_mul_of_neg_one_mem`).
* {forward}`Subgroup.instIsFiniteMeasureQuotientVolume`,
  {forward}`Subgroup.instNeZeroQuotientVolume`: the measure is finite for $`\Gamma` of finite index
  and nonzero for every $`\Gamma`.
* {forward}`Subgroup.quotientVolume_top_univ`,
  {forward}`CongruenceSubgroup.quotientVolume_Gamma_two_univ`: the areas $`\pi / 3` of
  $`\operatorname{SL}(2, \mathbb{Z}) \backslash \mathbb{H}` and $`2\pi` of
  $`\Gamma(2) \backslash \mathbb{H}`.
* {forward}`CongruenceSubgroup.quotientVolume_Gamma0_univ`,
  {forward}`CongruenceSubgroup.quotientVolume_Gamma0_univ_eq_mul_prod`: the area of
  $`\Gamma_0(N) \backslash \mathbb{H}` is
  $`[\operatorname{SL}(2, \mathbb{Z}) : \Gamma_0(N)] \cdot \pi / 3 = (\pi / 3) \cdot N \cdot \prod_{p \mid N} (1 + 1 / p)`.

## References

* Svetlana Katok, _Fuchsian Groups_, Chicago Lectures in Mathematics, University of Chicago
  Press, 1992, §§3.1 and 4.1.
* Wenzhi Luo, Zeév Rudnick and Peter Sarnak, _On Selberg's eigenvalue conjecture_, Geom. Funct.
  Anal. 5 (1995), 387–401, §1.
-/

public section

open MeasureTheory MulAction Set UpperHalfPlane
open scoped MatrixGroups ENNReal Pointwise

namespace Subgroup

variable (Γ : Subgroup SL(2, ℤ))

/-- *The hyperbolic measure on $`\Gamma \backslash \mathbb{H}`.* The push-forward along the quotient
map $`\mathbb{H} \to \Gamma \backslash \mathbb{H}` of the invariant measure $`dx dy / y^2`
restricted to a measurable fundamental domain of the effective image {lean}`Γ.map sl2zToPSL2R`. By
{forward}`Subgroup.quotientVolume_eq_map_restrict` any such fundamental domain gives the same
measure. -/
noncomputable def quotientVolume : Measure (orbitRel.Quotient Γ ℍ) :=
  (volume.restrict (exists_isFundamentalDomain (Γ.map sl2zToPSL2R)).choose).map
    (Quotient.mk (orbitRel Γ ℍ))

/-- The quotient map $`\mathbb{H} \to \Gamma \backslash \mathbb{H}` is invariant under the effective
image of {lean}`Γ`: the point $`g \cdot z` lies in the {lean}`Γ`-orbit of {lean}`z` for every
{lean}`(g : PSL(2, ℝ)) ∈ Γ.map sl2zToPSL2R`. -/
@[simp]
theorem quotientMk_smul (g : Γ.map sl2zToPSL2R) (z : ℍ) :
    Quotient.mk (orbitRel Γ ℍ) (g • z) = Quotient.mk (orbitRel Γ ℍ) z := by
  obtain ⟨_, γ, hγ, rfl⟩ := g
  exact Quotient.sound ⟨⟨γ, hγ⟩, (sl2zToPSL2R_smul γ z).symm⟩

/-- The preimage in $`\mathbb{H}` of a set of $`\Gamma \backslash \mathbb{H}` is invariant under the
effective image of {lean}`Γ`. -/
private theorem preimage_smul_preimage_quotientMk (U : Set (orbitRel.Quotient Γ ℍ))
    (g : Γ.map sl2zToPSL2R) :
    (fun z : ℍ ↦ g • z) ⁻¹' (Quotient.mk (orbitRel Γ ℍ) ⁻¹' U) =
      Quotient.mk (orbitRel Γ ℍ) ⁻¹' U := by
  ext z
  simp only [mem_preimage, Γ.quotientMk_smul]

/-- *Independence of the fundamental domain.* The hyperbolic measure on
$`\Gamma \backslash \mathbb{H}` is the push-forward of {name}`volume` restricted to any measurable
fundamental domain of the effective image of {lean}`Γ` in $`\operatorname{PSL}(2, \mathbb{R})`.

The proof adapts Mathlib's {name}`MeasureTheory.IsFundamentalDomain.quotientMeasure_eq` to the
quotient by {lean}`Γ` rather than by its effective image. -/
theorem quotientVolume_eq_map_restrict {s : Set ℍ}
    (hs : IsFundamentalDomain (Γ.map sl2zToPSL2R) s) :
    Γ.quotientVolume = (volume.restrict s).map (Quotient.mk (orbitRel Γ ℍ)) := by
  ext U hU
  rw [quotientVolume, measure_map_restrict_apply _ _ hU, measure_map_restrict_apply _ _ hU]
  exact (exists_isFundamentalDomain (Γ.map sl2zToPSL2R)).choose_spec.2.2.measure_set_eq hs
    (measurableSet_quotient.mp hU) (Γ.preimage_smul_preimage_quotientMk U)

/-- The hyperbolic measure of a measurable set of $`\Gamma \backslash \mathbb{H}` is the area of the
part of a fundamental domain lying over it. -/
theorem quotientVolume_apply {s : Set ℍ} (hs : IsFundamentalDomain (Γ.map sl2zToPSL2R) s)
    {U : Set (orbitRel.Quotient Γ ℍ)} (hU : MeasurableSet U) :
    Γ.quotientVolume U = volume (Quotient.mk (orbitRel Γ ℍ) ⁻¹' U ∩ s) := by
  rw [Γ.quotientVolume_eq_map_restrict hs, measure_map_restrict_apply _ _ hU]

/-- The saturation of a set $`K \subseteq \mathbb{H}` under {lean}`Γ`, the preimage of its image in
$`\Gamma \backslash \mathbb{H}`, is the union of its translates by the effective image of {lean}`Γ`.
-/
theorem preimage_image_quotientMk (K : Set ℍ) :
    Quotient.mk (orbitRel Γ ℍ) ⁻¹' (Quotient.mk (orbitRel Γ ℍ) '' K) =
      ⋃ g : Γ.map sl2zToPSL2R, g • K := by
  ext z
  simp only [mem_preimage, mem_image, mem_iUnion, mem_smul_set_iff_inv_smul_mem]
  constructor
  · rintro ⟨k, hk, hkz⟩
    obtain ⟨γ, rfl⟩ := Quotient.exact hkz
    refine ⟨⟨sl2zToPSL2R γ, mem_map_of_mem _ γ.property⟩⁻¹, ?_⟩
    rwa [inv_inv, Subgroup.smul_def, sl2zToPSL2R_smul]
  · rintro ⟨g, hg⟩
    exact ⟨g⁻¹ • z, hg, Γ.quotientMk_smul g⁻¹ z⟩

/-- The image in $`\Gamma \backslash \mathbb{H}` of a measurable set of $`\mathbb{H}` is measurable.
-/
theorem measurableSet_image_quotientMk {K : Set ℍ} (hK : MeasurableSet K) :
    MeasurableSet (Quotient.mk (orbitRel Γ ℍ) '' K) := by
  rw [measurableSet_quotient, Quotient.mk''_eq_mk, preimage_image_quotientMk]
  exact MeasurableSet.iUnion fun g ↦ hK.const_smul g

/-- *The image of a set of $`\mathbb{H}` in $`\Gamma \backslash \mathbb{H}` has at most its
hyperbolic area*: the quotient map does not increase measure. -/
theorem quotientVolume_image_quotientMk_le (K : Set ℍ) :
    Γ.quotientVolume (Quotient.mk (orbitRel Γ ℍ) '' K) ≤ volume K := by
  obtain ⟨s, -, -, hs⟩ := exists_isFundamentalDomain (Γ.map sl2zToPSL2R)
  set M := toMeasurable volume K
  have hM : MeasurableSet M := measurableSet_toMeasurable _ _
  calc Γ.quotientVolume (Quotient.mk (orbitRel Γ ℍ) '' K)
      ≤ Γ.quotientVolume (Quotient.mk (orbitRel Γ ℍ) '' M) :=
        measure_mono (image_mono (subset_toMeasurable _ _))
    _ = volume ((⋃ g : Γ.map sl2zToPSL2R, g • M) ∩ s) := by
        rw [Γ.quotientVolume_apply hs (Γ.measurableSet_image_quotientMk hM),
          preimage_image_quotientMk]
    _ ≤ ∑' g : Γ.map sl2zToPSL2R, volume (g • M ∩ s) := by
        rw [iUnion_inter]
        exact measure_iUnion_le _
    _ = volume K := by rw [← hs.measure_eq_tsum, measure_toMeasurable]

/-- *The hyperbolic measure on $`\Gamma \backslash \mathbb{H}` charges every nonempty open set.* The
preimage in $`\mathbb{H}` of a nonempty open set is a nonempty open set invariant under {lean}`Γ`,
which a fundamental domain meets in positive area. -/
instance instIsOpenPosMeasureQuotientVolume : Measure.IsOpenPosMeasure Γ.quotientVolume := by
  refine ⟨fun U hU hne ↦ ?_⟩
  obtain ⟨s, -, -, hs⟩ := exists_isFundamentalDomain (Γ.map sl2zToPSL2R)
  set V := Quotient.mk (orbitRel Γ ℍ) ⁻¹' U
  have hV : IsOpen V := hU.preimage continuous_quotient_mk'
  have hVne : V.Nonempty := Quotient.mk_surjective.nonempty_preimage.mpr hne
  have hinv (g : Γ.map sl2zToPSL2R) : g • V = V := by
    ext z
    rw [mem_smul_set_iff_inv_smul_mem]
    exact Iff.of_eq (congrArg (· ∈ U) (Γ.quotientMk_smul g⁻¹ z))
  rw [Γ.quotientVolume_apply hs (measurableSet_quotient.mpr hV.measurableSet)]
  intro h0
  refine hV.measure_ne_zero volume hVne ?_
  rw [hs.measure_eq_tsum V]
  simp only [hinv]
  exact tsum_eq_zero_iff.mpr fun _ ↦ h0

/-- *The area of $`\Gamma \backslash \mathbb{H}`* is the covolume of the effective image of
{lean}`Γ` in $`\operatorname{PSL}(2, \mathbb{R})`. -/
theorem quotientVolume_univ :
    Γ.quotientVolume univ = covolume (Γ.map sl2zToPSL2R) ℍ := by
  obtain ⟨s, -, -, hs⟩ := exists_isFundamentalDomain (Γ.map sl2zToPSL2R)
  rw [Γ.quotientVolume_apply hs MeasurableSet.univ, preimage_univ, univ_inter,
    hs.covolume_eq_volume]

/-- *The area of $`\Gamma \backslash \mathbb{H}` for {lean}`Γ` of finite index* is
$`[\operatorname{SL}(2, \mathbb{Z}) : \pm\Gamma] \cdot \pi / 3`: the index of {lean}`Γ` with $`-I`
adjoined times the area $`\pi / 3` of the level-one quotient. -/
theorem quotientVolume_univ_eq_withCenter_index_mul [Γ.FiniteIndex] :
    Γ.quotientVolume univ = Γ.withCenter.index * ENNReal.ofReal (Real.pi / 3) := by
  have : (Γ.map sl2zToPSL2R).IsFiniteRelIndex psl2zToPSL2R.range :=
    ⟨by rw [relIndex_map_sl2zToPSL2R]; exact FiniteIndex.index_ne_zero⟩
  rw [quotientVolume_univ, covolume_eq_index_mul_covolume Γ.map_sl2zToPSL2R_le_range_psl2zToPSL2R,
    ← relIndex, relIndex_map_sl2zToPSL2R, TauCeti.ModularGroup.covolume_psl2zToPSL2RRange]

/-- For {lean}`Γ` of finite index, in particular for a congruence subgroup, the quotient
$`\Gamma \backslash \mathbb{H}` has finite hyperbolic area. -/
instance instIsFiniteMeasureQuotientVolume [Γ.FiniteIndex] : IsFiniteMeasure Γ.quotientVolume :=
  ⟨by
    rw [Γ.quotientVolume_univ_eq_withCenter_index_mul]
    exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) ENNReal.ofReal_lt_top⟩

/-- The hyperbolic measure on $`\Gamma \backslash \mathbb{H}` is nonzero: the quotient has positive
area. -/
instance instNeZeroQuotientVolume : NeZero Γ.quotientVolume :=
  ⟨Measure.measure_univ_pos.mp <| by
    rw [quotientVolume_univ]
    exact MeasureTheory.covolume_pos <|
      Measure.measure_univ_pos.mp <| isOpen_univ.measure_pos _ univ_nonempty⟩

/-- *Integration over $`\Gamma \backslash \mathbb{H}`* of an almost everywhere measurable
nonnegative function is integration of its lift over any fundamental domain of the effective image
of {lean}`Γ`. -/
theorem lintegral_quotientVolume {s : Set ℍ} (hs : IsFundamentalDomain (Γ.map sl2zToPSL2R) s)
    {f : orbitRel.Quotient Γ ℍ → ℝ≥0∞} (hf : AEMeasurable f Γ.quotientVolume) :
    ∫⁻ x, f x ∂Γ.quotientVolume = ∫⁻ z in s, f (Quotient.mk (orbitRel Γ ℍ) z) := by
  rw [Γ.quotientVolume_eq_map_restrict hs] at hf ⊢
  exact lintegral_map' hf measurable_quotient_mk''.aemeasurable

/-- *Integration over $`\Gamma \backslash \mathbb{H}`* of an almost everywhere strongly measurable
function is integration of its lift over any fundamental domain of the effective image of {lean}`Γ`.
-/
theorem integral_quotientVolume {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set ℍ} (hs : IsFundamentalDomain (Γ.map sl2zToPSL2R) s)
    {f : orbitRel.Quotient Γ ℍ → E} (hf : AEStronglyMeasurable f Γ.quotientVolume) :
    ∫ x, f x ∂Γ.quotientVolume = ∫ z in s, f (Quotient.mk (orbitRel Γ ℍ) z) := by
  rw [Γ.quotientVolume_eq_map_restrict hs] at hf ⊢
  exact integral_map measurable_quotient_mk''.aemeasurable hf

/-- *The area of $`\Gamma \backslash \mathbb{H}` for {lean}`Γ` of finite index containing $`-I`* is
$`[\operatorname{SL}(2, \mathbb{Z}) : \Gamma] \cdot \pi / 3`. This applies to
$`\operatorname{SL}(2, \mathbb{Z})`, $`\Gamma_0(N)` and $`\Gamma(2)`. -/
theorem quotientVolume_univ_eq_index_mul_of_neg_one_mem [Γ.FiniteIndex] (h : -1 ∈ Γ) :
    Γ.quotientVolume univ = Γ.index * ENNReal.ofReal (Real.pi / 3) := by
  rw [quotientVolume_univ_eq_withCenter_index_mul,
    withCenter_eq_self_iff.mpr (Matrix.SpecialLinearGroup.center_le_iff_neg_one_mem.mpr h)]

/-- *The area of the level-one quotient* $`\operatorname{SL}(2, \mathbb{Z}) \backslash \mathbb{H}`
is $`\pi / 3`. -/
theorem quotientVolume_top_univ :
    (⊤ : Subgroup SL(2, ℤ)).quotientVolume univ = ENNReal.ofReal (Real.pi / 3) := by
  rw [quotientVolume_univ_eq_index_mul_of_neg_one_mem _ (mem_top _), index_top, Nat.cast_one,
    one_mul]

end Subgroup

namespace CongruenceSubgroup

/-- *The area of $`\Gamma(2) \backslash \mathbb{H}`* is $`2\pi`: the group $`\Gamma(2)` contains
$`-I` and has index $`|\operatorname{SL}(2, \mathbb{Z}/2\mathbb{Z})| = 6`. -/
theorem quotientVolume_Gamma_two_univ :
    (Gamma 2).quotientVolume Set.univ = ENNReal.ofReal (2 * Real.pi) := by
  rw [Subgroup.quotientVolume_univ_eq_index_mul_of_neg_one_mem _
    (neg_one_mem_Gamma_iff.mpr dvd_rfl), index_Gamma_two, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by norm_num)]
  ring_nf

/-- *The area of $`\Gamma_0(N) \backslash \mathbb{H}`* is
$`[\operatorname{SL}(2, \mathbb{Z}) : \Gamma_0(N)] \cdot \pi / 3`: the group $`\Gamma_0(N)` contains
$`-I`. -/
theorem quotientVolume_Gamma0_univ {N : ℕ} [NeZero N] :
    (Gamma0 N).quotientVolume univ = (Gamma0 N).index * ENNReal.ofReal (Real.pi / 3) :=
  Subgroup.quotientVolume_univ_eq_index_mul_of_neg_one_mem _ (by simp [Gamma0_mem])

/-- *Dedekind's form of the area of $`\Gamma_0(N) \backslash \mathbb{H}`*:
$`(\pi / 3) \cdot N \cdot \prod_{p \mid N} (1 + 1 / p)`. -/
theorem quotientVolume_Gamma0_univ_eq_mul_prod {N : ℕ} [NeZero N] :
    (Gamma0 N).quotientVolume univ =
      ENNReal.ofReal (Real.pi / 3 * N * ∏ p ∈ N.primeFactors, (1 + (p : ℝ)⁻¹)) := by
  rw [quotientVolume_Gamma0_univ, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _), Gamma0_index_eq_mul_prod_one_add_inv]
  ring_nf

end CongruenceSubgroup
