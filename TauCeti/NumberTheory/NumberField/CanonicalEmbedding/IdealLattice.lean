/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
public import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic
public import Mathlib.RingTheory.ClassGroup.Basic
public import TauCeti.NumberTheory.NumberField.FractionalIdeal.Basic
import TauCeti.Algebra.Module.ZLattice.Summable
import scripts.DocRoles

set_option doc.verso true

/-!
# The index of one ideal lattice in another

An invertible fractional ideal $`I` of a number field $`K` is a full $`\mathbb{Z}`-lattice in $`K`,
and its image {name (full := NumberField.mixedEmbedding.idealLattice)}`mixedEmbedding.idealLattice`
of $`K` and $`I` is a full lattice in the mixed space. If $`J \le I` are two such ideals, the index
of $`J` in $`I` is the ratio of their absolute norms. This is the lattice-theoretic meaning of the
norm of a fractional ideal: for an integral ideal $`\mathfrak{a}`, the lattice of
$`I \cdot \mathfrak{a}` has index $`N \mathfrak{a}` in the lattice of $`I`, which is how congruence
conditions modulo $`\mathfrak{a}` are counted among the lattice points of $`I`.

The index is computed in $`K` by
{name}`NumberField.relIndex_fractionalIdeal_eq_absNorm_div_absNorm`, and transported to the mixed
space along the injective embedding.

## Main definitions

* {forward}`NumberField.mixedEmbedding.idealLatticeEquiv`: the bijection between the points of a
  fractional ideal $`I` and the points of its lattice $`\operatorname{idealLattice}(K, I)`, given by
  the mixed embedding.
* {forward}`NumberField.mixedEmbedding.coeIdealLatticeEquiv`: the same bijection for the fractional
  ideal $`I` in place of its underlying submodule.
* {forward}`Ideal.mixedBasisElem`: the $`\nu`-th $`\mathbb{Z}`-basis element of a nonzero integral
  ideal $`I` in $`K`, indexed by {name}`NumberField.mixedEmbedding.index` of $`K`.
* {forward}`Ideal.mixedLatticeBasis`: an $`\mathbb{R}`-basis of $`\operatorname{mixedSpace}(K)`
  indexed by $`\operatorname{index}(K)` whose $`\mathbb{Z}`-span is the mixed-space lattice of $`I`.

## Main results

* {forward}`NumberField.mixedEmbedding.relIndex_idealLattice`: the index of the lattice of $`J` in
  the lattice of $`I` is $`\operatorname{absNorm}(J) / \operatorname{absNorm}(I)`.
* {forward}`NumberField.mixedEmbedding.relIndex_idealLattice_mul_mk0`: the lattice of
  $`I \cdot \mathfrak{a}` has index $`N \mathfrak{a}` in the lattice of $`I`.
* {forward}`NumberField.mixedEmbedding.covolume_idealLattice_mul_mk0`: the covolume of the lattice
  of $`I \cdot \mathfrak{a}` is $`N \mathfrak{a}` times the covolume of the lattice of $`I`.
* {forward}`NumberField.mixedEmbedding.norm_ne_zero_of_mem_idealLattice`: the nonzero points of an
  ideal lattice have nonzero norm.
* {forward}`NumberField.mixedEmbedding.mixedEmbedding_mul_mem_idealLattice_iff`: multiplication by
  the image of $`a \in K^x` carries the lattice of $`I` onto the lattice of $`(a) I`.
* {forward}`NumberField.mixedEmbedding.norm_coe_idealLattice_eq_zero_iff`: a point of
  $`\operatorname{idealLattice}(K, I)` has mixed norm zero iff it is zero.
* {forward}`NumberField.mixedEmbedding.summable_indicator_one_add_norm_pow_inv`:
  $`\xi \mapsto (1 + \|\sigma \xi\|)^{-k}` is summable over a fractional ideal once $`k` exceeds the
  rank of its lattice.
* {forward}`Ideal.mixedBasisElem_mem`, {forward}`Ideal.linearIndependent_mixedBasisElem`,
  {forward}`Ideal.span_int_mixedBasisElem`: {forward}`Ideal.mixedBasisElem` lies in
  {name}`IsLocalization.coeSubmodule` of $`K` and $`I`, is $`\mathbb{Z}`-linearly independent, and
  spans {name}`IsLocalization.coeSubmodule` of $`K` and $`I` over $`\mathbb{Z}`.
* {forward}`Ideal.mem_coeSubmodule_iff_mem_span_mixedLatticeBasis`,
  {forward}`Ideal.isAddFundamentalDomain_mixedLatticeBasis`,
  {forward}`Ideal.abs_det_stdBasis_mixedLatticeBasis`: the $`\mathbb{Z}`-span, fundamental domain,
  and change-of-basis determinant ($`N(I) \cdot \operatorname{covolume}(\mathcal{O}_K)`) of
  {forward}`Ideal.mixedLatticeBasis`.
-/

public section

open MeasureTheory Module NumberField NumberField.mixedEmbedding Set
open scoped nonZeroDivisors

namespace NumberField.mixedEmbedding

variable {K : Type*} [Field K] [NumberField K]

omit [NumberField K] in
/-- The ideal lattice of {lean}`I` is the image of {lean}`I` under the mixed embedding, as an
additive subgroup. -/
theorem idealLattice_toAddSubgroup (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    (idealLattice K I).toAddSubgroup =
      (I : Submodule (𝓞 K) K).toAddSubgroup.map (mixedEmbedding K).toAddMonoidHom := by
  ext x
  simp [eq_comm]

/-- *The index of one ideal lattice in another is the ratio of the norms.* For invertible fractional
ideals $`J \le I` of a number field, the lattice of {lean}`J` has index
$`\operatorname{absNorm}(J) / \operatorname{absNorm}(I)` in the lattice of {lean}`I`. -/
theorem relIndex_idealLattice {I J : (FractionalIdeal (𝓞 K)⁰ K)ˣ}
    (hJI : (J : FractionalIdeal (𝓞 K)⁰ K) ≤ I) :
    ((idealLattice K J).toAddSubgroup.relIndex (idealLattice K I).toAddSubgroup : ℚ) =
      FractionalIdeal.absNorm (J : FractionalIdeal (𝓞 K)⁰ K) /
        FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) := by
  rw [idealLattice_toAddSubgroup, idealLattice_toAddSubgroup,
    AddSubgroup.relIndex_map_map_of_injective _ _ (mixedEmbedding_injective K),
    relIndex_fractionalIdeal_eq_absNorm_div_absNorm hJI]

/-- *The index of the lattice of $`I \cdot \mathfrak{a}`.* For an integral ideal {lean}`𝔞`, the
lattice of $`I \cdot \mathfrak{a}` has index $`N \mathfrak{a}` in the lattice of {lean}`I`. -/
theorem relIndex_idealLattice_mul_mk0 (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (𝔞 : (Ideal (𝓞 K))⁰) :
    (idealLattice K (I * FractionalIdeal.mk0 K 𝔞)).toAddSubgroup.relIndex
      (idealLattice K I).toAddSubgroup = Ideal.absNorm (𝔞 : Ideal (𝓞 K)) := by
  have hI : FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 :=
    FractionalIdeal.absNorm_eq_zero_iff.not.mpr I.ne_zero
  have := relIndex_idealLattice (I := I) (J := I * FractionalIdeal.mk0 K 𝔞)
    (mul_le_of_le_one_right' FractionalIdeal.coeIdeal_le_one)
  rw [Units.val_mul, map_mul, FractionalIdeal.coe_mk0, FractionalIdeal.coeIdeal_absNorm,
    mul_div_cancel_left₀ _ hI] at this
  exact_mod_cast this

open scoped Classical in
/-- *The covolume of the lattice of $`I \cdot \mathfrak{a}`* is $`N \mathfrak{a}` times the covolume
of the lattice of {lean}`I`. -/
theorem covolume_idealLattice_mul_mk0 (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (𝔞 : (Ideal (𝓞 K))⁰) :
    ZLattice.covolume (idealLattice K (I * FractionalIdeal.mk0 K 𝔞)) =
      Ideal.absNorm (𝔞 : Ideal (𝓞 K)) * ZLattice.covolume (idealLattice K I) := by
  rw [covolume_idealLattice, covolume_idealLattice, Units.val_mul, map_mul,
    FractionalIdeal.coe_mk0, FractionalIdeal.coeIdeal_absNorm]
  push_cast
  ring

/-- A nonzero point of an ideal lattice has nonzero norm: it is the image of a nonzero element of
{lean}`K`, whose norm $`|N(a)|` does not vanish. -/
theorem norm_ne_zero_of_mem_idealLattice {I : (FractionalIdeal (𝓞 K)⁰ K)ˣ} {x : mixedSpace K}
    (hx : x ∈ idealLattice K I) (h0 : x ≠ 0) : mixedEmbedding.norm x ≠ 0 := by
  obtain ⟨a, -, rfl⟩ := (mem_idealLattice K I).mp hx
  exact fun h ↦ h0 ((norm_eq_zero_iff' (mem_range_self a)).mp h)

/-- Multiplication by the image of $`a \in K^x` carries the lattice of {lean}`I` onto the lattice of
$`(a) I`. -/
theorem mixedEmbedding_mul_mem_idealLattice_iff (a : Kˣ) (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    {x : mixedSpace K} :
    mixedEmbedding K (a : K) * x ∈ idealLattice K (toPrincipalIdeal (𝓞 K) K a * I) ↔
      x ∈ idealLattice K I := by
  simp only [mem_idealLattice, Units.val_mul, coe_toPrincipalIdeal, SetLike.mem_coe,
    FractionalIdeal.mem_singleton_mul]
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, h⟩
    exact ⟨z, hz, (a.isUnit.map (mixedEmbedding K)).mul_right_injective
      ((map_mul _ _ _).symm.trans h)⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨_, ⟨z, hz, rfl⟩, map_mul _ _ _⟩

/-- A point of {lean}`idealLattice K I` has mixed norm zero if and only if it is zero. -/
@[simp]
theorem norm_coe_idealLattice_eq_zero_iff {I : (FractionalIdeal (𝓞 K)⁰ K)ˣ}
    {x : idealLattice K I} :
    mixedEmbedding.norm (x : mixedSpace K) = 0 ↔ x = 0 := by
  obtain ⟨a, _, ha⟩ := (mem_idealLattice K I).mp x.property
  rw [← ha, norm_eq_zero_iff' ⟨a, rfl⟩, ha, Submodule.coe_eq_zero]

/-- The points of a fractional ideal are in bijection with the points of its lattice in the mixed
space, which is the image of the ideal under the mixed embedding. -/
noncomputable def idealLatticeEquiv (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    (I : Submodule (𝓞 K) K) ≃ idealLattice K I :=
  (LinearEquiv.ofInjective _ ((mixedEmbedding_injective K).comp Subtype.val_injective)).toEquiv

/-- {name}`idealLatticeEquiv` sends a point of the ideal to its mixed embedding. -/
@[simp]
theorem coe_idealLatticeEquiv (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (a : (I : Submodule (𝓞 K) K)) :
    (idealLatticeEquiv I a : mixedSpace K) = mixedEmbedding K a :=
  LinearEquiv.ofInjective_apply (h := (mixedEmbedding_injective K).comp Subtype.val_injective) _ a

/-- The points of a fractional ideal {lean}`I` are in bijection with the points of its lattice
{lean}`idealLattice K I`, by the mixed embedding. This is {name}`idealLatticeEquiv` for the
fractional ideal {lean}`I` in place of its underlying submodule. -/
noncomputable def coeIdealLatticeEquiv (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    {x : K // x ∈ (I : FractionalIdeal (𝓞 K)⁰ K)} ≃ idealLattice K I :=
  (Equiv.subtypeEquivRight fun _ ↦ FractionalIdeal.mem_coeToSubmodule.symm).trans
    (idealLatticeEquiv I)

/-- {name}`coeIdealLatticeEquiv` sends a point of the ideal to its mixed embedding. -/
@[simp]
theorem coe_coeIdealLatticeEquiv (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (x : {x : K // x ∈ (I : FractionalIdeal (𝓞 K)⁰ K)}) :
    (coeIdealLatticeEquiv I x : mixedSpace K) = mixedEmbedding K x := by
  simp [coeIdealLatticeEquiv]

open scoped Classical in
/-- On a fractional ideal {lean}`I`, extended by zero to {lean}`K`, the function
$`\xi \mapsto (1 + \|\sigma \xi\|)^{-k}` of the mixed embedding $`\sigma` is summable over {lean}`K`
once {lean}`k` exceeds the rank of the lattice of {lean}`I`. -/
theorem summable_indicator_one_add_norm_pow_inv (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) {k : ℕ}
    (hk : finrank ℤ (idealLattice K I) < k) :
    Summable (((I : FractionalIdeal (𝓞 K)⁰ K) : Set K).indicator
      fun ξ ↦ ((1 + ‖mixedEmbedding K ξ‖) ^ k)⁻¹) := by
  rw [← summable_subtype_iff_indicator]
  refine ((coeIdealLatticeEquiv I).summable_iff.2
    (ZLattice.summable_one_add_norm_pow_inv _ hk)).congr fun x ↦ ?_
  simp [SetLike.coe_sort_coe]

end NumberField.mixedEmbedding

noncomputable section

namespace Ideal

variable {K : Type*} [Field K] [NumberField K] {I : Ideal (𝓞 K)}

/-- The nonzero fractional ideal unit attached to a nonzero ideal {lean}`I` of {lean}`𝓞 K`. -/
private abbrev toFractionalIdealUnit (hI : I ≠ ⊥) : (FractionalIdeal (𝓞 K)⁰ K)ˣ :=
  Units.mk0 (I : FractionalIdeal (𝓞 K)⁰ K) (FractionalIdeal.coeIdeal_ne_zero.mpr hI)

open Classical in
/-- Equivalence between {lean}`index K` and the $`\mathbb{Z}`-basis index of {lean}`I`. -/
private def indexEquivChooseBasis (hI : I ≠ ⊥) :
    index K ≃ Free.ChooseBasisIndex ℤ (toFractionalIdealUnit hI) :=
  Fintype.equivOfCardEq <| by
    rw [← finrank_eq_card_chooseBasisIndex, fractionalIdeal_rank, RingOfIntegers.rank,
      ← mixedEmbedding.finrank K, ← finrank_eq_card_basis (stdBasis K)]

open Classical in
/-- The {lean}`ν`-th $`\mathbb{Z}`-basis element of {lean}`I` in {lean}`K`, indexed by
{lean}`index K`. -/
def mixedBasisElem (hI : I ≠ ⊥) (ν : index K) : K :=
  basisOfFractionalIdeal K (toFractionalIdealUnit hI) (indexEquivChooseBasis hI ν)

open Classical in
/-- An $`\mathbb{R}`-basis of {lean}`mixedSpace K` indexed by {lean}`index K` whose
$`\mathbb{Z}`-span is the mixed-space lattice of the nonzero ideal {lean}`I`. -/
def mixedLatticeBasis (hI : I ≠ ⊥) : Basis (index K) ℝ (mixedSpace K) :=
  (fractionalIdealLatticeBasis K (toFractionalIdealUnit hI)).reindex
    (indexEquivChooseBasis hI).symm

/-- {name}`Ideal.mixedLatticeBasis` embeds {name}`Ideal.mixedBasisElem` via
{lean}`mixedEmbedding K`. -/
@[simp]
theorem mixedLatticeBasis_apply (hI : I ≠ ⊥) (ν : index K) :
    I.mixedLatticeBasis hI ν = mixedEmbedding K (I.mixedBasisElem hI ν) := by
  classical
  rw [mixedLatticeBasis, Basis.reindex_apply, Equiv.symm_symm,
    fractionalIdealLatticeBasis_apply, mixedBasisElem]

/-- A scalar $`x : K` lies in {lean}`I` if and only if its mixed embedding lies in the
$`\mathbb{Z}`-span of {lean}`I.mixedLatticeBasis hI`. -/
theorem mem_coeSubmodule_iff_mem_span_mixedLatticeBasis (hI : I ≠ ⊥) (x : K) :
    x ∈ IsLocalization.coeSubmodule K I ↔
      mixedEmbedding K x ∈ Submodule.span ℤ (range (I.mixedLatticeBasis hI)) := by
  classical
  rw [mixedLatticeBasis, Basis.coe_reindex, range_comp, Equiv.range_eq_univ, image_univ,
    span_idealLatticeBasis, mem_idealLattice]
  refine ⟨fun hx ↦ ⟨x, ?_, rfl⟩, fun ⟨y, hy, hyx⟩ ↦ ?_⟩
  · simpa [toFractionalIdealUnit] using hx
  · obtain rfl := mixedEmbedding_injective K hyx
    simpa [toFractionalIdealUnit] using hy

/-- The family {lean}`I.mixedBasisElem hI` is linearly independent over $`\mathbb{Z}`. -/
theorem linearIndependent_mixedBasisElem (hI : I ≠ ⊥) :
    LinearIndependent ℤ (I.mixedBasisElem hI) :=
  ((basisOfFractionalIdeal K (toFractionalIdealUnit hI)).linearIndependent.restrict_scalars' ℤ).comp
    _ (indexEquivChooseBasis hI).injective

open Classical in
private theorem mixedBasisElem_eq_comp (hI : I ≠ ⊥) :
    I.mixedBasisElem hI =
      basisOfFractionalIdeal K (toFractionalIdealUnit hI) ∘ indexEquivChooseBasis hI :=
  funext fun _ ↦ rfl

/-- The $`\mathbb{Z}`-span of {lean}`I.mixedBasisElem hI` in {lean}`K` is
{lean}`IsLocalization.coeSubmodule K I`. -/
@[simp]
theorem span_int_mixedBasisElem (hI : I ≠ ⊥) :
    Submodule.span ℤ (range (I.mixedBasisElem hI)) =
      (IsLocalization.coeSubmodule K I).restrictScalars ℤ := by
  classical
  ext x
  rw [I.mixedBasisElem_eq_comp hI, Submodule.restrictScalars_mem, range_comp, Equiv.range_eq_univ,
    image_univ, mem_span_basisOfFractionalIdeal]
  simp [toFractionalIdealUnit]

/-- Every element {lean}`I.mixedBasisElem hI ν` belongs to {lean}`IsLocalization.coeSubmodule K I`.
-/
theorem mixedBasisElem_mem (hI : I ≠ ⊥) (ν : index K) :
    I.mixedBasisElem hI ν ∈ IsLocalization.coeSubmodule K I := by
  rw [← Submodule.restrictScalars_mem ℤ, ← I.span_int_mixedBasisElem hI]
  exact Submodule.subset_span (mem_range_self ν)

open Classical in
/-- The $`\mathbb{Z}`-fundamental domain of {lean}`I.mixedLatticeBasis hI` is a fundamental domain
for the mixed-space lattice of {lean}`I`. -/
theorem isAddFundamentalDomain_mixedLatticeBasis (hI : I ≠ ⊥) :
    IsAddFundamentalDomain
      (idealLattice K
        (Units.mk0 (I : FractionalIdeal (𝓞 K)⁰ K) (FractionalIdeal.coeIdeal_ne_zero.mpr hI)))
      (ZSpan.fundamentalDomain (I.mixedLatticeBasis hI)) := by
  rw [mixedLatticeBasis, ZSpan.fundamentalDomain_reindex]
  exact fundamentalDomain_idealLattice K (toFractionalIdealUnit hI)

open Classical in
/-- The change-of-basis determinant from {lean}`stdBasis K` to {lean}`I.mixedLatticeBasis hI` has
absolute value $`N(I)` times {lean}`ZLattice.covolume (mixedEmbedding.integerLattice K)`. -/
theorem abs_det_stdBasis_mixedLatticeBasis (hI : I ≠ ⊥) :
    |(stdBasis K).det (I.mixedLatticeBasis hI)| =
      (I.absNorm : ℝ) * ZLattice.covolume (mixedEmbedding.integerLattice K) := by
  have hcov : ZLattice.covolume (idealLattice K (toFractionalIdealUnit hI)) =
      |(stdBasis K).det (I.mixedLatticeBasis hI)| := by
    rw [ZLattice.covolume_eq_measure_fundamentalDomain _ volume
        (I.isAddFundamentalDomain_mixedLatticeBasis hI), measureReal_def,
      ZSpan.measure_fundamentalDomain (I.mixedLatticeBasis hI) volume (stdBasis K),
      volume_fundamentalDomain_stdBasis, mul_one, ENNReal.toReal_ofReal (abs_nonneg _)]
  rw [← hcov, covolume_idealLattice, covolume_integerLattice]
  simp [toFractionalIdealUnit, FractionalIdeal.coeIdeal_absNorm, mul_assoc]

end Ideal

end
