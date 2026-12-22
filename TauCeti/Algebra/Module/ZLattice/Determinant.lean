/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Int.ModEq
public import Mathlib.GroupTheory.Rank
public import TauCeti.Algebra.Module.ZLattice.Covolume
public import TauCeti.Algebra.Module.ZLattice.Integral
public import TauCeti.Algebra.Module.ZLattice.Quotient
import TauCeti.GroupTheory.Rank
import TauCeti.LinearAlgebra.Matrix.Determinant.Skew
import scripts.DocRoles

set_option doc.verso true

/-!
# The determinant and the discriminant group of a lattice

Let $`L` be a full $`\mathbb{Z}`-lattice in a finite-dimensional real inner product space $`E`, with
the volume measure of the inner product. This file defines the determinant and the discriminant
group of $`L`, using that the covolume of the dual lattice $`L^\vee` ({name}`ZLattice.dual` $`L`) is
the inverse of the covolume of $`L` ({name}`ZLattice.covolume_dual`).

The _determinant_ of $`L` is {forward}`ZLattice.det` $`L = \operatorname{covolume}(L)^2`, the Gram
determinant of any $`\mathbb{Z}`-basis of $`L` ({forward}`ZLattice.det_eq_det_gram`). The
_discriminant group_ is the quotient {forward}`ZLattice.DiscriminantGroup`
$`L = L^\vee / (L \cap L^\vee)`; it is defined for every lattice, and for an integral lattice, where
$`L \le L^\vee`, it is the quotient $`L^\vee / L`. By the second isomorphism theorem, the inclusion
$`L^\vee \hookrightarrow L \sqcup L^\vee` identifies {forward}`ZLattice.DiscriminantGroup` $`L` with
$`(L \sqcup L^\vee) / L` ({forward}`ZLattice.discriminantGroupEquivQuotientSup`), so whenever
{forward}`ZLattice.DiscriminantGroup` $`L` is finite the sum lattice $`L \sqcup L^\vee` is discrete
if and only if $`L` is ({forward}`ZLattice.discreteTopology_sup_dual_iff`) and the dual lattice
$`L^\vee` is discrete ({forward}`ZLattice.instDiscreteTopologyDualOfFinite`). For an integral
lattice the discriminant group is finite of order $`\det L = [L^\vee : L]`
({forward}`ZLattice.IsIntegral.det_eq_card_discriminantGroup`); in particular $`\det L` is then a
positive integer. Without integrality the discriminant group may be infinite — for
$`c \mathbb{Z} \subseteq \mathbb{R}` with $`c^2` irrational (such as $`L = 2^{1/4} \mathbb{Z}`), the
dual $`c^{-1} \mathbb{Z}` meets $`c \mathbb{Z}` only at $`0`, so the discriminant group and every
quotient $`L^\vee / (L^\vee \cap a L^\vee \cap L)` are infinite
({forward}`ZLattice.infinite_discriminantGroup_span_singleton_of_irrational_sq`,
{forward}`ZLattice.infinite_quotient_smul_dual_inf_of_irrational_sq`) — or trivial without
unimodularity, as happens precisely when $`L^\vee < L` ({forward}`ZLattice.dual_lt_iff`), for
instance for $`L = \tfrac{1}{2} \mathbb{Z}` with dual $`2 \mathbb{Z}`
({name}`ZLattice.dual_span_singleton_lt_self_iff`). For an integral full lattice of rank $`n` and a
natural number $`c \ne 0`, the quotient $`L^\vee / cL` of the dual by the scaled lattice
$`cL = (c : \mathbb{R}) \cdot L` is finite with $`c^n \lvert L^\vee / L \rvert` elements.

For an integral lattice, unimodularity $`L = L^\vee` is equivalent to each of
$`\operatorname{covolume}(L) = 1`, $`\det L = 1` and the triviality of the discriminant group. A
unimodular lattice is automatically discrete and full, and has covolume one with no further
assumption ({forward}`ZLattice.IsUnimodular.covolume_eq_one`). Without integrality, a lattice can
have trivial discriminant group without being unimodular: for
$`\tfrac{1}{2} \mathbb{Z} \subseteq \mathbb{R}`, $`L^\vee = 2 \mathbb{Z} < L`, so the discriminant
group is trivial of order $`1` ({forward}`ZLattice.instUniqueDiscriminantGroupSpanOneHalf`,
{forward}`ZLattice.card_discriminantGroup_span_one_half`).

For an even lattice of even rank $`2k`, the signed determinant $`(-1)^k \det L` is congruent to $`0`
or $`1` modulo $`4`, because the Gram matrix of a $`\mathbb{Z}`-basis is a symmetric integer matrix
with even diagonal ({name}`Matrix.IsSymm.neg_one_pow_mul_det_modEq_zero_or_one`).

## Main definitions

* {forward}`ZLattice.det` $`L`: the determinant $`\operatorname{covolume}(L)^2` of a lattice.
* {forward}`ZLattice.DiscriminantGroup` $`L`: the discriminant group $`L^\vee / (L \cap L^\vee)`.
* {forward}`ZLattice.discriminantGroupEquivQuotientSup` $`L`: the $`\mathbb{Z}`-linear equivalence
  $`\operatorname{DiscriminantGroup}(L) \simeq_{\mathbb{Z}} (L \sqcup L^\vee) / L`, with $`L` viewed
  in $`L \sqcup L^\vee` via {name}`Submodule.submoduleOf`.
* {forward}`ZLattice.discriminantGroupComapEquiv` $`L` $`e`: the $`\mathbb{Z}`-linear equivalence of
  discriminant groups induced by a linear isometry equivalence $`e`.

## Main statements

* {forward}`ZLattice.det_eq_det_gram`: $`\det L` is the Gram determinant of any $`\mathbb{Z}`-basis
  of $`L`.
* {forward}`ZLattice.det_dual`: $`\det L^\vee = (\det L)^{-1}`.
* {forward}`ZLattice.dual_lt_iff`: $`L^\vee < L` if and only if
  {forward}`ZLattice.DiscriminantGroup` $`L` is a subsingleton and $`L` is not integral.
* {forward}`ZLattice.discreteTopology_sup_dual_iff`: when {forward}`ZLattice.DiscriminantGroup` $`L`
  is finite, $`L \sqcup L^\vee` is discrete if and only if $`L` is.
* {forward}`ZLattice.instDiscreteTopologyDualOfFinite`: when {forward}`ZLattice.DiscriminantGroup`
  $`L` is finite, $`L^\vee` is discrete.
* {forward}`ZLattice.card_discriminantGroup_comap`: the order of the discriminant group is invariant
  under linear isometry equivalences.
* {forward}`ZLattice.IsIntegral.det_eq_card_discriminantGroup`: for integral $`L`,
  $`\det L = \lvert L^\vee / L \rvert`.
* {forward}`ZLattice.IsIntegral.finite_discriminantGroup`: for integral $`L`, $`L^\vee / L` is
  finite.
* {forward}`ZLattice.IsIntegral.one_le_det`: for integral $`L`, $`1 \le \det L`.
* {forward}`ZLattice.IsIntegral.one_le_covolume`: a full integral lattice has covolume at least one.
* {forward}`ZLattice.IsIntegral.det_toMatrix_integralForm`: for integral $`L`, the integer Gram
  matrix of any $`\mathbb{Z}`-basis has determinant $`\lvert L^\vee / L \rvert`.
* {forward}`ZLattice.IsIntegral.card_quotient_smul_submoduleOf_dual`,
  {forward}`ZLattice.IsIntegral.finite_quotient_smul_submoduleOf_dual`: for an integral full lattice
  $`L` of rank $`n` and $`c \ne 0`, the quotient $`L^\vee / cL` is finite with
  $`c^n \lvert L^\vee / L \rvert` elements.
* {forward}`ZLattice.infinite_quotient_smul_dual_inf_of_irrational_sq`,
  {forward}`ZLattice.infinite_discriminantGroup_span_singleton_of_irrational_sq`: when $`c^2` is
  irrational, the discriminant group of $`c \mathbb{Z} \subseteq \mathbb{R}` and every quotient
  $`L^\vee / (L^\vee \cap a L^\vee \cap L)` are infinite.
* {forward}`ZLattice.subsingleton_discriminantGroup_span_singleton_iff`: criterion on
  $`c : \mathbb{R}` for $`c \mathbb{Z} \subseteq \mathbb{R}` to have trivial discriminant group.
* {forward}`ZLattice.rank_discriminantGroup_le`: the discriminant group of a full lattice of rank
  $`n` is generated by $`n` elements.
* {forward}`ZLattice.IsUnimodular.subsingleton_discriminantGroup`,
  {forward}`ZLattice.IsUnimodular.card_discriminantGroup_eq_one`: a unimodular lattice has trivial
  discriminant group of order $`1`.
* {forward}`ZLattice.instUniqueDiscriminantGroupSpanOneHalf`,
  {forward}`ZLattice.card_discriminantGroup_span_one_half`: the non-integral lattice
  $`\tfrac{1}{2} \mathbb{Z} \subseteq \mathbb{R}` has trivial discriminant group of order $`1`.
* {forward}`ZLattice.IsIntegral.isUnimodular_iff_covolume_eq_one`,
  {forward}`ZLattice.IsIntegral.isUnimodular_iff_det_eq_one`,
  {forward}`ZLattice.IsIntegral.isUnimodular_iff_subsingleton_discriminantGroup`: the forms of
  unimodularity for an integral lattice.
* {forward}`ZLattice.IsEven.neg_one_pow_mul_card_discriminantGroup_modEq_zero_or_one`: for an even
  lattice of rank $`2k`, $`(-1)^k \det L \equiv 0` or $`1` modulo $`4`.

## References

* W. Ebeling, _Lattices and Codes_, 3rd ed., Springer, 2013, Chapter 1.
-/

public section

open Module Submodule MeasureTheory

namespace ZLattice

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-! ### The discriminant group -/

section DiscriminantGroup

/-- The discriminant group $`L^\vee / (L \cap L^\vee)` of a lattice {lean}`L`, as the quotient of
the dual lattice by the vectors of {lean}`L` in it. For an integral lattice, where {lean}`L ≤ L^∨`,
this is $`L^\vee / L`, a finite group of order $`\det L`
({forward}`IsIntegral.det_eq_card_discriminantGroup`).
-/
abbrev DiscriminantGroup (L : Submodule ℤ E) : Type _ :=
  dual L ⧸ L.submoduleOf (dual L)

variable {L : Submodule ℤ E}

/-- A vector of the dual lattice represents the zero class of the discriminant group exactly when
it lies in {lean}`L`. -/
theorem discriminantGroup_mk_eq_zero_iff (x : dual L) :
    (Submodule.Quotient.mk x : DiscriminantGroup L) = 0 ↔ (x : E) ∈ L := by
  rw [Submodule.Quotient.mk_eq_zero, submoduleOf, Submodule.mem_comap, subtype_apply]

/-- Two vectors of the dual lattice represent the same class of the discriminant group exactly
when their difference lies in {lean}`L`. -/
@[simp]
theorem discriminantGroup_mk_eq_mk_iff (x y : dual L) :
    (Submodule.Quotient.mk x : DiscriminantGroup L) = Submodule.Quotient.mk y ↔
      (x : E) - y ∈ L := by
  rw [Submodule.Quotient.eq, submoduleOf, Submodule.mem_comap, subtype_apply,
    AddSubgroupClass.coe_sub]

/-- The order of the discriminant group is the index of $`L \cap L^\vee` in {lean}`L^∨`. -/
theorem card_discriminantGroup :
    Nat.card (DiscriminantGroup L) = L.toAddSubgroup.relIndex (dual L).toAddSubgroup :=
  -- A quotient by a submodule is by definition the quotient by its underlying additive subgroup,
  -- and `relIndex` is the order of that quotient.
  (rfl)

/-- The discriminant group is trivial exactly when the dual lattice is contained in {lean}`L`. -/
theorem subsingleton_discriminantGroup_iff : Subsingleton (DiscriminantGroup L) ↔ dual L ≤ L := by
  rw [Submodule.Quotient.subsingleton_iff, submoduleOf_eq_top]

/-- The dual lattice is strictly contained in {lean}`L` if and only if the discriminant group of
{lean}`L` is trivial and {lean}`L` is not integral. -/
theorem dual_lt_iff : dual L < L ↔ Subsingleton (DiscriminantGroup L) ∧ ¬ IsIntegral L := by
  rw [lt_iff_le_not_ge, subsingleton_discriminantGroup_iff, isIntegral_iff_le_dual]

/-- The inclusion $`L^\vee \hookrightarrow L \sqcup L^\vee` identifies the discriminant group
$`L^\vee / (L \cap L^\vee)` with the quotient $`(L \sqcup L^\vee) / L` of the sum lattice by
{lean}`L`. -/
noncomputable def discriminantGroupEquivQuotientSup (L : Submodule ℤ E) :
    DiscriminantGroup L ≃ₗ[ℤ] ↥(L ⊔ dual L) ⧸ L.submoduleOf (L ⊔ dual L) :=
  (Submodule.quotEquivOfEq _ _ (by simp [submoduleOf])).trans <|
    (LinearMap.quotientInfEquivSupQuotient (dual L) L).trans <|
      Submodule.Quotient.equiv _ _ (LinearEquiv.ofEq _ _ (sup_comm (dual L) L)) <| by
        ext y
        simp only [Submodule.mem_map, submoduleOf, Submodule.mem_comap, subtype_apply]
        exact ⟨fun ⟨_, hx, hxy⟩ ↦ hxy ▸ hx, fun hy ↦ ⟨⟨y, (sup_comm (dual L) L).ge y.property⟩, hy,
            rfl⟩⟩

/-- {lean}`discriminantGroupEquivQuotientSup L` sends the class of $`x \in L^\vee` to the class of
{lean}`x` in $`(L \sqcup L^\vee) / L`. -/
@[simp]
theorem discriminantGroupEquivQuotientSup_mk (L : Submodule ℤ E) (x : dual L) :
    discriminantGroupEquivQuotientSup L (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk ⟨x, mem_sup_right x.property⟩ :=
  (rfl)

/-- The index of {lean}`L` in {lean}`L ⊔ L^∨` equals the order of the discriminant group. -/
@[simp]
theorem card_quotient_sup_dual :
    Nat.card (↥(L ⊔ dual L) ⧸ L.submoduleOf (L ⊔ dual L)) = Nat.card (DiscriminantGroup L) :=
  Nat.card_congr (discriminantGroupEquivQuotientSup L).symm.toEquiv

/-- The quotient $`(L \sqcup L^\vee) / L` is finite if and only if the discriminant group of
{lean}`L` is finite. -/
theorem finite_quotient_sup_dual_iff :
    Finite (↥(L ⊔ dual L) ⧸ L.submoduleOf (L ⊔ dual L)) ↔ Finite (DiscriminantGroup L) :=
  (discriminantGroupEquivQuotientSup L).toEquiv.finite_iff.symm

/-- When the discriminant group of {lean}`L` is finite, {lean}`L` has finite index in
{lean}`L ⊔ L^∨`, so {lean}`L ⊔ L^∨` is discrete if and only if {lean}`L` is discrete. -/
theorem discreteTopology_sup_dual_iff [Finite (DiscriminantGroup L)] :
    DiscreteTopology ↥(L ⊔ dual L) ↔ DiscreteTopology L := by
  have hrel : L.toAddSubgroup.relIndex (L ⊔ dual L).toAddSubgroup ≠ 0 := by
    -- By definition, `relIndex` is the cardinality of the quotient by `submoduleOf`, as in
    -- `card_discriminantGroup`.
    change Nat.card (↥(L ⊔ dual L) ⧸ L.submoduleOf (L ⊔ dual L)) ≠ 0
    rw [card_quotient_sup_dual]
    exact Nat.card_pos.ne'
  have : AddSubgroup.IsFiniteRelIndex L.toAddSubgroup (L ⊔ dual L).toAddSubgroup := ⟨hrel⟩
  exact (AddSubgroup.discreteTopology_iff_of_isFiniteRelIndex
    (toAddSubgroup_mono (le_sup_left : L ≤ L ⊔ dual L))).symm

/-- When the discriminant group of {lean}`L` is finite, {lean}`L ⊓ L^∨` is an integral lattice of
finite index in {lean}`L^∨`, so {lean}`L^∨` is discrete. -/
instance instDiscreteTopologyDualOfFinite [Finite (DiscriminantGroup L)] :
    DiscreteTopology (dual L) := by
  have hd_inf : DiscreteTopology ↥(L ⊓ dual L) :=
    (isIntegral_iff_le_dual.mpr (inf_le_right.trans (dual_anti inf_le_left))).discreteTopology
  have : (L ⊓ dual L).toAddSubgroup.IsFiniteRelIndex (dual L).toAddSubgroup :=
    ⟨by
      -- `(L ⊓ dual L).toAddSubgroup` and `L.toAddSubgroup ⊓ (dual L).toAddSubgroup` have the same
      -- carrier.
      change (L.toAddSubgroup ⊓ (dual L).toAddSubgroup).relIndex (dual L).toAddSubgroup ≠ 0
      rw [AddSubgroup.inf_relIndex_right, ← card_discriminantGroup]
      exact Nat.card_pos.ne'⟩
  exact (AddSubgroup.discreteTopology_iff_of_isFiniteRelIndex
    (toAddSubgroup_mono (inf_le_right : L ⊓ dual L ≤ dual L))).mp hd_inf

/-- When {lean}`L` is discrete and its discriminant group is finite, the sum lattice {lean}`L ⊔ L^∨`
is discrete. -/
instance instDiscreteTopologySupDual [DiscreteTopology L] [Finite (DiscriminantGroup L)] :
    DiscreteTopology ↥(L ⊔ dual L) :=
  discreteTopology_sup_dual_iff.mpr ‹_›

/-- When {lean}`L` is a full lattice with finite discriminant group, the sum lattice {lean}`L ⊔ L^∨`
is a full lattice. -/
instance instIsZLatticeSupDual [DiscreteTopology L] [IsZLattice ℝ L]
    [Finite (DiscriminantGroup L)] : IsZLattice ℝ (L ⊔ dual L) :=
  IsZLattice.of_le le_sup_left

/-- An integral lattice is unimodular exactly when its discriminant group is trivial. -/
theorem IsIntegral.isUnimodular_iff_subsingleton_discriminantGroup (h : IsIntegral L) :
    IsUnimodular L ↔ Subsingleton (DiscriminantGroup L) := by
  rw [h.isUnimodular_iff, subsingleton_discriminantGroup_iff]

/-- A unimodular lattice has trivial discriminant group. -/
theorem IsUnimodular.subsingleton_discriminantGroup (h : IsUnimodular L) :
    Subsingleton (DiscriminantGroup L) :=
  subsingleton_discriminantGroup_iff.mpr h.dual_eq.le

/-- The discriminant group of a unimodular lattice has order $`1`. -/
theorem IsUnimodular.card_discriminantGroup_eq_one (h : IsUnimodular L) :
    Nat.card (DiscriminantGroup L) = 1 :=
  have := h.subsingleton_discriminantGroup
  Nat.card_unique

/-- The discriminant group
$`(\tfrac{1}{2} \mathbb{Z})^\vee / ((\tfrac{1}{2} \mathbb{Z}) \cap (\tfrac{1}{2} \mathbb{Z})^\vee)`
of $`\tfrac{1}{2} \mathbb{Z} \subseteq \mathbb{R}` has a single element, the zero class. -/
noncomputable instance instUniqueDiscriminantGroupSpanOneHalf :
    Unique (DiscriminantGroup (span ℤ {1 / 2} : Submodule ℤ ℝ)) :=
  have : Subsingleton (DiscriminantGroup (span ℤ {1 / 2} : Submodule ℤ ℝ)) :=
    subsingleton_discriminantGroup_iff.mpr dual_span_one_half_lt.le
  uniqueOfSubsingleton 0

/-- The discriminant group of $`\tfrac{1}{2} \mathbb{Z} \subseteq \mathbb{R}` has cardinality $`1`.
-/
theorem card_discriminantGroup_span_one_half :
    Nat.card (DiscriminantGroup (span ℤ {1 / 2} : Submodule ℤ ℝ)) = 1 :=
  Nat.card_unique

/-- A linear isometry equivalence {lean}`e : F ≃ₗᵢ[ℝ] E` identifies the discriminant group of the
pullback of {lean}`L` with the discriminant group of {lean}`L`. -/
noncomputable def discriminantGroupComapEquiv (L : Submodule ℤ E) (e : F ≃ₗᵢ[ℝ] E) :
    DiscriminantGroup (ZLattice.comap ℝ L e.toLinearEquiv.toLinearMap) ≃ₗ[ℤ] DiscriminantGroup L :=
  Submodule.Quotient.equiv _ _ (dualComapEquiv L e) <| by
    ext y
    simp only [Submodule.mem_map, submoduleOf, Submodule.mem_comap, subtype_apply]
    refine ⟨?_, fun hy ↦ ⟨(dualComapEquiv L e).symm y, by simpa using hy,
      (dualComapEquiv L e).apply_symm_apply y⟩⟩
    rintro ⟨x, hx, rfl⟩
    simpa using hx

/-- {lean}`discriminantGroupComapEquiv L e` acts on quotient classes via {lean}`dualComapEquiv L e`.
-/
@[simp]
theorem discriminantGroupComapEquiv_mk (L : Submodule ℤ E) (e : F ≃ₗᵢ[ℝ] E)
    (x : dual (ZLattice.comap ℝ L e.toLinearEquiv.toLinearMap)) :
    discriminantGroupComapEquiv L e (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (dualComapEquiv L e x) :=
  (rfl)

/-- The order of the discriminant group is invariant under linear isometry equivalences. -/
@[simp]
theorem card_discriminantGroup_comap (L : Submodule ℤ E) (e : F ≃ₗᵢ[ℝ] E) :
    Nat.card (DiscriminantGroup (ZLattice.comap ℝ L e.toLinearEquiv.toLinearMap)) =
      Nat.card (DiscriminantGroup L) :=
  Nat.card_congr (discriminantGroupComapEquiv L e).toEquiv

open scoped Pointwise in
/-- If a lattice in a finite-dimensional space does not span, its discriminant group is infinite:
the orthogonal complement of its span injects into it. This is the case $`c = 1` of
{name}`ZLattice.span_eq_top_of_finite_quotient_smul_submoduleOf_dual`. -/
theorem infinite_discriminantGroup_of_span_ne_top [FiniteDimensional ℝ E]
    (h : span ℝ (L : Set E) ≠ ⊤) : Infinite (DiscriminantGroup L) := by
  by_contra hfin
  have : Finite (dual L ⧸ ((1 : ℝ) • L).submoduleOf (dual L)) := by
    rw [one_smul]
    exact not_infinite_iff_finite.mp hfin
  exact h (span_eq_top_of_finite_quotient_smul_submoduleOf_dual 1)

/-- In a nontrivial space, the zero lattice {lean}`(⊥ : Submodule ℤ E)` has an infinite discriminant
group: its dual is the whole space. -/
instance infinite_discriminantGroup_bot [Nontrivial E] :
    Infinite (DiscriminantGroup (⊥ : Submodule ℤ E)) := by
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  refine Infinite.of_injective
    (fun n : ℤ ↦ (Submodule.Quotient.mk ⟨n • x, by simp⟩ :
      DiscriminantGroup (⊥ : Submodule ℤ E)))
    fun m n hmn ↦ ?_
  have h := (discriminantGroup_mk_eq_mk_iff _ _).1 hmn
  rw [mem_bot, ← sub_smul, ← Int.cast_smul_eq_zsmul ℝ] at h
  exact sub_eq_zero.1 (Int.cast_eq_zero.1 ((smul_eq_zero.1 h).resolve_right hx))

section FiniteDimensional

variable [FiniteDimensional ℝ E] [DiscreteTopology L] [IsZLattice ℝ L]

/-- The discriminant group of a full lattice is finitely generated, as a quotient of the dual
lattice. -/
instance : AddGroup.FG (DiscriminantGroup L) :=
  Module.Finite.iff_addGroup_fg.mp inferInstance

/-- The discriminant group of a full lattice of rank $`n` is generated by $`n` elements: the classes
of a $`\mathbb{Z}`-basis of the dual lattice. -/
theorem rank_discriminantGroup_le : AddGroup.rank (DiscriminantGroup L) ≤ finrank ℝ E := by
  have : AddGroup.FG (dual L) := Module.Finite.iff_addGroup_fg.mp inferInstance
  calc AddGroup.rank (DiscriminantGroup L)
      ≤ AddGroup.rank (dual L) := AddGroup.rank_le_of_surjective
        (Submodule.mkQ (L.submoduleOf (dual L))).toAddMonoidHom (Submodule.mkQ_surjective _)
    _ ≤ finrank ℤ (dual L) := (AddGroup.rank_eq_finrank (dual L)).le
    _ = finrank ℝ E := ZLattice.rank ℝ (dual L)

end FiniteDimensional

end DiscriminantGroup

/-! ### The determinant -/

section Determinant

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The determinant of a lattice {lean}`L`: the square of its covolume. For a full lattice it is the
Gram determinant of any $`\mathbb{Z}`-basis of {lean}`L` ({forward}`det_eq_det_gram`), and for an
integral lattice it is the order of the discriminant group
({forward}`IsIntegral.det_eq_card_discriminantGroup`). -/
noncomputable def det (L : Submodule ℤ E) : ℝ :=
  covolume L ^ 2

/-- The determinant of a lattice is the square of its covolume. -/
theorem det_def (L : Submodule ℤ E) : det L = covolume L ^ 2 :=
  (rfl)

variable (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]

/-- The determinant of a full lattice is positive. -/
theorem det_pos : 0 < det L :=
  pow_pos (covolume_pos L volume) 2

omit [DiscreteTopology L] [IsZLattice ℝ L] in
/-- The inverse covolume is the inverse square root of the determinant. This is the
normalization in the finite Fourier sum of lattice theta series. -/
theorem inv_covolume_eq_inv_sqrt_det :
    (covolume L volume)⁻¹ = (Real.sqrt (det L))⁻¹ := by
  rw [det_def, Real.sqrt_sq (by unfold ZLattice.covolume; exact ENNReal.toReal_nonneg)]

/-- The determinant of a full lattice is the determinant of the Gram matrix of any of its
$`\mathbb{Z}`-bases. -/
theorem det_eq_det_gram {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℤ L) :
    det L = (Matrix.gram ℝ fun i ↦ (b i : E)).det :=
  covolume_sq_eq_det_gram L b

/-- The determinant of the dual of a full lattice is the inverse of its determinant. -/
@[simp]
theorem det_dual : det (dual L) = (det L)⁻¹ := by
  rw [det_def, det_def, covolume_dual, inv_pow]

variable [MeasurableSpace F] [FiniteDimensional ℝ F] [BorelSpace F] in
/-- The determinant is invariant under linear isometry equivalences. -/
@[simp]
theorem det_comap (e : F ≃ₗᵢ[ℝ] E) :
    det (ZLattice.comap ℝ L e.toLinearEquiv.toLinearMap) = det L := by
  rw [det_def, det_def,
    ← covolume_comap L volume volume (e := e.toContinuousLinearEquiv) e.measurePreserving]
  -- Both sides pull `L` back along the linear map underlying `e`, reached through
  -- `toLinearEquiv` on the left and `toContinuousLinearEquiv` on the right; the two coercion
  -- paths agree by definition, and Mathlib states no rewrite lemma between them.
  rfl

variable {L}

/-- For an integral lattice {lean}`L`, the determinant is the index of {lean}`L` in its dual. -/
theorem IsIntegral.det_eq_relIndex (h : IsIntegral L) :
    det L = L.toAddSubgroup.relIndex (dual L).toAddSubgroup := by
  rw [← covolume_div_covolume_eq_relIndex' L (dual L) (isIntegral_iff_le_dual.mp h),
    covolume_dual, div_inv_eq_mul, det_def, sq]

/-- For an integral lattice {lean}`L`, the determinant is the order of the discriminant group
$`L^\vee / L`. In particular it is a positive integer. -/
theorem IsIntegral.det_eq_card_discriminantGroup (h : IsIntegral L) :
    det L = Nat.card (DiscriminantGroup L) := by
  rw [h.det_eq_relIndex, card_discriminantGroup]

/-- For an integral lattice the inverse covolume is the inverse square root of the discriminant
group's order. -/
theorem IsIntegral.inv_covolume_eq_inv_sqrt_card_discriminantGroup (h : IsIntegral L) :
    (covolume L volume)⁻¹ = (Real.sqrt (Nat.card (DiscriminantGroup L)))⁻¹ := by
  rw [inv_covolume_eq_inv_sqrt_det, h.det_eq_card_discriminantGroup]

/-- For an integral lattice the covolume is the square root of the discriminant group's order. -/
theorem IsIntegral.covolume_eq_sqrt_card_discriminantGroup (h : IsIntegral L) :
    covolume L volume = Real.sqrt (Nat.card (DiscriminantGroup L)) :=
  inv_injective h.inv_covolume_eq_inv_sqrt_card_discriminantGroup

omit [MeasurableSpace E] [BorelSpace E] in
/-- The discriminant group of an integral lattice is finite. -/
theorem IsIntegral.finite_discriminantGroup (h : IsIntegral L) : Finite (DiscriminantGroup L) := by
  -- The statement involves no measure; the comparison with `det L` uses the Borel volume.
  borelize E
  exact Nat.finite_of_card_ne_zero <| by
    exact_mod_cast h.det_eq_card_discriminantGroup ▸ (det_pos L).ne'

/-- The determinant of an integral lattice is at least one: it is the order of the discriminant
group, a positive integer. -/
theorem IsIntegral.one_le_det (h : IsIntegral L) : 1 ≤ det L := by
  have := h.finite_discriminantGroup
  rw [h.det_eq_card_discriminantGroup]
  exact_mod_cast Nat.card_pos

omit [DiscreteTopology L] [IsZLattice ℝ L] in
/-- A full integral lattice has covolume at least one. -/
theorem IsIntegral.one_le_covolume (h : IsIntegral L) (hspan : span ℝ (L : Set E) = ⊤) :
    1 ≤ covolume L := by
  have := h.discreteTopology
  have : IsZLattice ℝ L := ⟨hspan⟩
  exact (one_le_sq_iff₀ (covolume_pos L volume).le).mp (det_def L ▸ h.one_le_det)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- For an integral full lattice {lean}`L`, the Gram matrix of a $`\mathbb{Z}`-basis {lean}`b` in
the integer-valued inner product {name}`IsIntegral.integralForm` has determinant
$`\lvert L^\vee / L \rvert = \det L`. -/
theorem IsIntegral.det_toMatrix_integralForm (h : IsIntegral L) {ι : Type*} [Fintype ι]
    [DecidableEq ι] (b : Basis ι ℤ L) :
    (LinearMap.BilinForm.toMatrix b h.integralForm).det = Nat.card (DiscriminantGroup L) := by
  -- The statement involves no measure; the comparison with `det L` uses the Borel volume.
  borelize E
  have : Module.Finite ℤ L := Module.Finite.of_basis b
  have := finiteDimensional_of_isZLattice (K := ℝ) L
  refine Int.cast_injective (α := ℝ) ?_
  rw [Int.cast_natCast, ← h.det_eq_card_discriminantGroup, det_eq_det_gram L b, Int.cast_det]
  congr 1
  ext i j
  simp [LinearMap.BilinForm.toMatrix_apply, Matrix.gram_apply]

omit [MeasurableSpace E] [BorelSpace E] [DiscreteTopology L] [IsZLattice ℝ L] in
/-- *The signed determinant of an even lattice is a discriminant.* For an even lattice {lean}`L` in
a real inner product space of even dimension $`2k`, the signed determinant $`(-1)^k \det L` is an
integer congruent to $`0` or $`1` modulo $`4`. Here $`\det L` appears as the order of the
discriminant group, which for a full lattice it equals
({name}`ZLattice.IsIntegral.det_eq_card_discriminantGroup`). If {lean}`L` does not span {lean}`E`,
its discriminant group is infinite ({name}`ZLattice.infinite_discriminantGroup_of_span_ne_top`), so
{name}`Nat.card` is $`0` and the statement is trivial. -/
theorem IsEven.neg_one_pow_mul_card_discriminantGroup_modEq_zero_or_one (h : IsEven L) {k : ℕ}
    (hk : finrank ℝ E = 2 * k) :
    (-1) ^ k * (Nat.card (DiscriminantGroup L) : ℤ) ≡ 0 [ZMOD 4] ∨
      (-1) ^ k * (Nat.card (DiscriminantGroup L) : ℤ) ≡ 1 [ZMOD 4] := by
  classical
  by_cases hfull : span ℝ (L : Set E) = ⊤
  swap
  · have := infinite_discriminantGroup_of_span_ne_top hfull
    simp [Nat.card_eq_zero_of_infinite]
  have := h.isIntegral.discreteTopology
  have : IsZLattice ℝ L := ⟨hfull⟩
  -- The Gram matrix of a `ℤ`-basis of `L` is a symmetric integer matrix with even diagonal, whose
  -- determinant is the order of the discriminant group.
  let b := Free.chooseBasis ℤ L
  have hGeven (i) : Even (LinearMap.BilinForm.toMatrix b h.isIntegral.integralForm i i) := by
    obtain ⟨m, hm⟩ := isEven_iff.1 h _ (b i).property
    refine ⟨m, Int.cast_injective (α := ℝ) ?_⟩
    rw [LinearMap.BilinForm.toMatrix_apply, IsIntegral.integralForm_cast,
      real_inner_self_eq_norm_sq, hm]
    push_cast
    ring
  have hcard : Fintype.card (Free.ChooseBasisIndex ℤ L) = 2 * k := by
    rw [← finrank_eq_card_chooseBasisIndex, ZLattice.rank ℝ L, hk]
  rw [← h.isIntegral.det_toMatrix_integralForm b]
  exact ((LinearMap.BilinForm.isSymm_toMatrix_iff_isSymm b).2
    h.isIntegral.isSymm_integralForm).neg_one_pow_mul_det_modEq_zero_or_one hGeven hcard

/-! ### Unimodular lattices -/

omit [DiscreteTopology L] [IsZLattice ℝ L] in
/-- A unimodular lattice has covolume one. -/
theorem IsUnimodular.covolume_eq_one (h : IsUnimodular L) : covolume L = 1 := by
  have := h.isIntegral.discreteTopology
  have : IsZLattice ℝ L := ⟨h.span_eq_top⟩
  have hdet : det L * det L = 1 := by
    conv_lhs => enter [1]; rw [isUnimodular_iff_eq_dual.mp h, det_dual]
    exact inv_mul_cancel₀ (det_pos L).ne'
  rwa [← sq, pow_eq_one_iff_of_nonneg (det_pos L).le two_ne_zero, det_def,
    pow_eq_one_iff_of_nonneg (covolume_pos L volume).le two_ne_zero] at hdet

omit [DiscreteTopology L] [IsZLattice ℝ L] in
/-- A unimodular lattice has determinant one. -/
theorem IsUnimodular.det_eq_one (h : IsUnimodular L) : det L = 1 := by
  rw [det_def, h.covolume_eq_one, one_pow]

omit [DiscreteTopology L] [IsZLattice ℝ L] in
/-- Every lattice in the zero space has determinant one. -/
@[simp]
theorem det_of_subsingleton [Subsingleton E] : det L = 1 :=
  (isUnimodular_of_subsingleton L).det_eq_one

/-- An integral lattice is unimodular exactly when its determinant is one. -/
theorem IsIntegral.isUnimodular_iff_det_eq_one (h : IsIntegral L) :
    IsUnimodular L ↔ det L = 1 := by
  rw [h.isUnimodular_iff, h.det_eq_relIndex, Nat.cast_eq_one, AddSubgroup.relIndex_eq_one,
    toAddSubgroup_le]

/-- An integral lattice is unimodular exactly when its covolume is one. -/
theorem IsIntegral.isUnimodular_iff_covolume_eq_one (h : IsIntegral L) :
    IsUnimodular L ↔ covolume L = 1 := by
  rw [h.isUnimodular_iff_det_eq_one, det_def,
    pow_eq_one_iff_of_nonneg (covolume_pos L volume).le two_ne_zero]

end Determinant

section DualQuotient

open scoped Pointwise

variable [FiniteDimensional ℝ E] {L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L]

/-- For an integral full lattice {lean}`L` of rank $`n`,
$`\operatorname{card}(L^\vee / cL) = c^n \lvert L^\vee / L \rvert` (with {name}`Nat.card`): the
tower $`cL \le L \le L^\vee` has indices $`c^n` and $`\lvert L^\vee / L \rvert = \det L`. For
$`c \ne 0` the quotient is therefore finite with $`c^n \lvert L^\vee / L \rvert` elements; for
$`c = 0` and positive rank both sides are $`0`, the value {name}`Nat.card` gives an infinite type.
-/
theorem IsIntegral.card_quotient_smul_submoduleOf_dual (h : IsIntegral L) (c : ℕ) :
    Nat.card (dual L ⧸ ((c : ℝ) • L).submoduleOf (dual L)) =
      c ^ finrank ℝ E * Nat.card (DiscriminantGroup L) := by
  have hcL : ((c : ℝ) • L).toAddSubgroup ≤ L.toAddSubgroup :=
    toAddSubgroup_mono (natCast_smul_le L c)
  rw [← card_quotient_smul_submoduleOf L c, card_discriminantGroup]
  -- The quotients by submodules are by definition the quotients by their additive subgroups,
  -- whose orders are the relative indices.
  exact (AddSubgroup.relIndex_mul_relIndex _ _ _ hcL
    (toAddSubgroup_mono (isIntegral_iff_le_dual.mp h))).symm

/-- For an integral full lattice {lean}`L` and $`c \ne 0`, the quotient $`L^\vee / cL` is finite. -/
theorem IsIntegral.finite_quotient_smul_submoduleOf_dual (h : IsIntegral L) (c : ℕ) [NeZero c] :
    Finite (dual L ⧸ ((c : ℝ) • L).submoduleOf (dual L)) := by
  borelize E
  have := h.finite_discriminantGroup
  refine Nat.finite_of_card_ne_zero ?_
  rw [h.card_quotient_smul_submoduleOf_dual]
  exact mul_ne_zero (pow_ne_zero _ (NeZero.ne c)) Nat.card_pos.ne'

/-- When $`c^2` is irrational, every quotient $`L^\vee / (L^\vee \cap a L^\vee \cap L)` of
$`L = c \mathbb{Z} \subseteq \mathbb{R}` is infinite. -/
theorem infinite_quotient_smul_dual_inf_of_irrational_sq {c : ℝ} (hc : Irrational (c ^ 2))
    (a : ℝ) :
    Infinite (dual (span ℤ {c} : Submodule ℤ ℝ) ⧸
      ((a • dual (span ℤ {c})) ⊓ span ℤ {c}).submoduleOf (dual (span ℤ {c}))) := by
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact hc ⟨0, by norm_num⟩
  have hbot : ((a • dual (span ℤ {c} : Submodule ℤ ℝ)) ⊓ span ℤ {c}).submoduleOf
      (dual (span ℤ {c})) = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [submoduleOf, Submodule.mem_comap, subtype_apply, Submodule.mem_inf] at hx
    have hx0 : (x : ℝ) ∈ (span ℤ {c} : Submodule ℤ ℝ) ⊓ dual (span ℤ {c}) := ⟨hx.2, x.property⟩
    rw [inf_dual_span_singleton_eq_bot_of_irrational_sq hc, mem_bot] at hx0
    exact Subtype.ext hx0
  have : Infinite (dual (span ℤ {c} : Submodule ℤ ℝ)) := by
    refine Infinite.of_injective
      (fun n : ℤ ↦ (⟨n • c⁻¹, by
        rw [dual_span_singleton hc0, Submodule.mem_span_singleton]
        exact ⟨n, rfl⟩⟩ : dual (span ℤ {c}))) fun m n hmn ↦ ?_
    have hmn' : (m : ℝ) * c⁻¹ = (n : ℝ) * c⁻¹ := by
      simpa [zsmul_eq_mul] using congrArg Subtype.val hmn
    exact Int.cast_injective (α := ℝ) (mul_right_cancel₀ (inv_ne_zero hc0) hmn')
  exact Infinite.of_injective (quotEquivOfEqBot _ hbot).symm
    (quotEquivOfEqBot _ hbot).symm.injective

/-- When $`c^2` is irrational, the discriminant group of $`c \mathbb{Z} \subseteq \mathbb{R}` is
infinite. -/
theorem infinite_discriminantGroup_span_singleton_of_irrational_sq {c : ℝ}
    (hc : Irrational (c ^ 2)) :
    Infinite (DiscriminantGroup (span ℤ {c} : Submodule ℤ ℝ)) := by
  have heq : (span ℤ {c} : Submodule ℤ ℝ).submoduleOf (dual (span ℤ {c})) =
      (((1 : ℝ) • dual (span ℤ {c})) ⊓ span ℤ {c}).submoduleOf (dual (span ℤ {c})) := by
    ext x
    simp [submoduleOf]
  rw [DiscriminantGroup, heq]
  exact infinite_quotient_smul_dual_inf_of_irrational_sq hc 1

/-- The discriminant group of $`c \mathbb{Z} \subseteq \mathbb{R}` is trivial if and only if
$`(m : \mathbb{R}) \cdot c^2 = 1` for some $`m : \mathbb{Z}` (equivalently, $`c \ne 0` and
$`c^{-2} \in \mathbb{Z}`). -/
theorem subsingleton_discriminantGroup_span_singleton_iff {c : ℝ} :
    Subsingleton (DiscriminantGroup (span ℤ {c} : Submodule ℤ ℝ)) ↔
      ∃ m : ℤ, (m : ℝ) * c ^ 2 = 1 :=
  subsingleton_discriminantGroup_iff.trans dual_span_singleton_le_self_iff

end DualQuotient

end ZLattice
