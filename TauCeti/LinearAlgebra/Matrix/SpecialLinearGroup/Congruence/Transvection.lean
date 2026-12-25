/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Extend
import scripts.DocRoles

set_option doc.verso true

/-!
# Transvections in principal congruence subgroups of $`\operatorname{SL}_\iota`

Let $`A` be a commutative ring, $`I` an ideal of $`A`, and write $`\operatorname{SL}_\iota(A, I)`
for the principal congruence subgroup of level $`I`, the kernel of reduction
$`\operatorname{SL}_\iota(A) \to \operatorname{SL}_\iota(A / I)`. Its off-diagonal entries lie in
$`I` and its diagonal entries are congruent to $`1` modulo $`I`. For $`t \in I` the transvection
$`e_{ij}(t) = 1 + t E_{ij}` lies in $`\operatorname{SL}_\iota(A, I)`; these are the generators of
the relative elementary subgroup $`E_\iota(A, I)` as a normal subgroup of $`E_\iota(A)`.

If there is a third index $`l`, then $`e_{ij}(t)` is the commutator of
$`e_{il}(t) \in \operatorname{SL}_\iota(A, I)` with the elementary matrix $`e_{lj}(1)`. Hence a
homomorphism on $`\operatorname{SL}_\iota(A, I)` that is invariant under conjugation by elementary
matrices kills every such transvection.

## Main definitions

* {forward}`Matrix.SpecialLinearGroup.transvectionKer`: the transvection $`e_{ij}(t)`, $`t \in I`,
  as an element of $`\operatorname{SL}_\iota(A, I)`.

## Main results

* {forward}`Function.Embedding.extendSLKer_transvectionKer`: extension by the identity along
  $`e : \iota \hookrightarrow \kappa` sends $`e_{ij}(t)` to $`e_{e i, e j}(t)`.
* {forward}`TauCeti.map_transvectionKer_eq_one`,
  {forward}`TauCeti.map_eq_one_of_coe_eq_transvection`: a homomorphism on
  $`\operatorname{SL}_\iota(A, I)` invariant under conjugation by elementary matrices kills the
  transvections of $`\operatorname{SL}_\iota(A, I)` that have a third index;
  {forward}`TauCeti.map_transvectionKer_eq_one_of_three_le_card` finds that index when
  $`3 \le \operatorname{card} \iota`.
-/

public section

open Matrix (SpecialLinearGroup)

namespace Matrix.SpecialLinearGroup

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Type*} [CommRing A] {I : Ideal A}

/-- The transvection $`e_{ij}(t) = 1 + t E_{ij}` with $`t \in I`, as an element of
$`\operatorname{SL}_\iota(A, I)`. -/
def transvectionKer {i j : ι} (hij : i ≠ j) {t : A} (ht : t ∈ I) :
    (map (n := ι) (Ideal.Quotient.mk I)).ker :=
  ⟨transvection hij t, mem_ker_map_quotientMk_iff.2 fun a b ↦ by
    rw [transvection_coe, Matrix.add_apply, add_sub_cancel_left, Matrix.single_apply]
    split_ifs
    exacts [ht, I.zero_mem]⟩

/-- The underlying matrix of {name}`Matrix.SpecialLinearGroup.transvectionKer` is the transvection
$`e_{ij}(t)`. -/
@[simp]
theorem coe_transvectionKer {i j : ι} (hij : i ≠ j) {t : A} (ht : t ∈ I) :
    ((transvectionKer hij ht : (map (n := ι) (Ideal.Quotient.mk I)).ker) :
      SpecialLinearGroup ι A) = transvection hij t :=
  (rfl)

end Matrix.SpecialLinearGroup

namespace Function.Embedding

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {A : Type*}
  [CommRing A] {I : Ideal A}

/-- Extension by the identity sends a transvection of $`\operatorname{SL}_\iota(A, I)` to the
transvection at the image indices. -/
@[simp]
theorem extendSLKer_transvectionKer (e : ι ↪ κ) {i j : ι} (hij : i ≠ j) {t : A} (ht : t ∈ I) :
    e.extendSLKer (Ideal.Quotient.mk I) (SpecialLinearGroup.transvectionKer hij ht) =
      SpecialLinearGroup.transvectionKer (e.injective.ne hij) ht :=
  Subtype.ext <| by
    rw [coe_extendSLKer, SpecialLinearGroup.coe_transvectionKer,
      SpecialLinearGroup.coe_transvectionKer, extendSL_transvection]

end Function.Embedding

namespace TauCeti

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Type*} [CommRing A] {I : Ideal A}
  {C : Type*} [Group C]

/-- *Relative transvections are killed.* A homomorphism on $`\operatorname{SL}_\iota(A, I)`
invariant under conjugation by elementary matrices kills the transvection $`e_{ij}(t)`, $`t \in I`,
provided there is a third index {lean}`l`: $`e_{ij}(t)` is the commutator of $`e_{il}(t)` with the
elementary matrix $`e_{lj}(1)`. -/
theorem map_transvectionKer_eq_one
    {κ : (SpecialLinearGroup.map (n := ι) (Ideal.Quotient.mk I)).ker →* C}
    (hκ : ∀ x : SpecialLinearGroup ι A, SpecialLinearGroup.toGL x ∈ elementarySubgroup ι A →
      ∀ g, κ (MulAut.conjNormal x g) = κ g)
    {i j l : ι} (hij : i ≠ j) (hil : i ≠ l) (hlj : l ≠ j) {t : A} (ht : t ∈ I) :
    κ (SpecialLinearGroup.transvectionKer hij ht) = 1 := by
  have hy : SpecialLinearGroup.toGL (SpecialLinearGroup.transvection hlj (1 : A)) ∈
      elementarySubgroup ι A := by
    rw [toGL_transvection_eq_transvectionUnit]
    exact transvectionUnit_mem_elementarySubgroup _ _
  -- `eᵢⱼ(t) = ⁅eᵢₗ(t), eₗⱼ(1)⁆ = eᵢₗ(t) · (eₗⱼ(1) eᵢₗ(t)⁻¹ eₗⱼ(1)⁻¹)`
  have h : SpecialLinearGroup.transvectionKer hij ht = SpecialLinearGroup.transvectionKer hil ht *
      MulAut.conjNormal (SpecialLinearGroup.transvection hlj (1 : A))
        (SpecialLinearGroup.transvectionKer hil ht)⁻¹ := by
    refine Subtype.ext (SpecialLinearGroup.toGL_injective ?_)
    simp only [Subgroup.coe_mul, MulAut.conjNormal_apply, Subgroup.coe_inv, map_mul, map_inv,
      SpecialLinearGroup.coe_transvectionKer, toGL_transvection_eq_transvectionUnit]
    rw [← mul_one t, ← commutatorElement_transvectionUnit hil hlj hij, mul_one,
      commutatorElement_def]
    group
  rw [h, map_mul, hκ _ hy, map_inv, mul_inv_cancel]

/-- *Relative transvections are killed* when {lean}`ι` has at least three elements, so that a third
index is always available for {name}`TauCeti.map_transvectionKer_eq_one`. -/
theorem map_transvectionKer_eq_one_of_three_le_card (hι : 3 ≤ Fintype.card ι)
    {κ : (SpecialLinearGroup.map (n := ι) (Ideal.Quotient.mk I)).ker →* C}
    (hκ : ∀ x : SpecialLinearGroup ι A, SpecialLinearGroup.toGL x ∈ elementarySubgroup ι A →
      ∀ g, κ (MulAut.conjNormal x g) = κ g)
    {i j : ι} (hij : i ≠ j) {t : A} (ht : t ∈ I) :
    κ (SpecialLinearGroup.transvectionKer hij ht) = 1 := by
  obtain ⟨l, -, hl⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := {i, j})
    (t := Finset.univ) (Finset.card_le_two.trans_lt (by rw [Finset.card_univ]; omega))
  rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
  exact map_transvectionKer_eq_one hκ hij (Ne.symm hl.1) hl.2 ht

/-- *Relative transvections are killed*, for an element of $`\operatorname{SL}_\iota(A, I)` given as
a transvection $`e_{ij}(t)` of $`\operatorname{SL}_\iota(A)`: then $`t \in I`, and
{name}`TauCeti.map_transvectionKer_eq_one` applies.
-/
theorem map_eq_one_of_coe_eq_transvection
    {κ : (SpecialLinearGroup.map (n := ι) (Ideal.Quotient.mk I)).ker →* C}
    (hκ : ∀ x : SpecialLinearGroup ι A, SpecialLinearGroup.toGL x ∈ elementarySubgroup ι A →
      ∀ g, κ (MulAut.conjNormal x g) = κ g)
    {i j l : ι} (hij : i ≠ j) (hil : i ≠ l) (hlj : l ≠ j) {t : A}
    {g : (SpecialLinearGroup.map (n := ι) (Ideal.Quotient.mk I)).ker}
    (hg : (g : SpecialLinearGroup ι A) = SpecialLinearGroup.transvection hij t) : κ g = 1 := by
  have ht : t ∈ I := by
    simpa [hg, SpecialLinearGroup.transvection_coe, Matrix.one_apply_ne hij] using
      SpecialLinearGroup.apply_mem_of_mem_ker_map_quotientMk g.property hij
  rw [show g = SpecialLinearGroup.transvectionKer hij ht from Subtype.ext hg]
  exact map_transvectionKer_eq_one hκ hij hil hlj ht

end TauCeti
