/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Index
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Transvection
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Index
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Transvection.FinTwo
import scripts.DocRoles

set_option doc.verso true

/-!
# Serre's relative elementary subgroup of $`\operatorname{SL}_2`

Let $`A` be a commutative ring and $`I` an ideal of $`A`. _Serre's relative elementary subgroup_
$`E^s(A, I)` is the normal closure in $`\operatorname{SL}_2(A)` of the upper transvections
$`e_{01}(t) = [[1, t], [0, 1]]` with $`t \in I`. It lies in the principal congruence subgroup
$`\Gamma_2(I)`, the kernel of reduction modulo $`I`. The ambient group of the normal closure is all
of $`\operatorname{SL}_2(A)`: the relative elementary group $`E_2(A, I)` is the normal closure of
the same transvections in the elementary subgroup $`E_2(A)` only, and is therefore contained in
$`E^s(A, I)`. Conjugating by the Weyl element $`[[0, -1], [1, 0]]` exchanges the upper and the lower
transvections, so $`E^s(A, I)` also contains every lower transvection $`e_{10}(t)` with $`t \in I`.

These subgroups give the congruence levels of Serre's solution of the congruence subgroup problem
for $`\operatorname{SL}_2` over rings of $`S`-integers. The first step of that argument is that
every finite-index subgroup $`H` of $`\operatorname{SL}_2(A)` contains a nonzero level $`E^s(A, I)`
as soon as $`A` has characteristic zero. The proof is short: the transvections $`e_{01}(t)` lying in
the normal core $`N` of $`H` form a subgroup of finite index $`m` of the additive group of $`A`, so
$`e_{01}(m a) \in N` for every $`a`, and $`N`, being normal, then contains the normal closure of
these transvections. Nothing beyond $`m \ne 0` is used, so the argument applies to every root of
$`\operatorname{SL}_{\iota}(A)` for every finite index type $`\iota`
({name}`Subgroup.exists_normalClosure_transvection_span_le`). In characteristic zero the ideal
$`m A` is nonzero; this holds without any assumption on the unit group of $`A`.

The class of a matrix of $`\Gamma_2(I)` modulo $`E^s(A, I)` depends only on its first row: two
determinant-one matrices with the same first row differ by a lower transvection on the left, which
lies in $`E^s(A, I)` as soon as both matrices are congruent to $`1` modulo $`I`.

## Main definitions

* {forward}`Ideal.serreElementarySubgroup` $`I`: Serre's relative elementary subgroup $`E^s(A, I)`
  of $`\operatorname{SL}_2(A)`.

## Main results

* {forward}`Ideal.serreElementarySubgroup_le_iff`: a normal subgroup contains $`E^s(A, I)` exactly
  when it contains the upper transvections at level $`I`;
  {forward}`Ideal.serreElementarySubgroup_le_ker_iff` is the same statement for the kernel of a
  homomorphism.
* {forward}`Ideal.transvection_one_zero_mem_serreElementarySubgroup`: the lower transvections at
  level $`I` lie in $`E^s(A, I)`.
* {forward}`Ideal.serreElementarySubgroup_le_ker_map`: $`E^s(A, I)` lies in the principal congruence
  subgroup of level $`I`.
* {forward}`Ideal.serreElementarySubgroup_mono`, {forward}`Ideal.serreElementarySubgroup_bot`,
  {forward}`Ideal.map_serreElementarySubgroup_le`: monotonicity, the zero level, and transport along
  ring homomorphisms.
* {forward}`Ideal.closure_transvections_le_serreElementarySubgroup`: $`E^s(A, I)` contains every
  transvection with parameter in $`I`, hence the subgroup they generate.
* {forward}`Ideal.serreElementarySubgroup_top_of_closure_eq_top`: when transvections generate
  $`\operatorname{SL}_2(A)`, the unit level is all of $`\operatorname{SL}_2(A)`;
  {forward}`Ideal.serreElementarySubgroup_top_of_field` and
  {forward}`Ideal.serreElementarySubgroup_top_int` are the cases of a field and of $`\mathbb{Z}`.
* {forward}`Ideal.mul_inv_mem_serreElementarySubgroup_of_row_zero_eq`: two matrices of
  $`\Gamma_2(I)` with the same first row are congruent modulo $`E^s(A, I)`.
* {forward}`Subgroup.exists_serreElementarySubgroup_le`: in characteristic zero, every finite-index
  subgroup of $`\operatorname{SL}_2(A)` contains $`E^s(A, I)` for some nonzero ideal $`I`.

## References

* J.-P. Serre, _Le problème des groupes de congruence pour SL2_, Ann. of Math. (2) 92 (1970),
  489–527, §1.4, Proposition 1.
-/

public section

open Matrix (SpecialLinearGroup TransvectionStruct)
open Matrix.SpecialLinearGroup

namespace Ideal

variable {A : Type*} [CommRing A] (I : Ideal A)

/-- *Serre's relative elementary subgroup* $`E^s(A, I)`: the normal closure in
$`\operatorname{SL}_2(A)` of the upper transvections $`[[1, t], [0, 1]]` with $`t \in I`. -/
def serreElementarySubgroup : Subgroup (SpecialLinearGroup (Fin 2) A) :=
  Subgroup.normalClosure (transvection (zero_ne_one : (0 : Fin 2) ≠ 1) '' I)

/-- Serre's relative elementary subgroup is the normal closure in $`\operatorname{SL}_2(A)` of the
upper transvections with parameter in {lean}`I`. -/
theorem serreElementarySubgroup_def :
    I.serreElementarySubgroup =
      Subgroup.normalClosure (transvection (zero_ne_one : (0 : Fin 2) ≠ 1) '' I) :=
  (rfl)

/-- Serre's relative elementary subgroup is normal in $`\operatorname{SL}_2(A)`. -/
instance normal_serreElementarySubgroup : I.serreElementarySubgroup.Normal :=
  Subgroup.normalClosure_normal

variable {I}

/-- The upper transvections at level {lean}`I` lie in Serre's relative elementary subgroup. -/
theorem transvection_zero_one_mem_serreElementarySubgroup {t : A} (ht : t ∈ I) :
    transvection (zero_ne_one : (0 : Fin 2) ≠ 1) t ∈ I.serreElementarySubgroup :=
  Subgroup.subset_normalClosure ⟨t, ht, rfl⟩

/-- A normal subgroup of $`\operatorname{SL}_2(A)` contains Serre's relative elementary subgroup at
level {lean}`I` exactly when it contains the upper transvections at level {lean}`I`. -/
theorem serreElementarySubgroup_le_iff {N : Subgroup (SpecialLinearGroup (Fin 2) A)} [N.Normal] :
    I.serreElementarySubgroup ≤ N ↔
      ∀ t ∈ I, transvection (zero_ne_one : (0 : Fin 2) ≠ 1) t ∈ N := by
  refine ⟨fun h t ht ↦ h (transvection_zero_one_mem_serreElementarySubgroup ht), fun h ↦ ?_⟩
  refine Subgroup.normalClosure_le_normal ?_
  rintro _ ⟨t, ht, rfl⟩
  exact h t ht

/-- A homomorphism kills Serre's relative elementary subgroup at level {lean}`I` exactly when it
kills the upper transvections at level {lean}`I`. -/
theorem serreElementarySubgroup_le_ker_iff {G : Type*} [Group G]
    (φ : SpecialLinearGroup (Fin 2) A →* G) :
    I.serreElementarySubgroup ≤ φ.ker ↔
      ∀ t ∈ I, φ (transvection (zero_ne_one : (0 : Fin 2) ≠ 1) t) = 1 :=
  serreElementarySubgroup_le_iff

/-- The lower transvections at level {lean}`I` lie in Serre's relative elementary subgroup. -/
theorem transvection_one_zero_mem_serreElementarySubgroup {t : A} (ht : t ∈ I) :
    transvection (one_ne_zero : (1 : Fin 2) ≠ 0) t ∈ I.serreElementarySubgroup := by
  -- conjugation by the Weyl element `[[0, -1], [1, 0]]`, a product of three transvections,
  -- turns the upper transvection with parameter `-t` into the lower one with parameter `t`
  set w : SpecialLinearGroup (Fin 2) A :=
    transvection (zero_ne_one : (0 : Fin 2) ≠ 1) (-1) *
      transvection (one_ne_zero : (1 : Fin 2) ≠ 0) 1 *
        transvection (zero_ne_one : (0 : Fin 2) ≠ 1) (-1)
  have hw : w * transvection (zero_ne_one : (0 : Fin 2) ≠ 1) (-t) =
      transvection (one_ne_zero : (1 : Fin 2) ≠ 0) t * w := by
    rw [antidiagonal_mul_transvection zero_ne_one (by simp [w]) (by simp [w])]
    simp [w]
  rw [eq_mul_inv_of_mul_eq hw.symm]
  exact I.normal_serreElementarySubgroup.conj_mem _
    (transvection_zero_one_mem_serreElementarySubgroup (I.neg_mem ht)) w

/-- Every transvection of $`\operatorname{SL}_2(A)` with parameter in {lean}`I` lies in Serre's
relative elementary subgroup at level {lean}`I`. -/
theorem _root_.Matrix.TransvectionStruct.toSpecialLinearGroup_mem_serreElementarySubgroup
    (t : TransvectionStruct (Fin 2) A) (ht : t.c ∈ I) :
    t.toSpecialLinearGroup ∈ I.serreElementarySubgroup := by
  obtain ⟨i, j, hij, c⟩ := t
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact transvection_zero_one_mem_serreElementarySubgroup ht
  · exact transvection_one_zero_mem_serreElementarySubgroup ht
  · exact absurd rfl hij

/-- Serre's relative elementary subgroup grows with the ideal. -/
theorem serreElementarySubgroup_mono {J : Ideal A} (hIJ : I ≤ J) :
    I.serreElementarySubgroup ≤ J.serreElementarySubgroup :=
  Subgroup.normalClosure_mono (Set.image_mono hIJ)

/-- At the zero level, Serre's relative elementary subgroup is trivial. -/
@[simp]
theorem serreElementarySubgroup_bot :
    (⊥ : Ideal A).serreElementarySubgroup = ⊥ := by
  refine eq_bot_iff.2 (serreElementarySubgroup_le_iff.2 fun t ht ↦ ?_)
  rw [(Submodule.mem_bot A).1 ht, transvection_coeff_zero]
  exact Subgroup.one_mem _

/-- Serre's relative elementary subgroup lies in the principal congruence subgroup of the same
level, the kernel of reduction modulo {lean}`I`. -/
theorem serreElementarySubgroup_le_ker_map :
    I.serreElementarySubgroup ≤ (SpecialLinearGroup.map (Ideal.Quotient.mk I)).ker := by
  refine (serreElementarySubgroup_le_ker_iff _).2 fun t ht ↦ ?_
  rw [map_transvection, Ideal.Quotient.eq_zero_iff_mem.2 ht, transvection_coeff_zero]

/-- A ring homomorphism {lean}`f` carrying {lean}`I` into {lean}`J` carries Serre's relative
elementary subgroup at level {lean}`I` into the one at level {lean}`J`. -/
theorem map_serreElementarySubgroup_le {B : Type*} [CommRing B] (f : A →+* B) {J : Ideal B}
    (hIJ : I.map f ≤ J) :
    I.serreElementarySubgroup.map (SpecialLinearGroup.map f) ≤ J.serreElementarySubgroup := by
  refine Subgroup.map_le_iff_le_comap.2 (serreElementarySubgroup_le_iff.2 fun t ht ↦ ?_)
  rw [Subgroup.mem_comap, map_transvection]
  exact transvection_zero_one_mem_serreElementarySubgroup (hIJ (Ideal.mem_map_of_mem f ht))

/-- Two matrices of the principal congruence subgroup of level {lean}`I` with the same first row are
congruent modulo Serre's relative elementary subgroup. -/
theorem mul_inv_mem_serreElementarySubgroup_of_row_zero_eq
    {M N : SpecialLinearGroup (Fin 2) A}
    (hM : M ∈ (SpecialLinearGroup.map (Ideal.Quotient.mk I)).ker)
    (hN : N ∈ (SpecialLinearGroup.map (Ideal.Quotient.mk I)).ker)
    (h : (M : Matrix (Fin 2) (Fin 2) A).row 0 = (N : Matrix (Fin 2) (Fin 2) A).row 0) :
    N * M⁻¹ ∈ I.serreElementarySubgroup := by
  obtain ⟨t, rfl⟩ := exists_eq_transvection_mul_of_row_zero_eq h
  rw [mul_inv_cancel_right]
  refine transvection_one_zero_mem_serreElementarySubgroup ?_
  -- the lower transvection `N * M⁻¹` is itself congruent to `1` modulo `I`
  have hmem := Subgroup.mul_mem _ hN (Subgroup.inv_mem _ hM)
  rw [mul_inv_cancel_right, MonoidHom.mem_ker, map_transvection,
    ← transvection_coeff_zero (one_ne_zero : (1 : Fin 2) ≠ 0)] at hmem
  exact Ideal.Quotient.eq_zero_iff_mem.1 (transvection_injective _ hmem)

variable (I) in
/-- Serre's relative elementary subgroup at level {lean}`I` contains the subgroup of
$`\operatorname{SL}_2(A)` generated by the transvections with parameter in {lean}`I`. -/
theorem closure_transvections_le_serreElementarySubgroup :
    Subgroup.closure {g | ∃ t : TransvectionStruct (Fin 2) A, t.c ∈ I ∧ t.toSpecialLinearGroup = g}
      ≤ I.serreElementarySubgroup := by
  rw [Subgroup.closure_le]
  rintro _ ⟨t, ht, rfl⟩
  exact t.toSpecialLinearGroup_mem_serreElementarySubgroup ht

/-- If the transvections generate $`\operatorname{SL}_2(A)`, then Serre's relative elementary
subgroup at the unit level is all of $`\operatorname{SL}_2(A)`. -/
theorem serreElementarySubgroup_top_of_closure_eq_top
    (h : Subgroup.closure (Set.range (TransvectionStruct.toSpecialLinearGroup :
      TransvectionStruct (Fin 2) A → SpecialLinearGroup (Fin 2) A)) = ⊤) :
    (⊤ : Ideal A).serreElementarySubgroup = ⊤ := by
  refine eq_top_iff.2 (le_trans ?_ (closure_transvections_le_serreElementarySubgroup ⊤))
  rw [← h]
  exact Subgroup.closure_mono fun _ ⟨t, ht⟩ ↦ ⟨t, Submodule.mem_top, ht⟩

/-- Over a field, Serre's relative elementary subgroup at the unit level is all of
$`\operatorname{SL}_2`. -/
@[simp]
theorem serreElementarySubgroup_top_of_field (K : Type*) [Field K] :
    (⊤ : Ideal K).serreElementarySubgroup = ⊤ :=
  serreElementarySubgroup_top_of_closure_eq_top closure_range_toSpecialLinearGroup_eq_top_of_field

/-- Over $`\mathbb{Z}`, Serre's relative elementary subgroup at the unit level is all of
$`\operatorname{SL}_2(\mathbb{Z})`. -/
@[simp]
theorem serreElementarySubgroup_top_int :
    (⊤ : Ideal ℤ).serreElementarySubgroup = ⊤ :=
  serreElementarySubgroup_top_of_closure_eq_top closure_range_toSpecialLinearGroup_eq_top

end Ideal

namespace Subgroup

variable {A : Type*} [CommRing A] [CharZero A]

/-- *Serre's levels of finite-index subgroups.* In characteristic zero, every finite-index subgroup
of $`\operatorname{SL}_2(A)` contains Serre's relative elementary subgroup $`E^s(A, I)` for some
nonzero ideal $`I`. No assumption on the units of {lean}`A` is needed. -/
theorem exists_serreElementarySubgroup_le (H : Subgroup (SpecialLinearGroup (Fin 2) A))
    [H.FiniteIndex] : ∃ I : Ideal A, I ≠ ⊥ ∧ I.serreElementarySubgroup ≤ H := by
  obtain ⟨m, hm, hH⟩ := H.exists_normalClosure_transvection_span_le zero_ne_one
  exact ⟨_, by simpa [Ideal.span_singleton_eq_bot] using hm, hH⟩

end Subgroup
