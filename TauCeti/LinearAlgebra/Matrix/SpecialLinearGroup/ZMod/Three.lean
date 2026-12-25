/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.SpecificGroups.Quaternion
public import Mathlib.GroupTheory.Sylow
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import TauCeti.GroupTheory.Complement.Local
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.Tactic.FinCases
import TauCeti.GroupTheory.SpecificGroups.Quaternion.Basic
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Perfect
import scripts.DocRoles

set_option doc.verso true

/-!
# Subgroup and Sylow structure of $`\operatorname{SL}(2, \operatorname{ZMod}(3))`

Over {lean}`ZMod 3`, the two-by-two special linear group has order $`24` and centre $`\{\pm 1\}` of
order $`2`. The matrices
{forward_lean (ns := TauCeti)}`(sl2ZModThreeI : Matrix (Fin 2) (Fin 2) (ZMod 3)) = !![0, -1; 1, 0]`
and
{forward_lean (ns := TauCeti)}`(sl2ZModThreeJ : Matrix (Fin 2) (Fin 2) (ZMod 3)) = !![1, 1; 1, -1]`
satisfy the dicyclic relations $`J^2 = I^2 = -1` and
{forward_lean (ns := TauCeti)}`sl2ZModThreeJ * sl2ZModThreeI * sl2ZModThreeJ⁻¹ = sl2ZModThreeI⁻¹`
with {forward_lean (ns := TauCeti)}`orderOf sl2ZModThreeI = 4`, so {name}`TauCeti.quaternionHom`
embeds {lean}`QuaternionGroup 2` onto a subgroup {forward}`TauCeti.sl2ZModThreeQuaternionSubgroup`
of order $`8` and index $`3`.

Conjugation by the upper transvection
{forward_lean (ns := TauCeti)}`(sl2ZModThreeT : Matrix (Fin 2) (Fin 2) (ZMod 3)) = !![1, 1; 0, 1]`
cyclically permutes the three order-four generators $`(I, J, I \cdot J)`, while $`I` and $`T`
generate $`\operatorname{SL}(2, \operatorname{ZMod}(3))`. As a consequence
{forward (full := TauCeti.sl2ZModThreeQuaternionSubgroup)}`sl2ZModThreeQuaternionSubgroup` is normal
— hence the unique Sylow $`2`-subgroup of $`\operatorname{SL}(2, \operatorname{ZMod}(3))` — and no
element outside it fixes any of its six order-four elements up to sign
({forward}`TauCeti.conj_ne_and_ne_neg_of_notMem_sl2ZModThreeQuaternionSubgroup`).

Because every nontrivial subgroup of {lean}`QuaternionGroup 2` contains its centre, the central
subgroup $`\{\pm 1\}` has neither a local complement in
{forward (full := TauCeti.sl2ZModThreeQuaternionSubgroup)}`sl2ZModThreeQuaternionSubgroup` nor a
global complement in $`\operatorname{SL}(2, \operatorname{ZMod}(3))`. Moreover
{lean}`Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)` has no subgroup of order $`12`
({forward}`TauCeti.not_exists_subgroup_sl2_zmod_three_card_twelve`),
showing that a converse to Lagrange's theorem fails in this solvable group of order $`24`.

## Main definitions

* {forward}`TauCeti.sl2ZModThreeI`, {forward}`TauCeti.sl2ZModThreeJ`,
  {forward}`TauCeti.sl2ZModThreeT`: the standard order-four generators and upper transvection in
  {lean}`Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)`.
* {forward}`TauCeti.sl2ZModThreeQuaternionHom`, {forward}`TauCeti.sl2ZModThreeQuaternionSubgroup`,
  {forward}`TauCeti.sl2ZModThreeQuaternionEquiv`: the injective homomorphism from
  {lean}`QuaternionGroup 2`, its image of order $`8`, and the resulting isomorphism.
* {forward}`TauCeti.sl2ZModThreeSylowTwo`:
  {forward (full := TauCeti.sl2ZModThreeQuaternionSubgroup)}`sl2ZModThreeQuaternionSubgroup`
  packaged as the unique {lean}`Sylow 2 (Matrix.SpecialLinearGroup (Fin 2) (ZMod 3))`.

## Main results

* {forward}`TauCeti.natCard_sl2_zmod_three`,
  {forward}`TauCeti.not_exists_subgroup_sl2_zmod_three_card_twelve`:
  {lean}`Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)` has order $`24` and no subgroup of order $`12`.
* {forward}`TauCeti.sl2ZModThreeQuaternionSubgroup_normal`,
  {forward}`TauCeti.conj_ne_and_ne_neg_of_notMem_sl2ZModThreeQuaternionSubgroup`: normality of the
  $`Q_8` subgroup and outer conjugation action moving every order-four element across $`\pm`-pairs.
* {forward}`TauCeti.not_exists_isLocalComplement_center_sl2ZModThreeQuaternionSubgroup`,
  {forward}`TauCeti.not_exists_isComplement'_center_sl2_zmod_three`: $`\{\pm 1\}` has neither a
  local complement in the Sylow $`2`-subgroup nor a complement in
  {lean}`Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)`.

## References

* K. Conrad, _Generalized quaternion groups_, expository notes.
* B. Sambale, _On the converse of Gaschütz' complement theorem_, arXiv:2303.00254, Section 1.
-/

public section

open scoped IsMulCommutative MatrixGroups

namespace TauCeti

/-- {lean}`SL(2, ZMod 3)` has cardinality $`24`. -/
theorem natCard_sl2_zmod_three : Nat.card SL(2, ZMod 3) = 24 := by
  rw [Matrix.card_SL_field, Fin.prod_univ_two, ZMod.card]
  decide

/-- In {lean}`SL(2, ZMod 3)`, $`-1` is distinct from $`1`. -/
theorem sl2_zmod_three_neg_one_ne_one : (-1 : SL(2, ZMod 3)) ≠ 1 := by decide

/-- The centre of {lean}`SL(2, ZMod 3)` has cardinality $`2`. -/
theorem natCard_center_sl2_zmod_three : Nat.card (Subgroup.center SL(2, ZMod 3)) = 2 := by
  exact Matrix.SpecialLinearGroup.card_center_eq_two sl2_zmod_three_neg_one_ne_one

/-- {lean}`SL(2, ZMod 3)` has no subgroup of cardinality $`12`. -/
theorem not_exists_subgroup_sl2_zmod_three_card_twelve :
    ¬ ∃ H : Subgroup SL(2, ZMod 3), Nat.card H = 12 := by
  have : NeZero (2 : ZMod 3) := ⟨by decide⟩
  rintro ⟨H, hH⟩
  have hmul := H.card_mul_index
  rw [hH, natCard_sl2_zmod_three] at hmul
  exact H.index_specialLinearGroup_ne_two (by omega)

/-! ## Explicit generators and the quaternion subgroup -/

/-- The standard rotation matrix {lean}`!![0, -1; 1, 0]` of order $`4` in {lean}`SL(2, ZMod 3)`. -/
@[expose] def sl2ZModThreeI : SL(2, ZMod 3) :=
  .mk !![0, -1; 1, 0] (by decide)

/-- The symmetric matrix {lean}`!![1, 1; 1, -1]` of order $`4` in {lean}`SL(2, ZMod 3)`. -/
def sl2ZModThreeJ : SL(2, ZMod 3) :=
  .mk !![1, 1; 1, -1] (by decide)

/-- The upper unitriangular matrix {lean}`!![1, 1; 0, 1]` of order $`3` in {lean}`SL(2, ZMod 3)`. -/
@[expose] def sl2ZModThreeT : SL(2, ZMod 3) :=
  .mk !![1, 1; 0, 1] (by decide)

/-- The underlying matrix of {name}`TauCeti.sl2ZModThreeI` is {lean}`!![0, -1; 1, 0]`. -/
@[simp]
theorem coe_sl2ZModThreeI :
    (sl2ZModThreeI : Matrix (Fin 2) (Fin 2) (ZMod 3)) = !![0, -1; 1, 0] :=
  (rfl)

/-- The underlying matrix of {name}`TauCeti.sl2ZModThreeJ` is {lean}`!![1, 1; 1, -1]`. -/
@[simp]
theorem coe_sl2ZModThreeJ :
    (sl2ZModThreeJ : Matrix (Fin 2) (Fin 2) (ZMod 3)) = !![1, 1; 1, -1] :=
  (rfl)

/-- The underlying matrix of {name}`TauCeti.sl2ZModThreeT` is {lean}`!![1, 1; 0, 1]`. -/
@[simp]
theorem coe_sl2ZModThreeT :
    (sl2ZModThreeT : Matrix (Fin 2) (Fin 2) (ZMod 3)) = !![1, 1; 0, 1] :=
  (rfl)

/-- {name}`TauCeti.sl2ZModThreeI` squares to $`-1`. -/
@[simp]
theorem sl2ZModThreeI_sq : sl2ZModThreeI ^ 2 = -1 := by decide

/-- {name}`TauCeti.sl2ZModThreeJ` squares to $`-1`. -/
@[simp]
theorem sl2ZModThreeJ_sq : sl2ZModThreeJ ^ 2 = -1 := by decide

/-- Conjugation by {name}`TauCeti.sl2ZModThreeJ` inverts {name}`TauCeti.sl2ZModThreeI`. -/
theorem sl2ZModThreeJ_conj_sl2ZModThreeI :
    sl2ZModThreeJ * sl2ZModThreeI * sl2ZModThreeJ⁻¹ = sl2ZModThreeI⁻¹ := by decide

/-- {name}`TauCeti.sl2ZModThreeT` has cube $`1`. -/
@[simp]
theorem sl2ZModThreeT_pow_three : sl2ZModThreeT ^ 3 = 1 := by decide

/-- Conjugation by {name}`TauCeti.sl2ZModThreeT` sends {name}`sl2ZModThreeI` to
{name}`sl2ZModThreeJ`. -/
theorem sl2ZModThreeT_conj_sl2ZModThreeI :
    sl2ZModThreeT * sl2ZModThreeI * sl2ZModThreeT⁻¹ = sl2ZModThreeJ := by decide

/-- Conjugation by {name}`TauCeti.sl2ZModThreeT` sends {name}`sl2ZModThreeJ` to
{lean}`sl2ZModThreeI * sl2ZModThreeJ`. -/
theorem sl2ZModThreeT_conj_sl2ZModThreeJ :
    sl2ZModThreeT * sl2ZModThreeJ * sl2ZModThreeT⁻¹ = sl2ZModThreeI * sl2ZModThreeJ := by decide

/-- Conjugation by {name}`TauCeti.sl2ZModThreeT` sends {lean}`sl2ZModThreeI * sl2ZModThreeJ` to
{name}`sl2ZModThreeI`. -/
theorem sl2ZModThreeT_conj_sl2ZModThreeI_mul_sl2ZModThreeJ :
    sl2ZModThreeT * (sl2ZModThreeI * sl2ZModThreeJ) * sl2ZModThreeT⁻¹ = sl2ZModThreeI := by decide

/-- {name}`TauCeti.sl2ZModThreeI` has exact order $`4`. -/
@[simp]
theorem orderOf_sl2ZModThreeI : orderOf sl2ZModThreeI = 4 :=
  orderOf_eq_iff (by decide) |>.mpr ⟨by decide, fun m hm hpos => by
    interval_cases m <;> decide⟩

/-- {name}`TauCeti.sl2ZModThreeJ` has exact order $`4`. -/
@[simp]
theorem orderOf_sl2ZModThreeJ : orderOf sl2ZModThreeJ = 4 :=
  orderOf_eq_iff (by decide) |>.mpr ⟨by decide, fun m hm hpos => by
    interval_cases m <;> decide⟩

/-- {name}`TauCeti.sl2ZModThreeT` has exact order $`3`. -/
@[simp]
theorem orderOf_sl2ZModThreeT : orderOf sl2ZModThreeT = 3 := by
  exact orderOf_eq_prime sl2ZModThreeT_pow_three (by decide)

/-- {name}`TauCeti.sl2ZModThreeI` and {name}`TauCeti.sl2ZModThreeT` generate {lean}`SL(2, ZMod 3)`.
-/
theorem closure_sl2ZModThreeI_sl2ZModThreeT :
    Subgroup.closure ({sl2ZModThreeI, sl2ZModThreeT} : Set SL(2, ZMod 3)) = ⊤ := by
  let φ : SL(2, ℤ) →* SL(2, ZMod 3) :=
    Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod 3))
  have hS : φ ModularGroup.S = sl2ZModThreeI := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  have hT : φ ModularGroup.T = sl2ZModThreeT := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  have hpair : φ '' ({ModularGroup.S, ModularGroup.T} : Set SL(2, ℤ)) =
      {sl2ZModThreeI, sl2ZModThreeT} := by
    rw [Set.image_pair, hS, hT]
  rw [← hpair, ← MonoidHom.map_closure, SpecialLinearGroup.SL2Z_generators,
    Subgroup.map_top_of_surjective φ Matrix.SpecialLinearGroup.map_intCast_zmod_surjective]

/-- The injective homomorphism {lean}`QuaternionGroup 2 →* SL(2, ZMod 3)` sending
{lean}`(QuaternionGroup.a 1 : QuaternionGroup 2)` to {name}`sl2ZModThreeI` and
$`\operatorname{xa}(0)` to {name}`sl2ZModThreeJ`. -/
def sl2ZModThreeQuaternionHom : QuaternionGroup 2 →* SL(2, ZMod 3) :=
  quaternionHom (sl2ZModThreeJ_sq.trans sl2ZModThreeI_sq.symm) sl2ZModThreeJ_conj_sl2ZModThreeI

/-- {name}`TauCeti.sl2ZModThreeQuaternionHom` maps {lean}`QuaternionGroup.a i` to
{lean}`sl2ZModThreeI ^ (ZMod.cast i : ℤ)`. -/
@[simp]
theorem sl2ZModThreeQuaternionHom_a (i : ZMod (2 * 2)) :
    sl2ZModThreeQuaternionHom (.a i) = sl2ZModThreeI ^ (ZMod.cast i : ℤ) :=
  quaternionHom_a _ _ i

/-- {name}`TauCeti.sl2ZModThreeQuaternionHom` maps $`\operatorname{xa}(i)` to
{lean}`sl2ZModThreeJ * sl2ZModThreeI ^ (ZMod.cast i : ℤ)`. -/
@[simp]
theorem sl2ZModThreeQuaternionHom_xa (i : ZMod (2 * 2)) :
    sl2ZModThreeQuaternionHom (.xa i) = sl2ZModThreeJ * sl2ZModThreeI ^ (ZMod.cast i : ℤ) :=
  quaternionHom_xa _ _ i

/-- {name}`TauCeti.sl2ZModThreeQuaternionHom` is injective. -/
theorem sl2ZModThreeQuaternionHom_injective : Function.Injective sl2ZModThreeQuaternionHom :=
  quaternionHom_injective _ _ orderOf_sl2ZModThreeI

/-- {name}`TauCeti.sl2ZModThreeQuaternionHom` sends the central involution
{lean}`(QuaternionGroup.a 2 : QuaternionGroup 2)` of {lean}`QuaternionGroup 2` to $`-1`. -/
theorem sl2ZModThreeQuaternionHom_a_two :
    sl2ZModThreeQuaternionHom (QuaternionGroup.a 2) = -1 := by
  rw [sl2ZModThreeQuaternionHom_a]
  decide

/-- The quaternion subgroup of order $`8` in {lean}`SL(2, ZMod 3)`, defined as the range of
{name}`TauCeti.sl2ZModThreeQuaternionHom`. -/
def sl2ZModThreeQuaternionSubgroup : Subgroup SL(2, ZMod 3) :=
  sl2ZModThreeQuaternionHom.range

/-- {name}`TauCeti.sl2ZModThreeQuaternionSubgroup` is the range of
{name}`TauCeti.sl2ZModThreeQuaternionHom`. -/
theorem sl2ZModThreeQuaternionSubgroup_eq_range :
    sl2ZModThreeQuaternionSubgroup = sl2ZModThreeQuaternionHom.range :=
  (rfl)

/-- Every value of {name}`TauCeti.sl2ZModThreeQuaternionHom` belongs to
{name}`TauCeti.sl2ZModThreeQuaternionSubgroup`. -/
@[simp]
theorem sl2ZModThreeQuaternionHom_mem_sl2ZModThreeQuaternionSubgroup (x : QuaternionGroup 2) :
    sl2ZModThreeQuaternionHom x ∈ sl2ZModThreeQuaternionSubgroup :=
  ⟨x, rfl⟩

/-- An element of {lean}`SL(2, ZMod 3)` lies in {name}`TauCeti.sl2ZModThreeQuaternionSubgroup` if
and only if it is in the image of {name}`TauCeti.sl2ZModThreeQuaternionHom`. -/
theorem mem_sl2ZModThreeQuaternionSubgroup_iff {g : SL(2, ZMod 3)} :
    g ∈ sl2ZModThreeQuaternionSubgroup ↔ ∃ x : QuaternionGroup 2, sl2ZModThreeQuaternionHom x = g :=
  Iff.rfl

/-- {name}`TauCeti.sl2ZModThreeQuaternionSubgroup` is generated by {name}`sl2ZModThreeI` and
{name}`sl2ZModThreeJ`. -/
theorem sl2ZModThreeQuaternionSubgroup_eq_closure :
    sl2ZModThreeQuaternionSubgroup = Subgroup.closure {sl2ZModThreeI, sl2ZModThreeJ} :=
  range_quaternionHom _ _

/-- The isomorphism {lean}`QuaternionGroup 2 ≃* sl2ZModThreeQuaternionSubgroup`. -/
noncomputable def sl2ZModThreeQuaternionEquiv :
    QuaternionGroup 2 ≃* sl2ZModThreeQuaternionSubgroup :=
  MonoidHom.ofInjective sl2ZModThreeQuaternionHom_injective

/-- Coercing {lean}`TauCeti.sl2ZModThreeQuaternionEquiv x` to {lean}`SL(2, ZMod 3)` evaluates
{lean}`TauCeti.sl2ZModThreeQuaternionHom x`. -/
@[simp]
theorem coe_sl2ZModThreeQuaternionEquiv (x : QuaternionGroup 2) :
    (sl2ZModThreeQuaternionEquiv x : SL(2, ZMod 3)) = sl2ZModThreeQuaternionHom x :=
  MonoidHom.ofInjective_apply sl2ZModThreeQuaternionHom_injective

/-- {name}`TauCeti.sl2ZModThreeI` belongs to {name}`TauCeti.sl2ZModThreeQuaternionSubgroup`. -/
@[simp]
theorem sl2ZModThreeI_mem_sl2ZModThreeQuaternionSubgroup :
    sl2ZModThreeI ∈ sl2ZModThreeQuaternionSubgroup := by
  rw [sl2ZModThreeQuaternionSubgroup_eq_closure]
  exact Subgroup.subset_closure (by simp)

/-- {name}`TauCeti.sl2ZModThreeJ` belongs to {name}`TauCeti.sl2ZModThreeQuaternionSubgroup`. -/
@[simp]
theorem sl2ZModThreeJ_mem_sl2ZModThreeQuaternionSubgroup :
    sl2ZModThreeJ ∈ sl2ZModThreeQuaternionSubgroup := by
  rw [sl2ZModThreeQuaternionSubgroup_eq_closure]
  exact Subgroup.subset_closure (by simp)

/-- $`-1` belongs to {name}`TauCeti.sl2ZModThreeQuaternionSubgroup`. -/
@[simp]
theorem neg_one_mem_sl2ZModThreeQuaternionSubgroup :
    (-1 : SL(2, ZMod 3)) ∈ sl2ZModThreeQuaternionSubgroup :=
  ⟨QuaternionGroup.a 2, sl2ZModThreeQuaternionHom_a_two⟩

/-- The centre of {lean}`SL(2, ZMod 3)` lies inside {name}`sl2ZModThreeQuaternionSubgroup`. -/
theorem center_le_sl2ZModThreeQuaternionSubgroup :
    Subgroup.center SL(2, ZMod 3) ≤ sl2ZModThreeQuaternionSubgroup := by
  rw [Matrix.SpecialLinearGroup.center_eq_zpowers_neg_one, Subgroup.zpowers_le]
  exact neg_one_mem_sl2ZModThreeQuaternionSubgroup

/-- {name}`TauCeti.sl2ZModThreeQuaternionSubgroup` has cardinality $`8`. -/
@[simp]
theorem natCard_sl2ZModThreeQuaternionSubgroup :
    Nat.card sl2ZModThreeQuaternionSubgroup = 8 := by
  rw [Nat.card_congr sl2ZModThreeQuaternionEquiv.symm.toEquiv, natCard_quaternionGroup]

/-- {name}`TauCeti.sl2ZModThreeQuaternionSubgroup` has index $`3` in {lean}`SL(2, ZMod 3)`. -/
@[simp]
theorem index_sl2ZModThreeQuaternionSubgroup :
    sl2ZModThreeQuaternionSubgroup.index = 3 := by
  have h := sl2ZModThreeQuaternionSubgroup.card_mul_index
  rw [natCard_sl2ZModThreeQuaternionSubgroup, natCard_sl2_zmod_three] at h
  omega

/-- {name}`TauCeti.sl2ZModThreeQuaternionSubgroup` is a $`2`-group. -/
theorem isPGroup_sl2ZModThreeQuaternionSubgroup :
    IsPGroup 2 sl2ZModThreeQuaternionSubgroup :=
  (isPGroup_quaternionGroup_two_pow 1).of_equiv sl2ZModThreeQuaternionEquiv

/-- {name}`TauCeti.sl2ZModThreeQuaternionSubgroup` is not commutative. -/
theorem not_isMulCommutative_sl2ZModThreeQuaternionSubgroup :
    ¬ IsMulCommutative sl2ZModThreeQuaternionSubgroup :=
  fun _ => not_isMulCommutative_quaternionGroup (by decide)
    sl2ZModThreeQuaternionEquiv.symm.surjective.isMulCommutative

/-- {name}`TauCeti.sl2ZModThreeQuaternionSubgroup` is normal in {lean}`SL(2, ZMod 3)`. -/
instance sl2ZModThreeQuaternionSubgroup_normal : sl2ZModThreeQuaternionSubgroup.Normal := by
  rw [← Subgroup.normalizer_eq_top_iff, eq_top_iff, ← closure_sl2ZModThreeI_sl2ZModThreeT,
    Subgroup.closure_le]
  rintro x (rfl | rfl)
  · exact Subgroup.le_normalizer sl2ZModThreeI_mem_sl2ZModThreeQuaternionSubgroup
  · refine Subgroup.mem_normalizer_iff_map_conj_eq.mpr (le_antisymm ?_ ?_)
    · rw [Subgroup.map_le_iff_le_comap]
      nth_rw 1 [sl2ZModThreeQuaternionSubgroup_eq_closure]
      rw [Subgroup.closure_le]
      rintro y (rfl | rfl)
      · simp [MulAut.conj_apply, sl2ZModThreeT_conj_sl2ZModThreeI]
      · simpa [MulAut.conj_apply, sl2ZModThreeT_conj_sl2ZModThreeJ] using
          mul_mem sl2ZModThreeI_mem_sl2ZModThreeQuaternionSubgroup
            sl2ZModThreeJ_mem_sl2ZModThreeQuaternionSubgroup
    · nth_rw 1 [sl2ZModThreeQuaternionSubgroup_eq_closure]
      rw [Subgroup.closure_le]
      rintro y (rfl | rfl)
      · exact ⟨sl2ZModThreeI * sl2ZModThreeJ,
          mul_mem sl2ZModThreeI_mem_sl2ZModThreeQuaternionSubgroup
            sl2ZModThreeJ_mem_sl2ZModThreeQuaternionSubgroup,
          by simpa [MulAut.conj_apply] using sl2ZModThreeT_conj_sl2ZModThreeI_mul_sl2ZModThreeJ⟩
      · exact ⟨sl2ZModThreeI, sl2ZModThreeI_mem_sl2ZModThreeQuaternionSubgroup,
          by simpa [MulAut.conj_apply] using sl2ZModThreeT_conj_sl2ZModThreeI⟩

/-- {name}`TauCeti.sl2ZModThreeQuaternionSubgroup` packaged as a Sylow $`2`-subgroup of
{lean}`SL(2, ZMod 3)`. -/
def sl2ZModThreeSylowTwo : Sylow 2 SL(2, ZMod 3) :=
  isPGroup_sl2ZModThreeQuaternionSubgroup.toSylow
    (by rw [index_sl2ZModThreeQuaternionSubgroup]; decide)

/-- The underlying subgroup of {name}`TauCeti.sl2ZModThreeSylowTwo` is
{name}`TauCeti.sl2ZModThreeQuaternionSubgroup`. -/
@[simp]
theorem coe_sl2ZModThreeSylowTwo :
    (sl2ZModThreeSylowTwo : Subgroup SL(2, ZMod 3)) = sl2ZModThreeQuaternionSubgroup := by
  exact IsPGroup.toSylow_coe _ _

/-- {lean}`SL(2, ZMod 3)` has a unique Sylow $`2`-subgroup. -/
noncomputable instance instUniqueSylowTwoSL2ZModThree : Unique (Sylow 2 SL(2, ZMod 3)) :=
  sl2ZModThreeSylowTwo.unique_of_normal
    (coe_sl2ZModThreeSylowTwo.symm ▸ sl2ZModThreeQuaternionSubgroup_normal)

/-! ## Outer conjugation on the quaternion subgroup and non-splitting of the centre -/

private theorem conj_eq_or_eq_neg_of_mem_quaternionSubgroup {h q : SL(2, ZMod 3)}
    (hh : h ∈ sl2ZModThreeQuaternionSubgroup) (hq : q ∈ sl2ZModThreeQuaternionSubgroup) :
    h * q * h⁻¹ = q ∨ h * q * h⁻¹ = -q := by
  obtain ⟨x, rfl⟩ := hh
  obtain ⟨y, rfl⟩ := hq
  have hxy : x * y * x⁻¹ = y ∨ x * y * x⁻¹ = QuaternionGroup.a 2 * y := by
    rcases x with i | i <;> rcases y with j | j <;>
      fin_cases i <;> fin_cases j <;> decide
  rcases hxy with h1 | h2
  · left
    simpa only [map_mul, map_inv] using congrArg sl2ZModThreeQuaternionHom h1
  · right
    have := congrArg sl2ZModThreeQuaternionHom h2
    simpa only [map_mul, map_inv, sl2ZModThreeQuaternionHom_a_two, neg_one_mul] using this

private theorem mem_quaternionSubgroup_cases {q : SL(2, ZMod 3)}
    (hq : q ∈ sl2ZModThreeQuaternionSubgroup) (hq1 : q ≠ 1) (hqneg : q ≠ -1) :
    q = sl2ZModThreeI ∨ q = -sl2ZModThreeI ∨ q = sl2ZModThreeJ ∨ q = -sl2ZModThreeJ ∨
      q = sl2ZModThreeI * sl2ZModThreeJ ∨ q = -(sl2ZModThreeI * sl2ZModThreeJ) := by
  obtain ⟨x, rfl⟩ := hq
  rcases x with i | i
  · rw [sl2ZModThreeQuaternionHom_a] at hq1 hqneg ⊢
    fin_cases i
    · exact absurd (by decide) hq1
    · exact Or.inl (by decide)
    · exact absurd (by decide) hqneg
    · exact Or.inr (Or.inl (by decide))
  · rw [sl2ZModThreeQuaternionHom_xa]
    fin_cases i
    · exact Or.inr (Or.inr (Or.inl (by decide)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by decide)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by decide))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by decide)))))

private theorem coset_sl2ZModThreeQuaternionSubgroup (g : SL(2, ZMod 3)) :
    g ∈ sl2ZModThreeQuaternionSubgroup ∨
      sl2ZModThreeT⁻¹ * g ∈ sl2ZModThreeQuaternionSubgroup ∨
      sl2ZModThreeT * g ∈ sl2ZModThreeQuaternionSubgroup := by
  have hcardT : Nat.card (Subgroup.zpowers sl2ZModThreeT) = 3 := by
    rw [Nat.card_zpowers, orderOf_sl2ZModThreeT]
  have hcomp : (Subgroup.zpowers sl2ZModThreeT).IsComplement' sl2ZModThreeQuaternionSubgroup :=
    Subgroup.isComplement'_of_coprime
      (by rw [hcardT, natCard_sl2ZModThreeQuaternionSubgroup, natCard_sl2_zmod_three])
      (by rw [hcardT, natCard_sl2ZModThreeQuaternionSubgroup]; decide)
  obtain ⟨⟨⟨t, ht⟩, ⟨q, hq⟩⟩, htq⟩ := (hcomp.existsUnique g).exists
  rw [SetLike.mem_coe, mem_zpowers_iff_mem_range_orderOf, orderOf_sl2ZModThreeT] at ht
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp ht
  rw [Finset.mem_range] at hk
  interval_cases k
  · exact Or.inl (by simpa [← htq] using hq)
  · exact Or.inr (Or.inl (by simpa [← htq] using hq))
  · have hT2 : sl2ZModThreeT ^ 2 = sl2ZModThreeT⁻¹ := by decide
    exact Or.inr (Or.inr (by simpa [← htq, hT2] using hq))

/-- *Outer conjugation moves every order-four quaternion element across $`\pm`-pairs.* If {lean}`g`
lies outside {name}`sl2ZModThreeQuaternionSubgroup` and {lean}`q` is one of the six elements of
{name}`sl2ZModThreeQuaternionSubgroup` outside {lean}`({1, -1} : Set SL(2, ZMod 3))`, then
$`g \cdot q \cdot g^{-1}` is neither {lean}`q` nor $`-q`. -/
theorem conj_ne_and_ne_neg_of_notMem_sl2ZModThreeQuaternionSubgroup {g q : SL(2, ZMod 3)}
    (hg : g ∉ sl2ZModThreeQuaternionSubgroup) (hq : q ∈ sl2ZModThreeQuaternionSubgroup)
    (hq1 : q ≠ 1) (hqneg : q ≠ -1) :
    g * q * g⁻¹ ≠ q ∧ g * q * g⁻¹ ≠ -q := by
  rcases coset_sl2ZModThreeQuaternionSubgroup g with hgQ | hTg | hTinvg
  · exact absurd hgQ hg
  · set h := sl2ZModThreeT⁻¹ * g
    have hg_eq : g = sl2ZModThreeT * h := by simp [h]
    have hconj_eq : g * q * g⁻¹ = sl2ZModThreeT * (h * q * h⁻¹) * sl2ZModThreeT⁻¹ := by
      rw [hg_eq]
      group
    rw [hconj_eq]
    rcases conj_eq_or_eq_neg_of_mem_quaternionSubgroup hTg hq with hh | hh <;> rw [hh] <;>
      (rcases mem_quaternionSubgroup_cases hq hq1 hqneg with
        rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
  · set h := sl2ZModThreeT * g
    have hg_eq : g = sl2ZModThreeT⁻¹ * h := by simp [h]
    have hconj_eq : g * q * g⁻¹ = sl2ZModThreeT⁻¹ * (h * q * h⁻¹) * sl2ZModThreeT := by
      rw [hg_eq]
      group
    rw [hconj_eq]
    rcases conj_eq_or_eq_neg_of_mem_quaternionSubgroup hTinvg hq with hh | hh <;> rw [hh] <;>
      (rcases mem_quaternionSubgroup_cases hq hq1 hqneg with
        rfl | rfl | rfl | rfl | rfl | rfl <;> decide)

/-- The centre $`\{\pm 1\}` of {lean}`SL(2, ZMod 3)` has no local complement in the Sylow
$`2`-subgroup {name}`sl2ZModThreeQuaternionSubgroup`. -/
theorem not_exists_isLocalComplement_center_sl2ZModThreeQuaternionSubgroup :
    ¬ ∃ K : Subgroup SL(2, ZMod 3),
      (Subgroup.center SL(2, ZMod 3)).IsLocalComplement K sl2ZModThreeQuaternionSubgroup := by
  rintro ⟨K, hK⟩
  have hmap :
      (Subgroup.zpowers (QuaternionGroup.a 2 : QuaternionGroup 2)).map
        sl2ZModThreeQuaternionEquiv.toMonoidHom =
      (Subgroup.center SL(2, ZMod 3)).subgroupOf sl2ZModThreeQuaternionSubgroup := by
    rw [← Subgroup.map_subtype_inj, Subgroup.map_map,
      Subgroup.map_subgroupOf_eq_of_le center_le_sl2ZModThreeQuaternionSubgroup,
      MonoidHom.map_zpowers, Matrix.SpecialLinearGroup.center_eq_zpowers_neg_one]
    simp only [MonoidHom.comp_apply, Subgroup.coe_subtype, MulEquiv.coe_toMonoidHom,
      coe_sl2ZModThreeQuaternionEquiv, sl2ZModThreeQuaternionHom_a_two]
  have hcomp :
      ((Subgroup.zpowers (QuaternionGroup.a 2 : QuaternionGroup 2)).map
        sl2ZModThreeQuaternionEquiv.toMonoidHom).IsComplement'
        (K.subgroupOf sl2ZModThreeQuaternionSubgroup) :=
    hmap.symm ▸ hK.isComplement'_subgroupOf
  exact not_exists_isComplement'_zpowers_quaternionGroup_a 2
    ⟨_, hcomp.of_map sl2ZModThreeQuaternionEquiv.injective⟩

/-- *Non-splitting of {lean}`SL(2, ZMod 3)` over its centre.* The central subgroup $`\{\pm 1\}` has
no complement in {lean}`SL(2, ZMod 3)`. -/
theorem not_exists_isComplement'_center_sl2_zmod_three :
    ¬ ∃ D : Subgroup SL(2, ZMod 3), (Subgroup.center SL(2, ZMod 3)).IsComplement' D := by
  have : NeZero (2 : ZMod 3) := ⟨by decide⟩
  exact Matrix.SpecialLinearGroup.not_exists_isComplement'_center

end TauCeti
