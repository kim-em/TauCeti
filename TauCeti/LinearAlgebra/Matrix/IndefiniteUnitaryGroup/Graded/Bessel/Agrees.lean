/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Graded.Bessel.StringMap
import scripts.DocRoles

set_option doc.verso true

/-!
# Maps that agree with the string map, and twists by the Bessel groups

Let $`T = \operatorname{stringMap}(X, X', s, N, c)` be the string map from the graded space
{forward_lean}`X ⊕ Fin (s + 1)` to the graded space {forward_lean}`X' ⊕ Fin s`. A matrix $`w` of the
same shape *agrees with the string map* ({forward}`TauCeti.AgreesWithStringMap`) if
$`w(k, l) = T(k, l)` whenever the grade of $`l` is positive and the grade of $`k` is less than that
of $`l`.

Twisting by the Bessel groups of the source and the target preserves agreement with $`T`. The main
result characterizes the twists of the target that do: for $`w` agreeing with $`T` and $`\gamma` in
the Bessel group of the source, for the constant $`N` of $`T`, the isometries $`\delta` of the
graded Gram matrix of the target, for any constant, such that $`\delta w \gamma` still agrees with
$`T` are exactly the elements of the Bessel group of the target, provided $`c` is a unit when $`s`
is odd.

## Main definitions

* {forward}`TauCeti.AgreesWithStringMap` applied to $`X`, $`X'`, $`s`, $`N`, $`c` and $`w`: $`w`
  agrees with the string map at the entries of negative degree in a column of positive grade.

## Main results

* {forward}`TauCeti.AgreesWithStringMap.mul_mul_apply`: for $`D` and $`G` raising the grade by at
  least $`0`, $`D w G` agrees with $`D T G` at those entries.
* {forward}`TauCeti.AgreesWithStringMap.mul_mul`: twisting by elements of the two Bessel groups
  preserves agreement with the string map.
* {forward}`TauCeti.agreesWithStringMap_mul_mul_iff`: for $`c` a unit when $`s` is odd and $`\gamma`
  in the Bessel group of the source, $`\delta w \gamma` agrees with the string map if and only if
  $`\delta` lies in the Bessel group of the target.

## References

* Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
  [72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
  PBC), file [grh/src/Lib/Weil/Periods/BesselIntegral.lean][BesselIntegral], declarations the
  source's criterion for a product to agree with the string map and
  [`New.Grading.exists_gradeOf_succ_isUnit_stringMap`][BesselIntegral-617] (the grade and unit
  facts of the latter are {name}`TauCeti.gradedGrade_inr_castSucc` and
  {name}`TauCeti.isUnit_stringMapCoeff_castSucc` in
  {module}`TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Graded.Basic`), and file
  [grh/src/Lib/Weil/Periods/Grading.lean][Grading], declaration
  [`New.Grading.AgreesWithStringMap`][Grading-354].
  The statements follow these declarations, for matrices over a commutative ring with involution in
  place of adelic matrices in rational coordinates of a grading; the unit hypothesis on $`c`, needed
  only for odd $`s`, replaces the invertibility of the constants of a grading.

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[BesselIntegral]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Weil/Periods/BesselIntegral.lean
[Grading]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Weil/Periods/Grading.lean
[BesselIntegral-617]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Weil/Periods/BesselIntegral.lean#L617
[Grading-354]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Weil/Periods/Grading.lean#L354
-/

public section

open Matrix

namespace TauCeti

section Ring

variable {R : Type*} [Ring R] {X X' : Type*} {s : ℕ} {N c : R}

variable (X X' s N c) in
/-- A matrix {lean}`w` from {lean}`X ⊕ Fin (s + 1)` to {lean}`X' ⊕ Fin s` *agrees with the string
map* if $`w(k, l) = \operatorname{stringMap}(X, X', s, N, c, k, l)` whenever the grade of $`l` is
positive and the grade of $`k` is less than that of $`l`. -/
def AgreesWithStringMap (w : Matrix (X' ⊕ Fin s) (X ⊕ Fin (s + 1)) R) : Prop :=
  ∀ k l, 0 < gradedGrade X (s + 1) l → gradedGrade X' s k < gradedGrade X (s + 1) l →
    w k l = stringMap X X' s N c k l

/-- The defining property of {name}`TauCeti.AgreesWithStringMap`. -/
theorem agreesWithStringMap_iff {w : Matrix (X' ⊕ Fin s) (X ⊕ Fin (s + 1)) R} :
    AgreesWithStringMap X X' s N c w ↔ ∀ k l, 0 < gradedGrade X (s + 1) l →
      gradedGrade X' s k < gradedGrade X (s + 1) l → w k l = stringMap X X' s N c k l :=
  Iff.rfl

/-- The string map agrees with itself. -/
@[simp]
theorem agreesWithStringMap_stringMap :
    AgreesWithStringMap X X' s N c (stringMap X X' s N c) :=
  fun _ _ _ _ ↦ rfl

variable [Fintype X] [Fintype X']

/-- If {lean}`w` agrees with the string map $`T` and {lean}`D`, {lean}`G` raise the grade by at
least $`0`, then $`D w G` agrees with $`D T G` at every entry $`(k, l)` with {lean}`l` of positive
grade and {lean}`k` of grade less than that of {lean}`l`. -/
theorem AgreesWithStringMap.mul_mul_apply {w : Matrix (X' ⊕ Fin s) (X ⊕ Fin (s + 1)) R}
    (hw : AgreesWithStringMap X X' s N c w) {D : Matrix (X' ⊕ Fin s) (X' ⊕ Fin s) R}
    (hD : RaisesDegree (gradedGrade X' s) 0 D) {G : Matrix (X ⊕ Fin (s + 1)) (X ⊕ Fin (s + 1)) R}
    (hG : RaisesDegree (gradedGrade X (s + 1)) 0 G) {k : X' ⊕ Fin s} {l : X ⊕ Fin (s + 1)}
    (hl : 0 < gradedGrade X (s + 1) l) (hkl : gradedGrade X' s k < gradedGrade X (s + 1) l) :
    (D * w * G) k l = (D * stringMap X X' s N c * G) k l := by
  -- Only the columns `z` of `w` of grade at least that of `l` meet `G`, and only the rows `y` of
  -- grade at most that of `k` meet `D`; there `w` agrees with the string map.
  simp only [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rcases lt_or_ge (gradedGrade X (s + 1) z) (gradedGrade X (s + 1) l) with hz | hz
  · rw [hG.apply_eq_zero (by omega), mul_zero, mul_zero]
  congr 1
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rcases lt_or_ge (gradedGrade X' s k) (gradedGrade X' s y) with hy | hy
  · rw [hD.apply_eq_zero (by omega), zero_mul, zero_mul]
  · rw [hw y z (by omega) (by omega)]

end Ring

variable {R : Type*} [CommRing R] [StarRing R] {X X' : Type*} [Fintype X] [DecidableEq X]
  [Fintype X'] [DecidableEq X'] {s : ℕ} {N c : R}

/-- If {lean}`w` agrees with the string map, {lean}`γ` lies in the Bessel group of the source for
the constant {lean}`N` of the string map, and {lean}`δ` in the Bessel group of the target for any
constant, then $`\delta w \gamma` agrees with the string map. -/
theorem AgreesWithStringMap.mul_mul {w : Matrix (X' ⊕ Fin s) (X ⊕ Fin (s + 1)) R}
    (hw : AgreesWithStringMap X X' s N c w) {γ : unitaryGroupOf (gradedGram X (s + 1) N)}
    (hγ : γ ∈ gradedBesselGroup X (s + 1) N) {N' : R} {δ : unitaryGroupOf (gradedGram X' s N')}
    (hδ : δ ∈ gradedBesselGroup X' s N') :
    AgreesWithStringMap X X' s N c
      (((δ : GL (X' ⊕ Fin s) R) : Matrix (X' ⊕ Fin s) (X' ⊕ Fin s) R) * w *
        ((γ : GL (X ⊕ Fin (s + 1)) R) : Matrix (X ⊕ Fin (s + 1)) (X ⊕ Fin (s + 1)) R)) :=
  fun k l hl hkl ↦ by
    -- Elements of the Bessel groups raise the grade by at least `0`, so `δ w γ` agrees with
    -- `δ T γ`, and `δ T γ - T` has degree at least `0`.
    rw [hw.mul_mul_apply (raisesDegree_of_mem_gradedBesselGroup hδ)
      (raisesDegree_of_mem_gradedBesselGroup hγ) hl hkl, ← sub_eq_zero, ← Matrix.sub_apply]
    exact mul_stringMap_mul_sub_stringMap_apply_eq_zero c hγ hδ hkl

/-- Let {lean}`w` agree with the string map from {lean}`X ⊕ Fin (s + 1)` to {lean}`X' ⊕ Fin s`,
where {lean}`c` is a unit if {lean}`s` is odd, and let {lean}`γ` lie in the Bessel group of the
source for the constant {lean}`N` of the string map. For an isometry {lean}`δ` of the graded Gram
matrix of the target, for any constant, $`\delta w \gamma` agrees with the string map if and only if
{lean}`δ` lies in the Bessel group of the target. -/
theorem agreesWithStringMap_mul_mul_iff (hc : Odd s → IsUnit c)
    {w : Matrix (X' ⊕ Fin s) (X ⊕ Fin (s + 1)) R} (hw : AgreesWithStringMap X X' s N c w)
    {γ : unitaryGroupOf (gradedGram X (s + 1) N)} (hγ : γ ∈ gradedBesselGroup X (s + 1) N)
    {N' : R} (δ : unitaryGroupOf (gradedGram X' s N')) :
    AgreesWithStringMap X X' s N c
      (((δ : GL (X' ⊕ Fin s) R) : Matrix (X' ⊕ Fin s) (X' ⊕ Fin s) R) * w *
        ((γ : GL (X ⊕ Fin (s + 1)) R) : Matrix (X ⊕ Fin (s + 1)) (X ⊕ Fin (s + 1)) R)) ↔
      δ ∈ gradedBesselGroup X' s N' := by
  refine ⟨fun hδ ↦ ?_, hw.mul_mul hγ⟩
  have h1 : AgreesWithStringMap X X' s N c
      (w * ((γ : GL (X ⊕ Fin (s + 1)) R) : Matrix (X ⊕ Fin (s + 1)) (X ⊕ Fin (s + 1)) R)) := by
    simpa using hw.mul_mul hγ (one_mem (gradedBesselGroup X' s N'))
  rw [mem_gradedBesselGroup_iff]
  intro i b
  -- The entry `(i, e_b)` of `δ - 1` vanishes, by downward induction on the grade of `e_b`: the
  -- entry `(i, e_b)` of `(δ - 1) (w γ)` at the source column `e_b`, one grade above, is `0`, and by
  -- induction it is the entry `(i, e_b)` of `δ - 1` times `T (e_b, e_b)`, which is `1` or `c`.
  induction b using WellFoundedLT.induction generalizing i with
  | _ b ih =>
  intro hb hib
  rw [← sub_eq_zero, ← Matrix.sub_apply]
  -- The column `e_b` of the source, one grade higher, is sent by `T` to a unit times `e_b`.
  have hgr := gradedGrade_inr_castSucc X X' b
  have ha : 0 < gradedGrade X (s + 1) (.inr b.castSucc) := by omega
  have key : ((((δ : GL (X' ⊕ Fin s) R) : Matrix (X' ⊕ Fin s) (X' ⊕ Fin s) R) - 1) *
      (w * ((γ : GL (X ⊕ Fin (s + 1)) R) : Matrix (X ⊕ Fin (s + 1)) (X ⊕ Fin (s + 1)) R)) :
        Matrix (X' ⊕ Fin s) (X ⊕ Fin (s + 1)) R) i (.inr b.castSucc) = 0 := by
    have hia : gradedGrade X' s i < gradedGrade X (s + 1) (.inr b.castSucc) := by omega
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply, ← Matrix.mul_assoc, hδ i _ ha hia,
      h1 i _ ha hia, sub_self]
  rw [Matrix.mul_apply, Fintype.sum_eq_single (.inr b)] at key
  · rw [h1 _ _ ha (by omega)] at key
    simp only [stringMap_inr_inr, ↓reduceIte] at key
    exact (isUnit_stringMapCoeff_castSucc hc hb).mul_left_eq_zero.mp key
  -- The rows of higher grade vanish by induction; in the others `w γ` agrees with `T`, which
  -- has a single entry in the column `e_b`.
  intro l hl
  rcases lt_or_ge (gradedGrade X' s (.inr b)) (gradedGrade X' s l) with hlt | hle
  · obtain x | b' := l
    · rw [gradedGrade_inl] at hlt
      omega
    rw [Matrix.sub_apply, ih b' (gradedGrade_inr_lt_iff.mp hlt) i (by omega) (by omega), sub_self,
      zero_mul]
  · rw [h1 l _ ha (by omega)]
    obtain x | b' := l
    · rw [stringMap_inl, mul_zero]
    rw [stringMap_apply_eq_zero_of_ne N c, mul_zero]
    have hbb : (b' : ℕ) ≠ b := fun h ↦ hl (congrArg Sum.inr (Fin.ext h))
    simp only [gradedGrade_inr, Fin.val_castSucc]
    omega

end TauCeti
