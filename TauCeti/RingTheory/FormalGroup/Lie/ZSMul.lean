/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.FormalGroup.Lie.End
public import TauCeti.RingTheory.FormalGroup.ZSMul
import TauCeti.Data.Fin.VecNotation
import scripts.DocRoles

set_option doc.verso true

/-!
# Integer multiplication on the formal Lie group of a formal group law

A commutative one-dimensional formal group law $`F` gives the dimension-one formal Lie group
{name}`FormalGroup.toFormalLieGroup` of $`F`, whose endomorphism ring contains the
multiplication-by-$`n` endomorphisms $`[n]` for every integer $`n`. Its single coordinate series is
a series in one variable, and this file identifies it with the one-variable multiplication series of
$`F`: $`[n]` is $`[n]_F =` {name}`FormalGroup.zsmulSeries` of $`F` at $`n`, and
{name}`FormalGroup.nsmulSeries` of $`F` at $`n` for natural $`n`. Along the way the formal inverse
of {name}`FormalGroup.toFormalLieGroup` of $`F` is identified with the one-variable formal inverse
{name}`FormalGroup.addInvX` of $`F`, which $`[-1]` is.

## Main results

* {forward}`FormalGroup.toFormalLieGroup_addInvX`: the formal inverse of
  {name}`FormalGroup.toFormalLieGroup` of $`F` is {name}`FormalGroup.addInvX` of $`F`.
* {forward}`FormalGroup.toPowerSeries_natCast_toFormalLieGroup`: the coordinate of $`[n]` is
  {name}`FormalGroup.nsmulSeries` of $`F` at $`n`, for a natural number $`n`.
* {forward}`FormalGroup.toPowerSeries_intCast_toFormalLieGroup`: the coordinate of $`[n]` is
  {name}`FormalGroup.zsmulSeries` of $`F` at $`n`, for an integer $`n`.

## References

* J. Stix, _A course on finite flat group schemes and p-divisible groups_ (2012), §10.2.2, p. 59.
-/

public section

open MvPowerSeries TauCeti

namespace FormalGroup

variable {R : Type*} [CommRing R] (F : FormalGroup R) [F.IsComm]

omit [F.IsComm] in
/-- Viewing $`F(a, b)` in a single variable {lean}`i` evaluates {lean}`F` at {lean}`a` and {lean}`b`
viewed in {lean}`i`. -/
private theorem toMvPowerSeries_subst_pair {σ : Type*} (i : σ) {a b : PowerSeries R}
    (hab : HasSubst ![a, b]) :
    PowerSeries.toMvPowerSeries i (F.toPowerSeries.subst ![a, b] : PowerSeries R) =
      F.toPowerSeries.subst ![PowerSeries.toMvPowerSeries i a, PowerSeries.toMvPowerSeries i b] :=
  (PowerSeries.toMvPowerSeries_subst i _ hab).trans
    (congrArg (F.toPowerSeries.subst ·) (Matrix.comp_vec2 _ a b))

/-- The formal inverse of the dimension-one formal Lie group {lean}`F.toFormalLieGroup` is the
one-variable formal inverse {lean}`F.addInvX` in its single variable. -/
@[simp]
theorem toFormalLieGroup_addInvX (i : Fin F.toFormalLieGroup.dimension) :
    F.toFormalLieGroup.addInvX i = F.addInvX.toMvPowerSeries i := by
  have hg := HasSubst.toMvPowerSeries (σ := Fin F.toFormalLieGroup.dimension)
    F.constantCoeff_addInvX
  -- `F(X, ι(X)) = 0` in one variable, viewed in the single variable of `F.toFormalLieGroup`.
  refine (congrFun ((F.toFormalLieGroup.eq_addInvX_iff_subst_right_eq_zero hg).mpr
    fun j ↦ ?_) i).symm
  rw [toFormalLieGroup_law_subst _ _ (HasSubst.X.sumElim hg), Sum.elim_inl, Sum.elim_inr,
    ← PowerSeries.toMvPowerSeries_X, ← toMvPowerSeries_subst_pair F _
      (hasSubst_finTwo PowerSeries.HasSubst.X' F.hasSubst_addInvX),
    subst_X_addInvX_eq_zero, map_zero]

/-- *Dimension-one comparison.* The multiplication-by-{lean}`n` endomorphism of the formal Lie group
{lean}`F.toFormalLieGroup` is the series $`[n]_F =` {lean}`F.nsmulSeries n` in its single variable.
-/
@[simp]
theorem toPowerSeries_natCast_toFormalLieGroup (n : ℕ) (i : Fin F.toFormalLieGroup.dimension) :
    (n : F.toFormalLieGroup.End).toPowerSeries i = (F.nsmulSeries n).toMvPowerSeries i := by
  have hi : i = ⟨0, by simp⟩ := Fin.ext (Nat.lt_one_iff.mp (by simpa using i.isLt))
  subst hi
  induction n with
  | zero => simp
  | succ n ih =>
    -- `[n + 1] = F([n](X), X)` on both sides.
    simp only [FormalLieGroup.End.toPowerSeries_natCast_succ]
    rw [toFormalLieGroup_law_subst _ _ ((FormalLieGroup.Hom.hasSubst _).sumElim HasSubst.X),
      nsmulSeries_succ, toMvPowerSeries_subst_pair F _ (F.hasSubst_nsmulSeries_X n),
      Sum.elim_inl, Sum.elim_inr, ih, PowerSeries.toMvPowerSeries_X]

/-- *Dimension-one comparison.* The multiplication-by-{lean}`n` endomorphism of the formal Lie group
{lean}`F.toFormalLieGroup` is the series $`[n]_F =` {name}`FormalGroup.zsmulSeries` of $`F` at $`n`
in its single variable, for an integer {lean}`n`. -/
@[simp]
theorem toPowerSeries_intCast_toFormalLieGroup (n : ℤ) (i : Fin F.toFormalLieGroup.dimension) :
    (n : F.toFormalLieGroup.End).toPowerSeries i = (F.zsmulSeries n).toMvPowerSeries i := by
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · rw [Int.cast_natCast, zsmulSeries_natCast, toPowerSeries_natCast_toFormalLieGroup]
  · -- `[-k] = ι([k])` on both sides.
    simp only [Int.cast_neg, Int.cast_natCast, FormalLieGroup.Hom.toPowerSeries_neg]
    rw [toFormalLieGroup_addInvX, PowerSeries.subst_toMvPowerSeries (FormalLieGroup.Hom.hasSubst _),
      toPowerSeries_natCast_toFormalLieGroup, zsmulSeries_neg, zsmulSeries_natCast,
      PowerSeries.subst, PowerSeries.subst,
      PowerSeries.toMvPowerSeries_subst _ _
        (PowerSeries.HasSubst.of_constantCoeff_zero (F.constantCoeff_nsmulSeries k)).const]

end FormalGroup
