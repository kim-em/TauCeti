/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
import Mathlib.GroupTheory.IsPerfect
import TauCeti.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup.Solvable
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Perfect
import scripts.DocRoles

set_option doc.verso true

/-!
# Solvability and nonnilpotence of $`\operatorname{SL}_2` and $`\operatorname{PSL}_2`

If a field contains an element $`a` with $`a \ne 0` and $`a^2 \ne 1`, then $`\operatorname{SL}_2` is
nonsolvable. It is therefore also not nilpotent. In particular, these statements hold over every
infinite field. Conversely, over a finite field $`F` with at most three elements ($`\mathbb{F}_2` or
$`\mathbb{F}_3`), $`\operatorname{PSL}_2(F)` is solvable
({name}`TauCeti.Matrix.ProjectiveSpecialLinearGroup.isSolvable_fin_two_of_natCard_le_three`), hence
so is its central extension $`\operatorname{SL}_2(F)`. Thus $`\operatorname{SL}_2(F)` (equivalently
$`\operatorname{PSL}_2(F)`) is solvable if and only if $`F` is finite and
{forward_lean}`Nat.card F ≤ 3`.

## Main declarations

* {forward}`TauCeti.Matrix.SpecialLinearGroup.not_isSolvable_fin_two`: $`\operatorname{SL}_2` is not
  solvable when the field contains an element outside the roots of $`X \cdot (X^2 - 1)`.
* {forward}`TauCeti.Matrix.SpecialLinearGroup.not_isSolvable_fin_two_of_infinite`: the
  infinite-field specialization.
* {forward}`TauCeti.Matrix.SpecialLinearGroup.not_isNilpotent_fin_two`: the corresponding
  nonnilpotence statement.
* {forward}`TauCeti.Matrix.SpecialLinearGroup.not_isNilpotent_fin_two_of_infinite`: its
  infinite-field specialization.
* {forward}`TauCeti.Matrix.SpecialLinearGroup.isSolvable_fin_two_of_natCard_le_three`:
  $`\operatorname{SL}_2(F)` is solvable when $`F` is finite with {forward_lean}`Nat.card F ≤ 3`.
* {forward}`TauCeti.Matrix.SpecialLinearGroup.isSolvable_fin_two_iff` and
  {forward}`TauCeti.Matrix.ProjectiveSpecialLinearGroup.isSolvable_fin_two_iff`:
  $`\operatorname{SL}_2(F)` and $`\operatorname{PSL}_2(F)` are solvable if and only if $`F` is
  finite and {forward_lean}`Nat.card F ≤ 3`.

## References

* E. Artin, _Geometric Algebra_, Interscience, 1957, Chapter IV, §9 (solvability of
  $`\operatorname{PSL}_2(\mathbb{F}_2)`, $`\operatorname{PSL}_2(\mathbb{F}_3)` and nonsolvability
  for $`|F| \ge 4`).
* Mathlib, {module}`Mathlib.GroupTheory.IsPerfect`, for nonsolvability of nontrivial perfect groups.
* Mathlib, {module}`Mathlib.GroupTheory.Nilpotent`, for solvability of nilpotent groups.
-/

public section

open scoped MatrixGroups

namespace TauCeti.Matrix.SpecialLinearGroup

/-- A perfect $`\operatorname{SL}_2(F)` is not solvable, since it is nontrivial. -/
private theorem not_isSolvable_fin_two_of_isPerfect (F : Type*) [Field F]
    [Group.IsPerfect SL(2, F)] : ¬ Group.IsSolvable SL(2, F) := by
  -- The transvection with off-diagonal entry `1` witnesses that `SL₂(F)` is nontrivial.
  have : Nontrivial SL(2, F) := ⟨Matrix.SpecialLinearGroup.transvection zero_ne_one 1, 1,
    fun h ↦ by simpa [Matrix.SpecialLinearGroup.transvection_coe] using congr(($h).val 0 1)⟩
  exact Group.IsPerfect.not_isSolvable _

/-- The special linear group $`\operatorname{SL}_2(F)` is not solvable if {lean}`F` contains a
nonzero element whose square is not one. -/
theorem not_isSolvable_fin_two (F : Type*) [Field F]
    (hF : ∃ a : F, a ≠ 0 ∧ a ^ 2 ≠ 1) : ¬ Group.IsSolvable SL(2, F) := by
  obtain ⟨a, ha0, ha1⟩ := hF
  have : Group.IsPerfect SL(2, F) := ⟨Matrix.SL2.commutator_eq_top ha0 ha1⟩
  exact not_isSolvable_fin_two_of_isPerfect F

/-- The special linear group $`\operatorname{SL}_2` over an infinite field is not solvable. -/
theorem not_isSolvable_fin_two_of_infinite (F : Type*) [Field F] [Infinite F] :
    ¬ Group.IsSolvable SL(2, F) :=
  not_isSolvable_fin_two_of_isPerfect F

/-- The special linear group $`\operatorname{SL}_2(F)` is not nilpotent if {lean}`F` contains a
nonzero element whose square is not one. -/
theorem not_isNilpotent_fin_two (F : Type*) [Field F]
    (hF : ∃ a : F, a ≠ 0 ∧ a ^ 2 ≠ 1) : ¬ Group.IsNilpotent SL(2, F) := by
  intro h
  exact not_isSolvable_fin_two F hF (Group.IsNilpotent.to_isSolvable (h := h))

/-- The special linear group $`\operatorname{SL}_2` over an infinite field is not nilpotent. -/
theorem not_isNilpotent_fin_two_of_infinite (F : Type*) [Field F] [Infinite F] :
    ¬ Group.IsNilpotent SL(2, F) := by
  intro h
  exact not_isSolvable_fin_two_of_infinite F (Group.IsNilpotent.to_isSolvable (h := h))

/-- Over a finite field {lean}`F` with at most three elements ($`\mathbb{F}_2` or $`\mathbb{F}_3`),
$`\operatorname{SL}_2(F)` is solvable. -/
theorem isSolvable_fin_two_of_natCard_le_three (F : Type*) [Field F] [Finite F]
    (hF : Nat.card F ≤ 3) : Group.IsSolvable SL(2, F) :=
  (ProjectiveSpecialLinearGroup.isSolvable_iff (Fin 2) F).mp
    (ProjectiveSpecialLinearGroup.isSolvable_fin_two_of_natCard_le_three F hF)

/-- *Characterization of solvability of $`\operatorname{SL}_2` over fields*:
$`\operatorname{SL}_2(F)` is solvable if and only if {lean}`F` is finite and has at most three
elements. -/
theorem isSolvable_fin_two_iff (F : Type*) [Field F] :
    Group.IsSolvable SL(2, F) ↔ Finite F ∧ Nat.card F ≤ 3 := by
  refine ⟨fun hS ↦ ?_, fun ⟨_, hle⟩ ↦ isSolvable_fin_two_of_natCard_le_three F hle⟩
  have hFin : Finite F :=
    not_infinite_iff_finite.mp fun _ ↦ not_isSolvable_fin_two_of_infinite F hS
  refine ⟨hFin, by_contra fun hgt ↦ ?_⟩
  classical
  cases nonempty_fintype F
  have hcard3 : ({0, 1, -1} : Finset F).card ≤ 3 := by
    grw [Finset.card_insert_le, Finset.card_insert_le]; simp
  have hlt : ({0, 1, -1} : Finset F).card < (Finset.univ : Finset F).card := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card]; omega
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
  exact not_isSolvable_fin_two F ⟨a, ha.1, sq_ne_one_iff.mpr ha.2⟩ hS

end TauCeti.Matrix.SpecialLinearGroup

namespace TauCeti.Matrix.ProjectiveSpecialLinearGroup

/-- *Characterization of solvability of $`\operatorname{PSL}_2` over fields*:
$`\operatorname{PSL}_2(F)` is solvable if and only if {lean}`F` is finite and has at most three
elements. -/
theorem isSolvable_fin_two_iff (F : Type*) [Field F] :
    Group.IsSolvable PSL(2, F) ↔ Finite F ∧ Nat.card F ≤ 3 :=
  (isSolvable_iff (Fin 2) F).trans (SpecialLinearGroup.isSolvable_fin_two_iff F)

end TauCeti.Matrix.ProjectiveSpecialLinearGroup
