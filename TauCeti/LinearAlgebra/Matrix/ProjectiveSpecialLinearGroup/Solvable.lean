/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Solvable
public import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.LinearAlgebra.Projectivization.Action
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import scripts.DocRoles

set_option doc.verso true

/-!
# Solvability of $`\operatorname{PSL}(n, R)`

$`\operatorname{PSL}(n, R)` is the quotient of $`\operatorname{SL}(n, R)` by its abelian center, so
$`\operatorname{PSL}(n, R)` is solvable if and only if $`\operatorname{SL}(n, R)` is solvable
({forward}`TauCeti.Matrix.ProjectiveSpecialLinearGroup.isSolvable_iff`).

Over a finite field $`F` with at most three elements ($`\mathbb{F}_2` or $`\mathbb{F}_3`), the
projective line $`\mathbb{P}^1(F)` has at most four points, so $`\operatorname{PSL}_2(F)` embeds
faithfully into a solvable symmetric group and is solvable
({forward}`TauCeti.Matrix.ProjectiveSpecialLinearGroup.isSolvable_fin_two_of_natCard_le_three`).
-/

public section

open scoped LinearAlgebra.Projectivization MatrixGroups

namespace TauCeti.Matrix.ProjectiveSpecialLinearGroup

/-- Since $`\operatorname{PSL}(n, R)` is the quotient of $`\operatorname{SL}(n, R)` by its abelian
center, $`\operatorname{PSL}(n, R)` is solvable if and only if $`\operatorname{SL}(n, R)` is
solvable. -/
theorem isSolvable_iff (n : Type*) [Fintype n] [DecidableEq n] (R : Type*) [CommRing R] :
    Group.IsSolvable (_root_.Matrix.ProjectiveSpecialLinearGroup n R) ↔
      Group.IsSolvable (_root_.Matrix.SpecialLinearGroup n R) :=
  ⟨fun _ ↦ Group.isSolvable_of_subgroup_quotient
    (Subgroup.center (_root_.Matrix.SpecialLinearGroup n R)), fun _ ↦ inferInstance⟩

/-- Over a finite field {lean}`F` with {lean}`Nat.card F ≤ 3`, $`\operatorname{PSL}_2(F)` is
solvable. -/
theorem isSolvable_fin_two_of_natCard_le_three (F : Type*) [Field F] [Finite F]
    (hF : Nat.card F ≤ 3) : Group.IsSolvable PSL(2, F) := by
  have hcard : Nat.card (ℙ F (Fin 2 → F)) ≤ 4 := by
    rw [Projectivization.card_of_finrank_two F (Fin 2 → F) (Module.finrank_fin_fun F)]; omega
  have : Group.IsSolvable (Equiv.Perm (ℙ F (Fin 2 → F))) := Equiv.Perm.isSolvable hcard
  exact Group.isSolvable_of_isSolvable_injective
    (f := MulAction.toPermHom PSL(2, F) (ℙ F (Fin 2 → F)))
    fun _ _ h ↦ eq_of_smul_eq_smul fun p ↦ Equiv.ext_iff.mp h p

end TauCeti.Matrix.ProjectiveSpecialLinearGroup
