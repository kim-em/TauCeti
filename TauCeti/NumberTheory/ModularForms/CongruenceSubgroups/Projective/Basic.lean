/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Projective
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic
import TauCeti.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup.FinTwo
import scripts.DocRoles

set_option doc.verso true

/-!
# The projective images of $`\Gamma_0(N)` and $`\Gamma(N)`

The compactified modular curve is a quotient by a subgroup of $`\operatorname{PSL}_2(\mathbb{Z})`,
while congruence subgroups are defined inside $`\operatorname{SL}_2(\mathbb{Z})`. Since
$`\Gamma_0(N)` contains the center $`\{\pm I\}`, passing to its projective image does not change its
index, and lifting that image back to $`\operatorname{SL}_2(\mathbb{Z})` recovers $`\Gamma_0(N)`.
This identifies the arithmetic index with the degree input used by the compactified quotient map.

This module provides the subgroup-image definitions
{forward (full := TauCeti.CongruenceSubgroup.Gamma0Projective)}`Gamma0Projective` and
{forward (full := TauCeti.CongruenceSubgroup.GammaProjective)}`GammaProjective` along with
membership, lift, and antitonicity lemmas. Finite-quotient identifications and index formulas for
{forward (full := TauCeti.CongruenceSubgroup.GammaProjective)}`GammaProjective` live in
{module -checked}`TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Projective.Principal`.

## References

* Fred Diamond and Jerry Shurman, _A First Course in Modular Forms_, Graduate Texts in
  Mathematics 228, Springer, 2005, §1.2 (the index of $`\Gamma(N)` and of $`\pm\Gamma(N)`).
-/

public section

open scoped MatrixGroups

namespace TauCeti.CongruenceSubgroup

/-- The image of $`\Gamma_0(N)` in $`\operatorname{PSL}_2(\mathbb{Z})`, the group acting effectively
on the upper half-plane. -/
def Gamma0Projective (N : ℕ) : Subgroup PSL(2, ℤ) :=
  (CongruenceSubgroup.Gamma0 N).map
    (QuotientGroup.mk' (Subgroup.center SL(2, ℤ)))

/-- The projective image is the image under the quotient map by the center. -/
theorem Gamma0Projective_def (N : ℕ) :
    Gamma0Projective N =
      (CongruenceSubgroup.Gamma0 N).map
        (QuotientGroup.mk' (Subgroup.center SL(2, ℤ))) := (rfl)

/-- The center of $`\operatorname{SL}_2(\mathbb{Z})` is contained in every congruence subgroup
$`\Gamma_0(N)`. -/
theorem center_le_Gamma0 (N : ℕ) :
    Subgroup.center SL(2, ℤ) ≤ CongruenceSubgroup.Gamma0 N :=
  Matrix.SpecialLinearGroup.center_le_iff_neg_one_mem.mpr CongruenceSubgroup.neg_one_mem_Gamma0

/-- Membership of the image of a matrix in $`\Gamma_0(N)` is unchanged by projectivization. -/
@[simp]
theorem mem_Gamma0Projective_mk (N : ℕ) (A : SL(2, ℤ)) :
    (↑A : PSL(2, ℤ)) ∈ Gamma0Projective N ↔
      A ∈ CongruenceSubgroup.Gamma0 N := by
  rw [Gamma0Projective_def, Subgroup.mem_map]
  constructor
  · rintro ⟨B, hB, hBA⟩
    obtain ⟨C, hC, hBC⟩ := (QuotientGroup.mk'_eq_mk' (Subgroup.center SL(2, ℤ))).mp hBA
    rw [← hBC]
    exact mul_mem hB (center_le_Gamma0 N hC)
  · intro hA
    exact ⟨A, hA, rfl⟩

/-- The parabolic subgroup $`\langle T\rangle` lies in {lean}`Gamma0Projective N` for every level
{lean}`N`. -/
theorem zpowers_T_le_Gamma0Projective (N : ℕ) :
    Subgroup.zpowers (ModularGroup.T : PSL(2, ℤ)) ≤ Gamma0Projective N := by
  rw [Subgroup.zpowers_le, mem_Gamma0Projective_mk,
    CongruenceSubgroup.mem_Gamma0_iff_dvd]
  simp [ModularGroup.coe_T]

/-- The projective image of $`\Gamma_0(N)` has the same index as $`\Gamma_0(N)`: the quotient map's
kernel, the center of $`\operatorname{SL}_2(\mathbb{Z})`, is already contained in $`\Gamma_0(N)`. -/
theorem Gamma0Projective_index (N : ℕ) :
    (Gamma0Projective N).index = (CongruenceSubgroup.Gamma0 N).index :=
  Matrix.SpecialLinearGroup.index_map_mk'_of_neg_one_mem CongruenceSubgroup.neg_one_mem_Gamma0

instance instFiniteIndexGamma0Projective (N : ℕ) [NeZero N] : (Gamma0Projective N).FiniteIndex :=
  Gamma0Projective_def N ▸
    Subgroup.finiteIndex_map_mk' (CongruenceSubgroup.Gamma0 N) (Subgroup.center SL(2, ℤ))

/-- The lift of the projective image of $`\Gamma_0(N)` to $`\operatorname{SL}_2(\mathbb{Z})` is
$`\Gamma_0(N)`, which contains $`-I`. -/
@[simp]
theorem liftSL_Gamma0Projective (N : ℕ) :
    (Gamma0Projective N).liftSL = CongruenceSubgroup.Gamma0 N :=
  Matrix.SpecialLinearGroup.liftSL_map_of_neg_one_mem CongruenceSubgroup.neg_one_mem_Gamma0

/-! ### The projective principal congruence subgroup {forward_lean}`GammaProjective N` -/

/-- The projective principal congruence subgroup
$`\operatorname{GammaProjective}(N) \le \operatorname{PSL}_2(\mathbb{Z})`: the image of $`\Gamma(N)`
under the projection group homomorphism from $`\operatorname{SL}_2(\mathbb{Z})` to
$`\operatorname{PSL}_2(\mathbb{Z})`. -/
def GammaProjective (N : ℕ) : Subgroup PSL(2, ℤ) :=
  (CongruenceSubgroup.Gamma N).map
    (QuotientGroup.mk' (Subgroup.center SL(2, ℤ)))

/-- The projective principal congruence subgroup is the image of $`\Gamma(N)` under the quotient map
by the center of $`\operatorname{SL}_2(\mathbb{Z})`. -/
theorem GammaProjective_def (N : ℕ) :
    GammaProjective N =
      (CongruenceSubgroup.Gamma N).map
        (QuotientGroup.mk' (Subgroup.center SL(2, ℤ))) := (rfl)

/-- A matrix's class in $`\operatorname{PSL}_2(\mathbb{Z})` belongs to {lean}`GammaProjective N` if
and only if either the matrix or its negation belongs to $`\Gamma(N)`. -/
@[simp]
theorem mem_GammaProjective_mk (N : ℕ) (A : SL(2, ℤ)) :
    (↑A : PSL(2, ℤ)) ∈ GammaProjective N ↔
      A ∈ CongruenceSubgroup.Gamma N ∨ -A ∈ CongruenceSubgroup.Gamma N := by
  rw [GammaProjective_def, Subgroup.mem_map]
  constructor
  · rintro ⟨B, hB, hBA⟩
    obtain ⟨C, hC, rfl⟩ := (QuotientGroup.mk'_eq_mk' (Subgroup.center SL(2, ℤ))).mp hBA
    rcases Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one.mp hC with rfl | rfl
    · exact Or.inl (by simpa using hB)
    · exact Or.inr (by simpa using hB)
  · rintro (hA | hA)
    · exact ⟨A, hA, rfl⟩
    · exact ⟨-A, hA, Matrix.ProjectiveSpecialLinearGroup.mk_neg A⟩

/-- The projective translation has exact period {lean}`N` modulo principal level {lean}`N`,
including infinite order at level zero. -/
@[simp]
theorem coe_T_pow_mem_GammaProjective_iff (N m : ℕ) :
    (ModularGroup.T : PSL(2, ℤ)) ^ m ∈ GammaProjective N ↔ N ∣ m := by
  rw [← QuotientGroup.mk_pow, mem_GammaProjective_mk, CongruenceSubgroup.mem_Gamma_iff_dvd,
    CongruenceSubgroup.mem_Gamma_iff_dvd]
  have hT : ((ModularGroup.T ^ m : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
      !![1, (m : ℤ); 0, 1] := by
    rw [← zpow_natCast, ModularGroup.coe_T_zpow]
  simp [hT, Int.natCast_dvd_natCast]
  tauto

instance GammaProjective_normal (N : ℕ) : (GammaProjective N).Normal :=
  (CongruenceSubgroup.Gamma_normal N).map _ (QuotientGroup.mk'_surjective _)

instance instFiniteIndexGammaProjective (N : ℕ) [NeZero N] : (GammaProjective N).FiniteIndex :=
  GammaProjective_def N ▸
    Subgroup.finiteIndex_map_mk' (CongruenceSubgroup.Gamma N) (Subgroup.center SL(2, ℤ))

/-- Lifting {lean}`GammaProjective N` back to $`\operatorname{SL}_2(\mathbb{Z})` adjoins the center
$`\{\pm I\}`, yielding $`\pm\Gamma(N)`. -/
@[simp]
theorem liftSL_GammaProjective (N : ℕ) :
    (GammaProjective N).liftSL = (CongruenceSubgroup.Gamma N).withCenter :=
  Subgroup.liftSL_map (CongruenceSubgroup.Gamma N)

/-- {lean}`GammaProjective N ≤ Γ` in $`\operatorname{PSL}_2(\mathbb{Z})` if and only if
{lean}`CongruenceSubgroup.Gamma N ≤ Γ.liftSL` in $`\operatorname{SL}_2(\mathbb{Z})`. -/
theorem GammaProjective_le_iff {N : ℕ} {Γ : Subgroup PSL(2, ℤ)} :
    GammaProjective N ≤ Γ ↔ CongruenceSubgroup.Gamma N ≤ Γ.liftSL := by
  rw [GammaProjective_def, Subgroup.liftSL_def]
  exact Subgroup.map_le_iff_le_comap

/-- {name}`GammaProjective` is antitone in the level: {lean}`GammaProjective N ≤ GammaProjective M`
whenever $`M \mid N`. -/
theorem GammaProjective_le_GammaProjective_of_dvd {M N : ℕ} (h : M ∣ N) :
    GammaProjective N ≤ GammaProjective M :=
  Subgroup.map_mono (CongruenceSubgroup.Gamma_le_Gamma_of_dvd h)

end TauCeti.CongruenceSubgroup
