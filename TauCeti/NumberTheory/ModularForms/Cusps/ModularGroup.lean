/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.Cusps
public import TauCeti.Topology.Compactification.OnePoint.ProjectiveLine
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic
import TauCeti.NumberTheory.Modular.ConjugateTranslation
import scripts.DocRoles

set_option doc.verso true

/-!
# Modular-group action on cusps

The standard generators $`S` and $`T` of the modular group, and their product $`T \cdot S`, act on
the projective line {forward_lean}`OnePoint K` over a field $`K` by Möbius transformations. For
$`K = \mathbb{Q}` these evaluations describe the edges in the Manin-symbol relations.

The center $`\pm1` of $`\operatorname{SL}(2, \mathbb{Z})` acts trivially, so
$`\operatorname{PSL}(2, \mathbb{Z})` acts on the cusps $`\mathbb{P}^1(\mathbb{Q})`, through
$`\operatorname{PGL}(2, \mathbb{Q})` ({forward}`TauCeti.instMulActionPSLIntOnePointRat`); the class
of $`g \in \operatorname{SL}(2, \mathbb{Z})` acts as $`g`
({forward}`TauCeti.ModularGroup.pslMk_smul_onePoint`). The stabilizer of $`\infty` is
$`\langle T\rangle` ({forward}`TauCeti.ModularGroup.stabilizer_infty`): an integral matrix fixing
$`\infty` has lower-left entry $`0`, so it is $`\pm T^n`
({name}`TauCeti.ModularGroup.exists_coe_eq_T_zpow_of_c_eq_zero`). So two elements of
$`\operatorname{PSL}(2, \mathbb{Z})` send $`\infty` to the same cusp exactly when they differ by a
power of $`T` on the right ({forward}`TauCeti.ModularGroup.smul_infty_eq_smul_infty_iff`).
-/

public section

open Matrix Matrix.GeneralLinearGroup Matrix.SpecialLinearGroup ModularGroup OnePoint
open scoped MatrixGroups

namespace TauCeti

variable {K : Type*} [Field K] [DecidableEq K]

/-- {name}`S` sends $`\infty` to $`0` under the Möbius action. -/
@[simp]
theorem mapGL_S_smul_infty : mapGL K S • (∞ : OnePoint K) = (0 : K) := by
  simp [smul_infty_eq_ite]

/-- {name}`S` sends $`0` to $`\infty` under the Möbius action. -/
@[simp]
theorem mapGL_S_smul_zero : mapGL K S • ((0 : K) : OnePoint K) = ∞ := by
  simp [smul_some_eq_ite]

/-- {name}`T` fixes $`\infty` under the Möbius action. -/
@[simp]
theorem mapGL_T_smul_infty : mapGL K T • (∞ : OnePoint K) = ∞ := by
  simp [smul_infty_eq_ite]

/-- {name}`T` translates an affine point by one. -/
@[simp]
theorem mapGL_T_smul_coe (k : K) :
    mapGL K T • (k : OnePoint K) = ((k + 1 : K) : OnePoint K) := by
  simp [smul_some_eq_ite]

/-- $`T^m` fixes $`\infty` under the Möbius action. -/
@[simp]
theorem mapGL_T_zpow_smul_infty (m : ℤ) : mapGL K T ^ m • (∞ : OnePoint K) = ∞ := by
  rw [← map_zpow]
  simp [-map_zpow, smul_infty_eq_ite, coe_T_zpow]

/-- $`T^m` translates an affine point by {lean}`m`. -/
@[simp]
theorem mapGL_T_zpow_smul_coe (m : ℤ) (k : K) :
    mapGL K T ^ m • (k : OnePoint K) = ((k + m : K) : OnePoint K) := by
  rw [← map_zpow]
  simp [-map_zpow, smul_some_eq_ite, coe_T_zpow]

/-- $`T \cdot S` sends $`\infty` to $`1`. -/
@[simp]
theorem mapGL_T_mul_S_smul_infty :
    (mapGL K T * mapGL K S) • (∞ : OnePoint K) = (1 : K) := by
  simp [mul_smul]

/-- $`T \cdot S` sends $`0` to $`\infty`. -/
@[simp]
theorem mapGL_T_mul_S_smul_zero :
    (mapGL K T * mapGL K S) • ((0 : K) : OnePoint K) = ∞ := by
  simp [mul_smul]

/-- $`T \cdot S` sends $`1` to $`0`. -/
@[simp]
theorem mapGL_T_mul_S_smul_one :
    (mapGL K T * mapGL K S) • ((1 : K) : OnePoint K) = (0 : K) := by
  simp [mul_smul, smul_some_eq_ite]

/-- $`(T \cdot S)^2` sends $`\infty` to $`0`. -/
@[simp]
theorem mapGL_T_mul_S_sq_smul_infty :
    (mapGL K T * mapGL K S) ^ 2 • (∞ : OnePoint K) = (0 : K) := by
  rw [pow_two, mul_smul, mapGL_T_mul_S_smul_infty, mapGL_T_mul_S_smul_one]

/-- $`(T \cdot S)^2` sends $`0` to $`1`. -/
@[simp]
theorem mapGL_T_mul_S_sq_smul_zero :
    (mapGL K T * mapGL K S) ^ 2 • ((0 : K) : OnePoint K) = (1 : K) := by
  rw [pow_two, mul_smul, mapGL_T_mul_S_smul_zero, mapGL_T_mul_S_smul_infty]

section PSL

/-- $`\operatorname{PSL}(2, \mathbb{Z})` acts on the cusps $`\mathbb{P}^1(\mathbb{Q})` by Möbius
transformations: through $`\operatorname{SL}(2, \mathbb{Z}) \to \operatorname{GL}(2, \mathbb{Q})`
and the action of $`\operatorname{PGL}(2, \mathbb{Q})`, which does not see the center $`\pm1` of
$`\operatorname{SL}(2, \mathbb{Z})`. -/
noncomputable instance instMulActionPSLIntOnePointRat : MulAction PSL(2, ℤ) (OnePoint ℚ) :=
  MulAction.compHom _ <| QuotientGroup.lift (Subgroup.center SL(2, ℤ))
    (Matrix.ProjGenLinGroup.mk.comp (mapGL ℚ)) fun g hg ↦ by
      rcases mem_center_iff_eq_one_or_eq_neg_one.1 hg with rfl | rfl
      · simp
      · exact Matrix.ProjGenLinGroup.mk_eq_one.2
          (Subgroup.mem_center_iff.2 fun h ↦ by simp)

/-- The class of $`g \in \operatorname{SL}(2, \mathbb{Z})` in $`\operatorname{PSL}(2, \mathbb{Z})`
acts on $`\mathbb{P}^1(\mathbb{Q})` as {lean}`g` does. -/
@[simp]
theorem ModularGroup.pslMk_smul_onePoint (g : SL(2, ℤ)) (c : OnePoint ℚ) :
    (g : PSL(2, ℤ)) • c = mapGL ℚ g • c := by
  rw [instMulActionPSLIntOnePointRat, MulAction.compHom_smul_def, QuotientGroup.lift_mk,
    MonoidHom.comp_apply, OnePoint.pglMk_smul]

/-- *The stabilizer of the cusp $`\infty` in $`\operatorname{PSL}(2, \mathbb{Z})` is
$`\langle T\rangle`.* -/
theorem ModularGroup.stabilizer_infty :
    MulAction.stabilizer PSL(2, ℤ) (∞ : OnePoint ℚ) = Subgroup.zpowers (T : PSL(2, ℤ)) := by
  ext g
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective g
  have hc : mapGL ℚ g • (∞ : OnePoint ℚ) = ∞ ↔ g 1 0 = 0 := by
    simp [smul_infty_eq_self_iff]
  rw [MulAction.mem_stabilizer_iff, ModularGroup.pslMk_smul_onePoint, hc,
    Subgroup.mem_zpowers_iff]
  refine ⟨fun hc ↦ (ModularGroup.exists_coe_eq_T_zpow_of_c_eq_zero hc).imp fun _ ↦ Eq.symm,
    fun ⟨n, hn⟩ ↦ ?_⟩
  rw [← QuotientGroup.mk_zpow, Matrix.ProjectiveSpecialLinearGroup.mk_eq_mk_iff] at hn
  rcases hn with h | h
  · rw [h, ModularGroup.coe_T_zpow]
    simp
  · rw [h, Matrix.SpecialLinearGroup.coe_neg, ModularGroup.coe_T_zpow]
    simp

/-- Two elements of $`\operatorname{PSL}(2, \mathbb{Z})` send $`\infty` to the same cusp exactly
when they differ by a power of {name}`T` on the right. -/
theorem ModularGroup.smul_infty_eq_smul_infty_iff {a b : PSL(2, ℤ)} :
    a • (∞ : OnePoint ℚ) = b • ∞ ↔ ∃ n : ℤ, b = a * (T : PSL(2, ℤ)) ^ n := by
  rw [eq_comm (a := a • (∞ : OnePoint ℚ)), ← inv_smul_eq_iff, ← mul_smul,
    ← MulAction.mem_stabilizer_iff, ModularGroup.stabilizer_infty, Subgroup.mem_zpowers_iff]
  exact exists_congr fun n ↦ by rw [eq_inv_mul_iff_mul_eq, eq_comm]

end PSL

end TauCeti
