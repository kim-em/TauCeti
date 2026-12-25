/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo
public import Mathlib.LinearAlgebra.Projectivization.PSL.Stabilizer
-- Non-public: `Matrix.GeneralLinearGroup.fin_two_smul` computes the action on `K²` entrywise.
import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine
-- Non-public: `TauCeti.mem_span_singleton_iff_fin_two` tests membership in a line of `K²`.
import TauCeti.LinearAlgebra.Span.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The unipotent radical of a subspace, in $`\operatorname{GL}(\iota, K)`

Mathlib's {name}`Matrix.SpecialLinearGroup.lineStab` of $`L` is the unipotent radical attached to a
subspace $`L \subseteq K^n`: the matrices $`A \in \operatorname{SL}(n, K)` with $`A w - w \in L` for
every vector $`w`. For a point $`c` of the projective line
$`\mathbb{P}^1(K) = \mathbb{P}(K, \operatorname{Fin}(2) \to K)`, its image {name}`Subgroup.map`
under {name}`Matrix.SpecialLinearGroup.toGL` of {name}`Matrix.SpecialLinearGroup.lineStab` of
{name}`Projectivization.submodule` of $`c` in $`\operatorname{GL}_2(K)` is the *translation
subgroup* at $`c`, the conjugate $`\sigma N(K) \sigma^{-1}` of the upper unipotent group $`N(K)` by
any $`\sigma` with $`\sigma \infty = c`. For a discrete subgroup
$`\Gamma \le \operatorname{GL}_2(K)` and a cusp $`c` of $`\Gamma`, its intersection with $`\Gamma`
is the translation lattice of the cusp.

This file describes the translation subgroup inside $`\operatorname{GL}(\iota, K)`. An element lies
in the image of $`\operatorname{lineStab}(L)` iff it has determinant one and moves every vector by
an element of $`L`; for the line $`L` of a point $`c` of $`\mathbb{P} K (\iota \to K)` it fixes $`c`
(by Mathlib's {name}`Matrix.SpecialLinearGroup.lineStab_fix_of_span`), and moving $`L` by any
$`g \in \operatorname{GL}(\iota, K)` conjugates it by $`g` (Mathlib's
{name}`Matrix.SpecialLinearGroup.lineStab_smul` does this for $`g \in \operatorname{SL}(\iota, K)`).
In $`\operatorname{GL}_2(K)` an element lies in the translation subgroup at the line through
$`v \ne 0` iff it fixes $`v` and has determinant one, and at $`\infty = [1 : 0]` the translation
subgroup consists of the translations {forward_lean}`!![1, b; 0, 1]`.

## Main results

* {forward}`Matrix.SpecialLinearGroup.mem_map_toGL_lineStab_iff`: an element of
  $`\operatorname{GL}(\iota, K)` comes from $`\operatorname{lineStab}(L)` iff it has determinant one
  and moves every vector by an element of $`L`.
* {forward}`Matrix.SpecialLinearGroup.mem_map_toGL_lineStab_span_singleton_iff`: for $`v \ne 0`, an
  element of $`\operatorname{GL}_2(K)` comes from $`\operatorname{lineStab}(K \cdot v)` iff it fixes
  $`v` and has determinant one.
* {forward}`Matrix.SpecialLinearGroup.map_toGL_lineStab_le_stabilizer` and
  {forward}`Matrix.SpecialLinearGroup.map_toGL_lineStab_subgroupOf_le_stabilizer`: the translations
  at a point $`c` of $`\mathbb{P} K (\iota \to K)` fix $`c`.
* {forward}`Matrix.SpecialLinearGroup.mem_map_toGL_lineStab_infty_iff`: at $`\infty = [1 : 0]` the
  translation subgroup is the image of {name}`Matrix.GeneralLinearGroup.upperRightHom`.
* {forward}`Matrix.SpecialLinearGroup.map_toGL_lineStab_smul`: the translation subgroup at
  $`g \cdot L` is the conjugate by $`g \in \operatorname{GL}(\iota, K)` of the translation subgroup
  at $`L`.
-/

public section

open MulAction Projectivization
open scoped LinearAlgebra.Projectivization Pointwise

namespace Matrix.SpecialLinearGroup

variable {K : Type*} [Field K] {ι : Type*} [DecidableEq ι] [Fintype ι]

/-- An element of $`\operatorname{GL}(\iota, K)` comes from {lean}`lineStab L` iff it has
determinant one and moves every vector by an element of {lean}`L`. -/
theorem mem_map_toGL_lineStab_iff {L : Submodule K (ι → K)} {g : GL ι K} :
    g ∈ (lineStab L).map toGL ↔ GeneralLinearGroup.det g = 1 ∧ ∀ w, g • w - w ∈ L := by
  constructor
  · rintro ⟨A, hA, rfl⟩
    exact ⟨coeToGL_det A, hA⟩
  · rintro ⟨hdet, hL⟩
    obtain ⟨A, rfl⟩ : g ∈ toGL.range := by rw [range_toGL_eq_ker_det]; exact hdet
    exact ⟨A, hL, rfl⟩

/-- *The translations at the line through {lean}`v`*: for a nonzero $`v \in K^2`, an element of
$`\operatorname{GL}_2(K)` comes from the unipotent radical {lean}`lineStab (K ∙ v)` iff it fixes
{lean}`v` and has determinant one. -/
theorem mem_map_toGL_lineStab_span_singleton_iff {v : Fin 2 → K} (hv : v ≠ 0)
    {g : GL (Fin 2) K} :
    g ∈ (lineStab (K ∙ v)).map toGL ↔ g • v = v ∧ GeneralLinearGroup.det g = 1 := by
  rw [Subgroup.mem_map]
  constructor
  · rintro ⟨A, hA, rfl⟩
    exact ⟨lineStab_fix_of_span v A hA, coeToGL_det A⟩
  · rintro ⟨hgv, hdet⟩
    obtain ⟨A, rfl⟩ : g ∈ toGL.range := by rw [range_toGL_eq_ker_det]; exact hdet
    refine ⟨A, (mem_lineStab_iff _ _).2 fun w ↦ ?_, rfl⟩
    have hdet' : (A : Matrix (Fin 2) (Fin 2) K).det = 1 := A.det_coe
    have e0 := congrFun hgv 0
    have e1 := congrFun hgv 1
    simp only [GeneralLinearGroup.fin_two_smul, coe_GL_coe_matrix, Matrix.cons_val_zero,
      Matrix.cons_val_one] at e0 e1
    rw [det_fin_two] at hdet'
    -- `A - 1` kills `v ≠ 0`, so its determinant vanishes and `tr A = 2`.
    have hD : (A 0 0 - 1) * (A 1 1 - 1) - A 0 1 * A 1 0 = 0 := by
      by_contra hD
      refine hv (funext (Fin.forall_fin_two.2 ⟨(mul_eq_zero.1 ?_).resolve_left hD,
        (mul_eq_zero.1 ?_).resolve_left hD⟩))
      · linear_combination (A 1 1 - 1) * e0 - A 0 1 * e1
      · linear_combination (A 0 0 - 1) * e1 - A 1 0 * e0
    rw [SpecialLinearGroup.smul_def, smul_eq_mulVec, TauCeti.mem_span_singleton_iff_fin_two hv]
    simp only [mulVec_fin_two, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination (w 0 * v 1 - w 1 * v 0) * (hdet' - hD) - w 0 * e1 + w 1 * e0

/-- The translations at {lean}`c` fix {lean}`c`. -/
theorem map_toGL_lineStab_le_stabilizer (c : ℙ K (ι → K)) :
    (lineStab c.submodule).map toGL ≤ stabilizer (GL ι K) c := by
  induction c with | h v hv =>
  rintro _ ⟨A, hA, rfl⟩
  rw [submodule_mk] at hA
  rw [mem_stabilizer_iff, smul_mk]
  exact (mk_eq_mk_iff K _ _ _ hv).2 ⟨1, by rw [one_smul]; exact (lineStab_fix_of_span v A hA).symm⟩

/-- The translations of a subgroup $`\Gamma \le \operatorname{GL}(\iota, K)` at {lean}`c` lie in the
stabilizer of {lean}`c` in {lean}`Γ`. -/
theorem map_toGL_lineStab_subgroupOf_le_stabilizer (Γ : Subgroup (GL ι K))
    (c : ℙ K (ι → K)) :
    ((lineStab c.submodule).map toGL).subgroupOf Γ ≤ stabilizer Γ c := by
  rw [← stabilizer_subgroupOf]
  exact Subgroup.subgroupOf_mono Γ (map_toGL_lineStab_le_stabilizer c)

/-- *The translations at $`\infty = [1 : 0]`* are the matrices {forward_lean}`!![1, b; 0, 1]`. -/
theorem mem_map_toGL_lineStab_infty_iff {g : GL (Fin 2) K} :
    g ∈ (lineStab (K ∙ ![(1 : K), 0])).map toGL ↔
      ∃ b : K, GeneralLinearGroup.upperRightHom b = g := by
  rw [mem_map_toGL_lineStab_span_singleton_iff (by simp), GeneralLinearGroup.fin_two_smul,
    Units.ext_iff, GeneralLinearGroup.val_det_apply, Units.val_one, det_fin_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, add_zero,
    Matrix.vecCons_inj, and_true]
  constructor
  · rintro ⟨⟨h00, h10⟩, hdet⟩
    rw [h00, h10, mul_zero, sub_zero, one_mul] at hdet
    refine ⟨(g : Matrix (Fin 2) (Fin 2) K) 0 1, Units.ext ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h00, h10, hdet]
  · rintro ⟨b, rfl⟩
    simp

/-- *Conjugation moves the translations with the subspace*: for
$`g \in \operatorname{GL}(\iota, K)`, the image in $`\operatorname{GL}(\iota, K)` of
{lean}`lineStab (g • L)` is the conjugate by {lean}`g` of the image of {lean}`lineStab L`. This is
Mathlib's {name}`Matrix.SpecialLinearGroup.lineStab_smul` for {lean}`g` in $`\operatorname{GL}`
rather than $`\operatorname{SL}`. -/
theorem map_toGL_lineStab_smul (g : GL ι K) (L : Submodule K (ι → K)) :
    (lineStab (g • L)).map toGL = MulAut.conj g • (lineStab L).map toGL := by
  ext h
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, MulAut.smul_def, MulAut.inv_apply,
    MulAut.conj_symm_apply, mem_map_toGL_lineStab_iff, mem_map_toGL_lineStab_iff]
  refine and_congr (by simp [mul_comm])
    ((MulAction.toPerm (α := GL ι K) (β := ι → K) g⁻¹).forall_congr fun {w} ↦ ?_)
  rw [MulAction.toPerm_apply, mul_smul, mul_smul, smul_inv_smul, ← smul_sub]
  exact Set.mem_smul_set_iff_inv_smul_mem (a := g) (A := (L : Set (ι → K)))

end Matrix.SpecialLinearGroup
