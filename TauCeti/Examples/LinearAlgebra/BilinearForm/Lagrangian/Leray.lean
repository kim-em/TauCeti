/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.BilinearForm.Lagrangian.Leray.Reduction
public import TauCeti.RepresentationTheory.ClassicalGroups.Symplectic
import scripts.DocRoles

set_option doc.verso true

/-!
# Checks for the Leray quadratic form

Checks on the Leray form of a triple of Lagrangians ({name}`LinearMap.BilinForm.lerayForm`):

* If $`L_0 = L_1`, the Leray form is zero.
* On $`W = K^2` (as {forward_lean}`Fin 1 ⊕ Fin 1 → K`) with the standard symplectic form $`\omega`
  ({name}`TauCeti.stdSymplecticBilinForm` applied to $`K` and $`1`), basis vectors with
  $`\omega(e_0, e_1) = 1`, and $`L_0 = K e_0`, $`L_1 = K e_1`, $`L_2 = K (e_0 + e_1)`, the Leray
  form is $`q(y e_1) = -y^2/2`.
* If $`L_0 = L_1` is transverse to $`L_2`, the Leray radical is $`R = L_0`
  ({name}`Submodule.lerayRadical_self_left`), which is not contained in $`L_2` unless $`L_0 = 0`:
  the reduction must use $`L_2 \cap R^\perp`, not $`L_2`, before passing to $`R^\perp / R`.
-/

public section

open Submodule
open LinearMap (BilinForm)

namespace TauCeti.LerayFormExamples

variable {K W : Type*} [Field K] [AddCommGroup W] [Module K W]

/-- *Check: $`L_0 = L_1`.* The Leray form of a triple $`(L, L, L_2)` is zero. -/
theorem lerayForm_self_eq_zero [FiniteDimensional K W] [Invertible (2 : K)] {B : BilinForm K W}
    {L L₂ : Submodule K W} (hB : LinearMap.IsRefl B)
    (hnd : B.Nondegenerate) (h : B.orthogonal L = L) (h₂ : B.orthogonal L₂ = L₂) :
    BilinForm.lerayForm hB hnd h h.ge h₂ = 0 :=
  BilinForm.lerayForm_eq_zero_of_le le_rfl

/-- *Check: the Leray radical of $`(L, L, L_2)`* is {lean}`L`
({name}`Submodule.lerayRadical_self_left`), and when {lean}`L` and {lean}`L₂` are disjoint it is not
contained in {lean}`L₂` unless $`L = 0`. -/
theorem eq_bot_of_lerayRadical_self_left_le {L L₂ : Submodule K W} (h : Disjoint L L₂)
    (hle : lerayRadical L L L₂ ≤ L₂) : L = ⊥ :=
  h.eq_bot_of_le (lerayRadical_self_left L L₂ ▸ hle)

/-- The basis vectors {name}`e₀` and {forward}`e₁` of $`K^2` = {lean}`Fin 1 ⊕ Fin 1 → K`, ordered so
that the standard symplectic form sends $`(e_0, e_1)` to $`1`. -/
abbrev e₀ (K : Type*) [Field K] : Fin 1 ⊕ Fin 1 → K := Pi.single (Sum.inr 0) 1

@[inherit_doc e₀]
abbrev e₁ (K : Type*) [Field K] : Fin 1 ⊕ Fin 1 → K := Pi.single (Sum.inl 0) 1

/-- $`e_0 + e_1 \notin K e_0`. -/
theorem e₀_add_e₁_notMem_span_e₀ : e₀ K + e₁ K ∉ K ∙ e₀ K := by
  rw [mem_span_singleton]
  rintro ⟨a, ha⟩
  simpa using congrFun ha (Sum.inl 0)

/-- $`e_1 \notin K e_0`. -/
theorem e₁_notMem_span_e₀ : e₁ K ∉ K ∙ e₀ K := by
  rw [mem_span_singleton]
  rintro ⟨a, ha⟩
  simpa using congrFun ha (Sum.inl 0)

/-- $`e_0 + e_1 \notin K e_1`. -/
theorem e₀_add_e₁_notMem_span_e₁ : e₀ K + e₁ K ∉ K ∙ e₁ K := by
  rw [mem_span_singleton]
  rintro ⟨a, ha⟩
  simpa using congrFun ha (Sum.inr 0)

/-- $`e_0 + e_1 \ne 0`. -/
theorem e₀_add_e₁_ne_zero : e₀ K + e₁ K ≠ 0 := fun h ↦ e₀_add_e₁_notMem_span_e₀ (h ▸ zero_mem _)

/-- The lines $`K e_0` and $`K (e_0 + e_1)` are complementary. -/
theorem isCompl_span_e₀_span_e₀_add_e₁ : IsCompl (K ∙ e₀ K) (K ∙ (e₀ K + e₁ K)) := by
  refine (isCompl_iff_disjoint _ _ ?_).mpr
    ((disjoint_span_singleton' e₀_add_e₁_ne_zero).mpr e₀_add_e₁_notMem_span_e₀)
  rw [finrank_span_singleton (by simp), finrank_span_singleton e₀_add_e₁_ne_zero]
  simp

/-- The triple $`(K e_0, K e_1, K (e_0 + e_1))` is pairwise transverse, so its Leray radical is zero
and every vector is orthogonal to it. -/
theorem mem_orthogonal_lerayRadical (x : Fin 1 ⊕ Fin 1 → K) :
    x ∈ (stdSymplecticBilinForm K 1).orthogonal
      (lerayRadical (K ∙ e₀ K) (K ∙ e₁ K) (K ∙ (e₀ K + e₁ K))) := by
  rw [lerayRadical_eq_bot ((disjoint_span_singleton' (by simp)).mpr e₁_notMem_span_e₀)
    ((disjoint_span_singleton' e₀_add_e₁_ne_zero).mpr e₀_add_e₁_notMem_span_e₁)
    isCompl_span_e₀_span_e₀_add_e₁.symm.disjoint]
  exact (stdSymplecticBilinForm K 1).orthogonal_bot.ge mem_top

/-- *Check: $`q(y e_1) = -y^2/2`.* For the standard symplectic form, with $`\omega(e_0, e_1) = 1`
and $`L_0 = K e_0`, $`L_1 = K e_1`, $`L_2 = K (e_0 + e_1)`, the Leray form at the class of $`y e_1`
is $`-y^2/2`. -/
theorem lerayForm_smul_e₁ [Invertible (2 : K)] (y : K) :
    BilinForm.lerayForm (LinearMap.IsAlt.isRefl (isAlt_stdSymplecticBilinForm K 1))
        (stdSymplecticBilinForm_nondegenerate K 1)
        (orthogonal_stdSymplecticBilinForm_span_singleton K (by simp))
        (orthogonal_stdSymplecticBilinForm_span_singleton K (v := e₁ K) (by simp)).ge
        (orthogonal_stdSymplecticBilinForm_span_singleton K e₀_add_e₁_ne_zero)
        ⟨Submodule.Quotient.mk ⟨y • e₁ K, mem_orthogonal_lerayRadical _⟩,
          LinearMap.mk_mem_symplecticNormalSubmodule (mem_span_singleton.mpr ⟨y, rfl⟩)⟩ =
      -(⅟2 * y ^ 2) := by
  rw [BilinForm.lerayForm_mk_eq_lerayGraphForm isCompl_span_e₀_span_e₀_add_e₁]
  exact BilinForm.lerayGraphForm_smul_of_apply_eq_one
    (isAlt_stdSymplecticBilinForm K 1) (by simp [Matrix.J]) isCompl_span_e₀_span_e₀_add_e₁ y

end TauCeti.LerayFormExamples
