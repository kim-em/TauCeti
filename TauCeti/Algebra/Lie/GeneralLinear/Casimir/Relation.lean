/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.GeneralLinear.Casimir.Basic
public import TauCeti.Algebra.Lie.GeneralLinear.KHighest
public import TauCeti.Algebra.Lie.GeneralLinear.TwoRho

import TauCeti.Algebra.Lie.Matrix.Single
import scripts.DocRoles

set_option doc.verso true

/-!
# Relation Casimir operators, signed root counts, and $`K`-highest eigenvalues

For a Lie algebra representation $`\rho : gl n R \to \operatorname{End} R M` and a binary relation
$`r` on $`n`, the relation Casimir operator {forward}`TauCeti.glRelationCasimir` applied to
$`\rho` and $`r` is $`\sum_a \sum_{b,\ r(a, b)} \rho(E_{ab}) \rho(E_{ba})`. Taking $`r` to be the
universal relation recovers the trace-form Casimir operator, the image of
{name}`TauCeti.glCasimir` $`R` $`n` under {name}`UniversalEnvelopingAlgebra.lift` $`R`
$`\rho`. Taking $`r(a, b) :\Leftrightarrow \varepsilon(a) = \varepsilon(b)` for a signature
$`\varepsilon : n \to \mathrm{Bool}` gives the compact block Casimir operator
{forward}`TauCeti.glBlockCasimir` applied to $`\rho` and $`\varepsilon`, which commutes with
every block-diagonal matrix unit $`\rho(E_{ij})` ($`\varepsilon i = \varepsilon j`).

Given a symmetric relation $`r` and an ordering map $`l : n \to \alpha` that is injective on
$`r`-related pairs ($`\forall a\, b,\ r(a, b) \to l(a) = l(b) \to a = b`), normal ordering expresses
{forward (full := TauCeti.glRelationCasimir)}`glRelationCasimir` applied to $`\rho` and $`r` in
terms of diagonal squares, the signed root-count weight {name}`TauCeti.twoRhoOn` applied to $`l`
and $`r` (which equals the sum $`2\rho_r` of the selected positive roots), and raising terms. On
a $`K`-highest vector $`x` of weight $`\nu` for a signature $`\varepsilon` and an ordering $`l`
injective on each block ($`\varepsilon a = \varepsilon b`), the block Casimir acts by the scalar
{forward}`TauCeti.glBlockCasimirEigenvalue` applied to $`l`, $`\varepsilon` and $`\nu`.

## Main definitions

* {forward}`TauCeti.glRelationCasimir`: the Casimir-type sum
  $`\sum_a \sum_{b,\ r(a, b)} \rho(E_{ab}) \rho(E_{ba})`.
* {forward}`TauCeti.glBlockCasimir`: the block-diagonal Casimir operator for a signature
  $`\varepsilon : n \to \mathrm{Bool}`.
* {forward}`TauCeti.glBlockCasimirEigenvalue`: the compact Casimir scalar
  $`\sum_a \nu(a) (\nu(a) + \operatorname{twoRhoOn}(l, (a, b \mapsto \varepsilon(a) = \varepsilon(b)), a))`.

## Main results

* {forward}`TauCeti.glRelationCasimir_top_eq_lift_glCasimir`: for the universal relation,
  {forward (full := TauCeti.glRelationCasimir)}`glRelationCasimir` equals the image of
  {name}`TauCeti.glCasimir`.
* {forward}`TauCeti.commute_map_single_glBlockCasimir`: compact matrix units commute with
  {forward (full := TauCeti.glBlockCasimir)}`glBlockCasimir`.
* {forward}`TauCeti.glRelationCasimir_eq_sum_diag_sq_add_sum_twoRhoOn_smul_add_two_nsmul`:
  normal-ordering decomposition of {forward (full := TauCeti.glRelationCasimir)}`glRelationCasimir`
  for a symmetric relation $`r` and an ordering $`l` injective on $`r`-related pairs.
* {forward}`TauCeti.IsKHighest.glBlockCasimir_apply`: scalar action of
  {forward (full := TauCeti.glBlockCasimir)}`glBlockCasimir` on a $`K`-highest vector when the
  ordering $`l` is injective on each block.

## Provenance

Adapted from the source's New.GlModule.casimir, New.GlModule.casimirK, its normal-ordering
decomposition of the Casimir operator, and its scalar action of the compact Casimir operator on
$`K`-highest vectors, in the file src/Lib/DiscreteSeries/Rigidity/RepresentationsAndCasimirs.lean
of grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC), expressed over
TauCeti's Lie $`R`-algebra morphisms from {name}`Matrix` $`n` $`n` $`R` to {name}`Module.End` $`R`
$`M` and {name}`TauCeti.IsKHighest`.
-/

public section

namespace TauCeti

open Finset Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### Relation and block Casimir operators -/

section RelationCasimir

variable {R : Type*} [CommRing R] {n : Type*} [Fintype n] [DecidableEq n]
  {M : Type*} [AddCommGroup M] [Module R M]

/-- The Casimir-type operator attached to a representation
$`\rho : gl n R \to \operatorname{End} R M` and a binary relation {lean}`r` on {lean}`n`, given by
$`\sum_a \sum_{b,\ r(a, b)} \rho(E_{ab}) \rho(E_{ba})`. -/
def glRelationCasimir (ρ : Matrix n n R →ₗ⁅R⁆ Module.End R M) (r : n → n → Prop)
    [DecidableRel r] : Module.End R M :=
  ∑ a : n, ∑ b ∈ Finset.univ.filter (r a), ρ (single a b 1) * ρ (single b a 1)

/-- The defining matrix-unit sum of {name}`glRelationCasimir`. -/
theorem glRelationCasimir_def (ρ : Matrix n n R →ₗ⁅R⁆ Module.End R M) (r : n → n → Prop)
    [DecidableRel r] :
    glRelationCasimir ρ r =
      ∑ a : n, ∑ b ∈ Finset.univ.filter (r a), ρ (single a b 1) * ρ (single b a 1) :=
  (rfl)

/-- Applying {name}`glRelationCasimir` to a vector expands to the double sum of matrix-unit actions.
-/
theorem glRelationCasimir_apply (ρ : Matrix n n R →ₗ⁅R⁆ Module.End R M) (r : n → n → Prop)
    [DecidableRel r] (x : M) :
    glRelationCasimir ρ r x =
      ∑ a : n, ∑ b ∈ Finset.univ.filter (r a), ρ (single a b 1) (ρ (single b a 1) x) := by
  simp [glRelationCasimir_def, LinearMap.sum_apply]

/-- For the universal relation, {name}`glRelationCasimir` agrees with the image of
{name}`TauCeti.glCasimir` under the universal enveloping algebra lift. -/
theorem glRelationCasimir_top_eq_lift_glCasimir (ρ : Matrix n n R →ₗ⁅R⁆ Module.End R M) :
    glRelationCasimir ρ (fun _ _ ↦ True) =
      _root_.UniversalEnvelopingAlgebra.lift R ρ (glCasimir R n) := by
  simp [glRelationCasimir_def, lift_glCasimir]

/-- The block-diagonal Casimir operator $`\Omega_K` for a signature {lean}`ε : n → Bool`, summing
over pairs $`(a, b)` in the same block $`\varepsilon a = \varepsilon b`. -/
def glBlockCasimir (ρ : Matrix n n R →ₗ⁅R⁆ Module.End R M) (ε : n → Bool) : Module.End R M :=
  glRelationCasimir ρ (fun a b ↦ ε a = ε b)

/-- Unfolding {name}`glBlockCasimir` as a relation Casimir operator. -/
theorem glBlockCasimir_def (ρ : Matrix n n R →ₗ⁅R⁆ Module.End R M) (ε : n → Bool) :
    glBlockCasimir ρ ε = glRelationCasimir ρ (fun a b ↦ ε a = ε b) :=
  (rfl)

/-- Splitting the full Casimir operator into its noncompact ($`\varepsilon a \ne \varepsilon b`) and
compact ($`\varepsilon a = \varepsilon b`) parts. -/
theorem glRelationCasimir_top_eq_noncompact_add_block (ρ : Matrix n n R →ₗ⁅R⁆ Module.End R M)
    (ε : n → Bool) :
    glRelationCasimir ρ (fun _ _ ↦ True) =
      glRelationCasimir ρ (fun a b ↦ ε a ≠ ε b) + glBlockCasimir ρ ε := by
  ext v
  simp only [glRelationCasimir_apply, glBlockCasimir_def, LinearMap.add_apply,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simpa [Finset.filter_true] using
    (Finset.sum_filter_not_add_sum_filter Finset.univ (fun b ↦ ε a = ε b)
      (fun b ↦ ρ (single a b 1) (ρ (single b a 1) v))).symm

/-- A matrix unit $`\rho(E_{ij})` in the {lean}`ε i = ε j` block commutes with the block Casimir
operator {lean}`glBlockCasimir ρ ε`. -/
theorem commute_map_single_glBlockCasimir (ρ : Matrix n n R →ₗ⁅R⁆ Module.End R M) {ε : n → Bool}
    {i j : n} (hij : ε i = ε j) :
    Commute (ρ (single i j 1)) (glBlockCasimir ρ ε) := by
  have hsplit : glBlockCasimir ρ ε =
      (∑ a ∈ Finset.univ.filter (fun a ↦ ε a = ε i),
        ∑ b ∈ Finset.univ.filter (fun b ↦ ε b = ε i), ρ (single a b 1) * ρ (single b a 1)) +
      (∑ a ∈ Finset.univ.filter (fun a ↦ ε a ≠ ε i),
        ∑ b ∈ Finset.univ.filter (fun b ↦ ε b ≠ ε i), ρ (single a b 1) * ρ (single b a 1)) := by
    rw [glBlockCasimir_def, glRelationCasimir_def,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a ↦ ε a = ε i)]
    congr 1
    · refine Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext b
      simp [(Finset.mem_filter.mp ha).2, eq_comm]
    · refine Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext b
      have hε : ε a ≠ ε i := (Finset.mem_filter.mp ha).2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      cases h1 : ε i <;> cases h2 : ε a <;> simp [h1, h2] at hε ⊢
  rw [hsplit]
  refine Commute.add_right ?_ ?_
  · exact ρ.commute_map_single_sum_mul_single _ (by simp) (by simp [hij])
  · refine Commute.sum_right _ _ _ fun a ha ↦ Commute.sum_right _ _ _ fun b hb ↦ ?_
    have ha' : ε a ≠ ε i := (Finset.mem_filter.mp ha).2
    have hb' : ε b ≠ ε i := (Finset.mem_filter.mp hb).2
    have hdisj : ∀ u v : n, ε u ≠ ε i → ε v ≠ ε i →
        Commute (ρ (single i j 1)) (ρ (single u v 1)) := fun u v hu hv ↦ by
      rw [Commute, SemiconjBy, ← sub_eq_zero, ρ.map_single_mul_sub_mul]
      have h1 : j ≠ u := fun h ↦ hu (h ▸ hij.symm)
      have h2 : v ≠ i := fun h ↦ hv (h ▸ rfl)
      simp [h1, h2]
    exact (hdisj a b ha' hb').mul_right (hdisj b a hb' ha')

end RelationCasimir

/-! ### Signed root counts and the $`K`-highest Casimir eigenvalue -/

section TwoRho

variable {n : Type*} [Fintype n]

/-- The compact block Casimir eigenvalue $`\sum_a \nu(a) (\nu(a) + 2\rho_K(a))` attached to a weight
{lean}`ν`, signature {lean}`ε`, and ordering {lean}`l`. -/
def glBlockCasimirEigenvalue {R : Type*} [CommRing R] {α : Type*} [LT α] [DecidableLT α]
    (l : n → α) (ε : n → Bool) (ν : n → R) : R :=
  ∑ a : n, ν a * (ν a + twoRhoOn l (fun a b ↦ ε a = ε b) a)

/-- Unfolding lemma for {name}`glBlockCasimirEigenvalue`. -/
theorem glBlockCasimirEigenvalue_def {R : Type*} [CommRing R] {α : Type*} [LT α] [DecidableLT α]
    (l : n → α) (ε : n → Bool) (ν : n → R) :
    glBlockCasimirEigenvalue l ε ν =
      ∑ a : n, ν a * (ν a + twoRhoOn l (fun a b ↦ ε a = ε b) a) :=
  (rfl)

end TwoRho

section KHighestCasimir

variable {R : Type*} [CommRing R] {n : Type*} [Fintype n] [DecidableEq n]
  {M : Type*} [AddCommGroup M] [Module R M]

/-- Splitting {lean}`glRelationCasimir ρ r` into its diagonal, lower ($`l(b) < l(a)`), and upper
($`l(a) < l(b)`) parts when {lean}`l` is injective on {lean}`r`-related pairs. -/
private theorem glRelationCasimir_eq_sum_diag_add_lower_add_upper
    (ρ : Matrix n n R →ₗ⁅R⁆ Module.End R M) {α : Type*} [LinearOrder α] {l : n → α}
    {r : n → n → Prop} [DecidableRel r] (hl : ∀ a b, r a b → l a = l b → a = b) :
    glRelationCasimir ρ r =
      (∑ a ∈ Finset.univ.filter (fun a ↦ r a a), ρ (single a a 1) * ρ (single a a 1)) +
        glRelationCasimir ρ (fun a b ↦ r a b ∧ l b < l a) +
        glRelationCasimir ρ (fun a b ↦ r a b ∧ l a < l b) := by
  have hdiag :
      ∑ a ∈ Finset.univ.filter (fun a ↦ r a a), ρ (single a a 1) * ρ (single a a 1) =
        glRelationCasimir ρ (fun a b ↦ r a b ∧ l a = l b) := by
    rw [glRelationCasimir_def]
    simp only [Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hba
      rw [ite_eq_right]
      rintro ⟨hab, hle⟩
      exact (hba (hl a b hab hle).symm).elim
    · simp
  rw [hdiag]
  simp only [glRelationCasimir_def, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  rcases lt_trichotomy (l a) (l b) with hlt | heq | hgt
  · simp [hlt, hlt.ne, hlt.not_gt]
  · simp [heq]
  · simp [hgt, hgt.ne', hgt.not_gt]

/-- For a symmetric relation {lean}`r`, the difference of the lower ($`l(b) < l(a)`) and upper
($`l(a) < l(b)`) parts of {lean}`glRelationCasimir ρ r` equals
$`\sum_a \operatorname{twoRhoOn}(l, r, a) \cdot \rho(E_{aa})`. -/
private theorem glRelationCasimir_lower_sub_upper
    (ρ : Matrix n n R →ₗ⁅R⁆ Module.End R M) {α : Type*} [LinearOrder α] {l : n → α}
    {r : n → n → Prop} [DecidableRel r] (hr : ∀ a b, r a b → r b a) :
    glRelationCasimir ρ (fun a b ↦ r a b ∧ l b < l a) -
      glRelationCasimir ρ (fun a b ↦ r a b ∧ l a < l b) =
      ∑ a : n, twoRhoOn l r a • ρ (single a a 1) := by
  have hcomm : ∀ a b : n,
      ρ (single a b 1) * ρ (single b a 1) - ρ (single b a 1) * ρ (single a b 1) =
        ρ (single a a 1) - ρ (single b b 1) := fun a b ↦ by
    simpa only [↓reduceIte] using ρ.map_single_mul_sub_mul a b b a
  have hswap : ∀ f : n → n → Module.End R M,
      ∑ a : n, ∑ b ∈ Finset.univ.filter (fun b ↦ r a b ∧ l b < l a), f b a =
        ∑ a : n, ∑ b ∈ Finset.univ.filter (fun b ↦ r a b ∧ l a < l b), f a b := fun f ↦ by
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    have hiff : r b a ↔ r a b := ⟨fun h ↦ hr b a h, fun h ↦ hr a b h⟩
    simp [hiff]
  calc glRelationCasimir ρ (fun a b ↦ r a b ∧ l b < l a) -
        glRelationCasimir ρ (fun a b ↦ r a b ∧ l a < l b)
      = ∑ a : n, ∑ b ∈ Finset.univ.filter (fun b ↦ r a b ∧ l b < l a),
          (ρ (single a a 1) - ρ (single b b 1)) := by
        rw [glRelationCasimir_def, glRelationCasimir_def,
          ← hswap fun a b ↦ ρ (single a b 1) * ρ (single b a 1), ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun b _ ↦ hcomm a b
    _ = ∑ a : n, twoRhoOn l r a • ρ (single a a 1) := by
        simp only [Finset.sum_sub_distrib, hswap fun a _ ↦ ρ (single a a 1),
          Finset.sum_const, twoRhoOn_def, sub_smul, natCast_zsmul]

/-- Normal-ordering decomposition of {lean}`glRelationCasimir ρ r` for a symmetric relation
{lean}`r` and an ordering map $`l : n \to \alpha` that is injective on {lean}`r`-related pairs. -/
theorem glRelationCasimir_eq_sum_diag_sq_add_sum_twoRhoOn_smul_add_two_nsmul
    (ρ : Matrix n n R →ₗ⁅R⁆ Module.End R M) {α : Type*} [LinearOrder α] {l : n → α}
    {r : n → n → Prop} [DecidableRel r] (hl : ∀ a b, r a b → l a = l b → a = b)
    (hr : ∀ a b, r a b → r b a) :
    glRelationCasimir ρ r =
      (∑ a ∈ Finset.univ.filter (fun a ↦ r a a), ρ (single a a 1) * ρ (single a a 1)) +
        (∑ a : n, twoRhoOn l r a • ρ (single a a 1)) +
        2 • glRelationCasimir ρ (fun a b ↦ r a b ∧ l a < l b) := by
  rw [glRelationCasimir_eq_sum_diag_add_lower_add_upper ρ hl,
    ← glRelationCasimir_lower_sub_upper ρ hr, two_nsmul]
  abel

/-- Normal-ordering decomposition of {lean}`glRelationCasimir ρ r` for a symmetric irreflexive
relation {lean}`r` (such as the noncompact relation $`\varepsilon a \ne \varepsilon b`): the
diagonal sum vanishes. -/
theorem glRelationCasimir_eq_sum_twoRhoOn_smul_add_two_nsmul_of_irrefl
    (ρ : Matrix n n R →ₗ⁅R⁆ Module.End R M) {α : Type*} [LinearOrder α] {l : n → α}
    {r : n → n → Prop} [DecidableRel r] (hl : ∀ a b, r a b → l a = l b → a = b)
    (hr : ∀ a b, r a b → r b a) (hirr : ∀ a, ¬ r a a) :
    glRelationCasimir ρ r =
      (∑ a : n, twoRhoOn l r a • ρ (single a a 1)) +
        2 • glRelationCasimir ρ (fun a b ↦ r a b ∧ l a < l b) := by
  rw [glRelationCasimir_eq_sum_diag_sq_add_sum_twoRhoOn_smul_add_two_nsmul ρ hl hr,
    Finset.filter_false_of_mem (fun a _ ↦ hirr a), Finset.sum_empty, zero_add]

/-- For an ordering {lean}`l` injective on each block ($`\varepsilon a = \varepsilon b`), the block
Casimir operator {lean}`glBlockCasimir ρ ε` acts on a $`K`-highest vector of weight {lean}`ν` by the
scalar {lean}`glBlockCasimirEigenvalue l ε ν`. -/
theorem IsKHighest.glBlockCasimir_apply {ρ : Matrix n n R →ₗ⁅R⁆ Module.End R M}
    {α : Type*} [LinearOrder α] {l : n → α} {ε : n → Bool}
    (hl : ∀ a b, ε a = ε b → l a = l b → a = b) {ν : n → R} {x : M}
    (hx : IsKHighest ρ ε l ν x) :
    glBlockCasimir ρ ε x = glBlockCasimirEigenvalue l ε ν • x := by
  have hraise : glRelationCasimir ρ (fun a b ↦ ε a = ε b ∧ l a < l b) x = 0 := by
    rw [glRelationCasimir_apply]
    refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b hb ↦ ?_
    obtain ⟨hab, hlt⟩ := (Finset.mem_filter.mp hb).2
    rw [hx.map_single_apply_eq_zero hab.symm hlt, map_zero]
  rw [glBlockCasimir_def,
    glRelationCasimir_eq_sum_diag_sq_add_sum_twoRhoOn_smul_add_two_nsmul ρ hl (fun _ _ h ↦ h.symm),
    glBlockCasimirEigenvalue_def]
  simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, mul_apply_eq_comp,
    hraise, smul_zero, add_zero, hx.map_single_self_apply, Finset.filter_true]
  rw [← Finset.sum_add_distrib, Finset.sum_smul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [← Int.cast_smul_eq_zsmul R, map_smul, hx.map_single_self_apply, smul_smul, ← add_smul]
  congr 1
  ring

end KHighestCasimir

end TauCeti
