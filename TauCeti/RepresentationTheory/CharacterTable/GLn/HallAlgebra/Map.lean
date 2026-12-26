/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.Basic
import TauCeti.LinearAlgebra.Matrix.MulVec.Basic
import TauCeti.Algebra.Module.Equiv.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Field-isomorphism functoriality in Green's Hall algebra

A field isomorphism $`\sigma : k_1 \simeq_{+*} k_2` acts entrywise on matrices via
{name}`TauCeti.SimilarityClass.map` $`\sigma` and induces a $`\mathbb{C}`-algebra isomorphism
{forward}`TauCeti.HallAlgebra.map` $`\sigma`, of type
$`\operatorname{HallAlgebra}(k_1) \simeq_{\mathbb{C}\text{-alg}} \operatorname{HallAlgebra}(k_2)`.

## Main definitions and results

* {forward}`TauCeti.HallAlgebra.map`: the induced $`\mathbb{C}`-algebra isomorphism
  $`\operatorname{HallAlgebra}(k_1) \simeq_{\mathbb{C}\text{-alg}} \operatorname{HallAlgebra}(k_2)`.
* {forward}`TauCeti.HallAlgebra.map_apply`, {forward}`TauCeti.HallAlgebra.map_apply_map`,
  {forward}`TauCeti.HallAlgebra.map_refl`, {forward}`TauCeti.HallAlgebra.map_trans`,
  {forward}`TauCeti.HallAlgebra.map_symm`: evaluation and functoriality simp lemmas for
  {forward (full := TauCeti.HallAlgebra.map)}`HallAlgebra.map`.
* {forward}`TauCeti.HallAlgebra.toClassFunction_map`, {forward}`TauCeti.HallAlgebra.map_constOne`,
  {forward}`TauCeti.HallAlgebra.map_rankPart`, {forward}`TauCeti.HallAlgebra.map_moebius`:
  compatibility of {forward (full := TauCeti.HallAlgebra.map)}`HallAlgebra.map` with restriction to
  $`\operatorname{GL}_n`, {forward (full := TauCeti.HallAlgebra.constOne)}`constOne`,
  {forward (full := TauCeti.HallAlgebra.rankPart)}`rankPart`, and
  {forward (full := TauCeti.HallAlgebra.moebius)}`moebius`.

## Provenance

* Adapted from the source's lemma on evaluating label characters under field maps in
  [src/Lib/LocalGL/Shintani/LiftingGreenCharacters.lean][LiftingGreenCharacters] of grh-lean
  (https://github.com/lsernau/grh-lean, commit
  [72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
  PBC), extracting the general field-isomorphism functoriality
  $`\operatorname{HallAlgebra}(k_1) \simeq_{\mathbb{C}\text{-alg}} \operatorname{HallAlgebra}(k_2)`
  and its compatibility with
  {forward (full := TauCeti.HallAlgebra.toClassFunction)}`toClassFunction`,
  {forward (full := TauCeti.HallAlgebra.constOne)}`constOne`,
  {forward (full := TauCeti.HallAlgebra.rankPart)}`rankPart`, and
  {forward (full := TauCeti.HallAlgebra.moebius)}`moebius`.

[LiftingGreenCharacters]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/LocalGL/Shintani/LiftingGreenCharacters.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

open Module

namespace TauCeti

namespace HallAlgebra

open SimilarityClass

variable {k₁ k₂ : Type*} [Field k₁] [Field k₂]

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

/-- The $`\mathbb{C}`-algebra isomorphism {lean}`HallAlgebra k₁ ≃ₐ[ℂ] HallAlgebra k₂` induced by a
field isomorphism {lean}`σ : k₁ ≃+* k₂`. -/
noncomputable def map (σ : k₁ ≃+* k₂) : HallAlgebra k₁ ≃ₐ[ℂ] HallAlgebra k₂ where
  toFun F c := F (SimilarityClass.map σ.symm c)
  invFun F c := F (SimilarityClass.map σ c)
  left_inv F := ext fun c ↦ by simp
  right_inv F := ext fun c ↦ by simp
  map_add' F H := ext fun c ↦ by simp [add_apply]
  map_smul' a F := ext fun c ↦ by simp [smul_apply]
  map_mul' F H := ext fun ⟨n, M⟩ ↦ by
    -- Pick a matrix representative `M` and transport its invariant-subspace sum along
    -- `LinearEquiv.piCongrRightₛₗ`.
    obtain ⟨M, rfl⟩ := ConjClasses.mk_surjective M
    let M₁ : Matrix (Fin n) (Fin n) k₁ := M.map σ.symm
    let g₁ : Module.End k₁ (Fin n → k₁) := M₁.mulVecLin
    let g₂ : Module.End k₂ (Fin n → k₂) := (M₁.map σ).mulVecLin
    have hM : M₁.map σ = M := by ext i j; simp [M₁]
    have h1 : SimilarityClass.map σ.symm ⟨n, ConjClasses.mk M⟩ = ofEnd g₁ := by
      rw [← ofEnd_mulVecLin, map_ofEnd_mulVecLin]
    have h2 : (⟨n, ConjClasses.mk M⟩ : SimilarityClass k₂) = ofEnd g₂ := by simp [g₂, hM]
    rw [h1, h2, mul_ofEnd, mul_ofEnd]
    let e := LinearEquiv.piCongrRightₛₗ fun _ : Fin n ↦ σ.toSemilinearEquiv
    let he : ∀ x, e (g₁ x) = g₂ (e x) := Matrix.piCongrRightₛₗ_mulVecLin σ M₁
    let eInv := Module.End.invtSubmoduleEquiv e he
    refine (finsum_congr fun W ↦ ?_).trans (finsum_comp_equiv eInv)
    have hR := map_ofEnd_invtRestrict e he W
    have hQ := map_ofEnd_invtQuot e he W
    simp [← hR, ← hQ]

/-- Evaluating {lean}`HallAlgebra.map σ F` at {lean}`c` evaluates {lean}`F` at
{lean}`SimilarityClass.map σ.symm c`. -/
@[simp]
theorem map_apply (σ : k₁ ≃+* k₂) (F : HallAlgebra k₁) (c : SimilarityClass k₂) :
    map σ F c = F (SimilarityClass.map σ.symm c) := by rfl

/-- Evaluating {lean}`HallAlgebra.map σ F` at {lean}`SimilarityClass.map σ c` recovers {lean}`F c`.
Not tagged {attr}`@[simp]` because {name}`map_apply` together with
{name}`SimilarityClass.map_symm_map` already simplifies the left-hand side to {lean}`F c` (tagging
it would fail the simpNF linter). -/
theorem map_apply_map (σ : k₁ ≃+* k₂) (F : HallAlgebra k₁) (c : SimilarityClass k₁) :
    map σ F (SimilarityClass.map σ c) = F c := by
  simp

/-- {name}`HallAlgebra.map` sends the identity ring isomorphism to the identity algebra equivalence.
-/
@[simp]
theorem map_refl : map (RingEquiv.refl k₁) = AlgEquiv.refl := by
  ext F c
  simp

/-- {name}`HallAlgebra.map` respects composition of field isomorphisms. -/
@[simp]
theorem map_trans {k₃ : Type*} [Field k₃] (σ : k₁ ≃+* k₂) (τ : k₂ ≃+* k₃) :
    map (σ.trans τ) = (map σ).trans (map τ) := by
  ext F c
  simp [RingEquiv.symm_trans]

/-- The inverse of {lean}`HallAlgebra.map σ` is {lean}`HallAlgebra.map σ.symm`. -/
@[simp]
theorem map_symm (σ : k₁ ≃+* k₂) : (map σ).symm = map σ.symm :=
  AlgEquiv.ext fun _ ↦ ext fun _ ↦ by rfl

/-- {lean}`HallAlgebra.map σ` commutes with restriction to $`\operatorname{GL}_n`. -/
theorem toClassFunction_map (σ : k₁ ≃+* k₂) (F : HallAlgebra k₁)
    {n : Type*} [Fintype n] [DecidableEq n] (g : Matrix.GeneralLinearGroup n k₁) :
    ((map σ F).toClassFunction n).val (g.map (σ : k₁ →+* k₂)) = (F.toClassFunction n).val g := by
  rw [toClassFunction_apply, toClassFunction_apply, Matrix.toLin'_apply', Matrix.toLin'_apply']
  have hg : ((g.map (σ : k₁ →+* k₂) : Matrix.GeneralLinearGroup n k₂) : Matrix n n k₂) =
      (g : Matrix n n k₁).map σ := by
    ext i j
    simp [Matrix.GeneralLinearGroup.map_apply]
  rw [hg, ← map_ofEnd_mulVecLin, map_apply_map]

/-- {lean}`HallAlgebra.map σ` preserves {name}`constOne`. -/
@[simp]
theorem map_constOne (σ : k₁ ≃+* k₂) : map σ (constOne : HallAlgebra k₁) = constOne :=
  ext fun c ↦ by simp [constOne_apply]

/-- {lean}`HallAlgebra.map σ` commutes with $`\operatorname{rankPart}(n)`. -/
@[simp]
theorem map_rankPart (σ : k₁ ≃+* k₂) (n : ℕ) (F : HallAlgebra k₁) :
    map σ (rankPart n F) = rankPart n (map σ F) :=
  ext fun c ↦ by simp [rankPart_apply]

/-- {lean}`HallAlgebra.map σ` preserves {name}`moebius`. -/
@[simp]
theorem map_moebius [Finite k₁] [Finite k₂] (σ : k₁ ≃+* k₂) :
    map σ (moebius : HallAlgebra k₁) = moebius := by
  have h : (constOne : HallAlgebra k₂) * map σ moebius = 1 := by
    rw [← map_constOne σ, ← map_mul (map σ), constOne_mul_moebius, map_one]
  calc map σ (moebius : HallAlgebra k₁)
      = moebius * (constOne * map σ moebius) := by rw [← mul_assoc, moebius_mul_constOne, one_mul]
    _ = moebius := by rw [h, mul_one]

end HallAlgebra

end TauCeti
