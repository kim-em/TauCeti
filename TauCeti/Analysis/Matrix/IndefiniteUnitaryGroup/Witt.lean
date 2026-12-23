/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Form
import TauCeti.Algebra.Star.Unitary.Basic
import TauCeti.Analysis.Matrix.GramFactorization.Fiber
import TauCeti.LinearAlgebra.Matrix.Diagonal
import TauCeti.LinearAlgebra.Matrix.Diagonal.Sign
import scripts.DocRoles

set_option doc.verso true

/-!
# Witt's theorem in the maximal compact subgroup of an indefinite unitary group

For the signature matrix $`J = \operatorname{diag}(s)` of a sign vector $`s : n \to \mathbb{Z}^x`,
the unitary matrices commuting with $`J` are those of $`U(n) \cap U(J)`, the maximal compact
subgroup of the indefinite unitary group $`U(J)`. Restricting $`X` to the coordinates of either sign
and taking the Gram matrix of the columns gives $`(X^H X \pm X^H J X) / 2`. So two matrices with the
same Gram matrices for the identity and for $`J` differ by an element of $`U(n) \cap U(J)`. In
particular, any two isotropic frames for $`J` with orthonormal columns do.

Applied at an infinite place, with $`P` the frames with orthonormal columns and
$`C = U(n) \cap U(J)`, this supplies the Witt hypothesis of the abstract factorization
{name (scope := "TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.IsotropicSplitting.Iwasawa")}`TauCeti.IsotropicSplitting.exists_mul_mul_k_eq_k_mul_of_witt`.

## Main results

* {forward}`TauCeti.exists_mem_unitaryGroup_commute_diagonal_mul_eq`: equal Gram matrices for the
  identity and for $`\operatorname{diag}(s)` give a unitary matrix commuting with
  $`\operatorname{diag}(s)` and carrying $`X` to $`Y`.
* {forward}`TauCeti.exists_mem_unitarySubgroup_subgroupOf_unitaryGroupOf_diagonal_mul_eq`: the same,
  with the carrying matrix in the subgroup $`U(n) \cap U(\operatorname{diag}(s))` of
  $`U(\operatorname{diag}(s))`.

## Provenance

Adapted from the source's lemma on unitary factorization of isotropic frames in
[src/Lib/Adelic/Witt/IwasawaDecomposition.lean][IwasawaDecomposition] of grh-lean
(https://github.com/lsernau/grh-lean, commit 72fead1, Apache 2.0, Copyright 2026 Anthropic, PBC).

[IwasawaDecomposition]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Adelic/Witt/IwasawaDecomposition.lean
-/

public section

open Matrix

namespace TauCeti

variable {𝕜 : Type*} [RCLike 𝕜] {n p : Type*} [Fintype n] [DecidableEq n]

/-- *Witt's theorem in $`U(n) \cap U(\operatorname{diag}(s))`.* For a sign vector {lean}`s`, two
matrices with the same Gram matrices for the identity and for {forward_lean}`diag s` differ by a
unitary matrix commuting with {forward_lean}`diag s`. -/
theorem exists_mem_unitaryGroup_commute_diagonal_mul_eq (s : n → ℤˣ) {X Y : Matrix n p 𝕜}
    (h₁ : Xᴴ * X = Yᴴ * Y)
    (h₂ : Xᴴ * diagonal (fun i ↦ ((s i : ℤ) : 𝕜)) * X =
      Yᴴ * diagonal (fun i ↦ ((s i : ℤ) : 𝕜)) * Y) :
    ∃ U ∈ unitaryGroup n 𝕜, Commute (diagonal fun i ↦ ((s i : ℤ) : 𝕜)) U ∧ U * X = Y := by
  obtain ⟨U, hU, hzero, hUXY⟩ :=
    exists_mem_unitaryGroup_apply_eq_zero_and_mul_eq_of_conjTranspose_submatrix_mul_self_eq s
      fun c ↦ smul_right_injective _ (two_ne_zero (α := 𝕜))
        ((two_smul_conjTranspose_submatrix_mul_submatrix_eq s c X X).trans
          ((congrArg₂ _ h₁ (congrArg _ h₂)).trans
            (two_smul_conjTranspose_submatrix_mul_submatrix_eq s c Y Y).symm))
  refine ⟨U, hU, commute_diagonal_of_apply_eq_zero fun i j hij ↦ hzero i j ?_, hUXY⟩
  rintro hs
  exact hij (by rw [hs])

/-- *Witt's theorem in the maximal compact subgroup of $`U(\operatorname{diag}(s))`.* For a sign
vector {lean}`s`, two matrices with the same Gram matrices for the identity and for
{forward_lean}`diag s` (for instance two isotropic frames with orthonormal columns) differ by an
element of the subgroup $`U(n) \cap U(\operatorname{diag}(s))` of $`U(\operatorname{diag}(s))`. -/
theorem exists_mem_unitarySubgroup_subgroupOf_unitaryGroupOf_diagonal_mul_eq (s : n → ℤˣ)
    {X Y : Matrix n p 𝕜} (h₁ : Xᴴ * X = Yᴴ * Y)
    (h₂ : Xᴴ * diagonal (fun i ↦ ((s i : ℤ) : 𝕜)) * X =
      Yᴴ * diagonal (fun i ↦ ((s i : ℤ) : 𝕜)) * Y) :
    ∃ κ ∈ (unitarySubgroup (GL n 𝕜)).subgroupOf
        (unitaryGroupOf (diagonal fun i ↦ ((s i : ℤ) : 𝕜))),
      ((κ : GL n 𝕜) : Matrix n n 𝕜) * X = Y := by
  obtain ⟨U, hU, hcomm, hUXY⟩ := exists_mem_unitaryGroup_commute_diagonal_mul_eq s h₁ h₂
  -- `U` lies in the unitary part of `U(diag s)`, which matches the subgroup `U(n) ∩ U(diag s)`.
  let u : (unitaryGroupOf (diagonal fun i ↦ ((s i : ℤ) : 𝕜))).unitaryPart :=
    ⟨⟨U, hU⟩, Subgroup.mem_unitaryPart.mpr <| by
      rw [mem_unitaryGroupOf_iff, Unitary.val_toUnits_apply]
      exact (commute_unitary_iff_star_left_conjugate hU).mp hcomm.symm⟩
  let κ := (unitaryGroupOf (diagonal fun i ↦ ((s i : ℤ) : 𝕜))).unitarySubgroupSubgroupOfEquiv.symm u
  refine ⟨κ, κ.property, ?_⟩
  rw [Subgroup.coe_unitarySubgroupSubgroupOfEquiv_symm_apply, Unitary.val_toUnits_apply, hUXY]

end TauCeti
