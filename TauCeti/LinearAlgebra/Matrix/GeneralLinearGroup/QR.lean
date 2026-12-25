/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Analysis.RCLike.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Basic

import TauCeti.Analysis.InnerProductSpace.GramSchmidt.BlockTriangular
import scripts.DocRoles

set_option doc.verso true

/-!
# The weighted block-triangular $`QR` factorization of an invertible matrix

Every invertible matrix $`g : \operatorname{GL} \iota \mathbb{k}` over $`\mathbb{R}` or
$`\mathbb{C}` factors as $`g = U b` with $`U` unitary and $`b` in the block upper-triangular
subgroup {name}`TauCeti.blockTriangularGroup` of 𝕜 and $`wt` for any weight $`wt : \iota \to \alpha`
into a linear order $`\alpha`. Taking $`wt = \operatorname{id}` recovers the classical
upper-triangular $`QR` factorization $`g = U b` with
$`b \in \operatorname{upperTriangularGroup}(\iota, \mathbb{k})`.

The proof applies weighted block-triangular Gram–Schmidt orthonormalization
({name}`Matrix.exists_blockTriangular_conjTranspose_mul_self_eq_one_of_injective`) to $`g` to obtain
$`P : \operatorname{GL} \iota \mathbb{k}` block upper triangular for $`wt` with
$`(g \cdot P)^{H} \cdot (g \cdot P) = 1`; then $`U = g \cdot P` is unitary and
$`b = U^{-1} \cdot g = P^{-1}` lies in $`\operatorname{blockTriangularGroup}(\mathbb{k}, wt)`.

## Main results

* {forward}`Matrix.GeneralLinearGroup.exists_mem_blockTriangularGroup_toUnits_mul_eq`: every
  invertible matrix over $`\mathbb{R}` or $`\mathbb{C}` is a unitary matrix times an element of
  $`\operatorname{blockTriangularGroup}(\mathbb{k}, wt)`.

## References

* R. A. Horn and C. R. Johnson, _Matrix Analysis_, second edition, Cambridge University Press,
  2013, Section 2.1 (the $`QR` factorization).
-/

public section

open Matrix TauCeti

namespace Matrix.GeneralLinearGroup

variable {ι α 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder α] [RCLike 𝕜]

/-- *Weighted block-triangular $`QR` factorization:* every invertible matrix {lean}`g : GL ι 𝕜` over
$`\mathbb{R}` or $`\mathbb{C}` factors as
{lean}`∃ (U : unitaryGroup ι 𝕜) (b : GL ι 𝕜), Unitary.toUnits U * b = g` with
$`U : \operatorname{unitaryGroup}(\iota, \mathbb{k})` and $`b` in
{lean}`TauCeti.blockTriangularGroup 𝕜 wt`.
-/
theorem exists_mem_blockTriangularGroup_toUnits_mul_eq (g : GL ι 𝕜) (wt : ι → α) :
    ∃ U : unitaryGroup ι 𝕜, ∃ b ∈ blockTriangularGroup 𝕜 wt, Unitary.toUnits U * b = g := by
  obtain ⟨P, hP_tri, hP_orth⟩ :=
    Matrix.exists_blockTriangular_conjTranspose_mul_self_eq_one_of_injective wt
      (mulVec_injective_of_isUnit g.isUnit)
  have hU : (g : Matrix ι ι 𝕜) * P ∈ unitaryGroup ι 𝕜 :=
    Matrix.mem_unitaryGroup_iff'.mpr (by simpa only [Matrix.star_eq_conjTranspose] using hP_orth)
  set U : unitaryGroup ι 𝕜 := ⟨_, hU⟩
  have hinv : (Unitary.toUnits U)⁻¹ * g = P⁻¹ := by
    have hmul : (Unitary.toUnits U : GL ι 𝕜) = g * P :=
      Units.ext (Unitary.val_toUnits_apply U)
    rw [hmul, _root_.mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
  have hB : (Unitary.toUnits U)⁻¹ * g ∈ blockTriangularGroup 𝕜 wt := by
    rw [hinv]
    exact (blockTriangularGroup 𝕜 wt).inv_mem (mem_blockTriangularGroup_iff.mpr hP_tri)
  exact ⟨U, _, hB, mul_inv_cancel_left _ _⟩

end Matrix.GeneralLinearGroup
