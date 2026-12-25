/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.LinearAlgebra.Matrix.Adjugate.FinTwo
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.LinearAlgebra.Projectivization.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The adjugate line of a singular two-by-two matrix

A nonzero two-by-two matrix $`A` over a field with $`\det A = 0` has rank one, and so does its
adjugate: $`\operatorname{adj}(A)` is nonzero and $`\det(\operatorname{adj}(A)) = \det A = 0`. The
image of $`\operatorname{adj}(A)` is therefore a line, the kernel of $`A` (since
$`A \cdot \operatorname{adj}(A) = \det A \cdot 1 = 0`), and defines a point
{forward_lean (ns := Matrix)}`Matrix.adjugateLine A` of the projective line $`\mathbb{P}^1(K)`.

The motivating case is the reduction modulo a prime $`p` of an integral matrix $`M` of determinant
$`p`. Its transpose is nonzero and singular modulo $`p`
({name (scope := "TauCeti.LinearAlgebra.Matrix.Determinant.Basic")}`Matrix.map_ne_zero_of_det_eq`
and
{name (scope := "TauCeti.LinearAlgebra.Matrix.Determinant.Basic")}`Matrix.det_map_eq_zero_of_det_eq`),
and the point of $`\mathbb{P}^1(\mathbb{F}_p)` given by the image of
$`\operatorname{adj}(M)^{T}` modulo $`p` records which index-$`p` sublattice $`M` describes.
Multiplying $`M` on the right by a matrix invertible modulo $`p` does not move this point
({forward}`Matrix.adjugateLine_mul_left`, applied to the transpose).

## Main definitions

* {forward_lean (ns := Matrix)}`Matrix.adjugateLine A`: for a nonzero singular two-by-two
  matrix $`A`, the image of $`\operatorname{adj}(A)` as a point of $`\mathbb{P}^1(K)`.

## Main results

* {forward}`Matrix.submodule_adjugateLine`: the line of
  {forward_lean (ns := Matrix)}`Matrix.adjugateLine A` is the image of $`\operatorname{adj}(A)`.
* {forward}`Matrix.submodule_adjugateLine_eq_ker`, {forward}`Matrix.mem_submodule_adjugateLine_iff`:
  the line of {forward_lean (ns := Matrix)}`Matrix.adjugateLine A` is also the kernel of $`A`.
* {forward}`Matrix.adjugateLine_eq_mk`: it is the class of any nonzero vector in the image of
  $`\operatorname{adj}(A)`.
* {forward}`Matrix.adjugateLine_mul_left`: left multiplication that keeps the matrix nonzero does
  not change it.
-/

public section

open scoped LinearAlgebra.Projectivization

namespace Matrix

variable {K : Type*} [Field K] {A : Matrix (Fin 2) (Fin 2) K}

/-- The image of the adjugate of a nonzero singular two-by-two matrix is a line: both {lean}`A` and
$`\operatorname{adj}(A)` are nonzero, so have rank at least one, and their ranks add up to at most
two since $`A \cdot \operatorname{adj}(A) = 0`. -/
theorem finrank_range_adjugate_mulVecLin (h0 : A ≠ 0) (hdet : A.det = 0) :
    Module.finrank K (LinearMap.range (adjugate A).mulVecLin) = 1 := by
  have hA : A.rank ≠ 0 := rank_eq_zero_iff.not.mpr h0
  have hadj : (adjugate A).rank ≠ 0 := rank_eq_zero_iff.not.mpr (adjugate_ne_zero_of_fin_two h0)
  have hle := rank_add_rank_le_card_of_mul_eq_zero (by rw [mul_adjugate, hdet, zero_smul] :
    A * adjugate A = 0)
  rw [Fintype.card_fin] at hle
  rw [finrank_range_mulVecLin]
  omega

/-- The *adjugate line* of a nonzero singular two-by-two matrix {lean}`A`: the image of
$`\operatorname{adj}(A)`, as a point of the projective line. It is also the kernel of {lean}`A`
({forward}`Matrix.submodule_adjugateLine_eq_ker`). -/
noncomputable def adjugateLine (A : Matrix (Fin 2) (Fin 2) K) (h0 : A ≠ 0) (hdet : A.det = 0) :
    ℙ K (Fin 2 → K) :=
  Projectivization.mk'' _ (finrank_range_adjugate_mulVecLin h0 hdet)

variable (h0 : A ≠ 0) (hdet : A.det = 0)

/-- The line of {lean}`Matrix.adjugateLine A` is the image of $`\operatorname{adj}(A)`. -/
@[simp]
theorem submodule_adjugateLine :
    (A.adjugateLine h0 hdet).submodule = LinearMap.range (adjugate A).mulVecLin :=
  Projectivization.submodule_mk'' _ _

/-- The adjugate line is the class of any nonzero vector in the image of the adjugate. -/
theorem adjugateLine_eq_mk {v : Fin 2 → K} (hv : v ≠ 0)
    (hmem : v ∈ LinearMap.range (adjugate A).mulVecLin) :
    A.adjugateLine h0 hdet = Projectivization.mk K v hv :=
  (Projectivization.mem_submodule_iff.1 (by rwa [submodule_adjugateLine]) hv).symm

/-- The line of {lean}`Matrix.adjugateLine A` is the kernel of {lean}`A`: the kernel contains the
image of $`\operatorname{adj}(A)`, a line, and is itself at most a line because $`A \ne 0`. -/
theorem submodule_adjugateLine_eq_ker :
    (A.adjugateLine h0 hdet).submodule = LinearMap.ker A.mulVecLin := by
  have hfin : Module.finrank K (LinearMap.ker A.mulVecLin) ≤ 1 := by
    rw [finrank_ker_mulVecLin, Fintype.card_fin]
    have := rank_eq_zero_iff.not.mpr h0
    omega
  rw [submodule_adjugateLine]
  exact Submodule.eq_of_le_of_finrank_le (range_adjugate_mulVecLin_le_ker hdet)
    (hfin.trans (finrank_range_adjugate_mulVecLin h0 hdet).ge)

/-- The adjugate line of {lean}`A` is the kernel of {lean}`A`. -/
theorem mem_submodule_adjugateLine_iff (v : Fin 2 → K) :
    v ∈ (A.adjugateLine h0 hdet).submodule ↔ A *ᵥ v = 0 := by
  rw [submodule_adjugateLine_eq_ker, LinearMap.mem_ker, mulVecLin_apply]

/-- Multiplying a nonzero singular matrix {lean}`A` on the left by a matrix {lean}`B` does not
change its adjugate line, as long as $`B \cdot A` is still nonzero: the image of
$`\operatorname{adj}(B \cdot A) = \operatorname{adj}(A) \cdot \operatorname{adj}(B)` is contained in
that of $`\operatorname{adj}(A)`, and both are lines. -/
theorem adjugateLine_mul_left {B : Matrix (Fin 2) (Fin 2) K} (h0' : B * A ≠ 0)
    (hdet' : (B * A).det = 0) :
    (B * A).adjugateLine h0' hdet' = A.adjugateLine h0 hdet := by
  have hBA : LinearMap.range (adjugate (B * A)).mulVecLin ≤
      LinearMap.range (adjugate A).mulVecLin := by
    rintro _ ⟨w, rfl⟩
    exact ⟨adjugate B *ᵥ w, by
      simp only [mulVecLin_apply, mulVec_mulVec, adjugate_mul_distrib]⟩
  apply Projectivization.submodule_injective
  rw [submodule_adjugateLine, submodule_adjugateLine]
  exact Submodule.eq_of_le_of_finrank_eq hBA (by
    rw [finrank_range_adjugate_mulVecLin h0' hdet', finrank_range_adjugate_mulVecLin h0 hdet])

end Matrix
