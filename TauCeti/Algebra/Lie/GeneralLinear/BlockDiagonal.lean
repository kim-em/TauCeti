/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Matrix
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import TauCeti.Algebra.Lie.GeneralLinear.ExteriorPower
import TauCeti.LinearAlgebra.Matrix.Kronecker.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Block-diagonal actions of general linear Lie algebras

The block-diagonal map sends a matrix $`A` of type {forward_lean (ns := TauCeti)}`Matrix ι ι R` to
the matrix with one copy of $`A` for each element of an auxiliary finite type $`\kappa`. Restricting
the standard $`gl (\iota \times \kappa)` action along this map gives a $`gl \iota` action on every
exterior power of $`\iota \times \kappa \to R`.

In Kronecker notation the block-diagonal map is $`A \mapsto A \otimes 1`; the map
$`B \mapsto 1 \otimes B` from $`gl \kappa` is the block-diagonal map of $`gl \kappa` with the two
factors of $`\iota \times \kappa` exchanged, and the images of the two maps commute.

## Main definitions

* {forward}`TauCeti.glBlockDiagonal`: the block-diagonal map from $`gl \iota` to
  $`gl (\iota \times \kappa)`.
* {forward}`TauCeti.glOneKronecker`: the map $`B \mapsto 1 \otimes B` from $`gl \kappa` to
  $`gl (\iota \times \kappa)`.
* {forward}`TauCeti.glBlockDiagonalLieRingModule` and {forward}`TauCeti.glBlockDiagonalLieModule`:
  the induced action on exterior powers of the standard module.
-/

public section

namespace TauCeti

open Matrix Module exteriorPower

open scoped Kronecker

attribute [local instance 100] LieRing.ofAssociativeRing

variable (R : Type*) [CommRing R]
variable (ι : Type*) [DecidableEq ι] [Fintype ι]
variable (κ : Type*) [DecidableEq κ] [Fintype κ]

/-- The *block-diagonal map* from $`gl \iota` to $`gl (\iota \times \kappa)`, sending a matrix $`A`
to the block diagonal matrix with {lean}`κ` copies of $`A` down the diagonal. On the standard module
$`\iota \times \kappa \to R` this is the action of $`gl \iota` on the first coordinate alone. -/
def glBlockDiagonal : Matrix ι ι R →ₗ⁅R⁆ Matrix (ι × κ) (ι × κ) R :=
  (AlgHom.mk'
    ((blockDiagonalRingHom ι κ R).comp (Pi.constRingHom κ (Matrix ι ι R)))
    (by
      intro c A
      exact blockDiagonal_smul c (fun _ : κ => A))).toLieHom

@[simp]
theorem glBlockDiagonal_apply (A : Matrix ι ι R) :
    glBlockDiagonal R ι κ A = blockDiagonal fun _ : κ => A :=
  (rfl)

variable {R ι κ}

/-- The block-diagonal map takes a matrix unit of $`gl \iota` to the sum, over the auxiliary
coordinate, of the matrix units of $`gl (\iota \times \kappa)` that move a cell from row {lean}`t`
to row {lean}`s` and leave its column alone. -/
theorem glBlockDiagonal_single (s t : ι) :
    glBlockDiagonal R ι κ (single s t 1) = ∑ c : κ, single (s, c) (t, c) (1 : R) := by
  rw [glBlockDiagonal_apply]
  calc (blockDiagonal fun _ : κ => single s t (1 : R))
      = single s t (1 : R) ⊗ₖ (1 : Matrix κ κ R) := (kronecker_one _).symm
    _ = single s t (1 : R) ⊗ₖ ∑ c : κ, single c c (1 : R) := by rw [sum_single_one]
    _ = ∑ c : κ, single s t (1 : R) ⊗ₖ single c c (1 : R) :=
        map_sum (kroneckerBilinear (R := R) (single s t (1 : R))) _ _
    _ = ∑ c : κ, single (s, c) (t, c) (1 : R) := by
        simp [single_kronecker_single]

/-- The block-diagonal map is $`A \mapsto A \otimes 1`. -/
theorem glBlockDiagonal_apply_eq_kronecker (A : Matrix ι ι R) :
    glBlockDiagonal R ι κ A = A ⊗ₖ (1 : Matrix κ κ R) := by
  simp [kronecker_one]

variable (R ι κ) in
/-- The map $`B \mapsto 1 \otimes B` from $`gl \kappa` to $`gl (\iota \times \kappa)`: the
block-diagonal map of $`gl \kappa`, with the two factors of $`\iota \times \kappa` exchanged. On the
standard module $`\iota \times \kappa \to R` this is the action of $`gl \kappa` on the second
coordinate alone. -/
noncomputable def glOneKronecker : Matrix κ κ R →ₗ⁅R⁆ Matrix (ι × κ) (ι × κ) R :=
  (reindexLieEquiv (Equiv.prodComm κ ι)).toLieHom.comp (glBlockDiagonal R κ ι)

@[simp]
theorem glOneKronecker_apply (B : Matrix κ κ R) :
    glOneKronecker R ι κ B = (1 : Matrix ι ι R) ⊗ₖ B := by
  simp [glOneKronecker, one_kronecker]

/-- The map $`B \mapsto 1 \otimes B` takes a matrix unit of $`gl \kappa` to the sum, over the first
coordinate, of the matrix units of $`gl (\iota \times \kappa)` that move a cell from column
{lean}`d` to column {lean}`c` and leave its row alone. -/
theorem glOneKronecker_single (c d : κ) :
    glOneKronecker R ι κ (single c d 1) = ∑ a : ι, single (a, c) (a, d) (1 : R) := by
  rw [glOneKronecker, LieHom.comp_apply, glBlockDiagonal_single, map_sum]
  simp only [LieEquiv.coe_toLieHom, reindexLieEquiv_apply, reindex_apply, submatrix_single_equiv,
    Equiv.symm_symm, Equiv.prodComm_apply, Prod.swap_prod_mk]

/-- The images of the block-diagonal map $`A \mapsto A \otimes 1` and of $`B \mapsto 1 \otimes B`
commute. -/
theorem commute_glBlockDiagonal_glOneKronecker (A : Matrix ι ι R) (B : Matrix κ κ R) :
    Commute (glBlockDiagonal R ι κ A) (glOneKronecker R ι κ B) := by
  rw [glBlockDiagonal_apply_eq_kronecker, glOneKronecker_apply]
  exact commute_kronecker_one_one_kronecker A B

variable (R ι κ) in
/-- The bracket of $`gl \iota` on an exterior power of $`\iota \times \kappa \to R`, pulled back
along the block-diagonal map from the standard $`gl (\iota \times \kappa)`-action. -/
noncomputable scoped instance glBlockDiagonalLieRingModule (N : ℕ) :
    LieRingModule (Matrix ι ι R) (⋀[R]^N (ι × κ → R)) :=
  LieRingModule.compLieHom _ (glBlockDiagonal R ι κ)

variable (R ι κ) in
/-- The compatibility of that bracket with the {lean}`R`-module structures, making an exterior power
of $`\iota \times \kappa \to R` a $`gl \iota`-module over {lean}`R`. -/
noncomputable scoped instance glBlockDiagonalLieModule (N : ℕ) :
    LieModule R (Matrix ι ι R) (⋀[R]^N (ι × κ → R)) :=
  LieModule.compLieHom _ (glBlockDiagonal R ι κ)

/-- The $`gl \iota`-action on an exterior power of $`\iota \times \kappa \to R` is the
$`gl (\iota \times \kappa)`-action of the block-diagonal image. -/
theorem gl_lie_blockDiagonal_def {N : ℕ} (A : Matrix ι ι R) (x : ⋀[R]^N (ι × κ → R)) :
    ⁅A, x⁆ = ⁅glBlockDiagonal R ι κ A, x⁆ :=
  LieRingModule.compLieHom_apply _ _ _ _

/-- A matrix unit of $`gl \iota` acts on an exterior power of $`\iota \times \kappa \to R` as the
sum, over the auxiliary coordinate, of the matrix units of $`gl (\iota \times \kappa)` it is built
from. -/
theorem gl_lie_single {N : ℕ} (s t : ι) (x : ⋀[R]^N (ι × κ → R)) :
    ⁅(single s t 1 : Matrix ι ι R), x⁆
      = ∑ c : κ, ⁅(single (s, c) (t, c) 1 : Matrix (ι × κ) (ι × κ) R), x⁆ := by
  rw [gl_lie_blockDiagonal_def, glBlockDiagonal_single, sum_lie]

end TauCeti
