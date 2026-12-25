/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Similitude.Basic
import TauCeti.Data.Matrix.Block
-- Used in the body of `TauCeti.GSp.blockUpperTriangularOf`: the Levi element `diag(A, (A⁻¹)ᵀ)`.
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Levi
import scripts.DocRoles

set_option doc.verso true

/-!
# The Siegel parabolic subgroup of the symplectic similitude group

Write a similitude $`\gamma \in \operatorname{GSp}(l \oplus l, R)` in $`l \times l` blocks as
$`\gamma = \begin{pmatrix} A & B \\ C & D \end{pmatrix}`, with multiplier $`c(\gamma)`. Reading the
defining identity $`\gamma J \gamma^T = c(\gamma) \cdot J` block by block gives
$`A D^T - B C^T = c(\gamma) \cdot 1`
({forward}`TauCeti.GSp.toBlocks₁₁_mul_transpose_toBlocks₂₂_sub`).

The block upper-triangular similitudes, those with $`C = 0`, form the *Siegel parabolic subgroup*
({forward}`TauCeti.GSp.siegelParabolic`). On it $`A D^T = c(\gamma) \cdot 1`, and the upper-left
block $`A` is a group morphism to $`\operatorname{GL}(l, R)` ({forward}`TauCeti.GSp.upperLeftHom`):
the lower-left block vanishes, so $`(\gamma\delta)_{11} = A_\gamma A_\delta`.

The block upper-triangular similitudes *of multiplier one*
({forward}`TauCeti.GSp.siegelParabolicSimilitudeOne`) are the symplectic matrices among them: the
Siegel parabolic subgroup of the symplectic group, read inside the similitude group. Read block by
block, the symplectic condition determines such a similitude
$`\gamma = \begin{pmatrix} A & B \\ 0 & D \end{pmatrix}` by its upper-left block $`A` and a
symmetric matrix $`S`, namely $`\gamma = \begin{pmatrix} A & A S \\ 0 & (A^{-1})^T \end{pmatrix}`.
The parametrization {forward}`TauCeti.GSp.blockUpperTriangularOf` exhausts the group
({forward}`TauCeti.GSp.exists_eq_blockUpperTriangularOf`) and is injective
({forward}`TauCeti.GSp.blockUpperTriangularOf_inj`). A ring morphism from $`R` to $`T` carries this
similitude to the one attached to the entrywise images of $`A` and $`S` over $`T`
({forward}`TauCeti.GSp.map_blockUpperTriangularOf`).

## Main definitions

* {forward}`TauCeti.GSp.siegelParabolic`: the similitudes with vanishing lower-left block.
* {forward}`TauCeti.GSp.upperLeftHom`: the upper-left block, a morphism from the Siegel parabolic to
  $`\operatorname{GL}`.
* {forward}`TauCeti.GSp.siegelParabolicSimilitudeOne`: the block upper-triangular similitudes of
  multiplier one.
* {forward}`TauCeti.GSp.blockUpperTriangularOf`: the similitude
  $`\begin{pmatrix} A & A S \\ 0 & (A^{-1})^T \end{pmatrix}`, for $`A \in \operatorname{GL} l R` and
  a symmetric $`S`.

## Main results

* {forward}`TauCeti.GSp.toBlocks₁₁_mul_transpose_toBlocks₂₂_sub`:
  $`A D^T - B C^T = c(\gamma) \cdot 1`.
* {forward}`TauCeti.GSp.toBlocks₁₁_mul_transpose_toBlocks₂₂_of_toBlocks₂₁_eq_zero`:
  $`A D^T = c(\gamma) \cdot 1` when $`C = 0`.
* {forward}`TauCeti.GSp.mem_siegelParabolicSimilitudeOne_iff`: the membership condition.
* {forward}`TauCeti.GSp.coe_blockUpperTriangularOf`,
  {forward}`TauCeti.GSp.blockUpperTriangularOf_inj`,
  {forward}`TauCeti.GSp.blockUpperTriangularOf_mem_GLSymplectic`,
  {forward}`TauCeti.GSp.multiplier_blockUpperTriangularOf` and
  {forward}`TauCeti.GSp.map_blockUpperTriangularOf`: the API of
  {forward (full := TauCeti.GSp.blockUpperTriangularOf)}`blockUpperTriangularOf`, which is
  symplectic and block upper-triangular of multiplier one
  ({forward}`TauCeti.GSp.blockUpperTriangularOf_mem_siegelParabolicSimilitudeOne`).
* {forward}`TauCeti.GSp.exists_eq_blockUpperTriangularOf`: the block form of every block
  upper-triangular similitude of multiplier one.

## References

* P. Scholze, _On torsion in the cohomology of locally symmetric varieties_, Ann. of Math. 182
  (2015), §3.1: the block upper-triangular condition defining $`\Gamma_0(p^m)`.
-/

public section

open Matrix

namespace TauCeti

namespace GSp

universe u v

variable {l : Type*} [DecidableEq l] [Fintype l] {R : Type u} [CommRing R] [Nonempty l]

/-! ### The block form of the similitude condition -/

/-- *The block form of the similitude condition*: for a similitude
$`\gamma = \begin{pmatrix} A & B \\ C & D \end{pmatrix}` with multiplier $`c`,
$`A D^T - B C^T = c \cdot 1`. -/
theorem toBlocks₁₁_mul_transpose_toBlocks₂₂_sub (M : GSp l R) :
    ((M : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R).toBlocks₁₁ *
        ((M : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R).toBlocks₂₂ᵀ -
      ((M : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R).toBlocks₁₂ *
        ((M : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R).toBlocks₂₁ᵀ =
      (multiplier l R M : R) • 1 := by
  have h := congrArg Matrix.toBlocks₁₂ (mul_J_mul_transpose M)
  rw [← fromBlocks_toBlocks ((M : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R)] at h
  simp only [Matrix.J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_smul,
    toBlocks_fromBlocks₁₂, Matrix.mul_zero, Matrix.mul_neg, Matrix.mul_one, zero_add, add_zero,
    smul_neg, Matrix.neg_mul] at h
  rw [← neg_inj, ← h]
  abel

/-- For a block upper-triangular similitude $`\gamma = \begin{pmatrix} A & B \\ 0 & D \end{pmatrix}`
with multiplier $`c`, $`A D^T = c \cdot 1`. -/
theorem toBlocks₁₁_mul_transpose_toBlocks₂₂_of_toBlocks₂₁_eq_zero {M : GSp l R}
    (hM : ((M : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R).toBlocks₂₁ = 0) :
    ((M : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R).toBlocks₁₁ *
        ((M : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R).toBlocks₂₂ᵀ =
      (multiplier l R M : R) • 1 := by
  simpa [hM] using toBlocks₁₁_mul_transpose_toBlocks₂₂_sub M

/-! ### The Siegel parabolic and its upper-left block -/

variable (l R) in
/-- The *Siegel parabolic subgroup*: the similitudes $`\begin{pmatrix} A & B \\ 0 & D \end{pmatrix}`
with vanishing lower-left block. -/
def siegelParabolic : Subgroup (GSp l R) where
  carrier := {M | ((M : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R).toBlocks₂₁ = 0}
  mul_mem' {M N} hM hN := by
    simp only [Set.mem_ofPred_eq, Subgroup.coe_mul, Units.val_mul, toBlocks₂₁_mul] at hM hN ⊢
    rw [hM, hN, Matrix.zero_mul, Matrix.mul_zero, add_zero]
  one_mem' := by
    simp only [Set.mem_ofPred_eq, OneMemClass.coe_one, Units.val_one]
    exact toBlocks₂₁_one
  inv_mem' {M} hM := by
    simp only [Set.mem_ofPred_eq] at hM ⊢
    rw [coe_inv_eq_neg_smul_J_mul_transpose_mul_J,
      ← fromBlocks_toBlocks ((M : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R), hM]
    simp [Matrix.J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_smul, fromBlocks_neg]

/-- Membership in the Siegel parabolic: the lower-left block vanishes. -/
@[simp]
theorem mem_siegelParabolic_iff {M : GSp l R} :
    M ∈ siegelParabolic l R ↔ ((M : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R).toBlocks₂₁ = 0 :=
  Iff.rfl

/-- The upper-left block of an element of the Siegel parabolic is invertible, with inverse the
upper-left block of its inverse. -/
private theorem toBlocks₁₁_mul_toBlocks₁₁_inv (M : siegelParabolic l R) :
    ((M : GSp l R) : GL (l ⊕ l) R).val.toBlocks₁₁ *
        ((M⁻¹ : siegelParabolic l R) : GSp l R).val.val.toBlocks₁₁ = 1 := by
  rw [← toBlocks₁₁_mul_of_toBlocks₂₁_eq_zero (M⁻¹).property]
  simp only [InvMemClass.coe_inv, Units.mul_inv]
  exact toBlocks₁₁_one

variable (l R) in
/-- The *upper-left block* $`A` of an element $`\begin{pmatrix} A & B \\ 0 & D \end{pmatrix}` of the
Siegel parabolic, as a group morphism to {lean}`GL l R`. -/
def upperLeftHom : siegelParabolic l R →* GL l R where
  toFun M := ⟨((M : GSp l R) : GL (l ⊕ l) R).val.toBlocks₁₁,
    ((M⁻¹ : siegelParabolic l R) : GSp l R).val.val.toBlocks₁₁,
    toBlocks₁₁_mul_toBlocks₁₁_inv M, by
      simpa only [inv_inv] using toBlocks₁₁_mul_toBlocks₁₁_inv M⁻¹⟩
  map_one' := Units.ext <| by
    simp only [OneMemClass.coe_one, Units.val_one]
    exact toBlocks₁₁_one
  map_mul' M N := Units.ext <| by
    simp only [Subgroup.coe_mul, Units.val_mul]
    exact toBlocks₁₁_mul_of_toBlocks₂₁_eq_zero N.property

/-- The upper-left block morphism takes an element to its upper-left block. -/
@[simp]
theorem coe_upperLeftHom (M : siegelParabolic l R) :
    (upperLeftHom l R M : Matrix l l R) = ((M : GSp l R) : GL (l ⊕ l) R).val.toBlocks₁₁ :=
  (rfl)

/-! ### The block upper-triangular similitudes of multiplier one -/

section SiegelParabolicSimilitudeOne

variable (l R) in
/-- The *block upper-triangular similitudes of multiplier one*: the elements of the Siegel parabolic
whose similitude multiplier is $`1`. These are the symplectic similitudes
$`\gamma = \begin{pmatrix} A & B \\ 0 & D \end{pmatrix}`, that is, the Siegel parabolic subgroup of
the symplectic group, read inside the similitude group. -/
noncomputable def siegelParabolicSimilitudeOne : Subgroup (GSp l R) :=
  siegelParabolic l R ⊓ (multiplier l R).ker

/-- Membership in the block upper-triangular similitudes of multiplier one: the lower-left block
vanishes and the multiplier is $`1`. -/
@[simp]
theorem mem_siegelParabolicSimilitudeOne_iff {M : GSp l R} :
    M ∈ siegelParabolicSimilitudeOne l R ↔
      ((M : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R).toBlocks₂₁ = 0 ∧
        multiplier l R M = 1 := by
  simp [siegelParabolicSimilitudeOne]

-- The similitude `(A, A S; 0, (A⁻¹)ᵀ)` and its behaviour under ring morphisms do not need the
-- multiplier, hence not `Nonempty l`.
section

variable {T : Type v} [CommRing T]

omit [Nonempty l]

variable (l R) in
/-- The *block upper-triangular similitude*
$`\begin{pmatrix} A & A S \\ 0 & (A^{-1})^T \end{pmatrix}`, attached to an invertible matrix
{lean}`A` and a symmetric matrix {lean}`S`: the product of the Levi element
$`\operatorname{diag}(A, (A^{-1})^T)` ({name}`TauCeti.GLSymplectic.leviHom`) and of the upper
unipotent element $`\begin{pmatrix} 1 & S \\ 0 & 1 \end{pmatrix}`
({name}`TauCeti.GLSymplectic.upperUnipotent`). It is symplectic
({forward}`TauCeti.GSp.blockUpperTriangularOf_mem_GLSymplectic`), hence of multiplier one
({forward}`TauCeti.GSp.multiplier_blockUpperTriangularOf`). -/
noncomputable def blockUpperTriangularOf (A : GL l R) (S : Matrix l l R) (hS : S.IsSymm) :
    GSp l R :=
  Subgroup.inclusion (GLSymplectic_le_GSp l R)
    (GLSymplectic.leviHom A * GLSymplectic.upperUnipotent S hS)

/-- The matrix underlying the similitude {name}`blockUpperTriangularOf` applied to $`A` and $`S` is
$`\begin{pmatrix} A & A S \\ 0 & (A^{-1})^T \end{pmatrix}`. -/
@[simp]
theorem coe_blockUpperTriangularOf (A : GL l R) (S : Matrix l l R) (hS : S.IsSymm) :
    ((blockUpperTriangularOf l R A S hS : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R) =
      fromBlocks (A : Matrix l l R) ((A : Matrix l l R) * S) 0
        (((A⁻¹ : GL l R) : Matrix l l R)ᵀ) := by
  simp [blockUpperTriangularOf, fromBlocks_multiply]

/-- {name}`blockUpperTriangularOf` is injective in its blocks: the similitudes
{lean}`blockUpperTriangularOf l R A S hS` and {lean}`blockUpperTriangularOf l R A' S' hS'`
coincide only when $`A = A'` and $`S = S'`. -/
@[simp]
theorem blockUpperTriangularOf_inj {A A' : GL l R} {S S' : Matrix l l R}
    (hS : S.IsSymm) (hS' : S'.IsSymm) :
    blockUpperTriangularOf l R A S hS = blockUpperTriangularOf l R A' S' hS' ↔ A = A' ∧ S = S' := by
  -- Two such similitudes with the same blocks differ only in their symmetry proofs.
  refine ⟨fun h => ?_, fun ⟨hA, hSym⟩ => by subst hA; subst hSym; rfl⟩
  have h' := congrArg (fun M : GSp l R =>
    ((M : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R)) h
  simp only [coe_blockUpperTriangularOf] at h'
  obtain ⟨h₁, h₂, -, -⟩ := Matrix.fromBlocks_inj.1 h'
  have hA : A = A' := Units.ext h₁
  subst hA
  -- Cancel the invertible block `A`.
  exact ⟨rfl, Matrix.mul_right_injective_of_inv ((A⁻¹ : GL l R) : Matrix l l R) _ (by simp) h₂⟩

/-- The similitude {name}`blockUpperTriangularOf` applied to $`A` and $`S` is symplectic. -/
theorem blockUpperTriangularOf_mem_GLSymplectic (A : GL l R) (S : Matrix l l R)
    (hS : S.IsSymm) :
    (blockUpperTriangularOf l R A S hS : GL (l ⊕ l) R) ∈ GLSymplectic l R := by
  rw [blockUpperTriangularOf, Subgroup.coe_inclusion]
  exact Subgroup.mul_mem _ (GLSymplectic.leviHom A).property
    (GLSymplectic.upperUnipotent S hS).property

/-- Reduction along a ring morphism carries
$`\begin{pmatrix} A & A S \\ 0 & (A^{-1})^T \end{pmatrix}` to the block upper-triangular similitude
attached to the entrywise images of {lean}`A` and {lean}`S`. -/
@[simp]
theorem map_blockUpperTriangularOf (f : R →+* T) (A : GL l R) (S : Matrix l l R) (hS : S.IsSymm) :
    map l f (blockUpperTriangularOf l R A S hS) =
      blockUpperTriangularOf l T (Matrix.GeneralLinearGroup.map f A) (S.map f) (hS.map f) := by
  refine Subtype.ext (Units.ext ?_)
  -- On symplectic matrices `map` is `TauCeti.GLSymplectic.map`, a morphism that carries the Levi
  -- element and the upper unipotent element to those of the images.
  simp [blockUpperTriangularOf, Subgroup.coe_inclusion, ← GLSymplectic.coe_map]

end

/-- The multiplier of {name}`blockUpperTriangularOf` applied to $`A` and $`S` is $`1`. -/
@[simp]
theorem multiplier_blockUpperTriangularOf (A : GL l R) (S : Matrix l l R) (hS : S.IsSymm) :
    multiplier l R (blockUpperTriangularOf l R A S hS) = 1 :=
  (mem_GLSymplectic_iff _).1 (blockUpperTriangularOf_mem_GLSymplectic A S hS)

/-- {name}`blockUpperTriangularOf` applied to $`A` and $`S` is block upper-triangular of multiplier
one. -/
theorem blockUpperTriangularOf_mem_siegelParabolicSimilitudeOne (A : GL l R) (S : Matrix l l R)
    (hS : S.IsSymm) : blockUpperTriangularOf l R A S hS ∈ siegelParabolicSimilitudeOne l R := by
  simp only [mem_siegelParabolicSimilitudeOne_iff, coe_blockUpperTriangularOf,
    toBlocks_fromBlocks₂₁, multiplier_blockUpperTriangularOf, and_self]

/-- *The block form of a block upper-triangular similitude of multiplier one.* Such a similitude is
the product of a Levi element $`\operatorname{diag}(A, (A^{-1})^T)` and of an upper unipotent
element $`\begin{pmatrix} 1 & S \\ 0 & 1 \end{pmatrix}` with $`S` symmetric: it is
{name}`blockUpperTriangularOf` applied to $`A` and $`S` for an invertible matrix $`A` and a
symmetric matrix $`S`. By {name}`TauCeti.GSp.coe_blockUpperTriangularOf`, $`A` is then its
upper-left block and $`A S` its upper-right block. -/
theorem exists_eq_blockUpperTriangularOf {M : GSp l R}
    (hM : M ∈ siegelParabolicSimilitudeOne l R) :
    ∃ (A : GL l R) (S : Matrix l l R) (hS : S.IsSymm), M = blockUpperTriangularOf l R A S hS := by
  obtain ⟨hC, hc⟩ := mem_siegelParabolicSimilitudeOne_iff.1 hM
  -- The upper-left block of `M` is invertible: it is the upper-left block in the Siegel parabolic.
  obtain ⟨A, h₁₁⟩ : ∃ A : GL l R, (A : Matrix l l R) =
      ((M : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R).toBlocks₁₁ :=
    ⟨GSp.upperLeftHom l R ⟨M, mem_siegelParabolic_iff.2 hC⟩, GSp.coe_upperLeftHom _⟩
  have hinv : (A : Matrix l l R) * ((A⁻¹ : GL l R) : Matrix l l R) = 1 := by simp
  -- `M` is symplectic, so `A⁻¹` times its upper-right block is symmetric and its lower-right
  -- block is `(A⁻¹)ᵀ`.
  have hsp := GLSymplectic.mem_iff_mem_symplecticGroup.1 ((mem_GLSymplectic_iff M).2 hc)
  have hA : ((M : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R).toBlocks₁₁ *
      ((A⁻¹ : GL l R) : Matrix l l R) = 1 := by rw [← h₁₁]; exact hinv
  have hS := SymplecticGroup.isSymm_mul_toBlocks₁₂ hsp hA
  have hD := SymplecticGroup.toBlocks₂₂_eq_add_transpose hsp hA
  simp only [hC, Matrix.zero_mul, zero_add] at hD
  refine ⟨A, ((A⁻¹ : GL l R) : Matrix l l R) *
    ((M : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R).toBlocks₁₂, hS,
    Subtype.ext (Units.ext ?_)⟩
  rw [coe_blockUpperTriangularOf]
  refine (Matrix.fromBlocks_toBlocks
    ((M : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R)).symm.trans ?_
  refine (Matrix.fromBlocks_inj).2 ⟨h₁₁.symm, ?_, hC, hD⟩
  rw [← Matrix.mul_assoc, hinv, Matrix.one_mul]

end SiegelParabolicSimilitudeOne

end GSp

end TauCeti
