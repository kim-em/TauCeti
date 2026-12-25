/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.MvPolynomial.Subst
public import TauCeti.RingTheory.MvPolynomial.Block.Subst
import TauCeti.LinearAlgebra.Matrix.Kronecker.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Simultaneous two-sided matrix substitutions on families of variable matrices

Let $`R` be a commutative semiring. For a single $`N \times L` generic variable matrix
{name}`Matrix.mvPolynomialX` for $`N`, $`L`, $`R`,
{forward}`Matrix.mvPolynomialSubst_eq_linearSubst` bridges the rectangular two-sided substitution
{forward}`Matrix.mvPolynomialSubst` of $`A` and $`B` ($`X \mapsto A \cdot X \cdot B`) to
{name}`MvPolynomial.linearSubst` of the Kronecker product $`A \otimes B^{\mathsf{T}}`.

For a family of $`N \times L` variable matrices indexed by $`\tau : \Phi`,
{forward}`TauCeti.familyMvPolynomialSubst` of $`A` and $`B` is the simultaneous two-sided
substitution $`X_\tau \mapsto A(\tau) \cdot X_\tau \cdot B(\tau)` on
$`R[X_{(\tau, i, j)} : (\tau, i, j) \in \Phi \times N \times L]`, defined via
{name}`MvPolynomial.blockLinearForm`.

## Main definitions

* {forward}`TauCeti.familyMvPolynomialSubst`: the simultaneous two-sided substitution
  $`X_\tau \mapsto A(\tau) \cdot X_\tau \cdot B(\tau)` on
  $`R[X_{(\tau, i, j)} : (\tau, i, j) \in \Phi \times N \times L]`, defined via
  {name}`MvPolynomial.blockLinearForm`.

## Main results

* {forward}`Matrix.mvPolynomialSubst_eq_linearSubst`: bridge between
  $`\operatorname{mvPolynomialSubst}(A, B)` and {name}`MvPolynomial.linearSubst` of
  $`A \otimes B^{\mathsf{T}}`.
* {forward}`TauCeti.familyMvPolynomialSubst_eq_aeval_blockLinearForm`,
  {forward}`TauCeti.familyMvPolynomialSubst_X`,
  {forward}`TauCeti.mvPolynomialX_map_familyMvPolynomialSubst`,
  {forward}`TauCeti.familyMvPolynomialSubst_one_one`,
  {forward}`TauCeti.familyMvPolynomialSubst_rename`,
  {forward}`TauCeti.familyMvPolynomialSubst_comp`, {forward}`TauCeti.aeval_familyMvPolynomialSubst`:
  bridges, matrix image, functoriality, and evaluation of
  {forward (full := TauCeti.familyMvPolynomialSubst)}`familyMvPolynomialSubst`.

## Provenance

Adapted from the source's two-sided substitution definition in
[src/New/OneLift/ComparisonOperator/DeterminantProducts.lean][DeterminantProducts] of
[grh-lean](https://github.com/lsernau/grh-lean) at revision
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1] (Apache 2.0, Copyright 2026 Anthropic,
PBC).

[DeterminantProducts]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/OneLift/ComparisonOperator/DeterminantProducts.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

open MvPolynomial Finset
open scoped Kronecker

namespace Matrix

/-! ### Bridge to {name}`MvPolynomial.linearSubst` -/

section LinearSubstBridge

variable {R N L : Type*} [CommSemiring R]

/-- The rectangular two-sided matrix substitution {lean}`mvPolynomialSubst A B`
($`X \mapsto A \cdot X \cdot B`) equals the linear substitution
{lean}`MvPolynomial.linearSubst (A ⊗ₖ Bᵀ)`. -/
theorem mvPolynomialSubst_eq_linearSubst [Fintype N] [Fintype L]
    (A : Matrix N N R) (B : Matrix L L R) :
    mvPolynomialSubst A B = linearSubst (A ⊗ₖ Bᵀ) := by
  refine algHom_ext fun ⟨p, q⟩ ↦ ?_
  rw [mvPolynomialSubst_X, linearSubst_X, mul_mul_apply_eq_sum_kronecker_transpose]
  simp [mvPolynomialX_apply]

end LinearSubstBridge

end Matrix

/-! ### Families of variable matrices -/

namespace TauCeti

open Matrix

section FamilySubst

variable {R Φ N L : Type*} [CommSemiring R]

/-- The {lean}`R`-algebra endomorphism of {lean}`MvPolynomial (Φ × N × L) R` substituting
$`X_\tau \mapsto A(\tau) \cdot X_\tau \cdot B(\tau)` simultaneously in each block $`\tau : \Phi`,
defined via {name}`MvPolynomial.blockLinearForm`. -/
noncomputable def familyMvPolynomialSubst [Fintype N] [Fintype L]
    (A : Φ → Matrix N N R) (B : Φ → Matrix L L R) :
    MvPolynomial (Φ × N × L) R →ₐ[R] MvPolynomial (Φ × N × L) R :=
  aeval (blockLinearForm fun τ p q ↦ (A τ ⊗ₖ (B τ)ᵀ) p q)

/-- Equality bridge identifying {lean}`familyMvPolynomialSubst A B` with the block-linear
substitution of {lean}`fun τ ↦ A τ ⊗ₖ (B τ)ᵀ`. -/
theorem familyMvPolynomialSubst_eq_aeval_blockLinearForm [Fintype N] [Fintype L]
    (A : Φ → Matrix N N R) (B : Φ → Matrix L L R) :
    familyMvPolynomialSubst A B = aeval (blockLinearForm fun τ p q ↦ (A τ ⊗ₖ (B τ)ᵀ) p q) :=
  (rfl)

/-- Action of {lean}`familyMvPolynomialSubst A B` on a single indeterminate $`X (\tau, p, q)`. -/
@[simp]
theorem familyMvPolynomialSubst_X [Fintype N] [Fintype L]
    (A : Φ → Matrix N N R) (B : Φ → Matrix L L R) (τ : Φ) (p : N) (q : L) :
    familyMvPolynomialSubst A B (X (τ, p, q)) =
      ((A τ).map (C (σ := Φ × N × L)) * (mvPolynomialX N L R).map (rename (Prod.mk τ)) *
        (B τ).map C : Matrix N L (MvPolynomial (Φ × N × L) R)) p q := by
  rw [familyMvPolynomialSubst_eq_aeval_blockLinearForm, aeval_X, blockLinearForm_apply,
    mul_mul_apply_eq_sum_kronecker_transpose]
  simp [mvPolynomialX_apply]

/-- {lean}`familyMvPolynomialSubst A B` sends the block-{lean}`τ` generic variable matrix to
$`A(\tau) \cdot X_{\tau} \cdot B(\tau)`. -/
@[simp]
theorem mvPolynomialX_map_familyMvPolynomialSubst [Fintype N] [Fintype L]
    (A : Φ → Matrix N N R) (B : Φ → Matrix L L R) (τ : Φ) :
    (mvPolynomialX N L R).map (⇑(familyMvPolynomialSubst A B) ∘ ⇑(rename (Prod.mk τ))) =
      (A τ).map C * (mvPolynomialX N L R).map (rename (Prod.mk τ)) * (B τ).map C := by
  ext i j
  simp [mvPolynomialX_apply]

/-- Substituting the identity matrices in every block is the identity endomorphism. -/
@[simp]
theorem familyMvPolynomialSubst_one_one [Fintype N] [DecidableEq N] [Fintype L] [DecidableEq L] :
    familyMvPolynomialSubst (fun _ : Φ ↦ (1 : Matrix N N R)) (fun _ : Φ ↦ (1 : Matrix L L R)) =
      AlgHom.id R _ := by
  refine algHom_ext fun ⟨τ, p, q⟩ ↦ ?_
  rw [familyMvPolynomialSubst_X, ← RingHom.mapMatrix_apply, map_one, ← RingHom.mapMatrix_apply,
    map_one, Matrix.one_mul, Matrix.mul_one]
  simp [mvPolynomialX_apply]

/-- On polynomials depending only on block {lean}`τ`, {lean}`familyMvPolynomialSubst A B` agrees
with {lean}`mvPolynomialSubst (A τ) (B τ)`. -/
theorem familyMvPolynomialSubst_rename [Fintype N] [Fintype L]
    (A : Φ → Matrix N N R) (B : Φ → Matrix L L R) (τ : Φ) (f : MvPolynomial (N × L) R) :
    familyMvPolynomialSubst A B (rename (Prod.mk τ) f) =
      rename (Prod.mk τ) (mvPolynomialSubst (A τ) (B τ) f) := by
  rw [← AlgHom.comp_apply, ← AlgHom.comp_apply]
  refine AlgHom.congr_fun (algHom_ext fun ⟨p, q⟩ ↦ ?_) f
  simp [Matrix.mul_apply, Finset.sum_mul, map_sum]

/-- Composing simultaneous two-sided substitutions multiplies the left matrices in reverse order
and the right matrices in the same order in each block $`\tau`. -/
theorem familyMvPolynomialSubst_comp [Fintype N] [Fintype L]
    (A : Φ → Matrix N N R) (B : Φ → Matrix L L R)
    (A' : Φ → Matrix N N R) (B' : Φ → Matrix L L R) :
    (familyMvPolynomialSubst A B).comp (familyMvPolynomialSubst A' B') =
      familyMvPolynomialSubst (fun τ ↦ A' τ * A τ) (fun τ ↦ B τ * B' τ) := by
  refine algHom_ext fun ⟨τ, p, q⟩ ↦ ?_
  have hX : X (R := R) (τ, p, q) = rename (Prod.mk τ) (X (p, q)) := (rename_X _ _).symm
  rw [AlgHom.comp_apply, hX, familyMvPolynomialSubst_rename, familyMvPolynomialSubst_rename,
    familyMvPolynomialSubst_rename]
  exact congrArg (rename (Prod.mk τ))
    (AlgHom.congr_fun (mvPolynomialSubst_comp_mvPolynomialSubst (A τ) (B τ) (A' τ) (B' τ))
      (X (p, q)))

/-- Evaluating {lean}`familyMvPolynomialSubst A B f` at a family of matrices {lean}`M` over an
{lean}`R`-algebra {lean}`S` equals evaluating {lean}`f` at
$`\tau \mapsto A(\tau) \cdot M(\tau) \cdot B(\tau)`. -/
theorem aeval_familyMvPolynomialSubst [Fintype N] [Fintype L] {S : Type*} [CommSemiring S]
    [Algebra R S] (A : Φ → Matrix N N R) (B : Φ → Matrix L L R) (M : Φ → Matrix N L S)
    (f : MvPolynomial (Φ × N × L) R) :
    aeval (fun v : Φ × N × L ↦ M v.1 v.2.1 v.2.2) (familyMvPolynomialSubst A B f) =
      aeval (fun v : Φ × N × L ↦
        ((A v.1).map (algebraMap R S) * M v.1 * (B v.1).map (algebraMap R S))
          v.2.1 v.2.2) f := by
  rw [← AlgHom.comp_apply]
  refine AlgHom.congr_fun (algHom_ext fun ⟨τ, p, q⟩ ↦ ?_) f
  have hX : X (R := R) (τ, p, q) = rename (Prod.mk τ) (X (p, q)) := (rename_X _ _).symm
  rw [AlgHom.comp_apply, hX, familyMvPolynomialSubst_rename, aeval_rename, aeval_rename]
  exact aeval_mvPolynomialSubst (A τ) (B τ) (M τ) (X (p, q))

end FamilySubst

end TauCeti
