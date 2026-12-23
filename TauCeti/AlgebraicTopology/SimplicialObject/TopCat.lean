/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialObject.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.Degenerate
public import Mathlib.Topology.Category.TopCat.Basic
public import Mathlib.Topology.Separation.Hausdorff
import scripts.DocRoles

set_option doc.verso true

/-!
# Simplicial spaces

A simplicial space is a simplicial object
{forward_lean (ns := CategoryTheory)}`(X : SimplicialObject TopCat)`. Each degeneracy
{name}`CategoryTheory.SimplicialObject.σ` of $`X` at $`i` is an embedding
({forward}`CategoryTheory.SimplicialObject.isEmbedding_σ`), since the face
{name}`CategoryTheory.SimplicialObject.δ` of $`X` at {name}`Fin.castSucc` of $`i` deleting the
repeated simplex is a continuous left inverse
({name}`CategoryTheory.SimplicialObject.δ_comp_σ_self`). Whenever its codomain $`X_{n + 1}` is
Hausdorff, {name}`CategoryTheory.SimplicialObject.σ` of $`X` at $`i` is a closed embedding
({forward}`CategoryTheory.SimplicialObject.isClosedEmbedding_σ`). Consequently, the degenerate
simplices in a degree form a closed subset whenever the degeneracies landing in that degree are
closed embeddings ({forward}`CategoryTheory.SimplicialObject.isClosed_degenerate_succ`,
{forward}`CategoryTheory.SimplicialObject.isClosed_degenerate`,
{forward}`CategoryTheory.SimplicialObject.isClosed_degenerate_of_t2Space`).
-/

public section

open CategoryTheory Simplicial Topology

namespace CategoryTheory.SimplicialObject

/-- Each degeneracy of a simplicial space is an embedding: the face deleting the repeated
simplex is a continuous left inverse. -/
theorem isEmbedding_σ (X : SimplicialObject TopCat) {n : ℕ} (i : Fin (n + 1)) :
    IsEmbedding (X.σ i) :=
  .of_leftInverse (f := X.δ i.castSucc)
    (fun x ↦ by rw [← ConcreteCategory.comp_apply, δ_comp_σ_self, ConcreteCategory.id_apply])
    (ContinuousMap.continuous _) (ContinuousMap.continuous _)

/-- Each degeneracy of a simplicial space into a Hausdorff level is a closed embedding. -/
theorem isClosedEmbedding_σ (X : SimplicialObject TopCat) {n : ℕ} [T2Space (X _⦋n + 1⦌)]
    (i : Fin (n + 1)) : IsClosedEmbedding (X.σ i) :=
  Function.LeftInverse.isClosedEmbedding (f := X.δ i.castSucc)
    (fun x ↦ by rw [← ConcreteCategory.comp_apply, δ_comp_σ_self, ConcreteCategory.id_apply])
    (ContinuousMap.continuous _) (ContinuousMap.continuous _)

/-- If every degeneracy {name}`CategoryTheory.SimplicialObject.σ` of $`X` at $`i`
($`i \in \operatorname{Fin}(n + 1)`) is a closed embedding, the degenerate $`(n + 1)`-simplices form
a closed subset of {lean}`X _⦋n + 1⦌`. -/
theorem isClosed_degenerate_succ (X : SimplicialObject TopCat) {n : ℕ}
    (hσ : ∀ i : Fin (n + 1), IsClosedEmbedding (X.σ i)) :
    IsClosed (X := X _⦋n + 1⦌) (SSet.degenerate (X ⋙ forget TopCat) (n + 1)) := by
  rw [SSet.degenerate_eq_iUnion_range_σ]
  exact isClosed_iUnion_of_finite fun i ↦ (hσ i).isClosed_range

/-- If every degeneracy landing in degree {lean}`n` is a closed embedding, the degenerate
{lean}`n`-simplices form a closed subset of {lean}`X _⦋n⦌`. -/
theorem isClosed_degenerate (X : SimplicialObject TopCat) (n : ℕ)
    (hσ : ∀ {m : ℕ}, n = m + 1 → ∀ i : Fin (m + 1), IsClosedEmbedding (X.σ i)) :
    IsClosed (X := X _⦋n⦌) (SSet.degenerate (X ⋙ forget TopCat) n) := by
  cases n with
  | zero => exact SSet.degenerate_zero (X ⋙ forget TopCat) ▸ isClosed_empty
  | succ m => exact X.isClosed_degenerate_succ (hσ rfl)

/-- In any Hausdorff degree {lean}`X _⦋n⦌`, the degenerate {lean}`n`-simplices form a closed subset.
-/
theorem isClosed_degenerate_of_t2Space (X : SimplicialObject TopCat) (n : ℕ) [T2Space (X _⦋n⦌)] :
    IsClosed (X := X _⦋n⦌) (SSet.degenerate (X ⋙ forget TopCat) n) :=
  X.isClosed_degenerate n fun h i ↦ by subst h; exact X.isClosedEmbedding_σ i

end CategoryTheory.SimplicialObject
