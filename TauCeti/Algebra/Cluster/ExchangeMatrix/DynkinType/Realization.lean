/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.ExchangeMatrix.Bipartite
public import TauCeti.LinearAlgebra.RootSystem.DynkinType

import TauCeti.LinearAlgebra.RootSystem.FiniteType.Dynkin
import TauCeti.LinearAlgebra.RootSystem.FiniteType.Irreducible
import TauCeti.LinearAlgebra.RootSystem.RootLength
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import scripts.DocRoles

set_option doc.verso true

/-!
# Exchange matrices realizing a Dynkin type

Every valid {name}`TauCeti.DynkinType` $`t` is realized by an exchange matrix: there is a bipartite
square exchange matrix whose Cartan companion is $`t.cartanMatrix^T`, which is of finite type and
has a connected diagram. Here {name}`TauCeti.DynkinType.cartanMatrix` of $`t` uses the Bourbaki
$`(\alpha_i, \alpha_j^\vee)` convention, whereas the Cartan companion of an exchange matrix follows
Fomin–Zelevinsky, whose Cartan matrix of type $`t` is the transpose $`t.cartanMatrix^T`.

The matrix is the bipartite exchange matrix of the symmetrizable datum
{name}`TauCeti.DynkinType.toSymmetrizableDatumTranspose` of $`t`, for a two-colouring of its
diagram, which exists because the diagram of a finite-type matrix is acyclic.

## Main results

* {forward}`TauCeti.DynkinType.exists_exchangeMatrix_cartanCompanion_eq_transpose`: every valid
  {forward_lean (ns := TauCeti.DynkinType)}`DynkinType` is realized by a bipartite connected
  finite-type exchange matrix.

## References

* S. Fomin and A. Zelevinsky, _Cluster algebras II: Finite type classification_,
  Inventiones Mathematicae 154 (2003), §1.
-/

public section

open scoped Matrix

namespace TauCeti.DynkinType

/-- *Realization of every valid Dynkin type.* Each {lean}`t : DynkinType` with {lean}`t.Valid`
admits a bipartite exchange matrix whose Cartan companion is {lean}`t.cartanMatrixᵀ`, which is of
finite type and has a connected diagram. -/
theorem exists_exchangeMatrix_cartanCompanion_eq_transpose (t : DynkinType) (ht : t.Valid) :
    ∃ B : ExchangeMatrix (Function.Embedding.refl (Fin t.rank)),
      B.matrix.cartanCompanion = t.cartanMatrixᵀ ∧
        B.matrix.IsBipartite ∧
        IsFiniteType B.matrix.cartanCompanion ∧
        (diagramGraph B.matrix.cartanCompanion).Connected := by
  have hft : IsFiniteType t.cartanMatrixᵀ := t.isFiniteType_cartanMatrix.transpose
  have hcol : (diagramGraph t.toSymmetrizableDatumTranspose.cartan).Coloring Bool := by
    rw [toSymmetrizableDatumTranspose_cartan]
    exact hft.isAcyclic_diagramGraph.colorable_two.toColoring (α := Bool) (by simp)
  refine ⟨t.toSymmetrizableDatumTranspose.bipartiteExchangeMatrix hcol,
    by simp, by simp, by simpa using hft, ?_⟩
  simp only [SymmetrizableDatum.bipartiteExchangeMatrix_matrix,
    SymmetrizableDatum.cartanCompanion_bipartiteMatrix, toSymmetrizableDatumTranspose_cartan,
    diagramGraph_transpose]
  exact connected_diagramGraph_cartanMatrix ht

end TauCeti.DynkinType
