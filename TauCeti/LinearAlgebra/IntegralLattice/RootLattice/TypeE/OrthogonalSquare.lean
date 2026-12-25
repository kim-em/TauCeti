/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.IntegralLattice.PosDef.EvenUnimodular
public import TauCeti.LinearAlgebra.IntegralLattice.PosDef.Indecomposable
public import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.TypeE.WeylGroup
import TauCeti.LinearAlgebra.RootSystem.FiniteType.Irreducible
import TauCeti.LinearAlgebra.IntegralLattice.StandardCoordinates
import scripts.DocRoles

set_option doc.verso true

/-!
# The isometry group of $`E_8 \oplus E_8`, of order $`2 \cdot 696729600^2`

The E₈ lattice is orthogonally indecomposable: its eight simple roots are roots of an even positive
definite lattice, hence orthogonally irreducible, they span the lattice, and the E₈ Dynkin diagram
is connected. By Eichler's theorem every isometry of $`E_8 \oplus E_8` either preserves or exchanges
the two copies of $`E_8`. Mathematically this makes $`O(E_8 \oplus E_8)` the wreath product
$`O(E_8) \wr S_2`; here we prove its order
({name}`TauCeti.IntegralLattice.natCard_isometry_orthogonalSum_self`),

```
|O(E₈ ⊕ E₈)| = 2 · |W(E₈)|² = 2 · 696729600² = 970864271032320000,
```

using $`|O(E_8)| = |W(E_8)| = 696729600`
({name}`TauCeti.IntegralLattice.card_isometry_typeE₈RootLattice`). The lattice $`E_8^2` on
$`\mathbb{Q}^{16}` ({lean}`TauCeti.IntegralLattice.e8PowLattice 2`), a lattice in the genus of even
unimodular positive definite lattices of rank sixteen, is isometric to the orthogonal sum
$`E_8 \oplus E_8` of two copies of
{forward_lean (ns := TauCeti.IntegralLattice)}`typeE₈RootLattice`, and so has the same isometry
group order. Its reciprocal is the contribution of the class of $`E_8^2` to the mass of that genus.

## Main results

* {forward}`TauCeti.IntegralLattice.isOrthIndecomposable_integralForm_typeE₈RootLattice`: the E₈
  lattice is orthogonally indecomposable.
* {forward}`TauCeti.IntegralLattice.natCard_isometry_orthogonalSum_typeE₈RootLattice`:
  $`|O(E_8 \oplus E_8)| = 2 \cdot 696729600^2`.
* {forward}`TauCeti.IntegralLattice.nonempty_isometry_e8PowLattice_two_orthogonalSum`: $`E_8^2` on
  $`\mathbb{Q}^{16}` is isometric to $`E_8 \oplus E_8`.
* {forward}`TauCeti.IntegralLattice.natCard_isometry_e8PowLattice_two`:
  $`|O(E_8^2)| = 2 \cdot 696729600^2`.

## References

* J. H. Conway and N. J. A. Sloane, _Sphere Packings, Lattices and Groups_, Chapter 16, §1.
* G. Chenevier and J. Lannes, _Automorphic Forms and Even Unimodular Lattices_, Chapter II, §3.
-/

public section

open Module

namespace TauCeti.IntegralLattice

/-! ## The E₈ lattice is indecomposable -/

/-- *The E₈ lattice is orthogonally indecomposable*: it is not the orthogonal sum of two nonzero
sublattices. -/
theorem isOrthIndecomposable_integralForm_typeE₈RootLattice :
    typeE₈RootLattice.integralForm.IsOrthIndecomposable ⊤ := by
  have hconn := DynkinType.connected_fromRel_cartanMatrix DynkinType.valid_E8
  simp only [DynkinType.rank_E8, DynkinType.cartanMatrix_E8,
    ← integralForm_typeE₈SimpleRootBasis] at hconn
  refine LinearMap.BilinForm.isOrthIndecomposable_top_of_connected
    typeE₈RootLattice.isSymm_integralForm.isRefl
    isPosDef_typeE₈RootLattice.posDef_toQuadraticMap_integralForm.anisotropic (fun i ↦ ?_)
    typeE₈SimpleRootBasis.span_eq hconn
  refine isPosDef_typeE₈RootLattice.isOrthIrreducible_of_mem_vectorsOfNorm_two
    isEven_typeE₈RootLattice ?_
  rw [mem_vectorsOfNorm, ← integralNorm_cast, integralNorm_typeE₈SimpleRootBasis]
  norm_num

/-! ## The isometry group of $`E_8 \oplus E_8` -/

/-- *The isometry group of $`E_8 \oplus E_8` has order $`2 \cdot 696729600^2 = 970864271032320000`*,
the order of the wreath product of $`O(E_8)` with the group of order two exchanging the two copies.
-/
theorem natCard_isometry_orthogonalSum_typeE₈RootLattice :
    Nat.card (Isometry (typeE₈RootLattice.orthogonalSum typeE₈RootLattice)
      (typeE₈RootLattice.orthogonalSum typeE₈RootLattice)) = 2 * 696729600 ^ 2 := by
  rw [natCard_isometry_orthogonalSum_self isPosDef_typeE₈RootLattice
    isOrthIndecomposable_integralForm_typeE₈RootLattice, card_isometry_typeE₈RootLattice]

/-! ## The lattice $`E_8^2` on $`\mathbb{Q}^{16}` -/

/-- The coordinates of $`\mathbb{Q}^{16}` split into the two blocks of eight coordinates of
$`E_8 \oplus E_8`. -/
private def e8PowTwoIndexEquiv : Fin (8 * 2) ≃ Fin 8 ⊕ Fin 8 :=
  (e8PowIndexEquiv 2).trans ((Equiv.prodCongr finTwoEquiv (Equiv.refl _)).trans
    (Equiv.boolProdEquivSum _))

/-- The Gram matrix of $`E_8^2` in the standard basis of $`\mathbb{Q}^{16}`: two diagonal blocks
$`E_8`. -/
private def e8PowTwoGram : Matrix (Fin (8 * 2)) (Fin (8 * 2)) ℤ :=
  (Matrix.fromBlocks (CartanMatrix.E 8) 0 0 (CartanMatrix.E 8)).submatrix e8PowTwoIndexEquiv
    e8PowTwoIndexEquiv

private theorem e8PowTwoGram_isSymm : e8PowTwoGram.IsSymm :=
  ((Matrix.isSymm_fromBlocks_iff).mpr ⟨CartanMatrix.E_isSymm 8, rfl, rfl,
    CartanMatrix.E_isSymm 8⟩).submatrix _

/-- $`E_8^2` is the lattice presented by its block-diagonal Gram matrix. -/
private theorem e8PowLattice_two_eq :
    e8PowLattice 2 = ofGramMatrix (Pi.basisFun ℚ _) e8PowTwoGram e8PowTwoGram_isSymm := by
  refine eq_ofGramMatrix_basisFun _ _ (mem_e8PowLattice_carrier_iff 2) fun i j ↦ ?_
  obtain ⟨⟨a, k⟩, rfl⟩ := (e8PowIndexEquiv 2).symm.surjective i
  obtain ⟨⟨b, l⟩, rfl⟩ := (e8PowIndexEquiv 2).symm.surjective j
  rw [form_e8PowLattice_basisFun]
  fin_cases a <;> fin_cases b <;> simp [e8PowTwoGram, e8PowTwoIndexEquiv, finTwoEquiv]

/-- *$`E_8^2` on $`\mathbb{Q}^{16}` is isometric to the orthogonal sum $`E_8 \oplus E_8`.* -/
theorem nonempty_isometry_e8PowLattice_two_orthogonalSum :
    Nonempty (Isometry (e8PowLattice 2) (typeE₈RootLattice.orthogonalSum typeE₈RootLattice)) := by
  let b := (ofGramMatrix.basis (Pi.basisFun ℚ _) e8PowTwoGram e8PowTwoGram_isSymm).reindex
    e8PowTwoIndexEquiv
  let b' := orthogonalSumBasis _ _ typeE₈SimpleRootBasis typeE₈SimpleRootBasis
  have hgram : (ofGramMatrix (Pi.basisFun ℚ _) e8PowTwoGram e8PowTwoGram_isSymm).gramMatrix b =
      (typeE₈RootLattice.orthogonalSum typeE₈RootLattice).gramMatrix b' := by
    rw [gramMatrix_reindex, gramMatrix_ofGramMatrix, gramMatrix_orthogonalSum,
      gramMatrix_typeE₈SimpleRootBasis, e8PowTwoGram,
      Matrix.submatrix_submatrix, Equiv.self_comp_symm, Matrix.submatrix_id_id]
  exact ⟨(Isometry.ofEq e8PowLattice_two_eq).trans (Isometry.ofGramMatrixEq b b' hgram)⟩

/-- *The isometry group of $`E_8^2` on $`\mathbb{Q}^{16}` has order
$`2 \cdot 696729600^2 = 970864271032320000`.* -/
theorem natCard_isometry_e8PowLattice_two :
    Nat.card (Isometry (e8PowLattice 2) (e8PowLattice 2)) = 2 * 696729600 ^ 2 :=
  (Isometry.natCard_isometry_eq nonempty_isometry_e8PowLattice_two_orthogonalSum.some).trans
    natCard_isometry_orthogonalSum_typeE₈RootLattice

end TauCeti.IntegralLattice
