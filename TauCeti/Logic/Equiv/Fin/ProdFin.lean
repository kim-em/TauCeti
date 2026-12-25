/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Logic.Equiv.Prod
import TauCeti.Logic.Equiv.Fin.Basic
import TauCeti.Logic.Equiv.Fin.Rotate
import scripts.DocRoles

set_option doc.verso true

/-!
# Exchanging and regrouping the components of indices of products

Through {name}`finProdFinEquiv`, an index $`x` of {forward_lean}`Fin (m * n)` is the pair of its
quotient {name}`Fin.divNat` and remainder {name}`Fin.modNat`, in {forward_lean}`Fin m × Fin n`.
This file transports two rearrangements of pairs to such indices:
{forward}`TauCeti.finMulCommEquiv` exchanges the two components,
{forward_lean}`Fin (m * n) ≃ Fin (n * m)`, and {forward}`TauCeti.finMulMulMulCommEquiv` regroups
$`((i_1, j_1), (i_2, j_2))` as $`((i_1, i_2), (j_1, j_2))`,
{forward_lean}`Fin (m * n * (m' * n')) ≃ Fin (m * m' * (n * n'))`, the index form of
{name}`mul_mul_mul_comm`. Both are permutations of positions, not the casts {name}`finCongr` along
the equalities of the sizes. They relabel the indices of Kronecker products, where an index is read
as a pair in this way.
-/

public section

namespace TauCeti

variable {m n m' n' : ℕ}

/-- The exchange $`(i, j) \mapsto (j, i)` of the two components of an index of {lean}`Fin (m * n)`,
read as a pair by {name}`finProdFinEquiv`. -/
def finMulCommEquiv : Fin (m * n) ≃ Fin (n * m) :=
  finProdFinEquiv.symm.trans ((Equiv.prodComm _ _).trans finProdFinEquiv)

/-- The regrouping $`((i_1, j_1), (i_2, j_2)) \mapsto ((i_1, i_2), (j_1, j_2))` of an index of
{lean}`Fin (m * n * (m' * n'))`, each index of a product read as a pair by {name}`finProdFinEquiv`.
-/
def finMulMulMulCommEquiv : Fin (m * n * (m' * n')) ≃ Fin (m * m' * (n * n')) :=
  finProdFinEquiv.symm.trans <|
    (Equiv.prodCongr finProdFinEquiv.symm finProdFinEquiv.symm).trans <|
      (Equiv.prodProdProdComm _ _ _ _).trans <|
        (Equiv.prodCongr finProdFinEquiv finProdFinEquiv).trans finProdFinEquiv

/-- The exchange of the components is its own inverse, with the sizes exchanged. -/
@[simp]
theorem finMulCommEquiv_symm : (finMulCommEquiv : Fin (m * n) ≃ Fin (n * m)).symm =
    finMulCommEquiv := by
  ext x
  simp [finMulCommEquiv]

/-- The regrouping is its own inverse, with the middle sizes {lean}`n` and {lean}`m'` exchanged. -/
@[simp]
theorem finMulMulMulCommEquiv_symm :
    (finMulMulMulCommEquiv : Fin (m * n * (m' * n')) ≃ Fin (m * m' * (n * n'))).symm =
      finMulMulMulCommEquiv := by
  ext x
  simp [finMulMulMulCommEquiv]

end TauCeti

namespace Fin

open TauCeti

variable {m n m' n' : ℕ}

/-- The exchange of the components sends the flattened pair $`(i, j)` to the flattened $`(j, i)`. -/
@[simp]
theorem finMulCommEquiv_finProdFinEquiv (i : Fin m) (j : Fin n) :
    finMulCommEquiv (finProdFinEquiv (i, j)) = finProdFinEquiv (j, i) := by
  simp [finMulCommEquiv]

@[simp]
theorem divNat_finMulCommEquiv (x : Fin (m * n)) : (finMulCommEquiv x).divNat = x.modNat := by
  simp [finMulCommEquiv]

@[simp]
theorem modNat_finMulCommEquiv (x : Fin (m * n)) : (finMulCommEquiv x).modNat = x.divNat := by
  simp [finMulCommEquiv]

@[simp]
theorem divNat_finMulMulMulCommEquiv (x : Fin (m * n * (m' * n'))) :
    (finMulMulMulCommEquiv x).divNat = finProdFinEquiv (x.divNat.divNat, x.modNat.divNat) := by
  simp [finMulMulMulCommEquiv]

@[simp]
theorem modNat_finMulMulMulCommEquiv (x : Fin (m * n * (m' * n'))) :
    (finMulMulMulCommEquiv x).modNat = finProdFinEquiv (x.divNat.modNat, x.modNat.modNat) := by
  simp [finMulMulMulCommEquiv]

end Fin
