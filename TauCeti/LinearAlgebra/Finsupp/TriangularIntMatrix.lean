/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Finsupp.IntMatrixMap
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.LinearAlgebra.Matrix.Triangular
import scripts.DocRoles

set_option doc.verso true

/-!
# Invertible linear maps with triangular integer matrices

For integers $`\kappa p q` indexed by a finite type, the $`R`-linear map
{name}`Finsupp.intMatrixMap` (for $`R` and $`\kappa`) of the finitely supported functions from
$`\alpha` to $`R` sends $`\operatorname{single}(p, a)` to
$`q \mapsto a \cdot \kappa(p, q)`, so it multiplies a row vector of coefficients by the matrix
$`\kappa` on the right. These maps compose as the matrices multiply
({name}`Finsupp.intMatrixMap_comp_intMatrixMap`), so the map of an integer matrix whose determinant
is a unit is bijective, over every ring $`R`, commutative or not: the integer inverse matrix gives
the inverse map.

The matrices of interest are triangular for a function $`g : \alpha \to \beta` into a linear order
that may take the same value at several indices: the entry $`\kappa p q` vanishes when $`p \ne q`
and $`g p \le g q`. Ranking the indices by decreasing value of $`g`, and indices with the same value
arbitrarily, makes such a matrix block triangular for an injective ranking, so its determinant is
the product of its diagonal entries ({name}`Matrix.BlockTriangular.det_eq_prod_diag`). When these
are units, the map is bijective ({forward}`Finsupp.bijective_intMatrixMap_of_forall_ne_of_le`). The
maps between Morse chain modules counting the points of $`W^u_{X_0}(p) \cap W^s_{X_1}(q)` for two
pseudo-gradients of the same function are of this kind, with $`g` the function.

## Main results

* {forward}`Finsupp.bijective_intMatrixMap_of_isUnit_det`: the map of an integer matrix with unit
  determinant is bijective.
* {forward}`Finsupp.bijective_intMatrixMap_of_forall_ne_of_le`: the map of an integer matrix that is
  triangular for a function into a linear order, with unit diagonal entries, is bijective.
-/

public section

open Function

namespace Finsupp

variable {α R : Type*} [Ring R]

/-- *An integer matrix with unit determinant gives a bijective map*, with coefficients in any
ring: the map of the integer inverse matrix is its inverse. -/
theorem bijective_intMatrixMap_of_isUnit_det [Fintype α] [DecidableEq α] {κ : α → α → ℤ}
    (h : IsUnit (Matrix.of κ).det) : Bijective (intMatrixMap R κ) := by
  have hinv (A B : Matrix α α ℤ) (hAB : A * B = 1) :
      intMatrixMap R (Matrix.of.symm B) ∘ₗ intMatrixMap R (Matrix.of.symm A) = LinearMap.id := by
    rw [intMatrixMap_comp_intMatrixMap, ← intMatrixMap_ite_eq]
    -- The product matrix is `A * B = 1`, read entrywise.
    refine congrArg (intMatrixMap R) (funext₂ fun p r ↦ ?_)
    simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun₂ hAB p r
  refine bijective_iff_has_inverse.2 ⟨intMatrixMap R (Matrix.of.symm (Matrix.of κ)⁻¹),
    fun c ↦ ?_, fun c ↦ ?_⟩
  · exact LinearMap.congr_fun (hinv (Matrix.of κ) _ (Matrix.mul_nonsing_inv _ h)) c
  · exact LinearMap.congr_fun (hinv _ (Matrix.of κ) (Matrix.nonsing_inv_mul _ h)) c

/-- *A triangular integer matrix with unit diagonal gives a bijective map.* Let {lean}`g` be a
function on the finite type {lean}`α` with values in a linear order, and {lean}`κ` an integer matrix
with $`\kappa p q = 0` whenever $`p \ne q` and $`g p \le g q`, and with diagonal entries $`\pm1`.
Then the map of {lean}`κ` is bijective, with coefficients in any ring. -/
theorem bijective_intMatrixMap_of_forall_ne_of_le [Finite α] {β : Type*} [LinearOrder β]
    (g : α → β) {κ : α → α → ℤ} (h : ∀ p q, p ≠ q → g p ≤ g q → κ p q = 0)
    (hdiag : ∀ p, IsUnit (κ p p)) : Bijective (intMatrixMap R κ) := by
  classical
  have := Fintype.ofFinite α
  -- Rank the indices by decreasing value of `g`, breaking ties by a numbering of `α`. The matrix
  -- is block triangular for this injective ranking, so its determinant is the product of its
  -- diagonal entries.
  let e := Fintype.equivFin α
  let rank : α → βᵒᵈ ×ₗ Fin (Fintype.card α) := fun p ↦ toLex (OrderDual.toDual (g p), e p)
  have hrank : Injective rank := fun p q hpq ↦ e.injective (congrArg (fun x ↦ (ofLex x).2) hpq)
  have htri : (Matrix.of κ).BlockTriangular rank := fun p q (hqp : rank q < rank p) ↦ by
    rcases Prod.Lex.toLex_lt_toLex.1 hqp with hlt | ⟨heq, hlt⟩
    · exact h p q (fun hpq ↦ (hpq ▸ hlt).false) (OrderDual.toDual_lt_toDual.1 hlt).le
    · exact h p q (fun hpq ↦ (hpq ▸ hlt).false) (OrderDual.toDual_inj.1 heq).ge
  refine bijective_intMatrixMap_of_isUnit_det ?_
  rw [htri.det_eq_prod_diag hrank, IsUnit.prod_univ_iff]
  exact hdiag

end Finsupp
