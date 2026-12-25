/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import TauCeti.LinearAlgebra.Matrix.Dual.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Linear independence and rank bounds from dual matrix rows

If columns $`j \in s` of a matrix {forward_lean}`(Q : Matrix Y E O)` have dual rows in
{forward_lean}`(R : Matrix E Y O)` after applying a ring homomorphism $`\varphi` from $`O` to $`k`
(that is, $`\varphi((R \cdot Q)(i, j)) = \delta_{ij}` on $`s \times s`), then the images of those
columns under $`\varphi` are $`k`-linearly independent
({forward}`Matrix.linearIndependent_map_col_of_dual_rows`).

When the row index splits as $`X \times I` and every block $`i \mapsto \varphi (Q (x, i) j)` lands
in a subspace $`S \le (I \to k)` over a field $`k`, comparing dimensions yields
$`\#s \le \operatorname{card}(X) \cdot \operatorname{finrank}_k(S)`
({forward}`Matrix.card_le_mul_finrank_of_dual_rows`). Applied to a left-invertible $`Q` together
with columns of an invertible matrix $`U \in \operatorname{GL} (X \times I) O` annihilated by $`R`,
this bounds
$`\operatorname{card}(E) + \#J \le \operatorname{card}(X) \cdot \operatorname{finrank}_k(S)`
({forward}`Matrix.card_add_card_le_mul_finrank_of_left_inv`).

## Main results

* {forward}`Matrix.linearIndependent_map_col_of_dual_rows`: columns with dual rows modulo $`\varphi`
  are linearly independent.
* {forward}`Matrix.card_le_mul_finrank_of_dual_rows`: cardinality bound
  $`\#s \le \#X \cdot \operatorname{finrank}_k(S)` from dual rows and block-subspace membership.
* {forward}`Matrix.card_add_card_le_mul_finrank_of_left_inv`: joint cardinality bound
  $`\#E + \#J \le \#X \cdot \operatorname{finrank}_k(S)` for a left-invertible matrix $`Q` and
  $`R`-annihilated columns of $`U`.

## Provenance

Adapted from grh-lean (https://github.com/lsernau/grh-lean, commit [72fead1][grhlean-72fead1],
Apache 2.0, Copyright 2026 Anthropic, PBC),
[grh/src/New/UpperBound/ElementaryDivisors/Edges.lean][Edges]
({forward (full := Matrix.card_le_mul_finrank_of_dual_rows)}`card_le_mul_finrank_of_dual_rows`) and
[grh/src/New/UpperBound/ElementaryDivisors/ElementaryDivisorTheorem.lean][ElementaryDivisorTheorem]
(the source's joint cardinality bound lemma), generalized from
{name (scope := "Mathlib.RingTheory.LocalRing.ResidueField.Defs")}`IsLocalRing.residue` over a local
/ valuation domain to an arbitrary ring homomorphism $`\varphi : O \to k` from a
{forward_lean}`[NonAssocSemiring O]` / {forward_lean}`[Semiring O]` into a
{forward_lean}`[CommSemiring k]` / {forward_lean}`[Field k]`, with the underlying
linear-independence lemma exposed.

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[Edges]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/ElementaryDivisors/Edges.lean
[ElementaryDivisorTheorem]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/ElementaryDivisors/ElementaryDivisorTheorem.lean
-/

public section

open Finset

namespace Matrix

/-- Columns $`j \in s` of {lean}`Q : Matrix Y E O` that have dual rows in {lean}`R : Matrix E Y O`
after applying {lean}`φ : O →+* k` ($`\varphi((R \cdot Q)(i, j)) = \delta_{ij}` on $`s \times s`)
map to {lean}`k`-linearly independent vectors. -/
theorem linearIndependent_map_col_of_dual_rows {O k Y E : Type*} [NonAssocSemiring O]
    [CommSemiring k] [Fintype Y] (Q : Matrix Y E O) (R : Matrix E Y O) (φ : O →+* k) {s : Finset E}
    (h_diag : ∀ i ∈ s, φ ((R * Q) i i) = 1)
    (h_off : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → φ ((R * Q) i j) = 0) :
    LinearIndependent k fun (j : s) (y : Y) ↦ φ (Q y j) :=
  TauCeti.linearIndependent_of_dotProduct_diagonal
    (w := fun (i : s) (y : Y) ↦ φ (R i y)) (c := fun _ ↦ (1 : k)) (fun _ ↦ isRegular_one.right)
    (fun i ↦ by simpa [dotProduct, Matrix.mul_apply, mul_comm] using h_diag i i.property)
    (fun j i hji ↦ by
      simpa [dotProduct, Matrix.mul_apply, mul_comm] using
        h_off i i.property j j.property (Subtype.coe_ne_coe.mpr hji.symm))

/-- If columns $`j \in s` of {lean}`Q : Matrix (X × I) E O` have dual rows in {lean}`R` modulo
{lean}`φ : O →+* k` and each $`x`-block $`i \mapsto \varphi (Q (x, i) j)` lies in a subspace
$`S \le (I \to k)`, then {lean}`#s ≤ Fintype.card X * Module.finrank k S`. -/
theorem card_le_mul_finrank_of_dual_rows {O k X I E : Type*} [NonAssocSemiring O] [Field k]
    [Fintype X] [Fintype I] (Q : Matrix (X × I) E O) (R : Matrix E (X × I) O) (φ : O →+* k)
    {s : Finset E} {S : Submodule k (I → k)}
    (h_diag : ∀ i ∈ s, φ ((R * Q) i i) = 1)
    (h_off : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → φ ((R * Q) i j) = 0)
    (h_mem : ∀ j ∈ s, ∀ x : X, (fun i : I ↦ φ (Q (x, i) j)) ∈ S) :
    #s ≤ Fintype.card X * Module.finrank k S := by
  let v (j : s) (x : X) : S := ⟨fun i ↦ φ (Q (x, i) j), h_mem j j.property x⟩
  let f : (X → S) →ₗ[k] (X × I → k) :=
    (LinearEquiv.curry k k X I).symm.toLinearMap ∘ₗ S.subtype.compLeft X
  have hfv : f ∘ v = fun (j : s) (y : X × I) ↦ φ (Q y j) := by
    funext j ⟨x, i⟩
    simp [f, v]
  have h_indep : LinearIndependent k v :=
    (hfv ▸ Q.linearIndependent_map_col_of_dual_rows R φ h_diag h_off).of_comp f
  simpa [Module.finrank_pi_fintype] using h_indep.fintype_card_le_finrank

/-- If {lean}`Q` has left inverse {lean}`R`, $`U \in \operatorname{GL} (X \times I) O` has columns
$`j \in J` annihilated by {lean}`R`, and every $`x`-block of the columns of {lean}`Q` and of those
columns of {lean}`U` maps under {lean}`φ : O →+* k` into $`S \le (I \to k)`, then
{lean}`Fintype.card E + #J ≤ Fintype.card X * Module.finrank k S`. -/
theorem card_add_card_le_mul_finrank_of_left_inv {O k X I E : Type*} [Semiring O] [Field k]
    [Fintype X] [Fintype I] [DecidableEq X] [DecidableEq I] [Fintype E] [DecidableEq E]
    (Q : Matrix (X × I) E O) (φ : O →+* k) {R : Matrix E (X × I) O} {U : GL (X × I) O}
    {J : Finset (X × I)} {S : Submodule k (I → k)} (hR : R * Q = 1)
    (h_ker : ∀ j ∈ J, R *ᵥ U.val.col j = 0)
    (hQ : ∀ (j : E) (x : X), (fun i : I ↦ φ (Q (x, i) j)) ∈ S)
    (hU : ∀ j ∈ J, ∀ x : X, (fun i : I ↦ φ (U.val (x, i) j)) ∈ S) :
    Fintype.card E + #J ≤ Fintype.card X * Module.finrank k S := by
  let Q' : Matrix (X × I) E k := Q.map φ
  let R' : Matrix E (X × I) k := R.map φ
  let U' : Matrix (X × I) (X × I) k := U.val.map φ
  let Uinv' : Matrix (X × I) (X × I) k := U⁻¹.val.map φ
  have hR' : R' * Q' = 1 := by
    rw [← Matrix.map_mul, hR, Matrix.map_one φ (map_zero φ) (map_one φ)]
  have hUinv' : Uinv' * U' = 1 := by
    rw [← Matrix.map_mul, Units.inv_mul, Matrix.map_one φ (map_zero φ) (map_one φ)]
  have h_blocks : R'.fromRows (Uinv' - Uinv' * Q' * R') * Q'.fromCols U' =
      fromBlocks 1 (R' * U') 0 (1 - Uinv' * Q' * (R' * U')) := by
    simp [Matrix.sub_mul, Matrix.mul_assoc, hR', hUinv']
  have hRU (i : E) {j : X × I} (hj : j ∈ J) : (R' * U') i j = 0 := by
    have h0 : (R * U.val) i j = 0 := by
      simpa [← col_mul_eq_mulVec_col] using congrFun (h_ker j hj) i
    simpa [R', U', ← Matrix.map_mul] using congrArg φ h0
  have hcol (i : X × I) {j : X × I} (hj : j ∈ J) : (Uinv' * Q' * (R' * U')) i j = 0 := by
    rw [Matrix.mul_apply]
    exact Finset.sum_eq_zero fun e _ ↦ by rw [hRU e hj, mul_zero]
  rw [← card_univ, ← card_disjSum]
  refine (Q'.fromCols U').card_le_mul_finrank_of_dual_rows
    (R'.fromRows (Uinv' - Uinv' * Q' * R')) (RingHom.id k) ?_ ?_ ?_
  · rw [h_blocks]
    rintro (i | i) hi
    · simp
    · simp [hcol i (inr_mem_disjSum.1 hi)]
  · rw [h_blocks]
    rintro (i | i) _ (j | j) hj hij
    · simp [one_apply_ne (by simpa using hij)]
    · simp [hRU i (inr_mem_disjSum.1 hj)]
    · simp
    · simp [one_apply_ne (by simpa using hij), hcol i (inr_mem_disjSum.1 hj)]
  · rintro (j | j) hj x
    · simpa [Q', fromCols_apply_inl] using hQ j x
    · simpa [U', fromCols_apply_inr] using hU j (inr_mem_disjSum.1 hj) x

end Matrix
