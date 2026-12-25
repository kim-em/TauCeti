/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import scripts.DocRoles

set_option doc.verso true

/-!
# Invertible matrices with columns or rows in a spanning set

Over any semiring $`R`, the rows of an invertible matrix $`U : \operatorname{GL}(n, R)` span
$`n \to R` ({forward}`Matrix.GeneralLinearGroup.span_range_row_eq_top`), and over a commutative
semiring $`R`, its columns span $`n \to R`
({forward}`Matrix.GeneralLinearGroup.span_range_col_eq_top`).

Conversely, over a division ring $`K`, a subset $`s : \operatorname{Set}(n \to K)` spans $`n \to K`
if and only if there is an invertible matrix $`U : \operatorname{GL}(n, K)` whose rows all lie in
$`s` ({forward}`TauCeti.exists_gl_forall_row_mem_of_span`,
{forward}`TauCeti.span_eq_top_iff_exists_gl_forall_row_mem`), and over a field $`K`, if and only if
there is $`U : \operatorname{GL}(n, K)` whose columns all lie in $`s`
({forward}`TauCeti.exists_gl_forall_col_mem_of_span`,
{forward}`TauCeti.span_eq_top_iff_exists_gl_forall_col_mem`).

## Main results

* {forward}`Matrix.GeneralLinearGroup.span_range_row_eq_top`: for $`U : \operatorname{GL}(n, R)`
  over a semiring $`R`,
  {lean}`∀ {R n : Type} [Semiring R] [Fintype n] [DecidableEq n] (U : GL n R), Submodule.span R (Set.range U.val.row) = ⊤`.
* {forward}`Matrix.GeneralLinearGroup.span_range_col_eq_top`: for $`U : \operatorname{GL}(n, R)`
  over a commutative semiring $`R`,
  {lean}`∀ {R n : Type} [CommSemiring R] [Fintype n] [DecidableEq n] (U : GL n R), Submodule.span R (Set.range U.val.col) = ⊤`.
* {forward}`TauCeti.exists_gl_forall_row_mem_of_span`: over a division ring $`K`, if
  {lean}`∀ {K n : Type} [DivisionRing K] (s : Set (n → K)), ⊤ ≤ Submodule.span K s`, then there is
  $`U : \operatorname{GL}(n, K)` with $`\forall i,\ \operatorname{row}(U, i) \in s`.
* {forward}`TauCeti.span_eq_top_iff_exists_gl_forall_row_mem`: over a division ring $`K`,
  {lean}`∀ {K n : Type} [DivisionRing K] (s : Set (n → K)), Submodule.span K s = ⊤` if and only if
  there is $`U : \operatorname{GL}(n, K)` with $`\forall i,\ \operatorname{row}(U, i) \in s`.
* {forward}`TauCeti.exists_gl_forall_col_mem_of_span`: over a field $`K`, if
  {lean}`∀ {K n : Type} [DivisionRing K] (s : Set (n → K)), ⊤ ≤ Submodule.span K s`, then there is
  $`U : \operatorname{GL}(n, K)` with $`\forall i,\ \operatorname{col}(U, i) \in s`.
* {forward}`TauCeti.span_eq_top_iff_exists_gl_forall_col_mem`: over a field $`K`,
  {lean}`∀ {K n : Type} [DivisionRing K] (s : Set (n → K)), Submodule.span K s = ⊤` if and only if
  there is $`U : \operatorname{GL}(n, K)` with $`\forall i,\ \operatorname{col}(U, i) \in s`.

## Provenance

{forward}`TauCeti.exists_gl_forall_col_mem_of_span` is adapted from
[New.exists\_GL\_col\_mem\_of\_span][HaarModulus-59] in
[grh/src/Lib/General/Measure/HaarModulus.lean](https://github.com/lsernau/grh-lean/blob/main/grh/src/Lib/General/Measure/HaarModulus.lean)
of [lsernau/grh-lean](https://github.com/lsernau/grh-lean) (Apache 2.0, Copyright 2026 Anthropic, PBC),
paired with the division-ring row theorems, the spanning if-and-only-if characterizations, and the
ring-level $`\operatorname{GL}` row/column span lemmas.

[HaarModulus-59]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/General/Measure/HaarModulus.lean#L59
-/

public section

open Matrix Module Submodule

namespace Matrix.GeneralLinearGroup

/-- The rows of an invertible matrix {lean}`U : GL n R` over a semiring {lean}`R` span $`n \to R`.
-/
@[simp]
theorem span_range_row_eq_top {R n : Type*} [Semiring R] [Fintype n] [DecidableEq n] (U : GL n R) :
    span R (Set.range U.val.row) = ⊤ := by
  rw [← range_vecMulLinear, LinearMap.range_eq_top]
  exact fun v ↦ ⟨v ᵥ* U⁻¹.val, by simp [vecMul_vecMul]⟩

/-- The columns of an invertible matrix {lean}`U : GL n R` over a commutative semiring {lean}`R`
span $`n \to R`. -/
@[simp]
theorem span_range_col_eq_top {R n : Type*} [CommSemiring R] [Fintype n] [DecidableEq n]
    (U : GL n R) :
    span R (Set.range U.val.col) = ⊤ := by
  rw [← Matrix.range_mulVecLin, LinearMap.range_eq_top]
  exact fun v ↦ ⟨U⁻¹.val *ᵥ v, by simp [mulVec_mulVec]⟩

end Matrix.GeneralLinearGroup

namespace TauCeti

section DivisionRing

variable {K n : Type*} [DivisionRing K] [Fintype n] [DecidableEq n]

/-- If a set {lean}`s : Set (n → K)` spans $`n \to K` over a division ring {lean}`K`, then some
invertible matrix $`U : \operatorname{GL}(n, K)` has all its rows in {lean}`s`. -/
theorem exists_gl_forall_row_mem_of_span {s : Set (n → K)} (h_span : ⊤ ≤ span K s) :
    ∃ U : GL n K, ∀ i : n, U.val.row i ∈ s := by
  let b : Basis n K (n → K) :=
    (Basis.ofSpan h_span).reindex (Basis.indexEquiv (Basis.ofSpan h_span) (Pi.basisFun K n))
  have hb : ∀ i, b i ∈ s := fun i ↦
    Basis.ofSpan_subset h_span ⟨_, (Basis.reindex_apply ..).symm⟩
  refine ⟨((Matrix.linearIndependent_row_iff_isUnit (A := Matrix.of b)).mp
      b.linearIndependent).unit, fun i ↦ ?_⟩
  simpa only [IsUnit.unit_spec, Matrix.row_of] using hb i

/-- A set {lean}`s : Set (n → K)` spans $`n \to K` over a division ring {lean}`K` if and only if
there is an invertible matrix $`U : \operatorname{GL}(n, K)` whose rows all lie in {lean}`s`. -/
theorem span_eq_top_iff_exists_gl_forall_row_mem {s : Set (n → K)} :
    span K s = ⊤ ↔ ∃ U : GL n K, ∀ i : n, U.val.row i ∈ s := by
  refine ⟨fun h ↦ exists_gl_forall_row_mem_of_span h.ge, fun ⟨U, hU⟩ ↦ top_le_iff.mp ?_⟩
  rw [← Matrix.GeneralLinearGroup.span_range_row_eq_top U]
  exact span_mono (Set.range_subset_iff.mpr hU)

end DivisionRing

section Field

variable {K n : Type*} [Field K] [Fintype n] [DecidableEq n]

/-- If a set {lean}`s : Set (n → K)` spans $`n \to K` over a field {lean}`K`, then some invertible
matrix $`U : \operatorname{GL}(n, K)` has all its columns in {lean}`s`. -/
theorem exists_gl_forall_col_mem_of_span {s : Set (n → K)} (h_span : ⊤ ≤ span K s) :
    ∃ U : GL n K, ∀ i : n, U.val.col i ∈ s := by
  obtain ⟨U, hU⟩ := exists_gl_forall_row_mem_of_span h_span
  exact ⟨(Matrix.GeneralLinearGroup.transposeMulEquiv n U).unop, fun i ↦ by
    simpa [Matrix.GeneralLinearGroup.coe_unop_transposeMulEquiv, col_transpose] using hU i⟩

/-- A set {lean}`s : Set (n → K)` spans $`n \to K` over a field {lean}`K` if and only if there is an
invertible matrix $`U : \operatorname{GL}(n, K)` whose columns all lie in {lean}`s`. -/
theorem span_eq_top_iff_exists_gl_forall_col_mem {s : Set (n → K)} :
    span K s = ⊤ ↔ ∃ U : GL n K, ∀ i : n, U.val.col i ∈ s := by
  refine ⟨fun h ↦ exists_gl_forall_col_mem_of_span h.ge, fun ⟨U, hU⟩ ↦ top_le_iff.mp ?_⟩
  rw [← Matrix.GeneralLinearGroup.span_range_col_eq_top U]
  exact span_mono (Set.range_subset_iff.mpr hU)

end Field

end TauCeti
