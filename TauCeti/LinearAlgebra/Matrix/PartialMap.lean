/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Products with the matrix of a partial map on indices

A partial map on basis indices, given by a map $`\sigma : n \to m` defined on the indices satisfying
a predicate $`p`, has the $`0`/$`1` matrix $`X` with
$`X(a, b) = \begin{cases} 1 & \text{if } p(b) \land a = \sigma(b) \\ 0 & \text{otherwise} \end{cases}`:
column $`b` is the standard basis vector at $`\sigma b` when $`p(b)` holds, and zero otherwise.
Raising and lowering matrices of a weight basis have this shape, with $`\sigma` a reflection of the
indices.

The lemmas here evaluate the matrix products with such an $`X` entrywise, and more generally with a
weighted matrix
$`X(a, b) = \begin{cases} \varepsilon(b) & \text{if } p(b) \land a = \sigma(b) \\ 0 & \text{otherwise} \end{cases}`,
whose column $`b` is $`\varepsilon b` times the standard basis vector at $`\sigma b`; the raising
and lowering matrices of a sum of a module and its dual have this shape with signs $`\varepsilon`.
Multiplying by $`X` on the right selects a column; multiplying on the left selects a row once
$`\sigma` is an involution, so that $`a = \sigma b` exactly when $`b = \sigma a`; and the
combination $`\sum_d X(d, c) \cdot N(d)` of a family of matrices selects the member at $`\sigma c`.

Mathlib's {name (scope := "Mathlib.Data.Matrix.PEquiv")}`PEquiv.toMatrix_mul_apply` and
{name (scope := "Mathlib.Data.Matrix.PEquiv")}`PEquiv.mul_toMatrix_apply` are the corresponding
statements for the matrix of a bundled partial equivalence; the lemmas here take the entries of $`X`
as a hypothesis instead, as they arise from explicit raising and lowering matrices.

## Main results

* {forward}`Matrix.mul_apply_of_apply_eq_ite_left`: the entries of $`X \cdot N` for an involution
  $`\sigma`.
* {forward}`Matrix.mul_apply_of_apply_eq_ite_right`: the entries of $`N \cdot X`.
* {forward}`Matrix.sum_smul_apply_of_apply_eq_ite`: the entries of $`\sum_d X(d, c) \cdot N(d)`.
* {forward}`Matrix.mul_apply_of_apply_eq_ite_weight_left`,
  {forward}`Matrix.mul_apply_of_apply_eq_ite_weight_right` and
  {forward}`Matrix.sum_smul_apply_of_apply_eq_ite_weight`: the same three for a weighted matrix.
-/

public section

namespace Matrix

variable {l m n o α : Type*} [NonAssocSemiring α] {p : n → Prop} [DecidablePred p]

/-- Multiplying on the left by a weighted matrix of an involutive partial map {lean}`σ` on indices
picks out row {lean}`σ a`, scaled by the weight of column {lean}`σ a`, provided {lean}`σ a` lies in
the domain. -/
theorem mul_apply_of_apply_eq_ite_weight_left [Fintype n] [DecidableEq n] {X : Matrix n n α}
    {σ : n → n} {ε : n → α} (hσ : Function.Involutive σ)
    (hX : ∀ a b, X a b = if p b ∧ a = σ b then ε b else 0) (N : Matrix n o α) (a : n) (b : o) :
    (X * N) a b = if p (σ a) then ε (σ a) * N (σ a) b else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (σ a)]
  · simp [hX, hσ a]
  · intro k _ hk
    rw [hX]
    split_ifs with h
    · exact absurd (by rw [h.2, hσ]) hk
    · exact zero_mul _
  · simp

/-- Multiplying on the left by the matrix of an involutive partial map {lean}`σ` on indices picks
out row {lean}`σ a`, provided {lean}`σ a` lies in the domain. -/
theorem mul_apply_of_apply_eq_ite_left [Fintype n] [DecidableEq n] {X : Matrix n n α}
    {σ : n → n} (hσ : Function.Involutive σ) (hX : ∀ a b, X a b = if p b ∧ a = σ b then 1 else 0)
    (N : Matrix n o α) (a : n) (b : o) : (X * N) a b = if p (σ a) then N (σ a) b else 0 := by
  simpa using mul_apply_of_apply_eq_ite_weight_left (ε := fun _ => 1) hσ hX N a b

/-- Multiplying on the right by a weighted matrix of a partial map {lean}`σ` on indices picks out
column {lean}`σ b`, scaled by the weight of column {lean}`b`, provided {lean}`b` lies in the domain.
-/
theorem mul_apply_of_apply_eq_ite_weight_right [Fintype m] [DecidableEq m] {X : Matrix m n α}
    {σ : n → m} {ε : n → α} (hX : ∀ a b, X a b = if p b ∧ a = σ b then ε b else 0)
    (N : Matrix l m α) (a : l) (b : n) :
    (N * X) a b = if p b then N a (σ b) * ε b else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (σ b)]
  · simp [hX]
  · intro k _ hk
    rw [hX]
    split_ifs with h
    · exact absurd h.2 hk
    · exact mul_zero _
  · simp

/-- Multiplying on the right by the matrix of a partial map {lean}`σ` on indices picks out column
{lean}`σ b`, provided {lean}`b` lies in the domain. -/
theorem mul_apply_of_apply_eq_ite_right [Fintype m] [DecidableEq m] {X : Matrix m n α} {σ : n → m}
    (hX : ∀ a b, X a b = if p b ∧ a = σ b then 1 else 0) (N : Matrix l m α) (a : l) (b : n) :
    (N * X) a b = if p b then N a (σ b) else 0 := by
  simpa using mul_apply_of_apply_eq_ite_weight_right (ε := fun _ => 1) hX N a b

/-- Combining a family of matrices with the coefficients of column {lean}`c` of a weighted matrix of
a partial map {lean}`σ` on indices picks out the member at {lean}`σ c`, scaled by the weight of
column {lean}`c`, provided {lean}`c` lies in the domain. -/
theorem sum_smul_apply_of_apply_eq_ite_weight [Fintype m] [DecidableEq m] {X : Matrix m n α}
    {σ : n → m} {ε : n → α} (hX : ∀ a b, X a b = if p b ∧ a = σ b then ε b else 0)
    (N : m → Matrix l o α) (c : n) (a : l) (b : o) :
    (∑ d, X d c • N d) a b = if p c then ε c * N (σ c) a b else 0 := by
  rw [Matrix.sum_apply, Finset.sum_eq_single (σ c)]
  · simp [hX]
  · intro d _ hd
    rw [Matrix.smul_apply, hX]
    split_ifs with h
    · exact absurd h.2 hd
    · exact zero_smul _ _
  · simp

/-- Combining a family of matrices with the coefficients of column {lean}`c` of the matrix of a
partial map {lean}`σ` on indices picks out the member at {lean}`σ c`, provided {lean}`c` lies in the
domain. -/
theorem sum_smul_apply_of_apply_eq_ite [Fintype m] [DecidableEq m] {X : Matrix m n α} {σ : n → m}
    (hX : ∀ a b, X a b = if p b ∧ a = σ b then 1 else 0) (N : m → Matrix l o α) (c : n) (a : l)
    (b : o) : (∑ d, X d c • N d) a b = if p c then N (σ c) a b else 0 := by
  simpa using sum_smul_apply_of_apply_eq_ite_weight (ε := fun _ => 1) hX N c a b

end Matrix
