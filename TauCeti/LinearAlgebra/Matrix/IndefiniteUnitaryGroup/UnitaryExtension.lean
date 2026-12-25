/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Tactic.Abel
import TauCeti.LinearAlgebra.Matrix.Submatrix.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Extending isometric blocks to preserve a diagonal sign form

Extending a matrix $`u` satisfying $`u^{H} u = 1` on a constant-sign coordinate block $`\sigma(X)`
by the identity on the remaining coordinates gives a matrix $`s` preserving the diagonal sign form
$`J = \operatorname{diagonal}(i \mapsto (\varepsilon(i) : R))`, i.e. $`s^{H} J s = J`. The common
sign $`c` on $`\sigma(X)` may be either $`1` or $`-1`. When $`R` is a commutative star ring (such as
$`\mathbb{C}`) or $`u` is also invertible, $`s` lies in the indefinite unitary group of $`J`. In the
case $`R = \mathbb{C}` with its usual conjugation and topology, $`u` is then unitary, so this
modifies the $`\sigma(X)` block of a $`J`-unitary matrix by a factor from the compact unitary group
of $`X` without leaving that group.

Concretely, for any injective coordinate map $`\sigma : X \to n`, any diagonal sign form
$`J = \operatorname{diagonal}(i \mapsto (\varepsilon(i) : R))` over a star ring $`R` whose sign
$`\varepsilon(\sigma(x)) = c` is constant along $`\sigma(X)`, and any
$`u : \operatorname{Matrix}(X, X, R)` with $`u^{H} u = 1`, the extension $`s = 1 + Q (u - 1) Q^{H}`
(where $`Q` given by {name}`Matrix.submatrix` of the identity $`1 : \operatorname{Matrix}(n, n, R)`
along $`\operatorname{id}` and $`\sigma`) satisfies $`s^{H} J s = J`.

## Main results

* {forward}`TauCeti.conjTranspose_one_add_submatrix_one_mul_sub_one_mul_diagonal_mul`:
  $`s^{H} J s = J` for $`s = 1 + Q (u - 1) Q^{H}`.

## References

* {url}`https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh`
  (Apache 2.0, Copyright 2026 Anthropic, PBC): adapted from the source's lemma
  [New.DiscreteSeries.exists\_unitary\_sub\_one\_eq\_inclMatrix][Localization-239]
  ([src/New/Appendix/DiscreteSeries/Localization.lean][Localization]), generalized from the source's
  sign group USign of $`\varepsilon`, $`\mathbb{C}`, $`e : X \oplus Y \simeq n`, and
  $`\varepsilon = +1` to any {name}`Ring` $`R` with a {name}`StarRing` instance, injective
  $`\sigma : X \to n`, and constant sign $`c : \mathbb{Z}^x` on $`\sigma(X)`.

[Localization]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Appendix/DiscreteSeries/Localization.lean
[Localization-239]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Appendix/DiscreteSeries/Localization.lean#L239
-/

public section

open Matrix
open scoped Matrix

namespace TauCeti

/-- Extending a matrix {lean}`u : Matrix X X R` with {lean}`uᴴ * u = 1` by the identity off an
injective coordinate subset $`\sigma : X \to n` of constant sign $`\varepsilon(\sigma(x)) = c`
yields a matrix $`s = 1 + Q (u - 1) Q^{H}` preserving
$`J = \operatorname{diagonal}(i \mapsto (\varepsilon(i) : R))`. -/
theorem conjTranspose_one_add_submatrix_one_mul_sub_one_mul_diagonal_mul
    {n X R : Type*} [Fintype n] [DecidableEq n] [Fintype X] [DecidableEq X]
    [Ring R] [StarRing R] {σ : X → n} (hσ : Function.Injective σ)
    {ε : n → ℤˣ} {c : ℤˣ} (hε : ∀ x : X, ε (σ x) = c)
    {u : Matrix X X R} (hu : uᴴ * u = 1) :
    (1 + (1 : Matrix n n R).submatrix id σ * (u - 1) *
        ((1 : Matrix n n R).submatrix id σ)ᴴ)ᴴ *
      Matrix.diagonal (fun i ↦ (ε i : R)) *
      (1 + (1 : Matrix n n R).submatrix id σ * (u - 1) *
        ((1 : Matrix n n R).submatrix id σ)ᴴ) =
      Matrix.diagonal (fun i ↦ (ε i : R)) := by
  set J : Matrix n n R := Matrix.diagonal fun i ↦ (ε i : R)
  set Q : Matrix n X R := (1 : Matrix n n R).submatrix id σ
  have hQ_conj : Qᴴ = (1 : Matrix n n R).submatrix σ id := by
    simp only [Q, conjTranspose_submatrix, conjTranspose_one]
  have hQ_iso : Qᴴ * Q = 1 := by
    rw [hQ_conj]
    exact Matrix.submatrix_one_mul_submatrix_one ⟨σ, hσ⟩
  have hJ_Q : J * Q = (c : ℤ) • Q := by
    ext i x
    by_cases hi : i = σ x <;> simp [J, Q, diagonal_mul, Matrix.one_apply, hi, hε]
  have hQ_J : Qᴴ * J = (c : ℤ) • Qᴴ := by
    ext x i
    by_cases hi : i = σ x <;> simp [J, hQ_conj, mul_diagonal, Matrix.one_apply, hi, eq_comm, hε]
  have h_expand : (uᴴ - 1) + (u - 1) + (uᴴ - 1) * (u - 1) = 0 := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hu]
    abel
  have h_conj : (1 + Q * (u - 1) * Qᴴ)ᴴ = 1 + Q * (uᴴ - 1) * Qᴴ := by
    simp only [conjTranspose_add, conjTranspose_one, conjTranspose_mul, conjTranspose_sub,
      conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [h_conj]
  calc (1 + Q * (uᴴ - 1) * Qᴴ) * J * (1 + Q * (u - 1) * Qᴴ)
      = J + Q * (uᴴ - 1) * (Qᴴ * J) + (J * Q) * (u - 1) * Qᴴ +
          Q * (uᴴ - 1) * ((Qᴴ * J) * Q) * (u - 1) * Qᴴ := by
        simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
          Matrix.mul_assoc, add_assoc]
    _ = J + (c : ℤ) • (Q * ((uᴴ - 1) + (u - 1) + (uᴴ - 1) * (u - 1)) * Qᴴ) := by
        simp only [hJ_Q, hQ_J, Matrix.smul_mul, Matrix.mul_smul, hQ_iso, Matrix.mul_one,
          Matrix.mul_add, Matrix.add_mul, smul_add, Matrix.mul_assoc, add_assoc]
    _ = J := by rw [h_expand, Matrix.mul_zero, Matrix.zero_mul, smul_zero, add_zero]

end TauCeti
