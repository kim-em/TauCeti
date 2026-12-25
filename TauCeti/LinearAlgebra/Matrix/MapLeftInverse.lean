/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.RowCol
import TauCeti.Data.Matrix.Mul
import scripts.DocRoles

set_option doc.verso true

/-!
# Nonvanishing of products from left inverses of mapped matrices

Let $`K` be a semifield, $`A` a $`K`-algebra and $`\psi : A \to R` a ring homomorphism to a nonzero
semiring. For $`X \in \operatorname{GL}_n(A)` and a nonzero $`d \in K^n`, the vector $`\psi(X d)` is
nonzero. Hence a product $`D^* U (X c)` with $`D` invertible, $`c \ne 0` and $`\psi(U)` left
invertible is nonzero, and, for $`A` commutative, so is a product $`(X d)^* U C` with $`d \ne 0`,
$`C` invertible and $`\psi(U)^T` left invertible. Columns are written
{lean}`Matrix.replicateCol Unit`.

## Main results

* {forward}`RingHom.comp_mulVec_algebraMap_ne_zero`: $`\psi \circ (X d) \ne 0` for $`X` invertible
  and $`d \ne 0`.
* {forward}`RingHom.conjTranspose_mul_mul_ne_zero`: $`D^* U (X c) \ne 0` for $`D` invertible and
  $`c \ne 0` when $`\psi(U)` has a left inverse.
* {forward}`RingHom.conjTranspose_mul_mul_ne_zero_of_transpose`: $`(X d)^* U C \ne 0` for $`d \ne 0`
  and $`C` invertible when $`\psi(U)^T` has a left inverse.

## Attribution

Ported from the source's lemma on products with a coordinate matrix on the left and its counterpart
with the coordinate matrix on the right in
[src/Lib/Weil/DualPair/ShortIsotropicVectors.lean][ShortIsotropicVectors] of the community Riemann
Hypothesis repository (https://github.com/leanprover-community/riemann-hypothesis, commit
[bc0e48a9c6][riemannhypothesis-bc0e48a], Apache 2.0; it descends from
https://github.com/lsernau/grh-lean). There they are stated for coordinates of rational vectors in
finite adelic frames; here for any algebra over a semifield.

[ShortIsotropicVectors]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Weil/DualPair/ShortIsotropicVectors.lean
[riemannhypothesis-bc0e48a]: https://github.com/leanprover-community/riemann-hypothesis/tree/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5
-/

public section

open Matrix

namespace RingHom

variable {K A R : Type*} [Semifield K] [Semiring R] [Nontrivial R] {n n' : Type*} [Fintype n]
  [DecidableEq n] [Fintype n'] [DecidableEq n']

section Semiring

variable [Semiring A] [Algebra K A]

/-- For {lean}`X` invertible over a {lean}`K`-algebra {lean}`A` and a nonzero $`d \in K^n`, the
vector {lean}`(X : Matrix n n A) *ᵥ (algebraMap K A ∘ d)` stays nonzero after any ring homomorphism
{lean}`ψ` from {lean}`A` to a nonzero semiring. -/
theorem comp_mulVec_algebraMap_ne_zero (ψ : A →+* R) (X : GL n A) {d : n → K} (hd : d ≠ 0) :
    ψ ∘ ((X : Matrix n n A) *ᵥ (algebraMap K A ∘ d)) ≠ 0 := by
  -- `ψ(X d) = ψ(X) ψ(d)` with `ψ(X)` invertible, and an entry of `ψ(d)` is a unit.
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hd
  have h_unit : IsUnit (ψ (algebraMap K A (d k))) :=
    ((isUnit_iff_ne_zero.2 hk).map (algebraMap K A)).map ψ
  have h_map : ψ ∘ ((X : Matrix n n A) *ᵥ (algebraMap K A ∘ d)) =
      (X : Matrix n n A).map ψ *ᵥ (ψ ∘ algebraMap K A ∘ d) :=
    funext (ψ.map_mulVec _ _)
  intro h
  rw [h_map, ← mulVec_zero ((X : Matrix n n A).map ψ)] at h
  exact h_unit.ne_zero (congrFun (mulVec_injective_of_isUnit (X.isUnit.map ψ.mapMatrix) h) k)

variable [StarRing A]

/-- *Products with a column on the right.* Let {lean}`D` be invertible over a {lean}`K`-algebra
{lean}`A`, {lean}`X` invertible, $`c \in K^n` nonzero and {lean}`U` an $`n' \times n` matrix over
{lean}`A` such that $`\psi(U)` has a left inverse for a ring homomorphism {lean}`ψ` from {lean}`A`
to a nonzero semiring. Then $`D^* U (X c) \ne 0`. -/
theorem conjTranspose_mul_mul_ne_zero (ψ : A →+* R) (D : GL n' A) (X : GL n A) {c : n → K}
    (hc : c ≠ 0) {U : Matrix n' n A} (hU : ∃ L : Matrix n n' R, L * U.map ψ = 1) :
    (D : Matrix n' n' A)ᴴ * U * replicateCol Unit ((X : Matrix n n A) *ᵥ (algebraMap K A ∘ c)) ≠
      0 := by
  -- Cancelling the unit `D*` and then `ψ(U)`, which has a left inverse, leaves `ψ(X c) = 0`.
  intro h
  obtain ⟨L, hL⟩ := hU
  set v := (X : Matrix n n A) *ᵥ (algebraMap K A ∘ c)
  have h₁ : U * replicateCol Unit v = 0 :=
    mul_right_injective_of_mul_eq_one D.isUnit.star.val_inv_mul <| by
      simpa only [star_eq_conjTranspose, ← Matrix.mul_assoc, Matrix.mul_zero] using h
  have h_col : replicateCol Unit (ψ ∘ v) = (replicateCol Unit v).map ψ := by
    ext
    simp
  have h₂ : replicateCol Unit (ψ ∘ v) = 0 := by
    refine mul_right_injective_of_mul_eq_one hL ?_
    simp only [h_col, ← Matrix.map_mul, h₁, Matrix.mul_zero, Matrix.map_zero _ (map_zero ψ)]
  exact ψ.comp_mulVec_algebraMap_ne_zero X hc ((replicateCol_eq_zero _).mp h₂)

end Semiring

variable [CommSemiring A] [StarRing A] [Algebra K A]

/-- *Products with a column on the left.* Let {lean}`X` be invertible over a commutative
{lean}`K`-algebra {lean}`A`, $`d \in K^{n'}` nonzero, {lean}`C` invertible and {lean}`U` an
$`n' \times n` matrix over {lean}`A` such that $`\psi(U)^T` has a left inverse for a ring
homomorphism {lean}`ψ` from {lean}`A` to a nonzero semiring. Then $`(X d)^* U C \ne 0`. -/
theorem conjTranspose_mul_mul_ne_zero_of_transpose (ψ : A →+* R) (X : GL n' A) {d : n' → K}
    (hd : d ≠ 0) {U : Matrix n' n A} (C : GL n A) (hU : ∃ L : Matrix n' n R, L * (U.map ψ)ᵀ = 1) :
    (replicateCol Unit ((X : Matrix n' n' A) *ᵥ (algebraMap K A ∘ d)))ᴴ * U *
      (C : Matrix n n A) ≠ 0 := by
  -- The conjugate transpose `C* U* (X d)` is nonzero, as `(ψ ∘ star)(U*) = ψ(U)ᵀ`.
  obtain ⟨L, hL⟩ := hU
  have h_map : Uᴴ.map (ψ.comp (starRingEnd A)) = (U.map ψ)ᵀ := by
    ext i j
    simp [starRingEnd_apply]
  have h := (ψ.comp (starRingEnd A)).conjTranspose_mul_mul_ne_zero C X hd ⟨L, by rwa [h_map]⟩
  intro h₀
  refine h ?_
  simpa only [Matrix.conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
    conjTranspose_zero] using congrArg conjTranspose h₀

end RingHom
