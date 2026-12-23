/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import scripts.DocRoles

set_option doc.verso true

/-!
# The Hermitian dilation of an element of a C⋆-algebra

For an element $`x` of a star algebra $`A`, the _Hermitian dilation_ of $`x` is the self-adjoint
$`2 \times 2` matrix $`\begin{pmatrix} 0 & x \\ x^\star & 0 \end{pmatrix}` in
{forward_lean}`CStarMatrix (Fin 2) (Fin 2) A`. It is additive and real linear in $`x`, its
off-diagonal corner recovers $`x`, and the product of two dilations is the diagonal matrix
$`\operatorname{diag}(x y^\star, x^\star y)`.

Over a C⋆-algebra, the dilation is isometric, and for families $`x`, $`y` indexed by a finite set

$`\left\|\sum_k D(x_k) D(y_k)\right\| = \max\left(\left\|\sum_k x_k y_k^\star\right\|, \left\|\sum_k x_k^\star y_k\right\|\right)`,

where $`D` is the dilation. Taking $`y = x`, the square function $`\left\|\sum_k D(x_k)^2\right\|`
of the self-adjoint family $`D(x_k)` is the larger of the row and column square functions
$`\left\|\sum_k x_k x_k^\star\right\|` and $`\left\|\sum_k x_k^\star x_k\right\|` of $`x`. This is
how estimates on Rademacher sums $`\sum_k \varepsilon_k x_k` proved for self-adjoint families in
$`M_2(A)`, such as the fourth-moment and truncation steps of Pisier's proof of the noncommutative
Khintchine inequality at $`p = 1`, apply to arbitrary families in $`A`: one proves them for
$`D(x_k)` and reads off the $`(0, 1)` entry, which does not increase norms
({name}`CStarMatrix.norm_entry_le_norm`).

## Main declarations

* {forward}`CStarMatrix.hermitianDilation`: the additive map
  $`x \mapsto \begin{pmatrix} 0 & x \\ x^\star & 0 \end{pmatrix}`.
* {forward}`CStarMatrix.isSelfAdjoint_hermitianDilation`: the dilation is self-adjoint.
* {forward}`CStarMatrix.hermitianDilation_mul_hermitianDilation`:
  $`D(x) D(y) = \operatorname{diag}(x y^\star, x^\star y)`.
* {forward}`CStarMatrix.norm_hermitianDilation`: $`\|D(x)\| = \|x\|`.
* {forward}`CStarMatrix.norm_sum_hermitianDilation_mul_hermitianDilation`: the norm of
  $`\sum_k D(x_k) D(y_k)`.

## References

* G. Pisier, _Grothendieck's theorem, past and present_, Bull. Amer. Math. Soc. 49 (2012),
  §9, proof of Theorem 9.1.
-/

public section

open Matrix

namespace CStarMatrix

section Algebraic

variable {A : Type*} [AddCommMonoid A] [StarAddMonoid A]

/-- The Hermitian dilation $`\begin{pmatrix} 0 & x \\ x^\star & 0 \end{pmatrix}` of $`x`, a
self-adjoint $`2 \times 2` matrix with $`x` in its $`(0, 1)` entry. -/
def hermitianDilation : A →+ CStarMatrix (Fin 2) (Fin 2) A where
  toFun x := ofMatrix !![0, x; star x, 0]
  map_zero' := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_add' x y := by ext i j; fin_cases i <;> fin_cases j <;> simp

theorem hermitianDilation_apply (x : A) : hermitianDilation x = ofMatrix !![0, x; star x, 0] :=
  (rfl)

@[simp]
theorem hermitianDilation_apply_zero_zero (x : A) : hermitianDilation x 0 0 = 0 :=
  (rfl)

@[simp]
theorem hermitianDilation_apply_zero_one (x : A) : hermitianDilation x 0 1 = x :=
  (rfl)

@[simp]
theorem hermitianDilation_apply_one_zero (x : A) : hermitianDilation x 1 0 = star x :=
  (rfl)

@[simp]
theorem hermitianDilation_apply_one_one (x : A) : hermitianDilation x 1 1 = 0 :=
  (rfl)

theorem hermitianDilation_injective : Function.Injective (hermitianDilation (A := A)) :=
  fun x y h => by simpa using congrFun₂ h 0 1

@[simp]
theorem hermitianDilation_inj {x y : A} : hermitianDilation x = hermitianDilation y ↔ x = y :=
  hermitianDilation_injective.eq_iff

/-- The Hermitian dilation is self-adjoint. -/
theorem isSelfAdjoint_hermitianDilation (x : A) : IsSelfAdjoint (hermitianDilation x) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [star_apply]

/-- The star of a Hermitian dilation is itself, as a rewrite rule for {tactic}`simp`. -/
@[simp]
theorem star_hermitianDilation (x : A) : star (hermitianDilation x) = hermitianDilation x :=
  (isSelfAdjoint_hermitianDilation x).star_eq

/-- The Hermitian dilation commutes with scalars whose star is trivial, such as real scalars
acting on a complex star algebra. -/
@[simp]
theorem hermitianDilation_smul {R : Type*} [Star R] [TrivialStar R] [SMulZeroClass R A]
    [StarModule R A] (r : R) (x : A) :
    hermitianDilation (r • x) = r • hermitianDilation x := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [star_smul]

end Algebraic

/-- The product of two Hermitian dilations is diagonal:
$`D(x) D(y) = \operatorname{diag}(x y^\star, x^\star y)`. -/
theorem hermitianDilation_mul_hermitianDilation {A : Type*} [NonUnitalNonAssocSemiring A]
    [StarAddMonoid A] (x y : A) :
    hermitianDilation x * hermitianDilation y = ofMatrix (diagonal ![x * star y, star x * y]) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_two]

section Norm

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- For finite families {lean}`x`, {lean}`y`, the sum $`\sum_k D(x_k) D(y_k)` of products of
Hermitian dilations has norm
$`\max\left(\left\|\sum_k x_k y_k^\star\right\|, \left\|\sum_k x_k^\star y_k\right\|\right)`. For
$`y = x` this is the larger of the row and column square functions of {lean}`x`. -/
theorem norm_sum_hermitianDilation_mul_hermitianDilation {ι : Type*} (s : Finset ι)
    (x y : ι → A) :
    ‖∑ k ∈ s, hermitianDilation (x k) * hermitianDilation (y k)‖ =
      max ‖∑ k ∈ s, x k * star (y k)‖ ‖∑ k ∈ s, star (x k) * y k‖ := by
  have h : ∑ k ∈ s, hermitianDilation (x k) * hermitianDilation (y k) =
      ofMatrix (diagonal ![∑ k ∈ s, x k * star (y k), ∑ k ∈ s, star (x k) * y k]) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [sum_apply, hermitianDilation_mul_hermitianDilation]
  rw [h, norm_ofMatrix_diagonal_fin_two]

/-- The Hermitian dilation is isometric:
$`\left\|\begin{pmatrix} 0 & x \\ x^\star & 0 \end{pmatrix}\right\| = \|x\|`. -/
@[simp]
theorem norm_hermitianDilation (x : A) : ‖hermitianDilation x‖ = ‖x‖ := by
  have h := CStarRing.norm_star_mul_self (x := hermitianDilation x)
  rw [star_hermitianDilation, hermitianDilation_mul_hermitianDilation,
    norm_ofMatrix_diagonal_fin_two, CStarRing.norm_self_mul_star, CStarRing.norm_star_mul_self,
    max_self] at h
  exact (mul_self_inj (norm_nonneg _) (norm_nonneg _)).1 h.symm

end Norm

end CStarMatrix
