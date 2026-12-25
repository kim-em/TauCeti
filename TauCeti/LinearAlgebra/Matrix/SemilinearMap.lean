/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Basis
public import TauCeti.Algebra.Group.Hom.TwistedNorm.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The matrix of a semilinear map

Let $`\sigma` be a ring endomorphism of a commutative ring, let $`\Phi : V \to V` be a
$`\sigma`-semilinear map and let $`e` be a finite basis of $`V`. The matrix of $`\Phi` in $`e` is
$`A = \operatorname{toMatrix}_e(\Phi \circ e)` (Mathlib's
{name (full := Module.Basis.toMatrix)}`Basis.toMatrix`), whose $`i`-th column holds the coordinates
of $`\Phi(e(i))`. Since $`\Phi` is only semilinear, applying $`\Phi` multiplies coordinates by $`A`
after applying $`\sigma` to them, so the matrix of $`\Phi^n` is the $`n`-fold Frobenius norm
$`A \sigma(A) \cdots \sigma^{n-1}(A)` of $`A` (Tau Ceti's {name}`MonoidHom.twistedNorm`).

## Main results

* {forward}`LinearMap.repr_apply_eq_sum_toMatrix`: the coordinates of $`\Phi y` are $`A` applied to
  $`\sigma` of the coordinates of $`y`.
* {forward}`LinearMap.repr_iterate_eq_twistedNorm`: the columns of the $`n`-fold Frobenius norm of
  $`A` are the coordinates of $`\Phi^n(e(i))`.
* {forward}`LinearMap.twistedNorm_toMatrix_eq_diagonal`: if $`\Phi^r` is diagonal on $`e`, the
  $`r`-fold Frobenius norm of $`A` is the corresponding diagonal matrix.
-/

public section

open Function Module

namespace LinearMap

variable {R V ι : Type*} [CommRing R] [AddCommGroup V] [Module R V] {σ : R →+* R} [Fintype ι]
  {Φ : V →ₛₗ[σ] V} {e : Basis ι R V}

/-- The coordinates of {lean}`Φ y` in the basis {lean}`e` are the matrix {lean}`e.toMatrix (Φ ∘ e)`
of {lean}`Φ` applied to {lean}`σ` of the coordinates of {lean}`y`. -/
theorem repr_apply_eq_sum_toMatrix (y : V) (j : ι) :
    e.repr (Φ y) j = ∑ k, e.toMatrix (Φ ∘ e) j k * σ (e.repr y k) := by
  conv_lhs => rw [← e.sum_repr y]
  simp only [map_sum, map_smulₛₗ, sum_apply, smul_apply, smul_eq_mul,
    RingHom.id_apply, Basis.toMatrix_apply, Function.comp_apply, mul_comm]

/-- The columns of the {lean}`n`-fold Frobenius norm $`A \sigma(A) \cdots \sigma^{n-1}(A)` of the
matrix $`A` = {lean}`e.toMatrix (Φ ∘ e)` of {lean}`Φ` are the coordinates of {lean}`Φ^[n] (e i)`. -/
theorem repr_iterate_eq_twistedNorm [DecidableEq ι] (n : ℕ) (i j : ι) :
    e.repr (Φ^[n] (e i)) j =
      MonoidHom.twistedNorm (σ.mapMatrix : Matrix ι ι R →+* Matrix ι ι R).toMonoidHom n
        (e.toMatrix (Φ ∘ e)) j i := by
  induction n generalizing j with
  | zero => simp [Finsupp.single_apply, Matrix.one_apply, eq_comm]
  | succ n ih =>
    rw [iterate_succ_apply', repr_apply_eq_sum_toMatrix, MonoidHom.twistedNorm_succ,
      Matrix.mul_apply]
    simp [ih]

/-- If $`\Phi^r` is diagonal on the basis {lean}`e` with entries $`d(i)`, then the {lean}`r`-fold
Frobenius norm $`A \sigma(A) \cdots \sigma^{r-1}(A)` of the matrix $`A` = {lean}`e.toMatrix (Φ ∘ e)`
of {lean}`Φ` is the diagonal matrix of the $`d(i)`. -/
theorem twistedNorm_toMatrix_eq_diagonal [DecidableEq ι] {r : ℕ} {d : ι → R}
    (he : ∀ i, Φ^[r] (e i) = d i • e i) :
    MonoidHom.twistedNorm (σ.mapMatrix : Matrix ι ι R →+* Matrix ι ι R).toMonoidHom r
      (e.toMatrix (Φ ∘ e)) = Matrix.diagonal d := by
  ext j i
  rw [← repr_iterate_eq_twistedNorm, he, map_smul, smul_apply, e.repr_self,
    Matrix.diagonal_apply, Finsupp.single_apply, smul_eq_mul]
  split_ifs <;> simp_all

end LinearMap
