/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

-- `MvPolynomial.eq_of_eval_eq_on_gl`, the Zariski density of the invertible matrices, together with
-- the `GL` notation and the coercion of an element of `GL m k` to a matrix.
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.MvPolynomial
public import Mathlib.LinearAlgebra.Multilinear.Basic
-- `Matrix.single`, the matrix units in which the arguments are expanded.
public import Mathlib.Data.Matrix.Basis
import scripts.DocRoles

set_option doc.verso true

/-!
# A multilinear map on matrices is determined on the diagonal by the invertible matrices

Let $`\Theta` be a multilinear form in $`\iota` matrix arguments over a commutative semiring $`K`.
Its *diagonal* $`Y \mapsto \Theta (Y, \ldots, Y)` is a polynomial function of the entries of $`Y`:
expanding each argument in the matrix units {name}`Matrix.single` $`i`, $`j`, $`1` writes it as a
sum, over the functions $`a : \iota \to m \times n`, of the constant
$`\Theta(i \mapsto \operatorname{single}((a(i))_1, (a(i))_2, 1))` times the monomial
$`\prod_i Y((a(i))_1, (a(i))_2)`. The matrices need not be square. That is
{forward}`MultilinearMap.exists_mvPolynomial_eval_eq_apply_const` below.

Over an _infinite_ field the invertible square matrices are Zariski dense, so such a polynomial
function vanishes everywhere as soon as it vanishes on $`\operatorname{GL}(m, K)`
({name}`MvPolynomial.eq_of_eval_eq_on_gl`). Hence a multilinear map, with values in any $`K`-vector
space, whose diagonal kills every invertible matrix has zero diagonal:
{forward}`MultilinearMap.apply_const_eq_zero_of_eq_zero_on_gl`.

This is the form in which density is used to pass from the invertible diagonal operators
$`g^{\otimes\iota}` on a tensor power to all of them; the argument is stated here on matrices, where
the ambient polynomial ring {name}`MvPolynomial` in the variables $`m \times m` over $`K` and the
density statement live.

## Main results

* {forward}`MultilinearMap.exists_mvPolynomial_eval_eq_apply_const`: the diagonal of a multilinear
  form on (possibly rectangular) matrices is the evaluation of a polynomial in the matrix entries.
* {forward}`MultilinearMap.apply_const_eq_zero_of_eq_zero_on_gl`: over an infinite field, a
  vector-valued multilinear map on matrices whose diagonal vanishes on the invertible matrices has
  vanishing diagonal.
-/

public section

open Matrix MvPolynomial

namespace MultilinearMap

universe u v v' w w'

variable {ι : Type u} {m : Type v} {n : Type v'} {K : Type w} [Finite ι]

section CommSemiring

variable [Finite m] [Finite n] [CommSemiring K]

/-- *The diagonal of a multilinear form on matrices is a polynomial in the matrix entries.*
Expanding each of the {lean}`ι` arguments in the matrix units, the value $`\Theta (Y, \ldots, Y)` is
a sum of constants times monomials $`\prod_i Y((a(i))_1, (a(i))_2)` indexed by the functions
$`a : \iota \to m \times n`. -/
theorem exists_mvPolynomial_eval_eq_apply_const
    (Θ : MultilinearMap (RingHom.id K) (fun _ : ι => Matrix m n K) K) :
    ∃ P : MvPolynomial (m × n) K, ∀ Y : Matrix m n K,
      MvPolynomial.eval (fun p : m × n => Y p.1 p.2) P = Θ fun _ => Y := by
  classical
  cases nonempty_fintype ι
  cases nonempty_fintype m
  cases nonempty_fintype n
  refine ⟨∑ a : ι → m × n, C (Θ fun i => single (a i).1 (a i).2 1) * ∏ i, X (a i), fun Y => ?_⟩
  have hY : Y = ∑ p : m × n, Y p.1 p.2 • single p.1 p.2 (1 : K) := by
    simp [Fintype.sum_prod_type, ← matrix_eq_sum_single]
  -- Expand each argument of `Θ` in the matrix units (rewriting only the right-hand side).
  conv_rhs => rw [hY, Θ.map_sum]; simp only [Θ.map_smul_univ, smul_eq_mul]
  simp [mul_comm]

end CommSemiring

section Field

variable {M : Type w'} [Fintype m] [DecidableEq m] [Field K] [Infinite K] [AddCommGroup M]
  [Module K M]

/-- *A multilinear map on matrices whose diagonal vanishes on the invertible matrices has vanishing
diagonal*, over an infinite field {lean}`K` and with values in any {lean}`K`-vector space {lean}`M`.
Each coordinate of the diagonal in a basis of {lean}`M` is a polynomial function of the matrix
entries (the square case of {name}`MultilinearMap.exists_mvPolynomial_eval_eq_apply_const`), and
over an infinite field the invertible matrices are Zariski dense. -/
theorem apply_const_eq_zero_of_eq_zero_on_gl (Θ : MultilinearMap (RingHom.id K) (fun _ : ι =>
    Matrix m m K) M)
    (h : ∀ g : GL m K, (Θ fun _ => (g : Matrix m m K)) = 0) (Y : Matrix m m K) :
    (Θ fun _ => Y) = 0 := by
  let b := Module.Free.chooseBasis K M
  refine b.ext_elem fun i => ?_
  obtain ⟨P, hP⟩ := ((b.coord i).compMultilinearMap Θ).exists_mvPolynomial_eval_eq_apply_const
  have hzero : P = 0 := MvPolynomial.eq_of_eval_eq_on_gl fun g => by simp [hP, h g]
  simpa [hzero] using (hP Y).symm

end Field

end MultilinearMap
