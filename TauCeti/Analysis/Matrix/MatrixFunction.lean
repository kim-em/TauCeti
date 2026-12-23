/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import TauCeti.LinearAlgebra.Matrix.PrimaryFunction.Basic
import TauCeti.Analysis.Calculus.Deriv.Polynomial
import scripts.DocRoles

set_option doc.verso true

/-!
# The matrix function of a scalar function

For a scalar function $`f` on a nontrivially normed field $`\mathbb{k}` and a square matrix $`A`,
the matrix function {forward}`TauCeti.matrixFunction` of $`f` and $`A` is the primary matrix
function {name}`TauCeti.primaryFunction` of the jet $`\mu \mapsto j \mapsto f^{(j)}(\mu)` of
iterated derivatives of $`f`. When $`\mathbb{k}` is algebraically closed of characteristic zero,
such as $`\mathbb{C}`, it depends on $`f` only through the derivatives $`f^{(j)}(\mu)` at the
eigenvalues $`\mu` of $`A` of orders below the index of $`\mu`
({name}`TauCeti.primaryFunction_eq_iff`), so it is Higham's matrix function whenever $`f` is
differentiable often enough at the spectrum, for instance when $`f` is holomorphic on a
neighbourhood of the spectrum of a complex matrix.

Over a field that is not algebraically closed, such as $`\mathbb{R}`, the spectrum
$`\operatorname{spectrum}(\mathbb{k}, A)` can miss eigenvalues of $`A` (a real rotation matrix has
empty real spectrum), so {forward}`TauCeti.matrixFunction` of $`f` and $`A` is the value at $`A` of
an arbitrarily chosen interpolant and need not be Higham's $`f(A)`.

For a polynomial function the matrix function is the value of the polynomial at the matrix
({forward}`TauCeti.matrixFunction_polynomial`); in particular $`f(A) = A` for the identity and
$`f(A) = c` for a constant function $`c`.

## References

* N. J. Higham, _Functions of Matrices: Theory and Computation_, SIAM, 2008, Def. 1.4, p. 5.
-/

public section

open Matrix Polynomial

namespace TauCeti

variable {𝕜 n : Type*} [NontriviallyNormedField 𝕜] [Fintype n] [DecidableEq n]

/-- The _matrix function_ $`f(A)` of a scalar function {lean}`f`: the primary matrix function of the
jet of iterated derivatives of {lean}`f`, so that $`f^{(j)}(\mu)` is used at each eigenvalue $`\mu`
of {lean}`A` for every $`j` below the index of $`\mu`. It is Higham's matrix function when {lean}`𝕜`
is algebraically closed of characteristic zero, such as $`\mathbb{C}`, and {lean}`f` has derivatives
of every order below the index at each eigenvalue (for instance {lean}`f` holomorphic near the
spectrum); otherwise Higham's $`f(A)` is undefined and {name}`iteratedDeriv` supplies junk values.
Over other fields the spectrum in {lean}`𝕜` can miss eigenvalues of {lean}`A`, and then the value
depends on the choice of interpolant and need not be Higham's. -/
noncomputable def matrixFunction (f : 𝕜 → 𝕜) (A : Matrix n n 𝕜) : Matrix n n 𝕜 :=
  primaryFunction A fun μ j ↦ iteratedDeriv j f μ

theorem matrixFunction_def (f : 𝕜 → 𝕜) (A : Matrix n n 𝕜) :
    matrixFunction f A = primaryFunction A fun μ j ↦ iteratedDeriv j f μ :=
  (rfl)

variable [IsAlgClosed 𝕜] [CharZero 𝕜]

/-- The matrix function of a polynomial function is the value of the polynomial at the matrix. -/
@[simp]
theorem matrixFunction_polynomial (p : 𝕜[X]) (A : Matrix n n 𝕜) :
    matrixFunction (fun x ↦ p.eval x) A = aeval A p := by
  simp only [matrixFunction_def, Polynomial.iteratedDeriv]
  exact primaryFunction_eval_iterate_derivative A p

/-- The matrix function of the identity is the matrix itself. -/
@[simp]
theorem matrixFunction_id (A : Matrix n n 𝕜) : matrixFunction id A = A := by
  simpa [Function.id_def] using matrixFunction_polynomial X A

/-- The matrix function of a constant function {lean}`c` is the scalar matrix {lean}`c`. -/
@[simp]
theorem matrixFunction_const (c : 𝕜) (A : Matrix n n 𝕜) :
    matrixFunction (fun _ ↦ c) A = algebraMap 𝕜 (Matrix n n 𝕜) c := by
  simpa using matrixFunction_polynomial (C c) A

end TauCeti
