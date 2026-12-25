/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Basis
public import Mathlib.LinearAlgebra.Trace
import scripts.DocRoles

set_option doc.verso true

/-!
# The trace of an endomorphism of a tensor square

A tensor square carries a basis indexed by _pairs_ of indices of a basis of the underlying module,
and the two tensor squares in the library — the binary $`M \otimes_{R} M` and the
{lean}`Fin 2`-indexed $`\bigotimes[R]^2 M` — differ only in how that pair index is spelled. This
file isolates the computation they share: an endomorphism of the square whose diagonal entry at the
pair $`(i, j)` is $`a_{ij} a_{ji}`, where $`a` is the matrix of an endomorphism $`f` of the module,
has trace $`tr (f \circ f)`, because summing $`a_{ij} a_{ji}` over all pairs is the trace of
$`a \cdot a`.

The endomorphism the two callers feed in is $`f \otimes f` composed with the flip of the two
factors, but nothing here knows that: the input is the diagonal of the matrix, so the statement is
about an arbitrary finite basis whose index type is equivalent to a pair type, and the two callers
supply their own basis and their own diagonal computation.

## Main results

* {forward}`Module.Basis.trace_eq_trace_comp_self_of_toMatrix_diag`: an endomorphism with diagonal
  entries $`a_{ij} a_{ji}` in a pair-indexed basis has trace $`tr (f \circ f)`.
-/

public section

namespace Module.Basis

variable {R M N ι κ : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N]
  [Module R N] [Finite ι]

/-- *An endomorphism whose diagonal entries are $`a_{ij} a_{ji}` has trace $`tr (f \circ f)`.* Here
$`a` is the matrix of {lean}`f` in the basis {lean}`b`, and the diagonal is read in a basis
{lean}`B` whose index type is equivalent, through {lean}`e`, to pairs of indices of {lean}`b`;
summing $`a_{ij} a_{ji}` over all pairs is the trace of $`a \cdot a`, which is the trace of
$`f \circ f`. Only the index type of {lean}`b` is assumed finite; the equivalence {lean}`e` ensures
that the index type of {lean}`B` is finite too. -/
theorem trace_eq_trace_comp_self_of_toMatrix_diag (b : Module.Basis ι R M)
    (B : Module.Basis κ R N) (e : κ ≃ ι × ι) (f : M →ₗ[R] M) (T : N →ₗ[R] N)
    (hdiag : ∀ p : κ, B.toMatrix (T ∘ B) p p
      = b.toMatrix (f ∘ b) (e p).1 (e p).2 * b.toMatrix (f ∘ b) (e p).2 (e p).1) :
    LinearMap.trace R N T = LinearMap.trace R M (f ∘ₗ f) := by
  classical
  let := Fintype.ofFinite ι
  let := Fintype.ofEquiv (ι × ι) e.symm
  rw [LinearMap.trace_eq_matrix_trace R B, LinearMap.trace_eq_matrix_trace R b,
    LinearMap.toMatrix_comp b b b f f, Matrix.trace, Matrix.trace]
  simp only [Matrix.diag_apply, LinearMap.toMatrix_eq_basisToMatrix, hdiag, Matrix.mul_apply,
    ← Fintype.sum_prod_type']
  exact Fintype.sum_equiv e _ _ fun _ ↦ rfl

end Module.Basis
