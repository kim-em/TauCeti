/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Rank
import scripts.DocRoles

set_option doc.verso true

/-!
# Idempotents with the same image have the same rank

Square matrices $`p` and $`q` over a commutative semiring with the strong rank condition with
$`p q = q` and $`q p = p` have the same rank ({forward}`Matrix.rank_eq_of_mul_eq_of_mul_eq`). For
idempotents these equations say that $`p` and $`q` have the same image.

## References

* This follows the rank comparison in the source's lemma on the existence of a semiconjugating
  element of the Iwasawa set in [src/Lib/Adelic/TraceFormula/CoprimeFactors.lean][CoprimeFactors] of
  the community Riemann hypothesis repository
  (https://github.com/leanprover-community/riemann-hypothesis at
  [bc0e48a9c6][riemannhypothesis-bc0e48a], Apache 2.0, descended from grh-lean,
  https://github.com/lsernau/grh-lean).

[CoprimeFactors]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Adelic/TraceFormula/CoprimeFactors.lean
[riemannhypothesis-bc0e48a]: https://github.com/leanprover-community/riemann-hypothesis/tree/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5
-/

public section

namespace Matrix

/-- Two square matrices {lean}`p` and {lean}`q` with $`p q = q` and $`q p = p` (for idempotents, the
same image) have the same rank. -/
theorem rank_eq_of_mul_eq_of_mul_eq {n R : Type*} [Fintype n] [CommSemiring R]
    [StrongRankCondition R] {p q : Matrix n n R} (hpq : p * q = q) (hqp : q * p = p) :
    p.rank = q.rank :=
  le_antisymm (by simpa only [hqp] using rank_mul_le_left q p)
    (by simpa only [hpq] using rank_mul_le_left p q)

end Matrix
