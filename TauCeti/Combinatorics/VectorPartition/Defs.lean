/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Mul
import scripts.DocRoles

set_option doc.verso true

/-!
# Vector partitions

For an integer matrix $`A` with rows indexed by $`\kappa` and columns by a finite type $`\iota`, a
*vector partition* of an integer vector $`b` is a vector $`c` of natural numbers with $`A c = b`:
a way of writing $`b` as a sum of columns of $`A`, the column $`j` used $`c(j)` times. This file
defines the set of vector partitions with its membership lemma and imports only matrix
multiplication, so that files which use the set without the counting theory need no heavy import.
The vector partition function and its properties are in
{module -checked}`TauCeti.Combinatorics.VectorPartition.Basic`.

## Main definitions

* {forward}`Matrix.vectorPartitions` of $`A` and $`b`: the vector partitions of $`b` with parts the
  columns of $`A`.

## Main statements

* {forward}`Matrix.mem_vectorPartitions`: $`c` is a vector partition of $`b` exactly when
  $`A c = b`.

## References

* B. Sturmfels, _On vector partition functions_, J. Combin. Theory Ser. A *72* (1995), 302–309.
-/

public section

namespace Matrix

variable {κ ι : Type*} [Fintype ι]

/-- The _vector partitions_ of {lean}`b` with parts the columns of the integer matrix {lean}`A`: the
vectors $`c` of natural numbers with $`A c = b`. -/
def vectorPartitions (A : Matrix κ ι ℤ) (b : κ → ℤ) : Set (ι → ℕ) :=
  {c | A *ᵥ (fun j => (c j : ℤ)) = b}

@[simp] theorem mem_vectorPartitions {A : Matrix κ ι ℤ} {b : κ → ℤ} {c : ι → ℕ} :
    c ∈ A.vectorPartitions b ↔ A *ᵥ (fun j => (c j : ℤ)) = b := Iff.rfl

end Matrix
