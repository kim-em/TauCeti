/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Embedding.Boundary
import scripts.DocRoles

set_option doc.verso true

/-!
# The boundary of the embedding $`n \mapsto -n`

Mathlib computes the upper boundary of the embedding {name}`ComplexShape.embeddingUpIntLE`
$`p : n \mapsto p - n` of {lean}`ComplexShape.down ℕ` into {lean}`ComplexShape.up ℤ`. This file
records the same computation for {name}`ComplexShape.embeddingDownNat` $`: n \mapsto -n`, which
agrees with {forward_lean (ns := ComplexShape)}`embeddingUpIntLE 0` only up to $`0 - n = -n`.

The upper boundary of an embedding is where good truncation along it replaces the components of a
complex by cycles. The lemma here reduces every upper-boundary condition for good truncation along
{forward_lean (ns := ComplexShape)}`embeddingDownNat` to the single degree $`0`. For a cochain
complex $`K` indexed by $`\mathbb{Z}`, this truncation keeps the nonpositive cohomological degrees:
it is $`\tau_{\le 0} K` in cohomological grading, that is $`\tau_{\ge 0} K` in homological grading.

## Main results

* {forward}`ComplexShape.boundaryLE_embeddingDownNat_iff`: the boundary of
  {forward_lean (ns := ComplexShape)}`embeddingDownNat` is $`0`.
-/

public section

namespace ComplexShape

/-- The only boundary degree of the embedding $`n \mapsto -n` of {lean}`ComplexShape.down ℕ` into
{lean}`ComplexShape.up ℤ` is $`0`. -/
@[simp]
lemma boundaryLE_embeddingDownNat_iff (n : ℕ) :
    embeddingDownNat.BoundaryLE n ↔ n = 0 := by
  -- `embeddingDownNat` is `embeddingUpIntLE 0` up to `0 - n = -n`.
  simpa only [Embedding.BoundaryLE, embeddingUpIntLE_f, embeddingDownNat_f, zero_sub] using
    boundaryLE_embeddingUpIntLE_iff 0 n

end ComplexShape
