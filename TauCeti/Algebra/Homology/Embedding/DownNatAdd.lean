/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Embedding.Extend
import scripts.DocRoles

set_option doc.verso true

/-!
# The embedding $`n \mapsto n + k` of {lean}`ComplexShape.down ℕ`

Extending a chain complex indexed by $`\mathbb{N}` along the embedding $`n \mapsto n + k` of
{lean}`ComplexShape.down ℕ` into itself places it $`k` degrees higher, with zero objects in the
degrees below $`k`. This is Mathlib's {forward_lean}`ComplexShape.embeddingDown'Add 1 k`, restated
for the shape {lean}`ComplexShape.down ℕ` (definitionally {lean}`ComplexShape.down' 1`) so that it
applies to $`\operatorname{ChainComplex}(C, \mathbb{N})` and its instances are found there.

## Main definitions

* {forward}`ComplexShape.embeddingDownNatAdd`: the embedding $`n \mapsto n + k` of
  {lean}`ComplexShape.down ℕ`.

## Main results

* {forward}`HomologicalComplex.isZero_extend_embeddingDownNatAdd_X`: below $`k`, the extension is
  zero.
-/

public section

namespace ComplexShape

/-- The embedding $`n \mapsto n + k` of {lean}`ComplexShape.down ℕ` into itself: Mathlib's
{lean}`ComplexShape.embeddingDown'Add 1 k`, since {lean}`ComplexShape.down ℕ` unfolds to
{lean}`down' 1`. -/
def embeddingDownNatAdd (k : ℕ) :
    (ComplexShape.down ℕ).Embedding (ComplexShape.down ℕ) :=
  embeddingDown'Add (1 : ℕ) k

@[simp] lemma embeddingDownNatAdd_f (k n : ℕ) : (embeddingDownNatAdd k).f n = n + k := (rfl)

instance (k : ℕ) : (embeddingDownNatAdd k).IsRelIff :=
  inferInstanceAs (embeddingDown'Add (1 : ℕ) k).IsRelIff

instance (k : ℕ) : (embeddingDownNatAdd k).IsTruncLE :=
  inferInstanceAs (embeddingDown'Add (1 : ℕ) k).IsTruncLE

end ComplexShape

namespace HomologicalComplex

open CategoryTheory Limits

/-- Below {lean}`k`, a chain complex placed {lean}`k` degrees higher is zero. -/
lemma isZero_extend_embeddingDownNatAdd_X {C : Type*} [Category* C] [HasZeroMorphisms C]
    [HasZeroObject C] (K : ChainComplex C ℕ) {k m : ℕ} (hm : m < k) :
    IsZero ((K.extend (ComplexShape.embeddingDownNatAdd k)).X m) :=
  K.isZero_extend_X _ m fun q ↦ by
    simp only [ComplexShape.embeddingDownNatAdd_f]
    omega

end HomologicalComplex
