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
# Chain complexes concentrated in degrees $`0, \ldots, n`

{forward_lean}`ComplexShape.downFin n` is the complex shape on {forward_lean}`Fin (n + 1)` whose
differentials go from $`j + 1` to $`j`, and {forward_lean}`ComplexShape.embeddingDownFin n` embeds
it in {lean}`ComplexShape.down ℕ` by {name}`Fin.val`. The image $`\{0, \ldots, n\}` is stable under
the differential, so the embedding satisfies {name}`ComplexShape.Embedding.IsTruncGE`, and its only
lower boundary degree is $`n` ({forward}`ComplexShape.boundaryGE_embeddingDownFin_iff`).
Consequently, Mathlib's canonical truncation
{name (scope := "Mathlib.Algebra.Homology.Embedding.TruncGE")}`HomologicalComplex.truncGE` along
{forward}`ComplexShape.embeddingDownFin` $`n` of a chain complex $`K` indexed by $`\mathbb{N}`
keeps the object {name}`HomologicalComplex.X` of $`K` in degree $`i` for $`i < n`, replaces the
object {name}`HomologicalComplex.X` of $`K` in degree $`n` by the opcycles
{name (scope := "Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex")}`HomologicalComplex.opcycles`
of $`K` in degree $`n`, vanishes in degrees $`> n`, and the projection
{name (scope := "Mathlib.Algebra.Homology.Embedding.TruncGE")}`HomologicalComplex.πTruncGE`
from $`K` to this truncation is a quasi-isomorphism in degrees $`\le n`.
Truncating a resolution in this way produces a resolution of length at most $`n`.
-/

public section

namespace ComplexShape

/-- The complex shape on {lean}`Fin (n + 1)` of chain complexes concentrated in degrees
$`0, \ldots, n`: the differentials go from $`j + 1` to $`j`. -/
@[expose, simps]
def downFin (n : ℕ) : ComplexShape (Fin (n + 1)) where
  Rel i j := (j : ℕ) + 1 = i
  next_eq hij hij' := Fin.ext (by omega)
  prev_eq hij hij' := Fin.ext (by omega)

/-- The embedding of the degrees $`0, \ldots, n` in the chain complex shape
{lean}`ComplexShape.down ℕ`. -/
@[expose, simps!]
def embeddingDownFin (n : ℕ) : (downFin n).Embedding (down ℕ) :=
  Embedding.mk' _ _ Fin.val (fun _ _ ↦ Fin.ext) fun _ _ ↦ by simp

instance (n : ℕ) : (embeddingDownFin n).IsRelIff := .mk' ..

instance (n : ℕ) : (embeddingDownFin n).IsTruncGE where
  mem_next {j k} h := ⟨⟨k, by simp at h; omega⟩, rfl⟩

/-- The only lower boundary degree of the embedding of $`0, \ldots, n` in
{lean}`ComplexShape.down ℕ` is the top degree {lean}`n`. -/
lemma boundaryGE_embeddingDownFin_iff (n : ℕ) (j : Fin (n + 1)) :
    (embeddingDownFin n).BoundaryGE j ↔ j = Fin.last n := by
  constructor
  · intro h
    by_contra hj
    have := Fin.val_lt_last hj
    exact h.2 ⟨(j : ℕ) + 1, by omega⟩ (by simp)
  · rintro rfl
    refine Embedding.boundaryGE _ (i' := n + 1) (by simp) fun i hi ↦ ?_
    have := i.isLt
    simp only [embeddingDownFin_f] at hi
    omega

end ComplexShape
