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
# The embedding of {lean}`ComplexShape.down ℕ` in {lean}`ComplexShape.down ℤ`

The inclusion $`n \mapsto (n : \mathbb{Z})` is an embedding of the complex shape
{lean}`ComplexShape.down ℕ` in {lean}`ComplexShape.down ℤ`. Extending a chain complex indexed by
$`\mathbb{N}` along it gives the chain complex indexed by $`\mathbb{Z}` which agrees with it in
nonnegative degrees and is zero in negative degrees. Mathlib's {name}`ComplexShape.embeddingDownNat`
instead sends $`n` to $`-n` in the cohomological shape {lean}`ComplexShape.up ℤ`.

## Main definitions

* {forward}`ComplexShape.embeddingDownNatDownInt`: the embedding $`n \mapsto (n : \mathbb{Z})` of
  {lean}`ComplexShape.down ℕ` in {lean}`ComplexShape.down ℤ`.

## Main results

* {forward}`ComplexShape.embeddingDownNatDownInt_r_eq_none_of_neg`: no natural number maps to a
  negative integer.
* {forward}`HomologicalComplex.isZero_extend_embeddingDownNatDownInt_X`: in negative degrees, the
  extension of a chain complex indexed by $`\mathbb{N}` is zero.
-/

public section

namespace ComplexShape

/-- The embedding $`n \mapsto (n : \mathbb{Z})` of the complex shape {lean}`ComplexShape.down ℕ` in
{lean}`ComplexShape.down ℤ`. Its body is exposed so that the extension of a chain complex along it
has the term of degree $`n` in degree $`(n : \mathbb{Z})` definitionally. -/
@[expose, simps]
def embeddingDownNatDownInt : (down ℕ).Embedding (down ℤ) where
  f n := n
  injective_f _ _ h := by simpa using h
  rel {i j} h := by simp only [down_Rel] at h ⊢; omega

instance : embeddingDownNatDownInt.IsRelIff where
  rel' {i j} h := by simp only [down_Rel, embeddingDownNatDownInt_f] at h ⊢; omega

instance : embeddingDownNatDownInt.IsTruncLE where
  mem_prev {_ j} h := ⟨j + 1, by simp only [down_Rel, embeddingDownNatDownInt_f] at h ⊢; omega⟩

/-- No natural number is sent to a negative integer. -/
lemma embeddingDownNatDownInt_r_eq_none_of_neg {i : ℤ} (hi : i < 0) :
    embeddingDownNatDownInt.r i = none :=
  embeddingDownNatDownInt.r_eq_none i fun a ha ↦ by simp at ha; omega

end ComplexShape

namespace HomologicalComplex

open CategoryTheory Limits

/-- In negative degrees, the extension of a chain complex indexed by $`\mathbb{N}` to $`\mathbb{Z}`
is zero. -/
lemma isZero_extend_embeddingDownNatDownInt_X {C : Type*} [Category* C] [HasZeroMorphisms C]
    [HasZeroObject C] (K : ChainComplex C ℕ) {n : ℤ} (hn : n < 0) :
    IsZero ((K.extend ComplexShape.embeddingDownNatDownInt).X n) :=
  K.isZero_extend_X _ n fun q ↦ by
    simp only [ComplexShape.embeddingDownNatDownInt_f]
    omega

end HomologicalComplex
