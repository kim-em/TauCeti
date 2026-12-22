/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Embedding.HomEquiv
import scripts.DocRoles

set_option doc.verso true

/-!
# Lifting morphisms along embeddings with no lower boundary

Let {forward_lean}`(e : ComplexShape.Embedding c c')` be an embedding of complex shapes, $`K` a
complex of shape $`c'` and $`L` a complex of shape $`c`. A morphism $`\varphi` from
{name}`HomologicalComplex.restriction` $`K` $`e` to $`L` extends to a morphism from $`K` to
{name}`HomologicalComplex.extend` $`L` $`e` ({name}`ComplexShape.Embedding.liftExtend`) when it
satisfies {name (full := ComplexShape.Embedding.HasLift)}`HasLift` for $`e` and $`\varphi`, a
condition only on the degrees at the lower boundary of $`e`. If $`e` satisfies
{name}`ComplexShape.Embedding.IsTruncLE`, for instance for the embeddings
{name}`ComplexShape.embeddingUpIntLE` $`p`, $`n \mapsto p - n`, there are no such degrees, so every
morphism lifts.

## Main results

* {forward}`ComplexShape.Embedding.hasLift_of_isTruncLE`: along an embedding satisfying
  {forward_lean (ns := ComplexShape.Embedding)}`IsTruncLE`, every morphism from
  {name}`HomologicalComplex.restriction` $`K` $`e` to $`L` satisfies
  {forward}`ComplexShape.Embedding.HasLift` for $`e`.
-/

public section

open CategoryTheory Limits

namespace ComplexShape.Embedding

variable {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'} (e : Embedding c c')
  {C : Type*} [Category* C] [HasZeroMorphisms C]
  {K : HomologicalComplex C c'} {L : HomologicalComplex C c}

/-- Along an embedding satisfying {name}`IsTruncLE`, every morphism {lean}`K.restriction e ⟶ L`
lifts to a morphism from $`K` to {name}`HomologicalComplex.extend` $`L` $`e`: the embedding has no
lower boundary, where the condition {forward}`ComplexShape.Embedding.HasLift` for $`e` would be
checked. -/
lemma hasLift_of_isTruncLE [e.IsTruncLE] (φ : K.restriction e ⟶ L) : e.HasLift φ :=
  fun _ hj ↦ hj.false_of_isTruncLE.elim

end ComplexShape.Embedding
