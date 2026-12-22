/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Embedding.ExtendHomology
import scripts.DocRoles

set_option doc.verso true

/-!
# Exactness of an extended complex in an arbitrary degree

Let {forward_lean}`(e : ComplexShape.Embedding c c')` be an embedding of complex shapes and $`K` a
complex of shape $`c`. Mathlib describes the exactness of the extended complex
{name}`HomologicalComplex.extend` of $`K` along $`e` separately in the degrees
{forward_lean}`ComplexShape.Embedding.f e j` of the image, where it is the exactness of $`K` in
degree $`j` ({name}`HomologicalComplex.extend_exactAt_iff`), and outside the image, where it always
holds ({name}`HomologicalComplex.extend_exactAt`). This file combines the two into one statement for
an arbitrary degree $`j'` ({forward}`HomologicalComplex.extend_exactAt_iff_forall`):
{name}`HomologicalComplex.extend` of $`K` along $`e` is exact in degree $`j'` if and only if $`K` is
exact in every degree $`j` with {forward_lean}`ComplexShape.Embedding.f e j = j'`, of which there is
at most one. This is the form in which bounds on the degrees of the homology of $`K` are read on its
extension, for instance on a chain complex read in cochain degrees $`N - \cdot` through
{forward_lean}`ComplexShape.embeddingUpIntLE N`, without splitting into the degrees above and below
$`N`.
-/

public section

open CategoryTheory Limits

namespace HomologicalComplex

variable {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'} {C : Type*} [Category* C]
  [HasZeroMorphisms C] [HasZeroObject C] (K : HomologicalComplex C c) [∀ j, K.HasHomology j]
  (e : c.Embedding c')

/-- *Exactness of an extended complex.* The extension of {lean}`K` along an embedding {lean}`e` is
exact in a degree {lean}`j'` if and only if {lean}`K` is exact in every degree $`j` with
{forward_lean}`ComplexShape.Embedding.f e j = j'`. -/
theorem extend_exactAt_iff_forall (j' : ι') :
    (K.extend e).ExactAt j' ↔ ∀ j, e.f j = j' → K.ExactAt j := by
  by_cases h : ∃ j, e.f j = j'
  · obtain ⟨j, hj⟩ := h
    rw [K.extend_exactAt_iff e hj]
    exact ⟨fun hK j₁ hj₁ ↦ e.injective_f (hj₁.trans hj.symm) ▸ hK, fun hK ↦ hK j hj⟩
  · exact iff_of_true (K.extend_exactAt e j' fun j hj ↦ h ⟨j, hj⟩)
      fun j hj ↦ (h ⟨j, hj⟩).elim

end HomologicalComplex
