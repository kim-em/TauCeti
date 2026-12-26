/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Grading
public import TauCeti.Algebra.Category.GradedModuleCat.Ideal

set_option doc.verso true

/-!
# Graded sequence projectives

The left ideal $`R_n e(i)` of a sequence idempotent inherits the algebra grading and is
projective in the graded module category.
-/

public section

noncomputable section

namespace TauCeti.KLR.QuiverHeckeAlgebra

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
variable {A : SymmetrizableDatum I} (P : Parameters A k) {n : ℕ} [Fact P.IsHomogeneous]

/-! ## Sequence projectives -/

section SequenceIdeal

open CategoryTheory

variable (n) in
/-- The left ideal $`R_n e(\mathbf{i})` of a colour sequence $`\mathbf{i}`, with the inherited
grading: the graded projective module $`P(\mathbf{i})`. -/
abbrev sequenceIdealModule (i : Fin n → I) : GradedModuleCat (gradedPiece P n) :=
  GradedModuleCat.ofIdeal (gradedPiece P n) (Ideal.span {e i})
    (Ideal.isHomogeneous_span_singleton _ ⟨0, e_mem_gradedPiece P i⟩)

/-- The sequence ideal $`R_n e(\mathbf{i})` is a projective object in the graded module category. -/
instance (i : Fin n → I) : Projective (sequenceIdealModule P n i) :=
  GradedModuleCat.projective_ofIdeal_span_singleton (isIdempotentElem_e P n i) _

end SequenceIdeal

end TauCeti.KLR.QuiverHeckeAlgebra
