/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Central.Basic
public import Mathlib.Algebra.Central.Matrix
import scripts.DocRoles

set_option doc.verso true

/-!
# Centrality descends from a matrix algebra to its coefficients

Mathlib proves that a matrix algebra over a central algebra is central
({name}`Algebra.IsCentral.matrix`). This file supplies the converse over a nonempty finite index
type: the centre of {forward_lean}`Matrix ι ι D` is the image of the centre of $`D` under the scalar
embedding {name}`Matrix.scalarAlgHom`, which is injective as soon as $`\iota` is nonempty, so the
centre of $`D` is $`\bot` whenever the centre of {forward_lean}`Matrix ι ι D` is.

* {forward}`Algebra.IsCentral.of_matrix`: if {forward_lean}`Matrix ι ι D` is central over $`K`, then
  so is $`D`;
* {forward}`Algebra.isCentral_matrix_iff` packages this with Mathlib's converse.

## Implementation notes

{forward}`Algebra.IsCentral.of_matrix` is deliberately _not_ an instance: its hypothesis mentions
{forward_lean}`Matrix ι ι D` while its conclusion mentions only $`D`, so instance search could not
run it backwards, and the index type $`\iota` is unconstrained by the goal.
-/

public section

namespace Algebra

variable (K D : Type*) [CommSemiring K] [Semiring D] [Algebra K D]
  (ι : Type*) [Fintype ι] [DecidableEq ι] [Nonempty ι]

namespace IsCentral

/-- If a matrix algebra {lean}`Matrix ι ι D` over a nonempty finite index type is central over
{lean}`K`, then its coefficient algebra {lean}`D` is central over {lean}`K`.

The centre of {lean}`Matrix ι ι D` is the image of the centre of {lean}`D` under the scalar
embedding {name}`Matrix.scalarAlgHom`, which is injective because {lean}`ι` is nonempty; so the
centre of {lean}`D` is $`\bot` as soon as the centre of the matrix algebra is. This is the converse
of {name}`Algebra.IsCentral.matrix`. -/
theorem of_matrix [Algebra.IsCentral K (Matrix ι ι D)] : Algebra.IsCentral K D := by
  have hinj : Function.Injective (Matrix.scalarAlgHom ι K : D →ₐ[K] Matrix ι ι D) := fun _ _ h ↦
    Matrix.scalar_inj.mp (by simpa only [Matrix.scalarAlgHom_apply] using h)
  have h : (Subalgebra.center K D).map (Matrix.scalarAlgHom ι K) =
      (⊥ : Subalgebra K D).map (Matrix.scalarAlgHom ι K) := by
    rw [Algebra.map_bot, ← Matrix.subalgebraCenter_eq_scalarAlgHom_map,
      Algebra.IsCentral.center_eq_bot]
  exact ⟨(Subalgebra.map_injective hinj h).le⟩

end IsCentral

/-- A matrix algebra over a nonempty finite index type is central exactly when its coefficient
algebra is. -/
@[simp]
theorem isCentral_matrix_iff :
    Algebra.IsCentral K (Matrix ι ι D) ↔ Algebra.IsCentral K D :=
  ⟨fun _ ↦ IsCentral.of_matrix K D ι, fun _ ↦ Algebra.IsCentral.matrix K D ι⟩

end Algebra
