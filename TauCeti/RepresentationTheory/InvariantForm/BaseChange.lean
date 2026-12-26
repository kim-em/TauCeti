/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.BilinearForm.Isometry
public import TauCeti.RepresentationTheory.BaseChange
public import TauCeti.RepresentationTheory.InvariantForm
import scripts.DocRoles

set_option doc.verso true

/-!
# Base change of an invariant bilinear form

Extending the scalars of a representation along an algebra $`R \to A` extends the scalars of its
invariant forms: the base change {name}`LinearMap.BilinForm.baseChange` of an invariant form is
invariant for the base-changed representation {name}`Representation.baseChange`. Invariance is
elementwise the statement that each $`\rho g` is an isometry of the form, so this is
{name}`TauCeti.BilinForm.IsIsometry.baseChange` applied one group element at a time.

## Main results

* {forward}`TauCeti.Representation.IsInvariantForm.baseChange`: the base change of an invariant form
  is invariant.
-/

public section

open LinearMap (BilinForm)

open scoped TensorProduct

namespace TauCeti

namespace Representation

variable {R A G W : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A] [Monoid G]
  [AddCommMonoid W] [Module R W]

/-- *The base change of an invariant form is invariant* for the base-changed representation:
each base-changed action {lean}`(σ g).baseChange A` is an isometry of the base-changed form, by
{name}`TauCeti.BilinForm.IsIsometry.baseChange`. -/
theorem IsInvariantForm.baseChange {σ : Representation R G W} {B : BilinForm R W}
    (hB : IsInvariantForm σ B) :
    IsInvariantForm (Representation.baseChange A σ) (B.baseChange A) := by
  rw [isInvariantForm_iff_isIsometry]
  intro g
  simpa only [Representation.baseChange_apply] using (hB.isIsometry g).baseChange A

end Representation

end TauCeti
