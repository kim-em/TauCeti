/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Module
public import TauCeti.Algebra.Module.Filtration.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The weight operator on the associated graded module of a filtration

Let {forward_lean (ns := TauCeti)}`(F : ℤ → Submodule R M)` be an increasing filtration and
$`gr = \bigoplus a, gr_a` its associated graded module, the direct sum of the graded pieces
{forward_lean (ns := TauCeti)}`TauCeti.GradedPiece F a`. Relative to a centre
$`c : \mathbb{Z}`, the _weight operator_ acts on $`gr_a` as multiplication by the weight $`a - c`.
For the monodromy filtration of a nilpotent endomorphism it is the operator $`H` of the
$`\mathfrak{sl}_2`-action on the associated graded, in
{module -checked}`TauCeti.LinearAlgebra.End.MonodromyFiltration.Sl2`.

## Main definitions

* {forward_lean (ns := TauCeti)}`TauCeti.associatedGradedWeight F c`: the weight operator, acting
  on $`gr_a` by $`a - c`.

## Main results

* {forward}`TauCeti.associatedGradedWeight_apply` and {forward}`TauCeti.associatedGradedWeight_lof`:
  its components and its values on the summands.
-/

public section

open DirectSum

namespace TauCeti

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- The weight operator on the associated graded module $`\bigoplus a, gr_a` of a filtration
{lean}`F`, relative to a centre {lean}`c`: it acts on $`gr_a` as multiplication by the weight
$`a - c`. -/
noncomputable def associatedGradedWeight (F : ℤ → Submodule R M) (c : ℤ) :
    Module.End R (⨁ a, GradedPiece F a) :=
  lmap fun a => (a - c) • LinearMap.id

variable {F : ℤ → Submodule R M} {c : ℤ}

/-- The weight operator multiplies the component in degree {lean}`a` by $`a - c`. -/
@[simp]
theorem associatedGradedWeight_apply (g : ⨁ a, GradedPiece F a) (a : ℤ) :
    associatedGradedWeight F c g a = (a - c) • g a := by
  rw [associatedGradedWeight, lmap_apply, LinearMap.smul_apply, LinearMap.id_apply]

/-- The weight operator acts on the summand $`gr_a` as multiplication by $`a - c`. -/
@[simp]
theorem associatedGradedWeight_lof (a : ℤ) (z : GradedPiece F a) :
    associatedGradedWeight F c (lof R ℤ (fun b => GradedPiece F b) a z) =
      lof R ℤ (fun b => GradedPiece F b) a ((a - c) • z) := by
  rw [associatedGradedWeight, lmap_lof, LinearMap.smul_apply, LinearMap.id_apply]

end TauCeti
