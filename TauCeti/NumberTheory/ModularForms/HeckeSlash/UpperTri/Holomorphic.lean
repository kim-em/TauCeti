/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.HeckeSlash.UpperTri.Sum
import scripts.DocRoles

set_option doc.verso true

/-!
# The upper-triangular Hecke slash sum preserves holomorphy

{forward_lean (ns := HeckeRing.GL2)}`heckeSlashUpperTri` is a finite sum of slashes by the
upper-triangular representatives {forward_lean (ns := HeckeRing.GL2)}`upperTriRep p b` for
{forward_lean (ns := HeckeRing.GL2)}`(b : Fin p)`. Because each representative is a rational matrix
of positive determinant, each summand is holomorphic whenever the underlying function is, and hence
so is the entire sum.

This is one of the analytic requirements for descending the upper-triangular Hecke sum to modular
forms; the cusp conditions live in
{module -checked}`TauCeti.NumberTheory.ModularForms.HeckeSlash.UpperTri.Infty` and
{module -checked}`TauCeti.NumberTheory.ModularForms.HeckeSlash.UpperTri.Cusps`, and periodicity
under $`\tau \mapsto \tau + 1` lives in
{module -checked}`TauCeti.NumberTheory.ModularForms.HeckeSlash.UpperTri.Periodic`.

## Main results

* {forward}`HeckeRing.GL2.mdifferentiable_heckeSlashUpperTri`:
  {forward_lean (ns := HeckeRing.GL2)}`heckeSlashUpperTri k p f` is holomorphic when $`f` is.

## Provenance

The shape corresponds to the holomorphy step of the source's upper-triangular Hecke operator in the
AINTLIB LeanModularForms project (Chris Birkbeck, Apache-2.0),
LeanModularForms/HeckeRIngs/GL2/AdjointTheory.lean at commit
2baa76f742bdb4fb8ee323fabba41203bd390e08. Stated here for
{forward_lean (ns := HeckeRing.GL2)}`upperTriRep`, this repository's general-$`n` family at
$`n = 2`.

## References

* {cite "shimura1971"}[G. Shimura, _Introduction to the arithmetic theory of automorphic
  functions_], §3.4.
-/

public section

open Matrix UpperHalfPlane HeckeRing.GLn

open scoped MatrixGroups ModularForm Manifold

namespace HeckeRing.GL2

variable (k : ℤ) (p : ℕ)

/-- *The upper-triangular slash sum of a holomorphic function is holomorphic.* -/
lemma mdifferentiable_heckeSlashUpperTri {f : ℍ → ℂ} (hf : MDiff f) :
    MDiff (heckeSlashUpperTri k p f) := by
  rw [heckeSlashUpperTri_def]
  exact MDifferentiable.sum fun _ _ ↦ by
    rw [ModularForm.rat_slash]
    exact hf.slash k _

end HeckeRing.GL2

end
