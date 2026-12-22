/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dual.Defs
public import TauCeti.Algebra.Homology.ModuleCat.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The dual of a homological complex of modules

A homological complex $`K` of $`R`-modules of shape $`c` has a dual complex
$`K^\vee` ({forward}`HomologicalComplex.dual`) of the opposite shape
{name}`ComplexShape.symm` of $`c`, with the same indices: in degree $`i` it has the linear forms
on $`K_i`, and its differential $`(K^\vee)_i \to (K^\vee)_j` is the transpose
$`f \mapsto f \circ d` of the differential $`K_j \to K_i`, with no sign
({forward}`HomologicalComplex.dual_d_apply`).

Since, on any index type $`\alpha`, the opposite ({name}`ComplexShape.symm`) of
{name}`ComplexShape.up` is definitionally {name}`ComplexShape.down`, the dual of a cochain complex
is a chain complex with the same indices, and conversely. The index type is arbitrary, so cyclically
graded complexes, such as {lean}`ZMod 8`-graded ones, are included. The $`\mathbb{Z}`-indexed dual
{name (scope := "TauCeti.Algebra.Homology.LinearHomComplex.ChainDual")}`ChainComplex.linearDual` of
a chain complex is a different construction: it reverses the degrees and carries the signs
$`d f = (-1)^{p + 1} f \circ d`, which need the integer grading.

The terms of $`K^\vee` are the dual modules themselves, so that their elements are linear forms.
-/

public section

namespace HomologicalComplex

variable {R : Type*} [CommRing R] {ι : Type*} {c : ComplexShape ι}

/-- The *dual* $`K^\vee` of a homological complex {lean}`K` of {lean}`R`-modules of shape {lean}`c`:
the complex of shape {lean}`c.symm` with the linear forms on $`K_i` in degree $`i`, and with
differential $`(K^\vee)_i \to (K^\vee)_j` the transpose of $`d : K_j \to K_i`. It is an abbreviation
whose terms are the dual modules themselves, so its elements are linear forms. -/
abbrev dual (K : HomologicalComplex (ModuleCat R) c) : HomologicalComplex (ModuleCat R) c.symm where
  X i := ModuleCat.of R (Module.Dual R (K.X i))
  d i j := ModuleCat.ofHom (K.d j i).hom.dualMap
  shape i j h := by
    rw [K.shape j i h]
    ext f x
    simp
  d_comp_d' i j k _ _ := by
    ext f x
    simp [LinearMap.dualMap_apply, HomologicalComplex.d_comp_d_apply]

/-- The differential of the dual complex is the transpose of the differential:
$`(d f)(x) = f(d(x))`. Not {attr}`@[simp]`: {tactic}`simp` already proves it, since the abbreviation
unfolds. -/
theorem dual_d_apply (K : HomologicalComplex (ModuleCat R) c) (i j : ι)
    (f : K.dual.X i) (x : K.X j) :
    (K.dual.d i j).hom f x = f ((K.d j i).hom x) :=
  (rfl)

end HomologicalComplex
