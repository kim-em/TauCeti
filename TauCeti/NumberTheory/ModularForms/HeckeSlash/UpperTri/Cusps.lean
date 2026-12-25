/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Cusps.Rat.Slash
public import TauCeti.NumberTheory.ModularForms.HeckeSlash.UpperTri.Sum
import scripts.DocRoles

set_option doc.verso true

/-!
# The upper-triangular Hecke slash sum vanishes, and is bounded, at the cusps

{forward_lean (ns := HeckeRing.GL2)}`heckeSlashUpperTri` is a finite sum of slashes by rational
matrices {forward_lean (ns := HeckeRing.GL2)}`upperTriRep p b` of positive determinant. A slash is
zero at a cusp $`c` exactly when the original function is zero at $`g \cdot c`
({name}`OnePoint.IsZeroAt.smul_iff`), and for an arithmetic subgroup $`\Gamma` the rational
transform $`g \cdot c` is again a cusp of $`\Gamma` ({name}`IsCusp.smul_map_ratCast`). Consequently,
a function vanishing at every cusp of $`\Gamma` has an upper-triangular slash sum vanishing at every
cusp of $`\Gamma`. The same transport holds for boundedness at every cusp.

This supplies the cusp-vanishing and cusp-boundedness properties of the upper-triangular part of
the Hecke operator at general level.

## Main results

* {forward}`HeckeRing.GL2.isZeroAt_heckeSlashUpperTri`:
  {forward_lean (ns := HeckeRing.GL2)}`heckeSlashUpperTri k p f` vanishes at every cusp when $`f`
  does.
* {forward}`HeckeRing.GL2.isBoundedAt_heckeSlashUpperTri`:
  {forward_lean (ns := HeckeRing.GL2)}`heckeSlashUpperTri k p f` is bounded at every cusp when $`f`
  is.

## Provenance

The shape corresponds to the source's lemma on the vanishing of the upper-triangular Hecke operator
at cusps in the AINTLIB LeanModularForms project (Chris Birkbeck, Apache-2.0), the source file on
adjoint theory for Hecke rings of GL2 at commit 2baa76f742bdb4fb8ee323fabba41203bd390e08. Restated
for this repository's {forward_lean (ns := HeckeRing.GL2)}`upperTriRep` and general arithmetic
subgroups $`\Gamma` via {name}`OnePoint.IsZeroAt.sum` and {name}`IsCusp.smul_map_ratCast`.

## References

* {cite "shimura1971"}[G. Shimura, _Introduction to the arithmetic theory of automorphic
  functions_], §3.4.
-/

public section

namespace HeckeRing.GL2

open UpperHalfPlane HeckeRing.GLn

open scoped MatrixGroups ModularForm

variable (k : ℤ) (p : ℕ)

/-- *The upper-triangular slash sum vanishes at every cusp* when the function does. -/
lemma isZeroAt_heckeSlashUpperTri {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic] {f : ℍ → ℂ}
    (hf : ∀ c : OnePoint ℝ, IsCusp c Γ → c.IsZeroAt f k) {c : OnePoint ℝ} (hc : IsCusp c Γ) :
    c.IsZeroAt (heckeSlashUpperTri k p f) k := by
  rw [heckeSlashUpperTri_def]
  exact OnePoint.isZeroAt_sum_rat_slash k _ _ hf hc

/-- *The upper-triangular slash sum is bounded at every cusp* when the function is. -/
lemma isBoundedAt_heckeSlashUpperTri {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic] {f : ℍ → ℂ}
    (hf : ∀ c : OnePoint ℝ, IsCusp c Γ → c.IsBoundedAt f k) {c : OnePoint ℝ} (hc : IsCusp c Γ) :
    c.IsBoundedAt (heckeSlashUpperTri k p f) k := by
  rw [heckeSlashUpperTri_def]
  exact OnePoint.isBoundedAt_sum_rat_slash k _ _ hf hc

end HeckeRing.GL2

end
