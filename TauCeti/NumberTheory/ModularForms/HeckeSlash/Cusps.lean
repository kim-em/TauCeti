/-
Copyright (c) 2026 Chris Birkbeck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
module

public import TauCeti.NumberTheory.ModularForms.Cusps.Rat.Slash
public import TauCeti.NumberTheory.ModularForms.HeckeSlash.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The Hecke slash sum vanishes, and is bounded, at the cusps

{forward_lean (ns := HeckeRing.GL2)}`heckeSlashSum` is a finite sum of slashes, so its behaviour at
a cusp follows from that of its summands. A slash is zero at $`c` exactly when the original function
is zero at $`g \cdot c` ({name}`OnePoint.IsZeroAt.smul_iff`), and $`g \cdot c` is again a cusp
because the representatives are rational ({name}`IsCusp.smul_map_ratCast`). So a function vanishing
at every cusp has a slash sum vanishing at every cusp, whatever representatives were chosen.

This is the step the statement "$`T_n` preserves $`S_k`" rests on.

Both are stated for an arbitrary arithmetic $`\Gamma`, which is the hypothesis a
{forward_lean}`CuspForm Γ k` supplies through
{name (full := CuspForm.zero_at_cusps')}`zero_at_cusps'`. {name}`IsCusp.smul_map_ratCast` reduces to
$`\mathcal{SL}` internally via {name}`Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z`, so no
comparison is left for the caller.

## Main results

* {forward}`HeckeRing.GL2.isZeroAt_heckeSlashSum`: the slash sum of a function vanishing at every
  cusp vanishes at every cusp.
* {forward}`HeckeRing.GL2.isBoundedAt_heckeSlashSum`: the same for boundedness.

## Provenance

The shape is AINTLIB's lemma that the upper-triangular Hecke operator $`T_p` preserves vanishing at
the cusps
([LeanModularForms/HeckeRIngs/GL2/AdjointTheory.lean lines 62-70][AINTLIB-AdjointTheory-62],
commit [2baa76f742bdb4fb8ee323fabba41203bd390e08][AINTLIB-2baa76f], Apache-2.0, Chris
Birkbeck), which runs that argument by hand with {name}`Finset.sum_induction` over its own
representatives, once per call site. Here it is factored: the general statement for an arbitrary
finite family of rational matrices lives in
{module}`TauCeti.NumberTheory.ModularForms.Cusps.Rat.Slash`, and this module only specialises it to
{forward_lean (ns := HeckeRing.GL2)}`heckeSlashSum`.

[AINTLIB-2baa76f]: https://github.com/CBirkbeck/AINTLIB/tree/2baa76f742bdb4fb8ee323fabba41203bd390e08
[AINTLIB-AdjointTheory-62]: https://github.com/CBirkbeck/AINTLIB/blob/2baa76f742bdb4fb8ee323fabba41203bd390e08/projects/LeanModularForms/LeanModularForms/HeckeRIngs/GL2/AdjointTheory.lean#L62-L70
-/

public section

namespace HeckeRing.GL2

open Matrix UpperHalfPlane DoubleCoset HeckeRing.GLn

open scoped MatrixGroups ModularForm

variable (k : ℤ) {Δ : Submonoid (GL (Fin 2) ℚ)} {Γ₁ Γ₂ : Subgroup (GL (Fin 2) ℚ)}
  (D : HeckeCoset Δ Γ₁ Γ₂) [Finite (DecompQuotient Γ₂ Γ₁ (D.out : GL (Fin 2) ℚ)⁻¹)]

/-- *The slash sum vanishes at every cusp* when the function does. -/
lemma isZeroAt_heckeSlashSum {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic] {f : ℍ → ℂ}
    (hf : ∀ c : OnePoint ℝ, IsCusp c Γ → c.IsZeroAt f k) {c : OnePoint ℝ} (hc : IsCusp c Γ) :
    c.IsZeroAt (heckeSlashSum k D f) k := by
  rw [heckeSlashSum_def]
  exact OnePoint.isZeroAt_sum_rat_slash k _ _ hf hc

/-- *The slash sum is bounded at every cusp* when the function is. -/
lemma isBoundedAt_heckeSlashSum {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic] {f : ℍ → ℂ}
    (hf : ∀ c : OnePoint ℝ, IsCusp c Γ → c.IsBoundedAt f k) {c : OnePoint ℝ}
    (hc : IsCusp c Γ) : c.IsBoundedAt (heckeSlashSum k D f) k := by
  rw [heckeSlashSum_def]
  exact OnePoint.isBoundedAt_sum_rat_slash k _ _ hf hc

end HeckeRing.GL2

end
