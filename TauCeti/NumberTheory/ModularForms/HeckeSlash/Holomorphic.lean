/-
Copyright (c) 2026 Chris Birkbeck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
module

public import TauCeti.NumberTheory.ModularForms.HeckeSlash.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The slash sum preserves holomorphy

{forward_lean (ns := HeckeRing.GL2)}`heckeSlashSum` is a finite sum of slashes, so it is holomorphic
whenever its argument is. This is one of the two conditions separating {name}`SlashInvariantForm`
from {name}`ModularForm`; the other, boundedness at the cusps, is not addressed here.

Holomorphy is one of the two conditions a {name}`ModularForm` carries over a
{name}`SlashInvariantForm`. A consumer building the descent needs this together with boundedness at
the cusps; only the former is available here, and nothing in this file assumes $`f` is
slash-invariant, so it applies to any holomorphic $`f : \mathbb{H} \to \mathbb{C}`.

## Main results

* {forward}`HeckeRing.GL2.mdifferentiable_heckeSlashSum`: $`\operatorname{heckeSlashSum}(k, D, f)`
  is holomorphic when $`f` is.

## References

* {cite "shimura1971"}[G. Shimura, _Introduction to the arithmetic theory of automorphic
  functions_], §3.4.
-/

public section

open Matrix UpperHalfPlane DoubleCoset HeckeRing.GLn

open scoped MatrixGroups ModularForm Manifold

namespace HeckeRing.GL2

variable (k : ℤ) {Δ : Submonoid (GL (Fin 2) ℚ)} {Γ₁ Γ₂ : Subgroup (GL (Fin 2) ℚ)}
  (D : HeckeCoset Δ Γ₁ Γ₂) [Finite (DecompQuotient Γ₂ Γ₁ (D.out : GL (Fin 2) ℚ)⁻¹)]

/-- *The slash sum of a holomorphic function is holomorphic.* Together with slash-invariance
({name (scope := "TauCeti.NumberTheory.ModularForms.HeckeSlash.Invariance")}`HeckeRing.GL2.heckeSlashSum_slash_invariant`)
this supplies one of the two extra conditions a {name}`ModularForm` carries over a
{name}`SlashInvariantForm`; boundedness at the cusps is separate and is not proved here. -/
lemma mdifferentiable_heckeSlashSum {f : ℍ → ℂ} (hf : MDiff f) : MDiff (heckeSlashSum k D f) := by
  -- `heckeSlashSum` is not `@[expose]`, so `heckeSlashSum_def` is what makes the sum visible;
  -- `MDifferentiable.sum` then reduces to one summand. That summand slashes by a *rational*
  -- matrix, and `rat_slash` restates it at the real image, which is the form mathlib's
  -- `MDifferentiable.slash` applies to.
  rw [heckeSlashSum_def]
  refine MDifferentiable.sum fun i _ ↦ ?_
  rw [ModularForm.rat_slash]
  exact hf.slash k _

end HeckeRing.GL2
