/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Classical
public import Mathlib.Algebra.Lie.TraceForm

import TauCeti.Algebra.Lie.GeneralLinear.Finrank
import TauCeti.Algebra.Lie.GeneralLinear.Killing
import TauCeti.LinearAlgebra.Trace.Exact
import scripts.DocRoles

set_option doc.verso true

/-!
# The Killing form of the special linear Lie algebra

The Killing form of $`\operatorname{sl}(n, R)` is

$`\kappa(X, Y) = 2 n \operatorname{trace}(X Y)`,

where $`n` is the cardinality of the index type, over every commutative ring $`R`.

When $`n` is empty, $`\operatorname{sl}(n, R)` is trivial and both sides vanish. When $`n` is
nonempty,
$`0 \to \operatorname{sl}(n, R) \to \operatorname{gl}(n, R) \xrightarrow{\operatorname{trace}} R \to 0`
is a short exact sequence of finite free $`R`-modules whose outer maps commute with
$`ad X \circ ad Y` on $`\operatorname{sl}(n, R)`, $`ad X \circ ad Y` on $`\operatorname{gl}(n, R)`,
and $`0` on $`R` (since commutators are trace-free). Additivity of the trace along this short exact
sequence ({name}`LinearMap.trace_eq_add_of_exact`) reduces
$`\operatorname{killingForm}(R, \operatorname{sl}(n, R))` to {name}`Matrix.killingForm_apply`, where
the trace-squared term vanishes on trace-free matrices.

## Main results

* {forward}`LieAlgebra.SpecialLinear.killingForm_apply`:
  $`\kappa(X, Y) = 2 n \operatorname{trace}(X Y)` on $`\operatorname{sl}(n, R)`.

## References

* J. E. Humphreys, _Introduction to Lie Algebras and Representation Theory_, §§1.2 and 5.
* A. W. Knapp, _Lie Groups Beyond an Introduction_, second edition, Progress in Mathematics
  140, Birkhäuser, 2002, Chapter I (the Killing forms of the classical Lie algebras).
-/

public section

namespace LieAlgebra.SpecialLinear

open Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

/-- *The Killing form of {lean}`sl n R`*: $`\kappa(X, Y) = 2 n \operatorname{trace}(X Y)`, over any
commutative ring {lean}`R`. -/
theorem killingForm_apply (X Y : sl n R) :
    killingForm R (sl n R) X Y =
      2 * Fintype.card n * ((X : Matrix n n R) * (Y : Matrix n n R)).trace := by
  rcases isEmpty_or_nonempty n with hn | ⟨⟨i₀⟩⟩
  · have := hn
    have hX : X = 0 := Subtype.ext (Subsingleton.elim _ _)
    simp [hX]
  · let i : sl n R →ₗ[R] Matrix n n R := (sl n R).incl.toLinearMap
    let π : Matrix n n R →ₗ[R] R := Matrix.traceLinearMap n R R
    have htrace_exact : Function.Exact i π := fun M ↦
      ⟨fun hM ↦ ⟨⟨M, mem_sl_iff.mpr hM⟩, rfl⟩,
       fun ⟨X, hX⟩ ↦ hX ▸ mem_sl_iff.mp X.property⟩
    have htrace_add := LinearMap.trace_eq_add_of_exact
      (i := i) (π := π)
      Subtype.val_injective
      (fun r ↦ ⟨Matrix.single i₀ i₀ r, by simp [π]⟩)
      htrace_exact
      (f := ad R (Matrix n n R) X ∘ₗ ad R (Matrix n n R) Y)
      (fN := ad R (sl n R) X ∘ₗ ad R (sl n R) Y)
      (fQ := 0)
      (LinearMap.ext fun Z ↦ by
        have hY : ad R (Matrix n n R) ↑Y (i Z) = i (ad R (sl n R) Y Z) :=
          LinearMap.congr_fun ((sl n R).ad_comp_incl_eq Y) Z
        have hX : ad R (Matrix n n R) ↑X (i (ad R (sl n R) Y Z)) =
            i (ad R (sl n R) X (ad R (sl n R) Y Z)) :=
          LinearMap.congr_fun ((sl n R).ad_comp_incl_eq X) (ad R (sl n R) Y Z)
        dsimp only [LinearMap.comp_apply]
        rw [hY, hX])
      (by
        ext M
        simp [π, LieAlgebra.matrix_trace_commutator_zero])
    have hK : killingForm R (Matrix n n R) X Y = killingForm R (sl n R) X Y := by
      simpa only [killingForm_apply_apply, map_zero, add_zero] using htrace_add
    rw [← hK, Matrix.killingForm_apply, mem_sl_iff.mp X.property,
      mem_sl_iff.mp Y.property]
    ring

end LieAlgebra.SpecialLinear
