/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# $`L^{\infty}` representatives of essentially bounded classes

An $`L^p` class whose values are bounded almost everywhere by $`M \ge 0` is almost everywhere equal
to an element of $`L^{\infty}` of norm at most $`M` ({forward}`TauCeti.exists_ae_eq_norm_le`). This
is how bounds obtained pointwise, for instance from a Sobolev embedding, are fed to estimates stated
for $`L^{\infty}` factors.
-/

public section

namespace TauCeti

open MeasureTheory
open scoped ENNReal

/-- An $`L^p` function bounded almost everywhere by $`M \ge 0` is almost everywhere equal to an
$`L^{\infty}` function of norm at most {lean}`M`. -/
theorem exists_ae_eq_norm_le {α F : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞}
    [NormedAddCommGroup F] {w : Lp F p μ} {M : ℝ} (hM : 0 ≤ M) (hw : ∀ᵐ x ∂μ, ‖w x‖ ≤ M) :
    ∃ g : Lp F ∞ μ, w =ᵐ[μ] g ∧ ‖g‖ ≤ M := by
  have hm := memLp_top_of_bound (Lp.aestronglyMeasurable w) M hw
  refine ⟨hm.toLp w, hm.coeFn_toLp.symm, Lp.norm_le_of_ae_bound_top hM ?_⟩
  filter_upwards [hw, hm.coeFn_toLp] with x h₁ h₂
  rwa [h₂]

end TauCeti
