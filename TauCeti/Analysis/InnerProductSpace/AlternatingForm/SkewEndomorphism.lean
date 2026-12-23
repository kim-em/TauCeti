/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Topology.Algebra.Module.Alternating.Topology
import TauCeti.Topology.Algebra.Module.Alternating.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# A two-form and its metric-dual endomorphism

Let $`W` be a real inner product space, $`\psi` a two-form on $`W` and $`L` an endomorphism of $`W`
with $`\psi(p, q) = \langle L(p), q \rangle`. Since $`\psi` is alternating, $`L` is skew-adjoint.
For a skew-adjoint $`J`, the Hermitian part $`-(J L + L J) / 2` of $`L` is read off $`\psi` along
$`J`: $`-\langle (J L + L J)(u), u \rangle / 2 = \psi(u, J(u))`. On an almost Hermitian manifold,
with $`\psi` a curvature form and $`J` the almost complex structure, this is the Hermitian part of
the curvature.

## Main results

* {forward}`ContinuousAlternatingMap.inner_apply_eq_neg_inner_apply_of_apply_vecCons_eq_inner`: the
  metric dual of a two-form is skew-adjoint.
* {forward}`ContinuousAlternatingMap.neg_inner_comp_add_comp_apply_self_div_two_eq_apply_vecCons`:
  for a skew-adjoint $`J`, $`-\langle (J L + L J)(u), u \rangle / 2 = \psi(u, J(u))`.
-/

public section

open scoped RealInnerProductSpace

namespace ContinuousAlternatingMap

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- *The metric dual of a two-form is skew-adjoint.* If $`\psi(p, q) = \langle L(p), q \rangle` for
a two-form {lean}`ψ` and an endomorphism {lean}`L`, then {lean}`⟪L u, w⟫ = -⟪u, L w⟫`. -/
theorem inner_apply_eq_neg_inner_apply_of_apply_vecCons_eq_inner (ψ : W [⋀^Fin 2]→L[ℝ] ℝ)
    {L : W →L[ℝ] W} (h : ∀ p q, ψ ![p, q] = ⟪L p, q⟫) (u w : W) : ⟪L u, w⟫ = -⟪u, L w⟫ := by
  rw [← h, ψ.apply_vecCons_swap, h, real_inner_comm]

/-- *The Hermitian part of the metric dual of a two-form, read off along {lean}`J`.* If
$`\psi(p, q) = \langle L(p), q \rangle` for a two-form {lean}`ψ` and an endomorphism {lean}`L`, and
{lean}`J` is skew-adjoint, then $`-\langle (J L + L J)(u), u \rangle / 2 = \psi(u, J(u))`. -/
theorem neg_inner_comp_add_comp_apply_self_div_two_eq_apply_vecCons (ψ : W [⋀^Fin 2]→L[ℝ] ℝ)
    {L J : W →L[ℝ] W} (h : ∀ p q, ψ ![p, q] = ⟪L p, q⟫) (hJ : ∀ p q, ⟪J p, q⟫ = -⟪p, J q⟫)
    (u : W) : -⟪(J.comp L + L.comp J) u, u⟫ / 2 = ψ ![u, J u] := by
  have h₁ : ⟪J (L u), u⟫ = -ψ ![u, J u] := by rw [hJ, h, real_inner_comm]
  have h₂ : ⟪L (J u), u⟫ = -ψ ![u, J u] := by rw [← h, ψ.apply_vecCons_swap]
  simp only [add_apply, ContinuousLinearMap.comp_apply, inner_add_left, h₁, h₂]
  ring

end ContinuousAlternatingMap
