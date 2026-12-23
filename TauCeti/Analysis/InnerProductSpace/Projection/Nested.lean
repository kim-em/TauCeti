/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
-- Private: the projection onto an orthogonal sum is used only in a proof.
import TauCeti.Analysis.InnerProductSpace.Projection.Completeness
import scripts.DocRoles

set_option doc.verso true

/-!
# Orthogonal projections onto nested subspaces

For subspaces $`U \le V` of an inner product space admitting orthogonal projections, the difference
$`P_V - P_U` is the orthogonal projection onto $`U^\perp \sqcap V`, the orthogonal complement of
$`U` inside $`V`, and the squared distances to the two subspaces differ by $`\|P_V(x) - P_U(x)\|^2`:
$`\|x - P_U(x)\|^2 = \|x - P_V(x)\|^2 + \|P_V(x) - P_U(x)\|^2`.

In a linear model with mean space $`V` and a submodel $`U`, these are the decomposition of the
residual sum of squares of the submodel into the residual sum of squares of the full model and the
extra sum of squares $`\|P_V(x) - P_U(x)\|^2`, and the identification of that extra sum of squares
with the squared length of a projection, whose dimension is
$`\dim(U^\perp \sqcap V) = \dim V - \dim U` (Mathlib's
{name (scope := "Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional")}`Submodule.finrank_add_inf_finrank_orthogonal`).
This is what the $`F`-test of a submodel uses.

## Main results

* {forward}`Submodule.starProjection_sub_starProjection_of_le`: $`P_V - P_U = P_{U^\perp \sqcap V}`
  for $`U \le V`.
* {forward}`Submodule.norm_sub_starProjection_sq_of_le`: Pythagoras for the residuals of nested
  subspaces.

## References

* D. Chua, _Part IB Statistics_, notes on the Cambridge lectures of D. Spiegelhalter, Lent 2015,
  §3.8.1.
-/

public section

namespace Submodule

open scoped InnerProductSpace

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  {U V : Submodule 𝕜 E} [U.HasOrthogonalProjection] [V.HasOrthogonalProjection]

/-- For nested subspaces $`U \le V`, the difference of the orthogonal projections $`P_V - P_U` is
the orthogonal projection onto {lean}`Uᗮ ⊓ V`, the orthogonal complement of {lean}`U` inside
{lean}`V`. -/
theorem starProjection_sub_starProjection_of_le [(Uᗮ ⊓ V).HasOrthogonalProjection] (h : U ≤ V) :
    V.starProjection - U.starProjection = (Uᗮ ⊓ V).starProjection := by
  -- `V = U ⊔ (Uᗮ ⊓ V)` is an orthogonal sum, so `P_V = P_U + P_{Uᗮ ⊓ V}`.
  have hUV : U ⟂ (Uᗮ ⊓ V) := (isOrtho_orthogonal_right U).mono_right inf_le_left
  have hsup := hUV.starProjection_sup
  simp only [sup_orthogonal_inf_of_hasOrthogonalProjection h] at hsup
  rw [hsup, add_sub_cancel_left]

/-- *Pythagoras for nested subspaces.* For $`U \le V`, the squared distance from {lean}`x` to
{lean}`U` is the squared distance from {lean}`x` to {lean}`V` plus $`\|P_V(x) - P_U(x)\|^2`. -/
theorem norm_sub_starProjection_sq_of_le (h : U ≤ V) (x : E) :
    ‖x - U.starProjection x‖ ^ 2 =
      ‖x - V.starProjection x‖ ^ 2 + ‖V.starProjection x - U.starProjection x‖ ^ 2 := by
  have hperp : ⟪x - V.starProjection x, V.starProjection x - U.starProjection x⟫_𝕜 = 0 :=
    inner_eq_zero_symm.1 <| V.sub_starProjection_mem_orthogonal x _ <|
      V.sub_mem (V.starProjection_apply_mem x) (h (U.starProjection_apply_mem x))
  rw [← sub_add_sub_cancel x (V.starProjection x), sq, sq, sq,
    norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hperp]

end Submodule
