/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import scripts.DocRoles

set_option doc.verso true

/-!
# Lifting the projection onto a finite-dimensional range

Let $`\iota \colon V \to H` (a continuous $`\mathbb{R}`-linear map) map a normed space into a real
inner product space and $`S` (a continuous $`\mathbb{R}`-linear map from $`W` to $`V`) be a
continuous linear map from a finite-dimensional space. The orthogonal projection $`Q` of $`H` onto
the finite-dimensional range $`\iota(S(W))` lifts along $`\iota \circ S` to a continuous linear
map $`P` from $`V` to $`W` with $`\iota(S(P(v))) = Q(\iota(v))`, and $`Q` satisfies
$`\langle Q(h), \iota(S(k)) \rangle = \langle h, \iota(S(k)) \rangle`. These are the two identities
a Galerkin method needs of its projections, as in
{name (scope := "TauCeti.Analysis.PDE.Parabolic.Galerkin.Convergence")}`TauCeti.HasWeakLineDerivOn.norm_sq_add_mul_integral_le_of_galerkin`.

## Main declarations

* {forward}`ContinuousLinearMap.exists_apply_eq_and_inner_eq`: such $`P` and $`Q` exist.
-/

public section

open scoped InnerProductSpace

namespace ContinuousLinearMap

variable {V W H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- *Projections onto a finite-dimensional range.* For {lean}`ι : V →L[ℝ] H` and
{lean}`S : W →L[ℝ] V` with {lean}`W` finite-dimensional, there are $`P` from $`V` to $`W` and $`Q`
from $`H` to $`H`, both continuous $`\mathbb{R}`-linear maps, with $`\iota(S(P(v))) = Q(\iota(v))`
for $`v \in V` and $`\langle Q(h), \iota(S(k)) \rangle = \langle h, \iota(S(k)) \rangle` for
$`h \in H` and $`k \in W`. The proof takes for $`Q` the orthogonal projection of {lean}`H` onto
$`\iota(S(W))` and for $`P` a lift of it to {lean}`W`; the statement records only the two
identities, which do not determine $`Q`. -/
theorem exists_apply_eq_and_inner_eq [FiniteDimensional ℝ W] (ι : V →L[ℝ] H) (S : W →L[ℝ] V) :
    ∃ (P : V →L[ℝ] W) (Q : H →L[ℝ] H), (∀ v, ι (S (P v)) = Q (ι v)) ∧
      ∀ h k, ⟪Q h, ι (S k)⟫_ℝ = ⟪h, ι (S k)⟫_ℝ := by
  set T : W →L[ℝ] H := ι ∘L S
  set M : Submodule ℝ H := LinearMap.range (T : W →ₗ[ℝ] H)
  -- `T` maps `W` onto the finite-dimensional `M`, so it has a continuous right inverse.
  obtain ⟨s, hs⟩ := T.rangeRestrict.exists_rightInverse_of_surjective (by simp)
  refine ⟨s ∘L M.orthogonalProjectionOnto ∘L ι, M.starProjection, fun v ↦ ?_, fun h k ↦ ?_⟩
  · set x := M.orthogonalProjectionOnto (ι v)
    -- `T` is the inclusion of `M` after `T.rangeRestrict`, and `T.rangeRestrict ∘ s = id`.
    calc ι (S (s x)) = x := by
          simpa only [comp_apply, id_apply, coe_codRestrict_apply, T] using congr(($hs x : H))
      _ = M.starProjection (ι v) := (Submodule.starProjection_apply _ _).symm
  · have := Submodule.starProjection_inner_eq_zero h (ι (S k))
      (LinearMap.mem_range_self (T : W →ₗ[ℝ] H) k)
    rw [inner_sub_left, sub_eq_zero] at this
    exact this.symm

end ContinuousLinearMap
