/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.HyperbolicSet.Closed
import TauCeti.Topology.VectorBundle.Riemannian.ComplementBound
import scripts.DocRoles

set_option doc.verso true

/-!
# Uniformly bounded projections of a hyperbolic splitting

Let $`\Lambda` be a compact hyperbolic set of a $`C^1` diffeomorphism $`f` of a Hausdorff manifold
modelled on a finite-dimensional space, for a continuous Riemannian metric, with splitting
$`T_xM = E^s_x \oplus E^u_x`. The projections onto $`E^s_x` along $`E^u_x` and onto $`E^u_x` along
$`E^s_x` have norms bounded uniformly in $`x \in \Lambda`
({forward}`TauCeti.HyperbolicSplitting.exists_norm_projection_le`): equivalently, the angle between
$`E^s_x` and $`E^u_x` is bounded below on $`\Lambda`, $`\|v\|, \|w\| \le C \|v + w\|` for
$`v \in E^s_x`, $`w \in E^u_x` ({forward}`TauCeti.HyperbolicSplitting.exists_norm_le_mul_norm_add`).

The stable and unstable bundles are closed in the tangent bundle
({name}`TauCeti.HyperbolicSplitting.isClosed_stableBundle`,
{name}`TauCeti.HyperbolicSplitting.isClosed_unstableBundle`), so the bound is the uniform bound on
the projections onto closed complementary families of subspaces over a compact set,
{name}`TauCeti.BundleSubspace.exists_norm_projection_le`. The angle bound follows by projecting
$`v + w`.

## Main results

* {forward}`TauCeti.HyperbolicSplitting.exists_norm_projection_le`,
  {forward}`TauCeti.IsHyperbolicSet.exists_norm_projection_le`: the uniform bound on the
  projections.
* {forward}`TauCeti.HyperbolicSplitting.exists_norm_le_mul_norm_add`,
  {forward}`TauCeti.IsHyperbolicSet.exists_norm_le_mul_norm_add`: the uniform angle bound.

## References

* A. Katok, B. Hasselblatt, _Introduction to the Modern Theory of Dynamical Systems_ (1995),
  §6.4.
-/

public section

noncomputable section

open Bundle Function Set
open scoped Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

namespace HyperbolicSplitting

variable [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  {f : M ≃ₘ^1⟮I, I⟯ M} {Λ : Set M} (S : HyperbolicSplitting I f Λ)

/-- *Uniformly bounded projections.* Over a compact set {lean}`Λ` with
$`f^{-1}(\Lambda) \subseteq \Lambda`, the projections onto $`E^s_x` along $`E^u_x` and onto $`E^u_x`
along $`E^s_x` are bounded by one constant {name}`C` for all $`x \in \Lambda`. -/
theorem exists_norm_projection_le (hΛ : IsCompact Λ) (hf : MapsTo f.symm Λ Λ) :
    ∃ C, 0 < C ∧ ∀ x : Λ, ∀ u : TangentSpace I (x : M),
      ‖(S.stable x).projection (S.unstable x) (S.isCompl x) u‖ ≤ C * ‖u‖ ∧
        ‖(S.unstable x).projection (S.stable x) (S.isCompl x).symm u‖ ≤ C * ‖u‖ := by
  have hs := S.isClosed_setOf_snd_mem_stable hΛ.isClosed
  have hu := S.isClosed_setOf_snd_mem_unstable hΛ.isClosed hf
  obtain ⟨C₁, hC₁, h₁⟩ :=
    BundleSubspace.exists_norm_projection_le S.stable S.unstable S.isCompl hs hu hΛ
  obtain ⟨C₂, -, h₂⟩ := BundleSubspace.exists_norm_projection_le S.unstable S.stable
    (fun x ↦ (S.isCompl x).symm) hu hs hΛ
  refine ⟨max C₁ C₂, lt_max_of_lt_left hC₁, fun x u ↦ ⟨?_, ?_⟩⟩
  · exact (h₁ x u).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  · exact (h₂ x u).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

/-- *Uniform angle bound for a hyperbolic splitting.* Over a compact set {lean}`Λ` with
$`f^{-1}(\Lambda) \subseteq \Lambda`, there is $`C > 0` with $`\|v\| \le C \|v + w\|` and
$`\|w\| \le C \|v + w\|` for every $`x \in \Lambda`, $`v \in E^s_x` and $`w \in E^u_x`. -/
theorem exists_norm_le_mul_norm_add (hΛ : IsCompact Λ) (hf : MapsTo f.symm Λ Λ) :
    ∃ C, 0 < C ∧ ∀ x : Λ, ∀ v ∈ S.stable x, ∀ w ∈ S.unstable x,
      ‖v‖ ≤ C * ‖v + w‖ ∧ ‖w‖ ≤ C * ‖v + w‖ := by
  obtain ⟨C, hC, h⟩ := S.exists_norm_projection_le hΛ hf
  refine ⟨C, hC, fun x v hv w hw ↦ ?_⟩
  -- The two projections of `v + w` are `v` and `w`.
  simpa [Submodule.projection_apply_of_mem_left _ hv, Submodule.projection_apply_of_mem_right _ hw,
    Submodule.projection_apply_of_mem_left _ hw, Submodule.projection_apply_of_mem_right _ hv]
    using h x (v + w)

end HyperbolicSplitting

variable {f : M ≃ₘ^1⟮I, I⟯ M} {Λ : Set M}

/-- *Uniform angle bound on a hyperbolic set.* For every hyperbolic splitting of a hyperbolic set
{lean}`Λ` there is $`C > 0` with $`\|v\| \le C \|v + w\|` and $`\|w\| \le C \|v + w\|` for every
$`x \in \Lambda`, $`v \in E^s_x` and $`w \in E^u_x`. -/
theorem IsHyperbolicSet.exists_norm_le_mul_norm_add (h : IsHyperbolicSet I f Λ)
    (S : HyperbolicSplitting I f Λ) :
    ∃ C, 0 < C ∧ ∀ x : Λ, ∀ v ∈ S.stable x, ∀ w ∈ S.unstable x,
      ‖v‖ ≤ C * ‖v + w‖ ∧ ‖w‖ ≤ C * ‖v + w‖ :=
  have := h.isContinuousRiemannianBundle
  S.exists_norm_le_mul_norm_add h.isCompact h.mapsTo_symm

/-- *Uniformly bounded projections on a hyperbolic set.* For every hyperbolic splitting of a
hyperbolic set {lean}`Λ`, the projections onto $`E^s_x` along $`E^u_x` and onto $`E^u_x` along
$`E^s_x` are bounded by one constant for all $`x \in \Lambda`. -/
theorem IsHyperbolicSet.exists_norm_projection_le (h : IsHyperbolicSet I f Λ)
    (S : HyperbolicSplitting I f Λ) :
    ∃ C, 0 < C ∧ ∀ x : Λ, ∀ u : TangentSpace I (x : M),
      ‖(S.stable x).projection (S.unstable x) (S.isCompl x) u‖ ≤ C * ‖u‖ ∧
        ‖(S.unstable x).projection (S.stable x) (S.isCompl x).symm u‖ ≤ C * ‖u‖ :=
  have := h.isContinuousRiemannianBundle
  S.exists_norm_projection_le h.isCompact h.mapsTo_symm

end TauCeti
