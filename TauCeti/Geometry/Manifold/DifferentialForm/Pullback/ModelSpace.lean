/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Closed.Basic
import TauCeti.Logic.Equiv.PartialEquiv
import scripts.DocRoles

set_option doc.verso true

/-!
# Pulling forms back to open subsets of normed spaces

Let $`\varphi : E' \to M` be a map from a real normed space to a manifold, smooth on an open set
$`U`. The pullback $`\varphi^* \eta` of a form $`\eta` on $`M` ({name}`TauCeti.mpullback`) is then a
form on the model space $`E'`, that is, a function from $`E'` to continuous alternating
$`\mathbb{R}`-multilinear maps of $`k` arguments from $`E'` to $`F`, which can be handled with the
flat calculus of Mathlib's {name}`extDerivWithin` and {name}`extDeriv`. This file records that this
flat form is as good as $`\eta` on $`U`:

* for a smooth form $`\eta`, it is smooth on $`U`
  ({forward}`TauCeti.SmoothForm.contDiffOn_mpullback`);
* for a closed smooth form $`\eta`, it is closed at every point where $`\varphi` is $`C^2`
  ({forward}`TauCeti.SmoothForm.IsClosed.extDeriv_mpullback_eq_zero`).

They follow from the pointwise statements {name}`ContMDiffAt.mpullback_form` and
{name}`TauCeti.mpullback_mextDeriv_at` (naturality of the exterior derivative).

The typical $`\varphi` is the inverse of a chart $`e : M \to E` other than a preferred one, for
instance a chart adapted to a group action, so that a form on $`M` can be read in that chart and fed
to flat results such as Moser's lemma. When $`e` is differentiable in both directions, pulling
$`(e^{-1})^* \eta` back along $`e` recovers $`\eta` on the source of $`e`
({forward}`OpenPartialHomeomorph.mpullback_mpullback_symm_apply`), so $`\eta` is determined by its
reading in $`e`. If $`e` intertwines a self-map $`f` of $`M` preserving $`\eta` with a map $`A` of
$`E`, for instance the action of a group element in an equivariant chart, the reading of $`\eta` in
$`e` is $`A`-invariant
({forward}`OpenPartialHomeomorph.mpullback_mpullback_symm_eq_mpullback_symm_apply_of_intertwines`).
-/

public section

noncomputable section

open Set Filter
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {E H M E' F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}
  {φ : E' → M} {U : Set E'}

omit [IsManifold I ∞ M] in
/-- Reading a form through the inverse of a partial homeomorphism $`e : M \to E'` and pulling the
result back along {lean}`e` recovers the form at a point of the source of {lean}`e` where {lean}`e`
and {lean}`e.symm` are differentiable. -/
theorem _root_.OpenPartialHomeomorph.mpullback_mpullback_symm_apply
    (e : OpenPartialHomeomorph M E') (η : RoughForm I M F k) {x : M} (hx : x ∈ e.source)
    (hd : MDifferentiableAt I 𝓘(ℝ, E') e x) (hds : MDifferentiableAt 𝓘(ℝ, E') I e.symm (e x)) :
    mpullback I 𝓘(ℝ, E') e (mpullback 𝓘(ℝ, E') I e.symm η) x = η x := by
  have hid : e.symm ∘ e =ᶠ[𝓝 x] id := e.eventually_left_inverse hx
  rw [← mpullback_comp_at hd hds, hid.mpullback_eq, mpullback_id]

omit [IsManifold I ∞ M] in
/-- Let $`e : M \to E` be a partial homeomorphism which intertwines a self-map {lean}`f` of its
source preserving the form {lean}`η` with a map {lean}`A` of {lean}`E`. Then {lean}`η` read through
{lean}`e.symm` is {lean}`A`-invariant at every point {lean}`y` of the target of {lean}`e` where
{lean}`A` and {lean}`f` are differentiable and {lean}`e.symm` is differentiable at {lean}`y` and
{lean}`A y`. -/
theorem _root_.OpenPartialHomeomorph.mpullback_mpullback_symm_eq_mpullback_symm_apply_of_intertwines
    (e : OpenPartialHomeomorph M E) {f : M → M} {A : E → E} {η : RoughForm I M F k}
    (hηf : mpullback I I f η = η) (hA : ∀ z ∈ e.source, f z ∈ e.source ∧ e (f z) = A (e z))
    {y : E} (hy : y ∈ e.target) (hds : MDifferentiableAt 𝓘(ℝ, E) I e.symm y)
    (hdsA : MDifferentiableAt 𝓘(ℝ, E) I e.symm (A y))
    (hAd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) A y) (hf : MDifferentiableAt I I f (e.symm y)) :
    mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) A (mpullback 𝓘(ℝ, E) I e.symm η) y =
      mpullback 𝓘(ℝ, E) I e.symm η y := by
  have heq : e.symm ∘ A =ᶠ[𝓝 y] f ∘ e.symm := by
    filter_upwards [e.open_target.mem_nhds hy] with z hz
    exact (e.toPartialEquiv.symm_map_of_intertwines hA hz).2
  rw [← mpullback_comp_at hAd hdsA, heq.mpullback_eq, mpullback_comp_at hds hf, hηf]

namespace SmoothForm

/-- The pullback of a smooth form along a map from a normed space, smooth on an open set {lean}`U`,
is smooth on {lean}`U` as a flat form. -/
theorem contDiffOn_mpullback (η : SmoothForm I M F k) (hU : IsOpen U)
    (hφ : ContMDiffOn 𝓘(ℝ, E') I ∞ φ U) :
    ContDiffOn ℝ (E := E') (F := E' [⋀^Fin k]→L[ℝ] F) ∞
      (TauCeti.mpullback 𝓘(ℝ, E') I φ η.val) U := fun y hy ↦
  RoughForm.contDiffWithinAt_of_contMDiffWithinAt_modelSpace
    ((η.contMDiff (φ y)).mpullback_form ((hφ y hy).contMDiffAt (hU.mem_nhds hy))
      (by simp)).contMDiffWithinAt

/-- The pullback of a closed smooth form along a map from a normed space is closed, as a flat
form, at every point where the map is $`C^2`. -/
theorem IsClosed.extDeriv_mpullback_eq_zero {η : SmoothForm I M F k} (hη : η.IsClosed) {y : E'}
    (hφ : ContMDiffAt 𝓘(ℝ, E') I 2 φ y) :
    extDeriv (TauCeti.mpullback 𝓘(ℝ, E') I φ η.val : E' → E' [⋀^Fin k]→L[ℝ] F) y = 0 := by
  -- `d (φ^* η) = φ^* dη = 0` at `y`, by naturality of the exterior derivative.
  rw [← mextDeriv_eq_extDeriv, ← mpullback_mextDeriv_at hφ ((η.contMDiff (φ y)).of_le (by simp)),
    (isClosed_def η).1 hη, map_zero]
  -- The zero rough form at `y` takes values in alternating maps on `TangentSpace 𝓘(ℝ, E') y`,
  -- which is `E'` by definition, so it is the flat zero form at `y`.
  rfl

end SmoothForm

end TauCeti
