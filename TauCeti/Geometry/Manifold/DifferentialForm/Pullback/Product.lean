/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Closed.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.Flow.Family
import TauCeti.LinearAlgebra.Alternating.Curry
import scripts.DocRoles

set_option doc.verso true

/-!
# Closed forms on a product with a line that are pulled back from the other factor

Let $`M` be a manifold. On $`\mathbb{R} \times M`, let $`\partial_s = (1, 0)` be the unit vector
field along the first factor, and for $`s \in \mathbb{R}` let
$`\iota_s : M \to \mathbb{R} \times M`, $`y \mapsto (s, y)`, be the inclusion of the slice
$`\{s\} \times M`.

A form $`\alpha` on $`\mathbb{R} \times M` is the pullback $`\mathrm{pr}_2^* \beta` of a form
$`\beta` on $`M` when it is basic for the projection $`pr_2`: the contraction
$`\iota_{\partial_s} \alpha` vanishes, and $`\alpha` is invariant along $`\partial_s`. For a closed
form the invariance follows from the vanishing of the contraction, by Cartan's formula
$`L_{\partial_s} \alpha = \iota_{\partial_s} d\alpha + d \iota_{\partial_s} \alpha = 0`. Since the
slice restrictions $`\iota_s^* \alpha` move with velocity $`\iota_s^* L_{\partial_s} \alpha`
({name}`TauCeti.hasDerivAt_mpullback_prodMk`), they then do not depend on $`s`. As
$`\iota_{\partial_s} \alpha = 0`, the form $`\alpha` does not see the $`\partial_s`-components of
its arguments either, so $`\alpha` is the pullback along $`pr_2` of its restriction to any slice:

$`\alpha = \mathrm{pr}_2^* (\iota_s^* \alpha)` whenever $`d\alpha = 0` and
$`\iota_{\partial_s} \alpha = 0`.

The two statements about the slices, {forward}`TauCeti.eq_mpullback_snd_of_interior_eq_zero` and its
converse {forward}`TauCeti.interior_mpullback_snd_eq_zero`, hold on $`G \times M` for any manifold
$`G` modelled on $`\mathbb{R}`. The circle-product file of this directory
uses them for the product with a circle {name}`AddCircle` of period $`p`.

## Main results

* {forward}`TauCeti.eq_mpullback_snd_of_interior_eq_zero`: on $`G \times M` with $`G` modelled on
  $`\mathbb{R}`, a form with $`\iota_{\partial_s} \alpha = 0` whose restrictions to the slices are
  all equal to $`\beta` is $`\mathrm{pr}_2^* \beta`.
* {forward}`TauCeti.interior_mpullback_snd_eq_zero`: conversely, every pullback
  $`\mathrm{pr}_2^* \beta` to $`G \times M` has $`\iota_{\partial_s} (\mathrm{pr}_2^* \beta) = 0`.
* {forward}`TauCeti.mpullback_prodMk_eq_of_mlieDerivForm_eq_zero`: on $`\mathbb{R} \times M`, a
  differentiable form with $`L_{\partial_s} \alpha = 0` has the same restriction to every slice.
* {forward}`TauCeti.mpullback_prodMk_eq_of_interior_eq_zero`: on $`\mathbb{R} \times M`, a
  differentiable closed form with $`\iota_{\partial_s} \alpha = 0` has the same restriction to every
  slice.
* {forward}`TauCeti.mpullback_snd_mpullback_prodMk_of_mlieDerivForm_eq_zero`: on
  $`\mathbb{R} \times M`, a differentiable form with $`L_{\partial_s} \alpha = 0` and
  $`\iota_{\partial_s} \alpha = 0` is the pullback along $`pr_2` of its restriction to any slice.
* {forward}`TauCeti.mpullback_snd_mpullback_prodMk_of_interior_eq_zero`: on $`\mathbb{R} \times M`,
  a differentiable closed form with $`\iota_{\partial_s} \alpha = 0` is the pullback along $`pr_2`
  of its restriction to any slice.

## References

* John M. Lee, _Introduction to Smooth Manifolds_, 2nd ed., Springer, 2012, Theorem 14.35
  (Cartan's formula).
-/

public section

noncomputable section

open Bundle
open scoped Manifold ContDiff

namespace TauCeti

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}

/-! ### The slice restrictions of a form on a product -/

/-- Let {lean}`G` be a manifold modelled on $`\mathbb{R}`, such as $`\mathbb{R}` or a circle. A form
on $`G \times M` whose contraction with $`\partial_s = (1, 0)` vanishes, and whose restrictions to
the slices $`\{g\} \times M` are all equal to {lean}`β`, is the pullback of {lean}`β` along the
second projection. -/
theorem eq_mpullback_snd_of_interior_eq_zero {G : Type*} [TopologicalSpace G]
    [ChartedSpace ℝ G] {α : RoughForm (𝓘(ℝ, ℝ).prod I) (G × M) F (k + 1)}
    {β : RoughForm I M F (k + 1)} (hι : α.interior (fun _ ↦ ((1 : ℝ), (0 : E))) = 0)
    (hβ : ∀ g, mpullback I (𝓘(ℝ, ℝ).prod I) (Prod.mk g) α = β) :
    α = mpullback (𝓘(ℝ, ℝ).prod I) I Prod.snd β := by
  funext q
  refine ContinuousAlternatingMap.ext fun v ↦ ?_
  -- The value of `α` at `q`, read on the model `ℝ × E` of the tangent space.
  let f : (ℝ × E) [⋀^Fin (k + 1)]→ₗ[ℝ] F := (α q).toAlternatingMap
  have hx : f.curryLeft ((1 : ℝ), (0 : E)) = 0 := by
    ext w
    exact (RoughForm.interior_apply _ α q w).symm.trans congr(($hι) q w)
  -- Each tangent vector `v i = (a, w)` is `(0, w) + a • ∂ₛ`, and `α` does not see `∂ₛ`.
  have h := AlternatingMap.map_add_smul_of_curryLeft_eq_zero hx
    (fun i ↦ ((0 : ℝ), (v i).2)) (fun i ↦ (v i).1)
  have hv : (fun i ↦ ((0 : ℝ), (v i).2) + (v i).1 • ((1 : ℝ), (0 : E))) =
      (v : Fin (k + 1) → ℝ × E) := by
    funext i
    ext <;> simp
  rw [hv] at h
  rw [mpullback_apply, ← hβ q.1, mpullback_apply, mfderiv_snd, mfderiv_prod_right]
  -- The derivative of `y ↦ (q.1, y)` sends the second component `w` of `v i` to `(0, w)`.
  exact h

/-- Let {lean}`G` be a manifold modelled on $`\mathbb{R}`. The pullback of a form on {lean}`M` along
the second projection $`G \times M \to M` has vanishing contraction with $`\partial_s = (1, 0)`,
since the projection kills $`\partial_s`. -/
@[simp]
theorem interior_mpullback_snd_eq_zero {G : Type*} [TopologicalSpace G] [ChartedSpace ℝ G]
    (β : RoughForm I M F (k + 1)) :
    (mpullback (𝓘(ℝ, ℝ).prod I) I (Prod.snd : G × M → M) β).interior
      (fun _ ↦ ((1 : ℝ), (0 : E))) = 0 := by
  refine (mpullback_interior (F := F) Prod.snd _ 0 β fun _ ↦ ?_).symm.trans ?_
  · rw [mfderiv_snd]
    -- The second projection of `(1, 0)` is `0`.
    rfl
  · rw [RoughForm.interior_zero_field, map_zero]

variable [I.Boundaryless] [IsManifold I 2 M]

/-- On $`\mathbb{R} \times M`, a differentiable form invariant along $`\partial_s = (1, 0)`, that is
with $`L_{\partial_s} \alpha = 0`, has the same restriction to every slice $`\{s\} \times M`. -/
theorem mpullback_prodMk_eq_of_mlieDerivForm_eq_zero
    {α : RoughForm (𝓘(ℝ, ℝ).prod I) (ℝ × M) F k}
    (hα : MDifferentiable (𝓘(ℝ, ℝ).prod I)
      ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, (ℝ × E) [⋀^Fin k]→L[ℝ] F))
      (fun p ↦ TotalSpace.mk' ((ℝ × E) [⋀^Fin k]→L[ℝ] F) p (α p)))
    (hL : mlieDerivForm (fun _ ↦ ((1 : ℝ), (0 : E))) α = 0) (s t : ℝ) :
    mpullback I (𝓘(ℝ, ℝ).prod I) (Prod.mk s) α = mpullback I (𝓘(ℝ, ℝ).prod I) (Prod.mk t) α := by
  funext x
  have hd (u : ℝ) := hasDerivAt_mpullback_prodMk u x (hα (u, x))
  simp only [hL, map_zero, Pi.zero_apply] at hd
  exact is_const_of_deriv_eq_zero (fun u ↦ (hd u).differentiableAt) (fun u ↦ (hd u).deriv) s t

/-- On $`\mathbb{R} \times M`, a differentiable closed form whose contraction with
$`\partial_s = (1, 0)` vanishes has the same restriction to every slice $`\{s\} \times M`: by
Cartan's formula it is invariant along $`\partial_s`. -/
theorem mpullback_prodMk_eq_of_interior_eq_zero
    {α : RoughForm (𝓘(ℝ, ℝ).prod I) (ℝ × M) F (k + 1)}
    (hα : MDifferentiable (𝓘(ℝ, ℝ).prod I)
      ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, (ℝ × E) [⋀^Fin (k + 1)]→L[ℝ] F))
      (fun p ↦ TotalSpace.mk' ((ℝ × E) [⋀^Fin (k + 1)]→L[ℝ] F) p (α p)))
    (hdα : mextDeriv α = 0) (hι : α.interior (fun _ ↦ ((1 : ℝ), (0 : E))) = 0) (s t : ℝ) :
    mpullback I (𝓘(ℝ, ℝ).prod I) (Prod.mk s) α = mpullback I (𝓘(ℝ, ℝ).prod I) (Prod.mk t) α := by
  have hV : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I).tangent 1
      (fun p : ℝ × M ↦ (⟨p, ((1 : ℝ), (0 : E))⟩ : TangentBundle (𝓘(ℝ, ℝ).prod I) (ℝ × M))) :=
    contMDiff_const_prod_field (X := fun _ _ ↦ 0) 1
      ((contMDiff_zeroSection ℝ (TangentSpace I)).comp contMDiff_snd)
  refine mpullback_prodMk_eq_of_mlieDerivForm_eq_zero hα ?_ s t
  rw [mlieDerivForm_eq_mextDeriv_interior hα (hV.mdifferentiable one_ne_zero) hdα, hι,
    mextDeriv_zero]

/-- On $`\mathbb{R} \times M`, a differentiable form {lean}`α` invariant along
$`\partial_s = (1, 0)` whose contraction with $`\partial_s` vanishes is the pullback along the
second projection of its restriction to any slice $`\{t\} \times M`:
$`\alpha = \mathrm{pr}_2^* (\iota_t^* \alpha)`. -/
theorem mpullback_snd_mpullback_prodMk_of_mlieDerivForm_eq_zero
    {α : RoughForm (𝓘(ℝ, ℝ).prod I) (ℝ × M) F (k + 1)}
    (hα : MDifferentiable (𝓘(ℝ, ℝ).prod I)
      ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, (ℝ × E) [⋀^Fin (k + 1)]→L[ℝ] F))
      (fun p ↦ TotalSpace.mk' ((ℝ × E) [⋀^Fin (k + 1)]→L[ℝ] F) p (α p)))
    (hL : mlieDerivForm (fun _ ↦ ((1 : ℝ), (0 : E))) α = 0)
    (hι : α.interior (fun _ ↦ ((1 : ℝ), (0 : E))) = 0) (t : ℝ) :
    mpullback (𝓘(ℝ, ℝ).prod I) I Prod.snd (mpullback I (𝓘(ℝ, ℝ).prod I) (Prod.mk t) α) = α :=
  (eq_mpullback_snd_of_interior_eq_zero hι fun s ↦
    mpullback_prodMk_eq_of_mlieDerivForm_eq_zero hα hL s t).symm

/-- On $`\mathbb{R} \times M`, a differentiable closed form {lean}`α` whose contraction with
$`\partial_s = (1, 0)` vanishes is the pullback along the second projection of its restriction to
any slice $`\{t\} \times M`: $`\alpha = \mathrm{pr}_2^* (\iota_t^* \alpha)`. -/
theorem mpullback_snd_mpullback_prodMk_of_interior_eq_zero
    {α : RoughForm (𝓘(ℝ, ℝ).prod I) (ℝ × M) F (k + 1)}
    (hα : MDifferentiable (𝓘(ℝ, ℝ).prod I)
      ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, (ℝ × E) [⋀^Fin (k + 1)]→L[ℝ] F))
      (fun p ↦ TotalSpace.mk' ((ℝ × E) [⋀^Fin (k + 1)]→L[ℝ] F) p (α p)))
    (hdα : mextDeriv α = 0) (hι : α.interior (fun _ ↦ ((1 : ℝ), (0 : E))) = 0) (t : ℝ) :
    mpullback (𝓘(ℝ, ℝ).prod I) I Prod.snd (mpullback I (𝓘(ℝ, ℝ).prod I) (Prod.mk t) α) = α :=
  (eq_mpullback_snd_of_interior_eq_zero hι fun s ↦
    mpullback_prodMk_eq_of_interior_eq_zero hα hdα hι s t).symm

end TauCeti
