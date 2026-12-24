/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.Action.Basic
import TauCeti.Geometry.Manifold.DifferentialForm.ParametricIntegral
import scripts.DocRoles

set_option doc.verso true

/-!
# The first variation of the action with a flux term

Let $`\sigma` be a two-form on a manifold $`M` and $`\theta_t`, $`t \in [0, 1]`, a family of
one-forms, such as the forms $`\theta_{X,t} = \iota_{X_t} \sigma` of a time-dependent symplectic
vector field $`X` that need not be Hamiltonian. The action of the path $`u (0, \cdot)` measured
against a map $`u` of the plane is

$`A_X(u) = \int u^* \sigma + \int_0^1 \int_0^1 \theta_t(\partial_s u(s, t))\, ds\, dt`

({name}`TauCeti.cylinderFluxAction`), the integral along the curves $`u (s, \cdot)`, from
$`u (0, \cdot)` to $`u (1, \cdot)`, of the action one-form on paths

$`Y_X(\gamma)(\xi) = -\int_0^1 \sigma(\gamma', \xi)\, dt + \int_0^1 \theta_t(\xi)\, dt = \int_0^1 (\sigma(\xi, \gamma') + \theta_t(\xi))\, dt`.

This file shows that $`Y_X` is the differential of this action, with the sign that its orientation
from $`u (0, \cdot)` to $`u (1, \cdot)` gives.

* *Gluing.* For a continuous two-form, a family of one-forms jointly continuous in the time
  $`t \in [0, 1]` and the point, and $`C^1` maps $`u` and $`v` with $`u (1, \cdot) = v (0, \cdot)`,
  the action of their concatenation ({name}`TauCeti.rectangleTrans`) is the sum of their actions
  ({forward}`TauCeti.cylinderFluxAction_rectangleTrans`): both the area and the flux term add.
* *The first variation formula.* Let $`w` be a $`C^1` variation of paths and $`u` a $`C^1` map
  starting along the path $`w (s_0, \cdot)`. Measured against the map that runs along $`w` from
  $`w (s, \cdot)` to $`w (s_0, \cdot)` and then along $`u`, the action of $`w (s, \cdot)` has
  derivative

  $`-\int_0^1 (\sigma(\partial_s w, \partial_t w) + \theta_t(\partial_s w))\, dt = -Y_X(w(s_0, \cdot))(\partial_s w)`

  in $`s` at $`s_0`, all terms taken at $`(s_0, t)`
  ({forward}`TauCeti.hasDerivAt_cylinderFluxAction_rectangleTrans`). It combines the derivative
  {name}`TauCeti.hasDerivAt_rectangleIntegral_comp_prodMap_affine` of the area swept by $`w` with
  its counterpart {name}`TauCeti.hasDerivAt_intervalIntegral_pathIntegral_comp_prodMap_affine` for
  the flux term, $`-\int_0^1 \theta_t(\partial_s w)\, dt`. So the action is a primitive of $`-Y_X`:
  moving the starting path along a variation changes the action by minus the action one-form
  evaluated on the variation. For a Hamiltonian family $`\theta_t = d H_t` and $`\sigma`
  nondegenerate, $`\sigma(X_{H_t}, \cdot) = d H_t`, and the derivative is the familiar
  $`\int_0^1 \sigma(\partial_t w - X_{H_t}(w), \partial_s w)\, dt` of
  {name (scope := "TauCeti.Geometry.Symplectic.Hamiltonian.Action.Seamed")}`TauCeti.SmoothTwoForm.IsNondegenerate.hasDerivAt_seamedReferenceAction`.

No closedness of $`\sigma` or $`\theta_t` is used: the variation is measured against the glued map
itself, so the formula holds for any forms. When $`w` and $`u` are smooth and satisfy the seam
relation $`w (s, t + 1) = \psi (w (s, t))` of a homeomorphism $`\psi` for all $`s` and $`t`, the
glued maps are smooth reference cylinders
({name (scope := "TauCeti.Geometry.Symplectic.Floer.Seamed.Action")}`TauCeti.Floer.IsSmoothReferenceCylinder`);
for closed forms with $`\sigma` invariant under the seam, their actions are the action with a flux
term on the torus-class cover of seamed paths at their points
({name (scope := "TauCeti.Geometry.Symplectic.Floer.Seamed.Action")}`TauCeti.Floer.IsSmoothReferenceCylinder.torusClassCoverFluxAction_toTorusClassCover`).

## Main results

* {forward}`TauCeti.cylinderFluxAction_rectangleTrans`: the action is additive under concatenation.
* {forward}`TauCeti.hasDerivAt_cylinderFluxAction_rectangleTrans`: the first variation formula.

## References

* Y.-J. Lee, *Reidemeister torsion in Floer–Novikov theory and counting pseudo-holomorphic tori,
  I*, J. Symplectic Geom. 3 (2005), 221–311, §3.1 (the closed action one-form of a symplectic
  vector field on the space of sections of a mapping torus).
* H. V. Lê and K. Ono, _Symplectic fixed points, the Calabi invariant and Novikov homology_,
  Topology 34 (1995), 155–176 (the action one-form of a symplectic isotopy and its flux).
-/

public section

noncomputable section

open Set Function MeasureTheory
open scoped Manifold ContDiff Interval

namespace TauCeti

variable {E H' M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H'} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I 1 M]
  {θ : ℝ → RoughForm I M ℝ 1}

variable {σ : RoughForm I M ℝ 2}

/-- *Gluing.* For a continuous two-form {lean}`σ`, a family of one-forms $`\theta_t` jointly
continuous in the time $`t \in [0, 1]` and the point, and $`C^1` maps {lean}`u` and {lean}`v` with
$`u (1, \cdot) = v (0, \cdot)`, the action with a flux term of the concatenation of {lean}`u` and
{lean}`v` is the sum of their actions. -/
theorem cylinderFluxAction_rectangleTrans (hσ : IsSmoothForm I 0 σ)
    (hθ : ∀ x, ∀ t ∈ Icc (0 : ℝ) 1,
      ContMDiffAt (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ)) 0
        (fun q : ℝ × M ↦ Bundle.TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ)
          (E := fun y : M ↦ TangentSpace I y [⋀^Fin 1]→L[ℝ] Bundle.Trivial M ℝ y) q.2
          (θ q.1 q.2)) (t, x))
    {u v : ℝ × ℝ → M} (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u) (hv : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 v)
    (h : ∀ t, u (1, t) = v (0, t)) :
    cylinderFluxAction σ θ (rectangleTrans u v) =
      cylinderFluxAction σ θ u + cylinderFluxAction σ θ v := by
  have hθ' (x : M) (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) 1) :=
    hθ x t (by rwa [uIcc_of_le zero_le_one] at ht)
  -- Along each curve crossing the concatenation, the line integral is the sum of the two.
  rw [cylinderFluxAction_def, cylinderFluxAction_def, cylinderFluxAction_def,
    rectangleIntegral_rectangleTrans hσ hu hv h,
    intervalIntegral.integral_congr (g := fun t ↦ pathIntegral (θ t) (fun s ↦ u (s, t)) 0 1 +
      pathIntegral (θ t) (fun s ↦ v (s, t)) 0 1) fun t ht ↦ by
        rw [uIcc_of_le zero_le_one] at ht
        exact pathIntegral_rectangleTrans (isSmoothForm_of_contMDiffAt_family fun x ↦ hθ x t ht)
          hu hv h t,
    intervalIntegral.integral_add (intervalIntegrable_pathIntegral_family hθ' hu 0 1)
      (intervalIntegrable_pathIntegral_family hθ' hv 0 1)]
  ring

/-- *The first variation of the action with a flux term.* Let {lean}`σ` be a continuous two-form,
$`\theta_t` a family of one-forms jointly continuous in the time $`t \in [0, 1]` and the point,
{lean}`w` a $`C^1` variation of paths and {lean}`u` a $`C^1` map starting along the path
$`w (s_0, \cdot)`. Measured against the map that runs along {lean}`w` from $`w (s, \cdot)` to
$`w (s_0, \cdot)` and then along {lean}`u`, the action
$`\int \sigma + \int_0^1 \int_0^1 \theta_t(\partial_s \cdot)\, ds\, dt` of the path $`w (s, \cdot)`
has derivative $`-\int_0^1 (\sigma(\partial_s w, \partial_t w) + \theta_t(\partial_s w))\, dt` in
$`s` at {lean}`s₀`, all terms taken at $`(s_0, t)`: minus the action one-form
$`Y_X(\gamma)(\xi) = \int_0^1 (\sigma(\xi, \gamma') + \theta_t(\xi))\, dt` at
$`\gamma = w (s_0, \cdot)` on the variation $`\xi = \partial_s w`. -/
theorem hasDerivAt_cylinderFluxAction_rectangleTrans (hσ : IsSmoothForm I 0 σ)
    (hθ : ∀ x, ∀ t ∈ Icc (0 : ℝ) 1,
      ContMDiffAt (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ)) 0
        (fun q : ℝ × M ↦ Bundle.TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ)
          (E := fun y : M ↦ TangentSpace I y [⋀^Fin 1]→L[ℝ] Bundle.Trivial M ℝ y) q.2
          (θ q.1 q.2)) (t, x))
    {w u : ℝ × ℝ → M} (hw : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 w) (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u)
    {s₀ : ℝ} (h : ∀ t, w (s₀, t) = u (0, t)) :
    HasDerivAt
      (fun s ↦ cylinderFluxAction σ θ
        (rectangleTrans (w ∘ Prod.map (fun r ↦ s + (s₀ - s) * r) id) u))
      (-∫ t in 0..1, (σ (w (s₀, t)) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I w (s₀, t) (1, 0),
          mfderiv 𝓘(ℝ, ℝ × ℝ) I w (s₀, t) (0, 1)] +
        θ t (w (s₀, t)) fun _ ↦ mfderiv 𝓘(ℝ, ℝ × ℝ) I w (s₀, t) (1, 0))) s₀ := by
  -- The action of the glued map is that of the restriction of `w` to `[s, s₀] × [0, 1]` plus
  -- that of `u`, which does not depend on `s`.
  have heq : (fun s ↦ cylinderFluxAction σ θ
      (rectangleTrans (w ∘ Prod.map (fun r ↦ s + (s₀ - s) * r) id) u)) = fun s ↦
        (rectangleIntegral σ (w ∘ Prod.map (fun r ↦ s + (s₀ - s) * r) id) (0, 0) (1, 1) +
          ∫ t in 0..1, pathIntegral (θ t) (fun r ↦ w (s + (s₀ - s) * r, t)) 0 1) +
        cylinderFluxAction σ θ u := by
    funext s
    rw [cylinderFluxAction_rectangleTrans hσ hθ (hw.comp (contMDiff_prodMap_affine s s₀)) hu
      fun t ↦ by simp [h], cylinderFluxAction_def]
    rfl
  -- Both integrands of the derivative are integrable, so their integrals combine.
  have hσc : IntervalIntegrable (fun t ↦ σ (w (s₀, t)) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I w (s₀, t) (1, 0),
      mfderiv 𝓘(ℝ, ℝ × ℝ) I w (s₀, t) (0, 1)]) volume 0 1 :=
    ((hσ.continuous_apply_mfderiv hw (1, 0) (0, 1)).comp
      (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
  have hθc : IntervalIntegrable (fun t ↦ θ t (w (s₀, t)) fun _ ↦
      mfderiv 𝓘(ℝ, ℝ × ℝ) I w (s₀, t) (1, 0)) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le zero_le_one]
    refine ((continuousOn_apply_curveVelocity_family hθ hw).comp
      (Continuous.prodMk_left s₀).continuousOn fun t ht ↦ ⟨ht, mem_univ _⟩).congr
      fun t _ ↦ ?_
    simp only [comp_apply, uncurry_apply_pair]
    rw [Manifold.curveVelocity_eq_mfderiv_fst (f := fun a b ↦ w (a, b))
      ((hw (s₀, t)).mdifferentiableAt one_ne_zero)]
  rw [heq, intervalIntegral.integral_add hσc hθc, neg_add]
  exact ((hasDerivAt_rectangleIntegral_comp_prodMap_affine hσ hw s₀ 0 1).add
    (hasDerivAt_intervalIntegral_pathIntegral_comp_prodMap_affine
      (by rwa [uIcc_of_le zero_le_one]) hw s₀)).add_const _

end TauCeti
