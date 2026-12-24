/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.Action.Basic
public import TauCeti.Geometry.Symplectic.Hamiltonian.ContractibleAction.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import scripts.DocRoles

set_option doc.verso true

/-!
# The action of capped loops

On a symplectic manifold that is not weakly exact, such as a closed symplectic manifold with
$`\omega \ne 0` on $`\pi_2`, the area of a disc bounding a loop depends on the disc, and the
Hamiltonian action is a function of a loop _together with_ a disc bounding it. This file defines
this *capped action* for an arbitrary two-form and proves the laws through which it enters capped
Hamiltonian Floer theory.

A *disc* bounding a loop $`\gamma` is a cylinder $`D` ({name}`TauCeti.IsLoopCylinder`) from a
constant loop at its centre $`x` to $`\gamma`: $`D (0, \cdot) = x` and $`D (1, \cdot) = \gamma`,
like the cone $`(r, t) \mapsto r \gamma(t)` in a vector space. It is a cap of $`\gamma`
({name}`TauCeti.IsCap`) run backwards. For a two-form $`\omega` and a time-dependent Hamiltonian
$`H`, the action of $`\gamma` capped by $`D` is

$`A_H(\gamma, D) = \int D^* \omega + \int_0^1 H(t, \gamma(t))\, dt`

({forward}`TauCeti.cappedLoopAction`), the convention of capped Floer theory in which the positive
ends of a Floer solution are its inputs, and the action increases along Floer cylinders. It is the
manifold counterpart of the action
{name (scope := "TauCeti.Geometry.Symplectic.Floer.Action")}`TauCeti.SymplecticForm.hamiltonianAction`
of a loop in a symplectic vector space, which caps the loop by the cone over it.

* *Recapping.* Gluing a sphere $`B` from a point $`y` to the centre $`x` of $`D` gives the disc
  $`B \star D` ({forward_lean}`TauCeti.rectangleTrans B D`) of $`\gamma`, and
  $`A_H(\gamma, B \star D) = \omega(B) + A_H(\gamma, D)`
  ({forward}`TauCeti.cappedLoopAction_rectangleTrans_left`). Conversely, two discs $`D` and $`D'` of
  $`\gamma` differ by the sphere $`D' \star D^{-1}` obtained by gluing them along $`\gamma`, and
  $`A_H(\gamma, D') - A_H(\gamma, D) = \omega(D' \star D^{-1})`
  ({forward}`TauCeti.cappedLoopAction_sub_cappedLoopAction`). These are the recapping laws
  $`A_H(\gamma, B \# D) = A_H(\gamma, D) + \omega(B)` of the abstract cap classes of
  {module -checked}`TauCeti.Geometry.Symplectic.Floer.Cap.Basic`.
* *Homotopy invariance.* For a closed form, the action only depends on the disc up to homotopy
  through discs of $`\gamma` ({forward}`TauCeti.cappedLoopAction_eq_of_homotopy`), by Stokes'
  formula for a homotopy ({name}`TauCeti.rectangleIntegral_eq_of_homotopy`).
* *Transport along a cylinder.* For a cylinder $`w` from $`\gamma_0` to $`\gamma_1`, the disc
  $`D \star w` caps $`\gamma_1`, and $`A_H(\gamma_1, D \star w) - A_H(\gamma_0, D)` is the area of
  $`w` plus the change of the Hamiltonian term
  ({forward}`TauCeti.cappedLoopAction_rectangleTrans_sub_cappedLoopAction`). This is how the energy
  of a Floer cylinder becomes a difference of capped actions, in
  {module -checked}`TauCeti.Geometry.Symplectic.Floer.CylinderAction`.
* *Rotating time.* For a Hamiltonian $`1`-periodic in time, rotating the time origin by $`\theta` in
  the Hamiltonian, the loop and the disc, $`H (t + \theta)`, $`\gamma (t + \theta)` and
  $`D (s, t + \theta)`, does not change the action
  ({forward}`TauCeti.cappedLoopAction_comp_add_right`). The rotated disc is a disc of the rotated
  loop ({name}`TauCeti.IsLoopCylinder.comp_add_snd`). This is the change of the asymptotic marker of
  an end of a Floer solution.
* *Normalization.* Adding a function $`c` of time to the Hamiltonian adds $`\int_0^1 c` to the
  action ({forward}`TauCeti.cappedLoopAction_add_const`), as for the action of a loop in a vector
  space
  ({name (scope := "TauCeti.Geometry.Symplectic.Floer.Action")}`TauCeti.SymplecticForm.hamiltonianAction_add_const`).
* *Special cases.* The constant loop capped by the constant disc has action the time average of $`H`
  ({forward}`TauCeti.cappedLoopAction_const`). For an exact form $`\omega = d\theta` the action is
  $`\int_\gamma \theta + \int_0^1 H(t, \gamma(t))\, dt` for every disc
  ({forward}`TauCeti.cappedLoopAction_mextDeriv`). For a weakly exact form the action does not
  depend on the disc, and it is minus the action {name}`TauCeti.contractibleLoopAction` of the
  standing convention, which caps a loop by a disc running from the loop to its centre and subtracts
  the Hamiltonian term
  ({forward}`TauCeti.IsWeaklyExact.cappedLoopAction_eq_neg_contractibleLoopAction`).
* *Cylinder action.* The action {name}`TauCeti.cylinderAction` of a loop $`\gamma` measured against
  a smooth cylinder $`u` from $`\gamma` uses the opposite orientation and sign: capping $`\gamma` by
  $`u` run backwards gives minus it
  ({forward}`TauCeti.cappedLoopAction_comp_prodMap_one_sub_eq_neg_cylinderAction`).

## Main definitions

* {forward}`TauCeti.cappedLoopAction`: the Hamiltonian action of a loop capped by a disc.

## Main results

* {forward}`TauCeti.cappedLoopAction_rectangleTrans_left`: the recapping law.
* {forward}`TauCeti.cappedLoopAction_sub_cappedLoopAction`: two discs of a loop give actions
  differing by the area of the sphere they bound.
* {forward}`TauCeti.cappedLoopAction_eq_of_homotopy`: homotopy invariance for closed forms.
* {forward}`TauCeti.cappedLoopAction_comp_add_right`: invariance under a rotation of the time
  origin.
* {forward}`TauCeti.cappedLoopAction_rectangleTrans_sub_cappedLoopAction`: transport of the disc
  along a cylinder.

## References

* H. Hofer and D. A. Salamon, _Floer homology and Novikov rings_, in *The Floer memorial
  volume*, Progr. Math. 133 (1995), 483–524, on the action of capped loops and its recapping law.
* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, 2nd ed., AMS, 2012,
  the chapter on Floer homology (the action functional on the cover of the loop space).
-/

public section

noncomputable section

open Set
open scoped Manifold Interval

namespace TauCeti

variable {E HM M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace HM]
  {I : ModelWithCorners ℝ E HM} [TopologicalSpace M] [ChartedSpace HM M]

/-- The *capped action* of a loop {lean}`γ` capped by a map {lean}`D` of the plane, for a two-form
{lean}`ω` and a time-dependent Hamiltonian {lean}`H`:
$`A_H(\gamma, D) = \int D^* \omega + \int_0^1 H(t, \gamma(t))\, dt`, the area integral over the unit
square. It is meant for a disc {lean}`D` bounding {lean}`γ`, a cylinder from the constant loop at
its centre $`x` to {lean}`γ` ({lean}`∃ x, IsLoopCylinder I D (fun _ ↦ x) γ`). -/
def cappedLoopAction (ω : RoughForm I M ℝ 2) (H : ℝ → M → ℝ) (γ : ℝ → M) (D : ℝ × ℝ → M) : ℝ :=
  rectangleIntegral ω D (0, 0) (1, 1) + ∫ t in 0..1, H t (γ t)

theorem cappedLoopAction_def (ω : RoughForm I M ℝ 2) (H : ℝ → M → ℝ) (γ : ℝ → M)
    (D : ℝ × ℝ → M) :
    cappedLoopAction ω H γ D = rectangleIntegral ω D (0, 0) (1, 1) + ∫ t in 0..1, H t (γ t) :=
  (rfl)

/-- The capped action only depends on the loop through its values on the unit interval. -/
theorem cappedLoopAction_congr_loop (ω : RoughForm I M ℝ 2) (H : ℝ → M → ℝ) {γ γ' : ℝ → M}
    (h : EqOn γ γ' (Icc 0 1)) (D : ℝ × ℝ → M) :
    cappedLoopAction ω H γ D = cappedLoopAction ω H γ' D := by
  rw [cappedLoopAction_def, cappedLoopAction_def,
    intervalIntegral.integral_congr fun t ht ↦ congrArg (H t) (h (by simpa using ht))]

/-- The constant loop at {lean}`x`, capped by the constant disc, has action the time average
$`\int_0^1 H(t, x)\, dt` of the Hamiltonian at {lean}`x`. -/
@[simp]
theorem cappedLoopAction_const (ω : RoughForm I M ℝ 2) (H : ℝ → M → ℝ) (x : M) :
    cappedLoopAction ω H (fun _ ↦ x) (fun _ ↦ x) = ∫ t in 0..1, H t x := by
  rw [cappedLoopAction_def, rectangleIntegral_const, zero_add]

/-- *Normalizing a Hamiltonian shifts the capped action.* Adding a function {lean}`c` of time to the
Hamiltonian adds its time average $`\int_0^1 c` to the action of every capped loop. -/
theorem cappedLoopAction_add_const (ω : RoughForm I M ℝ 2) {H : ℝ → M → ℝ} {c : ℝ → ℝ}
    {γ : ℝ → M} (D : ℝ × ℝ → M)
    (hH : IntervalIntegrable (fun t ↦ H t (γ t)) MeasureTheory.volume 0 1)
    (hc : IntervalIntegrable c MeasureTheory.volume 0 1) :
    cappedLoopAction ω (fun t x ↦ H t x + c t) γ D =
      cappedLoopAction ω H γ D + ∫ t in 0..1, c t := by
  rw [cappedLoopAction_def, cappedLoopAction_def, intervalIntegral.integral_add hH hc, add_assoc]

/-- *Rotating the time of a capped loop.* Let {lean}`H` be $`1`-periodic in time, {lean}`γ` a loop
and {lean}`D` a disc of {lean}`γ`. Rotating the time by {lean}`θ` in all three,
$`H_{\theta} (t) = H (t + \theta)`, $`\gamma_{\theta} (t) = \gamma (t + \theta)` and
$`D_{\theta} (z) = D (z + (0, \theta))`, does not change the capped action:
$`A_{H_\theta}(\gamma_\theta, D_\theta) = A_H(\gamma, D)`. By
{name}`TauCeti.IsLoopCylinder.comp_add_snd`, $`D_{\theta}` is a disc of $`\gamma_{\theta}`, and when
{lean}`γ` is a $`1`-periodic orbit of {lean}`H`, $`\gamma_{\theta}` is a $`1`-periodic orbit of
$`H_{\theta}`
({name (scope := "TauCeti.Geometry.Manifold.Flow.Periodic")}`TauCeti.comp_add_right_mem_periodicSolutions`).
-/
theorem cappedLoopAction_comp_add_right (ω : RoughForm I M ℝ 2) {H : ℝ → M → ℝ}
    (hH : Function.Periodic H 1) {γ : ℝ → M} (hγ : Function.Periodic γ 1) {D : ℝ × ℝ → M}
    (hD : MDifferentiable 𝓘(ℝ, ℝ × ℝ) I D) (hDper : ∀ z : ℝ × ℝ, D (z.1, z.2 + 1) = D z)
    (θ : ℝ) :
    cappedLoopAction ω (fun t ↦ H (t + θ)) (fun t ↦ γ (t + θ)) (fun z ↦ D (z + (0, θ))) =
      cappedLoopAction ω H γ D := by
  have hdisc := rectangleIntegral_comp_add_snd_of_periodic ω hD hDper θ 0 1 0
  rw [zero_add] at hdisc
  -- The Hamiltonian term is the integral of a `1`-periodic function over a shifted period.
  have hper : Function.Periodic (fun t ↦ H t (γ t)) 1 := fun t ↦ by
    simp only [hH t, hγ t]
  have hham : ∫ t in 0..1, H (t + θ) (γ (t + θ)) = ∫ t in 0..1, H t (γ t) := by
    rw [intervalIntegral.integral_comp_add_right (fun t ↦ H t (γ t)) θ, zero_add, add_comm 1 θ]
    simpa only [zero_add] using hper.intervalIntegral_add_eq θ 0
  rw [cappedLoopAction_def, cappedLoopAction_def, hdisc, hham]

section Continuous

variable [IsManifold I 1 M] {ω : RoughForm I M ℝ 2}

/-- *The recapping law.* Gluing a cylinder {lean}`B` that ends at the centre {lean}`x` of a disc
{lean}`D` of {lean}`γ` in front of {lean}`D` adds the area of {lean}`B` to the action. When
{lean}`B` is a sphere, from a constant loop to the constant loop at {lean}`x`, the glued map
$`B \star D` is again a disc of {lean}`γ`, and this is the law
$`A_H(\gamma, B \star D) = \omega(B) + A_H(\gamma, D)`. -/
theorem cappedLoopAction_rectangleTrans_left (hω : IsSmoothForm I 0 ω) (H : ℝ → M → ℝ)
    {B D : ℝ × ℝ → M} {β γ : ℝ → M} {x : M} (hB : IsLoopCylinder I B β fun _ ↦ x)
    (hD : IsLoopCylinder I D (fun _ ↦ x) γ) :
    cappedLoopAction ω H γ (rectangleTrans B D) =
      rectangleIntegral ω B (0, 0) (1, 1) + cappedLoopAction ω H γ D := by
  rw [cappedLoopAction_def, cappedLoopAction_def,
    rectangleIntegral_rectangleTrans hω (hB.contMDiff.of_le one_le_two)
      (hD.contMDiff.of_le one_le_two) fun t ↦ (hB.apply_one t).trans (hD.apply_zero t).symm,
    add_assoc]

/-- *Two discs differ by a sphere.* For two discs {lean}`D` and {lean}`D'` of the same loop
{lean}`γ`, with centres {lean}`x` and {lean}`x'`, the difference of the actions is the area of the
sphere $`D' \star D^{-1}` from {lean}`x'` to {lean}`x` obtained by gluing {lean}`D'` to {lean}`D`
run backwards ({name}`TauCeti.IsLoopCylinder.trans`, {name}`TauCeti.IsLoopCylinder.symm`). -/
theorem cappedLoopAction_sub_cappedLoopAction (hω : IsSmoothForm I 0 ω) (H : ℝ → M → ℝ)
    {D D' : ℝ × ℝ → M} {γ : ℝ → M} {x x' : M} (hD : IsLoopCylinder I D (fun _ ↦ x) γ)
    (hD' : IsLoopCylinder I D' (fun _ ↦ x') γ) :
    cappedLoopAction ω H γ D' - cappedLoopAction ω H γ D =
      rectangleIntegral ω (rectangleTrans D' (D ∘ Prod.map (fun s ↦ 1 - s) id)) (0, 0) (1, 1) := by
  rw [cappedLoopAction_def, cappedLoopAction_def,
    rectangleIntegral_rectangleTrans hω (hD'.contMDiff.of_le one_le_two)
      (hD.symm.contMDiff.of_le one_le_two)
      fun t ↦ (hD'.apply_one t).trans (hD.symm.apply_zero t).symm,
    rectangleIntegral_comp_prodMap_one_sub hω (hD.contMDiff.of_le one_le_two)]
  ring

/-- *Transport of a disc along a cylinder.* For a disc {lean}`D` of {lean}`γ₀` and a cylinder
{lean}`w` from {lean}`γ₀` to {lean}`γ₁`, the glued map $`D \star w` is a disc of {lean}`γ₁`
({name}`TauCeti.IsLoopCylinder.trans`), and its action exceeds that of $`(\gamma_0, D)` by the area
of {lean}`w` and the change of the Hamiltonian term. -/
theorem cappedLoopAction_rectangleTrans_sub_cappedLoopAction (hω : IsSmoothForm I 0 ω)
    (H : ℝ → M → ℝ) {D w : ℝ × ℝ → M} {γ₀ γ₁ : ℝ → M} {x : M}
    (hD : IsLoopCylinder I D (fun _ ↦ x) γ₀) (hw : IsLoopCylinder I w γ₀ γ₁) :
    cappedLoopAction ω H γ₁ (rectangleTrans D w) - cappedLoopAction ω H γ₀ D =
      rectangleIntegral ω w (0, 0) (1, 1) + (∫ t in 0..1, H t (γ₁ t)) -
        ∫ t in 0..1, H t (γ₀ t) := by
  rw [cappedLoopAction_def, cappedLoopAction_def,
    rectangleIntegral_rectangleTrans hω (hD.contMDiff.of_le one_le_two)
      (hw.contMDiff.of_le one_le_two) fun t ↦ (hD.apply_one t).trans (hw.apply_zero t).symm]
  ring

/-- For a continuous weakly exact form, the capped action of a loop {lean}`γ` with any disc is minus
its action {name}`TauCeti.contractibleLoopAction` in the standing convention, which caps {lean}`γ`
by a disc running from {lean}`γ` to its centre and subtracts the Hamiltonian term. In particular the
capped action does not depend on the disc. -/
theorem IsWeaklyExact.cappedLoopAction_eq_neg_contractibleLoopAction (hω : IsSmoothForm I 0 ω)
    (hw : IsWeaklyExact ω) (H : ℝ → M → ℝ) {D : ℝ × ℝ → M} {γ : ℝ → M} {x : M}
    (hD : IsLoopCylinder I D (fun _ ↦ x) γ) :
    cappedLoopAction ω H γ D = -contractibleLoopAction ω H γ := by
  rw [hw.contractibleLoopAction_eq hω H hD.symm.isCap, cylinderAction_def,
    rectangleIntegral_comp_prodMap_one_sub hω (hD.contMDiff.of_le one_le_two),
    cappedLoopAction_def]
  simp only [Function.comp_apply, Prod.map_apply, sub_zero, id_eq, hD.apply_one]
  ring

end Continuous

open scoped ContDiff in
/-- The action {name}`TauCeti.cylinderAction` of a loop {lean}`γ` measured against a smooth cylinder
{lean}`u` from {lean}`γ` (for instance a cap of {lean}`γ`) is minus the capped action of {lean}`γ`
with {lean}`u` run backwards, {lean}`u ∘ Prod.map (fun s ↦ 1 - s) id`, which is a disc of {lean}`γ`
when {lean}`u` is a cap. -/
theorem cappedLoopAction_comp_prodMap_one_sub_eq_neg_cylinderAction [IsManifold I ∞ M]
    (σ : SmoothTwoForm I M) (H : ℝ → M → ℝ) {γ γ₀ : ℝ → M} {u : ℝ × ℝ → M}
    (hu : IsSmoothCylinder I γ γ₀ u) :
    cappedLoopAction σ.val H γ (u ∘ Prod.map (fun s ↦ 1 - s) id) = -cylinderAction σ.val H u := by
  rw [cappedLoopAction_def, SmoothTwoForm.cylinderAction_eq_of_isSmoothCylinder hu,
    rectangleIntegral_comp_prodMap_one_sub (σ.isSmoothForm.of_le (by simp))
      (hu.contMDiff.of_le (by simp))]
  ring


/-- For an exact form $`d\theta`, the capped action of a loop {lean}`γ` with any disc is
$`\int_\gamma \theta + \int_0^1 H(t, \gamma(t))\, dt`, by Green's formula: the line integral along
the centre of the disc vanishes. -/
theorem cappedLoopAction_mextDeriv [IsManifold I 2 M] {θ : RoughForm I M ℝ 1}
    (hθ : IsSmoothForm I 1 θ) (H : ℝ → M → ℝ) {D : ℝ × ℝ → M} {γ : ℝ → M} {x : M}
    (hD : IsLoopCylinder I D (fun _ ↦ x) γ) :
    cappedLoopAction (mextDeriv θ) H γ D = pathIntegral θ γ 0 1 + ∫ t in 0..1, H t (γ t) := by
  rw [cappedLoopAction_def, hD.rectangleIntegral_mextDeriv hθ, pathIntegral_const_curve,
    sub_zero]

/-- *Homotopy invariance of the capped action.* Let {lean}`ω` be a closed $`C^1` two-form and
$`\Phi : (\mathbb{R} \times \mathbb{R}) \times \mathbb{R} \to M` a $`C^2` homotopy of maps
$`\Phi(\cdot, c)` of the unit square, through maps that collapse the edge $`s = 0` to a point, keep
the edge $`s = 1` fixed and agree on the edges $`t = 0` and $`t = 1`. For instance {lean}`Φ` is a
homotopy of discs of {lean}`γ`, relative to {lean}`γ` but with a moving centre. Then the capped
actions of {lean}`γ` with the discs $`\Phi(\cdot, 0)` and $`\Phi(\cdot, 1)` agree. -/
theorem cappedLoopAction_eq_of_homotopy [IsManifold I 2 M] {ω : RoughForm I M ℝ 2}
    (hω : IsSmoothForm I 1 ω) (hdω : mextDeriv ω = 0) (H : ℝ → M → ℝ) (γ : ℝ → M)
    {Φ : (ℝ × ℝ) × ℝ → M} (hΦ : ContMDiff 𝓘(ℝ, (ℝ × ℝ) × ℝ) I 2 Φ)
    (hcentre : ∀ t ∈ Icc (0 : ℝ) 1, ∀ c ∈ Icc (0 : ℝ) 1, Φ ((0, t), c) = Φ ((0, 0), c))
    (hloop : ∀ t ∈ Icc (0 : ℝ) 1, ∀ c ∈ Icc (0 : ℝ) 1, Φ ((1, t), c) = Φ ((1, t), 0))
    (hper : ∀ s ∈ Icc (0 : ℝ) 1, ∀ c ∈ Icc (0 : ℝ) 1, Φ ((s, 1), c) = Φ ((s, 0), c)) :
    cappedLoopAction ω H γ (fun z ↦ Φ (z, 1)) = cappedLoopAction ω H γ (fun z ↦ Φ (z, 0)) := by
  have h01 : [[(0 : ℝ), 1]] = Icc 0 1 := uIcc_of_le zero_le_one
  rw [cappedLoopAction_def, cappedLoopAction_def,
    rectangleIntegral_eq_of_homotopy hω hdω hΦ (a := (0, 0)) (b := (1, 1))
      (Or.inr (by simpa only [h01] using hcentre)) (Or.inl (by simpa only [h01] using hloop))
      (by simpa only [h01] using hper)]

end TauCeti
