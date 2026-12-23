/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Order.Interval.Set.OrdConnected
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Calculus.IntervalIntegral.Inverse
import TauCeti.Order.Monotone.InvFunOn
import scripts.DocRoles

set_option doc.verso true

/-!
# The reparametrization equation $`\varphi'' + f(\varphi) \varphi'^2 = 0`

Let $`f` be continuous on an open interval $`s \subseteq \mathbb{R}`. This file solves the
autonomous second-order equation

$`\varphi'' + f(\varphi) \varphi'^2 = 0`

by an increasing change of parameter $`\varphi` from an open interval $`u` onto $`s`.

This is the equation a change of parameter must satisfy to turn a curve with acceleration
$`D_t \gamma' = f \gamma'` into one with zero acceleration: by the chain rule
$`D_t (\gamma \circ \varphi)' = (\varphi'' + f(\varphi) \varphi'^2) \gamma'(\varphi)`. So it turns a
pregeodesic of a connection into a geodesic.

The solution is explicit. Writing $`w = \exp(\int f)` for a primitive of $`f` exponentiated, the
function $`\tau = \int w` is strictly increasing on $`s` with derivative $`w > 0`, and $`\varphi` is
its inverse on $`u = \tau '' s`. Then $`\varphi' = 1 / w(\varphi)` and
$`\varphi'' = -f(\varphi) w(\varphi) \varphi' / w(\varphi)^2 = -f(\varphi) \varphi'^2`. No existence
theorem for differential equations is used, and $`f` need only be continuous.

## Main results

* {forward}`TauCeti.exists_strictMonoOn_deriv_deriv_add_mul_deriv_sq_eq_zero`: an increasing $`C^2`
  solution $`\varphi` of $`\varphi'' + f(\varphi) \varphi'^2 = 0` with positive derivative, mapping
  an open interval onto $`s`.
-/

public section

open Filter Set Topology intervalIntegral

namespace TauCeti

variable {f : ℝ → ℝ} {s : Set ℝ}

/-- The second stage of the solution: if $`\varphi' = 1 / w(\varphi)` on an open set {lean}`u` which
{lean}`φ` maps into {lean}`s`, where {lean}`w` is positive on {lean}`s` with $`w' = w f` there and
{lean}`f` is continuous on {lean}`s`, then {lean}`φ` is $`C^2` on {lean}`u` and solves
$`\varphi'' + f(\varphi) \varphi'^2 = 0` there. -/
private theorem contDiffOn_two_and_deriv_deriv_add_mul_deriv_sq_eq_zero {φ w : ℝ → ℝ}
    {u : Set ℝ} (hf : ContinuousOn f s) (hw : ∀ t ∈ s, HasDerivAt w (w t * f t) t)
    (hwpos : ∀ t ∈ s, 0 < w t) (hu : IsOpen u) (hmaps : MapsTo φ u s)
    (hφ : ∀ y ∈ u, HasDerivAt φ (w (φ y))⁻¹ y) :
    ContDiffOn ℝ 2 φ u ∧ ∀ t ∈ u, deriv (deriv φ) t + f (φ t) * deriv φ t ^ 2 = 0 := by
  have hwcont : ContinuousOn w s := fun t ht ↦ (hw t ht).continuousAt.continuousWithinAt
  have hφcont : ContinuousOn φ u := fun y hy ↦ (hφ y hy).continuousAt.continuousWithinAt
  have hderiv : EqOn (deriv φ) (fun y ↦ (w (φ y))⁻¹) u := fun y hy ↦ (hφ y hy).deriv
  -- The derivative `1 / w(φ)` of `φ` has derivative `-f(φ) / w(φ)²`.
  have hφ' (y : ℝ) (hy : y ∈ u) :
      HasDerivAt (fun y ↦ (w (φ y))⁻¹) (-f (φ y) * (w (φ y))⁻¹ ^ 2) y := by
    have hwφ : HasDerivAt (fun y ↦ (w (φ y))⁻¹)
        (-(w (φ y) * f (φ y) * (w (φ y))⁻¹) / w (φ y) ^ 2) y :=
      ((hw (φ y) (hmaps hy)).comp y (hφ y hy)).inv (hwpos _ (hmaps hy)).ne'
    convert hwφ using 1
    field_simp
  refine ⟨?_, fun y hy ↦ ?_⟩
  · -- `φ` is `C²` since `φ'` is `C¹`: its derivative `-f(φ) / w(φ)²` is continuous.
    have hC1 : ContDiffOn ℝ 1 (fun y ↦ (w (φ y))⁻¹) u := by
      refine (contDiffOn_succ_iff_deriv_of_isOpen (n := 0) hu).2
        ⟨fun y hy ↦ (hφ' y hy).differentiableAt.differentiableWithinAt, by simp, ?_⟩
      refine contDiffOn_zero.2 (ContinuousOn.congr ?_ fun y hy ↦ (hφ' y hy).deriv)
      exact ((hf.comp hφcont hmaps).neg).mul
        (((hwcont.comp hφcont hmaps).inv₀ fun y hy ↦ (hwpos _ (hmaps hy)).ne').pow 2)
    exact (contDiffOn_succ_iff_deriv_of_isOpen (n := 1) hu).2
      ⟨fun y hy ↦ (hφ y hy).differentiableAt.differentiableWithinAt, by simp,
        hC1.congr hderiv⟩
  · rw [(hderiv.eventuallyEq_of_mem (hu.mem_nhds hy)).deriv_eq, (hφ' y hy).deriv, hderiv hy]
    ring

/-- *Solving the reparametrization equation.* For {lean}`f` continuous on an open interval
{lean}`s`, there is an open interval $`u` and a function $`\varphi`, strictly increasing and $`C^2`
on $`u` with positive derivative, mapping $`u` onto {lean}`s` and solving
$`\varphi'' + f(\varphi) \varphi'^2 = 0` on $`u`. -/
theorem exists_strictMonoOn_deriv_deriv_add_mul_deriv_sq_eq_zero (hs : IsOpen s)
    (hs' : s.OrdConnected) (hf : ContinuousOn f s) :
    ∃ φ : ℝ → ℝ, ∃ u : Set ℝ, IsOpen u ∧ u.OrdConnected ∧ StrictMonoOn φ u ∧ φ '' u = s ∧
      ContDiffOn ℝ 2 φ u ∧ (∀ t ∈ u, 0 < deriv φ t) ∧
      ∀ t ∈ u, deriv (deriv φ) t + f (φ t) * deriv φ t ^ 2 = 0 := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨t₀, ht₀⟩
  · exact ⟨id, ∅, isOpen_empty, ordConnected_empty, fun _ h ↦ h.elim, image_empty _,
      contDiffOn_empty, fun _ h ↦ h.elim, fun _ h ↦ h.elim⟩
  -- The weight `w = exp (∫ f)` is positive with `w' = w f`, and `τ = ∫ w` has `τ' = w`.
  set w : ℝ → ℝ := fun t ↦ Real.exp (∫ r in t₀..t, f r)
  have hw (t : ℝ) (ht : t ∈ s) : HasDerivAt w (w t * f t) t :=
    (TauCeti.intervalIntegral.hasDerivAt_primitive hf hs hs' ht₀ ht).exp
  have hwpos (t : ℝ) : 0 < w t := Real.exp_pos _
  have hwcont : ContinuousOn w s := fun t ht ↦ (hw t ht).continuousAt.continuousWithinAt
  set τ : ℝ → ℝ := fun t ↦ ∫ r in t₀..t, w r
  have hτmono : StrictMonoOn τ s :=
    TauCeti.intervalIntegral.strictMonoOn_primitive hwcont hs hs' ht₀ (fun t _ ↦ hwpos t)
  -- `φ` is the inverse of `τ` on `u = τ '' s`, with derivative `1 / w(φ)`.
  set φ : ℝ → ℝ := Function.invFunOn τ s
  set u : Set ℝ := τ '' s
  have hinv : LeftInvOn φ τ s := hτmono.injOn.leftInvOn_invFunOn
  have hmaps : MapsTo φ u s := by
    rintro _ ⟨x, hx, rfl⟩
    rwa [hinv hx]
  have hu : IsOpen u :=
    TauCeti.intervalIntegral.isOpen_image_primitive hwcont hs hs' ht₀ (fun t _ ↦ hwpos t)
  have hφ (y : ℝ) (hy : y ∈ u) : HasDerivAt φ (w (φ y))⁻¹ y := by
    obtain ⟨x, hx, rfl⟩ := hy
    rw [hinv hx]
    exact TauCeti.intervalIntegral.hasDerivAt_invFunOn_primitive hwcont hs hs' ht₀ hx
      (fun t _ ↦ hwpos t)
  obtain ⟨hC2, hode⟩ := contDiffOn_two_and_deriv_deriv_add_mul_deriv_sq_eq_zero hf hw
    (fun t _ ↦ hwpos t) hu hmaps hφ
  refine ⟨φ, u, hu, TauCeti.intervalIntegral.ordConnected_image_primitive hwcont hs hs' ht₀,
    hτmono.invFunOn,
    hinv.image_image, hC2, fun y hy ↦ ?_, hode⟩
  rw [(hφ y hy).deriv]
  exact inv_pos.2 (hwpos _)

end TauCeti
