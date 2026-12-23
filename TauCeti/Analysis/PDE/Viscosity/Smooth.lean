/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Semicontinuity.Defs
public import TauCeti.Analysis.PDE.Viscosity.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import TauCeti.Analysis.Calculus.FrechetSubdifferential.ContDiff
import Mathlib.Topology.Semicontinuity.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Smooth test functions for viscosity solutions

On a finite-dimensional real normed space $`V`, the viscosity subsolutions of $`F(x, u, Du) = 0` in
an open set $`\Omega` among the functions $`u` upper semicontinuous on $`\Omega` are already
detected by test functions $`\varphi` that are $`C^{\infty}` on $`V` and touch $`u` from above at
$`x_0` with a strict local maximum of $`u - \varphi`, provided $`F` is lower semicontinuous;
symmetrically for supersolutions, lower semicontinuous $`u` and upper semicontinuous $`F`.

By the differential form, it suffices to show $`F(x_0, u(x_0), p) \le 0` for $`p \in D^+u(x_0)`. On
a small closed Euclidean ball $`K` around $`x_0`, the function $`u` lies below
$`u(x_0) + p(z - x_0) + \eta |z - x_0|`, so subtracting the paraboloid
$`\psi(z) = p(z - x_0) + (2\eta / r) |z - x_0|^2` makes $`u - \psi` smaller on the boundary sphere
than at the centre. A maximum point $`y` of the upper semicontinuous function $`u - \psi` on the
compact set $`K` is therefore interior, and $`\psi + |z - y|^2`, shifted by a constant, is a
$`C^{\infty}` function touching $`u` strictly from above at $`y`, with derivative within
$`4 \|\operatorname{toEuclidean}\| \eta` (with {name}`toEuclidean`) of $`p`. As $`\eta` and the
radius tend to $`0`, the points $`(y, u(y), D\varphi(y))` tend to $`(x_0, u(x_0), p)`, and lower
semicontinuity of $`F` passes the inequality to the limit.

## Main statements

* {forward}`TauCeti.isViscositySubsolution_iff_forall_contDiff_infty` and
  {forward}`TauCeti.isViscositySupersolution_iff_forall_contDiff_infty`: $`C^{\infty}` test
  functions on $`V` with strict contact give the same subsolutions among upper semicontinuous
  functions, and the same supersolutions among lower semicontinuous functions.

Adapted from PDEAtlas (https://github.com/lean-dojo/PDEAtlas, commit [69b65dd][PDEAtlas-69b65dd],
Apache-2.0): the source's lemma on existence of smooth upper contacts and the source's lemma
deducing a nonpositive value from smooth upper contacts in
[PDE/Analysis/Calculus/SmoothContact.lean][SmoothContact], applied in
[PDE/Hyperbolic/HamiltonJacobi/Viscosity/SmoothTests.lean][SmoothTests].

## References

* M. G. Crandall, L. C. Evans, P.-L. Lions, *Some properties of viscosity solutions of
  Hamilton–Jacobi equations*, Trans. Amer. Math. Soc. 282 (1984), §1.
* L. C. Evans, _Partial Differential Equations_, 2nd ed., AMS, 2010, §10.1.

[PDEAtlas-69b65dd]: https://github.com/lean-dojo/PDEAtlas/tree/69b65dd04186182aa355898ce14a82f2ba3a8834
[SmoothContact]: https://github.com/lean-dojo/PDEAtlas/blob/69b65dd04186182aa355898ce14a82f2ba3a8834/PDE/Analysis/Calculus/SmoothContact.lean
[SmoothTests]: https://github.com/lean-dojo/PDEAtlas/blob/69b65dd04186182aa355898ce14a82f2ba3a8834/PDE/Hyperbolic/HamiltonJacobi/Viscosity/SmoothTests.lean
-/

public section

namespace TauCeti

open Filter Set
open scoped Topology ContDiff

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {F : V → ℝ → (V →L[ℝ] ℝ) → ℝ} {Ω : Set V} {u : V → ℝ}

/-- *$`C^{\infty}` test functions for subsolutions*: on a finite-dimensional space, for {lean}`Ω`
open, {lean}`u` upper semicontinuous on {lean}`Ω` and {lean}`F` lower semicontinuous on
$`\Omega \times \mathbb{R} \times V^*`, the function {lean}`u` is a viscosity subsolution of
$`F = 0` in {lean}`Ω` exactly when $`F(x_0, u(x_0), D\varphi(x_0)) \le 0` for every
$`x_0 \in \Omega` and every $`\varphi` of class $`C^{\infty}` on {lean}`V` with
$`\varphi x_0 = u x_0` and $`u x < \varphi x` for $`x \ne x_0` near $`x_0`. -/
theorem isViscositySubsolution_iff_forall_contDiff_infty (hΩ : IsOpen Ω)
    (hu : UpperSemicontinuousOn u Ω)
    (hF : LowerSemicontinuousOn (fun q : V × ℝ × (V →L[ℝ] ℝ) ↦ F q.1 q.2.1 q.2.2) (Ω ×ˢ univ)) :
    IsViscositySubsolution F Ω u ↔
      ∀ ⦃x₀⦄, x₀ ∈ Ω → ∀ ⦃φ : V → ℝ⦄, ContDiff ℝ ∞ φ → φ x₀ = u x₀ →
        (∀ᶠ x in 𝓝[≠] x₀, u x < φ x) → F x₀ (u x₀) (fderiv ℝ φ x₀) ≤ 0 := by
  refine ⟨fun h _ hx₀ _ hφ hφu hlt ↦ isViscositySubsolution_iff_forall_contDiff.1 h hx₀
    (hφ.of_le (by exact_mod_cast le_top)) hφu hlt, fun h ↦ ?_⟩
  refine (isViscositySubsolution_iff_forall_mem_frechetSuperdifferential F Ω u).2
    fun x₀ hx₀ p hp ↦ not_lt.1 fun hpos ↦ ?_
  -- `F` stays positive near `(x₀, u x₀, p)`.
  have hev := hF (x₀, u x₀, p) ⟨hx₀, mem_univ _⟩ 0 hpos
  rw [nhdsWithin_eq_nhds.2 ((hΩ.prod isOpen_univ).mem_nhds ⟨hx₀, mem_univ _⟩)] at hev
  obtain ⟨δ, hδ, hδF⟩ := Metric.eventually_nhds_iff.1 hev
  obtain ⟨y, hyΩ, hyd, huy, φ, hφ, hφu, hlt, hφp⟩ :=
    exists_contDiff_infty_upper_contact hΩ hu hx₀ hp hδ
  have hpos' : 0 < F y (u y) (fderiv ℝ φ y) := hδF (y := (y, u y, fderiv ℝ φ y)) <| by
    rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, dist_eq_norm (fderiv ℝ φ y)]
    exact max_lt hyd (max_lt huy hφp)
  exact (h hyΩ hφ hφu hlt).not_gt hpos'

/-- *$`C^{\infty}` test functions for supersolutions*: on a finite-dimensional space, for {lean}`Ω`
open, {lean}`u` lower semicontinuous on {lean}`Ω` and {lean}`F` upper semicontinuous on
$`\Omega \times \mathbb{R} \times V^*`, the function {lean}`u` is a viscosity supersolution of
$`F = 0` in {lean}`Ω` exactly when $`0 \le F(x_0, u(x_0), D\varphi(x_0))` for every
$`x_0 \in \Omega` and every $`\varphi` of class $`C^{\infty}` on {lean}`V` with
$`\varphi x_0 = u x_0` and $`\varphi x < u x` for $`x \ne x_0` near $`x_0`. -/
theorem isViscositySupersolution_iff_forall_contDiff_infty (hΩ : IsOpen Ω)
    (hu : LowerSemicontinuousOn u Ω)
    (hF : UpperSemicontinuousOn (fun q : V × ℝ × (V →L[ℝ] ℝ) ↦ F q.1 q.2.1 q.2.2) (Ω ×ˢ univ)) :
    IsViscositySupersolution F Ω u ↔
      ∀ ⦃x₀⦄, x₀ ∈ Ω → ∀ ⦃φ : V → ℝ⦄, ContDiff ℝ ∞ φ → φ x₀ = u x₀ →
        (∀ᶠ x in 𝓝[≠] x₀, φ x < u x) → 0 ≤ F x₀ (u x₀) (fderiv ℝ φ x₀) := by
  refine ⟨fun h _ hx₀ _ hφ hφu hlt ↦ isViscositySupersolution_iff_forall_contDiff.1 h hx₀
    (hφ.of_le (by exact_mod_cast le_top)) hφu hlt, fun h ↦ ?_⟩
  apply isViscositySubsolution_neg_iff.1
  have hflip : Continuous (fun q : V × ℝ × (V →L[ℝ] ℝ) ↦ (q.1, -q.2.1, -q.2.2)) := by
    fun_prop
  have hG : LowerSemicontinuousOn (fun q : V × ℝ × (V →L[ℝ] ℝ) ↦ -F q.1 (-q.2.1) (-q.2.2))
      (Ω ×ˢ univ) := hF.neg.comp hflip.continuousOn fun _ hq ↦ ⟨hq.1, mem_univ _⟩
  apply (isViscositySubsolution_iff_forall_contDiff_infty (F := fun x r P ↦ -F x (-r) (-P))
    hΩ hu.neg hG).2
  intro x₀ hx₀ φ hφ hφu hlt
  have htest := h hx₀ hφ.neg (by simpa using congrArg Neg.neg hφu)
    (hlt.mono fun _ hy ↦ neg_lt.1 hy)
  simpa only [Pi.neg_apply, neg_neg, fderiv_fun_neg, neg_nonpos] using htest

end TauCeti
