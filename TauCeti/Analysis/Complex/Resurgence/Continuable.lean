/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Conformal.Continuation.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import scripts.DocRoles

set_option doc.verso true

/-!
# Continuable germs

A function $`\phi : \mathbb{C} \to \mathbb{C}` is $`\Omega`-continuable
({forward}`TauCeti.IsOmegaContinuable`), for a set $`\Omega \subseteq \mathbb{C}` of singular
points, when it is holomorphic on a disc $`|\xi| < r` that meets $`\Omega` at most in $`0` and its
germ continues analytically ({name}`TauCeti.ContinuesAlong`) along every continuous path
$`c : [0, 1] \to \mathbb{C} \setminus \Omega` that starts in that disc. When $`\Omega` is closed and discrete, these are the
germs of resurgence theory: the Borel transforms of $`\Omega`-resurgent series. The definition
itself puts no condition on $`\Omega`; for a general $`\Omega`, an $`\Omega`-continuable germ may
have a natural boundary contained in $`\Omega`.

Continuability depends only on the germ at $`0` ({forward}`TauCeti.isOmegaContinuable_congr`). If
some disc about $`0` meets $`\Omega` at most in $`0`, then a function holomorphic on an open set
containing $`\mathbb{C} \setminus \Omega` and $`0` is $`\Omega`-continuable
({forward}`TauCeti.IsOmegaContinuable.of_differentiableOn`); for instance $`1/(1 - \xi)` is
{lean}`({1} : Set ℂ)`-continuable. Enlarging $`\Omega` keeps a germ continuable, provided the larger set still
leaves a punctured disc about $`0` free ({forward}`TauCeti.IsOmegaContinuable.mono`).

## Main definitions

* {forward}`TauCeti.IsOmegaContinuable`: $`\Omega`-continuability of a germ at $`0`.

## Main results

* {forward}`TauCeti.IsOmegaContinuable.of_differentiableOn`: if some disc about $`0` meets $`\Omega`
  at most in $`0`, then a function holomorphic on an open set containing both $`\mathbb{C} \setminus \Omega` and $`0` is
  $`\Omega`-continuable.
* {forward}`TauCeti.isOmegaContinuable_congr`, {forward}`TauCeti.IsOmegaContinuable.congr`:
  invariance under equality near $`0`.
* {forward}`TauCeti.IsOmegaContinuable.mono`: monotonicity in $`\Omega`.

## References

* E. Delabaere, *Divergent Series, Summability and Resurgence III: Resurgent Methods and the First
  Painlevé Equation*, Lecture Notes in Mathematics 2155, Springer, 2016, Definition 3.7, p. 39.
-/

public section

open Metric Set unitInterval
open scoped Topology

namespace TauCeti

/-- {lean}`ϕ` is {lean}`Ω`-continuable: holomorphic on a disc about $`0` that meets {lean}`Ω` at
most in $`0`, and continuable ({name}`TauCeti.ContinuesAlong`) along every path in $`\mathbb{C} \setminus \Omega` that
starts in that disc (Delabaere, Definition 3.7). -/
def IsOmegaContinuable (Ω : Set ℂ) (ϕ : ℂ → ℂ) : Prop :=
  ∃ r > (0 : ℝ), Disjoint (Metric.ball (0 : ℂ) r) (Ω \ {0}) ∧
    DifferentiableOn ℂ ϕ (Metric.ball 0 r) ∧
    ∀ c : unitInterval → ℂ, Continuous c → c 0 ∈ Metric.ball (0 : ℂ) r → (∀ t, c t ∉ Ω) →
      TauCeti.ContinuesAlong ϕ c

/-- The defining property of {name}`TauCeti.IsOmegaContinuable`. -/
theorem isOmegaContinuable_iff {Ω : Set ℂ} {ϕ : ℂ → ℂ} :
    IsOmegaContinuable Ω ϕ ↔ ∃ r > (0 : ℝ), Disjoint (ball (0 : ℂ) r) (Ω \ {0}) ∧
      DifferentiableOn ℂ ϕ (ball 0 r) ∧
      ∀ c : I → ℂ, Continuous c → c 0 ∈ ball (0 : ℂ) r → (∀ t, c t ∉ Ω) → ContinuesAlong ϕ c :=
  (Iff.rfl)

namespace IsOmegaContinuable

variable {Ω Ω' U : Set ℂ} {ϕ ψ : ℂ → ℂ}

/-- A function holomorphic on an open set {lean}`U` that contains $`\mathbb{C} \setminus \Omega` and $`0` is
{lean}`Ω`-continuable if some disc $`|\xi| < r` meets {lean}`Ω` at most in $`0`: along a path in
$`\mathbb{C} \setminus \Omega \subseteq U` it continues as itself. -/
theorem of_differentiableOn {r : ℝ} (hU : IsOpen U) (hϕ : DifferentiableOn ℂ ϕ U)
    (hΩU : Ωᶜ ⊆ U) (h0 : (0 : ℂ) ∈ U) (hr : 0 < r)
    (hdisj : Disjoint (ball (0 : ℂ) r) (Ω \ {0})) : IsOmegaContinuable Ω ϕ := by
  have hrU : ball 0 r ⊆ U := fun x hx ↦ by
    by_cases hx0 : x = 0
    · exact hx0 ▸ h0
    · exact hΩU fun hxΩ ↦ disjoint_left.1 hdisj hx ⟨hxΩ, hx0⟩
  exact ⟨r, hr, hdisj, hϕ.mono hrU, fun _ hc _ hcΩ ↦
    ContinuesAlong.of_differentiableOn hU hϕ hc fun t ↦ hΩU (hcΩ t)⟩

/-- *Monotonicity in {lean}`Ω`.* An {lean}`Ω`-continuable germ is {lean}`Ω'`-continuable for every
$`\Omega' \supseteq \Omega` that leaves some punctured disc $`0 < |\xi| < r'` free. -/
theorem mono (h : IsOmegaContinuable Ω ϕ) (hΩ : Ω ⊆ Ω') {r' : ℝ} (hr' : 0 < r')
    (hdisj : Disjoint (ball (0 : ℂ) r') (Ω' \ {0})) : IsOmegaContinuable Ω' ϕ := by
  obtain ⟨r, hr, -, hd, hc⟩ := h
  have hsub : ball (0 : ℂ) (min r r') ⊆ ball 0 r := ball_subset_ball (min_le_left _ _)
  exact ⟨min r r', lt_min hr hr', hdisj.mono_left (ball_subset_ball (min_le_right _ _)),
    hd.mono hsub, fun c hcc hc0 hcΩ ↦ hc c hcc (hsub hc0) fun t ht ↦ hcΩ t (hΩ ht)⟩

/-- An {lean}`Ω`-continuable germ is holomorphic on a disc about $`0`. -/
theorem exists_differentiableOn_ball (h : IsOmegaContinuable Ω ϕ) :
    ∃ r > (0 : ℝ), DifferentiableOn ℂ ϕ (ball 0 r) :=
  let ⟨r, hr, _, hd, _⟩ := h
  ⟨r, hr, hd⟩

/-- An {lean}`Ω`-continuable germ is analytic at $`0`. -/
theorem analyticAt_zero (h : IsOmegaContinuable Ω ϕ) : AnalyticAt ℂ ϕ 0 :=
  let ⟨_, hr, _, hd, _⟩ := h
  hd.analyticOnNhd isOpen_ball 0 (mem_ball_self hr)

/-- {lean}`Ω`-continuability passes to a function with the same germ at $`0`. -/
theorem congr (hϕ : IsOmegaContinuable Ω ϕ) (h : ϕ =ᶠ[𝓝 0] ψ) : IsOmegaContinuable Ω ψ := by
  obtain ⟨r, hr, hdisj, hd, hc⟩ := hϕ
  obtain ⟨ε, hε, hball⟩ := eventually_nhds_iff_ball.1 h
  have hsub : ball (0 : ℂ) (min r ε) ⊆ ball 0 r := ball_subset_ball (min_le_left _ _)
  have heq : EqOn ϕ ψ (ball 0 (min r ε)) := fun x hx ↦
    hball x (ball_subset_ball (min_le_right _ _) hx)
  exact ⟨min r ε, lt_min hr hε, hdisj.mono_left hsub, (hd.mono hsub).congr heq.symm,
    fun c hcc hc0 hcΩ ↦ (hc c hcc (hsub hc0) hcΩ).congr
      (heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hc0))⟩

end IsOmegaContinuable

/-- {lean}`Ω`-continuability is a property of the germ at $`0`. -/
theorem isOmegaContinuable_congr {Ω : Set ℂ} {ϕ ψ : ℂ → ℂ} (h : ϕ =ᶠ[𝓝 0] ψ) :
    IsOmegaContinuable Ω ϕ ↔ IsOmegaContinuable Ω ψ :=
  ⟨fun hϕ ↦ hϕ.congr h, fun hψ ↦ hψ.congr h.symm⟩

end TauCeti
