/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Bott.PseudoGradient
public import TauCeti.Geometry.Manifold.Morse.Lemma
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import scripts.DocRoles

set_option doc.verso true

/-!
# Pseudo-gradient fields adapted to a Morse function

Let $`f` be a real function on a boundaryless smooth manifold $`M` modelled on a
finite-dimensional real normed space $`E`. A vector field $`X` on $`M` is a
*pseudo-gradient field adapted to $`f`* when

* $`X` is smooth;
* $`f` strictly decreases along $`X` away from the critical points: $`\operatorname{df}(X) < 0`
  wherever $`df \ne 0`;
* near each critical point $`x` there is a Morse chart ({name}`TauCeti.MorseChart`) in which $`X` is
  the negative gradient of the quadratic normal form: if $`f = f x + (1/2) \Sigma_i w_i z_i^2` in
  the coordinates $`z = L(\psi(y))`, then $`X` reads $`z \mapsto (-w_i z_i)_i`.

Smoothness of $`f` is not part of the definition: the Morse chart condition already forces $`f` to
be a nondegenerate quadratic form near each critical point, and differentiability of $`f` follows
from the definition
({name (scope := "TauCeti.Geometry.Manifold.Morse.PseudoGradient.Existence")}`TauCeti.IsAdaptedPseudoGradient.mdifferentiable`
in {module -checked}`TauCeti.Geometry.Manifold.Morse.PseudoGradient.Existence`).

This is the class of vector fields with which Audin and Damian build Morse homology. Near a
critical point the flow of an adapted pseudo-gradient is linear in the Morse chart, so its local
stable and unstable sets are exactly the coordinate planes, and the remaining analysis is global.

A Morse chart is a Morse–Bott chart all of whose weights are nonzero, so an adapted pseudo-gradient
is adapted in the Morse–Bott sense
({forward}`TauCeti.IsAdaptedPseudoGradient.isBottAdaptedPseudoGradient`), and its basic properties
are those of {name}`TauCeti.IsBottAdaptedPseudoGradient`.

## Main declarations

* {forward}`TauCeti.IsAdaptedPseudoGradient`: the definition. The condition
  $`\operatorname{df}(X) < 0` is stated with Mathlib's {name}`mvfderiv`, the differential of a real
  function read in $`\mathbb{R}`.
* {forward}`TauCeti.IsAdaptedPseudoGradient.isBottAdaptedPseudoGradient`: an adapted pseudo-gradient
  is adapted in the Morse–Bott sense.
* {forward}`TauCeti.IsAdaptedPseudoGradient.mvfderiv_apply_nonpos`: $`df(X) \le 0` everywhere.
* {forward}`TauCeti.IsAdaptedPseudoGradient.eq_zero_iff`: the zeros of an adapted pseudo-gradient
  are exactly the critical points of $`f`.
* {forward}`TauCeti.MorseChart.coord_mfderiv_neg`: in the negated Morse chart, $`-X` is the linear
  field.
* {forward}`TauCeti.IsAdaptedPseudoGradient.neg`: $`-X` is a pseudo-gradient adapted to $`-f`.
* {forward}`TauCeti.IsAdaptedPseudoGradient.strictAnti_comp`: $`f` is strictly antitone along an
  integral curve that never meets a critical point.

## References

* M. Audin and M. Damian, _Morse Theory and Floer Homology_, Springer Universitext, 2014,
  Definition 2.2.1 (pseudo-gradient fields) and Section 2.2.
* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, Section 6.2 (Morse–Bott functions and their gradient flows).
-/

public section

open Function Set
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {γ : ℝ → M}

/-- A vector field {lean}`X` is a *pseudo-gradient field adapted to {lean}`f`* when it is smooth,
{lean}`f` strictly decreases along it away from the critical points ($`d f_x(X(x)) < 0`, with the
differential read in $`\mathbb{R}` through {name}`mvfderiv`), and near each critical point there is
a Morse chart in which it is the negative gradient $`z \mapsto (-w_i z_i)_i` of the quadratic normal
form $`(1/2) \Sigma_i w_i z_i^2`. -/
structure IsAdaptedPseudoGradient (f : M → ℝ) (X : (x : M) → TangentSpace 𝓘(ℝ, E) x) : Prop where
  contMDiff : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
    (fun x ↦ (⟨x, X x⟩ : TangentBundle 𝓘(ℝ, E) M))
  mvfderiv_apply_lt_zero : ∀ x, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f x ≠ 0 → mvfderiv 𝓘(ℝ, E) f x (X x) < 0
  exists_morseChart : ∀ x, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f x = 0 →
    ∃ φ : MorseChart E f x, ∀ y ∈ φ.toChart.source,
      φ.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart y (X y)) =
        fun i ↦ -(φ.weight i * φ.coord (φ.toChart y) i)

omit [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- In a Morse chart for {lean}`f` in which {lean}`X` is the linear field $`z \mapsto (-w_i z_i)_i`,
the reversed field $`-X` is the linear field of the negated Morse chart for $`-f`. -/
theorem MorseChart.coord_mfderiv_neg {x : M} (φ : MorseChart E f x)
    (hφ : ∀ y ∈ φ.toChart.source, φ.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart y (X y)) =
      fun i ↦ -(φ.weight i * φ.coord (φ.toChart y) i))
    (h : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f x) :
    ∀ y ∈ (φ.neg h).toChart.source,
      (φ.neg h).coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ.neg h).toChart y ((-X) y)) =
        fun i ↦ -((φ.neg h).weight i * (φ.neg h).coord ((φ.neg h).toChart y) i) := by
  rw [MorseChart.toMorseBottChart_neg]
  exact φ.toMorseBottChart.coord_mfderiv_neg hφ

namespace IsAdaptedPseudoGradient

/-- *Morse pseudo-gradients are Morse–Bott pseudo-gradients.* A pseudo-gradient adapted to
{lean}`f`, linear in a Morse chart at each critical point, is adapted to {lean}`f` in the Morse–Bott
sense: a Morse chart is a Morse–Bott chart all of whose weights are nonzero. -/
theorem isBottAdaptedPseudoGradient (hX : IsAdaptedPseudoGradient f X) :
    IsBottAdaptedPseudoGradient f X where
  contMDiff := hX.contMDiff
  mvfderiv_apply_lt_zero := hX.mvfderiv_apply_lt_zero
  exists_morseBottChart y hy :=
    let ⟨φ, hφ⟩ := hX.exists_morseChart y hy
    ⟨φ.toMorseBottChart, hφ⟩

/-- {lean}`f` does not increase along an adapted pseudo-gradient: $`d f_x(X(x)) \le 0` everywhere.
-/
theorem mvfderiv_apply_nonpos (hX : IsAdaptedPseudoGradient f X) (x : M) :
    mvfderiv 𝓘(ℝ, E) f x (X x) ≤ 0 :=
  hX.isBottAdaptedPseudoGradient.mvfderiv_apply_nonpos x

/-- An adapted pseudo-gradient does not vanish at a regular point of {lean}`f`. -/
theorem ne_zero_of_mfderiv_ne_zero (hX : IsAdaptedPseudoGradient f X) {x : M}
    (hx : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f x ≠ 0) : X x ≠ 0 :=
  hX.isBottAdaptedPseudoGradient.ne_zero_of_mfderiv_ne_zero hx

/-- An adapted pseudo-gradient vanishes at every critical point of {lean}`f`: in the Morse chart it
is the linear field $`z \mapsto (-w_i z_i)_i`, which vanishes at the centre. -/
theorem eq_zero_of_mfderiv_eq_zero (hX : IsAdaptedPseudoGradient f X) {x : M}
    (hx : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f x = 0) : X x = 0 :=
  hX.isBottAdaptedPseudoGradient.eq_zero_of_mfderiv_eq_zero hx

/-- *The zeros of an adapted pseudo-gradient are the critical points of {lean}`f`.* -/
theorem eq_zero_iff (hX : IsAdaptedPseudoGradient f X) {x : M} :
    X x = 0 ↔ mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f x = 0 :=
  hX.isBottAdaptedPseudoGradient.eq_zero_iff

/-- *{lean}`f` is smooth at its critical points*, being smooth on the Morse chart at each of them.
-/
theorem contMDiffAt_of_mfderiv_eq_zero (hX : IsAdaptedPseudoGradient f X) {x : M}
    (hx : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f x = 0) : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) ∞ f x :=
  let ⟨φ, _⟩ := hX.exists_morseChart x hx
  φ.contMDiffAt φ.mem_source

/-- *{lean}`f` is strictly antitone along an integral curve of an adapted pseudo-gradient* that
never meets a critical point. Differentiability of {lean}`f` along the curve is automatic, since
{name}`mfderiv` vanishes where {lean}`f` is not differentiable. -/
theorem strictAnti_comp (hX : IsAdaptedPseudoGradient f X) (hγ : IsMIntegralCurve γ X)
    (hcrit : ∀ t, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f (γ t) ≠ 0) : StrictAnti (f ∘ γ) :=
  hX.isBottAdaptedPseudoGradient.strictAnti_comp hγ hcrit

/-- *Reversing a pseudo-gradient.* If {lean}`X` is a pseudo-gradient adapted to a Morse function
{lean}`f`, then $`-X` is a pseudo-gradient adapted to $`-f`. -/
theorem neg (hX : IsAdaptedPseudoGradient f X) (hf : IsMorse 𝓘(ℝ, E) f) :
    IsAdaptedPseudoGradient (-f) (-X) where
  contMDiff := ContMDiff.neg_section hX.contMDiff
  mvfderiv_apply_lt_zero y hy := by
    have hy' : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f y ≠ 0 := fun h ↦ hy (mfderiv_neg_eq_zero_iff.2 h)
    rw [mvfderiv_neg, Pi.neg_apply, neg_apply, map_neg, neg_neg]
    exact hX.mvfderiv_apply_lt_zero y hy'
  exists_morseChart y hy := by
    replace hy := mfderiv_neg_eq_zero_iff.1 hy
    obtain ⟨φ, hφ⟩ := hX.exists_morseChart y hy
    exact ⟨_, φ.coord_mfderiv_neg hφ
      (hf.isManifoldNondegenerateCriticalPoint_of_mfderiv_eq_zero hy)⟩

end IsAdaptedPseudoGradient

end TauCeti
