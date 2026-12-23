/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Conformal.Koebe
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Normed.Module.Connected
import TauCeti.Analysis.Complex.Conformal.Biholomorph
import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import scripts.DocRoles

set_option doc.verso true

/-!
# The Riemann mapping theorem

Every simply connected open proper subset of $`\mathbb{C}` is biholomorphic to the open unit disc.
More generally, so is every connected open proper subset on which nowhere-zero holomorphic functions
have holomorphic square roots; since the disc is simply connected, such a set is simply connected,
and simple connectivity of a plane domain is equivalent to the existence of holomorphic square
roots.

## The proof, and where its parts live

The two halves are proved elsewhere, and this file only joins them:

* {module}`TauCeti.Analysis.Complex.Conformal.ExtremalFamily` maximizes
  {forward_lean (ns := TauCeti)}`‖deriv (f : ℂ → ℂ) (z₀ : ℂ)‖` over the holomorphic injections of
  $`\Omega` into the disc that send a base point $`z_0` to the origin, and shows by Montel and
  Hurwitz that the maximum is attained;
* {module}`TauCeti.Analysis.Complex.Conformal.Koebe` shows a maximizer omits no value of the disc,
  since a proper subdomain of the disc with holomorphic square roots always admits a map with a
  larger derivative.

A maximizer is therefore injective, holomorphic and onto the disc, which is the theorem.

## Scope

This is *existence only*. Nothing here asserts uniqueness of the map, nor pins it down by a
normalization such as $`f z_0 = 0` with $`\operatorname{deriv}(f, z_0) > 0` — although the map
produced does satisfy the first of those, being drawn from the pointed family.

The uniqueness companion is the sibling
{module -checked}`TauCeti.Analysis.Complex.Conformal.RiemannMapping.Uniqueness`, which shows two
such maps differ by a disc automorphism. It is independent of this file: it takes the biholomorphism
onto the disc as a hypothesis, where this file constructs one.

## Main statements

* {forward}`TauCeti.riemannMapping` — the theorem.
* {forward}`TauCeti.exists_bijOn_ball_differentiableOn_invFunOn` — the same map with a holomorphic
  inverse.
* {forward}`TauCeti.riemannMapping_of_hasHolomorphicSquareRoots` — the theorem for a connected open
  proper set with holomorphic square roots ({name}`TauCeti.HasHolomorphicSquareRoots`).
* {forward}`TauCeti.HasHolomorphicSquareRoots.isSimplyConnected`,
  {forward}`TauCeti.isSimplyConnected_iff_hasHolomorphicSquareRoots` — a connected open set with
  holomorphic square roots is simply connected, and conversely.

## References

* B. Riemann, *Grundlagen für eine allgemeine Theorie der Functionen einer veränderlichen complexen
  Grösse* (1851).
* L. Ahlfors, _Complex Analysis_, Ch. 6 §1.
* W. Rudin, _Real and Complex Analysis_, 3rd ed., Theorems 14.8 and 13.11.
-/

public section

namespace TauCeti

open Complex Set Metric

/-- *The Riemann mapping theorem for domains with holomorphic square roots.* A connected open proper
subset {lean}`Ω` of $`\mathbb{C}` on which every nowhere-zero holomorphic function has a holomorphic
square root admits a holomorphic bijection onto the open unit disc, with nonvanishing derivative
throughout {lean}`Ω`.

The square roots are all that the Koebe argument needs of {lean}`Ω`; simply connected open sets have
them ({name}`IsSimplyConnected.hasHolomorphicSquareRoots`), which gives
{forward}`TauCeti.riemannMapping`. -/
theorem riemannMapping_of_hasHolomorphicSquareRoots {Ω : Set ℂ} (hΩo : IsOpen Ω)
    (hΩc : IsConnected Ω) (hΩs : HasHolomorphicSquareRoots Ω) (hΩ : Ω ≠ univ) :
    ∃ f : ℂ → ℂ, BijOn f Ω (ball 0 1) ∧ DifferentiableOn ℂ f Ω ∧ ∀ z ∈ Ω, deriv f z ≠ 0 := by
  obtain ⟨z₀, hz₀⟩ := hΩc.nonempty
  obtain ⟨g, hg, hmax⟩ :=
    exists_isMaxOn_norm_deriv_of_hasHolomorphicSquareRoots hΩs hΩo hΩc.isPreconnected hΩ hz₀
  exact ⟨g, ⟨hg.mapsTo, hg.injOn, surjOn_ball_of_isMaxOn hΩo hΩs hz₀ hg hmax⟩,
    hg.differentiableOn, fun z hz => hg.deriv_ne_zero hΩo hz⟩

/-- *The Riemann mapping theorem.* A simply connected open proper subset {lean}`Ω` of $`\mathbb{C}`
admits a holomorphic bijection onto the open unit disc, with nonvanishing derivative throughout
{lean}`Ω`.

Existence only: the map is not asserted to be unique, and no normalization is imposed. -/
theorem riemannMapping {Ω : Set ℂ} (hΩo : IsOpen Ω) (hΩc : IsSimplyConnected Ω) (hΩ : Ω ≠ univ) :
    ∃ f : ℂ → ℂ, BijOn f Ω (ball 0 1) ∧ DifferentiableOn ℂ f Ω ∧ ∀ z ∈ Ω, deriv f z ≠ 0 :=
  riemannMapping_of_hasHolomorphicSquareRoots hΩo hΩc.isPathConnected.isConnected
    (hΩc.hasHolomorphicSquareRoots hΩo) hΩ

/-- *A domain with holomorphic square roots is simply connected.* If $`\Omega \subseteq \mathbb{C}`
is open and connected, and every nowhere-zero holomorphic function on {lean}`Ω` has a holomorphic
square root, then {lean}`Ω` is simply connected.

Either $`\Omega = \mathbb{C}`, which is convex, or {lean}`Ω` is homeomorphic to the unit disc by
{name}`TauCeti.riemannMapping_of_hasHolomorphicSquareRoots`. -/
theorem HasHolomorphicSquareRoots.isSimplyConnected {Ω : Set ℂ} (hΩs : HasHolomorphicSquareRoots Ω)
    (hΩo : IsOpen Ω) (hΩc : IsConnected Ω) : IsSimplyConnected Ω := by
  by_cases hΩ : Ω = univ
  · subst hΩ
    exact (Homeomorph.Set.univ ℂ).toHomotopyEquiv.simplyConnectedSpace
  obtain ⟨f, hbij, hfd, -⟩ := riemannMapping_of_hasHolomorphicSquareRoots hΩo hΩc hΩs hΩ
  have : ContractibleSpace (ball (0 : ℂ) 1) := contractibleSpace_ball one_pos
  exact (hfd.toHomeomorphOfBijOn hΩo hbij).toHomotopyEquiv.simplyConnectedSpace

/-- *Simple connectivity of a plane domain is the existence of holomorphic square roots.* A
connected open subset of $`\mathbb{C}` is simply connected if and only if every nowhere-zero
holomorphic function on it has a holomorphic square root. -/
theorem isSimplyConnected_iff_hasHolomorphicSquareRoots {Ω : Set ℂ} (hΩo : IsOpen Ω)
    (hΩc : IsConnected Ω) : IsSimplyConnected Ω ↔ HasHolomorphicSquareRoots Ω :=
  ⟨fun h => h.hasHolomorphicSquareRoots hΩo, fun h => h.isSimplyConnected hΩo hΩc⟩

/-- *The Riemann mapping theorem as a biholomorphism.* The map of {name}`TauCeti.riemannMapping` has
a holomorphic inverse: {name}`Function.invFunOn` applied to $`f` and {lean}`Ω` is holomorphic on the
disc and inverts $`f` on both sides, so {lean}`Ω` and the disc are biholomorphic, not merely in
holomorphic bijection.

Stated unbundled, in the idiom of {name}`Set.BijOn` used throughout this development: the inverse is
named explicitly as {name}`Function.invFunOn` applied to $`f` and {lean}`Ω` rather than hidden
inside a bundled equivalence, so a consumer can rewrite with it directly. -/
theorem exists_bijOn_ball_differentiableOn_invFunOn {Ω : Set ℂ} (hΩo : IsOpen Ω)
    (hΩc : IsSimplyConnected Ω) (hΩ : Ω ≠ univ) :
    ∃ f : ℂ → ℂ, BijOn f Ω (ball 0 1) ∧ DifferentiableOn ℂ f Ω ∧
      DifferentiableOn ℂ (Function.invFunOn f Ω) (ball 0 1) ∧
      LeftInvOn (Function.invFunOn f Ω) f Ω ∧
      RightInvOn (Function.invFunOn f Ω) f (ball 0 1) := by
  obtain ⟨f, hbij, hfd, -⟩ := riemannMapping hΩo hΩc hΩ
  refine ⟨f, hbij, hfd, ?_, hbij.injOn.leftInvOn_invFunOn, hbij.surjOn.rightInvOn_invFunOn⟩
  -- Dot notation would resolve to `Function.invFunOn`; name the lemma explicitly.
  have hinv := DifferentiableOn.invFunOn hfd hΩo hbij.injOn
  rwa [hbij.image_eq] at hinv

end TauCeti
