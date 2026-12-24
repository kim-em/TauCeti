/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Diffeomorphism.FixingSubgroup.Topology
public import TauCeti.Geometry.Manifold.Instances.ClosedBall.Basic
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Topology.Homotopy.HomotopyGroup
import scripts.DocRoles

set_option doc.verso true

/-!
# Diffeomorphisms of the disc fixing its boundary, and Watanabe's theorem

The group $`\operatorname{Diff}(D^n, \partial)` of smooth self-diffeomorphisms of the closed unit
ball $`D^n \subseteq \mathbb{R}^n` that fix the boundary sphere pointwise carries the weak Whitney
topology. The disc form of the Smale conjecture in dimension $`n` asserts that this space is
contractible. It holds for $`n = 2` (Smale) and $`n = 3` (Hatcher, whose proof of
$`\operatorname{Diff}(S^3) \simeq O(4)` establishes it in this form). In dimension $`4`, where it is
the relative form of the conjecture $`\operatorname{Diff}(S^4) \simeq O(5)`, Watanabe disproved it
by constructing rationally nontrivial elements of the homotopy groups of
$`\operatorname{Diff}(D^4, \partial)`; in particular $`\pi_1(\operatorname{Diff}(D^4, \partial))`
has an element of infinite order.

This file states that theorem of Watanabe against the weak Whitney topology, and derives from it
that $`\operatorname{Diff}(D^4, \partial)` is not contractible.

## Main definitions

* {forward}`TauCeti.DiscDiff` $`n`: the group $`\operatorname{Diff}(D^n, \partial)`.
* {forward}`TauCeti.WatanabeTheorem`: $`\pi_1(\operatorname{Diff}(D^4, \partial))`, based at the
  identity, has an element of infinite order.

## Main results

* {forward}`TauCeti.DiscDiff.apply_eq`: an element of $`\operatorname{Diff}(D^n, \partial)` fixes
  every unit vector.
* {forward}`TauCeti.watanabeTheorem_iff`: unfolds
  {forward (full := TauCeti.WatanabeTheorem)}`WatanabeTheorem` to the existence of an element of
  infinite order in $`\pi_1(\operatorname{Diff}(D^4, \partial))`.
* {forward}`TauCeti.WatanabeTheorem.not_contractibleSpace_discDiff_four`: Watanabe's theorem implies
  that $`\operatorname{Diff}(D^4, \partial)` is not contractible, refuting the four-dimensional disc
  Smale conjecture.

## References

* T. Watanabe, _Some exotic nontrivial elements of the rational homotopy groups of
  $`\operatorname{Diff}(S^4)`_, arXiv:1812.02448.
* A. Hatcher, _A proof of the Smale conjecture, $`\operatorname{Diff}(S^3) \simeq O(4)`_, Ann. of
  Math. 117 (1983), 553–607.
* R. Kirby, _Problems in Low-Dimensional Topology_, Problem 4.126.
-/

public section

open Metric
open scoped Manifold ContDiff Topology TauCeti.DiffeomorphWeakWhitney

namespace TauCeti

variable {n : ℕ} [NeZero n]

variable (n) in
/-- The group $`\operatorname{Diff}(D^n, \partial)` of smooth self-diffeomorphisms of the closed
unit ball of $`\mathbb{R}^n` that fix its boundary pointwise. Under
{syntax command}`open scoped TauCeti.DiffeomorphWeakWhitney` it carries the subspace topology of the
weak Whitney topology. -/
abbrev DiscDiff : Type :=
  RelativeDiff (𝓡∂ n) (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) ∞
    ((𝓡∂ n).boundary (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1))

/-- An element of $`\operatorname{Diff}(D^n, \partial)` fixes every point of the unit sphere. -/
theorem DiscDiff.apply_eq (f : DiscDiff n) {x : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1}
    (hx : ‖(x : EuclideanSpace ℝ (Fin n))‖ = 1) :
    (f : Diff (𝓡∂ n) (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) ∞) x = x :=
  have := Fact.mk (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n))
  RelativeDiff.apply_eq f (isBoundaryPoint_closedBall_iff.mpr hx)

/-- *Watanabe's theorem*: the fundamental group of $`\operatorname{Diff}(D^4, \partial)`, with the
weak Whitney topology and based at the identity, has an element of infinite order. This fundamental
group is abelian, $`\operatorname{Diff}(D^4, \partial)` being a topological group, so this says that
$`\pi_1(\operatorname{Diff}(D^4, \partial)) \otimes \mathbb{Q} \neq 0`. -/
def WatanabeTheorem : Prop :=
  ∃ γ : π_ 1 (DiscDiff 4) 1, ¬ IsOfFinOrder γ

/-- Unfold Watanabe's theorem: $`\pi_1(\operatorname{Diff}(D^4, \partial))`, based at the identity,
has an element of infinite order. -/
theorem watanabeTheorem_iff : WatanabeTheorem ↔ ∃ γ : π_ 1 (DiscDiff 4) 1, ¬ IsOfFinOrder γ :=
  (Iff.rfl)

/-- Watanabe's theorem refutes the four-dimensional disc Smale conjecture:
$`\operatorname{Diff}(D^4, \partial)` is not contractible in the weak Whitney topology. -/
theorem WatanabeTheorem.not_contractibleSpace_discDiff_four (h : WatanabeTheorem) :
    ¬ ContractibleSpace (DiscDiff 4) := fun _ ↦ by
  obtain ⟨γ, hγ⟩ := h
  -- A contractible space is simply connected, so its first homotopy group is trivial.
  have : Subsingleton (π_ 1 (DiscDiff 4) 1) := HomotopyGroup.pi1EquivFundamentalGroup.subsingleton
  exact hγ (Subsingleton.elim 1 γ ▸ IsOfFinOrder.one)

end TauCeti
