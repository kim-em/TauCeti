/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.UniversalCover.Classification.ActionCover.Basic
public import TauCeti.Topology.Covering.BalancedProduct.OrbitDecomposition

set_option doc.verso true

/-!
# Associated covers decompose over label orbits

For a discrete $`\pi_1(X, x)`-set $`A`,
{name (full := TauCeti.BalancedProduct.orbitHomeomorph)}`BalancedProduct.orbitHomeomorph` gives the
homeomorphism

$`\left(\Sigma_{o \in A / \pi_1(X, x)} \operatorname{ActionCover}(x, o)\right) \simeq_{t} \operatorname{ActionCover}(x, A)`,
a homeomorphism from the sigma type over the orbits $`o` of {name}`FundamentalGroup` acting on $`A`
(the quotient {name}`MulAction.orbitRel.Quotient`) of the action covers of each orbit, to the action
cover of $`A`.

This file identifies its projection to $`X`: on each summand it is the associated-cover
projection for that orbit. Thus the disjoint-union comparison is over $`X`. Each label orbit
is nonempty and transitive, without requiring the whole action to be transitive. Empty label
sets give empty disjoint unions.
-/

public section

namespace TauCeti.UniversalCover

universe u

variable {X A : Type u} [TopologicalSpace X] (x : X)
  [MulAction (FundamentalGroup X x) A] [TopologicalSpace A] [DiscreteTopology A]

/-- The orbitwise disjoint-union comparison of associated covers commutes with projection
onto the base. -/
@[simp]
theorem actionCoverProj_orbitHomeomorph
    (o : MulAction.orbitRel.Quotient (FundamentalGroup X x) A)
    (z : ActionCover x o.orbit) :
    actionCoverProj x A (BalancedProduct.orbitHomeomorph (fun _ => isOpen_discrete _) ⟨o, z⟩) =
      actionCoverProj x o.orbit z := by
  induction z using Quotient.inductionOn with
  | h p =>
    obtain ⟨e, a⟩ := p
    rw [BalancedProduct.orbitHomeomorph_mk, actionCoverProj_mk, actionCoverProj_mk]

end TauCeti.UniversalCover
