/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Compact.Integrated
public import TauCeti.RepresentationTheory.Compact.LocallyConvex.Integrated.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The integrated operator of a Banach representation

Let $`\pi` be a representation of a compact group $`G` on a Banach space $`V` over $`\mathbb{R}` or
$`\mathbb{C}` whose action $`(g, v) \mapsto \pi g v` is jointly continuous. A strongly continuous
representation, one whose orbits $`g \mapsto \pi g v` are continuous, has this property by the
Banach–Steinhaus theorem ({name}`ContRepresentation.continuous_apply_prod`), even though
$`g \mapsto \pi g` need not be continuous in the operator norm. The locally convex integrated
operator {name}`ContRepresentation.locallyConvexIntegratedOperator` of a continuous function $`f` on
$`G` is then given by the Bochner integral

$`\pi(f) v = \int g, f(g) \cdot \pi(g) v \, \partial(\operatorname{haarProb}(G))`,

and when $`\pi` is continuous in the operator norm it is
{name}`ContRepresentation.integratedOperator`.

## Main results

* {forward}`ContRepresentation.locallyConvexIntegratedOperator_apply_eq_integral`: on a Banach
  space, $`\pi(f) v` is the Bochner integral of the weighted orbit.
* {forward}`ContRepresentation.locallyConvexIntegratedOperator_eq_integratedOperator`: for an
  operator-norm continuous representation, $`\pi(f)` is
  {name}`ContRepresentation.integratedOperator`.

## References

* T. Bröcker and T. tom Dieck, _Representations of Compact Lie Groups_, Springer GTM 98 (1985),
  Chapter III.
* J. Bernstein, B. Krötz, _Smooth Fréchet globalizations of Harish-Chandra modules_, §4.1.
-/

public section

noncomputable section

open MeasureTheory TauCeti

namespace ContRepresentation

variable {k G V : Type*} [RCLike k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup V] [NormedSpace k V] [NormedSpace ℝ V] [CompleteSpace V]
  (π : ContRepresentation k G V) (hπ : Continuous fun p : G × V ↦ π p.1 p.2)

/-- On a Banach space the integrated operator is the Bochner integral of the weighted orbit. -/
theorem locallyConvexIntegratedOperator_apply_eq_integral (f : C(G, k)) (v : V) :
    locallyConvexIntegratedOperator π hπ f v = ∫ g, f g • π g v ∂haarProb G := by
  rw [locallyConvexIntegratedOperator_apply, ContinuousMap.compactIntegral_eq_integral]
  simp only [ContinuousMap.coe_mk]

/-- For a representation that is continuous in the operator norm, the integrated operator is
{name}`integratedOperator`. -/
theorem locallyConvexIntegratedOperator_eq_integratedOperator (hπ' : Continuous π)
    (f : C(G, k)) :
    locallyConvexIntegratedOperator π hπ f = integratedOperator π hπ' f := by
  ext v
  rw [locallyConvexIntegratedOperator_apply_eq_integral, integratedOperator_apply]

end ContRepresentation
