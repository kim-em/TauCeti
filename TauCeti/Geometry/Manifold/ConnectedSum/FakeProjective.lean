/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Instances.Real
public import TauCeti.AlgebraicTopology.UniversalCover.RealProjective.Basic
public import TauCeti.Geometry.Manifold.ConnectedSum.Basic
public import TauCeti.Geometry.Manifold.Smoothable
public import TauCeti.Topology.ComplexProjectiveSpace.Basic
public import TauCeti.Topology.Homotopy.Fake
import scripts.DocRoles

set_option doc.verso true

/-!
# The smoothable fake $`\mathbb{RP}^4 \# \mathbb{CP}^2`

Teichner asked (Kirby's problem list, Problem 4.82) whether the connected sum
$`{*}\mathbb{RP}^4 \# {*}\mathbb{CP}^2` of the fake real projective space $`{*}\mathbb{RP}^4` and
the fake complex projective plane $`{*}\mathbb{CP}^2` has a smooth structure. Neither summand has
one: $`{*}\mathbb{CP}^2` has nonzero Kirby–Siebenmann invariant, and $`{*}\mathbb{RP}^4` is not
smoothable either (Ruberman). The invariants add up to zero in the connected sum, so the
Kirby–Siebenmann obstruction vanishes. Ruberman and Stern proved that
$`{*}\mathbb{RP}^4 \# {*}\mathbb{CP}^2` is smoothable, and that it is homotopy equivalent but not
homeomorphic to $`\mathbb{RP}^4 \# \mathbb{CP}^2`: it is a fake smooth
$`\mathbb{RP}^4 \# \mathbb{CP}^2`. This file states their theorem
({forward}`TauCeti.RubermanSternTheorem`); it is not proved here.

## The statement

A closed topological $`4`-manifold is a compact Hausdorff space with charts to $`\mathbb{R}^4`, with
no condition on the transition maps, as in the statement of the triangulation conjecture. A fake
$`\mathbb{RP}^4` is such a manifold homotopy equivalent but not homeomorphic to $`\mathbb{RP}^4`
({name}`TauCeti.IsFake`), with $`\mathbb{RP}^4` the quotient {lean}`TauCeti.RealProjectiveSpace 4`
of the round $`4`-sphere by the antipodal map, and likewise a fake $`\mathbb{CP}^2` is homotopy
equivalent but not homeomorphic to {lean}`TauCeti.ComplexProjectiveSpace 2`. Up to homeomorphism
there is exactly one of each: for $`\mathbb{CP}^2` by Freedman's classification of simply connected
closed $`4`-manifolds, and for $`\mathbb{RP}^4` because its topological structure set has two
elements (Hillman, Chapter 12). The statement quantifies over all of them, so it is the statement
about $`{*}\mathbb{RP}^4` and $`{*}\mathbb{CP}^2`; the standard $`\mathbb{RP}^4` and
$`\mathbb{CP}^2` are not fake copies of themselves ({name}`TauCeti.not_isFake_self`), so they are
excluded.

The connected sum is {name}`TauCeti.ConnectedSum` of $`e₁` and $`e₂` along coordinate balls
$`e_1 : \mathbb{R}^4 \to X` and $`e_2 : \mathbb{R}^4 \to Y`, open embeddings of $`\mathbb{R}^4`. Its
topology is given, and the theorem asks for a smooth atlas compatible with it
({name}`TauCeti.IsSmoothable` for the model $`\mathcal{R} 4`). The connected sum of topological
manifolds does not depend on the balls up to homeomorphism (by the topological annulus theorem, and
since $`\mathbb{RP}^4` is non-orientable the orientations of the balls do not matter), which is not
formalized here; the statement asks for every choice of balls, on both sides.

## Main definitions

* {forward}`TauCeti.RubermanSternTheorem`: for every fake $`\mathbb{RP}^4` $`X`, fake
  $`\mathbb{CP}^2` $`Y` and coordinate balls, $`X \# Y` is smoothable and is a fake
  $`\mathbb{RP}^4 \# \mathbb{CP}^2`.

## Main results

* {forward}`TauCeti.RubermanSternTheorem.isSmoothable`: the smoothability part, the positive answer
  to Kirby's Problem 4.82.
* {forward}`TauCeti.RubermanSternTheorem.isFake`: the fake part.

## References

* R. Kirby, _Problems in low-dimensional topology_, in _Geometric Topology_, AMS/IP Stud. Adv.
  Math. 2.2 (1997), Problem 4.82 (Teichner).
* D. Ruberman, R. Stern, _A fake smooth $`CP^2 \# RP^4`_, Math. Res. Lett. 4 (1997), 375–379,
  arXiv:dg-ga/9702003.
* D. Ruberman, _Invariant knots of free involutions of $`S^4`_, Topology Appl. 18 (1984), 217–224.
* M. Freedman, F. Quinn, _Topology of 4-Manifolds_, Princeton University Press (1990),
  Section 10.4.
* J. Hillman, _Four-Manifolds, Geometries and Knots_, Geometry & Topology Monographs 5 (2002),
  Chapter 12, arXiv:math/0212142.
-/

public section

open scoped Manifold

namespace TauCeti

universe u

/-- *Ruberman and Stern's theorem*, recorded as its statement. Let $`X` be a fake $`\mathbb{RP}^4`
and $`Y` a fake $`\mathbb{CP}^2`, closed topological $`4`-manifolds homotopy equivalent but not
homeomorphic to $`\mathbb{RP}^4` and $`\mathbb{CP}^2`. Then for all coordinate balls $`e_1` of $`X`
and $`e_2` of $`Y` the connected sum $`X \# Y` admits a smooth structure, and it is a fake
$`\mathbb{RP}^4 \# \mathbb{CP}^2`: homotopy equivalent but not homeomorphic to the connected sum of
$`\mathbb{RP}^4` and $`\mathbb{CP}^2` along any coordinate balls. The smoothability is the positive
answer to Teichner's question, Problem 4.82 of Kirby's list. -/
def RubermanSternTheorem : Prop :=
  ∀ (X Y : Type u) [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X] [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) Y],
    IsFake (RealProjectiveSpace 4) X → IsFake (ComplexProjectiveSpace 2) Y →
    ∀ (e₁ : EuclideanSpace ℝ (Fin 4) → X) (e₂ : EuclideanSpace ℝ (Fin 4) → Y),
      Topology.IsOpenEmbedding e₁ → Topology.IsOpenEmbedding e₂ →
      IsSmoothable (𝓡 4) (ConnectedSum e₁ e₂) ∧
        ∀ (f₁ : EuclideanSpace ℝ (Fin 4) → RealProjectiveSpace 4)
          (f₂ : EuclideanSpace ℝ (Fin 4) → ComplexProjectiveSpace 2),
          Topology.IsOpenEmbedding f₁ → Topology.IsOpenEmbedding f₂ →
          IsFake (ConnectedSum f₁ f₂) (ConnectedSum e₁ e₂)

namespace RubermanSternTheorem

variable {X Y : Type u} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X] [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) Y]
  {e₁ : EuclideanSpace ℝ (Fin 4) → X} {e₂ : EuclideanSpace ℝ (Fin 4) → Y}

/-- Under Ruberman and Stern's theorem, the connected sum of a fake $`\mathbb{RP}^4` and a fake
$`\mathbb{CP}^2` along any coordinate balls is smoothable: the answer to Kirby's Problem 4.82 is
yes. -/
theorem isSmoothable (h : RubermanSternTheorem.{u}) (hX : IsFake (RealProjectiveSpace 4) X)
    (hY : IsFake (ComplexProjectiveSpace 2) Y) (he₁ : Topology.IsOpenEmbedding e₁)
    (he₂ : Topology.IsOpenEmbedding e₂) : IsSmoothable (𝓡 4) (ConnectedSum e₁ e₂) :=
  (h X Y hX hY e₁ e₂ he₁ he₂).1

/-- Under Ruberman and Stern's theorem, the connected sum of a fake $`\mathbb{RP}^4` and a fake
$`\mathbb{CP}^2` is a fake $`\mathbb{RP}^4 \# \mathbb{CP}^2`. -/
theorem isFake (h : RubermanSternTheorem.{u}) (hX : IsFake (RealProjectiveSpace 4) X)
    (hY : IsFake (ComplexProjectiveSpace 2) Y) (he₁ : Topology.IsOpenEmbedding e₁)
    (he₂ : Topology.IsOpenEmbedding e₂) {f₁ : EuclideanSpace ℝ (Fin 4) → RealProjectiveSpace 4}
    {f₂ : EuclideanSpace ℝ (Fin 4) → ComplexProjectiveSpace 2}
    (hf₁ : Topology.IsOpenEmbedding f₁) (hf₂ : Topology.IsOpenEmbedding f₂) :
    IsFake (ConnectedSum f₁ f₂) (ConnectedSum e₁ e₂) :=
  (h X Y hX hY e₁ e₂ he₁ he₂).2 f₁ f₂ hf₁ hf₂

end RubermanSternTheorem

end TauCeti
