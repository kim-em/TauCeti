/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homotopy.Contractible
public import TauCeti.Geometry.Manifold.SmoothEmbedding.HomologyConcordance
public import TauCeti.KnotTheory.SmoothCircle
import scripts.DocRoles

set_option doc.verso true

/-!
# Knots in homology spheres and Levine's theorem

Knots in integral homology $`3`-spheres are compared by _homology concordance_: two knots
$`K_0 \subseteq Y_0` and $`K_1 \subseteq Y_1` are homology concordant when they cobound a smoothly
and properly embedded annulus in some smooth integral homology cobordism between $`Y_0` and $`Y_1`
({name}`TauCeti.SmoothEmbedding.HomologyConcordant`, with the circle as source). Every knot in
$`S^3` is homology concordant to a knot in $`S^3`, namely itself
({forward}`TauCeti.not_forall_not_homologyConcordant_sphere`).

Matsumoto asked (Kirby's problem 1.31) whether the knots in homology spheres bounding acyclic
$`4`-manifolds are, up to homology concordance, just the knots in $`S^3`. Levine answered this
negatively: there is a smooth compact contractible $`4`-manifold $`X` and a knot $`K` in its
boundary $`Y = \partial X` which is not homology concordant to any knot in $`S^3`. Since $`X` is
contractible, $`Y` is an integral homology sphere, by Lefschetz duality. Levine states the result
as: $`K` bounds no piecewise-linear disc in any homology ball with boundary $`Y`. This implies the
statement here. A homology concordance $`W` from $`K` to a knot $`K'` in $`S^3`, capped off by the
four-ball along $`S^3`, would be a homology ball with boundary $`Y` in which the annulus, together
with the cone on $`K'`, is a piecewise-linear disc bounded by $`K`.

{forward}`TauCeti.LevineHomologyConcordanceTheorem` records the statement in the smooth category,
with $`\mathbb{Z}` coefficients. It is stated, not proved. The four-manifolds $`X` and $`W` are
modelled on the half-space $`\mathbb{R}^3 \times [0, \infty)`, the model
{lean}`(modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 3))).prod (modelWithCornersEuclideanHalfSpace 1)`
of the cylinders over $`3`-manifolds; this is the half-space of Lee's _Introduction to Smooth
Manifolds_.
No orientations are imposed; by the discussion in
{module}`TauCeti.Geometry.Manifold.SmoothEmbedding.HomologyConcordance` this only allows $`K'` to be
replaced by its mirror or reverse, which are again knots in $`S^3`.

## Main definitions

* {forward}`TauCeti.LevineHomologyConcordanceTheorem`: some knot in the boundary of a smooth compact
  contractible $`4`-manifold is not homology concordant to any knot in $`S^3`.

## Main results

* {forward}`TauCeti.not_forall_not_homologyConcordant_sphere`: every knot in $`S^3` is homology
  concordant to some knot in $`S^3`, so the boundary in Levine's theorem is not $`S^3`.
* {forward}`TauCeti.LevineHomologyConcordanceTheorem.exists_isEmpty_diffeomorph_sphere`: by Levine's
  theorem, some smooth compact contractible $`4`-manifold has boundary not diffeomorphic to $`S^3`.

## References

* A. S. Levine, _Nonsurjective satellite operators and piecewise-linear concordance_, Forum Math.
  Sigma 4 (2016), e34, Theorem 1.1 and Remark 1.5.
* R. Kirby (ed.), _Problems in Low-Dimensional Topology_, Problem 1.31, in _Geometric Topology_,
  AMS/IP Stud. Adv. Math. 2.2 (1997).
* J. M. Lee, _Introduction to Smooth Manifolds_, 2nd ed., Graduate Texts in Mathematics 218,
  Springer (2013), Chapter 1, for the half-space model.
-/

public section

open Manifold Metric Set
open scoped Manifold ContDiff

namespace TauCeti

/-- *Levine's theorem* (an answer to Kirby's problem 1.31): there are a smooth compact contractible
$`4`-manifold $`X`, whose boundary is a closed $`3`-manifold $`Y`, and a knot $`K` in $`Y` that is
not integrally homology concordant to any knot in $`S^3`.

The boundary of $`X` is presented by a smooth embedding $`\kappa : Y \to X` onto it. The
four-manifolds are modelled on the half-space $`\mathbb{R}^3 \times [0, \infty)`. It is recorded as
a proposition and not proved. -/
def LevineHomologyConcordanceTheorem : Prop :=
  ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : T2Space Y) (_ : CompactSpace Y)
    (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y) (_ : IsManifold (𝓡 3) ∞ Y)
    (X : Type) (_ : TopologicalSpace X) (_ : T2Space X) (_ : CompactSpace X)
    (_ : ContractibleSpace X)
    (_ : ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 3)) (EuclideanHalfSpace 1)) X)
    (_ : IsManifold ((𝓡 3).prod (𝓡∂ 1)) ∞ X)
    (κ : SmoothEmbedding (𝓡 3) ((𝓡 3).prod (𝓡∂ 1)) ∞ Y X) (K : SmoothCircleEmbedding (𝓡 3) Y),
    range κ = ((𝓡 3).prod (𝓡∂ 1)).boundary X ∧
      ∀ K' : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
        ¬ SmoothEmbedding.HomologyConcordant ℤ ((𝓡 3).prod (𝓡∂ 1)) ∞ K K'

/-- Levine's theorem spelled out. -/
theorem levineHomologyConcordanceTheorem_iff :
    LevineHomologyConcordanceTheorem ↔
      ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : T2Space Y) (_ : CompactSpace Y)
        (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y) (_ : IsManifold (𝓡 3) ∞ Y)
        (X : Type) (_ : TopologicalSpace X) (_ : T2Space X) (_ : CompactSpace X)
        (_ : ContractibleSpace X)
        (_ : ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 3)) (EuclideanHalfSpace 1)) X)
        (_ : IsManifold ((𝓡 3).prod (𝓡∂ 1)) ∞ X)
        (κ : SmoothEmbedding (𝓡 3) ((𝓡 3).prod (𝓡∂ 1)) ∞ Y X)
        (K : SmoothCircleEmbedding (𝓡 3) Y),
        range κ = ((𝓡 3).prod (𝓡∂ 1)).boundary X ∧
          ∀ K' : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
            ¬ SmoothEmbedding.HomologyConcordant ℤ ((𝓡 3).prod (𝓡∂ 1)) ∞ K K' :=
  Iff.rfl

/-- Every knot in $`S^3` is homology concordant to a knot in $`S^3`, namely itself, through the
cylinder $`S^3 \times [0, 1]`. So the conclusion of Levine's theorem fails for knots in $`S^3`: the
boundary $`Y` there is not $`S^3`. -/
theorem not_forall_not_homologyConcordant_sphere
    (K : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    ¬ ∀ K' : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      ¬ SmoothEmbedding.HomologyConcordant ℤ ((𝓡 3).prod (𝓡∂ 1)) ∞ K K' :=
  fun h ↦ h K (.refl ℤ K)

/-- *Levine's theorem gives a boundary that is not $`S^3`.* Assuming Levine's theorem, some smooth
compact contractible $`4`-manifold $`X` has as boundary a closed $`3`-manifold $`Y` not
diffeomorphic to $`S^3`. A diffeomorphism $`e : Y \simeq_m S^3` would make the knot $`K` of Levine's
theorem homology concordant to the knot $`e \circ K` in $`S^3`
({name}`TauCeti.SmoothEmbedding.homologyConcordant_transDiffeomorph`). -/
theorem LevineHomologyConcordanceTheorem.exists_isEmpty_diffeomorph_sphere
    (h : LevineHomologyConcordanceTheorem) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : T2Space Y) (_ : CompactSpace Y)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y) (_ : IsManifold (𝓡 3) ∞ Y)
      (X : Type) (_ : TopologicalSpace X) (_ : T2Space X) (_ : CompactSpace X)
      (_ : ContractibleSpace X)
      (_ : ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 3)) (EuclideanHalfSpace 1)) X)
      (_ : IsManifold ((𝓡 3).prod (𝓡∂ 1)) ∞ X)
      (κ : SmoothEmbedding (𝓡 3) ((𝓡 3).prod (𝓡∂ 1)) ∞ Y X),
      range κ = ((𝓡 3).prod (𝓡∂ 1)).boundary X ∧
        IsEmpty (Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  obtain ⟨Y, _, _, _, _, _, X, _, _, _, _, _, _, κ, K, hκ, hK⟩ := h
  exact ⟨Y, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, X, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, κ, hκ,
    ⟨fun e ↦ hK _ (SmoothEmbedding.homologyConcordant_transDiffeomorph ℤ K e)⟩⟩

end TauCeti
