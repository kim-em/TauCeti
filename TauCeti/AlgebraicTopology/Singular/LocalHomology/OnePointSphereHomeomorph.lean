/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Topology.Algebra.Module.Determinant
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Degree
public import TauCeti.Topology.Compactification.OnePoint.Sphere
import TauCeti.AlgebraicTopology.Singular.LocalHomology.RegularValue
import TauCeti.Geometry.Sphere.Connected
import scripts.DocRoles

set_option doc.verso true

/-!
# The degree of the homeomorphism of a sphere induced by a linear automorphism

A linear automorphism $`A` of $`\mathbb{R}^k` extends to the one-point compactification
$`\operatorname{OnePoint}(\mathbb{R}^k) \cong S^k`, giving the homeomorphism
{forward_lean}`ContinuousLinearEquiv.onePointSphereHomeomorph A s₀` of $`S^k`. It has degree
$`\operatorname{sign}(\det A)` ({forward}`ContinuousLinearEquiv.degree_onePointSphereHomeomorph`),
for any orientation of the sphere used on both sides. Its only preimage of the image of the origin
is that point, and around it the homeomorphism reads in the chart
$`\mathbb{R}^k \subseteq \operatorname{OnePoint}(\mathbb{R}^k)` as $`A` itself, whose local index is
the sign of its determinant ({name}`TauCeti.HomologicalOrientation.localIndex_eq_sign_det`). Since
the degree is multiplicative, composing any map into $`S^k` with this homeomorphism multiplies its
degree by $`\operatorname{sign}(\det A)`
({forward}`ContinuousLinearEquiv.degree_onePointSphereHomeomorph_comp`).

## Main results

* {forward}`ContinuousLinearEquiv.degree_onePointSphereHomeomorph`: the homeomorphism of $`S^k`
  induced by $`A` has degree $`\operatorname{sign}(\det A)`.
* {forward}`ContinuousLinearEquiv.degree_onePointSphereHomeomorph_comp`: composing with it
  multiplies degrees by $`\operatorname{sign}(\det A)`.

## References

* J. W. Milnor, _Topology from the Differentiable Viewpoint_, University Press of Virginia,
  1965, §5.
-/

public section

noncomputable section

open Metric OnePoint Set Topology

namespace ContinuousLinearEquiv

variable {k : ℕ}
  (o : TauCeti.HomologicalOrientation (sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)
    (EuclideanSpace ℝ (Fin k)) k)

/-- *The homeomorphism of the sphere induced by a linear automorphism {lean}`A` of $`\mathbb{R}^k`
has degree $`\operatorname{sign}(\det A)`*, for any orientation of $`S^k` used on both sides. -/
theorem degree_onePointSphereHomeomorph (A : (Fin k → ℝ) ≃L[ℝ] (Fin k → ℝ))
    (s₀ : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :
    o.degree o finrank_euclideanSpace_fin (A.onePointSphereHomeomorph s₀).toContinuousMap =
      SignType.sign (A : (Fin k → ℝ) →L[ℝ] (Fin k → ℝ)).det := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1) := ⟨s₀⟩
    simp [onePointSphereHomeomorph_of_fin_zero, o.degree_id, LinearMap.det_eq_one_of_subsingleton]
  have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :=
    TauCeti.connectedSpace_euclideanSphere (by rw [Fintype.card_fin]; omega)
  -- The chart `j : ℝᵏ → Sᵏ` of the complement of `s₀`, through `OnePoint ℝᵏ ≃ₜ Sᵏ`, in which the
  -- homeomorphism of `A` reads as `B`, the automorphism `A` of the Euclidean space `ℝᵏ`.
  set e := EuclideanSpace.equiv (Fin k) ℝ
  set j : EuclideanSpace ℝ (Fin k) → sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 :=
    fun z ↦ TauCeti.onePointHomeomorphSphere k s₀ (e z : OnePoint (Fin k → ℝ))
  have hj : IsOpenEmbedding j :=
    ((TauCeti.onePointHomeomorphSphere k s₀).isOpenEmbedding.comp isOpenEmbedding_coe).comp
      e.toHomeomorph.isOpenEmbedding
  set B : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k) := (e.trans A).trans e.symm
  have hBj (z : EuclideanSpace ℝ (Fin k)) : A.onePointSphereHomeomorph s₀ (j z) = j (B z) := by
    simp [j, B]
  -- The only point sent to `j 0` is `j 0` itself.
  have hj0 : A.onePointSphereHomeomorph s₀ (j 0) = j 0 := by rw [hBj, map_zero]
  have hfib : (A.onePointSphereHomeomorph s₀).toContinuousMap ⁻¹' {j 0} = {j 0} := by
    ext y
    simp only [mem_preimage, mem_singleton_iff, Homeomorph.coe_toContinuousMap]
    rw [← hj0, (A.onePointSphereHomeomorph s₀).injective.eq_iff, hj0]
  -- The degree is the local index at `j 0`, which is computed in the chart `j`.
  rw [← o.localDegree_eq_degree o _ finrank_euclideanSpace_fin
      (A.onePointSphereHomeomorph s₀).isProperMap (j 0),
    o.localDegree_eq_localIndex o _ finrank_euclideanSpace_fin _ hfib,
    ← o.localIndex_comap o finrank_euclideanSpace_fin hj hj
      (f := (ContinuousMap.ofClass B)) (x := 0)
      (Filter.Eventually.of_forall hBj)]
  -- In the chart, the map is the linear automorphism `B`, conjugate to `A`.
  have hdet : (B : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k)).det =
      (A : (Fin k → ℝ) →L[ℝ] (Fin k → ℝ)).det :=
    LinearMap.det_conj (A : (Fin k → ℝ) →ₗ[ℝ] (Fin k → ℝ)) e.symm.toLinearEquiv
  rw [← hdet]
  exact (o.comap hj).localIndex_eq_sign_det finrank_euclideanSpace_fin
    (B : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k)).hasFDerivAt
    (LinearEquiv.isUnit_det' B.toLinearEquiv).ne_zero

/-- *Composing with the homeomorphism of the sphere induced by {lean}`A` multiplies degrees by
$`\operatorname{sign}(\det A)`.* For a proper map $`g : M \to S^k` from an oriented
{lean}`k`-manifold, the degree of {lean}`g` followed by the homeomorphism of $`S^k` induced by a
linear automorphism {lean}`A` of $`\mathbb{R}^k` is $`\operatorname{sign}(\det A)` times the degree
of {lean}`g`. -/
theorem degree_onePointSphereHomeomorph_comp {M E : Type} [TopologicalSpace M] [T2Space M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
    (o₀ : TauCeti.HomologicalOrientation M E k) (hE : Module.finrank ℝ E = k)
    (A : (Fin k → ℝ) ≃L[ℝ] (Fin k → ℝ)) (s₀ : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)
    {g : C(M, sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)} (hg : IsProperMap g) :
    o₀.degree o hE ((A.onePointSphereHomeomorph s₀).toContinuousMap.comp g) =
      SignType.sign (A : (Fin k → ℝ) →L[ℝ] (Fin k → ℝ)).det * o₀.degree o hE g := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [onePointSphereHomeomorph_of_fin_zero, LinearMap.det_eq_one_of_subsingleton]
  have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :=
    TauCeti.connectedSpace_euclideanSphere (by rw [Fintype.card_fin]; omega)
  rw [o₀.degree_comp o o hE finrank_euclideanSpace_fin finrank_euclideanSpace_fin
    (A.onePointSphereHomeomorph s₀).isProperMap hg, degree_onePointSphereHomeomorph o A s₀]

end ContinuousLinearEquiv
