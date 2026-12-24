/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.FiniteCWType
public import TauCeti.Geometry.Lie.Subgroup.Quotient
public import TauCeti.Geometry.Lie.Subgroup.Torus
import TauCeti.AlgebraicTopology.Singular.LefschetzNumber.GroupAction
import TauCeti.Geometry.Manifold.EuclideanNeighborhoodRetract
import TauCeti.Geometry.Manifold.Topology
import scripts.DocRoles

set_option doc.verso true

/-!
# Closed subgroups with homogeneous spaces of nonzero Euler characteristic

Let $`K` be a closed subgroup of a compact connected Lie group $`G`. The homogeneous space $`G / K`
is a compact smooth manifold ({name}`Subgroup.quotientChartedSpaceOfIsClosed`), hence a Euclidean
neighbourhood retract, and $`G` acts on it by left translation. Since $`G` is path-connected, every
translation is homotopic to the identity, so its Lefschetz number is the Euler characteristic
$`\chi(G / K)`. When $`\chi(G / K) \ne 0`, the Lefschetz fixed point theorem gives every translation
a fixed coset $`aK`, and $`g a K = a K` says that $`a^{-1} g a \in K`. Hence:

* every element of $`G` is conjugate into $`K`
  ({forward}`Subgroup.exists_inv_mul_mul_mem_of_isClosed_of_eulerChar_ne_zero`);
* every torus $`S` of $`G` is conjugate into $`K`
  ({forward}`Subgroup.exists_map_conj_le_of_isClosed_of_eulerChar_ne_zero`): conjugating a
  topological generator $`s` of $`S` into the closed subgroup $`K` conjugates its closed cyclic
  subgroup $`S`;
* in particular $`K` contains a maximal torus of $`G`
  ({forward}`Subgroup.exists_isMaximalTorus_le_of_isClosed_of_eulerChar_ne_zero`), so $`K` has the
  rank of $`G`. This is one direction of the theorem of Hopf and Samelson.

For a maximal torus $`T` the flag manifold $`G / T` has positive Euler characteristic
({name (scope := "TauCeti.Geometry.Symplectic.Coadjoint.Height.SelfCentralizing")}`TauCeti.Lie.IsMaximalTorus.eulerChar_quotient_pos`,
through Bott's Morse theory of the heights on the coadjoint orbit $`G / T`). With it, these
statements are the topological route to the conjugacy of maximal tori: every element of $`G` lies in
a conjugate of $`T`, and every torus, in particular every other maximal torus, is conjugate into
$`T`. The group-theoretic route, by the maximization argument of Hunt and the surjectivity of the
exponential map, is
{name (scope := "TauCeti.Geometry.Lie.Subgroup.Torus.Exhaustion")}`TauCeti.Lie.IsMaximalTorus.iUnion_map_conj_eq_univ`
and
{name (scope := "TauCeti.Geometry.Lie.Subgroup.Torus.Conjugacy")}`TauCeti.Lie.IsMaximalTorus.exists_map_conj_le`.

## Main results

* {forward}`Subgroup.exists_inv_mul_mul_mem_of_isClosed_of_eulerChar_ne_zero`: if
  $`\chi(G / K) \ne 0`, every element of $`G` is conjugate into $`K`.
* {forward}`Subgroup.exists_map_conj_le_of_isClosed_of_eulerChar_ne_zero`: every torus is conjugate
  into $`K`.
* {forward}`Subgroup.exists_isMaximalTorus_le_of_isClosed_of_eulerChar_ne_zero`: $`K` contains a
  maximal torus of $`G`.

## References

* H. Hopf and H. Samelson, _Ein Satz über die Wirkungsräume geschlossener Liescher Gruppen_,
  Comment. Math. Helv. 13 (1941), 240–251.
* T. Bröcker and T. tom Dieck, _Representations of Compact Lie Groups_, Graduate Texts in
  Mathematics 98, Springer, 1985, Chapter IV, § 1.
-/

public section

open scoped Manifold ContDiff
open TauCeti TauCeti.Lie

universe u

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

namespace Subgroup

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {G : Type u} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [CompactSpace G] [ConnectedSpace G] {K : Subgroup G}

include I in
/-- *Conjugacy into a closed subgroup of nonzero Euler characteristic.* Let {lean}`K` be a closed
subgroup of a compact connected Lie group {lean}`G`. If the homogeneous space $`G / K` has nonzero
Euler characteristic, every element of {lean}`G` is conjugate into {lean}`K`: the translation by
{lean}`g` has a fixed point $`aK` on $`G / K`, by the Lefschetz fixed point theorem. -/
theorem exists_inv_mul_mul_mem_of_isClosed_of_eulerChar_ne_zero (hK : IsClosed (K : Set G))
    [FiniteCWType (G ⧸ K)] (hχ : eulerChar (G ⧸ K) ≠ 0) (g : G) : ∃ a : G, a⁻¹ * g * a ∈ K := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : PathConnectedSpace G := I.pathConnectedSpace G
  -- `G ⧸ K` is a compact manifold, hence a Euclidean neighbourhood retract.
  let _ := quotientChartedSpaceOfIsClosed I hK
  have := isManifold_quotientOfIsClosed (I := I) hK
  have : IsEuclideanNeighborhoodRetract (G ⧸ K) :=
    IsEuclideanNeighborhoodRetract.of_isManifold 𝓘(ℝ, QuotientModelSpace I K)
  exact K.exists_inv_mul_mul_mem_of_eulerChar_ne_zero hχ g

include I in
/-- *Tori are conjugate into a closed subgroup of nonzero Euler characteristic.* Let {lean}`K` be a
closed subgroup of a compact connected Lie group {lean}`G` with $`\chi(G / K) \ne 0`. Every torus
{lean}`S` of {lean}`G` is conjugate into {lean}`K`: some conjugate of a topological generator of
{lean}`S` lies in {lean}`K`, and then so does the conjugate of its closed cyclic subgroup {lean}`S`.
-/
theorem exists_map_conj_le_of_isClosed_of_eulerChar_ne_zero (hK : IsClosed (K : Set G))
    [FiniteCWType (G ⧸ K)] (hχ : eulerChar (G ⧸ K) ≠ 0) {S : Subgroup G} (hS : IsTorus S) :
    ∃ a : G, S.map (MulAut.conj a).toMonoidHom ≤ K := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : T2Space G := I.t2Space_of_lieGroup ∞
  obtain ⟨s, -, rfl⟩ := hS.exists_closedZpowers_eq I
  obtain ⟨a, ha⟩ := exists_inv_mul_mul_mem_of_isClosed_of_eulerChar_ne_zero I hK hχ s
  refine ⟨a⁻¹, ?_⟩
  rw [MonoidHom.map_closedZpowers _ (IsTopologicalGroup.continuous_conj a⁻¹) hS.isCompact,
    closedZpowers_le hK]
  simpa [MulAut.conj_apply] using ha

include I in
/-- *A closed subgroup of nonzero Euler characteristic has full rank.* Let {lean}`K` be a closed
subgroup of a compact connected Lie group {lean}`G` with $`\chi(G / K) \ne 0`. Then {lean}`K`
contains a maximal torus of {lean}`G`: a conjugate of any maximal torus. -/
theorem exists_isMaximalTorus_le_of_isClosed_of_eulerChar_ne_zero (hK : IsClosed (K : Set G))
    [FiniteCWType (G ⧸ K)] (hχ : eulerChar (G ⧸ K) ≠ 0) :
    ∃ T : Subgroup G, IsMaximalTorus T ∧ T ≤ K := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  obtain ⟨T, hT⟩ := exists_isMaximalTorus (I := I) (G := G)
  obtain ⟨a, ha⟩ := exists_map_conj_le_of_isClosed_of_eulerChar_ne_zero I hK hχ hT.isTorus
  exact ⟨_, hT.map_conj a, ha⟩

end Subgroup
