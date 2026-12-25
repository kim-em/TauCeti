/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Basic
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Discrete
public import TauCeti.Topology.Algebra.Group.DiscontinuousSubgroup
public import TauCeti.Topology.Algebra.PointTopology.Group
public import TauCeti.Topology.Algebra.PointTopology.Separation
import scripts.DocRoles

set_option doc.verso true

/-!
# Discreteness of rational points in the adelic points

Let $`K` be a number field with adele ring $`\mathbb{A}_K`, and let $`G = \operatorname{Spec} H` be
an affine group scheme over $`K`. The rational diagonal $`G(K) \to G(\mathbb{A}_K)` is injective
({name}`TauCeti.AdelicPoints.diagonal_injective`). This file shows that its image is closed in
$`G(\mathbb{A}_K)` for every bialgebra $`H`, and discrete when $`H` is commutative of finite type.
For a commutative Hopf algebra of finite type, $`G(K)` is therefore a discrete subgroup of the
topological group $`G(\mathbb{A}_K)`, the subgroup by which the arithmetic quotient
$`G(K)\backslash G(\mathbb{A}_K)` is formed.

Both statements reduce to the additive group: $`K` is closed and discrete in $`\mathbb{A}_K`
({name}`TauCeti.GlobalNumberFields.isClosed_principalSubgroup`,
{name}`TauCeti.GlobalNumberFields.discreteTopology_principalSubgroup`). An adelic point is rational
exactly when all its values lie in $`K`, and evaluation at finitely many generators of $`H` embeds
$`G(\mathbb{A}_K)` in a finite power of $`\mathbb{A}_K`, carrying $`G(K)` into the same power of
$`K` ({name}`AlgHom.isClosed_range_mapValue`, {name}`AlgHom.isDiscrete_range_mapValue`).

Finite type cannot be dropped from the discreteness statement: for affine space in infinitely many
variables $`\sigma`, the points are $`\mathbb{A}_K^{\sigma}` with the product topology, in which
every neighbourhood of $`0` constrains only finitely many coordinates and so contains nonzero points
of $`K^{\sigma}`. Nor can the infinite component of the adeles: $`K` is dense in the finite adeles.

For the fraction field $`K` of a Dedekind domain $`R`, the rational points $`G(K)` need not be
discrete in the finite adelic points $`G(\mathbb{A}_{K,f})`: for a number field $`K`, the additive
group $`K` is not discrete in $`\mathbb{A}_{K,f}`, because it meets the compact open integral adeles
in the infinite ring of integers $`\mathcal{O}_K`. This file also proves the criterion: $`G(K)` is
discrete in $`G(\mathbb{A}_{K,f})` exactly when it meets one compact neighbourhood $`U` of the
identity, for instance a compact open subgroup, in a finite set. Since the condition does not depend
on $`U`, it holds for one compact neighbourhood exactly when it holds for every one. The criterion
is {name}`Subgroup.discreteTopology_iff_finite_inter_of_isCompact` applied to the range of the
rational diagonal {name}`TauCeti.AdelicPoints.finiteDiagonal`; the points $`G(\mathbb{A}_{K,f})`
form a Hausdorff topological group in the point topology.

## Main results

* {forward}`TauCeti.AdelicPoints.isClosed_range_diagonal`: $`G(K)` is closed in $`G(\mathbb{A}_K)`.
* {forward}`TauCeti.AdelicPoints.isDiscrete_range_diagonal`: $`G(K)` is discrete in
  $`G(\mathbb{A}_K)` when $`H` is commutative of finite type.
* {forward}`TauCeti.AdelicPoints.discreteTopology_range_diagonal`: for a commutative Hopf algebra of
  finite type, $`G(K)` is a discrete subgroup of $`G(\mathbb{A}_K)`.
* {forward}`TauCeti.AdelicPoints.discreteTopology_range_finiteDiagonal_iff`: the rational points are
  discrete in the finite adelic points exactly when they meet a compact neighbourhood of the
  identity in a finite set.

## References

* B. Conrad, _Weil and Grothendieck approaches to adelic points_, Enseign. Math. (2) 58 (2012),
  Example 2.3, p. 3.
* A. Borel, _Some finiteness properties of adele groups over number fields_, Publ. Math. IHÉS 16
  (1963), §1.2, p. 7, and §1.8, p. 9.
-/

public section

open IsDedekindDomain NumberField
open scoped Topology

namespace TauCeti.AdelicPoints

section Full

variable (K H : Type*) [Field K] [NumberField K]

/-- *Rational points are closed in the adelic points.* For a number field {lean}`K` and a bialgebra
{lean}`H` over {lean}`K`, the image of the rational diagonal $`G(K) \to G(\mathbb{A}_K)` is closed.
No finiteness assumption on {lean}`H` is needed. -/
theorem isClosed_range_diagonal [Semiring H] [Bialgebra K H] :
    IsClosed (Set.range (diagonal (𝓞 K) K H)) := by
  rw [diagonal_def]
  refine AlgHom.isClosed_range_mapValue (AdeleRing.algebraMap_injective (𝓞 K) K) ?_
  simpa [← AlgHom.coe_range] using GlobalNumberFields.isClosed_principalSubgroup K

/-- *Rational points are discrete in the adelic points.* For a number field {lean}`K` and a
commutative bialgebra {lean}`H` of finite type over {lean}`K`, the image of the rational diagonal
$`G(K) \to G(\mathbb{A}_K)` is discrete. -/
theorem isDiscrete_range_diagonal [CommSemiring H] [Bialgebra K H] [Algebra.FiniteType K H] :
    IsDiscrete (Set.range (diagonal (𝓞 K) K H)) := by
  rw [diagonal_def]
  refine AlgHom.isDiscrete_range_mapValue (AdeleRing.algebraMap_injective (𝓞 K) K) ?_
  simpa [← AlgHom.coe_range, ← SetLike.isDiscrete_iff_discreteTopology] using
    GlobalNumberFields.discreteTopology_principalSubgroup K

/-- For a number field {lean}`K` and a commutative Hopf algebra {lean}`H` of finite type over
{lean}`K`, the rational points $`G(K)` form a discrete subgroup of the adelic points
$`G(\mathbb{A}_K)`. -/
instance discreteTopology_range_diagonal [CommSemiring H] [HopfAlgebra K H]
    [Algebra.FiniteType K H] : DiscreteTopology (diagonal (𝓞 K) K H).range := by
  rw [← SetLike.isDiscrete_iff_discreteTopology, MonoidHom.coe_range]
  exact isDiscrete_range_diagonal K H

end Full

section Finite

variable {R K H : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] [Semiring H] [HopfAlgebra K H]

/-- *Discreteness of rational points in the finite adelic points.* The rational points $`G(K)` are
discrete in $`G(\mathbb{A}_{K,f})` exactly when they meet a compact neighbourhood {lean}`U` of the
identity, for instance a compact open subgroup, in a finite set. -/
theorem discreteTopology_range_finiteDiagonal_iff {U : Set (FiniteAdelicPoints R K H)}
    (hU : IsCompact U) (hU1 : U ∈ 𝓝 1) :
    DiscreteTopology (finiteDiagonal R K H).range ↔
      (((finiteDiagonal R K H).range : Set (FiniteAdelicPoints R K H)) ∩ U).Finite :=
  (finiteDiagonal R K H).range.discreteTopology_iff_finite_inter_of_isCompact hU hU1

end Finite

end TauCeti.AdelicPoints
