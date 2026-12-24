/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Adjoint.Representation.Basic
public import TauCeti.Geometry.Lie.Adjoint.Representation.Coadjoint.Stabilizer
import TauCeti.Geometry.Lie.Adjoint.Representation.Stabilizer
import TauCeti.Geometry.Lie.Subgroup.OneParameter
import TauCeti.Geometry.Lie.Subgroup.Torus.Centralizer
import scripts.DocRoles

set_option doc.verso true

/-!
# Connected adjoint and coadjoint stabilizers of compact connected Lie groups

Let $`G` be a compact connected finite-dimensional real Lie group with Lie algebra $`\mathfrak{g}`.
This file proves that the stabilizer $`Z_G(\xi) = \{g \mid \operatorname{Ad}_g \xi = \xi\}` of every
$`\xi \in \mathfrak{g}` under the adjoint representation is connected, and so is the stabilizer
$`G_{\nu} = \{g \mid \operatorname{Ad}^*_g \nu = \nu\}` of every $`\nu \in \mathfrak{g}^*` under the
coadjoint representation. These are the isotropy groups of the adjoint and coadjoint orbits, which
are therefore homogeneous spaces $`G / Z_G(\xi)` and $`G / G_{\nu}` with connected isotropy.

For any Lie group, $`Z_G(\xi)` is the centralizer of the closure $`T_{\xi}` of the one-parameter
subgroup $`t \mapsto \exp(t \xi)` ({name}`TauCeti.Lie.closedOneParameterSubgroup`): an element
commuting with every $`\exp(t(\xi))` commutes with their closure, since centralizers are closed
({name}`TauCeti.Lie.stabilizer_adjointRepresentation_eq_centralizer_closedOneParameterSubgroup`, in
{module}`TauCeti.Geometry.Lie.Adjoint.Representation.Stabilizer`). In a compact group $`T_{\xi}` is
a torus, and the centralizer of a torus in a compact connected Lie group is connected
({name}`TauCeti.Lie.IsTorus.isConnected_centralizer`).

For the coadjoint stabilizer, an {name}`TauCeti.Lie.Ad`-invariant inner product $`b` on
$`\mathfrak{g}` identifies $`\mathfrak{g}` with $`\mathfrak{g}^*` equivariantly, so that $`G_{\nu}`
is the adjoint stabilizer of the element $`X` with $`\nu = b(X, \cdot)`
({name}`TauCeti.Lie.stabilizer_coadjointRepresentation_eq_stabilizer_adjointRepresentation`,
{name}`TauCeti.Lie.exists_stabilizer_coadjointRepresentation_eq`, both in
{module}`TauCeti.Geometry.Lie.Adjoint.Representation.Coadjoint.Stabilizer`).

Connectedness of $`G` is needed: in $`O(2)` the stabilizer of $`0 \in \mathfrak{so}(2)` is all of
$`O(2)`. The statement is special to elements of the Lie algebra: in $`\operatorname{SO}(3)` the
centralizer of the group element $`\operatorname{diag}(1, -1, -1)` is a copy of $`O(2)`, which is
disconnected.

## Main results

* {forward}`TauCeti.Lie.isConnected_stabilizer_adjointRepresentation`: $`Z_G(\xi)` is connected.
* {forward}`TauCeti.Lie.isConnected_stabilizer_continuousAdjointRepresentation`: the same for the
  adjoint stabilizer of a left-invariant derivation.
* {forward}`TauCeti.Lie.isConnected_stabilizer_coadjointRepresentation`: $`G_{\nu}` is connected.

## References

* T. Bröcker and T. tom Dieck, _Representations of Compact Lie Groups_, Graduate Texts in
  Mathematics 98, Springer, 1985, Chapter IV, § 2.
-/

public section

noncomputable section

namespace TauCeti.Lie

open scoped ContDiff Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

variable [CompactSpace G]

omit [T2Space G] in
/-- *Adjoint stabilizers are connected.* In a compact connected finite-dimensional real Lie group,
the stabilizer $`\{g \mid \operatorname{Ad}_g \xi = \xi\}` of each {lean}`ξ` in the Lie algebra is
connected. -/
theorem isConnected_stabilizer_adjointRepresentation [ConnectedSpace G]
    (ξ : GroupLieAlgebra I G) :
    IsConnected ((adjointRepresentation ℝ I G).stabilizer ξ : Set G) := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  rw [stabilizer_adjointRepresentation_eq_centralizer_closedOneParameterSubgroup]
  exact (isTorus_closedOneParameterSubgroup ξ).isConnected_centralizer I

/-- *Adjoint stabilizers of left-invariant derivations are connected.* In a compact connected
finite-dimensional real Lie group, the stabilizer $`\{g \mid \operatorname{Ad}_g Y = Y\}` of each
left-invariant derivation {lean}`Y` is connected. -/
theorem isConnected_stabilizer_continuousAdjointRepresentation [ConnectedSpace G]
    (Y : LeftInvariantDerivation I G) :
    IsConnected
      ((continuousAdjointRepresentation (I := I) (G := G)).toRepresentation.stabilizer Y :
        Set G) := by
  rw [stabilizer_continuousAdjointRepresentation_eq_stabilizer_adjointRepresentation]
  exact isConnected_stabilizer_adjointRepresentation _

omit [T2Space G] in
/-- *Coadjoint stabilizers are connected.* In a compact connected finite-dimensional real Lie group,
the coadjoint stabilizer $`G_{\nu} = \{g \mid \operatorname{Ad}^*_g \nu = \nu\}` of each {lean}`ν`
in the dual of the Lie algebra is connected. -/
theorem isConnected_stabilizer_coadjointRepresentation [ConnectedSpace G]
    (ν : Module.Dual ℝ (GroupLieAlgebra I G)) :
    IsConnected ((coadjointRepresentation ℝ I G).stabilizer ν : Set G) := by
  obtain ⟨X, hX⟩ := exists_stabilizer_coadjointRepresentation_eq ν
  rw [hX]
  exact isConnected_stabilizer_adjointRepresentation X

end TauCeti.Lie
