/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Adjoint.Representation.Coadjoint.Basic
public import TauCeti.RepresentationTheory.Subrepresentation
import TauCeti.Order.ModularLattice.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Invariant splittings of a Lie algebra along a compact subgroup

Let $`H` be a compact subgroup of a Lie group $`G`, acting on the Lie algebra
$`\mathfrak{g} = \operatorname{GroupLieAlgebra}(I, G)` by the adjoint action, and let
$`\mathfrak{h} \le \mathfrak{k}` be $`\operatorname{Ad}(H)`-invariant subspaces of $`\mathfrak{g}`.
The adjoint representation of $`H` is semisimple
({name}`TauCeti.Lie.isSemisimpleRepresentation_adjointRepresentation_comp_subtype`, by averaging
over $`H`), so its subrepresentations form a complemented modular lattice. Taking a relative
complement of $`\mathfrak{h}` in $`\mathfrak{k}` and a complement of $`\mathfrak{k}`, as for any
flag in such a lattice ({name}`TauCeti.exists_sup_eq_and_isCompl_of_le`), gives
$`\operatorname{Ad}(H)`-invariant subspaces $`\mathfrak{m}` and $`\mathfrak{q}` with

$`\mathfrak{g} = \mathfrak{h} \oplus \mathfrak{m} \oplus \mathfrak{q}`,
$`\mathfrak{h} \oplus \mathfrak{m} = \mathfrak{k}`,

so that $`\mathfrak{m}` complements $`\mathfrak{h}` in $`\mathfrak{k}` and $`\mathfrak{q}`
complements $`\mathfrak{k}` in $`\mathfrak{g}`
({forward}`TauCeti.Lie.exists_sup_eq_and_isCompl_of_isCompact`). Neither $`G` nor $`H` need be
connected, and no $`\operatorname{Ad}(G)`-invariant inner product is assumed or produced; for
noncompact $`G` there need not be one.

A complement determines the inclusion of the dual of each summand into $`\mathfrak{g}^*`: a linear
form on a summand is extended by zero on the complementary sum, that is, composed with the
projection along it. For invariant summands this inclusion intertwines the dual of the adjoint
action of $`H` on the summand with the coadjoint action of $`H` on $`\mathfrak{g}^*`: this is
{name}`Subrepresentation.isIntertwiningMap_projectionOnto` of a complementarity hypothesis $`h`,
followed by {name}`Representation.IsIntertwiningMap.dualMap`
({name}`Representation.IsIntertwiningMap.dualMap`), since the coadjoint representation of $`H` is
the dual of its adjoint representation ({name}`TauCeti.Lie.coadjointRepresentation_def` and
{name (scope := "TauCeti.RepresentationTheory.Dual")}`Representation.dual_comp`). Applied to the
splitting above, it includes $`\mathfrak{h}^*` and $`\mathfrak{m}^*` equivariantly into
$`\mathfrak{g}^*`.

This is the linear algebra of the local model of a Hamiltonian action near an orbit with compact
stabilizer $`H` (the Marle–Guillemin–Sternberg normal form), where $`\mathfrak{k}` is the Lie
algebra of the coadjoint stabilizer of the moment map value, which contains $`\mathfrak{h}`.

## Main results

* {forward}`TauCeti.Lie.exists_sup_eq_and_isCompl_of_isCompact`: $`\operatorname{Ad}(H)`-invariant
  complements $`\mathfrak{g} = \mathfrak{h} \oplus \mathfrak{m} \oplus \mathfrak{q}` adapted to a
  flag $`\mathfrak{h} \le \mathfrak{k}` of invariant subspaces.

## References

* C.-M. Marle, _Modèle d'action hamiltonienne d'un groupe de Lie sur une variété symplectique_,
  Rend. Sem. Mat. Univ. Politec. Torino 43 (1985), 227–251.
* V. Guillemin and S. Sternberg, _A normal form for the moment map_, in *Differential Geometric
  Methods in Mathematical Physics*, Math. Phys. Stud. 6, Reidel (1984), 161–175.
* J.-P. Ortega and T. S. Ratiu, _Momentum Maps and Hamiltonian Reduction_, Progress in
  Mathematics 222, Birkhäuser (2004), Section 7.2.
-/

public section

namespace TauCeti.Lie

open scoped ContDiff Manifold

section Splitting

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H' : Type*} [TopologicalSpace H'] {I : ModelWithCorners ℝ E H'}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H' G] [Group G] [LieGroup I ∞ G]

/-- *Invariant splittings of the Lie algebra along a compact subgroup.* Let {lean}`H` be a compact
subgroup of a Lie group {lean}`G` and $`\mathfrak{h} \le \mathfrak{k}` subspaces of $`\mathfrak{g}`
invariant under $`\operatorname{Ad}(H)`. There are $`\operatorname{Ad}(H)`-invariant subspaces
$`\mathfrak{m}` and $`\mathfrak{q}` with $`\mathfrak{h} \oplus \mathfrak{m} = \mathfrak{k}` and
$`\mathfrak{k} \oplus \mathfrak{q} = \mathfrak{g}`, so that
$`\mathfrak{g} = \mathfrak{h} \oplus \mathfrak{m} \oplus \mathfrak{q}` and each summand is
complementary to the sum of the other two. -/
theorem exists_sup_eq_and_isCompl_of_isCompact {H : Subgroup G} (hH : IsCompact (H : Set G))
    {𝔥 𝔨 : Subrepresentation ((adjointRepresentation ℝ I G).comp H.subtype)} (h𝔥𝔨 : 𝔥 ≤ 𝔨) :
    ∃ 𝔪 𝔮 : Subrepresentation ((adjointRepresentation ℝ I G).comp H.subtype),
      𝔥 ⊔ 𝔪 = 𝔨 ∧ IsCompl 𝔨 𝔮 ∧ IsCompl 𝔥 (𝔪 ⊔ 𝔮) ∧ IsCompl 𝔪 (𝔥 ⊔ 𝔮) := by
  have := isSemisimpleRepresentation_adjointRepresentation_comp_subtype (I := I) hH
  exact exists_sup_eq_and_isCompl_of_le h𝔥𝔨

end Splitting

end TauCeti.Lie
