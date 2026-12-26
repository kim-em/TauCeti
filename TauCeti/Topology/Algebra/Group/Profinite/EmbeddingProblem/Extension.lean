/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.Profinite.EmbeddingProblem.Projective
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.Extension
public import TauCeti.Topology.Algebra.GroupExtension.Splitting
import scripts.DocRoles

set_option doc.verso true

/-!
# Extensions of a projective pro-$`p` group split

Let $`G` be a projective pro-$`p` group: every continuous homomorphism from $`G` into a quotient of
a profinite pro-$`p` group lifts continuously ({name}`TauCeti.IsProjective`). An extension
$`1 \to M \to E \to G \to 1` of topological groups with profinite total group $`E` and pro-$`p`
kernel $`M` has pro-$`p` total group, so projectivity lifts the identity of $`G` through the
projection $`E \twoheadrightarrow G` to a continuous homomorphic section: the extension splits
({forward}`GroupExtension.exists_splitting_continuous_of_isProjective`). Only the Hausdorff
topological group structure of $`G` enters; profiniteness of $`G` is not needed.

Read through the classification of profinite extensions by continuous $`H^2`, the splitting is the
vanishing of $`H^2(G, M)` for every profinite pro-$`p` abelian $`G`-module $`M`, proved in
{module -checked}`TauCeti.Topology.Algebra.Group.Profinite.EmbeddingProblem.Cohomology`. The free
pro-$`p` groups, on a type or on a pointed profinite space, are projective, and the splitting of
their extensions in {module -checked}`TauCeti.Topology.Algebra.Group.Profinite.Free.Extension` is
the instance of this statement at $`\operatorname{freeProP}(p, X)`.

## Main results

* {forward}`GroupExtension.exists_splitting_continuous_of_isProjective`: every profinite extension
  of a projective pro-$`p` group by a pro-$`p` group splits by a continuous homomorphic section.

## References

* J.-P. Serre, _Galois Cohomology_, Ch. I, §5.9.
* L. Ribes and P. Zalesskii, _Profinite Groups_, 2nd ed., Section 7.6.
-/

public section

namespace GroupExtension

open TauCeti

universe u v

variable {p : ℕ} {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-! ### Extensions split -/

section Splitting

variable [T2Space G] {M : Type*} [Group M] [TopologicalSpace M]
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E]
  [TotallyDisconnectedSpace E]

/-- *Extensions of a projective pro-{lean}`p` group by a pro-{lean}`p` group split.* An extension
$`1 \to M \to E \to G \to 1` of topological groups with profinite total group and pro-{lean}`p`
kernel, over a projective pro-{lean}`p` Hausdorff group {lean}`G`, has a continuous homomorphic
section: the total group is pro-{lean}`p`, and projectivity lifts the identity of {lean}`G` through
the projection. -/
theorem exists_splitting_continuous_of_isProjective
    (S : GroupExtension M E G) (hinl : Continuous S.inl) (hrh : Continuous S.rightHom)
    (hM : IsProP p M) (hG : IsProP p G) (hproj : IsProjective.{u, v, u} p G) :
    ∃ s : S.Splitting, Continuous ⇑s := by
  have hE : IsProP p E :=
    S.isProP hinl (MonoidHom.isOpenQuotientMap_of_isQuotientMap
      (Topology.IsQuotientMap.of_surjective_continuous S.rightHom_surjective hrh)).isOpenMap hM hG
  obtain ⟨σ, hσ⟩ := hproj.exists_continuous_lift hE ⟨S.rightHom, hrh⟩ S.rightHom_surjective
    (ContinuousMonoidHom.id G)
  obtain ⟨s, hs, -⟩ := S.exists_splitting_continuous_of_comp_eq_id σ
    (congrArg ContinuousMonoidHom.toMonoidHom hσ)
  exact ⟨s, hs⟩

end Splitting

end GroupExtension
