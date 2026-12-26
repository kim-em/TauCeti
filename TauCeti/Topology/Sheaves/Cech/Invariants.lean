/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.Limits
public import TauCeti.CategoryTheory.Limits.Preserves.Shapes.SingleObj
public import TauCeti.Topology.Sheaves.Cech.Supports
import scripts.DocRoles

set_option doc.verso true

/-!
# Čech cohomology commutes with invariants of a finite group of invertible order

Let a finite group $`G` act on a presheaf $`P` on a topological space $`X`, with values in a
$`k`-linear category $`A`, where the order of $`G` is a unit of $`k`: the action is a functor
$`J \colon \operatorname{SingleObj}(G) \to ((\operatorname{Opens}(X))^{\mathrm{op}} \to A)`. Its
limit is the presheaf of invariants $`P^G`, and the action of $`G` on $`P` induces an action on the
Čech cohomology $`H^n(X; P)`. The comparison map

$`H^n(X; P^G) \longrightarrow H^n(X; P)^G`,

the map {name}`CategoryTheory.Limits.limit.post` of $`J` induced by the inclusion
$`P^G \longrightarrow P`, is an isomorphism
({forward}`TauCeti.Topology.isIso_limit_post_cechCohomology`). The reason is formal: Čech cohomology
is a $`k`-linear functor of the presheaf, and linear functors commute with invariants of finite
groups of invertible order
({name}`CategoryTheory.Limits.SingleObj.preservesLimitsOfShape_of_isUnit`), because the averaging
map $`|G|^{-1} \cdot \sum_{g \in G} g` retracts an object onto its invariants. The same holds for
the Čech cohomology $`H^n_S(X; P)` with supports in a closed subset $`S`
({forward}`TauCeti.Topology.isIso_limit_post_supportedCechCohomology_obj`), for the Čech cohomology
$`H^n_c(X; P)` with compact supports
({forward}`TauCeti.Topology.isIso_limit_post_compactSupportCechCohomology`), and for an action on a
sheaf, whose invariants are a sheaf
({forward}`TauCeti.Topology.isIso_limit_post_sheafToPresheaf_comp_cechCohomology`).

For a finite group $`\Gamma` acting on $`X` with quotient map $`\pi : X \longrightarrow X/\Gamma`
and a sheaf $`F` on $`X/\Gamma`, Pardon computes the Čech cohomology of $`X/\Gamma` as the
invariants of that of $`X` by the chain

$`H^n(X/\Gamma; F) \longrightarrow H^n(X/\Gamma; (\pi_* \pi^* F)^\Gamma) \longrightarrow H^n(X/\Gamma; \pi_* \pi^* F)^\Gamma \longrightarrow H^n(X; \pi^* F)^\Gamma`

of isomorphisms, when $`|\Gamma|` is invertible. The second map is the comparison map above, for the
action of $`\Gamma` on the sheaf $`\pi_* \pi^* F`. Over $`\mathbb{Z}` it need not be an isomorphism:
the other two maps are isomorphisms for all coefficients, while for the antipodal action of
$`\mathbb{Z}/2` on $`S^1` the composite, the pullback
$`H^1(S^1; \mathbb{Z}) \longrightarrow H^1(S^1; \mathbb{Z})^\Gamma = \mathbb{Z}` along the double
cover, is multiplication by $`2`.

## Main results

* {forward}`TauCeti.Topology.isIso_limit_post_cechCohomology`: $`H^n(X; P^G) \cong H^n(X; P)^G`.
* {forward}`TauCeti.Topology.isIso_limit_post_supportedCechCohomology_obj`:
  $`H^n_S(X; P^G) \cong H^n_S(X; P)^G`.
* {forward}`TauCeti.Topology.isIso_limit_post_compactSupportCechCohomology`:
  $`H^n_c(X; P^G) \cong H^n_c(X; P)^G`.
* {forward}`TauCeti.Topology.isIso_limit_post_sheafToPresheaf_comp_cechCohomology`: the same for an
  action on a sheaf.

## References

* J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, arXiv:1309.2370v6, Appendix A, Lemma A.4.9.
-/

public section

open CategoryTheory Limits TopologicalSpace

universe v' u u'

namespace TauCeti.Topology

variable (X : TopCat.{u}) {A : Type u'} [Category.{v'} A] [Preadditive A] [HasProducts.{u} A]
  [CategoryWithHomology A] [HasColimitsOfShape (PointOpenCover X) A] (n : ℕ)
  {k : Type*} [CommRing k] [Linear k A] {G : Type*} [Group G] [Fintype G]
  (hG : IsUnit (Fintype.card G : k))

section Cech

include hG

/-- *The Čech cohomology of the invariants is the invariants of the Čech cohomology.* For an action
{lean}`J` of a finite group {lean}`G`, whose order is a unit of {lean}`k`, on a presheaf $`P` with
values in a {lean}`k`-linear category, the map $`H^n(X; P^G) \longrightarrow H^n(X; P)^G` induced by
the inclusion of the invariants is an isomorphism. -/
theorem isIso_limit_post_cechCohomology (J : SingleObj G ⥤ (Opens X)ᵒᵖ ⥤ A) [HasLimit J]
    [HasLimit (J ⋙ cechCohomology X A n)] : IsIso (limit.post J (cechCohomology X A n)) :=
  haveI := SingleObj.preservesLimitsOfShape_of_isUnit hG (cechCohomology X A n)
  inferInstance

/-- *The Čech cohomology of the invariants of a sheaf.* For an action {lean}`J` of a finite group
{lean}`G`, whose order is a unit of {lean}`k`, on a sheaf $`F` with values in a {lean}`k`-linear
category, the invariants $`F^G` are a sheaf, and the map $`H^n(X; F^G) \longrightarrow H^n(X; F)^G`
induced by their inclusion is an isomorphism. -/
theorem isIso_limit_post_sheafToPresheaf_comp_cechCohomology [HasLimitsOfShape (SingleObj G) A]
    (J : SingleObj G ⥤ TopCat.Sheaf A X) :
    IsIso (limit.post J (sheafToPresheaf _ A ⋙ cechCohomology X A n)) :=
  haveI := SingleObj.preservesLimitsOfShape_of_isUnit hG (cechCohomology X A n)
  inferInstance

end Cech

section Supports

variable [HasKernels A]

include hG

/-- *Čech cohomology with supports commutes with invariants.* For an action {lean}`J` of a finite
group {lean}`G`, whose order is a unit of {lean}`k`, on a presheaf $`P` with values in a
{lean}`k`-linear category, and a closed subset {lean}`S`, the map
$`H^n_S(X; P^G) \longrightarrow H^n_S(X; P)^G` induced by the inclusion of the invariants is an
isomorphism. -/
theorem isIso_limit_post_supportedCechCohomology_obj (S : Closeds X)
    (J : SingleObj G ⥤ (Opens X)ᵒᵖ ⥤ A) [HasLimit J]
    [HasLimit (J ⋙ (supportedCechCohomology X A n).obj S)] :
    IsIso (limit.post J ((supportedCechCohomology X A n).obj S)) :=
  haveI := SingleObj.preservesLimitsOfShape_of_isUnit hG ((supportedCechCohomology X A n).obj S)
  inferInstance

/-- *Čech cohomology with compact supports commutes with invariants.* For an action {lean}`J` of a
finite group {lean}`G`, whose order is a unit of {lean}`k`, on a presheaf $`P` on a Hausdorff space
with values in a {lean}`k`-linear category, the map $`H^n_c(X; P^G) \longrightarrow H^n_c(X; P)^G`
induced by the inclusion of the invariants is an isomorphism. -/
theorem isIso_limit_post_compactSupportCechCohomology [T2Space X]
    [HasColimitsOfShape (Compacts X) A] (J : SingleObj G ⥤ (Opens X)ᵒᵖ ⥤ A) [HasLimit J]
    [HasLimit (J ⋙ compactSupportCechCohomology X A n)] :
    IsIso (limit.post J (compactSupportCechCohomology X A n)) :=
  haveI := SingleObj.preservesLimitsOfShape_of_isUnit hG (compactSupportCechCohomology X A n)
  inferInstance

end Supports

end TauCeti.Topology
