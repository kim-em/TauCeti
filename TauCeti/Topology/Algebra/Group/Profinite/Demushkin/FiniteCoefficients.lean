/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.Profinite.Demushkin.Basic
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.FiniteCohomology
import scripts.DocRoles

set_option doc.verso true

/-!
# The second cohomology of a Demushkin group with finite coefficients is finite

A Demushkin group $`G` has $`H^2(G, \mathbb{F}_p)` one-dimensional, hence finite
({name}`TauCeti.IsDemushkin.finite_cohomFp_two`). The finiteness dévissage for pro-$`p` groups
({name}`TauCeti.IsProP.finite_continuousCohomology_of_finite_cohomFp`) then makes $`H^2(G, M)`
finite for every finite discrete $`p`-primary $`G`-module $`M`, whatever the action. This holds for
every Demushkin group, including the finite one $`\mathbb{Z}/2`, and uses no bound on the
cohomological dimension of $`G`.

This is the finiteness input of Tate's duality argument for Demushkin groups (Serre, *Structure de
certains pro-p-groupes*, §9.1): the duality maps
$`H^i(G, M) \to \operatorname{Hom}(H^{2-i}(G, M^\vee), H^2(G, \mathbb{F}_p))` are compared by
counting, and the count needs $`H^2(G, M)` to be finite for the finite $`\mathbb{F}_p[G]`-modules
$`M` before the equality $`cd_p G = 2` is known.

## Main results

* {forward}`TauCeti.IsDemushkin.finite_continuousCohomology_two`,
  {forward}`TauCeti.IsDemushkin.finite_H2`: $`H^2(G, M)` is finite for every finite discrete
  $`p`-primary $`G`-module $`M`, on Mathlib's carrier and on the explicit cocycle model.

## References

* J.-P. Serre, _Structure de certains pro-p-groupes (d'après Demuškin)_, Séminaire Bourbaki
  exp. 252 (1963), §9.1.
* J. P. Labute, _Classification of Demushkin groups_, Canad. J. Math. 19 (1967), 106–132.
-/

public section

namespace TauCeti

open ContCohomology

universe u

variable {p : ℕ} [Fact p.Prime] {G : Type u} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G]

namespace IsDemushkin

variable (hG : IsDemushkin p G)
include hG

/-- *$`H^2(G, M)` of a Demushkin group is finite for every finite {lean}`p`-primary {lean}`M`*, on
Mathlib's carrier. -/
theorem finite_continuousCohomology_two (M : Type u) [AddCommGroup M] [TopologicalSpace M]
    [DiscreteTopology M] [DistribMulAction G M] [ContinuousSMul G M] [Finite M]
    (hM : IsAddPGroup p M) : Finite (continuousCohomology 2 (ofDiscreteModule ℤ G M)) :=
  have := hG.finite_cohomFp_two
  hG.isProP.finite_continuousCohomology_of_finite_cohomFp (n := 2) M hM

/-- *$`H^2(G, M)` of a Demushkin group is finite for every finite {lean}`p`-primary {lean}`M`*, on
the explicit cocycle model. -/
theorem finite_H2 (M : Type u) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction G M] [ContinuousSMul G M] [Finite M] (hM : IsAddPGroup p M) :
    Finite (H2 G M) :=
  have := hG.finite_cohomFp_two
  hG.isProP.finite_H2 M hM

end IsDemushkin

end TauCeti
