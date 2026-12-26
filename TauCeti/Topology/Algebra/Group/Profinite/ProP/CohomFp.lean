/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.TrivialFp.Explicit
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.DualRank
import scripts.DocRoles

set_option doc.verso true

/-!
# $`H^1(G, \mathbb{F}_p)` of a pro-$`p` group and its generator rank

For a profinite pro-$`p` group $`G`, the dimension of $`H^1(G, \mathbb{F}_p)` over $`\mathbb{F}_p`
is the topological generator rank of $`G`: the cohomology $`\operatorname{cohomFp}(p, G, 1)` is the
continuous $`\mathbb{F}_p`-dual of $`G` ({name}`TauCeti.cohomFpLinearEquivContinuousZModDual`),
whose dimension Burnside's basis theorem reads as the rank
({name}`TauCeti.IsProP.topologicalGeneratorRank_eq_rank_continuousZModDual`). The identity is stated
first for cardinals, with no finiteness hypothesis, and then for the natural-number rank of a
topologically finitely generated group; in between, $`H^1(G, \mathbb{F}_p)` is finite-dimensional
exactly when $`G` is topologically finitely generated. These are the statements through which a
finite-dimensionality hypothesis on $`H^1(G, \mathbb{F}_p)`, such as the one in the definition of a
Demushkin group, is converted into finite generation and a rank.

## Main results

* {forward}`TauCeti.IsProP.rank_cohomFp_one`: $`\dim_{\mathbb{F}_p} H^1(G, \mathbb{F}_p) = d(G)` as
  cardinals.
* {forward}`TauCeti.IsProP.finite_cohomFp_one_iff`: $`H^1(G, \mathbb{F}_p)` is finite-dimensional
  exactly when $`G` is topologically finitely generated.
* {forward}`TauCeti.IsProP.finrank_cohomFp_one`: $`\dim_{\mathbb{F}_p} H^1(G, \mathbb{F}_p) = d(G)`
  for a topologically finitely generated pro-$`p` group.

## References

* J.-P. Serre, _Galois Cohomology_, I §4.2.
* J. Neukirch, A. Schmidt and K. Wingberg, _Cohomology of Number Fields_, (3.9.1).
-/

public section

namespace TauCeti

universe u

variable {p : ℕ} [Fact p.Prime] {G : Type u} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]

/-- *The dimension of $`H^1(G, \mathbb{F}_p)` is the topological generator rank*, for a profinite
pro-{lean}`p` group {lean}`G`, as an identity of cardinals with no finiteness hypothesis. -/
theorem IsProP.rank_cohomFp_one (hG : IsProP p G) :
    Module.rank (ZMod p) (cohomFp p G 1) = topologicalGeneratorRank G := by
  rw [hG.topologicalGeneratorRank_eq_rank_continuousZModDual]
  exact (cohomFpLinearEquivContinuousZModDual p G).rank_eq

/-- *$`H^1(G, \mathbb{F}_p)` is finite-dimensional exactly when {lean}`G` is topologically finitely
generated*, for a profinite pro-{lean}`p` group {lean}`G`. -/
theorem IsProP.finite_cohomFp_one_iff (hG : IsProP p G) :
    Module.Finite (ZMod p) (cohomFp p G 1) ↔ IsTopologicallyFinitelyGenerated G := by
  rw [← Module.rank_lt_aleph0_iff, hG.rank_cohomFp_one, topologicalGeneratorRank_lt_aleph0_iff]

/-- *The dimension of $`H^1(G, \mathbb{F}_p)` is the topological generator rank*, for a
topologically finitely generated profinite pro-{lean}`p` group {lean}`G`. -/
theorem IsProP.finrank_cohomFp_one (hG : IsProP p G) (hfg : IsTopologicallyFinitelyGenerated G) :
    Module.finrank (ZMod p) (cohomFp p G 1) = topologicalGeneratorRankNat G hfg := by
  rw [Module.finrank, hG.rank_cohomFp_one,
    ← topologicalGeneratorRankNat_eq_topologicalGeneratorRank, Cardinal.toNat_natCast]

end TauCeti
