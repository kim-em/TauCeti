/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Topology.Algebra.Group.Profinite.ProP.Frattini.Step
public import TauCeti.Topology.Algebra.Group.FrattiniSeries
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.LowerCentralSeries
import scripts.DocRoles

set_option doc.verso true

/-!
# The Frattini series of a profinite group

The Frattini series $`\Phi_k` = {name}`TauCeti.proPFrattiniSeries` $`p`, $`G`, $`k` of a topological
group is defined and studied for arbitrary topological groups in
{module}`TauCeti.Topology.Algebra.Group.FrattiniSeries`. This file adds what holds for a profinite
group $`G` and a prime $`p`.

For a prime $`p` and a closed subgroup $`H` of a profinite group, one step of the recursion is the
honest Frattini subgroup of $`H`, transported to the ambient group along the inclusion
({name}`TauCeti.proPFrattiniStep_eq_map_proPFrattini`), so $`\Phi_{k+1} = \Phi(\Phi_k)`; in
particular $`\Phi_1 = \operatorname{proPFrattini}(p, G)`.

The Frattini series and the lower $`p`-series $`\lambda_k` = {name}`TauCeti.pLowerCentralSeries`
$`p`, $`G`, $`k` *interleave*: the two steps differ only in that the Frattini step takes commutators
inside the subgroup while the lower $`p`-series step takes them against the whole group, so
$`\Phi_k \le \lambda_k` always; and in a topologically finitely generated pro-$`p` group every
$`\Phi_k` is open, so conversely every $`\Phi_k` contains a $`\lambda_j`. The two series are
therefore cofinal in one another, and both are neighbourhood bases of $`1`; the arguments that run
level by level along one of them run equally along the other.

Cofinality of the Frattini series among the open normal subgroups of a pro-$`p` group needs no
finite generation, because $`\Phi_k \le \lambda_k` and the lower $`p`-series is already cofinal. So
the $`\Phi_k` have trivial intersection in any pro-$`p` group and such a group is the inverse limit
of its quotients $`G / \Phi_k`. With finite generation the quotients are finite $`p`-groups. Without
finite generation the terms need not be open: an infinite product of copies of $`\mathbb{Z} / p` has
$`\Phi_1 = 1`.

## Main results

* {forward}`TauCeti.proPFrattiniSeries_succ_eq_map_proPFrattini`: for a prime $`p` the step is the
  pro-$`p` Frattini subgroup of the previous term
  ({name}`TauCeti.proPFrattiniStep_eq_map_proPFrattini`, in
  {module}`TauCeti.Topology.Algebra.Group.Profinite.ProP.Frattini.Step`), so the series is the
  iterated Frattini subgroup; {forward}`TauCeti.proPFrattiniSeries_one` is the case
  $`\Phi_1 = \Phi(G)`, in simp-normal form {forward}`TauCeti.proPFrattiniStep_top_eq_proPFrattini`.
* {forward}`TauCeti.IsProP.exists_pLowerCentralSeries_le_proPFrattiniSeries`: together with
  {name}`TauCeti.proPFrattiniSeries_le_pLowerCentralSeries` this is the interleaving of the Frattini
  series with the lower $`p`-series.
* {forward}`TauCeti.IsTopologicallyFinitelyGenerated.isOpen_proPFrattiniSeries`: in a topologically
  finitely generated profinite group every $`\Phi_k` is open, so
  {forward}`TauCeti.IsTopologicallyFinitelyGenerated.finite_quotient_proPFrattiniSeries` and, for a
  pro-$`p` group, {forward}`TauCeti.IsProP.isPGroup_quotient_proPFrattiniSeries`.
* {forward}`TauCeti.IsProP.exists_proPFrattiniSeries_le`: in a pro-$`p` group every open normal
  subgroup contains a term of the Frattini series, so
  {forward}`TauCeti.IsProP.iInf_proPFrattiniSeries_eq_bot`.
* {forward}`TauCeti.IsProP.existsUnique_forall_mk_eq_proPFrattiniSeries`: a pro-$`p` group is the
  inverse limit of its quotients $`G / \Phi_k`.
* {forward}`TauCeti.IsProP.hasAntitoneBasis_nhds_one_proPFrattiniSeries`: in a topologically
  finitely generated pro-$`p` group the Frattini series is a neighbourhood basis of $`1`.

## References

* L. Ribes and P. Zalesskii, _Profinite Groups_, Section 2.8, Proposition 2.8.13.
* J. D. Dixon, M. P. F. du Sautoy, A. Mann and D. Segal, _Analytic pro-$`p` groups_, Section 1.2.
-/

public section

namespace TauCeti

open Subgroup
open scoped commutatorElement

variable {p : ℕ} {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

/-- *The Frattini series is the iterated pro-{lean}`p` Frattini subgroup.* For a prime {lean}`p` and
a profinite group, $`\Phi_{k+1}` is the pro-{lean}`p` Frattini subgroup of $`\Phi_k`, viewed inside
the ambient group along the inclusion. -/
theorem proPFrattiniSeries_succ_eq_map_proPFrattini (hp : p.Prime) (k : ℕ) :
    proPFrattiniSeries p G (k + 1) =
      (proPFrattini p (proPFrattiniSeries p G k)).map (proPFrattiniSeries p G k).subtype := by
  rw [proPFrattiniSeries_succ,
    proPFrattiniStep_eq_map_proPFrattini hp (isClosed_proPFrattiniSeries k)]

/-- The Frattini step at the whole group of a profinite group is its pro-{lean}`p` Frattini
subgroup. This is the simp-normal form of {forward}`TauCeti.proPFrattiniSeries_one`:
{name}`TauCeti.proPFrattiniSeries_succ` and {name}`TauCeti.proPFrattiniSeries_zero` rewrite
$`\Phi_1` to $`\operatorname{proPFrattiniStep}(p) \top`, and this lemma carries it on to
{lean}`proPFrattini p G`. -/
@[simp]
theorem proPFrattiniStep_top_eq_proPFrattini (hp : p.Prime) :
    proPFrattiniStep p (⊤ : Subgroup G) = proPFrattini p G := by
  -- At the whole group the two steps are the same closure: `⁅⊤, ⊤⁆` on both sides.
  rw [← pLowerCentralSeries_one_eq_proPFrattini hp, pLowerCentralSeries_succ,
    pLowerCentralSeries_zero, proPFrattiniStep_def, pLowerCentralStep_def]

/-- The first term of the Frattini series of a profinite group is its pro-{lean}`p` Frattini
subgroup. -/
theorem proPFrattiniSeries_one (hp : p.Prime) :
    proPFrattiniSeries p G 1 = proPFrattini p G := by
  rw [proPFrattiniSeries_succ, proPFrattiniSeries_zero, proPFrattiniStep_top_eq_proPFrattini hp]

/-- *Openness of the Frattini series.* For a prime {lean}`p`, in a topologically finitely generated
profinite group every term of the Frattini series is open. -/
theorem IsTopologicallyFinitelyGenerated.isOpen_proPFrattiniSeries
    (hG : IsTopologicallyFinitelyGenerated G) (hp : p.Prime) (k : ℕ) :
    IsOpen (proPFrattiniSeries p G k : Set G) := by
  induction k with
  | zero => rw [proPFrattiniSeries_zero, coe_top]; exact isOpen_univ
  | succ k ih =>
    rw [proPFrattiniSeries_succ_eq_map_proPFrattini hp]
    exact hG.isOpen_map_subtype_proPFrattini p ⟨_, ih⟩

/-- For a prime {lean}`p`, in a topologically finitely generated profinite group every quotient
$`G / \Phi_k` is finite. -/
theorem IsTopologicallyFinitelyGenerated.finite_quotient_proPFrattiniSeries
    (hG : IsTopologicallyFinitelyGenerated G) (hp : p.Prime) (k : ℕ) :
    Finite (G ⧸ proPFrattiniSeries p G k) :=
  quotient_finite_of_isOpen _ (hG.isOpen_proPFrattiniSeries hp k)

/-- For a prime {lean}`p`, in a topologically finitely generated pro-{lean}`p` group every quotient
$`G / \Phi_k` is a finite {lean}`p`-group. -/
theorem IsProP.isPGroup_quotient_proPFrattiniSeries (hG : IsProP p G)
    (hfg : IsTopologicallyFinitelyGenerated G) (hp : p.Prime) (k : ℕ) :
    IsPGroup p (G ⧸ proPFrattiniSeries p G k) :=
  isProP_iff.mp hG ⟨⟨proPFrattiniSeries p G k, hfg.isOpen_proPFrattiniSeries hp k⟩,
    inferInstance⟩

/-! ### Cofinality of the Frattini series in a pro-$`p` group -/

open Filter Topology

omit [TotallyDisconnectedSpace G] in
/-- *Cofinality of the Frattini series.* In a compact pro-{lean}`p` group every open normal subgroup
contains a term of the Frattini series. No finite generation is needed. -/
theorem IsProP.exists_proPFrattiniSeries_le (hG : IsProP p G) (hp : p.Prime)
    (U : OpenNormalSubgroup G) : ∃ k, proPFrattiniSeries p G k ≤ U.toSubgroup := by
  obtain ⟨k, hk⟩ := hG.exists_pLowerCentralSeries_le hp U
  exact ⟨k, (proPFrattiniSeries_le_pLowerCentralSeries k).trans hk⟩

/-- In a pro-{lean}`p` group the terms of the Frattini series have trivial intersection. -/
theorem IsProP.iInf_proPFrattiniSeries_eq_bot (hG : IsProP p G) (hp : p.Prime) :
    ⨅ k, proPFrattiniSeries p G k = ⊥ := by
  refine le_bot_iff.mp ?_
  rw [← hG.iInf_pLowerCentralSeries_eq_bot hp]
  exact le_iInf fun k ↦ iInf_le_of_le k (proPFrattiniSeries_le_pLowerCentralSeries k)

/-- *The interleaving of the two series.* For a prime {lean}`p`, in a topologically finitely
generated pro-{lean}`p` group every term of the Frattini series contains a term of the lower
{lean}`p`-series. Together with {name}`TauCeti.proPFrattiniSeries_le_pLowerCentralSeries` this makes
the two series cofinal in one another. -/
theorem IsProP.exists_pLowerCentralSeries_le_proPFrattiniSeries (hG : IsProP p G)
    (hfg : IsTopologicallyFinitelyGenerated G) (hp : p.Prime) (k : ℕ) :
    ∃ j, pLowerCentralSeries p G j ≤ proPFrattiniSeries p G k :=
  hG.exists_pLowerCentralSeries_le hp
    ⟨⟨proPFrattiniSeries p G k, hfg.isOpen_proPFrattiniSeries hp k⟩, inferInstance⟩

/-- *A pro-{lean}`p` group is the inverse limit of its quotients by the Frattini series.* A sequence
of cosets of the $`\Phi_k`, compatible along the quotient maps, is realized by a unique element. -/
theorem IsProP.existsUnique_forall_mk_eq_proPFrattiniSeries (hG : IsProP p G) (hp : p.Prime)
    (x : ∀ k, G ⧸ proPFrattiniSeries p G k)
    (hcompat : ∀ (k : ℕ) (g : G), (g : G ⧸ proPFrattiniSeries p G (k + 1)) = x (k + 1) →
      (g : G ⧸ proPFrattiniSeries p G k) = x k) :
    ∃! g : G, ∀ k, (g : G ⧸ proPFrattiniSeries p G k) = x k :=
  existsUnique_forall_mk_eq_of_iInf_eq_bot isClosed_proPFrattiniSeries
    (hG.iInf_proPFrattiniSeries_eq_bot hp) x hcompat

/-- *The Frattini series is a neighbourhood basis of $`1`* in a topologically finitely generated
pro-{lean}`p` group. -/
theorem IsProP.hasAntitoneBasis_nhds_one_proPFrattiniSeries (hG : IsProP p G)
    (hfg : IsTopologicallyFinitelyGenerated G) (hp : p.Prime) :
    (𝓝 (1 : G)).HasAntitoneBasis fun k ↦ (proPFrattiniSeries p G k : Set G) :=
  hasAntitoneBasis_nhds_one_of_iInf_eq_bot proPFrattiniSeries_antitone
    (hfg.isOpen_proPFrattiniSeries hp) (hG.iInf_proPFrattiniSeries_eq_bot hp)

end TauCeti
