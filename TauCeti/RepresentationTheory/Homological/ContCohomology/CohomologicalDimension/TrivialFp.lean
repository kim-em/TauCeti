/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.SuccPred.ENat
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologicalDimension.Basic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.RestrictScalars
public import TauCeti.RepresentationTheory.Homological.ContCohomology.TrivialFp
import scripts.DocRoles

set_option doc.verso true

/-!
# Cohomological dimension and trivial $`\mathbb{F}_p` coefficients

The vanishing predicate behind the $`p`-cohomological dimension
$`cd_p(G) = \operatorname{cohomologicalDimensionAt}(p, G)` quantifies over all discrete $`p`-primary
torsion $`G`-modules $`M`, with the continuous cohomology of
$`\operatorname{ofDiscreteModule}(\mathbb{Z}, G, M)`, while the coefficient object of the pro-$`p`
theory is the representation $`\operatorname{trivialFp}(p, G)` of $`G` on $`\mathbb{F}_p` over the
scalars {forward_lean}`ZMod p`, with cohomology $`\operatorname{cohomFp}(p, G, n)`. This file
connects the two. The carrier of $`\operatorname{trivialFp}(p, G)` is a discrete trivial $`G`-module
whose {name}`Nat.card` is $`p`, hence $`p`-primary torsion, and its $`\mathbb{Z}`-cohomology
vanishes exactly when $`\operatorname{cohomFp}(p, G, n)` does
({name}`TauCeti.ContCohomology.subsingleton_continuousCohomology_ofDiscreteModule_iff`). Hence
$`cd_p G \le n` forces $`H^m(G, \mathbb{F}_p) = 0` for every $`m > n`, and, contrapositively, a
nonvanishing $`H^n(G, \mathbb{F}_p)` bounds $`cd_p G` from below by $`n`.

These are the two implications valid for every topological group. For a pro-$`p` group the first one
is an equivalence, by dévissage; that is the pro-$`p` reduction of $`cd_p` in
{module -checked}`TauCeti.Topology.Algebra.Group.Profinite.ProP.CohomologicalDimension`. The
dévissage runs on the trivial discrete $`G`-modules of prime order $`p`, and the results here
identify their cohomology with $`\operatorname{cohomFp}(p, G, n)`: such a module is cyclic of order
$`p`, hence $`G`-equivariantly isomorphic to the carrier of $`\operatorname{trivialFp}(p, G)`, so
its cohomology is additively equivalent to $`\operatorname{cohomFp}(p, G, n)`
({forward}`TauCeti.nonempty_cohomFp_addEquiv_of_natCard_eq`), and in particular vanishes, or is
finite, exactly when $`\operatorname{cohomFp}(p, G, n)` does. The equivalence depends on a choice of
generator of the module, and only its existence is recorded.

## Main results

* {forward}`TauCeti.isAddPGroup_trivialFp_V`: the carrier of $`\operatorname{trivialFp}(p, G)` is
  $`p`-primary torsion.
* {forward}`TauCeti.nonempty_cohomFp_addEquiv_of_natCard_eq`: the cohomology of $`\mathbb{F}_p` is
  additively equivalent to the cohomology of any trivial discrete $`G`-module of prime order $`p`.
* {forward}`TauCeti.subsingleton_continuousCohomology_iff_subsingleton_cohomFp_of_natCard_eq`,
  {forward}`TauCeti.finite_continuousCohomology_iff_finite_cohomFp_of_natCard_eq`: the cohomology of
  a trivial discrete $`G`-module of prime order $`p` vanishes, resp. is finite, exactly when that of
  $`\mathbb{F}_p` does.
* {forward}`TauCeti.CohomologicalDimensionLE.subsingleton_cohomFp`,
  {forward}`TauCeti.subsingleton_cohomFp_of_cohomologicalDimensionAt_le`: $`cd_p G \le n` gives
  $`H^m(G, \mathbb{F}_p) = 0` for $`m > n`.
* {forward}`TauCeti.le_cohomologicalDimensionAt_of_nontrivial_cohomFp`:
  $`H^n(G, \mathbb{F}_p) \ne 0` gives $`n \le cd_p G`.

## References

* J.-P. Serre, _Galois Cohomology_, Ch. I, §3.1 and §4.1.
* J. Neukirch, A. Schmidt, K. Wingberg, _Cohomology of Number Fields_, 2nd ed., (3.3.2).
-/

public section

namespace TauCeti

open ContCohomology

universe u

variable (p : ℕ) (G : Type u)

section Monoid

variable [Monoid G]

/-- The carrier of {lean}`trivialFp p G` is {lean}`p`-primary torsion, its {name}`Nat.card` being
{lean}`p`. -/
theorem isAddPGroup_trivialFp_V : IsAddPGroup p (trivialFp p G).V :=
  IsAddPGroup.of_card ((natCard_trivialFp_V p G).trans (pow_one p).symm)

end Monoid

variable {p G} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

attribute [local instance] TopRep.distribMulAction continuousSMul_trivialFp

section PrimeOrder

variable [Fact p.Prime] (A : Type u) [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
  [DistribMulAction G A] (hA : Nat.card A = p) (htriv : ∀ (g : G) (a : A), g • a = a) (n : ℕ)

include hA htriv

/-- *The cohomology of $`\mathbb{F}_p` is that of any trivial discrete {lean}`G`-module of prime
order {lean}`p`.* Such a module {lean}`A` is cyclic of order {lean}`p`, hence
{lean}`G`-equivariantly isomorphic to the carrier of {lean}`trivialFp p G` once a generator is
chosen, and the cohomology of that carrier as a discrete $`\mathbb{Z}`-module is
{lean}`cohomFp p G n`. The equivalence depends on the choice of generator, so only its existence is
recorded. -/
theorem nonempty_cohomFp_addEquiv_of_natCard_eq :
    Nonempty (cohomFp p G n ≃+ continuousCohomology n (ofDiscreteModule ℤ G A)) := by
  obtain ⟨a, ha⟩ := (isAddCyclic_of_prime_card hA).exists_generator
  let e : (trivialFp p G).V ≃ₗ[ℤ] A :=
    ((trivialFpEquiv p G).toAddEquiv.trans (zmodAddEquivOfGenerator ha hA)).toIntLinearEquiv
  have he : ∀ (g : G) (m : (trivialFp p G).V), e (g • m) = g • e m := fun g m ↦ by
    rw [smul_trivialFp_V, htriv]
  exact ⟨(ofDiscreteModuleRestrictScalarsIntEquiv (trivialFp p G) n).symm.trans
    ((ContinuousCohomology.continuousCohomologyFunctor ℤ G n).mapIso
      (ofDiscreteModuleIso e he)).toContinuousLinearEquiv.toAddEquiv⟩

/-- *The cohomology of a trivial discrete {lean}`G`-module of prime order {lean}`p` vanishes exactly
when that of $`\mathbb{F}_p` does.* -/
theorem subsingleton_continuousCohomology_iff_subsingleton_cohomFp_of_natCard_eq :
    Subsingleton (continuousCohomology n (ofDiscreteModule ℤ G A)) ↔
      Subsingleton (cohomFp p G n) :=
  let ⟨e⟩ := nonempty_cohomFp_addEquiv_of_natCard_eq A hA htriv n
  e.toEquiv.subsingleton_congr.symm

/-- *The cohomology of a trivial discrete {lean}`G`-module of prime order {lean}`p` is finite
exactly when that of $`\mathbb{F}_p` is.* -/
theorem finite_continuousCohomology_iff_finite_cohomFp_of_natCard_eq :
    Finite (continuousCohomology n (ofDiscreteModule ℤ G A)) ↔ Finite (cohomFp p G n) :=
  let ⟨e⟩ := nonempty_cohomFp_addEquiv_of_natCard_eq A hA htriv n
  e.toEquiv.finite_iff.symm

end PrimeOrder

/-- If $`H^i(G, M)` vanishes for every $`i > n` and every discrete {lean}`p`-primary torsion
{lean}`G`-module $`M`, then $`H^m(G, \mathbb{F}_p)` vanishes for every $`m > n`. -/
theorem CohomologicalDimensionLE.subsingleton_cohomFp {n : ℕ}
    (h : CohomologicalDimensionLE.{u} p G n) {m : ℕ} (hm : n < m) : Subsingleton (cohomFp p G m) :=
  (subsingleton_continuousCohomology_ofDiscreteModule_iff (trivialFp p G) m).1
    (cohomologicalDimensionLE_iff.1 h _ (isAddPGroup_trivialFp_V p G) m hm)

/-- *$`cd_p G \le n` kills $`H^m(G, \mathbb{F}_p)` above {lean}`n`.* -/
theorem subsingleton_cohomFp_of_cohomologicalDimensionAt_le {n : ℕ}
    (h : cohomologicalDimensionAt.{u} p G ≤ n) {m : ℕ} (hm : n < m) :
    Subsingleton (cohomFp p G m) :=
  ((cohomologicalDimensionAt_le_iff p G n).1 h).subsingleton_cohomFp hm

/-- *A nonvanishing $`H^n(G, \mathbb{F}_p)` bounds $`cd_p G` from below*: $`n \le cd_p G`. -/
theorem le_cohomologicalDimensionAt_of_nontrivial_cohomFp {n : ℕ} (h : Nontrivial (cohomFp p G n)) :
    (n : ℕ∞) ≤ cohomologicalDimensionAt.{u} p G := by
  cases n with
  | zero => simp
  | succ m =>
    refine le_of_not_gt fun hlt ↦ not_nontrivial_iff_subsingleton.2 ?_ h
    exact subsingleton_cohomFp_of_cohomologicalDimensionAt_le
      ((ENat.lt_add_one_iff (ENat.natCast_ne_top m)).1 (by exact_mod_cast hlt)) m.lt_succ_self

end TauCeti
