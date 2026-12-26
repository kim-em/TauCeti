/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Transgression
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.Frattini.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Transgression for extensions inside the Frattini subgroup

Let $`G` be a profinite group, $`p` a prime, and $`N` a closed normal subgroup contained in the
pro-$`p` Frattini subgroup $`\Phi(G) = \operatorname{proPFrattini}(p, G)`. Let $`M` be a discrete
abelian group killed by $`p` on which $`G` acts trivially, for instance $`\mathbb{F}_p`. Then every
continuous $`1`-cocycle on $`G` with values in $`M` is a continuous homomorphism to an elementary
abelian $`p`-group, so it vanishes on $`\Phi(G)` and hence on $`N`: *restriction
$`H^1(G, M) \to H^1(N, M)` is zero*. By exactness of the five-term sequence

```
0 → H¹(G ⧸ N, M ^ N) → H¹(G, M) → H¹(N, M) ^ (G ⧸ N) → H²(G ⧸ N, M ^ N) → H²(G, M),
```

the transgression $`H^1(N, M)^{G / N} \to H^2(G / N, M^N)` is then injective, and it is
bijective as soon as $`H^2(G, M)` vanishes.

The free pro-$`p` specialization is in
{module -checked}`TauCeti.Topology.Algebra.Group.Profinite.Free.Transgression`.

## Main results

* {forward}`TauCeti.explicitRes1_eq_zero_of_le_proPFrattini`: restriction on $`H^1` with trivial
  coefficients killed by $`p` vanishes on a subgroup of the pro-$`p` Frattini subgroup.
* {forward}`TauCeti.transgression_injective_of_le_proPFrattini`: the transgression of such a
  subgroup is injective.
* {forward}`TauCeti.transgression_bijective_of_le_proPFrattini`: it is bijective when
  $`H^2(G, M) = 0`.

## References

* J. Neukirch, A. Schmidt and K. Wingberg, _Cohomology of Number Fields_, 2nd ed., (3.9.5).
* J. P. Labute, _Classification of Demushkin groups_, Canad. J. Math. 19 (1967), §1.4.
* J.-P. Serre, _Galois Cohomology_, Chapter I, §4.3.
-/

public section

namespace TauCeti

open ContCohomology

universe u v

variable {p : ℕ} [Fact p.Prime]

section Frattini

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G]
  {M : Type v} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DiscreteTopology M] [DistribMulAction G M] [ContinuousSMul G M]

omit [ContinuousSMul G M] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- A continuous $`1`-cocycle for a trivial action on a discrete group killed by {lean}`p` vanishes
on the pro-{lean}`p` Frattini subgroup: it is a continuous homomorphism to an elementary abelian
group ({name}`TauCeti.ContCohomology.Z1EquivOfSmulEqSelf`). -/
private theorem apply_eq_zero_of_mem_proPFrattini (htriv : ∀ (g : G) (m : M), g • m = m)
    (hpM : ∀ m : M, p • m = 0) (c : Z1 G M) {g : G} (hg : g ∈ proPFrattini p G) :
    (c : G → M) g = 0 := by
  let φ := Additive.toMul (Z1EquivOfSmulEqSelf htriv c)
  have hexp : Monoid.exponent (Multiplicative M) ∣ p :=
    Monoid.exponent_multiplicative (G := M) ▸ AddMonoid.exponent_dvd_of_forall_nsmul_eq_zero hpM
  have h := φ.toMonoidHom.proPFrattini_le_comap_of_prime Fact.out φ.continuous hg
  rw [Subgroup.mem_comap, (proPFrattini_eq_bot_iff_of_discreteTopology Fact.out).mpr
    ⟨inferInstance, hexp⟩, Subgroup.mem_bot] at h
  simpa [φ] using h

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- *Restriction to a subgroup of the Frattini subgroup vanishes.* For a topological group
{lean}`G`, a subgroup {lean}`N ≤ proPFrattini p G`, and a discrete abelian group {lean}`M` killed by
{lean}`p` with trivial action, restriction $`H^1(G, M) \to H^1(N, M)` is zero. -/
theorem explicitRes1_eq_zero_of_le_proPFrattini {N : Subgroup G}
    (hN : N ≤ proPFrattini p G) (htriv : ∀ (g : G) (m : M), g • m = m)
    (hpM : ∀ m : M, p • m = 0) : explicitRes1 G M N = 0 := by
  refine AddMonoidHom.ext fun x ↦ ?_
  induction x using QuotientAddGroup.induction_on with
  | _ c =>
    rw [explicitRes1_mk, AddMonoidHom.zero_apply, H1pi_eq_zero_iff]
    convert zero_mem (B1 N M) using 1
    funext n
    simpa only [cocyclesMap1_apply, ContinuousMonoidHom.subgroupSubtype_apply,
      AddMonoidHom.id_apply, Pi.zero_apply] using
      apply_eq_zero_of_mem_proPFrattini htriv hpM c (hN n.property)

variable {N : Subgroup G} [N.Normal]

/-- *Transgression is injective below the Frattini subgroup.* For a closed normal subgroup
{lean}`N ≤ proPFrattini p G` of a profinite group and a discrete abelian group {lean}`M` killed by
{lean}`p` with trivial action, the transgression $`H^1(N, M)^{G / N} \to H^2(G / N, M^N)` is
injective. -/
theorem transgression_injective_of_le_proPFrattini (hNc : IsClosed (N : Set G))
    (hN : N ≤ proPFrattini p G) (htriv : ∀ (g : G) (m : M), g • m = m)
    (hpM : ∀ m : M, p • m = 0) : Function.Injective (transgression G M N hNc) := by
  refine (transgression_injective_iff G M N hNc).2 (AddMonoidHom.ext fun x ↦ Subtype.ext ?_)
  simp [coe_explicitResConj1, explicitRes1_eq_zero_of_le_proPFrattini hN htriv hpM]

/-- *Transgression is bijective below the Frattini subgroup when $`H^2(G, M)` vanishes.* For a
closed normal subgroup {lean}`N ≤ proPFrattini p G` of a profinite group and a discrete abelian
group {lean}`M` killed by {lean}`p` with trivial action and $`H^2(G, M) = 0`, the transgression
$`H^1(N, M)^{G / N} \to H^2(G / N, M^N)` is bijective. -/
theorem transgression_bijective_of_le_proPFrattini [Subsingleton (H2 G M)]
    (hNc : IsClosed (N : Set G)) (hN : N ≤ proPFrattini p G)
    (htriv : ∀ (g : G) (m : M), g • m = m) (hpM : ∀ m : M, p • m = 0) :
    Function.Bijective (transgression G M N hNc) :=
  ⟨transgression_injective_of_le_proPFrattini hNc hN htriv hpM,
    (transgression_surjective_iff G M N hNc).2 (AddMonoidHom.ext fun _ ↦ Subsingleton.elim _ _)⟩

end Frattini

end TauCeti
