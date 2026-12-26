/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Torsion.Basic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Coinduced.FiniteIndex
public import TauCeti.RepresentationTheory.Homological.ContCohomology.LowDegree
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.Basic
public import TauCeti.Topology.Algebra.GroupAction.Discrete
import scripts.DocRoles

set_option doc.verso true

/-!
# $`H^0` is co-effaceable on the finite modules of an infinite pro-$`p` group

Let $`G` be an infinite pro-$`p` group and $`M` a finite discrete $`p`-primary torsion $`G`-module.
Then $`M` is a quotient of a finite discrete $`G`-module $`M_1` in such a way that no nonzero
invariant of $`M` lifts to an invariant of $`M_1`: the map $`H^0(G, M_1) \to H^0(G, M)` induced by
the surjection $`M_1 \to M` is zero. The functor $`H^0` is _co-effaceable_ on this category of
coefficients.

The module $`M_1` is the coinduced module $`\operatorname{Coind}_V^G M` of
{name}`TauCeti.DiscreteCoind` along an open subgroup $`V`, and the surjection is the trace
{name}`TauCeti.DiscreteCoind.trace`. The choice of $`V` is the whole content. Fix an open normal
subgroup $`U` acting trivially on $`M`. Since $`G` is infinite and pro-$`p`, $`U` contains open
normal subgroups $`V` of arbitrarily large $`p`-power relative index $`[U : V]`
({name}`TauCeti.IsProP.exists_openNormalSubgroup_le_pow_dvd_relIndex`). A $`G`-invariant element of
$`\operatorname{Coind}_V^G M` is a constant function with value $`m \in M`, and its trace is the
norm $`\sum_{q \in G / V} \tilde{q} \cdot m` (with $`\tilde{q}` a chosen representative of $`q`),
which groups into $`[U : V]` copies of the norm along $`G / U` because $`U` fixes $`m`
({name}`TauCeti.DiscreteCoind.trace_eq_relIndex_nsmul_of_forall_smul_eq`). Once $`[U : V]` is
divisible by the exponent of $`M`, this vanishes.

Co-effaceability of $`H^0` is the step of Tate's duality argument for the cohomological dimension of
a Demushkin group that upgrades the surjectivity of the duality map
$`H^0(G, M) \to H^2(G, M^\vee)^\vee` to injectivity: the connecting map of
$`0 \to K \to \operatorname{Coind}_V^G M \to M \to 0` embeds $`H^0(G, M)` into $`H^1(G, K)`, where
the duality map is already known to be bijective. The hypothesis that $`G` is infinite is used and
cannot be dropped: for a finite group $`G` the module $`\mathbb{F}_p[G]` is projective, so every
$`G`-equivariant surjection onto it splits and its invariants lift. In the proof, infinitude is what
supplies open normal subgroups of arbitrarily large $`p`-power relative index.

## Main results

* {forward}`TauCeti.IsProP.exists_isOpen_trace_eq_zero_of_mem_H0`: *co-effaceability of $`H^0`*. For
  a finite discrete $`p`-primary torsion module $`M` over an infinite pro-$`p` group there is an
  open subgroup $`V` of finite index such that the trace $`\operatorname{Coind}_V^G M \to M`
  vanishes on the $`G`-invariants.

## References

* J.-P. Serre, _Structure de certains pro-p-groupes (d'après Demuškin)_, Séminaire Bourbaki 8
  (1962–1964), exp. 252, §9.1.
* J.-P. Serre, _Galois Cohomology_, Ch. I, §4.5.
-/

public section

namespace TauCeti

open ContCohomology

universe u v

variable {p : ℕ} [Fact p.Prime] {G : Type u} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] [Infinite G]

/-- *$`H^0` is co-effaceable on the finite modules of an infinite pro-{lean}`p` group.* For a finite
discrete {lean}`p`-primary torsion {lean}`G`-module {lean}`M` there is an open subgroup $`V` of
finite index such that the trace $`\operatorname{Coind}_V^G M \to M`, a {lean}`G`-equivariant
surjection, vanishes on the {lean}`G`-invariants: the induced map
$`H^0(G, \operatorname{Coind}_V^G M) \to H^0(G, M)` is zero. -/
theorem IsProP.exists_isOpen_trace_eq_zero_of_mem_H0 (hG : IsProP p G) (M : Type v)
    [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M] [DistribMulAction G M]
    [ContinuousSMul G M] [Finite M] (hM : IsAddPGroup p M) :
    ∃ (V : Subgroup G) (_ : V.FiniteIndex), IsOpen (V : Set G) ∧
      ∀ f ∈ H0 G (DiscreteCoind G V M), DiscreteCoind.trace G V M f = 0 := by
  obtain ⟨k, hk⟩ := isAddPGroup_iff_exists_pow_nsmul_eq_zero.1 hM
  obtain ⟨U, hU⟩ := exists_openNormalSubgroup_smul_eq_self_range (G := G) (id : M → M)
  obtain ⟨V, hVU, hdvd⟩ := hG.exists_openNormalSubgroup_le_pow_dvd_relIndex U k
  have : V.toSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  refine ⟨V.toSubgroup, inferInstance, V.isOpen, fun f hf ↦ ?_⟩
  refine DiscreteCoind.trace_eq_zero_of_forall_smul_eq hVU (fun u hu ↦ hU u hu (f 1)) (fun m ↦ ?_)
    ((FixedPoints.mem_addSubgroup _ _ f).1 hf)
  obtain ⟨c, hc⟩ := hdvd
  rw [hc, mul_nsmul, hk, nsmul_zero]

end TauCeti
