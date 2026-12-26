/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.ContinuousAut.CompactOpenSubgroup
public import TauCeti.Topology.Algebra.Group.Profinite.PAdicAnalytic
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.CompactOpenSubgroup
import TauCeti.Topology.Algebra.Group.Connected
import scripts.DocRoles

set_option doc.verso true

/-!
# Uniform power-subgroup levels below a compact $`p`-adic analytic level

Let $`G` be a topological group and $`p` a prime. A compact open subgroup $`K_0` of $`G` which is a
compact $`p`-adic analytic group contains an open uniform subgroup $`U` normalized by $`K_0`. The
levels $`U_r = U^{p^r}` of the lower $`p`-series of $`U`
({name}`TauCeti.CompactOpenSubgroup.pLowerCentralSeries`) then form a descending basis of open
normal uniform pro-$`p` subgroups with $`[K_0 : U_r] = [K_0 : U_0] p^{d r}`, where $`d` is the
dimension of $`K_0`. The group $`G` need not be assumed totally disconnected: it is, since $`K_0`
is.

## Main results

* {forward}`TauCeti.CompactOpenSubgroup.exists_isUniform_le_conj_smul_eq`: a compact open subgroup
  $`K_0` which is compact $`p`-adic analytic contains a uniform compact open subgroup normalized by
  $`K_0`.
* {forward}`TauCeti.CompactOpenSubgroup.exists_hasAntitoneBasis_isUniform_conj_smul_eq`: a compact
  open subgroup $`K_0` which is compact $`p`-adic analytic contains a descending neighbourhood basis
  of the identity by uniform compact open subgroups normalized by $`K_0`, with indices
  $`[K_0 : U_r] = [K_0 : U_0] p^{d r}` for the dimension $`d` of $`K_0`.

## References

* M. Emerton, *On the interpolation of systems of eigenvalues attached to automorphic Hecke
  eigenforms*, author draft of 2 January 2006, §2.1 opening, p. 20: the tower of levels over a
  normal basis of a compact open subgroup.
* P. Schneider and J. Teitelbaum, _Banach space representations and Iwasawa theory_, Israel J.
  Math. 127 (2002), §3 opening, p. 13: compact $`p`-adic analytic groups have open uniform pro-$`p`
  subgroups.
* J. D. Dixon, M. P. F. du Sautoy, A. Mann and D. Segal, _Analytic pro-$`p` groups_, second
  edition, Chapter 4: uniform groups, their power subgroups $`G^{p^k}` and the indices
  $`[G : G^{p^k}] = p^{d \cdot k}`.
-/

public section

open Filter Topology

namespace TauCeti

namespace CompactOpenSubgroup

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-! ### A uniform normal basis below a compact $`p`-adic analytic level -/

section Analytic

variable {p : ℕ} (K₀ : CompactOpenSubgroup G)

/-- *A uniform subgroup normalized by a compact {lean}`p`-adic analytic level.* A compact open
subgroup {lean}`K₀` which is a compact {lean}`p`-adic analytic group contains a uniform compact open
subgroup of {lean}`G` normalized by {lean}`K₀`: the image of an open normal uniform subgroup of
{lean}`K₀`. -/
theorem exists_isUniform_le_conj_smul_eq (hK₀ : IsCompactPAdicAnalytic p K₀.toSubgroup) :
    ∃ U : CompactOpenSubgroup G, IsUniform p U.toSubgroup ∧ U ≤ K₀ ∧
      ∀ k ∈ K₀, ContinuousAut.conj k • U = U := by
  obtain ⟨W, hW⟩ := hK₀.exists_isUniform
  refine ⟨K₀.mapOpenSubgroup W.toOpenSubgroup, ?_, K₀.mapOpenSubgroup_le _, fun k hk ↦
    conj_smul_mapOpenSubgroup_eq_self W hk⟩
  rw [toSubgroup_mapOpenSubgroup]
  exact isUniform_map_subtype_iff.mpr hW

/-- *A uniform normal basis below a compact {lean}`p`-adic analytic level.* A compact open subgroup
{lean}`K₀` which is a compact {lean}`p`-adic analytic group of dimension $`d` contains a descending
sequence of uniform compact open subgroups $`U_r`, each normalized by {lean}`K₀`, which is a
neighbourhood basis of the identity of {lean}`G` and satisfies $`[K_0 : U_r] = [K_0 : U_0] p^{d r}`.
The statement does not record which subgroups occur. The proof takes the levels
{name}`CompactOpenSubgroup.pLowerCentralSeries` of the uniform subgroup $`U_0` given by
{name}`CompactOpenSubgroup.exists_isUniform_le_conj_smul_eq`;
{name}`CompactOpenSubgroup.toSubgroup_pLowerCentralSeries_eq_map_closedPowerSubgroup` identifies
those levels with the power subgroups $`U_0^{p^r}`. -/
theorem exists_hasAntitoneBasis_isUniform_conj_smul_eq [Fact p.Prime]
    (hK₀ : IsCompactPAdicAnalytic p K₀.toSubgroup) :
    ∃ U : ℕ → CompactOpenSubgroup G, (𝓝 (1 : G)).HasAntitoneBasis (fun r ↦ (U r : Set G)) ∧
      (∀ r, IsUniform p (U r).toSubgroup) ∧ (∀ r, U r ≤ K₀) ∧
      (∀ r, ∀ k ∈ K₀, ContinuousAut.conj k • U r = U r) ∧
      ∀ r, (U r).toSubgroup.relIndex K₀.toSubgroup =
        (U 0).toSubgroup.relIndex K₀.toSubgroup * p ^ (padicAnalyticDim p K₀.toSubgroup * r) := by
  have : TotallyDisconnectedSpace K₀.toSubgroup := hK₀.totallyDisconnectedSpace
  -- `G` is totally disconnected, since its open subgroup `K₀` is.
  have : TotallyDisconnectedSpace G :=
    Subgroup.totallyDisconnectedSpace_of_isOpen (H := K₀.toSubgroup) K₀.isOpen
  obtain ⟨U, hU, hUK, hUc⟩ := K₀.exists_isUniform_le_conj_smul_eq hK₀
  have hfg := hU.isTopologicallyFinitelyGenerated
  have hUK' : U.toSubgroup ≤ K₀.toSubgroup := (toSubgroup_le U K₀).2 hUK
  refine ⟨U.pLowerCentralSeries hfg p, U.hasAntitoneBasis_nhds_one_pLowerCentralSeries hfg p
    hU.isProP, isUniform_pLowerCentralSeries hfg p hU, fun r ↦
    (U.pLowerCentralSeries_le hfg p r).trans hUK, fun r k hk ↦ ?_, fun r ↦ ?_⟩
  · -- `k` normalizes `U`, hence every level of `U`.
    exact ContinuousAut.conj_smul_compactOpenSubgroup_eq_self_of_mem_normalizer
      (U.normalizer_le_normalizer_pLowerCentralSeries hfg p r
        (ContinuousAut.conj_smul_compactOpenSubgroup_eq_self_iff_mem_normalizer.1 (hUc k hk)))
  · rw [pLowerCentralSeries_zero, ← Subgroup.relIndex_mul_relIndex _ _ _
      ((toSubgroup_le _ _).2 (U.pLowerCentralSeries_le hfg p r)) hUK',
      relIndex_pLowerCentralSeries hfg p hU, hU.padicAnalyticDim_eq_of_le U.isOpen hUK', mul_comm]

end Analytic

end CompactOpenSubgroup

end TauCeti
