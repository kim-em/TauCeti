/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Quotient
public import TauCeti.GroupTheory.QuotientGroup.Prod
public import TauCeti.Topology.Covering.Quotient
import TauCeti.Topology.Algebra.Group.Quotient.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Quotients of a product of topological groups by a discrete subgroup

Let $`A` and $`K` be topological groups and let $`\Gamma` be a discrete subgroup of $`A \times K`.
Write $`\Lambda = \{a \mid (a, 1) \in \Gamma\}` for the part of $`\Gamma` lying in the first factor,
the subgroup $`\operatorname{inl}_{A,K}^{-1}(\Gamma)` of $`A`. Two points $`(a, k)` and $`(a', k)`
with the same second coordinate lie in the same coset of $`\Gamma` exactly when $`a` and $`a'` lie
in the same coset of $`\Lambda`. So the projection $`A \times K \to (A \times K) / \Gamma` factors
through

$`\operatorname{prodQuotientMap}_\Gamma \colon (A / \Lambda) \times K \to (A \times K) / \Gamma`,
$`([a], k) \mapsto [(a, k)]`.

This map is a covering map ({forward}`Subgroup.isCoveringMap_prodQuotientMap`). Its fibres are in
bijection with the image $`\operatorname{snd}_{A,K}(\Gamma)` of $`\Gamma` in the second factor
({name}`Subgroup.natCard_prodQuotientMap_preimage`, in
{module}`TauCeti.GroupTheory.QuotientGroup.Prod`), so it is a finite covering when that image is
finite, for instance when $`\Gamma` is central and $`K` has finite centre
({name}`Subgroup.finite_map_snd_of_le_center`). By {name}`Subgroup.relIndex_ker`, the number of
sheets is the index of $`\Lambda \times 1 = \Gamma \sqcap \ker \operatorname{snd}` in $`\Gamma`.

When $`A` is contractible, the homotopy groups of $`(A \times K) / \Gamma` of dimension at least two
are those of $`K`; see {module -checked}`TauCeti.AlgebraicTopology.EilenbergMacLane.QuotientProd`.

This is the topological-group form of the decomposition of a compact connected Lie group $`G` with
universal cover $`\mathbb{R}^r \times K`, $`K` compact, simply connected and semisimple, and deck
group $`\Gamma`: the quotient map $`(\mathbb{R}^r / \Lambda) \times K \to G` is a finite covering of
$`G` by the product of a torus and $`K`. That $`\Lambda` is a full lattice when
$`(\mathbb{R}^r \times K) / \Gamma` is compact is
{name (scope := "TauCeti.Algebra.Module.ZLattice.Prod.Quotient")}`Subgroup.isZLattice_toAddSubgroup'_comap_inl`.

## Main declarations

* {forward}`Subgroup.continuous_prodQuotientMap`: the map
  $`(A / \Lambda) \times K \to (A \times K) / \Gamma` is continuous.
* {forward}`Subgroup.isCoveringMap_prodQuotientMap`: it is a covering map.
* {forward}`Subgroup.compactSpace_quotient_map_snd`: if $`(A \times K) / \Gamma` is compact, so is
  the quotient of $`K` by the image of $`\Gamma`.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §6.4 (Example 6.30 and
  Proposition 6.31).
* T. Bröcker, T. tom Dieck, _Representations of Compact Lie Groups_, Graduate Texts in
  Mathematics 98, Springer, 1985, Chapter V, Theorem 8.1 (the finite covering $`T \times K \to G`).
-/

public section

noncomputable section

open Topology

namespace Subgroup

/-! ### The map $`(A / \Lambda) \times K \to (A \times K) / \Gamma` is a covering map -/

variable {A K : Type*} [Group A] [Group K] (Γ : Subgroup (A × K))

/-- The projection $`A \times K \to (A / \Lambda) \times K` through which {lean}`Γ.prodQuotientMap`
factors the projection to $`(A \times K) / \Gamma`. -/
private abbrev prodQuotientProj : A × K → (A ⧸ Γ.comap (MonoidHom.inl A K)) × K :=
  Prod.map QuotientGroup.mk id

private theorem prodQuotientMap_comp_prodQuotientProj :
    Γ.prodQuotientMap ∘ prodQuotientProj Γ = QuotientGroup.mk :=
  funext fun x ↦ Γ.prodQuotientMap_mk x.1 x.2

variable [TopologicalSpace A] [TopologicalSpace K]

/-- The part {lean}`{a | (a, 1) ∈ Γ}` of a discrete subgroup {lean}`Γ` of $`A \times K` lying in the
first factor is discrete. -/
instance discreteTopology_comap_inl [DiscreteTopology Γ] :
    DiscreteTopology (Γ.comap (MonoidHom.inl A K)) :=
  isDiscrete_iff_discreteTopology.1 <| (isDiscrete_iff_discreteTopology.2 ‹_›).preimage
    (continuous_id.prodMk continuous_const).continuousOn (Prod.mk_left_injective 1)

/-- *The image of a cocompact subgroup of $`A \times K` in {lean}`K` is cocompact.* If
$`(A \times K) / \Gamma` is compact, then so is {lean}`K ⧸ Γ.map (MonoidHom.snd A K)`, its image
under the second projection. -/
instance compactSpace_quotient_map_snd [CompactSpace ((A × K) ⧸ Γ)] :
    CompactSpace (K ⧸ Γ.map (MonoidHom.snd A K)) :=
  Γ.compactSpace_quotient_map continuous_snd Prod.snd_surjective

variable [IsTopologicalGroup A]

private theorem isOpenQuotientMap_prodQuotientProj : IsOpenQuotientMap (prodQuotientProj Γ) :=
  QuotientGroup.isOpenQuotientMap_mk.prodMap .id

theorem continuous_prodQuotientMap : Continuous Γ.prodQuotientMap :=
  (isOpenQuotientMap_prodQuotientProj Γ).isQuotientMap.continuous_iff.2 <| by
    rw [prodQuotientMap_comp_prodQuotientProj]
    exact continuous_quot_mk

variable [IsTopologicalGroup K]

/-- The projection $`A \times K \to (A / \Lambda) \times K` is the quotient map of right translation
by the subgroup $`\Lambda \times 1 = \Gamma \sqcap \ker \operatorname{snd}`, viewed inside the group
$`\Gamma^{mop}` acting on the right.
-/
private theorem isQuotientCoveringMap_prodQuotientProj [DiscreteTopology Γ] :
    IsQuotientCoveringMap (prodQuotientProj Γ)
      ((Γ ⊓ (MonoidHom.snd A K).ker).op.subgroupOf Γ.op) := by
  have hle : (Γ ⊓ (MonoidHom.snd A K).ker).op ≤ Γ.op := Subgroup.op_le_op_iff.2 inf_le_left
  have hN : IsDiscrete ((Γ ⊓ (MonoidHom.snd A K).ker : Subgroup (A × K)) : Set (A × K)) :=
    (isDiscrete_iff_discreteTopology.2 ‹_›).mono inf_le_left
  have h := (isOpenQuotientMap_prodQuotientProj Γ).isQuotientMap.isQuotientCoveringMap_of_subgroupOp
    _ hN fun {e₁ e₂} ↦ by
      obtain ⟨a₁, k₁⟩ := e₁
      obtain ⟨a₂, k₂⟩ := e₂
      simp only [Prod.map_apply, id_eq, Prod.mk.injEq, QuotientGroup.eq, Prod.inv_mk,
        Prod.mk_mul_mk, mem_inf, MonoidHom.mem_ker, MonoidHom.coe_snd, mem_comap,
        MonoidHom.inl_apply, inv_mul_eq_one]
      constructor
      · rintro ⟨ha, rfl⟩
        simpa using ha
      · rintro ⟨hmem, rfl⟩
        simpa using hmem
  exact h.of_smul_eq (Subgroup.subgroupOfEquivOfLe hle).symm fun {_ _} ↦ rfl

/-- *The map $`(A / \Lambda) \times K \to (A \times K) / \Gamma` is a covering map* for every
discrete subgroup {lean}`Γ` of $`A \times K`, where $`\Lambda = \{a \mid (a, 1) \in \Gamma\}`. -/
theorem isCoveringMap_prodQuotientMap [DiscreteTopology Γ] :
    IsCoveringMap Γ.prodQuotientMap :=
  (Γ.isQuotientCoveringMap (isDiscrete_iff_discreteTopology.2 ‹_›)).isCoveringMap_of_comp
    (isQuotientCoveringMap_prodQuotientProj Γ) (prodQuotientMap_comp_prodQuotientProj Γ)

end Subgroup
