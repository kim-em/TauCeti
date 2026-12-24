/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Diffeomorphism.Composition
public import TauCeti.Geometry.Diffeomorphism.FixingSubgroup.Basic
public import TauCeti.Geometry.Diffeomorphism.Inversion
import scripts.DocRoles

set_option doc.verso true

/-!
# Diffeomorphisms supported in a fixed compact set

On a noncompact manifold $`M`, the weak and strong Whitney topologies on $`\operatorname{Diff}(M)`
differ, and {name}`Diffeomorph.weakWhitneyTopology` is only provided for compact sources. For a
fixed compact set $`K \subseteq M`, the diffeomorphisms equal to the identity outside $`K`, the
pointwise fixing subgroup {name}`Diffeomorph.fixingSubgroup` $`K^c`, are given the weak Whitney
topology of $`C^n\langle I, M; I, M \rangle`, induced along the forgetful map
({forward}`Diffeomorph.fixingSubgroupWeakWhitneyTopology`). This file shows that it makes
{name}`Diffeomorph.fixingSubgroup` $`K^c` a topological group, without compactness of $`M`
({forward}`Diffeomorph.isTopologicalGroup_fixingSubgroup_compl`).

* *Multiplication.* Composition of $`C^n` maps is continuous for the weak Whitney topology, so
  every pointwise fixing subgroup, of any subset, has continuous multiplication
  ({forward}`Diffeomorph.continuousMul_fixingSubgroup`).
* *Inversion.* The inverses of a family of diffeomorphisms depend continuously on the
  parameter as soon as the forward maps do and inverse evaluation is jointly continuous
  ({name}`Diffeomorph.continuous_toContMDiffMap_symm`). For diffeomorphisms equal to the identity
  outside $`K`, inverse evaluation is jointly continuous because near any point $`y_0` the inverse
  images of the points of a compact neighbourhood $`C` of $`y_0` stay in the compact set $`K \cup C`
  ({name}`TauCeti.continuous_equiv_symm_eval_of_isCompact`).
* *Comparisons.* For subsets $`s \subseteq t`, the inclusion of the diffeomorphisms fixing $`t` into
  those fixing $`s` is a topological embedding
  ({forward}`Diffeomorph.isEmbedding_inclusion_fixingSubgroup`); for compact sets $`K \subseteq K'`
  this is the enlargement of the support from $`K` to $`K'`. For compact $`M` the topology is the
  subspace topology of the weak Whitney topology on $`\operatorname{Diff}(M)`
  ({forward}`Diffeomorph.fixingSubgroupWeakWhitneyTopology_eq_induced`).

The topology is a definition, and a scoped instance enabled by
{lit}`open scoped TauCeti.FixingSubgroupWeakWhitney`, rather than a global instance, because for
compact $`M` the subgroup also carries the subspace topology of
{name}`Diffeomorph.weakWhitneyTopology`; the two agree by
{forward}`Diffeomorph.fixingSubgroupWeakWhitneyTopology_eq_induced`, but not by definition.

These groups of diffeomorphisms supported in a fixed compact set are the stages of the group of
compactly supported diffeomorphisms of a noncompact manifold, as used for the flux of compactly
supported symplectic isotopies.

## Main definitions

* {forward}`Diffeomorph.fixingSubgroupWeakWhitneyTopology` $`s`: the weak Whitney topology on the
  diffeomorphisms fixing $`s` pointwise, for an arbitrary source manifold.

## Main results

* {forward}`Diffeomorph.continuousMul_fixingSubgroup`: multiplication is continuous.
* {forward}`Diffeomorph.isTopologicalGroup_fixingSubgroup_compl`: the diffeomorphisms equal to the
  identity outside a compact set form a topological group.
* {forward}`Diffeomorph.isEmbedding_inclusion_fixingSubgroup`: enlarging the support is an
  embedding.

## References

* M. Hirsch, _Differential Topology_, GTM 33, Springer, 1976, Chapter 2, §1 (the weak and strong
  $`C^r` topologies).
-/

public section

open Set Topology
open scoped Manifold ContDiff TauCeti.ManifoldWeakWhitney

namespace Diffeomorph

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞ω} [IsManifold I n M]

/-- The *weak Whitney topology* on the diffeomorphisms fixing {lean}`s` pointwise: the topology
induced along the forgetful map to {lean}`C^n⟮I, M; I, M⟯` from its weak Whitney topology. Unlike
{name}`Diffeomorph.weakWhitneyTopology`, it requires no compactness of {lean}`M`; it is meant for
$`s = K^c` with $`K` compact, where it is the $`C^n` topology of the diffeomorphisms supported in
$`K`. -/
@[instance_reducible]
noncomputable def fixingSubgroupWeakWhitneyTopology (s : Set M) :
    TopologicalSpace (fixingSubgroup (I := I) (n := n) s) :=
  .induced (fun f ↦ (f : M ≃ₘ^n⟮I, I⟯ M).toContMDiffMap) ContMDiffMap.manifoldWeakWhitneyTopology

scoped[TauCeti.FixingSubgroupWeakWhitney] attribute [instance]
  Diffeomorph.fixingSubgroupWeakWhitneyTopology

attribute [local instance] fixingSubgroupWeakWhitneyTopology

/-- The forgetful map from the diffeomorphisms fixing {lean}`s` to {lean}`C^n⟮I, M; I, M⟯` is an
embedding for the weak Whitney topologies. -/
theorem isEmbedding_fixingSubgroup_toContMDiffMap (s : Set M) :
    IsEmbedding fun f : fixingSubgroup (I := I) (n := n) s ↦
      (f : M ≃ₘ^n⟮I, I⟯ M).toContMDiffMap :=
  (toContMDiffMap_injective.comp Subtype.val_injective).isEmbedding_induced

/-- A family of diffeomorphisms fixing {lean}`s` is continuous exactly when the underlying family of
$`C^n` maps is. -/
theorem continuous_fixingSubgroup_iff {s : Set M} {Q : Type*} [TopologicalSpace Q]
    {g : Q → fixingSubgroup (I := I) (n := n) s} :
    Continuous g ↔ Continuous fun q ↦ (g q : M ≃ₘ^n⟮I, I⟯ M).toContMDiffMap :=
  (isEmbedding_fixingSubgroup_toContMDiffMap s).continuous_iff

open scoped TauCeti.DiffeomorphWeakWhitney in
/-- For compact {lean}`M`, the weak Whitney topology on the diffeomorphisms fixing {lean}`s` is the
subspace topology of the weak Whitney topology on all diffeomorphisms. -/
theorem fixingSubgroupWeakWhitneyTopology_eq_induced [CompactSpace M] (s : Set M) :
    fixingSubgroupWeakWhitneyTopology (I := I) (n := n) s =
      .induced Subtype.val weakWhitneyTopology := by
  rw [(isEmbedding_toContMDiffMap (I := I) (J := I) (M := M) (N := M) (n := n)).eq_induced,
    induced_compose]
  rfl

/-- For subsets $`s \subseteq t`, the inclusion of the diffeomorphisms fixing {lean}`t` into those
fixing {lean}`s` is a topological embedding. For compact sets $`K \subseteq K'` and $`s = K'^c`,
$`t = K^c`, this is the enlargement of the support from $`K` to $`K'`. -/
theorem isEmbedding_inclusion_fixingSubgroup {s t : Set M} (hst : s ⊆ t) :
    IsEmbedding (Subgroup.inclusion (fixingSubgroup_antitone (I := I) (n := n) hst)) := by
  -- The forgetful map from the diffeomorphisms fixing `t` factors through the inclusion.
  have hcomp : (fun f : fixingSubgroup (I := I) (n := n) s ↦
      (f : M ≃ₘ^n⟮I, I⟯ M).toContMDiffMap) ∘ Subgroup.inclusion (fixingSubgroup_antitone hst) =
      fun f : fixingSubgroup (I := I) (n := n) t ↦ (f : M ≃ₘ^n⟮I, I⟯ M).toContMDiffMap :=
    funext fun f ↦ by simp [Subgroup.coe_inclusion]
  refine ⟨(isEmbedding_fixingSubgroup_toContMDiffMap s).isInducing.of_comp_iff.1 ?_,
    Subgroup.inclusion_injective _⟩
  rw [hcomp]
  exact (isEmbedding_fixingSubgroup_toContMDiffMap t).isInducing

variable [LocallyCompactSpace E]

/-- Evaluation of the diffeomorphisms fixing {lean}`s` is jointly continuous in the diffeomorphism
and the point. -/
theorem continuous_fixingSubgroup_eval (s : Set M) :
    Continuous fun q : fixingSubgroup (I := I) (n := n) s × M ↦ (q.1 : M ≃ₘ^n⟮I, I⟯ M) q.2 :=
  ContMDiffMap.continuous_eval_manifoldWeakWhitney.comp
    (((isEmbedding_fixingSubgroup_toContMDiffMap s).continuous.comp continuous_fst).prodMk
      continuous_snd)

/-- *Multiplication of diffeomorphisms fixing {lean}`s` is continuous* for the weak Whitney
topology, for every subset {lean}`s` and every source manifold with a locally compact model space.
-/
theorem continuousMul_fixingSubgroup (s : Set M) :
    ContinuousMul (fixingSubgroup (I := I) (n := n) s) := by
  refine ⟨continuous_fixingSubgroup_iff.2 ?_⟩
  have hc := (isEmbedding_fixingSubgroup_toContMDiffMap (I := I) (n := n) s).continuous
  exact ContMDiffMap.continuous_comp_manifoldWeakWhitney.comp
    ((hc.comp continuous_fst).prodMk (hc.comp continuous_snd))

scoped[TauCeti.FixingSubgroupWeakWhitney] attribute [instance]
  Diffeomorph.continuousMul_fixingSubgroup

/-- *The diffeomorphisms equal to the identity outside a compact set form a topological group* for
the weak Whitney topology. The manifold {lean}`M` need not be compact; its model space is locally
compact. -/
theorem isTopologicalGroup_fixingSubgroup_compl [T2Space M] {K : Set M} (hK : IsCompact K) :
    IsTopologicalGroup (fixingSubgroup (I := I) (n := n) Kᶜ) := by
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  have hc := (isEmbedding_fixingSubgroup_toContMDiffMap (I := I) (n := n) Kᶜ).continuous
  -- Inverse evaluation is continuous since all the diffeomorphisms are the identity off `K`.
  have he : Continuous fun q : fixingSubgroup (I := I) (n := n) Kᶜ × M ↦
      (q.1 : M ≃ₘ^n⟮I, I⟯ M).symm q.2 :=
    TauCeti.continuous_equiv_symm_eval_of_isCompact
      (fun f : fixingSubgroup (I := I) (n := n) Kᶜ ↦ (f : M ≃ₘ^n⟮I, I⟯ M).toEquiv) hK
      (fun f _ hx ↦ apply_eq_of_mem_fixingSubgroup f.property hx)
      (continuous_fixingSubgroup_eval Kᶜ)
  have hinv : Continuous fun f : fixingSubgroup (I := I) (n := n) Kᶜ ↦ f⁻¹ :=
    continuous_fixingSubgroup_iff.2 (continuous_toContMDiffMap_symm hc he)
  exact { toContinuousMul := continuousMul_fixingSubgroup Kᶜ, toContinuousInv := ⟨hinv⟩ }

end Diffeomorph
