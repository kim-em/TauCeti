/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.ZLattice.Basic
public import TauCeti.Topology.Algebra.Group.Quotient.Prod
public import TauCeti.Topology.Algebra.Module.Submodule
import TauCeti.Algebra.Module.ZLattice.Quotient
import TauCeti.Topology.Algebra.Group.Quotient.Basic
import TauCeti.Topology.Algebra.Module.CompactQuotient
import scripts.DocRoles

set_option doc.verso true

/-!
# The vector part of a cocompact subgroup of $`V \times K` is a full lattice

Let $`V` be a finite-dimensional Hausdorff real topological vector space, $`K` a topological group,
and $`\Gamma` a subgroup of $`V \times K`, written multiplicatively as
{forward_lean}`Multiplicative V × K`, such that the quotient $`(V \times K) / \Gamma` is compact and
the image of $`\Gamma` in $`K` is finite. Then the part of $`\Gamma` in the first factor,

$`\Lambda = \{v \mid (v, 1) \in \Gamma\}`,

spans $`V` ({forward}`Subgroup.span_toAddSubgroup'_comap_inl_eq_top`). When moreover $`V` is a
normed space and $`\Gamma` is discrete, $`\Lambda` is a full lattice in $`V`
({forward}`Subgroup.isZLattice_toAddSubgroup'_comap_inl`), so $`V / \Lambda` is a compact torus. The
image $`P` of $`\Gamma` in $`V` spans $`V`, since $`V / P` is a continuous image of the compact
quotient ({name}`AddSubgroup.span_eq_top_of_compactSpace_quotient`). If the image of $`\Gamma` in
$`K` has $`m` elements, then $`\gamma^m` lies in $`V \times 1` for every $`\gamma \in \Gamma`, so
$`m \cdot P \subseteq \Lambda` and $`\Lambda` spans $`V` as well.

Together with the finite covering $`(V / \Lambda) \times K \to (V \times K) / \Gamma` of
{name}`Subgroup.prodQuotientMap`, this is the decomposition of a compact connected Lie group
$`G = (\mathbb{R}^r \times K) / \Gamma` as a finite quotient of the product of a torus and $`K`. The
finiteness hypothesis holds when $`\Gamma` is central and $`K` has finite centre
({name}`Subgroup.finite_map_snd_of_le_center`).

## Main results

* {forward}`Subgroup.span_toAddSubgroup'_comap_inl_eq_top`: $`\Lambda` spans $`V`.
* {forward}`Subgroup.isZLattice_toAddSubgroup'_comap_inl`: $`\Lambda` is a full lattice in $`V`.
* {forward}`Subgroup.compactSpace_quotient_comap_inl`: the torus $`V / \Lambda` is compact.
* {forward}`Subgroup.compactSpace_quotient_toAddSubgroup'_iff`: a quotient of
  {forward_lean}`Multiplicative V` is compact exactly when the corresponding additive quotient of
  $`V` is.

## References

* T. Bröcker, T. tom Dieck, _Representations of Compact Lie Groups_, Graduate Texts in
  Mathematics 98, Springer, 1985, Chapter V, Theorem 8.1.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §6.4 (Proposition 6.31).
-/

public section

namespace Subgroup

section Topology

variable {V K : Type*} [AddCommGroup V] [TopologicalSpace V] [Group K] [TopologicalSpace K]
  (Γ : Subgroup (Multiplicative V × K))

/-- The quotient of {lean}`Multiplicative V` by a subgroup {lean}`L` is compact exactly when the
quotient of {lean}`V` by {lean}`L.toAddSubgroup'` is: {lean}`Multiplicative V` carries the topology
of {lean}`V`, and {name}`toAddSubgroup'` keeps the carrier, so both quotients are taken by the same
relation on the same space. -/
theorem compactSpace_quotient_toAddSubgroup'_iff (L : Subgroup (Multiplicative V)) :
    CompactSpace (V ⧸ L.toAddSubgroup') ↔ CompactSpace (Multiplicative V ⧸ L) :=
  Iff.rfl

/-- The part {lean}`{v | (v, 1) ∈ Γ}` of a discrete subgroup {lean}`Γ` of $`V \times K` lying in
{lean}`V` is discrete. -/
instance discreteTopology_toAddSubgroup'_comap_inl [DiscreteTopology Γ] :
    DiscreteTopology (Γ.comap (MonoidHom.inl (Multiplicative V) K)).toAddSubgroup' :=
  inferInstanceAs (DiscreteTopology (Γ.comap (MonoidHom.inl (Multiplicative V) K)))

variable [Module ℝ V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V]
  [FiniteDimensional ℝ V]

/-- *The vector part of a cocompact subgroup of $`V \times K` spans {lean}`V`.* If the quotient
$`(V \times K) / \Gamma` is compact and the image of {lean}`Γ` in {lean}`K` is finite, then
$`\Lambda = \{v \mid (v, 1) \in \Gamma\}` spans {lean}`V`. -/
theorem span_toAddSubgroup'_comap_inl_eq_top [CompactSpace ((Multiplicative V × K) ⧸ Γ)]
    [Finite (Γ.map (MonoidHom.snd (Multiplicative V) K))] :
    Submodule.span ℝ ((Γ.comap (MonoidHom.inl (Multiplicative V) K)).toAddSubgroup' : Set V) =
      ⊤ := by
  set Λ := (Γ.comap (MonoidHom.inl (Multiplicative V) K)).toAddSubgroup'
  -- The image `P` of `Γ` in `V` has compact quotient, so it spans `V`.
  set P := (Γ.map (MonoidHom.fst (Multiplicative V) K)).toAddSubgroup'
  have : CompactSpace (Multiplicative V ⧸ Γ.map (MonoidHom.fst (Multiplicative V) K)) :=
    Γ.compactSpace_quotient_map continuous_fst Prod.fst_surjective
  have : CompactSpace (V ⧸ P) := (compactSpace_quotient_toAddSubgroup'_iff _).2 this
  have hP := AddSubgroup.span_eq_top_of_compactSpace_quotient (𝕜 := ℝ) P
  -- If the image of `Γ` in `K` has `m` elements, then `m • P ⊆ Λ`.
  set m := Nat.card (Γ.map (MonoidHom.snd (Multiplicative V) K))
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have hmP : ∀ p ∈ P, m • p ∈ Λ := by
    intro p hp
    obtain ⟨γ, hγ, hγp⟩ := (mem_toAddSubgroup' _ p).1 hp
    rw [mem_toAddSubgroup', ofAdd_nsmul, ← hγp]
    exact Γ.pow_natCard_map_snd_mem_comap_inl hγ
  rw [eq_top_iff, ← hP, Submodule.span_le]
  intro p hp
  have h : (m : ℝ) • p ∈ Submodule.span ℝ (Λ : Set V) := by
    rw [Nat.cast_smul_eq_nsmul]
    exact Submodule.subset_span (hmP p hp)
  simpa [smul_smul, inv_mul_cancel₀ hm] using Submodule.smul_mem _ (m : ℝ)⁻¹ h

end Topology

section Normed

variable {V K : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [Group K]
  [TopologicalSpace K] (Γ : Subgroup (Multiplicative V × K))

/-- *The vector part of a discrete cocompact subgroup of $`V \times K` is a full lattice.* If
{lean}`Γ` is a discrete subgroup of $`V \times K` with compact quotient and finite image in
{lean}`K`, then $`\Lambda = \{v \mid (v, 1) \in \Gamma\}` is a full lattice in {lean}`V`, so
$`V / \Lambda` is a compact torus. -/
theorem isZLattice_toAddSubgroup'_comap_inl [DiscreteTopology Γ]
    [CompactSpace ((Multiplicative V × K) ⧸ Γ)]
    [Finite (Γ.map (MonoidHom.snd (Multiplicative V) K))] :
    IsZLattice ℝ (Γ.comap (MonoidHom.inl (Multiplicative V) K)).toAddSubgroup'.toIntSubmodule where
  span_top := Γ.span_toAddSubgroup'_comap_inl_eq_top

/-- *The torus $`V / \Lambda` is compact.* If {lean}`Γ` is a discrete subgroup of $`V \times K` with
compact quotient and finite image in {lean}`K`, then the quotient of {lean}`V`, written
multiplicatively, by the full lattice $`\Lambda = \{v \mid (v, 1) \in \Gamma\}` is compact. -/
instance compactSpace_quotient_comap_inl [DiscreteTopology Γ]
    [CompactSpace ((Multiplicative V × K) ⧸ Γ)]
    [Finite (Γ.map (MonoidHom.snd (Multiplicative V) K))] :
    CompactSpace (Multiplicative V ⧸ Γ.comap (MonoidHom.inl (Multiplicative V) K)) :=
  have := Γ.isZLattice_toAddSubgroup'_comap_inl
  (compactSpace_quotient_toAddSubgroup'_iff _).1 inferInstance

end Normed

end Subgroup
