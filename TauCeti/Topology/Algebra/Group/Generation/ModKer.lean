/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Algebra.Ring.Basic

import TauCeti.Topology.Algebra.Ring.Ideal
import scripts.DocRoles

set_option doc.verso true

/-!
# Topological generation modulo the kernel of a homomorphism

An element $`\gamma : \Gamma` *generates $`\Gamma` modulo the kernel* of a homomorphism
$`\kappa : \Gamma \to A` ({forward}`MonoidHom.IsGeneratorModKer`) when every closed subgroup of
$`\Gamma` containing $`\gamma` and $`\ker \kappa` is $`\top`. For a topological group
$`\Gamma`, this is equivalent to $`\overline{\ker \kappa \sqcup \langle \gamma \rangle} = \top`
(the {name}`Subgroup.topologicalClosure` of the join of $`\ker \kappa` with
{name}`Subgroup.zpowers` of $`\gamma`)
({forward}`MonoidHom.isGeneratorModKer_iff_topologicalClosure_sup_eq_top`).

For a continuous homomorphism $`\kappa : \Gamma \to A` from a compact group $`\Gamma` into a
Hausdorff topological group $`A`, any $`\gamma : \Gamma` whose image $`\kappa \gamma` topologically
generates $`\operatorname{range} \kappa` generates $`\Gamma` modulo $`\ker \kappa`
({forward}`MonoidHom.isGeneratorModKer_of_topologicalClosure_zpowers_eq_range`). If $`\gamma`
generates $`\Gamma` modulo $`\ker \kappa` ({forward}`MonoidHom.IsGeneratorModKer`) and $`\Gamma` is
a compact topological group with closed $`\ker \kappa`, then every element factors as
$`h \cdot q` with $`h \in \ker \kappa` and $`q` in the {name}`Subgroup.topologicalClosure` of
{name}`Subgroup.zpowers` of $`\gamma` ({forward}`MonoidHom.IsGeneratorModKer.exists_mul_eq`). If
$`\gamma` generates $`\Gamma` modulo $`\ker \kappa` ({forward}`MonoidHom.IsGeneratorModKer`) for a
continuous homomorphism $`\kappa : \Gamma \to R^\times` into the units of a compact Hausdorff
commutative topological ring $`R`, then $`(\kappa \gamma^a : R) - 1` divides
$`(\kappa g^a : R) - 1` for every $`a : \mathbb{N}` and $`g : \Gamma`
({forward}`MonoidHom.IsGeneratorModKer.pow_sub_one_dvd`).

For the existence of a generator modulo the kernel of a continuous $`\mathcal{l}`-adic character
$`\kappa : \Gamma \to \mathbb{Z}_\ell^\times`, see
{module -checked}`TauCeti.Topology.Algebra.Group.Generation.PadicCharacter`.

## Main definitions

* {forward}`MonoidHom.IsGeneratorModKer`: $`\gamma : \Gamma` generates $`\Gamma` modulo
  $`\ker \kappa` if every closed subgroup containing $`\gamma` and $`\ker \kappa` is $`\top`.

## Main results

* {forward}`MonoidHom.isGeneratorModKer_iff`,
  {forward}`MonoidHom.isGeneratorModKer_iff_topologicalClosure_sup_eq_top`,
  {forward}`MonoidHom.IsGeneratorModKer.eq_top`, {forward}`MonoidHom.IsGeneratorModKer.inv_iff`:
  characteristic, topological-closure, elimination, and inversion lemmas.
* {forward}`MonoidHom.IsGeneratorModKer.exists_mul_eq`,
  {forward}`MonoidHom.IsGeneratorModKer.pow_sub_one_dvd`: factorization modulo the kernel and
  divisibility of $`(\kappa g^a : R) - 1` by $`(\kappa \gamma^a : R) - 1` for any compact Hausdorff
  commutative topological ring $`R`.
* {forward}`MonoidHom.isGeneratorModKer_of_topologicalClosure_zpowers_eq_range`: for a continuous
  homomorphism $`\kappa : \Gamma \to A` from a compact group $`\Gamma` into a Hausdorff topological
  group $`A`, topological generation of $`\operatorname{range} \kappa` by $`\kappa \gamma` implies
  that $`\gamma` generates $`\Gamma` modulo $`\ker \kappa`
  ({forward}`MonoidHom.IsGeneratorModKer`).

## Provenance

Adapted from {forward}`MonoidHom.IsGeneratorModKer` in the source file src/Lib/General/Topology.lean
of [grh-lean](https://github.com/lsernau/grh-lean) (Apache 2.0, Copyright 2026 Anthropic, PBC),
generalized to arbitrary Hausdorff target groups and compact Hausdorff commutative topological
rings.
-/

public section

open Subgroup Units

namespace MonoidHom

/-- An element $`\gamma : \Gamma` generates {lean}`Γ` modulo the kernel of {lean}`κ : Γ →* A` when
the only closed subgroup of {lean}`Γ` containing {lean}`γ` and {lean}`κ.ker` is $`\top`. -/
def IsGeneratorModKer {Γ A : Type*} [Group Γ] [TopologicalSpace Γ] [Group A]
    (κ : Γ →* A) (γ : Γ) : Prop :=
  ∀ S : Subgroup Γ, IsClosed (S : Set Γ) → κ.ker ≤ S → γ ∈ S → S = ⊤

/-- Characteristic unfolding of {name}`MonoidHom.IsGeneratorModKer`. -/
theorem isGeneratorModKer_iff {Γ A : Type*} [Group Γ] [TopologicalSpace Γ] [Group A]
    {κ : Γ →* A} {γ : Γ} :
    κ.IsGeneratorModKer γ ↔
      ∀ S : Subgroup Γ, IsClosed (S : Set Γ) → κ.ker ≤ S → γ ∈ S → S = ⊤ :=
  Iff.rfl

/-- In a topological group {lean}`Γ`, {lean}`γ` generates {lean}`Γ` modulo {lean}`κ.ker` if and only
if {lean}`(κ.ker ⊔ zpowers γ).topologicalClosure = ⊤`. -/
theorem isGeneratorModKer_iff_topologicalClosure_sup_eq_top
    {Γ A : Type*} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [Group A]
    {κ : Γ →* A} {γ : Γ} :
    κ.IsGeneratorModKer γ ↔ (κ.ker ⊔ Subgroup.zpowers γ).topologicalClosure = ⊤ := by
  refine ⟨fun h ↦ h _ (Subgroup.isClosed_topologicalClosure _)
      (le_sup_left.trans (Subgroup.le_topologicalClosure _))
      (Subgroup.le_topologicalClosure _ (mem_sup_right (mem_zpowers γ))),
    fun h S hS hker hγ ↦ eq_top_iff.mpr ?_⟩
  rw [← h]
  exact Subgroup.topologicalClosure_minimal _
    (sup_le hker (Subgroup.zpowers_le.mpr hγ)) hS

namespace IsGeneratorModKer

variable {Γ A : Type*} [Group Γ] [TopologicalSpace Γ] [Group A]

/-- If {lean}`γ` generates {lean}`Γ` modulo {lean}`κ.ker`, then every closed subgroup containing
{lean}`γ` and {lean}`κ.ker` is $`\top`. -/
theorem eq_top {κ : Γ →* A} {γ : Γ} (hγ : κ.IsGeneratorModKer γ) {S : Subgroup Γ}
    (hS : IsClosed (S : Set Γ)) (hker : κ.ker ≤ S) (hmem : γ ∈ S) : S = ⊤ :=
  hγ S hS hker hmem

/-- $`\gamma^{-1}` generates {lean}`Γ` modulo {lean}`κ.ker` if and only if {lean}`γ` does. -/
@[simp]
theorem inv_iff {κ : Γ →* A} {γ : Γ} : κ.IsGeneratorModKer γ⁻¹ ↔ κ.IsGeneratorModKer γ :=
  ⟨fun h S hS hker hmem ↦ h S hS hker (inv_mem_iff.mpr hmem),
    fun h S hS hker hmem ↦ h S hS hker (inv_mem_iff.mp hmem)⟩

/-- If {lean}`γ` generates a compact topological group {lean}`Γ` modulo the closed kernel of
{lean}`κ`, then every $`g : \Gamma` factors as $`h \cdot q` with $`h \in \ker \kappa` and
$`q` in {lean}`(zpowers γ).topologicalClosure`. -/
theorem exists_mul_eq [IsTopologicalGroup Γ] [CompactSpace Γ] {κ : Γ →* A} {γ : Γ}
    (hγ : κ.IsGeneratorModKer γ) (hker : IsClosed (κ.ker : Set Γ)) (g : Γ) :
    ∃ h ∈ κ.ker, ∃ q ∈ (zpowers γ).topologicalClosure, h * q = g := by
  have hclosed : IsClosed (↑(κ.ker ⊔ (zpowers γ).topologicalClosure) : Set Γ) := by
    simpa [Subgroup.normal_mul] using
      hker.mul_right_of_isCompact (Subgroup.isClosed_topologicalClosure _).isCompact
  have htop : κ.ker ⊔ (zpowers γ).topologicalClosure = ⊤ :=
    hγ _ hclosed le_sup_left (mem_sup_right (le_topologicalClosure _ (mem_zpowers γ)))
  exact Subgroup.mem_sup_of_normal_left.mp (htop.ge (mem_top g))

/-- If {lean}`γ` generates {lean}`Γ` modulo the kernel of a continuous homomorphism
{lean}`κ : Γ →* Rˣ` into the units of a compact Hausdorff commutative topological ring {lean}`R`,
then {lean}`(κ γ ^ a : R) - 1` divides {lean}`(κ g ^ a : R) - 1` for every $`a : \mathbb{N}` and
$`g : \Gamma`. -/
theorem pow_sub_one_dvd {R : Type*} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
    [CompactSpace R] [T2Space R] {κ : Γ →* Rˣ} {γ : Γ}
    (hγ : κ.IsGeneratorModKer γ) (hκ : Continuous κ) (a : ℕ) (g : Γ) :
    (κ γ ^ a : R) - 1 ∣ (κ g ^ a : R) - 1 := by
  let d : R := (κ γ ^ a : R) - 1
  let I : Ideal R := Ideal.span {d}
  let S : Subgroup Γ := ((Units.map (Ideal.Quotient.mk I).toMonoidHom).comp (κ ^ a)).ker
  have hmem_S (x : Γ) : x ∈ S ↔ (κ x ^ a : R) - 1 ∈ I := by
    simp [S, Units.ext_iff, ← Ideal.Quotient.eq]
  have hS_closed : IsClosed (S : Set Γ) := by
    rw [show (S : Set Γ) = (fun x ↦ (κ x ^ a : R) - 1) ⁻¹' (I : Set R) from
      Set.ext hmem_S]
    exact (Ideal.isClosed_span_singleton_of_compactSpace d).preimage
      ((Units.continuous_val.comp (hκ.pow a)).sub continuous_const)
  have hker_le : κ.ker ≤ S := fun x hx ↦ by simp [hmem_S, MonoidHom.mem_ker.mp hx]
  have htop : S = ⊤ := hγ S hS_closed hker_le ((hmem_S γ).mpr (Ideal.mem_span_singleton_self d))
  exact Ideal.mem_span_singleton.mp ((hmem_S g).mp (htop.ge (mem_top g)))

end IsGeneratorModKer

/-- For a continuous homomorphism {lean}`κ : Γ →* A` from a compact group {lean}`Γ` into a Hausdorff
topological group {lean}`A`, any $`\gamma : \Gamma` whose image {lean}`κ γ` topologically generates
{lean}`κ.range` generates {lean}`Γ` modulo {lean}`κ.ker`. -/
theorem isGeneratorModKer_of_topologicalClosure_zpowers_eq_range
    {Γ A : Type*} [Group Γ] [TopologicalSpace Γ] [CompactSpace Γ]
    [Group A] [TopologicalSpace A] [T2Space A] [IsTopologicalGroup A]
    (κ : Γ →* A) (hκ : Continuous κ) {γ : Γ}
    (hγ : (Subgroup.zpowers (κ γ)).topologicalClosure = κ.range) :
    κ.IsGeneratorModKer γ := by
  intro S hS_closed hS_ker hγS
  have hmap_closed : IsClosed ((S.map κ : Subgroup A) : Set A) := by
    rw [Subgroup.coe_map]
    exact (hS_closed.isCompact.image hκ).isClosed
  have hle : κ.range ≤ S.map κ :=
    hγ ▸ Subgroup.topologicalClosure_minimal _
      (Subgroup.zpowers_le.mpr (Subgroup.mem_map.mpr ⟨γ, hγS, rfl⟩)) hmap_closed
  refine (eq_top_iff' S).mpr fun g ↦ ?_
  obtain ⟨s, hs, hseq⟩ := Subgroup.mem_map.mp (hle ⟨g, rfl⟩)
  have hker : s⁻¹ * g ∈ S := hS_ker (by simp [hseq])
  simpa using S.mul_mem hs hker

end MonoidHom
