/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.Irreducible
import scripts.DocRoles

set_option doc.verso true

/-!
# Propagating a property along irreducible components through a preconnected core

Let $`X` be a topological space with finitely many irreducible components, and let
$`\operatorname{TI}` and $`\operatorname{Good}` be subsets of $`X`. This file gives a criterion for
every point of $`\operatorname{TI}` to lie in $`\operatorname{Good}`, read off from one irreducible
component and from the way the components meet along a preconnected subset $`\operatorname{Core}`:
if one irreducible component meeting $`\operatorname{TI}` lies in $`\operatorname{Good}`, and
goodness passes between the components meeting $`\operatorname{TI}` that cross at a point of a
subset $`\operatorname{Cl}`, then every component meeting $`\operatorname{TI}` lies in
$`\operatorname{Good}`, as soon as $`\operatorname{Core}` is preconnected, every component meeting
$`\operatorname{TI}` reaches $`\operatorname{Core}`, and $`\operatorname{Core}` is covered by the
closure of the points of $`\operatorname{Cl}` outside an exceptional set $`\operatorname{EE}`, each
lying on a component meeting $`\operatorname{TI}`. The unions of the components meeting
$`\operatorname{TI}` that do, respectively do not, lie in $`\operatorname{Good}` are then two closed
sets covering $`\operatorname{Core}`, and a common point on $`\operatorname{Cl}` would contradict
the local hypothesis.

This is the global form of the propagation of a property, such as modularity, along the irreducible
components of the spectrum of a deformation ring: components meeting at suitable points share the
property, and preconnectedness carries it across all of them. For the spectrum of a Noetherian ring,
finiteness of the irreducible components is
{name (scope := "Mathlib.Topology.NoetherianSpace")}`TopologicalSpace.NoetherianSpace.finite_irreducibleComponents`.

## Main results

* {forward}`IsPreconnected.subset_of_irreducibleComponents`: under the hypotheses above,
  $`\operatorname{TI} \subseteq \operatorname{Good}`.

## References

* L. Pan, _The Fontaine–Mazur conjecture in the residually reducible case_, J. Amer. Math. Soc. 35
  (2022): the propagation of modularity across irreducible components by this partition argument.
* The formal proof of the Riemann hypothesis by L. Alpöge (2026), whose propagation statement
  in that development has these hypotheses.
-/

public section

open Set

variable {X : Type*} [TopologicalSpace X]

/-- *Propagation along irreducible components.* Let {lean}`X` have finitely many irreducible
components, and let {lean}`TI`, {lean}`Good`, {lean}`Core`, {lean}`Cl`, {lean}`EE` be subsets of
{lean}`X` such that {lean}`Core` is preconnected, every closed set meeting {lean}`Core` meets
{lean}`Cl`, {lean}`Core` lies in the closure of {lean}`Cl \ EE`, every irreducible component meeting
{lean}`TI` meets {lean}`Core`, every point of {lean}`Cl \ EE` lies on an irreducible component
meeting {lean}`TI`, and at each point of {lean}`Cl`, if one irreducible component through it meeting
{lean}`TI` lies in {lean}`Good`, then so does every irreducible component through it meeting
{lean}`TI`. If some irreducible component meeting {lean}`TI` lies in {lean}`Good`, then
{lean}`TI ⊆ Good`. -/
theorem IsPreconnected.subset_of_irreducibleComponents {TI Good Core Cl EE : Set X}
    (hCore : IsPreconnected Core) (hfin : (irreducibleComponents X).Finite)
    (hCl : ∀ s, IsClosed s → (s ∩ Core).Nonempty → (s ∩ Cl).Nonempty)
    (hCoreCl : Core ⊆ closure (Cl \ EE))
    (hTICore : ∀ C ∈ irreducibleComponents X, (C ∩ TI).Nonempty → (C ∩ Core).Nonempty)
    (hClEE : ∀ x ∈ Cl \ EE, ∃ C ∈ irreducibleComponents X, x ∈ C ∧ (C ∩ TI).Nonempty)
    (hloc : ∀ x ∈ Cl, ∀ C ∈ irreducibleComponents X, ∀ C' ∈ irreducibleComponents X,
      x ∈ C → x ∈ C' → (C ∩ TI).Nonempty → (C' ∩ TI).Nonempty → C ⊆ Good → C' ⊆ Good)
    (hGood : ∃ C ∈ irreducibleComponents X, (C ∩ TI).Nonempty ∧ C ⊆ Good) :
    TI ⊆ Good := by
  -- The components meeting `TI` that lie in `Good`, and those that do not.
  set 𝒜 := {C ∈ irreducibleComponents X | (C ∩ TI).Nonempty ∧ C ⊆ Good}
  set ℬ := {C ∈ irreducibleComponents X | (C ∩ TI).Nonempty ∧ ¬C ⊆ Good}
  have hclosed (𝒮 : Set (Set X)) (h𝒮 : 𝒮 ⊆ irreducibleComponents X) : IsClosed (⋃ C ∈ 𝒮, C) :=
    (hfin.subset h𝒮).isClosed_biUnion fun C hC ↦ isClosed_of_mem_irreducibleComponents C (h𝒮 hC)
  have hA := hclosed 𝒜 fun _ hC ↦ hC.1
  have hB := hclosed ℬ fun _ hC ↦ hC.1
  -- Every component meeting `TI` lies in `Good`.
  have hall : ∀ C ∈ irreducibleComponents X, (C ∩ TI).Nonempty → C ⊆ Good := by
    by_contra! ⟨C', hC', hC'TI, hC'G⟩
    have hcover : Core ⊆ (⋃ C ∈ 𝒜, C) ∪ ⋃ C ∈ ℬ, C := by
      refine hCoreCl.trans (closure_minimal (fun x hx ↦ ?_) (hA.union hB))
      obtain ⟨C, hC, hxC, hCTI⟩ := hClEE x hx
      by_cases hCG : C ⊆ Good
      · exact .inl (mem_biUnion ⟨hC, hCTI, hCG⟩ hxC)
      · exact .inr (mem_biUnion ⟨hC, hCTI, hCG⟩ hxC)
    have hmeet (C : Set X) (hC : C ∈ 𝒜 ∪ ℬ) (𝒮 : Set (Set X)) (hC𝒮 : C ∈ 𝒮) :
        (Core ∩ ⋃ C ∈ 𝒮, C).Nonempty := by
      obtain ⟨x, hxC, hxCore⟩ := hTICore C (hC.elim (·.1) (·.1)) (hC.elim (·.2.1) (·.2.1))
      exact ⟨x, hxCore, mem_biUnion hC𝒮 hxC⟩
    obtain ⟨C, hC, hCTI, hCG⟩ := hGood
    obtain ⟨y, hyCore, hyAB⟩ := isPreconnected_closed_iff.1 hCore _ _ hA hB hcover
      (hmeet C (.inl ⟨hC, hCTI, hCG⟩) 𝒜 ⟨hC, hCTI, hCG⟩)
      (hmeet C' (.inr ⟨hC', hC'TI, hC'G⟩) ℬ ⟨hC', hC'TI, hC'G⟩)
    obtain ⟨x, ⟨hxA, hxB⟩, hxCl⟩ := hCl _ (hA.inter hB) ⟨y, hyAB, hyCore⟩
    obtain ⟨C₁, ⟨hC₁, hC₁TI, hC₁G⟩, hxC₁⟩ := mem_iUnion₂.1 hxA
    obtain ⟨C₂, ⟨hC₂, hC₂TI, hC₂G⟩, hxC₂⟩ := mem_iUnion₂.1 hxB
    exact hC₂G (hloc x hxCl C₁ hC₁ C₂ hC₂ hxC₁ hxC₂ hC₁TI hC₂TI hC₁G)
  intro t ht
  obtain ⟨C, hC, htC⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible {t}
    isIrreducible_singleton
  exact hall C hC ⟨t, htC rfl, ht⟩ (htC rfl)
