/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Tactic.Group
import scripts.DocRoles

set_option doc.verso true

/-!
# Slices for a conjugation action

Let a group $`\Gamma` act on a group $`G` by conjugation through a homomorphism
$`j \colon \Gamma \to G`, both groups carrying topologies, and let $`H \subseteq \Gamma` be a
subgroup. A pair $`X \subseteq C \subseteq G` is a _slice_ ({forward}`TauCeti.IsSlice` j H X C) if
$`C` is closed, $`C` is the set of conjugates $`j(\gamma)\, y\, j(\gamma)^{-1}` of points
$`y \in X`, such a conjugate lies in $`X` exactly when $`\gamma \in H`, and near $`X` every point of
$`C` is conjugated into $`X` by an element of $`\Gamma` close to $`1`. The map
$`(\gamma, y) \mapsto j(\gamma)\, y\, j(\gamma)^{-1}` from $`\Gamma \times X` onto $`C` then has the
$`H`-orbits $`(\gamma h, j(h)^{-1}\, y\, j(h))` as fibres
({forward}`TauCeti.IsSlice.conj_eq_conj_iff`).

Slices are the setting of Harish-Chandra's descent of invariant distributions. Integration along the
fibres is {name (scope := "TauCeti.MeasureTheory.Group.SliceIntegral")}`TauCeti.fiberIntegral`, in
{module -checked}`TauCeti.MeasureTheory.Group.SliceIntegral`, and the descent itself is
{name (scope := "TauCeti.RepresentationTheory.Smooth.SliceDescent")}`TauCeti.IsSlice.map_eq_zero_of_integral_eq_zero_of_eq_fiberIntegral`,
in {module -checked}`TauCeti.RepresentationTheory.Smooth.SliceDescent`.

## Main definitions

* {forward}`TauCeti.IsSlice` j H X C: $`X \subseteq C` is a slice for the conjugation action of
  $`\Gamma` through $`j`, with stabiliser $`H`.

## Main results

* {forward}`TauCeti.IsSlice.conj_mem_of_mem`, {forward}`TauCeti.IsSlice.inv_conj_mem`: $`C` is
  stable under conjugation by $`j \Gamma`, and $`X` under conjugation by $`j H`.
* {forward}`TauCeti.IsSlice.conj_eq_conj_iff`: the fibres of
  $`(\gamma, y) \mapsto j(\gamma)\, y\, j(\gamma)^{-1}` on $`\Gamma \times X` are the $`H`-orbits.
* {forward}`TauCeti.IsSlice.of_conj_mem`: a closed set stable under conjugation by $`j \Gamma` is a
  slice for the whole group $`\Gamma`.

## References

* Harish-Chandra, _Harmonic analysis on reductive p-adic groups_, notes by G. van Dijk, Lecture
  Notes in Mathematics 162, Springer, 1970 (descent of invariant distributions to a slice).
* The definition adapts the declaration New.IsSlice of the formal proof ShortProof, grh-lean
  (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC), file
  src/Lib/Adelic/TraceFormula/FibreIntegral.lean; the proofs are written independently.
-/

public section

open Filter Set Topology

namespace TauCeti

variable {Γ G : Type*} [Group Γ] [Group G] {j : Γ →* G} {H : Subgroup Γ} {X C : Set G}

variable [TopologicalSpace Γ] [TopologicalSpace G]

variable (j H X C) in
/-- $`X \subseteq C \subseteq G` is a *slice* for the conjugation action of {lean}`Γ` on {lean}`G`
through {lean}`j`, with stabiliser {lean}`H`: {lean}`C` is closed and is the set of conjugates
$`j(\gamma)\, y\, j(\gamma)^{-1}` of points $`y \in X`; such a conjugate lies in {lean}`X` exactly
when $`\gamma \in H`; and near each point of {lean}`X`, every point of {lean}`C` is conjugated into
{lean}`X` by an element of {lean}`Γ` close to $`1`. -/
structure IsSlice : Prop where
  /-- The set {lean}`C` of conjugates of {lean}`X` is closed. -/
  isClosed : IsClosed C
  /-- {lean}`C` is the set of conjugates of the points of {lean}`X`. -/
  mem_iff : ∀ c, c ∈ C ↔ ∃ γ, ∃ y ∈ X, j γ * y * (j γ)⁻¹ = c
  /-- A conjugate of a point of {lean}`X` lies in {lean}`X` exactly when the conjugating element
  lies in {lean}`H`. -/
  conj_mem_iff : ∀ γ, ∀ y ∈ X, j γ * y * (j γ)⁻¹ ∈ X ↔ γ ∈ H
  /-- Near each point {lean}`y` of {lean}`X`, the points of {lean}`C` are conjugates of points of
  {lean}`X` by elements of any given neighbourhood of $`1` in {lean}`Γ`. -/
  eventually_exists_conj : ∀ y ∈ X, ∀ U ∈ 𝓝 (1 : Γ), ∀ᶠ c in 𝓝[C] y,
    ∃ u ∈ U, ∃ x ∈ X, j u * x * (j u)⁻¹ = c

namespace IsSlice

/-- A conjugate of a point of {lean}`X` lies in {lean}`C`. -/
theorem conj_mem (hs : IsSlice j H X C) (γ : Γ) {y : G} (hy : y ∈ X) :
    j γ * y * (j γ)⁻¹ ∈ C :=
  (hs.mem_iff _).2 ⟨γ, y, hy, rfl⟩

/-- The slice {lean}`X` is contained in {lean}`C`. -/
theorem subset (hs : IsSlice j H X C) : X ⊆ C := fun y hy => by
  simpa using hs.conj_mem 1 hy

/-- {lean}`C` is stable under conjugation by $`j \Gamma`. -/
theorem conj_mem_of_mem (hs : IsSlice j H X C) (δ : Γ) {c : G} (hc : c ∈ C) :
    j δ * c * (j δ)⁻¹ ∈ C := by
  obtain ⟨γ, y, hy, rfl⟩ := (hs.mem_iff c).1 hc
  convert hs.conj_mem (δ * γ) hy using 1
  simp only [map_mul, mul_inv_rev, mul_assoc]

/-- Conjugation by {lean}`(j h)⁻¹` for $`h \in H` preserves {lean}`X`. -/
theorem inv_conj_mem (hs : IsSlice j H X C) {h : Γ} (hh : h ∈ H) {y : G} (hy : y ∈ X) :
    (j h)⁻¹ * y * j h ∈ X := by
  simpa using (hs.conj_mem_iff h⁻¹ y hy).2 (inv_mem hh)

/-- *The fibres over {lean}`C` are the {lean}`H`-orbits.* Two points $`(\gamma, y)` and
$`(\gamma', y')` of $`\Gamma \times X` have the same conjugate
{lean}`j γ * y * (j γ)⁻¹ = j γ' * y' * (j γ')⁻¹` exactly when
$`(\gamma', y') = (\gamma h, j(h)^{-1}\, y\, j(h))` for some $`h \in H`. -/
theorem conj_eq_conj_iff (hs : IsSlice j H X C) {γ γ' : Γ} {y y' : G} (hy : y ∈ X)
    (hy' : y' ∈ X) :
    j γ * y * (j γ)⁻¹ = j γ' * y' * (j γ')⁻¹ ↔ ∃ h ∈ H, γ' = γ * h ∧ y' = (j h)⁻¹ * y * j h := by
  refine ⟨fun hc => ?_, ?_⟩
  · -- The element `h = γ⁻¹ * γ'` conjugates `y'` to `y`, hence lies in `H`.
    have hk : y' = (j (γ⁻¹ * γ'))⁻¹ * y * j (γ⁻¹ * γ') :=
      calc y' = (j γ')⁻¹ * (j γ' * y' * (j γ')⁻¹) * j γ' := by group
        _ = (j (γ⁻¹ * γ'))⁻¹ * y * j (γ⁻¹ * γ') := by
          rw [← hc]
          simp only [map_mul, map_inv]
          group
    have hkH : γ⁻¹ * γ' ∈ H := by
      have hk' : j (γ⁻¹ * γ')⁻¹ * y * (j (γ⁻¹ * γ')⁻¹)⁻¹ = y' := by rw [hk, map_inv, inv_inv]
      rw [← inv_mem_iff, ← hs.conj_mem_iff _ y hy, hk']
      exact hy'
    exact ⟨_, hkH, (mul_inv_cancel_left γ γ').symm, hk⟩
  · rintro ⟨h, -, rfl, rfl⟩
    simp only [map_mul]
    group

/-- A closed set {lean}`X` stable under conjugation by $`j \Gamma` is a slice for the whole group
{lean}`Γ`, with $`C = X`. -/
theorem of_conj_mem (hX : IsClosed X) (h : ∀ γ, ∀ y ∈ X, j γ * y * (j γ)⁻¹ ∈ X) :
    IsSlice j ⊤ X X where
  isClosed := hX
  mem_iff c := ⟨fun hc => ⟨1, c, hc, by simp⟩, fun ⟨γ, y, hy, hc⟩ => hc ▸ h γ y hy⟩
  conj_mem_iff γ y hy := by simpa using h γ y hy
  eventually_exists_conj y _ U hU := eventually_mem_nhdsWithin.mono fun c hc =>
    ⟨1, mem_of_mem_nhds hU, c, hc, by simp⟩

end IsSlice

end TauCeti
