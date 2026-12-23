/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.FundamentalGroup.Incompressible
public import TauCeti.AlgebraicTopology.SemilocallySimplyConnected.On
public import TauCeti.Topology.PathComponent
import scripts.DocRoles

set_option doc.verso true

/-!
# Semilocal simple connectivity on subspaces

The connected covering spaces of a path-connected space are classified by subgroups of its
fundamental group as soon as the space is locally path-connected and semilocally simply connected.
This file shows that the second hypothesis is local, that it passes to retracts, and that it
passes to unions of path components. The corresponding facts for local path-connectedness are in
{module -checked}`TauCeti.Topology.Connected.LocallyPathConnected`.

* *Locality.* If a neighbourhood $`U` of a point is, as a subspace, semilocally simply connected at
  that point, then so is $`X` ({forward}`SemilocallySimplyConnectedAt.of_mem_nhds`): a loop in $`X`
  near the point lies in $`U`, and a null-homotopy in $`U` is one in $`X`. The converse fails, since
  the null-homotopies in $`X` may leave $`U`.
* *Retracts.* If $`s : X \to Y` and $`r : Y \to X` are continuous with $`r \circ s = id`, then $`X`
  inherits semilocal simple connectivity from $`Y`, because $`s` is injective on fundamental groups
  ({forward}`Function.LeftInverse.semilocallySimplyConnectedSpace`).
* *Unions of path components.* A subspace containing the path component of each of its points is
  semilocally simply connected when the ambient space is
  ({forward}`TauCeti.SemilocallySimplyConnectedSpace.subtype_of_pathComponent_subset`): a
  null-homotopy of a loop in it never leaves it
  ({name}`TauCeti.homotopic_of_map_subtypeVal_homotopic_of_pathComponent_subset`). This generalizes
  the instance for a single path component.

Together these reduce the two hypotheses for a mapping space into a manifold to the case of a
mapping space into an open subset of a vector space; see
{module -checked}`TauCeti.Topology.MappingSpace.NeighborhoodRetract`.

## Main results

* {forward}`TauCeti.SemilocallySimplyConnectedSpace.of_forall_exists_mem_nhds`: semilocal simple
  connectivity is local.
* {forward}`Function.LeftInverse.semilocallySimplyConnectedSpace`: semilocal simple connectivity
  passes to retracts.
* {forward}`TauCeti.SemilocallySimplyConnectedSpace.subtype_of_pathComponent_subset`: semilocal
  simple connectivity passes to unions of path components.

## References

* A. Hatcher, _Algebraic Topology_, Cambridge University Press, 2002, Section 1.3.
-/

public section

open Function Set Topology TauCeti
open scoped unitInterval

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-! ### Locality -/

/-- *Semilocal simple connectivity at a point is local.* If a neighbourhood {lean}`U` of a point
{lean}`x` is, as a subspace, semilocally simply connected at {lean}`x`, then so is the ambient
space: loops near {lean}`x` lie in {lean}`U`, and a null-homotopy in {lean}`U` is a null-homotopy in
the ambient space. -/
theorem SemilocallySimplyConnectedAt.of_mem_nhds {U : Set X} {x : X} (hU : U ∈ 𝓝 x)
    (h : SemilocallySimplyConnectedAt (⟨x, mem_of_mem_nhds hU⟩ : U)) :
    SemilocallySimplyConnectedAt x := by
  have hx : x ∈ U := mem_of_mem_nhds hU
  obtain ⟨V, hV, hloops⟩ := semilocallySimplyConnectedAt_def.1 h
  refine semilocallySimplyConnectedAt_def.2
    ⟨(↑) '' V, map_nhds_subtypeVal_eq_nhds hx hU ▸ Filter.image_mem_map hV, fun γ hγ ↦ ?_⟩
  have hmem (t : I) : γ t ∈ U := by
    obtain ⟨y, -, hy⟩ := hγ ⟨t, rfl⟩
    exact hy ▸ y.property
  have hγV : range (γ.codRestrict (x := ⟨x, hx⟩) (y := ⟨x, hx⟩) hmem) ⊆ V := by
    rintro _ ⟨t, rfl⟩
    obtain ⟨y, hyV, hy⟩ := hγ ⟨t, rfl⟩
    have hyt : γ.codRestrict (x := ⟨x, hx⟩) (y := ⟨x, hx⟩) hmem t = y :=
      Subtype.ext ((Path.codRestrict_coe _ hmem t).trans hy.symm)
    rwa [hyt]
  simpa [Path.map_refl] using (hloops _ hγV).map ⟨Subtype.val, continuous_subtypeVal⟩

/-- *Semilocal simple connectivity is local.* A space in which every point has a neighbourhood
that is semilocally simply connected as a subspace is semilocally simply connected. -/
theorem TauCeti.SemilocallySimplyConnectedSpace.of_forall_exists_mem_nhds
    (h : ∀ x : X, ∃ U ∈ 𝓝 x, SemilocallySimplyConnectedSpace U) :
    SemilocallySimplyConnectedSpace X where
  semilocallySimplyConnectedAt x := by
    obtain ⟨U, hU, _⟩ := h x
    exact .of_mem_nhds hU (SemilocallySimplyConnectedSpace.semilocallySimplyConnectedAt _)

/-! ### Retracts -/

/-- *A retract of a semilocally simply connected space is semilocally simply connected.* The
section {lean}`s` is injective on fundamental groups, since {lean}`r` is a left inverse of it. -/
theorem Function.LeftInverse.semilocallySimplyConnectedSpace [SemilocallySimplyConnectedSpace Y]
    {s : X → Y} {r : Y → X} (h : LeftInverse r s) (hr : Continuous r) (hs : Continuous s) :
    SemilocallySimplyConnectedSpace X :=
  .of_map_injective ⟨s, hs⟩ (isIncompressible_of_leftInverse (f := ⟨s, hs⟩) (r := ⟨r, hr⟩)
    (ContinuousMap.ext fun x ↦ h x)).fundamentalGroup_injective

/-! ### Unions of path components -/

/-- *A union of path components inherits semilocal simple connectivity.* If {lean}`S` contains the
path component of each of its points, a null-homotopy in the ambient space of a loop in {lean}`S`
stays in {lean}`S`. -/
theorem TauCeti.SemilocallySimplyConnectedSpace.subtype_of_pathComponent_subset
    [SemilocallySimplyConnectedSpace X] {S : Set X} (hS : ∀ x ∈ S, pathComponent x ⊆ S) :
    SemilocallySimplyConnectedSpace S where
  semilocallySimplyConnectedAt a := by
    obtain ⟨U, hU, hloops⟩ := semilocallySimplyConnectedAt_def.1
      (SemilocallySimplyConnectedSpace.semilocallySimplyConnectedAt (a : X))
    refine semilocallySimplyConnectedAt_def.2
      ⟨(↑) ⁻¹' U, continuous_subtypeVal.continuousAt.preimage_mem_nhds hU, fun γ hγ ↦ ?_⟩
    apply homotopic_of_map_subtypeVal_homotopic_of_pathComponent_subset (hS a a.property)
    rw [Path.map_refl]
    exact hloops _ (by
      rintro _ ⟨t, rfl⟩
      exact hγ ⟨t, rfl⟩)
