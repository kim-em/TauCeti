/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.ContinuousMap.Sigma
public import TauCeti.Topology.Homotopy.HomotopyGroup.Map
public import TauCeti.Topology.PathComponent
import TauCeti.Topology.Homotopy.GenLoop.Homotopic
import scripts.DocRoles

set_option doc.verso true

/-!
# Homotopy groups only see the path component of the base point

In positive dimension a generalized loop $`I^N \to X` based at $`x` takes all its values in the path
component of $`x`, since the cube is path-connected and its boundary, which goes to $`x`, is
nonempty ({forward}`GenLoop.apply_mem_pathComponent`). So the map induced on $`\pi_N(X, x)` by a
continuous map depends only on its restriction to that path component
({forward}`HomotopyGroup.map_eq_of_eqOn_pathComponent`), and a subspace containing that path
component has the same homotopy groups at $`x`
({forward}`HomotopyGroup.bijective_map_subtypeVal_of_pathComponent_subset`).

In particular, for a disjoint union $`\Sigma i, X i` the inclusion of the summand $`X i` induces
bijections $`\pi_N(X i, x) \to \pi_N(\Sigma i, X i, \langle i, x\rangle)` in positive dimension
({forward}`HomotopyGroup.bijective_map_sigmaMk`): it has a retraction
({name}`ContinuousMap.sigmaRetraction`), collapsing every other summand to $`x`, and the composite
the other way round is the identity on the summand, which contains the path component of
$`\langle i, x\rangle`. In dimension zero this fails as soon as there is a second nonempty summand.
These are the homotopy groups of a CW approximation assembled from one approximation for each path
component.

## Main results

* {forward}`GenLoop.apply_mem_pathComponent`: a positive-dimensional generalized loop stays in the
  path component of its base point.
* {forward}`HomotopyGroup.map_eq_of_eqOn_pathComponent`: maps agreeing on the path component of the
  base point induce the same map on positive-dimensional homotopy groups.
* {forward}`HomotopyGroup.bijective_map_subtypeVal_of_pathComponent_subset`: a subspace containing
  the path component of the base point has the same positive-dimensional homotopy groups.
* {forward}`HomotopyGroup.subsingleton_iff_of_pathComponent_subset`: in positive dimension, such a
  subspace has trivial $`N`-th homotopy group if and only if the ambient space does.
* {forward}`FundamentalGroup.bijective_mapOfEq_subtypeVal_of_pathComponent_subset`: the inclusion of
  such a subspace induces a bijection on fundamental groups.
* {forward}`HomotopyGroup.subtypeValMulEquivOfPathComponentSubset`: the same, as a group
  isomorphism.
* {forward}`HomotopyGroup.map_subtypeVal_map_pathComponent`: restricting a homeomorphism to path
  components and then including is including and then applying the homeomorphism, on homotopy
  groups.
* {forward}`HomotopyGroup.bijective_map_sigmaMk`: a summand of a disjoint union has the same
  positive-dimensional homotopy groups as the disjoint union.
-/

public section

open scoped unitInterval Topology Topology.Homotopy
open Topology.Homotopy

variable {N X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {x : X} {y : Y}

namespace GenLoop

/-- In positive dimension a generalized loop based at {lean}`x` takes its values in the path
component of {lean}`x`. -/
theorem apply_mem_pathComponent [Nonempty N] (p : Ω^ N X x) (t : I^N) : p t ∈ pathComponent x := by
  obtain ⟨i⟩ := ‹Nonempty N›
  have : PathConnectedSpace I :=
    (Set.projIcc_surjective (zero_le_one : (0 : ℝ) ≤ 1)).pathConnectedSpace continuous_projIcc
  have h : Joined (p 0) (p t) := (PathConnectedSpace.joined (0 : I^N) t).map p.val.continuous
  rw [_root_.GenLoop.boundary p 0 ⟨i, Or.inl rfl⟩] at h
  exact h

/-- In positive dimension, postcomposing a generalized loop based at {lean}`x` with two maps that
agree on the path component of {lean}`x` gives the same generalized loop. -/
theorem map_eq_of_eqOn_pathComponent [Nonempty N] {f g : C(X, Y)}
    (h : Set.EqOn f g (pathComponent x)) (hf : f x = y) (hg : g x = y) (p : Ω^ N X x) :
    map f hf p = map g hg p :=
  _root_.GenLoop.ext _ _ fun t ↦ by
    rw [map_apply, map_apply]
    exact h (apply_mem_pathComponent p t)

end GenLoop

namespace HomotopyGroup

/-- In positive dimension, the map induced on the homotopy group at {lean}`x` depends only on the
values of the continuous map on the path component of {lean}`x`. -/
theorem map_eq_of_eqOn_pathComponent [Nonempty N] {f g : C(X, Y)}
    (h : Set.EqOn f g (pathComponent x)) (hf : f x = y) (hg : g x = y) :
    map (N := N) f hf = map g hg :=
  funext fun a ↦ Quotient.inductionOn a fun p ↦
    congrArg _ (GenLoop.map_eq_of_eqOn_pathComponent h hf hg p)

/-- *Homotopy groups of a subspace containing a path component.* In positive dimension, if a
subspace {lean}`S` contains the path component of $`x \in S`, its inclusion induces a bijection
$`\pi_N(S, x) \to \pi_N(X, x)`: generalized loops based at {lean}`x`, and homotopies between them
relative to the boundary of the cube, take their values in the path component of {lean}`x`. -/
theorem bijective_map_subtypeVal_of_pathComponent_subset [Nonempty N] {S : Set X} {x : S}
    {x' : X} (hS : pathComponent (x : X) ⊆ S) (hx : (x : X) = x') :
    Function.Bijective (map (N := N) ⟨Subtype.val, continuous_subtypeVal⟩ hx) := by
  subst hx
  obtain ⟨i⟩ := ‹Nonempty N›
  have : PathConnectedSpace I :=
    (Set.projIcc_surjective (zero_le_one : (0 : ℝ) ≤ 1)).pathConnectedSpace continuous_projIcc
  -- A generalized loop at `x` corestricts to `S`.
  let lift (p : Ω^ N X x) : Ω^ N S x :=
    ⟨⟨fun t ↦ ⟨p t, hS (GenLoop.apply_mem_pathComponent p t)⟩, by fun_prop⟩,
      fun t ht ↦ Subtype.ext (_root_.GenLoop.boundary p t ht)⟩
  refine ⟨fun a b hab ↦ ?_, fun a ↦ ?_⟩
  · induction a using Quotient.inductionOn with | h α => ?_
    induction b using Quotient.inductionOn with | h β => ?_
    rw [map_mk, map_mk] at hab
    obtain ⟨H⟩ := Quotient.exact hab
    -- Every value of the homotopy is joined to its value at a corner of the cube, which is `x`.
    have hH (z : I × I^N) : H z ∈ S := by
      have h0 : H (0, 0) = x :=
        (H.eq_fst _ ⟨i, Or.inl rfl⟩).trans (_root_.GenLoop.boundary _ 0 ⟨i, Or.inl rfl⟩)
      have h := (PathConnectedSpace.joined ((0 : I), (0 : I^N)) z).map H.continuous
      rw [h0] at h
      exact hS h
    refine Quotient.sound (GenLoop.homotopic_of_continuousMap
      ⟨fun z ↦ ⟨H z, hH z⟩, by fun_prop⟩ (fun t ↦ Subtype.ext ?_) (fun t ↦ Subtype.ext ?_)
      fun s t ht ↦ Subtype.ext ?_)
    · exact (H.apply_zero t).trans (GenLoop.map_apply _ _ α t)
    · exact (H.apply_one t).trans (GenLoop.map_apply _ _ β t)
    · exact (H.eq_fst s ht).trans (_root_.GenLoop.boundary _ t ht)
  · induction a using Quotient.inductionOn with | h p => ?_
    exact ⟨⟦lift p⟧, congrArg _ (_root_.GenLoop.ext _ _ fun t ↦ GenLoop.map_apply _ _ _ t)⟩

/-- In positive dimension, a subspace containing the path component of $`x \in S` has trivial
{lean}`N`-th homotopy group at {lean}`x` if and only if the ambient space does. -/
theorem subsingleton_iff_of_pathComponent_subset [Nonempty N] {S : Set X} {x : S}
    {x' : X} (hS : pathComponent (x : X) ⊆ S) (hx : (x : X) = x') :
    Subsingleton (HomotopyGroup N S x) ↔ Subsingleton (HomotopyGroup N X x') :=
  (Equiv.ofBijective _ (bijective_map_subtypeVal_of_pathComponent_subset hS hx)).subsingleton_congr

/-- If a subspace {lean}`S` contains the path component of $`x \in S`, its inclusion induces a
bijection $`\pi_1(S, x) \to \pi_1(X, x')` on fundamental groups. -/
theorem _root_.FundamentalGroup.bijective_mapOfEq_subtypeVal_of_pathComponent_subset
    {S : Set X} {x : S} {x' : X} (hS : pathComponent (x : X) ⊆ S) (hx : (x : X) = x') :
    Function.Bijective (FundamentalGroup.mapOfEq (ContinuousMap.subtypeVal S) hx) :=
  (bijective_map_iff_bijective_mapOfEq (ContinuousMap.subtypeVal S) hx).1
    (bijective_map_subtypeVal_of_pathComponent_subset hS hx)

/-- *The homotopy groups of a subspace containing a path component*, as a group isomorphism. In
positive dimension, if a subspace {lean}`S` contains the path component of $`x \in S`, its inclusion
induces an isomorphism $`\pi_N(S, x) \simeq_{*} \pi_N(X, x)`. -/
noncomputable def subtypeValMulEquivOfPathComponentSubset [DecidableEq N] [Nonempty N]
    {S : Set X} {x : S} {x' : X} (hS : pathComponent (x : X) ⊆ S) (hx : (x : X) = x') :
    HomotopyGroup N S x ≃* HomotopyGroup N X x' :=
  MulEquiv.ofBijective (mapHom ⟨Subtype.val, continuous_subtypeVal⟩ hx) <|
    funext (mapHom_apply (N := N) (⟨Subtype.val, continuous_subtypeVal⟩ : C(S, X)) hx) ▸
      bijective_map_subtypeVal_of_pathComponent_subset hS hx

/-- {name}`HomotopyGroup.subtypeValMulEquivOfPathComponentSubset` is the map induced by the
inclusion. -/
@[simp]
theorem subtypeValMulEquivOfPathComponentSubset_apply [DecidableEq N] [Nonempty N] {S : Set X}
    {x : S} {x' : X} (hS : pathComponent (x : X) ⊆ S) (hx : (x : X) = x')
    (a : HomotopyGroup N S x) :
    subtypeValMulEquivOfPathComponentSubset hS hx a =
      map ⟨Subtype.val, continuous_subtypeVal⟩ hx a := by
  rw [subtypeValMulEquivOfPathComponentSubset, MulEquiv.ofBijective_apply, mapHom_apply]

/-- *Restricting a homeomorphism to path components commutes with the inclusions on homotopy
groups.* For a homeomorphism {lean}`e` with {lean}`e a = b`, mapping a class along the restriction
{lean}`e.pathComponent h` of {lean}`e` to the path components of {lean}`a` and {lean}`b` and then
along the inclusion of the path component of {lean}`b` gives the same class as mapping along the
inclusion of the path component of {lean}`a` and then along {lean}`e`. -/
theorem map_subtypeVal_map_pathComponent (e : X ≃ₜ Y) {a : X} {b : Y} (h : e a = b)
    (hab : (e.pathComponent h).toContinuousMap (TauCeti.pathComponentSelf a) =
      TauCeti.pathComponentSelf b)
    (c : HomotopyGroup N (pathComponent a) (TauCeti.pathComponentSelf a)) :
    map (⟨Subtype.val, continuous_subtypeVal⟩ : C(pathComponent b, Y)) rfl
        (map (e.pathComponent h).toContinuousMap hab c) =
      map e.toContinuousMap h
        (map (⟨Subtype.val, continuous_subtypeVal⟩ : C(pathComponent a, X)) rfl c) :=
  (map_comp_apply _ _ _ _ _).trans <|
    (map_congr (ContinuousMap.ext (e.coe_pathComponent_apply h)) _ _ _).trans
      (map_comp_apply _ _ _ _ _).symm

section Sigma

variable {ι : Type*} {Z : ι → Type*} [∀ i, TopologicalSpace (Z i)]

/-- *Homotopy groups of a disjoint union.* In positive dimension, the inclusion of a summand
{lean}`Z i` into the disjoint union {lean}`Σ j, Z j` induces a bijection on homotopy groups at every
point of the summand. -/
theorem bijective_map_sigmaMk [Nonempty N] (i : ι) (z : Z i) :
    Function.Bijective (map (N := N) (x := z) (ContinuousMap.sigmaMk (X := Z) i) rfl) := by
  let ι' : C(Z i, Σ j, Z j) := ContinuousMap.sigmaMk i
  let r := ContinuousMap.sigmaRetraction i z
  have hr : r (ι' z) = z := ContinuousMap.sigmaRetraction_sigmaMk i z z
  have hri : r.comp ι' = ContinuousMap.id (Z i) := ContinuousMap.sigmaRetraction_comp_sigmaMk i z
  -- On the summand of `⟨i, z⟩`, which contains its path component, `ι' ∘ r` is the identity.
  have hir : Set.EqOn (ι'.comp r) (ContinuousMap.id _) (pathComponent (ι' z)) := by
    intro p hp
    obtain ⟨w, rfl⟩ := (isClopen_range_sigmaMk.connectedComponent_subset ⟨z, rfl⟩)
      (pathComponent_subset_component _ hp)
    simp [ι', r]
  refine Function.bijective_iff_has_inverse.2 ⟨map r hr, fun a ↦ ?_, fun a ↦ ?_⟩
  · exact map_map_of_comp_eq_id r ι' rfl hr hri a
  · exact (map_comp_apply _ _ _ _ a).trans
      ((congrFun (map_eq_of_eqOn_pathComponent hir _ rfl) a).trans (map_id_apply a))

end Sigma

end HomotopyGroup
