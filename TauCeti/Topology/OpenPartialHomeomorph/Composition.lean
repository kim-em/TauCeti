/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.OpenPartialHomeomorph.Composition
public import TauCeti.Logic.Equiv.PartialEquiv
import scripts.DocRoles

set_option doc.verso true

/-!
# Composing and restricting open partial homeomorphisms

This file supplements {module}`Mathlib.Topology.OpenPartialHomeomorph.Composition`:

* {forward}`OpenPartialHomeomorph.image_trans_source_inter`,
  {forward}`OpenPartialHomeomorph.image_restrOpen_source_inter`,
  {forward}`OpenPartialHomeomorph.image_symm_trans_source_inter`, and
  {forward}`OpenPartialHomeomorph.image_restrOpen_symm_trans_source_inter`: equational
  image-transport formulas for compositions {name}`OpenPartialHomeomorph.trans` of $`e` and $`e'`,
  open restrictions {name}`OpenPartialHomeomorph.restrOpen` of $`e` to an open set $`u` (with
  openness proof $`hu`), and chart transitions {name}`OpenPartialHomeomorph.trans` of
  {name}`OpenPartialHomeomorph.symm` of $`e` and $`e'`.
* {forward}`OpenPartialHomeomorph.mem_target_and_mem_source_of_mem_symm_trans_source`: a point of
  the source of a chart transition {name}`OpenPartialHomeomorph.trans` of
  {name}`OpenPartialHomeomorph.symm` of $`e` and $`e'` lies in the target of $`e`, and
  {name}`OpenPartialHomeomorph.symm` of $`e` sends it into the source of $`e'`; the
  open-partial-homeomorphism form of
  {name}`PartialEquiv.mem_target_and_mem_source_of_mem_symm_trans_source`.
* {forward}`OpenPartialHomeomorph.eventuallyEq_comp_symm_comp`: near a point of the source of $`e`,
  a map $`f` agrees with $`(f \circ e^{-1}) \circ e`, its reading in the chart composed with the
  chart; and {forward}`OpenPartialHomeomorph.eventuallyEq_comp_of_eqOn_comp_symm`: if that reading
  agrees with $`g` on an open set, then $`f` agrees with $`g \circ e` near the points of the source
  that $`e` maps there.
* {forward}`Homeomorph.refl_transOpenPartialHomeomorph`: precomposing an open partial homeomorphism
  with {name}`Homeomorph.refl` changes nothing; together with
  {name}`Homeomorph.trans_transOpenPartialHomeomorph` this makes
  {name}`Homeomorph.transOpenPartialHomeomorph` an action of homeomorphisms.
* {forward}`Homeomorph.symm_transOpenPartialHomeomorph_transOpenPartialHomeomorph` and
  {forward}`Homeomorph.transOpenPartialHomeomorph_symm_transOpenPartialHomeomorph`: precomposing
  with a homeomorphism and then with its inverse, in either order, changes nothing.
* {forward}`Homeomorph.eventuallyEq_symm_comp_transOpenPartialHomeomorph` and
  {forward}`Homeomorph.symm_eventuallyEq_symm_transOpenPartialHomeomorph_comp`: near a point of the
  source, $`h` is recovered from {name}`Homeomorph.transOpenPartialHomeomorph` of $`h` and $`e` by
  applying {name}`OpenPartialHomeomorph.symm` of $`e`, and {name}`Homeomorph.symm` of $`h` from $`e`
  by applying the inverse of $`e \circ h`.
-/

public section

open Topology

namespace OpenPartialHomeomorph

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- Pushing a set forward along a composition {lean}`e.trans e'` of open partial homeomorphisms
pushes its {lean}`e`-source trace through {lean}`e` and then its {lean}`e'`-source trace through
{lean}`e'`. -/
theorem image_trans_source_inter (e : OpenPartialHomeomorph X Y) (e' : OpenPartialHomeomorph Y Z)
    (s : Set X) :
    (e.trans e') '' ((e.trans e').source ∩ s) = e' '' (e'.source ∩ e '' (e.source ∩ s)) :=
  e.toPartialEquiv.image_trans_source_inter e'.toPartialEquiv s

/-- Restricting an open partial homeomorphism to an open subset {lean}`u` intersects
source-restricted images with the restricted target. -/
theorem image_restrOpen_source_inter (e : OpenPartialHomeomorph X Y) {u : Set X} (hu : IsOpen u)
    (s : Set X) :
    (e.restrOpen u hu) '' ((e.restrOpen u hu).source ∩ s) =
      (e.restrOpen u hu).target ∩ e '' (e.source ∩ s) :=
  e.toPartialEquiv.image_restr_source_inter u s

/-- A transition open partial homeomorphism {lean}`e.symm.trans e'` transports the {lean}`e`-image
of {lean}`s` onto the part of the {lean}`e'`-image of {lean}`s` lying in
{lean}`(e.symm.trans e').target`. -/
theorem image_symm_trans_source_inter (e : OpenPartialHomeomorph X Y)
    (e' : OpenPartialHomeomorph X Z) (s : Set X) :
    (e.symm.trans e') '' ((e.symm.trans e').source ∩ e '' (e.source ∩ s)) =
      (e.symm.trans e').target ∩ e' '' (e'.source ∩ s) :=
  e.toPartialEquiv.image_symm_trans_source_inter e'.toPartialEquiv s

/-- Restricting a transition open partial homeomorphism {lean}`e.symm.trans e'` to an open subset
$`u \subseteq Y` transports the {lean}`e`-image of {lean}`s` onto the part of the {lean}`e'`-image
of {lean}`s` lying in {lean}`((e.symm.trans e').restrOpen u hu).target`. -/
theorem image_restrOpen_symm_trans_source_inter (e : OpenPartialHomeomorph X Y)
    (e' : OpenPartialHomeomorph X Z) {u : Set Y} (hu : IsOpen u) (s : Set X) :
    ((e.symm.trans e').restrOpen u hu) ''
        (((e.symm.trans e').restrOpen u hu).source ∩ e '' (e.source ∩ s)) =
      ((e.symm.trans e').restrOpen u hu).target ∩ e' '' (e'.source ∩ s) :=
  e.toPartialEquiv.image_restr_symm_trans_source_inter e'.toPartialEquiv u s

/-- A point of the source of a chart transition {lean}`e.symm.trans e'` lies in the target of
{lean}`e`, and {lean}`e.symm` sends it into the source of {lean}`e'`. This is a converse of
{name}`PartialEquiv.mem_symm_trans_source`, specialising
{name}`PartialEquiv.mem_target_and_mem_source_of_mem_symm_trans_source`. -/
theorem mem_target_and_mem_source_of_mem_symm_trans_source {e : OpenPartialHomeomorph X Y}
    {e' : OpenPartialHomeomorph X Z} {y : Y} (hy : y ∈ (e.symm.trans e').source) :
    y ∈ e.target ∧ e.symm y ∈ e'.source :=
  PartialEquiv.mem_target_and_mem_source_of_mem_symm_trans_source hy

/-- Near a point {lean}`x` of the source of {lean}`e`, a map {lean}`f` is recovered from its reading
{lean}`f ∘ e.symm` in the chart by composing with {lean}`e`. -/
theorem eventuallyEq_comp_symm_comp {α : Type*} (e : OpenPartialHomeomorph X Y) {f : X → α}
    {x : X} (hx : x ∈ e.source) : f =ᶠ[𝓝 x] (f ∘ e.symm) ∘ e :=
  (e.eventually_left_inverse hx).mono fun _ hy ↦ by simp [hy]

/-- If {lean}`f` read in the chart {lean}`e` agrees with {lean}`g` on an open set {lean}`V`, then
{lean}`f` agrees with $`g \circ e` near every point of the source of {lean}`e` that {lean}`e` maps
into {lean}`V`. -/
theorem eventuallyEq_comp_of_eqOn_comp_symm {α : Type*} (e : OpenPartialHomeomorph X Y)
    {f : X → α} {g : Y → α} {V : Set Y} (hV : IsOpen V) (hfg : Set.EqOn (f ∘ e.symm) g V) {x : X}
    (hx : x ∈ e.source) (hxV : e x ∈ V) : f =ᶠ[𝓝 x] g ∘ e := by
  have h : f ∘ e.symm =ᶠ[𝓝 (e x)] g := Filter.eventually_of_mem (hV.mem_nhds hxV) hfg
  exact (e.eventuallyEq_comp_symm_comp hx).trans (h.comp_tendsto (e.continuousAt hx))

end OpenPartialHomeomorph

namespace Homeomorph

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Precomposing an open partial homeomorphism with the identity homeomorphism leaves it
unchanged. -/
@[simp, mfld_simps]
theorem refl_transOpenPartialHomeomorph (c : OpenPartialHomeomorph X Y) :
    (Homeomorph.refl X).transOpenPartialHomeomorph c = c := by
  simp [transOpenPartialHomeomorph_eq_trans]

variable {Z : Type*} [TopologicalSpace Z]

/-- Precomposing an open partial homeomorphism with a homeomorphism {lean}`h` and then with
{lean}`h.symm` leaves it unchanged. -/
@[simp, mfld_simps]
theorem symm_transOpenPartialHomeomorph_transOpenPartialHomeomorph (h : X ≃ₜ Y)
    (c : OpenPartialHomeomorph Y Z) :
    h.symm.transOpenPartialHomeomorph (h.transOpenPartialHomeomorph c) = c := by
  simp [← trans_transOpenPartialHomeomorph]

/-- Precomposing an open partial homeomorphism with {lean}`h.symm` for a homeomorphism {lean}`h` and
then with {lean}`h` leaves it unchanged. -/
@[simp, mfld_simps]
theorem transOpenPartialHomeomorph_symm_transOpenPartialHomeomorph (h : X ≃ₜ Y)
    (c : OpenPartialHomeomorph X Z) :
    h.transOpenPartialHomeomorph (h.symm.transOpenPartialHomeomorph c) = c := by
  simp [← trans_transOpenPartialHomeomorph]

/-- Near a point whose image under {lean}`h` lies in the source of {lean}`e`, the homeomorphism
{lean}`h` is the inverse of {lean}`e` after {lean}`h.transOpenPartialHomeomorph e`. -/
theorem eventuallyEq_symm_comp_transOpenPartialHomeomorph (h : X ≃ₜ Y)
    {e : OpenPartialHomeomorph Y Z} {x : X} (hx : h x ∈ e.source) :
    h =ᶠ[𝓝 x] e.symm ∘ h.transOpenPartialHomeomorph e :=
  (h.continuous.tendsto x).eventually (e.eventually_left_inverse hx) |>.mono fun _ hx' ↦ by
    simp [hx']

/-- Near a point of the source of {lean}`e`, the inverse of the homeomorphism {lean}`h` is the
inverse of {lean}`h.transOpenPartialHomeomorph e` after {lean}`e`. -/
theorem symm_eventuallyEq_symm_transOpenPartialHomeomorph_comp (h : X ≃ₜ Y)
    {e : OpenPartialHomeomorph Y Z} {y : Y} (hy : y ∈ e.source) :
    h.symm =ᶠ[𝓝 y] (h.transOpenPartialHomeomorph e).symm ∘ e :=
  (e.eventually_left_inverse hy).mono fun _ hy' ↦ by simp [hy']

end Homeomorph
