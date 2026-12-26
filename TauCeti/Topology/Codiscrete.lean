/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.DerivedSet
public import Mathlib.Topology.DiscreteSubset
public import Mathlib.Topology.Perfect
public import Mathlib.Topology.Separation.Hausdorff
import scripts.DocRoles

set_option doc.verso true

/-!
# Open sets, punctured neighborhoods, and density for {name}`Filter.codiscreteWithin`

Let $`U` be a subset of a topological space $`X`. Mathlib's
{name}`isClosed_sdiff_of_codiscreteWithin` shows that removing a set
$`t \in \operatorname{codiscreteWithin}(U)` from a closed set $`U` yields a closed set
$`U \setminus t`. This file supplies the dual punctured-neighborhood, open-set, and density
properties for sets $`s \in \operatorname{codiscreteWithin}(U)` and their complement
specializations $`s^c \in \operatorname{codiscreteWithin}(U)`:

* {forward}`TauCeti.nhdsNE_le_codiscreteWithin`,
  {forward}`TauCeti.inter_mem_nhdsNE_of_mem_codiscreteWithin`,
  {forward}`IsOpen.inter_mem_nhdsNE_of_mem_codiscreteWithin`, and
  {forward}`IsOpen.sdiff_mem_nhdsNE_of_compl_mem_codiscreteWithin`: whenever $`U \in \mathcal{N} x`
  (in particular for $`x \in U` when $`U` is open),
  $`\mathcal{N}[\ne] x \le \operatorname{codiscreteWithin}(U)`, so $`U \cap s` (and
  $`U \setminus s` when {forward_lean}`sᶜ ∈ Filter.codiscreteWithin U`) belongs to
  $`\mathcal{N}[\ne] x`.
* {forward}`IsOpen.inter_of_mem_codiscreteWithin` and
  {forward}`IsOpen.sdiff_of_compl_mem_codiscreteWithin`: intersecting an open set $`U` with
  $`s \in \operatorname{codiscreteWithin}(U)` (or removing $`s` with
  $`s^c \in \operatorname{codiscreteWithin}(U)`) produces an open set.
* {forward}`Preperfect.subset_closure_inter_of_mem_codiscreteWithin` and
  {forward}`Preperfect.eqOn_of_eventuallyEq_codiscreteWithin` (with {name}`sdiff` corollaries and
  {name}`IsOpen` specializations in a {name}`PerfectSpace`): when $`U` is preperfect and
  $`s \in \operatorname{codiscreteWithin}(U)`, $`U \cap s` is dense in $`U`, so continuous maps on
  $`U` into a Hausdorff space that agree along $`\operatorname{codiscreteWithin}(U)` (or on
  $`U \setminus s` for $`s^c \in \operatorname{codiscreteWithin}(U)`) agree on all of $`U`.
* {forward}`IsCompact.finite_inter_of_compl_mem_codiscreteWithin`: any compact subset
  $`K \subseteq U` meets $`s` in a finite set whenever
  $`s^c \in \operatorname{codiscreteWithin}(U)`.
* {forward}`TauCeti.compl_mem_codiscreteWithin_of_subset_compl_derivedSet`,
  {forward}`TauCeti.subset_compl_derivedSet_of_compl_mem_codiscreteWithin`, and
  {forward}`TauCeti.compl_mem_codiscreteWithin_iff_subset_compl_derivedSet`: for $`E \subseteq U`,
  $`E^c \in \operatorname{codiscreteWithin}(U)` holds exactly when $`U` avoids the derived set
  $`\operatorname{derivedSet}(E)`. In a $`T_1` space this thickens any such $`U` to the open
  superset $`\operatorname{derivedSet}(E)^c`, within which $`E^c` remains codiscrete.
* {forward}`Homeomorph.preimage_mem_codiscreteWithin`: a homeomorphism $`e` carries codiscreteness
  within $`t` to codiscreteness of preimages within {forward_lean}`e ⁻¹' t`, and back.
-/

public section

open Filter Set Topology

section TopologicalSpace

variable {X : Type*} [TopologicalSpace X] {U K s : Set X}

/-- If {lean}`U` is a neighborhood of {lean}`x`, the punctured neighborhood filter
$`\mathcal{N}[\ne] x` is finer than {lean}`Filter.codiscreteWithin U`. -/
theorem TauCeti.nhdsNE_le_codiscreteWithin {x : X} (hU : U ∈ 𝓝 x) :
    𝓝[≠] x ≤ codiscreteWithin U :=
  (le_inf nhdsWithin_le_nhds
    (le_principal_iff.2 (inter_mem (nhdsWithin_le_nhds hU) self_mem_nhdsWithin))).trans
    (nhdsWithin_le_codiscreteWithin (mem_of_mem_nhds hU))

/-- If {lean}`U` is a neighborhood of {lean}`x` and {lean}`s ∈ Filter.codiscreteWithin U`, then
$`U \cap s` is a punctured neighborhood of {lean}`x`. -/
theorem TauCeti.inter_mem_nhdsNE_of_mem_codiscreteWithin {x : X} (hU : U ∈ 𝓝 x)
    (hs : s ∈ codiscreteWithin U) : U ∩ s ∈ 𝓝[≠] x :=
  inter_mem (nhdsWithin_le_nhds hU) (TauCeti.nhdsNE_le_codiscreteWithin hU hs)

/-- If {lean}`U` is open and {lean}`s ∈ Filter.codiscreteWithin U`, then $`U \cap s` is a punctured
neighborhood of every point of {lean}`U`. -/
theorem IsOpen.inter_mem_nhdsNE_of_mem_codiscreteWithin (hU : IsOpen U)
    (hs : s ∈ codiscreteWithin U) {x : X} (hx : x ∈ U) : U ∩ s ∈ 𝓝[≠] x :=
  TauCeti.inter_mem_nhdsNE_of_mem_codiscreteWithin (hU.mem_nhds hx) hs

/-- If {lean}`U` is open and {lean}`sᶜ ∈ Filter.codiscreteWithin U`, then {lean}`U \ s` is a
punctured neighborhood of every point of {lean}`U`. -/
theorem IsOpen.sdiff_mem_nhdsNE_of_compl_mem_codiscreteWithin (hU : IsOpen U)
    (hs : sᶜ ∈ codiscreteWithin U) {x : X} (hx : x ∈ U) : U \ s ∈ 𝓝[≠] x :=
  hU.inter_mem_nhdsNE_of_mem_codiscreteWithin hs hx

/-- If {lean}`U` is open and {lean}`s` belongs to {lean}`Filter.codiscreteWithin U`, then
$`U \cap s` is open. -/
theorem IsOpen.inter_of_mem_codiscreteWithin (hU : IsOpen U) (hs : s ∈ codiscreteWithin U) :
    IsOpen (U ∩ s) :=
  isOpen_iff_mem_nhds.2 fun _ hx =>
    insert_eq_of_mem hx ▸
      insert_mem_nhds_iff.2 (hU.inter_mem_nhdsNE_of_mem_codiscreteWithin hs hx.1)

/-- Removing a set {lean}`s` whose complement belongs to {lean}`Filter.codiscreteWithin U` from an
open set {lean}`U` yields an open set {lean}`U \ s`. -/
theorem IsOpen.sdiff_of_compl_mem_codiscreteWithin (hU : IsOpen U)
    (hs : sᶜ ∈ codiscreteWithin U) : IsOpen (U \ s) :=
  hU.inter_of_mem_codiscreteWithin hs

/-- Intersecting a preperfect set {lean}`U` with {lean}`s ∈ Filter.codiscreteWithin U` yields a
subset whose closure contains {lean}`U`. -/
theorem Preperfect.subset_closure_inter_of_mem_codiscreteWithin
    (hU : Preperfect U) (hs : s ∈ codiscreteWithin U) : U ⊆ closure (U ∩ s) := fun x hx => by
  rw [mem_closure_iff_nhdsWithin_neBot]
  have hne : (𝓝[U \ {x}] x).NeBot := accPt_principal_iff_nhdsWithin.1 (hU x hx)
  have hmem : U ∩ s ∈ 𝓝[U \ {x}] x :=
    mem_of_superset (inter_mem self_mem_nhdsWithin (nhdsWithin_le_codiscreteWithin hx hs))
      fun _ ⟨hyU, hys⟩ => ⟨hyU.1, hys⟩
  exact hne.mono (le_inf nhdsWithin_le_nhds (le_principal_iff.2 hmem))

/-- Removing {lean}`s` with {lean}`sᶜ ∈ Filter.codiscreteWithin U` from a preperfect set {lean}`U`
leaves a subset whose closure contains {lean}`U`. -/
theorem Preperfect.subset_closure_sdiff_of_compl_mem_codiscreteWithin
    (hU : Preperfect U) (hs : sᶜ ∈ codiscreteWithin U) : U ⊆ closure (U \ s) :=
  hU.subset_closure_inter_of_mem_codiscreteWithin hs

/-- Two continuous functions on a preperfect set {lean}`U` into a Hausdorff space that agree
eventually along {lean}`Filter.codiscreteWithin U` agree on all of {lean}`U`. -/
theorem Preperfect.eqOn_of_eventuallyEq_codiscreteWithin {Y : Type*}
    [TopologicalSpace Y] [T2Space Y] {f g : X → Y} (hU : Preperfect U)
    (hf : ContinuousOn f U) (hg : ContinuousOn g U)
    (hfg : f =ᶠ[codiscreteWithin U] g) : EqOn f g U := by
  have heq : EqOn f g (U ∩ {x | f x = g x}) := fun _ hx => hx.2
  exact heq.of_subset_closure hf hg inter_subset_left
    (hU.subset_closure_inter_of_mem_codiscreteWithin hfg)

/-- Two continuous functions on a preperfect set {lean}`U` into a Hausdorff space that agree on
{lean}`U \ s` for {lean}`sᶜ ∈ Filter.codiscreteWithin U` agree on all of {lean}`U`. -/
theorem Preperfect.eqOn_of_eqOn_sdiff_of_compl_mem_codiscreteWithin {Y : Type*}
    [TopologicalSpace Y] [T2Space Y] {f g : X → Y} (hU : Preperfect U)
    (hs : sᶜ ∈ codiscreteWithin U) (hf : ContinuousOn f U) (hg : ContinuousOn g U)
    (hfg : EqOn f g (U \ s)) : EqOn f g U :=
  hU.eqOn_of_eventuallyEq_codiscreteWithin hf hg
    (mem_of_superset (inter_mem (self_mem_codiscreteWithin U) hs) hfg)

/-- In a {name}`PerfectSpace`, intersecting an open set {lean}`U` with
{lean}`s ∈ Filter.codiscreteWithin U` yields a subset whose closure contains {lean}`U`. -/
theorem IsOpen.subset_closure_inter_of_mem_codiscreteWithin [PerfectSpace X]
    (hU : IsOpen U) (hs : s ∈ codiscreteWithin U) : U ⊆ closure (U ∩ s) :=
  hU.preperfect.subset_closure_inter_of_mem_codiscreteWithin hs

/-- In a {name}`PerfectSpace`, removing {lean}`s` with {lean}`sᶜ ∈ Filter.codiscreteWithin U` from
an open set {lean}`U` leaves a subset whose closure contains {lean}`U`. -/
theorem IsOpen.subset_closure_sdiff_of_compl_mem_codiscreteWithin [PerfectSpace X]
    (hU : IsOpen U) (hs : sᶜ ∈ codiscreteWithin U) : U ⊆ closure (U \ s) :=
  hU.preperfect.subset_closure_sdiff_of_compl_mem_codiscreteWithin hs

/-- In a {name}`PerfectSpace`, two continuous functions on an open set {lean}`U` into a Hausdorff
space that agree eventually along {lean}`Filter.codiscreteWithin U` agree on all of {lean}`U`. -/
theorem IsOpen.eqOn_of_eventuallyEq_codiscreteWithin [PerfectSpace X] {Y : Type*}
    [TopologicalSpace Y] [T2Space Y] {f g : X → Y} (hU : IsOpen U)
    (hf : ContinuousOn f U) (hg : ContinuousOn g U)
    (hfg : f =ᶠ[codiscreteWithin U] g) : EqOn f g U :=
  hU.preperfect.eqOn_of_eventuallyEq_codiscreteWithin hf hg hfg

/-- In a {name}`PerfectSpace`, two continuous functions on an open set {lean}`U` into a Hausdorff
space that agree on {lean}`U \ s` for {lean}`sᶜ ∈ Filter.codiscreteWithin U` agree on all of
{lean}`U`. -/
theorem IsOpen.eqOn_of_eqOn_sdiff_of_compl_mem_codiscreteWithin [PerfectSpace X] {Y : Type*}
    [TopologicalSpace Y] [T2Space Y] {f g : X → Y} (hU : IsOpen U)
    (hs : sᶜ ∈ codiscreteWithin U) (hf : ContinuousOn f U) (hg : ContinuousOn g U)
    (hfg : EqOn f g (U \ s)) : EqOn f g U :=
  hU.preperfect.eqOn_of_eqOn_sdiff_of_compl_mem_codiscreteWithin hs hf hg hfg

/-- If {lean}`sᶜ ∈ Filter.codiscreteWithin U`, every compact subset $`K \subseteq U` meets {lean}`s`
in a finite set. -/
theorem IsCompact.finite_inter_of_compl_mem_codiscreteWithin (hK : IsCompact K) (hKU : K ⊆ U)
    (hs : sᶜ ∈ codiscreteWithin U) : (K ∩ s).Finite := by
  simpa only [sdiff_compl] using
    hK.finite_sdiff_of_mem_codiscreteWithin (codiscreteWithin_mono hKU hs)

/-- The complement of {lean}`E` is codiscrete within any set avoiding {lean}`derivedSet E`. -/
theorem TauCeti.compl_mem_codiscreteWithin_of_subset_compl_derivedSet {E : Set X}
    (hU : U ⊆ (derivedSet E)ᶜ) : Eᶜ ∈ codiscreteWithin U := by
  rw [mem_codiscreteWithin_accPt]
  exact fun x hx hacc =>
    hU hx (hacc.mono (principal_mono.mpr fun y hy => by_contra fun hyE => hy.2 hyE))

/-- If $`E \subseteq U` and {lean}`Eᶜ ∈ Filter.codiscreteWithin U`, then {lean}`U` contains no
accumulation point of {lean}`E`. -/
theorem TauCeti.subset_compl_derivedSet_of_compl_mem_codiscreteWithin {E : Set X}
    (hEU : E ⊆ U) (hE : Eᶜ ∈ codiscreteWithin U) : U ⊆ (derivedSet E)ᶜ := fun x hx hxacc =>
  mem_codiscreteWithin_accPt.mp hE x hx
    (hxacc.mono (principal_mono.mpr fun _ hy => ⟨hEU hy, not_not.mpr hy⟩))

/-- For $`E \subseteq U`, {lean}`Eᶜ ∈ Filter.codiscreteWithin U` holds if and only if {lean}`U` is
disjoint from {lean}`derivedSet E`. -/
theorem TauCeti.compl_mem_codiscreteWithin_iff_subset_compl_derivedSet {E : Set X}
    (hEU : E ⊆ U) : Eᶜ ∈ codiscreteWithin U ↔ U ⊆ (derivedSet E)ᶜ :=
  ⟨TauCeti.subset_compl_derivedSet_of_compl_mem_codiscreteWithin hEU,
    TauCeti.compl_mem_codiscreteWithin_of_subset_compl_derivedSet⟩

/-- Under a homeomorphism {lean}`e`, the preimage {lean}`e ⁻¹' s` is codiscrete within
{lean}`e ⁻¹' t` exactly when {lean}`s` is codiscrete within {lean}`t`. -/
theorem Homeomorph.preimage_mem_codiscreteWithin {Y : Type*} [TopologicalSpace Y] (e : X ≃ₜ Y)
    {s t : Set Y} : e ⁻¹' s ∈ codiscreteWithin (e ⁻¹' t) ↔ s ∈ codiscreteWithin t := by
  rw [← e.image_symm]
  exact e.symm.isEmbedding.image_mem_codiscreteWithin

end TopologicalSpace
