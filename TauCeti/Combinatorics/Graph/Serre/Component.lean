/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Graph.Serre.Iso
import TauCeti.Combinatorics.Graph.Serre.Path.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Connected components of Serre graphs

The connected component {forward_lean (ns := TauCeti)}`(Γ : SerreGraph).component v` of a vertex
$`v` in a Serre graph $`\Gamma` is the subgraph
({name (full := TauCeti.SerreGraph.subgraph)}`SerreGraph.subgraph`) spanned by the vertices and
darts reachable from $`v`. It is always connected, and when $`\Gamma` is preconnected
{forward}`TauCeti.SerreGraph.componentIsoOfPreconnected` (written Γ.componentIsoOfPreconnected)
identifies {forward_lean (ns := TauCeti)}`(Γ : SerreGraph).component v` with $`\Gamma`.

## Main definitions

* {forward}`TauCeti.SerreGraph.componentVertices`, {forward}`TauCeti.SerreGraph.componentDarts`: the
  vertices and darts of $`\Gamma` reachable from $`v`.
* {forward}`TauCeti.SerreGraph.component`, {forward}`TauCeti.SerreGraph.componentBase`,
  {forward}`TauCeti.SerreGraph.componentInclusion`: the connected component subgraph, its base
  vertex, and inclusion morphism.
* {forward}`TauCeti.SerreGraph.componentIsoOfPreconnected`: the isomorphism
  {forward_lean (ns := TauCeti)}`((Γ : SerreGraph).component v).Iso Γ` when $`\Gamma` is
  preconnected.

## Main results

* {forward}`TauCeti.SerreGraph.exists_component_path`: every path of $`\Gamma` starting in
  {forward_lean (ns := TauCeti)}`(Γ : SerreGraph).component v` lifts.
* {forward}`TauCeti.SerreGraph.component_connected`:
  {forward_lean (ns := TauCeti)}`(Γ : SerreGraph).component v` is connected.

## References

* J.-P. Serre, _Trees_, Chapter I, §2.1–§2.2.
-/

public section

universe u v

namespace TauCeti.SerreGraph

variable (Γ : SerreGraph.{u, v}) (v : Γ.V)

/-- The vertices of {lean}`Γ` reachable from {lean}`v` by an edge path. -/
def componentVertices : Set Γ.V := {a | Nonempty (Γ.Path v a)}

theorem mem_componentVertices_iff (a : Γ.V) :
    a ∈ Γ.componentVertices v ↔ Nonempty (Γ.Path v a) := Iff.rfl

/-- The base vertex {lean}`v` belongs to its own connected component. -/
@[simp] theorem self_mem_componentVertices : v ∈ Γ.componentVertices v := ⟨.nil⟩

/-- If the source of a dart lies in the component of {lean}`v`, so does its target. -/
theorem tgt_mem_componentVertices_of_src_mem {e : Γ.E} (he : Γ.src e ∈ Γ.componentVertices v) :
    Γ.tgt e ∈ Γ.componentVertices v := he.map (·.cons (Γ.dart e))

/-- The target of a dart lies in the component of {lean}`v` if and only if its source does. -/
theorem tgt_mem_componentVertices_iff (e : Γ.E) :
    Γ.tgt e ∈ Γ.componentVertices v ↔ Γ.src e ∈ Γ.componentVertices v :=
  ⟨fun h => by
    have hrev : Γ.src (Γ.rev e) ∈ Γ.componentVertices v := by rwa [Γ.src_rev]
    simpa only [Γ.tgt_rev] using Γ.tgt_mem_componentVertices_of_src_mem v hrev,
    Γ.tgt_mem_componentVertices_of_src_mem v⟩

/-- Reachability from a vertex in the component of {lean}`v` implies membership in the component. -/
theorem mem_componentVertices_of_path {a b : Γ.V} (ha : a ∈ Γ.componentVertices v)
    (p : Γ.Path a b) : b ∈ Γ.componentVertices v := ha.map (·.comp p)

/-- The darts of {lean}`Γ` whose source lies in the connected component of {lean}`v`. -/
def componentDarts : Set Γ.E := {e | Γ.src e ∈ Γ.componentVertices v}

theorem mem_componentDarts_iff (e : Γ.E) :
    e ∈ Γ.componentDarts v ↔ Nonempty (Γ.Path v (Γ.src e)) := Iff.rfl

/-- The dart set of a connected component is closed under reversal. -/
@[simp] theorem rev_mem_componentDarts_iff (e : Γ.E) :
    Γ.rev e ∈ Γ.componentDarts v ↔ e ∈ Γ.componentDarts v :=
  (Γ.tgt_mem_componentVertices_iff v e).trans Iff.rfl

/-- The source of a dart in the component lies in the component. -/
theorem src_mem_componentVertices {e : Γ.E} (he : e ∈ Γ.componentDarts v) :
    Γ.src e ∈ Γ.componentVertices v := he

/-- The target of a dart in the component lies in the component. -/
theorem tgt_mem_componentVertices {e : Γ.E} (he : e ∈ Γ.componentDarts v) :
    Γ.tgt e ∈ Γ.componentVertices v := Γ.tgt_mem_componentVertices_of_src_mem v he

/-- The connected component of {lean}`v` in {lean}`Γ`, as a Serre graph. -/
abbrev component : SerreGraph.{u, v} :=
  Γ.subgraph (Γ.componentVertices v) (Γ.componentDarts v) (fun _ => Γ.src_mem_componentVertices v)
    fun e => (Γ.rev_mem_componentDarts_iff v e).mpr

/-- The base vertex {lean}`v` as a vertex of {lean}`Γ.component v`. -/
def componentBase : (Γ.component v).V := ⟨v, Γ.self_mem_componentVertices v⟩

/-- The inclusion morphism from {lean}`Γ.component v` into {lean}`Γ`. -/
abbrev componentInclusion : (Γ.component v).Hom Γ := Γ.subgraphInclusion _ _ _ _

@[simp] theorem componentBase_val : (Γ.componentBase v).val = v := (rfl)

instance : Nonempty (Γ.component v).V := ⟨Γ.componentBase v⟩

instance [IsEmpty Γ.E] : IsEmpty (Γ.component v).E := ⟨fun e => isEmptyElim e.val⟩

/-- Every path in {lean}`Γ` starting at a vertex in the component of {lean}`v` lifts to
{lean}`Γ.component v`. -/
theorem exists_component_path {a b : Γ.V} (p : Γ.Path a b) (ha : a ∈ Γ.componentVertices v) :
    ∃ q : (Γ.component v).Path ⟨a, ha⟩ ⟨b, Γ.mem_componentVertices_of_path v ha p⟩,
      (Γ.componentInclusion v).toPrefunctor.mapPath q = p :=
  Γ.exists_subgraph_path _ _ _ _ p
    (fun _ he => let ⟨q, _, _⟩ := Path.exists_eq_cons_comp_of_mem_darts Γ p he
      Γ.mem_componentVertices_of_path v ha q)
    ha _

/-- Every vertex of {lean}`Γ.component v` is reachable from {lean}`Γ.componentBase v` within
{lean}`Γ.component v`. -/
theorem component_reachable (a : (Γ.component v).V) :
    Nonempty ((Γ.component v).Path (Γ.componentBase v) a) := by
  obtain ⟨a, ha⟩ := a; obtain ⟨p⟩ := (Γ.mem_componentVertices_iff v a).mp ha
  exact ⟨(Γ.exists_component_path v p (Γ.self_mem_componentVertices v)).choose⟩

/-- The connected component of any vertex is preconnected. -/
theorem component_preconnected : (Γ.component v).Preconnected :=
  (Γ.component v).preconnected_of_forall_nonempty_path (Γ.componentBase v) (Γ.component_reachable v)

/-- The connected component of any vertex is connected. -/
theorem component_connected : (Γ.component v).Connected :=
  ((Γ.component v).connected_iff).mpr ⟨⟨Γ.componentBase v⟩, Γ.component_preconnected v⟩

/-- When the connected component of {lean}`v` has no darts, it consists solely of {lean}`v`. -/
instance [IsEmpty (Γ.component v).E] : Unique (Γ.component v).V :=
  @uniqueOfSubsingleton _ (Γ.component_preconnected v).subsingleton_of_isEmpty (Γ.componentBase v)

variable {v}

/-- When {lean}`Γ` is preconnected, the inclusion of {lean}`Γ.component v` is an isomorphism onto
{lean}`Γ`. -/
def componentIsoOfPreconnected (hΓ : Γ.Preconnected) : (Γ.component v).Iso Γ where
  equivV := Equiv.subtypeUnivEquiv fun a =>
    (Γ.mem_componentVertices_iff v a).mpr (Γ.preconnected_iff.mp hΓ v a)
  equivE := Equiv.subtypeUnivEquiv fun e =>
    (Γ.mem_componentDarts_iff v e).mpr (Γ.preconnected_iff.mp hΓ v (Γ.src e))
  map_src _ := rfl
  map_rev _ := rfl

@[simp] theorem componentIsoOfPreconnected_equivV_apply (hΓ : Γ.Preconnected)
    (a : (Γ.component v).V) : (Γ.componentIsoOfPreconnected hΓ).equivV a = a.val := (rfl)

@[simp] theorem componentIsoOfPreconnected_equivE_apply (hΓ : Γ.Preconnected)
    (e : (Γ.component v).E) : (Γ.componentIsoOfPreconnected hΓ).equivE e = e.val := (rfl)

@[simp] theorem componentIsoOfPreconnected_equivV_symm_apply_val (hΓ : Γ.Preconnected)
    (a : Γ.V) : ((Γ.componentIsoOfPreconnected (v := v) hΓ).equivV.symm a).val = a := (rfl)

@[simp] theorem componentIsoOfPreconnected_equivE_symm_apply_val (hΓ : Γ.Preconnected)
    (e : Γ.E) : ((Γ.componentIsoOfPreconnected (v := v) hΓ).equivE.symm e).val = e := (rfl)

@[simp] theorem componentIsoOfPreconnected_equivV_symm_self (hΓ : Γ.Preconnected) :
    (Γ.componentIsoOfPreconnected hΓ).equivV.symm v = Γ.componentBase v := (rfl)

@[simp] theorem componentIsoOfPreconnected_toHom (hΓ : Γ.Preconnected) :
    (Γ.componentIsoOfPreconnected hΓ).toHom = Γ.componentInclusion v := (rfl)

end TauCeti.SerreGraph
