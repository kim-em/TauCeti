/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Graph.Serre.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The Serre graph of a directed multigraph

A directed multigraph with vertices $`V` and edges $`E` is a pair of maps
$`\operatorname{src}, \operatorname{tgt} : E \to V`, the two ends of each edge. Loops
({forward_lean (ns := TauCeti.SerreGraph)}`src e = tgt e`) and parallel edges
($`\operatorname{src}(e) = \operatorname{src}(f)` and
$`\operatorname{tgt}(e) = \operatorname{tgt}(f)` with $`e \ne f`) are allowed. Its Serre graph
{forward}`TauCeti.SerreGraph.ofEnds` applied to $`\operatorname{src}` and $`\operatorname{tgt}` has
the vertices $`V` and the darts {forward_lean}`E × Bool`: the dart {forward_lean}`(e, true)` runs
along $`e` from {forward_lean (ns := TauCeti.SerreGraph)}`src e` to
{forward_lean (ns := TauCeti.SerreGraph)}`tgt e`, the dart {forward_lean}`(e, false)` runs back, and
reversal flips the Boolean. A loop thus gives two distinct darts with the same ends, as Serre's
convention requires.

The darts {forward_lean}`(e, true)` form an orientation,
{forward (full := TauCeti.SerreGraph.ofEndsPositive)}`SerreGraph.ofEndsPositive`, and
{forward (full := TauCeti.SerreGraph.ofEndsPositiveEquiv)}`SerreGraph.ofEndsPositiveEquiv`
identifies it with the edge type $`E`; neither depends on the ends, so both are stated on
{forward_lean}`E × Bool`. This is how chains on the edges of a multigraph, such as the dual graph of
a nodal curve, are compared with chains on the chosen darts of a Serre graph. The labelled graphs
{name (scope := "TauCeti.Combinatorics.Graph.Stallings.OfDigraph")}`TauCeti.StallingsGraph.ofDigraph`
are built on the same Serre graph.

## References

* J.-P. Serre, _Trees_, Chapter I, §2.1.
-/

public section

namespace TauCeti
namespace SerreGraph

universe u v

variable {V : Type u} {E : Type v}

/-- The Serre graph of the directed multigraph with ends
$`\operatorname{src}, \operatorname{tgt} : E \to V`. The dart {forward_lean}`(e, true)` runs along
$`e` from {forward_lean}`src e` to {forward_lean}`tgt e`, and {forward_lean}`(e, false)` is its
reverse. The carriers reduce to {name}`V` and {lean}`E × Bool`, so that vertices of {name}`V` and
pairs in {lean}`E × Bool` are accepted directly. -/
abbrev ofEnds (src tgt : E → V) : SerreGraph.{u, v} where
  V := V
  E := E × Bool
  src d := bif d.2 then src d.1 else tgt d.1
  rev d := (d.1, !d.2)
  rev_rev := by simp
  rev_ne := by simp [Prod.ext_iff]

variable (src tgt : E → V)

theorem ofEnds_src (d : (ofEnds src tgt).E) :
    (ofEnds src tgt).src d = bif d.2 then src d.1 else tgt d.1 :=
  (rfl)

@[simp] theorem ofEnds_rev (d : (ofEnds src tgt).E) : (ofEnds src tgt).rev d = (d.1, !d.2) :=
  (rfl)

@[simp] theorem ofEnds_tgt (d : (ofEnds src tgt).E) :
    (ofEnds src tgt).tgt d = bif d.2 then tgt d.1 else src d.1 := by
  obtain ⟨e, _ | _⟩ := d <;> rfl

/-- The positive darts {forward_lean}`(e, true)` of the Serre graph {name}`ofEnds`,
running along each edge from its source to its target. -/
def ofEndsPositive : Set (E × Bool) :=
  {d | d.2 = true}

@[simp] theorem mem_ofEndsPositive_iff (d : E × Bool) : d ∈ ofEndsPositive ↔ d.2 = true :=
  Iff.rfl

/-- The positive darts form an orientation: exactly one dart of each reversal pair. -/
theorem isOrientation_ofEndsPositive :
    (ofEnds src tgt).IsOrientation ofEndsPositive := by
  rw [isOrientation_iff]
  rintro ⟨e, _ | _⟩ <;> simp

/-- The edges of a multigraph correspond to the positive darts of its Serre graph. -/
def ofEndsPositiveEquiv : E ≃ ofEndsPositive (E := E) where
  toFun e := ⟨(e, true), rfl⟩
  invFun d := d.val.1
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨e, b⟩, hb⟩
    simp only [mem_ofEndsPositive_iff] at hb
    subst hb
    rfl

@[simp] theorem ofEndsPositiveEquiv_apply_coe (e : E) :
    (ofEndsPositiveEquiv e : E × Bool) = (e, true) :=
  (rfl)

@[simp] theorem ofEndsPositiveEquiv_symm_apply (d : ofEndsPositive (E := E)) :
    ofEndsPositiveEquiv.symm d = d.val.1 :=
  (rfl)

end SerreGraph
end TauCeti
