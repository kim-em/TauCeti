/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.LineGraph
public import TauCeti.Combinatorics.SimpleGraph.Basic
public import TauCeti.Combinatorics.SimpleGraph.Johnson.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The triangular graph is the line graph of the complete graph

The triangular graph $`J(|\alpha|, 2)` is isomorphic to the line graph of the complete graph on
$`\alpha`. An edge $`s(a, b)` of $`\top` corresponds to the $`2`-subset $`\{a, b\}` of $`\alpha`.
Two distinct edges share an endpoint exactly when the corresponding $`2`-subsets meet, which is
adjacency in $`J(|\alpha|, 2)`.

## Main definitions

* {forward}`TauCeti.lineGraphTopIsoJohnsonGraph`: the line graph of the complete graph on
  $`\alpha` is isomorphic to $`J(|\alpha|, 2)`, via
  {name}`SimpleGraph.topEdgeSetEquivFinsetCardTwo`.

## Main results

* {forward}`TauCeti.coe_lineGraphTopIsoJohnsonGraph_apply`,
  {forward}`TauCeti.lineGraphTopIsoJohnsonGraph_apply_mk`: the isomorphism sends the edge $`s(a, b)`
  to the $`2`-subset $`\{a, b\}`.
* {forward}`TauCeti.nonempty_iso_johnsonGraph_two_lineGraph`: $`J(|\alpha|, 2)` is isomorphic to the
  line graph of the complete graph on $`\alpha`.

## References

* A. E. Brouwer and W. H. Haemers, _Spectra of Graphs_, Universitext, Springer, 2012,
  Section 1.4.5, p. 10, and Section 12.4.2, p. 179.
-/

public section

open Finset

namespace TauCeti

variable {α : Type*} [DecidableEq α]

variable (α)

/-- The line graph of the complete graph on {lean}`α` is isomorphic to the triangular graph
$`J(|\alpha|, 2)`, sending the edge $`s(a, b)` to the $`2`-subset $`\{a, b\}`. -/
noncomputable def lineGraphTopIsoJohnsonGraph :
    (⊤ : _root_.SimpleGraph α).lineGraph ≃g johnsonGraph α 2 where
  toEquiv := _root_.SimpleGraph.topEdgeSetEquivFinsetCardTwo α
  map_rel_iff' {e f} := by
    have key (g : (⊤ : _root_.SimpleGraph α).edgeSet) :
        ((_root_.SimpleGraph.topEdgeSetEquivFinsetCardTwo α g : {s : Finset α | s.card = 2}) :
          Finset α) = (g : Sym2 α).toFinset :=
      _root_.SimpleGraph.coe_topEdgeSetEquivFinsetCardTwo_apply g
    rw [johnsonGraph_two_adj, _root_.SimpleGraph.lineGraph_adj_iff_exists,
      (_root_.SimpleGraph.topEdgeSetEquivFinsetCardTwo α).injective.ne_iff]
    simp [Finset.Nonempty, key]

@[simp]
theorem coe_lineGraphTopIsoJohnsonGraph_apply (e : (⊤ : _root_.SimpleGraph α).edgeSet) :
    ((lineGraphTopIsoJohnsonGraph α e : {s : Finset α | s.card = 2}) : Finset α) =
      (e : Sym2 α).toFinset :=
  _root_.SimpleGraph.coe_topEdgeSetEquivFinsetCardTwo_apply e

@[simp]
theorem lineGraphTopIsoJohnsonGraph_apply_mk {x y : α} (hxy : x ≠ y) :
    lineGraphTopIsoJohnsonGraph α ⟨s(x, y), hxy⟩ = ⟨{x, y}, card_pair hxy⟩ :=
  _root_.SimpleGraph.topEdgeSetEquivFinsetCardTwo_apply_mk hxy

@[simp]
theorem lineGraphTopIsoJohnsonGraph_symm_apply_pair {x y : α} (hxy : x ≠ y) :
    (lineGraphTopIsoJohnsonGraph α).symm ⟨{x, y}, card_pair hxy⟩ = ⟨s(x, y), hxy⟩ :=
  _root_.SimpleGraph.topEdgeSetEquivFinsetCardTwo_symm_apply_pair hxy

/-- $`J(|\alpha|, 2)` is isomorphic to the line graph of the complete graph on {lean}`α`; for
{forward_lean}`α = Fin n` this is $`J(n, 2) \cong L(K_n)`. -/
theorem nonempty_iso_johnsonGraph_two_lineGraph :
    Nonempty (johnsonGraph α 2 ≃g (⊤ : _root_.SimpleGraph α).lineGraph) :=
  ⟨(lineGraphTopIsoJohnsonGraph α).symm⟩

end TauCeti
