/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Complexes that are cones

A simplicial complex is a _cone with apex $`v`_ when $`v` is one of its vertices and adjoining $`v`
to a face gives a face again. This file carries that condition as the predicate
{forward}`PreAbstractSimplicialComplex.IsCone` of $`K` and $`v`, stated for an apex $`v` of the
vertex type of $`K` itself, so that a complex can be recognised as a cone without changing its
vertex type.

The predicate sits upstream of the constructions that satisfy it, so that each construction records
its own recognition lemma in its own file; for example
{name (scope := "TauCeti.AlgebraicTopology.SimplicialComplex.Simplex.Basic")}`PreAbstractSimplicialComplex.isCone_simplex`
for an abstract simplex
({module -checked}`TauCeti.AlgebraicTopology.SimplicialComplex.Simplex.Basic`),
{name (scope := "TauCeti.AlgebraicTopology.SimplicialComplex.LinkStar")}`PreAbstractSimplicialComplex.isCone_closedStar`
for the closed star of a face and
{name (scope := "TauCeti.AlgebraicTopology.SimplicialComplex.LinkStar")}`PreAbstractSimplicialComplex.isCone_deletion`
for the deletion of a face missing the apex
({module -checked}`TauCeti.AlgebraicTopology.SimplicialComplex.LinkStar`), and
{name (scope := "TauCeti.AlgebraicTopology.SimplicialComplex.Cone")}`PreAbstractSimplicialComplex.isCone_cone`
for the cone construction ({module -checked}`TauCeti.AlgebraicTopology.SimplicialComplex.Cone`),
which is what identifies the two accounts of a cone. The predicate feeds the basic collapsing
theorem of piecewise-linear topology, that a finite cone collapses to its apex
({module -checked}`TauCeti.AlgebraicTopology.SimplicialComplex.Collapse.Cone`), and the
contractibility of the realization of a cone
({module -checked}`TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Cone`).

## Main definitions

* {forward}`PreAbstractSimplicialComplex.IsCone`: a complex is a cone with a given apex.
-/

public section

namespace PreAbstractSimplicialComplex

variable {ι : Type*} [DecidableEq ι] {v : ι}

/-- {lean}`K` is a *cone with apex {lean}`v`* when {lean}`v` is a vertex of {lean}`K` and adjoining
{lean}`v` to a face of {lean}`K` again gives a face of {lean}`K`.

This is the internal form of the cone condition: the apex is a vertex of the ambient type of
{lean}`K` itself, so a complex can be recognised as a cone without changing its vertex type. The
{name (scope := "TauCeti.AlgebraicTopology.SimplicialComplex.Cone")}`PreAbstractSimplicialComplex.cone`
construction satisfies it at its apex
({name (scope := "TauCeti.AlgebraicTopology.SimplicialComplex.Cone")}`PreAbstractSimplicialComplex.isCone_cone`).
-/
structure IsCone (K : PreAbstractSimplicialComplex ι) (v : ι) : Prop where
  /-- The apex is a vertex of the complex. -/
  apex_mem : ({v} : Finset ι) ∈ K
  /-- Adjoining the apex to a face gives a face. -/
  insert_mem : ∀ ⦃σ : Finset ι⦄, σ ∈ K → insert v σ ∈ K

/-- A cone with apex {lean}`v` is nonempty. -/
theorem IsCone.ne_bot {K : PreAbstractSimplicialComplex ι} (h : IsCone K v) : K ≠ ⊥ := by
  rintro rfl
  exact h.apex_mem

end PreAbstractSimplicialComplex

