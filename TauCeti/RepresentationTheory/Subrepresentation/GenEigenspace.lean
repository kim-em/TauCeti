/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import TauCeti.RepresentationTheory.Subrepresentation
import scripts.DocRoles

set_option doc.verso true

/-!
# Generalized eigenspaces as subrepresentations

For a representation $`\rho` of a monoid $`G` on an $`R`-module $`V`, an endomorphism $`S` commuting
with every $`\rho g` preserves each generalized eigenspace
$`\operatorname{genEigenspace}(S, \mu, k)`, yielding a subrepresentation
{forward}`Representation.genEigenspaceSubrepresentation`.

## Main definitions & results

* {forward}`Representation.genEigenspaceSubrepresentation`: the generalized eigenspace of a
  $`\rho`-commuting endomorphism as a subrepresentation of $`\rho`.
* {forward}`Representation.toSubmodule_genEigenspaceSubrepresentation`,
  {forward}`Representation.mem_genEigenspaceSubrepresentation`: underlying submodule and membership
  characterization.
* {forward}`Representation.iInfGenEigenspaceSubrepresentation`,
  {forward}`Representation.toSubmodule_iInfGenEigenspaceSubrepresentation`,
  {forward}`Representation.mem_iInfGenEigenspaceSubrepresentation`: indexed intersection of
  generalized eigenspaces of a family of $`\rho`-commuting endomorphisms as a subrepresentation.
-/

public section

open Module

namespace Representation

variable {R G V : Type*} [CommRing R] [Monoid G] [AddCommGroup V] [Module R V]

/-- The generalized eigenspace of an endomorphism commuting with {lean}`ρ`, as a subrepresentation.
-/
def genEigenspaceSubrepresentation (ρ : Representation R G V) {S : Module.End R V}
    (hS : ∀ g, Commute S (ρ g)) (μ : R) (k : ℕ∞) : Subrepresentation ρ where
  toSubmodule := S.genEigenspace μ k
  apply_mem_toSubmodule g _ hv := Module.End.mapsTo_genEigenspace_of_comm (hS g) μ k hv

/-- The underlying submodule of {name}`Representation.genEigenspaceSubrepresentation` is
{lean}`S.genEigenspace μ k`. -/
@[simp] theorem toSubmodule_genEigenspaceSubrepresentation (ρ : Representation R G V)
    {S : Module.End R V} (hS : ∀ g, Commute S (ρ g)) (μ : R) (k : ℕ∞) :
    (ρ.genEigenspaceSubrepresentation hS μ k).toSubmodule = S.genEigenspace μ k := (rfl)

/-- Membership in {name}`Representation.genEigenspaceSubrepresentation` is membership in
{lean}`S.genEigenspace μ k`. -/
@[simp] theorem mem_genEigenspaceSubrepresentation {ρ : Representation R G V} {S : Module.End R V}
    {hS : ∀ g, Commute S (ρ g)} {μ : R} {k : ℕ∞} {v : V} :
    v ∈ ρ.genEigenspaceSubrepresentation hS μ k ↔ v ∈ S.genEigenspace μ k := by
  rw [← Subrepresentation.mem_toSubmodule, toSubmodule_genEigenspaceSubrepresentation]

/-- The intersection of generalized eigenspaces of a family of {lean}`ρ`-commuting endomorphisms, as
a subrepresentation. -/
def iInfGenEigenspaceSubrepresentation (ρ : Representation R G V) {ι : Type*}
    {S : ι → Module.End R V} (hS : ∀ i g, Commute (S i) (ρ g)) (ev : ι → R) (k : ι → ℕ∞) :
    Subrepresentation ρ where
  toSubmodule := ⨅ i, (ρ.genEigenspaceSubrepresentation (hS i) (ev i) (k i)).toSubmodule
  apply_mem_toSubmodule g _ hv := (Submodule.mem_iInf _).mpr fun i ↦
    (ρ.genEigenspaceSubrepresentation (hS i) (ev i) (k i)).apply_mem_toSubmodule g
      ((Submodule.mem_iInf _).mp hv i)

/-- The underlying submodule of {name}`Representation.iInfGenEigenspaceSubrepresentation` is
{lean}`⨅ i, (S i).genEigenspace (ev i) (k i)`. -/
@[simp] theorem toSubmodule_iInfGenEigenspaceSubrepresentation (ρ : Representation R G V)
    {ι : Type*} {S : ι → Module.End R V} (hS : ∀ i g, Commute (S i) (ρ g)) (ev : ι → R)
    (k : ι → ℕ∞) :
    (ρ.iInfGenEigenspaceSubrepresentation hS ev k).toSubmodule =
      ⨅ i, (S i).genEigenspace (ev i) (k i) := (rfl)

/-- Membership in {name}`Representation.iInfGenEigenspaceSubrepresentation` is membership in every
{lean}`fun i => (S i).genEigenspace (ev i) (k i)`. -/
@[simp] theorem mem_iInfGenEigenspaceSubrepresentation {ρ : Representation R G V} {ι : Type*}
    {S : ι → Module.End R V} {hS : ∀ i g, Commute (S i) (ρ g)} {ev : ι → R} {k : ι → ℕ∞}
    {v : V} :
    v ∈ ρ.iInfGenEigenspaceSubrepresentation hS ev k ↔
      ∀ i, v ∈ (S i).genEigenspace (ev i) (k i) := by
  rw [← Subrepresentation.mem_toSubmodule, toSubmodule_iInfGenEigenspaceSubrepresentation,
    Submodule.mem_iInf]

end Representation
