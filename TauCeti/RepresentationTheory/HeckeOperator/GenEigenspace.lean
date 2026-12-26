/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.RingTheory.Noetherian.Defs
public import TauCeti.RepresentationTheory.HeckeOperator.Basic
public import TauCeti.RepresentationTheory.Subrepresentation
public import TauCeti.RepresentationTheory.Subrepresentation.NonzeroTrace
import scripts.DocRoles

set_option doc.verso true

/-!
# Generalized eigenspaces and nonzero-trace transfer for Hecke operators

For a representation $`\rho` of a group $`G` on an $`R`-module $`V` and a subgroup $`K`, we define
the joint maximal generalized Hecke eigenspace {forward}`Representation.heckeMaxGenEigenspace` and
nonzero joint Hecke eigenvectors {forward}`Representation.HasHeckeEigenvector`, and apply
{name}`Representation.HasNonzeroTraceAround` to combined families of Hecke and $`\rho`-commuting
operators.

## Main definitions & results

* {forward}`Representation.heckeMaxGenEigenspace`,
  {forward}`Representation.heckeMaxGenEigenspace_def`,
  {forward}`Representation.mem_heckeMaxGenEigenspace`,
  {forward}`Representation.HasHeckeEigenvector`,
  {forward}`Representation.HasHeckeEigenvector.mem_heckeMaxGenEigenspace`: joint maximal generalized
  Hecke eigenspaces and nonzero joint Hecke eigenvectors.
* {forward}`Representation.HasNonzeroTraceAround.trace_restrict_inf_iInf_maxGenEigenspace_sum_ne_zero`:
  deduces nonzero trace of $`T` on the combined joint maximal generalized eigenspace of Hecke and
  $`\rho`-commuting operators inside the weight space of weight $`1` of $`\rho` restricted to $`K`,
  intersected with $`V_0`.

## Provenance

Adapted and generalized from New.heckeGenEigenspace, New.mem\_heckeGenEigenspace,
New.IsHeckeEigenvector, and New.trace\_restrict\_heckeFamily\_ne\_zero\_of\_hasNonzeroTraceAround in
[src/Lib/GaloisRep/BaseChange/PrimeDegreeTransfer.lean](https://github.com/lsernau/grh-lean/blob/647eeedb4f0aad9f7b0068b7d46818b5e505f4fe/src/Lib/GaloisRep/BaseChange/PrimeDegreeTransfer.lean)
of grh-lean (https://github.com/lsernau/grh-lean at commit
647eeedb4f0aad9f7b0068b7d46818b5e505f4fe, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open Module

namespace Representation

/-- A nonzero {lean}`K`-invariant joint eigenvector of the Hecke operators of {lean}`F` with
eigenvalues {lean}`θ`. -/
structure HasHeckeEigenvector {R G V : Type*} [CommSemiring R] [Group G] [AddCommMonoid V]
    [Module R V] (ρ : Representation R G V) (K : Subgroup G) {ι : Type*} (F : ι → G → R)
    (θ : ι → R) (v : V) : Prop where
  /-- {lean}`v` is nonzero. -/
  ne_zero : v ≠ 0
  /-- {lean}`v` is fixed by {lean}`K`. -/
  mem_weightSpace : v ∈ weightSpace (ρ.comp K.subtype) 1
  /-- The Hecke operator of {lean}`F i` scales {lean}`v` by {lean}`θ i`. -/
  heckeOperator_apply (i : ι) : ρ.heckeOperator K (F i) v = θ i • v

variable {R G V : Type*} [CommRing R] [Group G] [AddCommGroup V] [Module R V]

/-- The joint maximal generalized eigenspace of Hecke operators {lean}`F` with eigenvalues {lean}`θ`
inside the {lean}`K`-invariants of {lean}`ρ`. -/
noncomputable def heckeMaxGenEigenspace (ρ : Representation R G V) (K : Subgroup G)
    {ι : Type*} (F : ι → G → R) (θ : ι → R) : Submodule R V :=
  weightSpace (ρ.comp K.subtype) 1 ⊓ ⨅ i, (ρ.heckeOperator K (F i)).maxGenEigenspace (θ i)

/-- Defining intersection of {name}`Representation.heckeMaxGenEigenspace`. -/
theorem heckeMaxGenEigenspace_def (ρ : Representation R G V) (K : Subgroup G)
    {ι : Type*} (F : ι → G → R) (θ : ι → R) :
    ρ.heckeMaxGenEigenspace K F θ =
      weightSpace (ρ.comp K.subtype) 1 ⊓ ⨅ i, (ρ.heckeOperator K (F i)).maxGenEigenspace (θ i) :=
  (rfl)

/-- Membership in {name}`Representation.heckeMaxGenEigenspace`. -/
@[simp] theorem mem_heckeMaxGenEigenspace {ρ : Representation R G V} {K : Subgroup G}
    {ι : Type*} {F : ι → G → R} {θ : ι → R} {v : V} :
    v ∈ ρ.heckeMaxGenEigenspace K F θ ↔ v ∈ weightSpace (ρ.comp K.subtype) 1 ∧
      ∀ i, v ∈ (ρ.heckeOperator K (F i)).maxGenEigenspace (θ i) := by
  simp only [heckeMaxGenEigenspace_def, Submodule.mem_inf, Submodule.mem_iInf]

/-- Every joint Hecke eigenvector lies in the corresponding joint maximal generalized Hecke
eigenspace. -/
theorem HasHeckeEigenvector.mem_heckeMaxGenEigenspace {ρ : Representation R G V} {K : Subgroup G}
    {ι : Type*} {F : ι → G → R} {θ : ι → R} {v : V} (hv : ρ.HasHeckeEigenvector K F θ v) :
    v ∈ ρ.heckeMaxGenEigenspace K F θ :=
  Representation.mem_heckeMaxGenEigenspace.mpr
    ⟨hv.mem_weightSpace, fun i ↦ Module.End.eigenspace_le_maxGenEigenspace
      (Module.End.mem_eigenspace_iff.mpr (hv.heckeOperator_apply i))⟩

/-- If {lean}`T` has nonzero trace around {lean}`f` on {lean}`ρ.heckeMaxGenEigenspace K F θ`,
$`V_0 \ni f` is a subrepresentation with {lean}`ρ.heckeMaxGenEigenspace K F θ ⊓ V₀.toSubmodule`
Noetherian, and {lean}`S` is a family of {lean}`ρ`-commuting endomorphisms with
{lean}`∀ y, f ∈ (S y).maxGenEigenspace (ev y)`, then {lean}`T` has nonzero trace on
{lean}`weightSpace (ρ.comp K.subtype) 1 ⊓ V₀.toSubmodule` intersected with the maximal generalized
eigenspaces indexed by {lean}`ι ⊕ κ` (the combined joint maximal generalized eigenspace of the
Hecke operators of {lean}`F` and the operators {lean}`S`), whenever this submodule is
{lean}`T`-invariant. -/
theorem HasNonzeroTraceAround.trace_restrict_inf_iInf_maxGenEigenspace_sum_ne_zero
    {ρ : Representation R G V} {K : Subgroup G} {ι κ : Type*} {F : ι → G → R} {θ : ι → R}
    {T : Module.End R V} {f : V}
    (h_trace : ρ.HasNonzeroTraceAround T (ρ.heckeMaxGenEigenspace K F θ) f)
    {V₀ : Subrepresentation ρ} (hf₀ : f ∈ V₀)
    [IsNoetherian R ↥(ρ.heckeMaxGenEigenspace K F θ ⊓ V₀.toSubmodule)]
    {S : κ → Module.End R V} (hS : ∀ y g, Commute (S y) (ρ g)) {ev : κ → R}
    (hf : ∀ y, f ∈ (S y).maxGenEigenspace (ev y))
    (h_maps : ∀ x ∈ weightSpace (ρ.comp K.subtype) 1 ⊓ V₀.toSubmodule ⊓ ⨅ i : ι ⊕ κ,
        (Sum.elim (fun a ↦ ρ.heckeOperator K (F a)) S i).maxGenEigenspace (Sum.elim θ ev i),
      T x ∈ weightSpace (ρ.comp K.subtype) 1 ⊓ V₀.toSubmodule ⊓ ⨅ i : ι ⊕ κ,
        (Sum.elim (fun a ↦ ρ.heckeOperator K (F a)) S i).maxGenEigenspace (Sum.elim θ ev i)) :
    LinearMap.trace R ↥(weightSpace (ρ.comp K.subtype) 1 ⊓ V₀.toSubmodule ⊓ ⨅ i : ι ⊕ κ,
        (Sum.elim (fun a ↦ ρ.heckeOperator K (F a)) S i).maxGenEigenspace (Sum.elim θ ev i))
      (T.restrict h_maps) ≠ 0 := by
  have h_space : weightSpace (ρ.comp K.subtype) 1 ⊓ V₀.toSubmodule ⊓ ⨅ i : ι ⊕ κ,
      (Sum.elim (fun a ↦ ρ.heckeOperator K (F a)) S i).maxGenEigenspace (Sum.elim θ ev i) =
      ρ.heckeMaxGenEigenspace K F θ ⊓ V₀.toSubmodule ⊓ ⨅ y : κ, (S y).genEigenspace (ev y) ⊤ := by
    rw [iInf_sum]
    simp only [Sum.elim_inl, Sum.elim_inr, heckeMaxGenEigenspace_def, Module.End.maxGenEigenspace]
    ac_rfl
  revert h_maps
  rw [h_space]
  exact h_trace.trace_restrict_inf_iInf_genEigenspace_ne_zero hf₀ hS hf

end Representation
