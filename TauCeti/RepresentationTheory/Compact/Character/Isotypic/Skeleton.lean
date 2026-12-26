/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Compact.Character.Isotypic.Basic
public import TauCeti.RepresentationTheory.Compact.PeterWeyl
import TauCeti.RepresentationTheory.AsModule
import TauCeti.RepresentationTheory.Compact.Semisimple
import TauCeti.RepresentationTheory.Continuous.Intertwining
import TauCeti.RepresentationTheory.Irreducible
import TauCeti.RepresentationTheory.Subrepresentation
import scripts.DocRoles

set_option doc.verso true

/-!
# The isotypic projectors of a skeleton span a finite-dimensional representation

Let $`\rho` be a finite-dimensional continuous representation of a compact group $`G` over an
algebraically closed {name}`RCLike` field $`k`, and fix a skeleton $`\mathit{models}` of the unitary
dual of $`G`. The ranges of the isotypic projectors {name}`ContRepresentation.isotypicProjector` of
the members of the skeleton together span the carrier of $`\rho`
({forward}`ContRepresentation.iSup_range_isotypicProjector_eq_top`).

The representation $`\rho` is semisimple, so every vector is a finite sum of vectors of irreducible
subrepresentations $`\tau`. Each $`\tau` is equivalent to a member $`\sigma` of the skeleton
({name}`TauCeti.IsIrrepSkeleton.exists_nonempty_equiv`), and the isotypic projector of $`\sigma`
fixes the vectors of $`\tau`.

This is the finite-dimensional step of
{name (scope := "TauCeti.RepresentationTheory.Compact.LocallyConvex.IsotypicProjector.Basic")}`ContRepresentation.gFiniteSubmodule_le_iSup_locallyConvexIsotypicRange`,
the decomposition of the $`G`-finite vectors of a locally convex representation into their isotypic
parts: there a $`G`-finite vector is the image of a vector of such a $`\rho` along an intertwiner,
along which the isotypic projectors are compatible. A Banach representation uses it through
{name (scope := "TauCeti.RepresentationTheory.Continuous.StronglyContinuous")}`ContRepresentation.continuous_apply_prod`.
-/

public section

open TauCeti
open scoped MonoidAlgebra

namespace ContRepresentation

variable {k G V : Type*} [RCLike k] [IsAlgClosed k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup V] [NormedSpace k V] [NormedSpace ℝ V] [SMulCommClass ℝ k V]
  [FiniteDimensional k V] (ρ : ContRepresentation k G V) (hρ : Continuous ρ)

/-- *The isotypic projectors of a skeleton span a finite-dimensional representation.* For a
finite-dimensional continuous representation {lean}`ρ` over an algebraically closed field and a
skeleton {lean}`models` of the unitary dual, the ranges of the isotypic projectors of the members of
the skeleton together span the whole carrier of {lean}`ρ`. -/
theorem iSup_range_isotypicProjector_eq_top {ι : Type*} {models : ι → IrrepModel k G}
    (h : IsIrrepSkeleton models) :
    ⨆ i, LinearMap.range ((isotypicProjector ρ hρ (models i).rep
      (models i).continuous_rep).toContinuousLinearMap : V →ₗ[k] V) = ⊤ := by
  refine eq_top_iff.2 fun v _ ↦ ?_
  have : IsSemisimpleModule k[G] ρ.toRepresentation.asModule :=
    (Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule _).mp
      (ρ.isSemisimpleRepresentation_of_continuous hρ)
  -- Write `v` as a sum of vectors of simple submodules of `ρ`.
  have hmem : ρ.toRepresentation.asModuleEquiv.symm v ∈
      sSup {m : Submodule k[G] ρ.toRepresentation.asModule | IsSimpleModule k[G] m} := by
    rw [IsSemisimpleModule.sSup_simples_eq_top]
    exact Submodule.mem_top
  rw [sSup_eq_iSup'] at hmem
  have key := Submodule.iSup_induction _
    (motive := fun y ↦ ρ.toRepresentation.asModuleEquiv y ∈ ⨆ i, LinearMap.range
      ((isotypicProjector ρ hρ (models i).rep (models i).continuous_rep).toContinuousLinearMap :
        V →ₗ[k] V)) hmem
    (fun m y hy ↦ ?_) (by rw [map_zero]; exact zero_mem _)
    (fun y z hy hz ↦ by rw [map_add]; exact add_mem hy hz)
  · rwa [LinearEquiv.apply_symm_apply] at key
  -- A vector of a simple submodule `τ` is fixed by the projector of the model equivalent to `τ`.
  set τ := Subrepresentation.ofSubmodule' m.val
  have hτ : IsAtom τ := Subrepresentation.isSimpleModule_asSubmodule_iff.mp m.property
  set ρτ := ρ.subrepresentation τ.toSubmodule fun g _ hv ↦ τ.apply_mem_toSubmodule g hv
  have hρτ : ρτ.toRepresentation = τ.toRepresentation :=
    τ.toRepresentation_subrepresentation_toSubmodule
  have hirr : ρτ.toRepresentation.IsIrreducible := by
    rw [hρτ]
    exact Representation.isIrreducible_toRepresentation_of_isAtom hτ
  obtain ⟨i, ⟨φ⟩⟩ := h.exists_nonempty_equiv ρτ (continuous_subrepresentation hρ) hirr
  obtain ⟨ψ⟩ := ContRepresentation.nonempty_equiv_iff.mp ⟨φ⟩
  rw [hρτ] at ψ
  have e : Nonempty (τ.asSubmodule ≃ₗ[k[G]] (models i).rep.toRepresentation.asModule) :=
    ⟨τ.asModuleEquivAsSubmodule.symm.trans (Representation.asModuleLinearEquivOfEquiv ψ)⟩
  refine Submodule.mem_iSup_of_mem i
    (LinearMap.mem_range.2 ⟨ρ.toRepresentation.asModuleEquiv y, ?_⟩)
  rw [ContinuousLinearMap.coe_coe, ContIntertwiningMap.toContinuousLinearMap_apply]
  exact isotypicProjector_apply_subtype_of_equiv ρ hρ (models i).rep (models i).continuous_rep hτ e
    ⟨_, hy⟩

end ContRepresentation
