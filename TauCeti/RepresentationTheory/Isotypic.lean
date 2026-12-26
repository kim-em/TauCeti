/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Irreducible
public import Mathlib.RingTheory.SimpleModule.Isotypic
public import TauCeti.RepresentationTheory.Admissible
public import TauCeti.RingTheory.SimpleModule.Isotypic
import TauCeti.RepresentationTheory.AsModule
import TauCeti.RepresentationTheory.Subrepresentation.Semisimple
import scripts.DocRoles

set_option doc.verso true

/-!
# Isotypic components of a representation

For representations $`\rho` on $`V` and $`\sigma` on $`W` of a monoid $`G`, the $`\sigma`-isotypic
component $`V(\sigma)` of $`\rho` is the sum of the images of the $`G`-equivariant maps from
$`\sigma` to $`\rho`. It is stable under $`G`. For irreducible $`\sigma` it is Mathlib's
{name}`isotypicComponent` of the simple $`k[G]`-module {name}`Representation.asModule` of
$`\sigma` in the $`k[G]`-module of $`\rho`, and evaluating $`\operatorname{Hom}_G(\sigma, \rho)` at
a nonzero vector of $`W` embeds it into $`V(\sigma)`. This bounds the multiplicity of $`\sigma` in
$`\rho` by the dimension of $`V(\sigma)`, so a representation with finite-dimensional isotypic
components has finite multiplicities. For a $`(\mathfrak{g}, K)`-module $`M`
({module -checked}`TauCeti.RepresentationTheory.GKModule.Basic`), the isotypic components of the
underlying $`K`-representation $`\rho` of $`M` are $`K`-stable but not $`\mathfrak{g}`-stable in
general, since $`\mathfrak{g}` moves $`K`-types.

## Main definitions

* {forward}`Representation.isotypicComponent` of $`\rho` and $`\sigma`: the $`\sigma`-isotypic
  component of $`\rho`.
* {forward}`Representation.isotypicComponentSubrep` of $`\rho` and $`\sigma`: the isotypic
  component as a subrepresentation.
* {forward}`Representation.evalIntertwiningMap` of $`\rho`, $`\sigma` and $`w`: evaluation of
  $`\operatorname{Hom}_G(\sigma, \rho)` at $`w`, with values in the isotypic component.

## Main statements

* {forward}`Representation.mem_isotypicComponent_iff`: for irreducible $`\sigma`, the isotypic
  component is Mathlib's {name}`isotypicComponent` of the simple $`k[G]`-module
  {name}`Representation.asModule` of $`\sigma`.
* {forward}`Representation.evalIntertwiningMap_injective`: for irreducible $`\sigma` and $`w \ne 0`,
  evaluation at $`w` embeds $`\operatorname{Hom}_G(\sigma, \rho)` into the isotypic component
  $`V(\sigma)`.
* {forward}`Representation.multiplicity_le_rank_isotypicComponent`: for irreducible $`\sigma`, the
  multiplicity of $`\sigma` is at most the dimension of the isotypic component.
* {forward}`Representation.hasFiniteMultiplicities_of_finiteDimensional_isotypicComponent`: a
  representation whose isotypic components are finite-dimensional has finite multiplicities.
* {forward}`Representation.iSupIndep_isotypicComponent`: the isotypic components of pairwise
  inequivalent irreducible representations are independent.
* {forward}`Representation.iSup_isotypicComponent_eq_top`: a semisimple representation is the sum of
  the isotypic components of a family containing every irreducible subrepresentation up to
  equivalence.

## References

* N. R. Wallach, _Real Reductive Groups I_, Academic Press (1988), §3.3.
-/

public section

namespace Representation

variable {k G V W : Type*} [Monoid G]

section CommSemiring

variable [CommSemiring k] [AddCommMonoid V] [Module k V] [AddCommMonoid W] [Module k W]
  (ρ : Representation k G V) (σ : Representation k G W)

/-- The *{lean}`σ`-isotypic component* $`V(\sigma)` of a representation {lean}`ρ`: the sum of the
images of the {lean}`G`-equivariant linear maps from {lean}`σ` to {lean}`ρ`. For irreducible
{lean}`σ` it is the sum of the subrepresentations isomorphic to {lean}`σ`
({forward}`Representation.mem_isotypicComponent_iff`). It is stable under {lean}`G`
({forward}`Representation.isotypicComponentSubrep`). -/
def isotypicComponent : Submodule k V :=
  ⨆ f : IntertwiningMap σ ρ, LinearMap.range f.toLinearMap

/-- The isotypic component is the supremum of the ranges of the {lean}`G`-equivariant maps from
{lean}`σ`. -/
theorem isotypicComponent_def :
    ρ.isotypicComponent σ = ⨆ f : IntertwiningMap σ ρ, LinearMap.range f.toLinearMap :=
  (rfl)

/-- The isotypic component is the least submodule containing the ranges of all {lean}`G`-equivariant
maps from {lean}`σ`. -/
theorem isotypicComponent_le_iff {P : Submodule k V} :
    ρ.isotypicComponent σ ≤ P ↔ ∀ f : IntertwiningMap σ ρ, LinearMap.range f.toLinearMap ≤ P := by
  rw [isotypicComponent_def, iSup_le_iff]

variable {ρ σ}

theorem range_le_isotypicComponent (f : IntertwiningMap σ ρ) :
    LinearMap.range f.toLinearMap ≤ ρ.isotypicComponent σ :=
  (ρ.isotypicComponent_le_iff σ).1 le_rfl f

theorem apply_mem_isotypicComponent (f : IntertwiningMap σ ρ) (w : W) :
    f w ∈ ρ.isotypicComponent σ :=
  range_le_isotypicComponent f ⟨w, rfl⟩

/-- The isotypic component is stable under {lean}`G`. -/
theorem apply_mem_isotypicComponent_of_mem (g : G) {v : V} (hv : v ∈ ρ.isotypicComponent σ) :
    ρ g v ∈ ρ.isotypicComponent σ := by
  refine Submodule.iSup_induction _ (motive := fun v ↦ ρ g v ∈ ρ.isotypicComponent σ) hv ?_ ?_ ?_
  · rintro f _ ⟨w, rfl⟩
    rw [IntertwiningMap.toLinearMap_apply, ← f.isIntertwining]
    exact apply_mem_isotypicComponent f _
  · simp
  · intro v v' hv hv'
    simpa using add_mem hv hv'

variable (ρ σ)

/-- The isotypic component as a subrepresentation. -/
def isotypicComponentSubrep : Subrepresentation ρ where
  toSubmodule := ρ.isotypicComponent σ
  apply_mem_toSubmodule g _ hv := apply_mem_isotypicComponent_of_mem g hv

@[simp]
theorem mem_isotypicComponentSubrep {v : V} :
    v ∈ ρ.isotypicComponentSubrep σ ↔ v ∈ ρ.isotypicComponent σ :=
  Iff.rfl

/-- Evaluation of {lean}`G`-equivariant maps $`\sigma \to \rho` at a vector {lean}`w`, which lands
in the isotypic component $`V(\sigma)`. -/
def evalIntertwiningMap (w : W) : IntertwiningMap σ ρ →ₗ[k] ρ.isotypicComponent σ where
  toFun f := ⟨f w, apply_mem_isotypicComponent f w⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem evalIntertwiningMap_apply_coe (w : W) (f : IntertwiningMap σ ρ) :
    (ρ.evalIntertwiningMap σ w f : V) = f w :=
  (rfl)

end CommSemiring

section Field

variable [Field k] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  {ρ : Representation k G V} {σ : Representation k G W}

open scoped MonoidAlgebra in
/-- For irreducible {lean}`σ`, the isotypic component is Mathlib's {name}`isotypicComponent` of the
simple $`k[G]`-module {lean}`σ.asModule` in {lean}`ρ.asModule`, read on {lean}`V` through
{name}`Representation.asModuleEquiv`. -/
theorem mem_isotypicComponent_iff [σ.IsIrreducible] {v : V} :
    v ∈ ρ.isotypicComponent σ ↔
      ρ.asModuleEquiv.symm v ∈ _root_.isotypicComponent k[G] ρ.asModule σ.asModule := by
  constructor
  · intro hv
    refine Submodule.iSup_induction _
      (motive := fun v ↦ ρ.asModuleEquiv.symm v ∈ _root_.isotypicComponent k[G] _ _) hv ?_ ?_ ?_
    · rintro f _ ⟨w, rfl⟩
      exact (IntertwiningMap.equivLinearMapAsModule σ ρ f).apply_mem_isotypicComponent
        (σ.asModuleEquiv.symm w)
    · rw [map_zero]
      exact zero_mem _
    · intro v v' hv hv'
      rw [map_add]
      exact add_mem hv hv'
  · intro hv
    rw [_root_.isotypicComponent, sSup_eq_iSup'] at hv
    rw [← ρ.asModuleEquiv.apply_symm_apply v]
    refine Submodule.iSup_induction _
      (motive := fun x ↦ ρ.asModuleEquiv x ∈ ρ.isotypicComponent σ) hv ?_ ?_ ?_
    · rintro ⟨m, ⟨e⟩⟩ x hx
      let f := (IntertwiningMap.equivLinearMapAsModule σ ρ).symm (m.subtype ∘ₗ e.symm.toLinearMap)
      have : ρ.asModuleEquiv x = f (σ.asModuleEquiv (e ⟨x, hx⟩)) := by
        -- Mathlib has no apply lemmas for `IntertwiningMap.equivLinearMapAsModule`, whose maps
        -- have the same underlying functions on the type synonyms `asModule`, nor for
        -- `Representation.asModuleEquiv`, which is the identity; so `f` is unfolded by `change`.
        change _ = ρ.asModuleEquiv (m.subtype (e.symm (e ⟨x, hx⟩)))
        rw [LinearEquiv.symm_apply_apply]
        rfl
      rw [this]
      exact apply_mem_isotypicComponent f _
    · rw [map_zero]
      exact zero_mem _
    · intro x y hx hy
      rw [map_add]
      exact add_mem hx hy

/-- For irreducible {lean}`σ`, evaluation at a nonzero vector is injective on
$`\operatorname{Hom}_G(\sigma, \rho)`: a nonzero equivariant map from an irreducible representation
is injective. -/
theorem evalIntertwiningMap_injective [σ.IsIrreducible] {w : W} (hw : w ≠ 0) :
    Function.Injective (ρ.evalIntertwiningMap σ w) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro f hf
  rcases IsIrreducible.injective_or_eq_zero f with hinj | h0
  · exact absurd (hinj (by simpa using congrArg Subtype.val hf)) hw
  · exact h0

/-- For irreducible {lean}`σ`, a finite-dimensional isotypic component $`V(\sigma)` makes
$`\operatorname{Hom}_G(\sigma, \rho)` finite-dimensional. -/
theorem finiteDimensional_intertwiningMap_of_finiteDimensional_isotypicComponent
    [σ.IsIrreducible] [FiniteDimensional k (ρ.isotypicComponent σ)] :
    FiniteDimensional k (IntertwiningMap σ ρ) := by
  have := Representation.IsIrreducible.nontrivial (ρ := σ) inferInstance
  obtain ⟨w, hw⟩ := exists_ne (0 : W)
  exact Module.Finite.of_injective _ (evalIntertwiningMap_injective (ρ := ρ) hw)

/-- For irreducible {lean}`σ`, the multiplicity of {lean}`σ` in {lean}`ρ` is at most the dimension
of the isotypic component. -/
theorem multiplicity_le_rank_isotypicComponent [σ.IsIrreducible] :
    ρ.multiplicity σ ≤ (Module.rank k (ρ.isotypicComponent σ)).toENat := by
  have := Representation.IsIrreducible.nontrivial (ρ := σ) inferInstance
  obtain ⟨w, hw⟩ := exists_ne (0 : W)
  have h := OrderHomClass.mono Cardinal.toENat
    (LinearMap.lift_rank_le_of_injective _ (evalIntertwiningMap_injective (ρ := ρ) (σ := σ) hw))
  rwa [Cardinal.toENat_lift, Cardinal.toENat_lift, ← multiplicity_def] at h

/-- A representation whose isotypic components are finite-dimensional has finite
multiplicities. -/
theorem hasFiniteMultiplicities_of_finiteDimensional_isotypicComponent
    (h : ∀ U : Subrepresentation ρ, U.toRepresentation.IsIrreducible →
      FiniteDimensional k (ρ.isotypicComponent U.toRepresentation)) :
    ρ.HasFiniteMultiplicities :=
  ρ.hasFiniteMultiplicities_iff.2 fun U hU ↦
    have := h U hU
    finiteDimensional_intertwiningMap_of_finiteDimensional_isotypicComponent
      (σ := U.toRepresentation)

section Family

variable {ι : Type*} {W : ι → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)]
  {σ : ∀ i, Representation k G (W i)}

open scoped MonoidAlgebra in
/-- *The isotypic components of pairwise inequivalent irreducible representations are
independent.* This is {name}`TauCeti.iSupIndep_isotypicComponent` for the modules over the group
algebra. -/
theorem iSupIndep_isotypicComponent [∀ i, (σ i).IsIrreducible]
    (hσ : ∀ i j, Nonempty ((σ i).Equiv (σ j)) → i = j) :
    iSupIndep fun i ↦ ρ.isotypicComponent (σ i) := by
  have h := TauCeti.iSupIndep_isotypicComponent k[G] ρ.asModule (fun i ↦ (σ i).asModule)
    fun i j hij ↦ hσ i j (TauCeti.Representation.nonempty_equiv_iff.2 hij)
  have hres : iSupIndep fun i ↦
      (_root_.isotypicComponent k[G] ρ.asModule (σ i).asModule).restrictScalars k := fun i ↦ by
    simpa only [← Submodule.restrictScalars_iSup, Submodule.disjoint_restrictScalars_iff]
      using h i
  convert hres.map_orderIso (Submodule.orderIsoMapComap ρ.asModuleEquiv) with i
  ext v
  simp only [Function.comp_apply, Submodule.orderIsoMapComap_apply, mem_isotypicComponent_iff,
    Submodule.mem_map_equiv]
  exact (Submodule.restrictScalars_mem k _ _).symm

/-- *A semisimple representation is the sum of the isotypic components* of a family of
representations to one of which each irreducible subrepresentation is equivalent. -/
theorem iSup_isotypicComponent_eq_top [ρ.IsSemisimpleRepresentation]
    (hσ : ∀ U : Subrepresentation ρ, U.toRepresentation.IsIrreducible →
      ∃ i, Nonempty (U.toRepresentation.Equiv (σ i))) :
    ⨆ i, ρ.isotypicComponent (σ i) = ⊤ := by
  rw [eq_top_iff, ← (isSemisimpleRepresentation_iff_iSup_atoms_eq_top (ρ := ρ)).1 ‹_›]
  refine iSup_le fun U ↦ ?_
  obtain ⟨i, ⟨e⟩⟩ := hσ U (isIrreducible_toRepresentation_of_isAtom U.property)
  refine le_iSup_of_le i fun v hv ↦ ?_
  have hf := apply_mem_isotypicComponent ((U.val.subtype).comp e.symm.toIntertwiningMap)
    (e ⟨v, hv⟩)
  simpa using hf

end Family

end Field

end Representation
