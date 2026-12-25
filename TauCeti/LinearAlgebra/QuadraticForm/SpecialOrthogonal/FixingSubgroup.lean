/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.FixingSubgroup
public import TauCeti.LinearAlgebra.QuadraticForm.Prod
import scripts.DocRoles

set_option doc.verso true

/-!
# Special orthogonal groups of subspaces as pointwise fixers

Let $`Q` be a quadratic form on $`M` and let $`M = U \oplus C` be a decomposition into finite free
submodules that are orthogonal for the polar form. Extending a special orthogonal transformation of
$`Q|_U` by the identity of $`C` gives a special orthogonal transformation of $`Q`, and this
embeds $`\operatorname{SO}` of the restriction of $`Q` to $`U` into $`\operatorname{SO}(Q)`.

When $`U` is moreover the whole polar orthogonal complement of $`C`, the image is exactly the
subgroup of $`\operatorname{SO}(Q)` fixing $`C` pointwise: such a transformation preserves the
orthogonal complement of $`C`, so it is the extension of its restriction to $`U`, and its
determinant is the determinant of that restriction. This is how the special orthogonal group of a
subspace sits inside the ambient special orthogonal group, as for the Bessel subgroup of an
isotropic flag and an anisotropic vector.

## Main definitions

* {forward}`QuadraticMap.specialOrthogonalGroupExtendOfIsCompl`: extension by the identity of $`C`,
  as a group homomorphism from $`\operatorname{SO}(Q|_U)` to $`\operatorname{SO}(Q)`.
* {forward}`QuadraticMap.specialOrthogonalGroupEquivFixingSubgroup`: the isomorphism of
  $`\operatorname{SO}(Q|_U)` with the pointwise fixer of $`C` in $`\operatorname{SO}(Q)`.

## Main results

* {forward}`QuadraticMap.specialOrthogonalGroupExtendOfIsCompl_apply_add`: the extension acts as the
  given transformation on $`U` and as the identity on $`C`.
* {forward}`QuadraticMap.specialOrthogonalGroupExtendOfIsCompl_injective`: the extension is
  injective.
* {forward}`QuadraticMap.mem_range_specialOrthogonalGroupExtendOfIsCompl_iff`: its image consists of
  the transformations fixing $`C` pointwise and mapping $`U` into itself.
* {forward}`QuadraticMap.range_specialOrthogonalGroupExtendOfIsCompl`: its image is the pointwise
  fixer of $`C` when the polar orthogonal complement of $`C` lies in $`U`.
-/

public section

open QuadraticMap

namespace QuadraticMap

open TauCeti.QuadraticMap

noncomputable section

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {Q : QuadraticForm R M}
  {U C : Submodule R M} [Module.Free R U] [Module.Finite R U] [Module.Free R C] [Module.Finite R C]

/-- Extend a special orthogonal transformation of {lean}`Q.restrict U` by the identity of a
complement {lean}`C` of {lean}`U` that is orthogonal to {lean}`U` for the polar form. It is
injective ({forward}`specialOrthogonalGroupExtendOfIsCompl_injective`), and its image is the
pointwise fixer of {lean}`C` when {lean}`U` is the polar orthogonal complement of {lean}`C`
({forward}`range_specialOrthogonalGroupExtendOfIsCompl`). -/
def specialOrthogonalGroupExtendOfIsCompl (h : IsCompl U C)
    (horth : ∀ u ∈ U, ∀ c ∈ C, polar Q u c = 0) :
    specialOrthogonalGroup (Q.restrict U) →* specialOrthogonalGroup Q :=
  (IsometryEquiv.prodRestrictOfIsCompl Q h horth).specialOrthogonalGroupCongr.toMonoidHom.comp
    ((specialOrthogonalGroupProd (Q.restrict U) (Q.restrict C)).comp
      (MonoidHom.inl (specialOrthogonalGroup (Q.restrict U))
        (specialOrthogonalGroup (Q.restrict C))))

/-- The extension of {lean}`g` acts as {lean}`g` on {lean}`U` and as the identity on {lean}`C`. -/
theorem specialOrthogonalGroupExtendOfIsCompl_apply_add (h : IsCompl U C)
    (horth : ∀ u ∈ U, ∀ c ∈ C, polar Q u c = 0) (g : specialOrthogonalGroup (Q.restrict U))
    (u : U) (c : C) :
    (specialOrthogonalGroupExtendOfIsCompl h horth g : M ≃ₗ[R] M) (u + c) =
      ((g : U ≃ₗ[R] U) u : M) + c := by
  have hsymm : (IsometryEquiv.prodRestrictOfIsCompl Q h horth).symm ((u : M) + c) = (u, c) := by
    rw [IsometryEquiv.prodRestrictOfIsCompl_symm_apply, LinearEquiv.symm_apply_eq,
      Submodule.coe_prodEquivOfIsCompl']
  simp [specialOrthogonalGroupExtendOfIsCompl, hsymm]

/-- The extension of {lean}`g` acts as {lean}`g` on {lean}`U`. -/
@[simp]
theorem specialOrthogonalGroupExtendOfIsCompl_apply_coe (h : IsCompl U C)
    (horth : ∀ u ∈ U, ∀ c ∈ C, polar Q u c = 0) (g : specialOrthogonalGroup (Q.restrict U))
    (u : U) :
    (specialOrthogonalGroupExtendOfIsCompl h horth g : M ≃ₗ[R] M) u = ((g : U ≃ₗ[R] U) u : M) := by
  simpa using specialOrthogonalGroupExtendOfIsCompl_apply_add h horth g u 0

/-- The extension of {lean}`g` fixes {lean}`C` pointwise. -/
theorem specialOrthogonalGroupExtendOfIsCompl_apply_of_mem (h : IsCompl U C)
    (horth : ∀ u ∈ U, ∀ c ∈ C, polar Q u c = 0) (g : specialOrthogonalGroup (Q.restrict U))
    {c : M} (hc : c ∈ C) :
    (specialOrthogonalGroupExtendOfIsCompl h horth g : M ≃ₗ[R] M) c = c := by
  simpa using specialOrthogonalGroupExtendOfIsCompl_apply_add h horth g 0 ⟨c, hc⟩

/-- Extension by the identity of {lean}`C` is injective. -/
theorem specialOrthogonalGroupExtendOfIsCompl_injective (h : IsCompl U C)
    (horth : ∀ u ∈ U, ∀ c ∈ C, polar Q u c = 0) :
    Function.Injective (specialOrthogonalGroupExtendOfIsCompl (Q := Q) h horth) := by
  intro g g' hgg'
  ext u
  simpa using congrArg (fun k : specialOrthogonalGroup Q ↦ (k : M ≃ₗ[R] M) u) hgg'

/-- *The image of extension by the identity.* A special orthogonal transformation of {lean}`Q` is
the extension of a special orthogonal transformation of {lean}`Q.restrict U` exactly when it fixes
{lean}`C` pointwise and maps {lean}`U` into itself. -/
theorem mem_range_specialOrthogonalGroupExtendOfIsCompl_iff (h : IsCompl U C)
    (horth : ∀ u ∈ U, ∀ c ∈ C, polar Q u c = 0) {g : specialOrthogonalGroup Q} :
    g ∈ (specialOrthogonalGroupExtendOfIsCompl h horth).range ↔
      (∀ c ∈ C, (g : M ≃ₗ[R] M) c = c) ∧ ∀ u ∈ U, (g : M ≃ₗ[R] M) u ∈ U := by
  refine ⟨?_, fun ⟨hgC, hgU⟩ ↦ ?_⟩
  · rintro ⟨f, rfl⟩
    exact ⟨fun c hc ↦ specialOrthogonalGroupExtendOfIsCompl_apply_of_mem h horth f hc,
      fun u hu ↦ (congrArg (· ∈ U) (specialOrthogonalGroupExtendOfIsCompl_apply_coe h horth f
        ⟨u, hu⟩)).mpr (Submodule.coe_mem _)⟩
  -- Transport `g` to the orthogonal sum `Q.restrict U ⊕ Q.restrict C`, where it preserves both
  -- summands and so is an orthogonal sum `f.1 ⊕ f.2`.
  let e := IsometryEquiv.prodRestrictOfIsCompl Q h horth
  let g' := specialOrthogonalToOrthogonal _ (e.specialOrthogonalGroupCongr.symm g)
  have hg' (x : U × C) :
      (g' : (U × C) ≃ₗ[R] U × C) x = e.symm ((g : M ≃ₗ[R] M) (x.1 + x.2)) := by
    simp [g', e]
  obtain ⟨f, hf⟩ := (mem_range_orthogonalGroupProd_iff _ _ (g := g')).mpr
    ⟨fun u ↦ by
      rw [hg', IsometryEquiv.prodRestrictOfIsCompl_symm_apply,
        Submodule.prodEquivOfIsCompl_symm_apply_snd_eq_zero]
      simpa using hgU u u.property,
    fun c ↦ by
      rw [hg', IsometryEquiv.prodRestrictOfIsCompl_symm_apply,
        Submodule.prodEquivOfIsCompl_symm_apply_fst_eq_zero]
      simp [hgC c c.property]⟩
  -- The second summand `f.2` is the identity, since `g` fixes `C`.
  have hf₂ : f.2 = 1 := by
    ext c
    have := congrArg Prod.snd (congrArg (fun k : orthogonalGroup _ ↦ (k : (U × C) ≃ₗ[R] U × C)
      (0, c)) hf)
    simp only [orthogonalGroupProd_apply, hg', e,
      IsometryEquiv.prodRestrictOfIsCompl_symm_apply, ZeroMemClass.coe_zero, zero_add,
      hgC c c.property, Submodule.prodEquivOfIsCompl_symm_apply_right] at this
    simpa using this
  -- Hence `det f.1 = det g' = 1`.
  have hdet : LinearEquiv.det (f.1 : U ≃ₗ[R] U) = 1 := by
    have h1 := det_orthogonalGroupProd (Q.restrict U) (Q.restrict C) f
    rw [hf, hf₂, coe_specialOrthogonalToOrthogonal, det_coe_specialOrthogonalGroup,
      OneMemClass.coe_one, map_one, mul_one] at h1
    exact h1.symm
  refine ⟨⟨f.1, mem_specialOrthogonalGroup_iff.mpr ⟨f.1.property, hdet⟩⟩, ?_⟩
  apply e.specialOrthogonalGroupCongr.symm.injective
  apply specialOrthogonalToOrthogonal_injective
  simp only [specialOrthogonalGroupExtendOfIsCompl, MonoidHom.comp_apply,
    MulEquiv.coe_toMonoidHom, MonoidHom.inl_apply, e, MulEquiv.symm_apply_apply,
    specialOrthogonalToOrthogonal_specialOrthogonalGroupProd, map_one]
  exact (congrArg (orthogonalGroupProd _ _) (Prod.ext (Subtype.ext (by simp)) hf₂.symm)).trans hf

/-- *Special orthogonal groups of subspaces as pointwise fixers.* If {lean}`U` contains the polar
orthogonal complement of {lean}`C`, the special orthogonal transformations of {lean}`Q` fixing
{lean}`C` pointwise are exactly the extensions by the identity of {lean}`C` of the special
orthogonal transformations of {lean}`Q.restrict U`. -/
theorem range_specialOrthogonalGroupExtendOfIsCompl (h : IsCompl U C)
    (horth : ∀ u ∈ U, ∀ c ∈ C, polar Q u c = 0)
    (hU : LinearMap.BilinForm.orthogonal Q.polarBilin C ≤ U) :
    (specialOrthogonalGroupExtendOfIsCompl h horth).range =
      fixingSubgroup (specialOrthogonalGroup Q) (C : Set M) := by
  ext g
  rw [mem_range_specialOrthogonalGroupExtendOfIsCompl_iff, mem_fixingSubgroup_iff]
  refine ⟨fun hg ↦ hg.1, fun hgC ↦ ⟨hgC, fun u hu ↦ hU ?_⟩⟩
  -- Since `g` fixes `C` and preserves the polar form, it maps `U` into `C^⊥ ≤ U`.
  rw [LinearMap.BilinForm.mem_orthogonal_iff]
  intro c hc
  have hgc : (g : M ≃ₗ[R] M) c = c := hgC c hc
  rw [polarBilin_apply_apply, ← hgc,
    polar_apply_of_mem_orthogonalGroup (specialOrthogonalGroup_le_orthogonalGroup Q g.property),
    polar_comm]
  exact horth u hu c hc

/-- *Special orthogonal groups of subspaces as pointwise fixers.* If $`M = U \oplus C` with
{lean}`U` the polar orthogonal complement of {lean}`C`, then $`\operatorname{SO}` of the restriction
of $`Q` to $`U` is isomorphic to the subgroup of $`\operatorname{SO}(Q)` fixing {lean}`C` pointwise,
by extension by the identity of {lean}`C`. -/
def specialOrthogonalGroupEquivFixingSubgroup (h : IsCompl U C)
    (horth : ∀ u ∈ U, ∀ c ∈ C, polar Q u c = 0)
    (hU : LinearMap.BilinForm.orthogonal Q.polarBilin C ≤ U) :
    specialOrthogonalGroup (Q.restrict U) ≃*
      fixingSubgroup (specialOrthogonalGroup Q) (C : Set M) :=
  (MonoidHom.ofInjective (specialOrthogonalGroupExtendOfIsCompl_injective h horth)).trans
    (MulEquiv.subgroupCongr (range_specialOrthogonalGroupExtendOfIsCompl h horth hU))

/-- {name}`specialOrthogonalGroupEquivFixingSubgroup` is extension by the identity of {lean}`C`. -/
@[simp]
theorem coe_specialOrthogonalGroupEquivFixingSubgroup_apply (h : IsCompl U C)
    (horth : ∀ u ∈ U, ∀ c ∈ C, polar Q u c = 0)
    (hU : LinearMap.BilinForm.orthogonal Q.polarBilin C ≤ U)
    (g : specialOrthogonalGroup (Q.restrict U)) :
    (specialOrthogonalGroupEquivFixingSubgroup h horth hU g : specialOrthogonalGroup Q) =
      specialOrthogonalGroupExtendOfIsCompl h horth g :=
  (rfl)

/-- The inverse of {name}`specialOrthogonalGroupEquivFixingSubgroup` restricts to {lean}`U`. -/
@[simp]
theorem coe_specialOrthogonalGroupEquivFixingSubgroup_symm_apply (h : IsCompl U C)
    (horth : ∀ u ∈ U, ∀ c ∈ C, polar Q u c = 0)
    (hU : LinearMap.BilinForm.orthogonal Q.polarBilin C ≤ U)
    (g : fixingSubgroup (specialOrthogonalGroup Q) (C : Set M)) (u : U) :
    (((specialOrthogonalGroupEquivFixingSubgroup h horth hU).symm g : U ≃ₗ[R] U) u : M) =
      ((g : specialOrthogonalGroup Q) : M ≃ₗ[R] M) u := by
  conv_rhs => rw [← (specialOrthogonalGroupEquivFixingSubgroup h horth hU).apply_symm_apply g]
  rw [coe_specialOrthogonalGroupEquivFixingSubgroup_apply,
    specialOrthogonalGroupExtendOfIsCompl_apply_coe]

end

end QuadraticMap
