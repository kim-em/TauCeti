/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Ext.EquivFor
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Kernels
import scripts.DocRoles

set_option doc.verso true

/-!
# $`\operatorname{Ext}`-equivalences from pushouts

Given a monomorphism $`i : W' \longrightarrow W` and endomorphisms
$`\delta' : W' \longrightarrow W'`, $`\delta : W \longrightarrow W` with
$`\delta' \gg i = i \gg \delta`, the pushout map
$`\operatorname{pushout.desc}(i, \delta, h_{\mathrm{comm}}) : \operatorname{pushout}(\delta', i) \longrightarrow W`
is an
$`\operatorname{Ext}`-equivalence for $`F` after any exact functor $`\Phi` with
$`\operatorname{Ext}\cdot(\Phi(\operatorname{cokernel}(i)), F) = 0` (in every degree, including
$`\operatorname{Hom}`) ({forward}`CategoryTheory.isExtEquivFor_map_pushout_desc`).

## Provenance

Adapted and generalized to arbitrary abelian categories from grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC), file
[src/Lib/Cohomology/ProjectiveLine/TiltedLineFormula.lean](https://github.com/lsernau/grh-lean/blob/main/src/Lib/Cohomology/ProjectiveLine/TiltedLineFormula.lean)
(the source's pushout-descent cohomological-equivalence theorem).
-/

public section

open CategoryTheory Limits Abelian

namespace CategoryTheory

/-- If $`\operatorname{Ext}^n(\Phi(\operatorname{cokernel}(i)), F)` vanishes, then
{lean}`Ext (Φ.obj (cokernel (pushout.inl δ' i))) F n`
also vanishes, via the pushout cokernel isomorphism. -/
theorem subsingleton_ext_cokernel_pushout_inl {𝒜 : Type*} [Category* 𝒜] [Abelian 𝒜] {ℬ : Type*}
    [Category* ℬ] [Abelian ℬ] [HasExt.{w'} ℬ] {W' W V : 𝒜} (i : W' ⟶ W) (δ' : W' ⟶ V)
    (Φ : 𝒜 ⥤ ℬ) {F : ℬ} {n : ℕ} [Subsingleton (Ext.{w'} (Φ.obj (cokernel i)) F n)] :
    Subsingleton (Ext.{w'} (Φ.obj (cokernel (pushout.inl δ' i))) F n) := by
  have h_sq : IsPushout i δ' (pushout.inr δ' i) (pushout.inl δ' i) :=
    (IsPushout.of_hasPushout δ' i).flip
  have : IsIso (cokernel.map i (pushout.inl δ' i) δ' (pushout.inr δ' i) h_sq.w.symm) :=
    isIso_cokernel_map_of_isPushout h_sq
  exact (TauCeti.extAddEquivOfIso
    (asIso (Φ.map (cokernel.map i (pushout.inl δ' i) δ' (pushout.inr δ' i) h_sq.w.symm)))
    (Iso.refl F) n).symm.injective.subsingleton

/-- Given $`\delta' \gg i = i \gg \delta` with {lean}`i` mono and an exact functor {lean}`Φ` with
$`\operatorname{Ext}\cdot(\Phi(\operatorname{cokernel}(i)), F) = 0` (in every degree, including
$`\operatorname{Hom}`), the map {lean}`Φ.map (pushout.desc i δ h_comm)` is an
{name}`Ext`-equivalence for {lean}`F`. -/
theorem isExtEquivFor_map_pushout_desc {𝒜 : Type*} [Category* 𝒜] [Abelian 𝒜] {ℬ : Type*}
    [Category* ℬ] [Abelian ℬ] [HasExt.{w'} ℬ] {W' W : 𝒜} {i : W' ⟶ W} [Mono i] {δ' : W' ⟶ W'}
    {δ : W ⟶ W} (h_comm : δ' ≫ i = i ≫ δ) (Φ : 𝒜 ⥤ ℬ) [Φ.PreservesZeroMorphisms]
    [PreservesFiniteLimits Φ] [PreservesFiniteColimits Φ] {F : ℬ}
    (h_acyclic : ∀ n : ℕ, Subsingleton (Ext.{w'} (Φ.obj (cokernel i)) F n)) :
    IsExtEquivFor.{w'} F (Φ.map (pushout.desc i δ h_comm)) := by
  have h_inl : IsExtEquivFor.{w'} F (Φ.map (pushout.inl δ' i)) :=
    isExtEquivFor_map_of_mono (pushout.inl δ' i) Φ fun k ↦
      have := h_acyclic k
      subsingleton_ext_cokernel_pushout_inl i δ' Φ
  refine (h_inl.comp_iff_right _).mp ?_
  rw [← Φ.map_comp, pushout.inl_desc]
  exact isExtEquivFor_map_of_mono i Φ h_acyclic

end CategoryTheory
