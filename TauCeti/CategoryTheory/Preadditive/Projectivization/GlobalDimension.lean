/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Preadditive.AdditiveGenerator
public import TauCeti.CategoryTheory.Preadditive.Projectivization.Basic
public import TauCeti.RingTheory.GlobalDimension
import Mathlib.CategoryTheory.Functor.ReflectsIso.Balanced
import Mathlib.CategoryTheory.Generator.Preadditive
import Mathlib.CategoryTheory.Preadditive.Yoneda.Limits
import TauCeti.CategoryTheory.Abelian.Projective.Dimension.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Additive generators from global dimension at most two

Let $`M` be an object of an abelian category $`C` and $`\Gamma = \operatorname{End} M`. The functor
$`\operatorname{Hom}(M, -)`, with values in right $`\Gamma`-modules, is left exact and identifies
$`\operatorname{add}(M)` with the finitely generated projective right $`\Gamma`-modules
(projectivization, {name}`TauCeti.finiteProjectiveModules_le_essImage`). When the right global
dimension of $`\Gamma` is at most two, this forces $`\operatorname{add}(M)` to be closed under
kernels: for a morphism $`d : Q_0 \longrightarrow Q_1` in $`\operatorname{add}(M)`, the module
$`\operatorname{Hom}(M, \ker d)` is the kernel of a morphism between projective modules whose
cokernel has projective dimension at most two, so it is projective. If moreover $`\Gamma` is right
Noetherian and $`M` is a separator, then $`\operatorname{Hom}(M, \ker d)` is
$`\operatorname{Hom}(M, Q')` for some $`Q'` in $`\operatorname{add}(M)`, the isomorphism is
composition with a morphism $`Q' \longrightarrow \ker d`, and this morphism is an isomorphism since
$`\operatorname{Hom}(M, -)` is faithful and $`C` is balanced.

So if every object embeds into an object of $`\operatorname{add}(M)`, every object $`X` is the
kernel of a morphism $`Q_0 \longrightarrow Q_1` in $`\operatorname{add}(M)`, and $`M` is an additive
generator. This is the key step of the converse of the Auslander correspondence, with $`M` a
generator-cogenerator of $`\operatorname{mod}(B)` for an Artin algebra $`B`.

## Main results

* {forward}`TauCeti.projective_preadditiveCoyonedaObj_obj_kernel`: if $`\operatorname{End} M` has
  right global dimension at most two, $`\operatorname{Hom}(M, \ker d)` is projective for every
  morphism $`d` in $`\operatorname{add}(M)`.
* {forward}`CategoryTheory.IsSeparator.additiveClosure_kernel`: for a separator $`M` with
  $`\operatorname{End} M` right Noetherian of right global dimension at most two, $`\ker d` lies in
  $`\operatorname{add}(M)` for every morphism $`d` in $`\operatorname{add}(M)`.
* {forward}`CategoryTheory.IsSeparator.isAdditiveGenerator_of_globalDimension_le_two`: such a
  separator is an additive generator if every object embeds into an object of
  $`\operatorname{add}(M)`.

## References

* M. Auslander, I. Reiten, S. O. Smalø, _Representation Theory of Artin Algebras_, Cambridge
  Studies in Advanced Mathematics 36, CUP (1995), Proposition VI.5.6.
-/

public section

open CategoryTheory CategoryTheory.Limits

universe v u

variable {C : Type u} [Category.{v} C] [Abelian C] {M : C}

attribute [local instance] Abelian.hasFiniteBiproducts

namespace TauCeti

/-- Let {lean}`M` be an object of an abelian category whose endomorphism ring has right global
dimension at most two, and let $`d : Q_0 \longrightarrow Q_1` be a morphism in
$`\operatorname{add}(M)`. Then $`\operatorname{Hom}(M, \ker d)` is a projective right
{lean}`End M`-module. -/
theorem projective_preadditiveCoyonedaObj_obj_kernel
    (hgl : globalDimension.{v} (End M)ᵐᵒᵖ ≤ 2) {Q₀ Q₁ : C} (h₀ : additiveClosure M Q₀)
    (h₁ : additiveClosure M Q₁) (d : Q₀ ⟶ Q₁) :
    Projective ((preadditiveCoyonedaObj M).obj (kernel d)) := by
  -- `Hom(M, -)` is left exact, so `Hom(M, ker d)` is the kernel of `Hom(M, d)` between the
  -- projectives `Hom(M, Q₀)` and `Hom(M, Q₁)`: a second syzygy of a module of projective dimension
  -- at most two.
  have := (finiteProjectiveModules_iff.1 (finiteProjectiveModules_preadditiveCoyonedaObj_obj h₀)).2
  have := (finiteProjectiveModules_iff.1 (finiteProjectiveModules_preadditiveCoyonedaObj_obj h₁)).2
  have hC := (Abelian.globalDimension_le_iff_hasProjectiveDimensionLE _ 2).1 hgl
    (cokernel ((preadditiveCoyonedaObj M).map d))
  have := (hasProjectiveDimensionLT_cokernel_iff_kernel ((preadditiveCoyonedaObj M).map d) 0).1 hC
  exact Projective.of_iso (PreservesKernel.iso (preadditiveCoyonedaObj M) d).symm
    (projective_iff_hasProjectiveDimensionLT_one.2 this)

end TauCeti

namespace CategoryTheory

open TauCeti

/-- Let {lean}`M` be a separator of an abelian category whose endomorphism ring is right Noetherian
of right global dimension at most two. Then the kernel of every morphism
$`d : Q_0 \longrightarrow Q_1` in $`\operatorname{add}(M)` lies in $`\operatorname{add}(M)`. -/
theorem IsSeparator.additiveClosure_kernel [IsNoetherianRing (End M)ᵐᵒᵖ] (hM : IsSeparator M)
    (hgl : globalDimension.{v} (End M)ᵐᵒᵖ ≤ 2) {Q₀ Q₁ : C} (h₀ : additiveClosure M Q₀)
    (h₁ : additiveClosure M Q₁) (d : Q₀ ⟶ Q₁) : additiveClosure M (kernel d) := by
  -- By projectivization `Hom(M, ker d) ≅ Hom(M, Q')` with `Q' ∈ add M`, induced by some
  -- `h : Q' ⟶ ker d`; `Hom(M, -)` is faithful and `C` is balanced, so `h` is an isomorphism.
  let F := preadditiveCoyonedaObj M
  have hP := projective_preadditiveCoyonedaObj_obj_kernel hgl h₀ h₁ d
  -- `Hom(M, ker d)` is a submodule of the finitely generated module `Hom(M, Q₀)`.
  have := (finiteProjectiveModules_iff.1 (finiteProjectiveModules_preadditiveCoyonedaObj_obj h₀)).1
  have : Module.Finite (End M)ᵐᵒᵖ (F.obj (kernel d)) := Module.Finite.of_injective
    (F.map (kernel.ι d)).hom ((ModuleCat.mono_iff_injective _).1 inferInstance)
  obtain ⟨Q', ⟨e⟩⟩ := finiteProjectiveModules_le_essImage (M := M) (F.obj (kernel d))
    (finiteProjectiveModules_iff.2 ⟨this, inferInstance⟩)
  obtain ⟨h, hh⟩ := (preadditiveCoyonedaObj_map_bijective Q'.property (kernel d)).2 e.hom
  have : F.Faithful := (isSeparator_iff_faithful_preadditiveCoyonedaObj M).1 hM
  have : IsIso (F.map h) := hh ▸ inferInstance
  have : IsIso h := isIso_of_reflects_iso h F
  exact (additiveClosure M).prop_of_iso (asIso h) Q'.property

/-- *Additive generators from global dimension at most two.* Let {lean}`M` be a separator of an
abelian category whose endomorphism ring is right Noetherian of right global dimension at most two.
If every object embeds into an object of $`\operatorname{add}(M)`, then {lean}`M` is an additive
generator. -/
theorem IsSeparator.isAdditiveGenerator_of_globalDimension_le_two
    [IsNoetherianRing (End M)ᵐᵒᵖ] (hM : IsSeparator M)
    (hgl : globalDimension.{v} (End M)ᵐᵒᵖ ≤ 2)
    (hmono : ∀ X : C, ∃ (Y : C) (i : X ⟶ Y), additiveClosure M Y ∧ Mono i) :
    IsAdditiveGenerator M := by
  -- Every `X` has a copresentation `0 ⟶ X ⟶ Q₀ ⟶ Q₁` in `add M`, so it is a kernel in `add M`.
  refine isAdditiveGenerator_def.2 fun X ↦ ?_
  obtain ⟨Q₀, i, h₀, _⟩ := hmono X
  obtain ⟨Q₁, j, h₁, _⟩ := hmono (cokernel i)
  -- `X` is the kernel of `cokernel.π i`, hence of `cokernel.π i ≫ j` as `j` is a monomorphism.
  let e : X ≅ kernel (cokernel.π i ≫ j) :=
    (Abelian.monoIsKernelOfCokernel _ (colimit.isColimit _)).conePointUniqueUpToIso
      (limit.isLimit _) ≪≫ (kernelCompMono _ _).symm
  exact (additiveClosure M).prop_of_iso e.symm (hM.additiveClosure_kernel hgl h₀ h₁ _)

end CategoryTheory
