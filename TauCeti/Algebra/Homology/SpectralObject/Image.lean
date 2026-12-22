/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.SpectralObject.SpectralSequence
public import TauCeti.Algebra.Homology.SpectralObject.Map
import scripts.DocRoles

set_option doc.verso true

/-!
# The objects and differentials of a spectral object through representatives

Let $`X` be a spectral object in an abelian category $`C`, indexed by a category $`\iota`, and let
$`f_1 : i_0 \longrightarrow i_1`, $`f_2 : i_1 \longrightarrow i_2` and
$`f_3 : i_2 \longrightarrow i_3` be composable, with composites $`f_{12} = f_1 \gg f_2` and
$`f_{23} = f_2 \gg f_3`. The object $`E^n(f_1, f_2, f_3)` is defined as the homology of
$`H^{n-1}(f_3) \longrightarrow H^n(f_2) \longrightarrow H^{n+1}(f_1)`. It is also the image of the
map $`H^n(f_{12}) \longrightarrow H^n(f_{23})` induced by the morphism of arrows
$`(f_1, f_3) : f_{12} \longrightarrow f_{23}`: this map is the composite of the epimorphism
$`\operatorname{toE} : H^n(f_{12}) \longrightarrow E^n(f_1, f_2, f_3)` of $`X` and of the
monomorphism $`\operatorname{fromE} : E^n(f_1, f_2, f_3) \longrightarrow H^n(f_{23})` of $`X`
({forward}`CategoryTheory.Abelian.SpectralObject.toE_fromE` for $`X`), so that
$`E^n(f_1, f_2, f_3) \cong \operatorname{image}(H^n(f_{12}) \longrightarrow H^n(f_{23}))`
({forward}`CategoryTheory.Abelian.SpectralObject.EIsoImage` of $`X`). The elements of $`H^n(f_{12})`
are thus representatives of the elements of $`E^n(f_1, f_2, f_3)`, two representatives giving the
same element exactly when they have the same image in $`H^n(f_{23})`. Both maps are natural for the
maps $`E^n(f_1, f_2, f_3) \longrightarrow E^n(f_1', f_2', f_3')` induced by morphisms in
$`\operatorname{ComposableArrows}(\iota, 3)`
({forward}`CategoryTheory.Abelian.SpectralObject.toE_map` for $`X`,
{forward}`CategoryTheory.Abelian.SpectralObject.map_fromE` for $`X`).

The differentials are computed on representatives by the connecting maps of $`X`: for five
composable morphisms $`f_1, \ldots, f_5`, the differential
$`d : E^n(f_3, f_4, f_5) \longrightarrow E^{n+1}(f_1, f_2, f_3)` sends the element represented by
$`x \in H^n(f_3 \gg f_4)` to the element represented by $`\delta x \in H^{n+1}(f_1 \gg f_2)`
({forward}`CategoryTheory.Abelian.SpectralObject.toE_d` for $`X`). Dually,
{forward}`CategoryTheory.Abelian.SpectralObject.d_fromE` for $`X` computes $`d` followed by
{forward}`CategoryTheory.Abelian.SpectralObject.fromE` of $`X` through
$`\delta : H^n(f_4 \gg f_5) \longrightarrow H^{n+1}(f_2 \gg f_3)`.

The same descriptions hold for the pages of the spectral sequence of $`X` attached to any
{forward_lean (ns := CategoryTheory.Abelian.SpectralObject)}`SpectralSequenceDataCore`
({forward}`CategoryTheory.Abelian.SpectralObject.spectralSequencePageXIsoImage`,
{forward}`CategoryTheory.Abelian.SpectralObject.toE_spectralSequence_page_d` and
{forward}`CategoryTheory.Abelian.SpectralObject.spectralSequence_page_d_fromE`).
For the spectral object of a filtered complex, $`H^n(f_{12})` and $`H^n(f_{23})` are the
cohomology of the quotients $`F_{i_2}/F_{i_0}` and $`F_{i_3}/F_{i_1}`,
and this is the classical description of the page objects as images and of the differentials as
connecting maps on representatives.

## Main definitions

* {forward}`CategoryTheory.Abelian.SpectralObject.toE`: the epimorphism
  $`H^n(f_1 \gg f_2) \longrightarrow E^n(f_1, f_2, f_3)`.
* {forward}`CategoryTheory.Abelian.SpectralObject.fromE`: the monomorphism
  $`E^n(f_1, f_2, f_3) \longrightarrow H^n(f_2 \gg f_3)`.
* {forward}`CategoryTheory.Abelian.SpectralObject.EIsoImage`: $`E^n(f_1, f_2, f_3)` is the image of
  $`H^n(f_1 \gg f_2) \longrightarrow H^n(f_2 \gg f_3)`.
* {forward}`CategoryTheory.Abelian.SpectralObject.spectralSequencePageXIsoImage`: the same for the
  objects of the pages of the spectral sequence of $`X`.

## Main results

* {forward}`CategoryTheory.Abelian.SpectralObject.toCycles_πE`,
  {forward}`CategoryTheory.Abelian.SpectralObject.ιE_fromOpcycles`:
  {forward}`CategoryTheory.Abelian.SpectralObject.toE` of $`X` and
  {forward}`CategoryTheory.Abelian.SpectralObject.fromE` of $`X` through Mathlib's
  {name}`CategoryTheory.Abelian.SpectralObject.toCycles`,
  {name}`CategoryTheory.Abelian.SpectralObject.πE`, {name}`CategoryTheory.Abelian.SpectralObject.ιE`
  and {name}`CategoryTheory.Abelian.SpectralObject.fromOpcycles`.
* {forward}`CategoryTheory.Abelian.SpectralObject.toE_descE`,
  {forward}`CategoryTheory.Abelian.SpectralObject.liftE_fromE`: Mathlib's
  {name}`CategoryTheory.Abelian.SpectralObject.descE` of $`X` and
  {name}`CategoryTheory.Abelian.SpectralObject.liftE` of $`X` factor through
  {forward}`CategoryTheory.Abelian.SpectralObject.toE` of $`X` and
  {forward}`CategoryTheory.Abelian.SpectralObject.fromE` of $`X`.
* {forward}`CategoryTheory.Abelian.SpectralObject.toE_fromE`:
  {forward}`CategoryTheory.Abelian.SpectralObject.toE` followed by
  {forward}`CategoryTheory.Abelian.SpectralObject.fromE` (for $`X`) is the map
  $`H^n(f_1 \gg f_2) \longrightarrow H^n(f_2 \gg f_3)`.
* {forward}`CategoryTheory.Abelian.SpectralObject.toE_map`,
  {forward}`CategoryTheory.Abelian.SpectralObject.map_fromE`: the maps between the objects $`E`
  induced by morphisms in $`\operatorname{ComposableArrows}(\iota, 3)`, on representatives and
  through the embeddings; {forward}`CategoryTheory.Abelian.SpectralObject.mapFourδ₄Toδ₃'_fromE` and
  {forward}`CategoryTheory.Abelian.SpectralObject.mapFourδ₁Toδ₀'_fromE` are the cases of the
  canonical maps
  $`E^n(i_0 \le i_1 \le i_2 \le i_3) \longrightarrow E^n(i_0 \le i_1 \le i_2 \le i_4)` and
  $`E^n(i_0 \le i_2 \le i_3 \le i_4) \longrightarrow E^n(i_1 \le i_2 \le i_3 \le i_4)` for an index
  preorder.
* {forward}`CategoryTheory.Abelian.SpectralObject.EIsoH_hom_eq_fromE`: Mathlib's identification
  {name (full := CategoryTheory.Abelian.SpectralObject.EIsoH)}`EIsoH` of $`E^n(𝟙, f, 𝟙)`
  with $`H^n(f)` is {forward}`CategoryTheory.Abelian.SpectralObject.fromE` of $`X`.
* {forward}`CategoryTheory.Abelian.SpectralObject.toE_EMap`,
  {forward}`CategoryTheory.Abelian.SpectralObject.EMap_fromE`: the representatives and the
  embeddings are natural in the spectral object.
* {forward}`CategoryTheory.Abelian.SpectralObject.toE_d`,
  {forward}`CategoryTheory.Abelian.SpectralObject.d_fromE`: the differentials on representatives.
* {forward}`CategoryTheory.Abelian.SpectralObject.toE_spectralSequence_page_d`,
  {forward}`CategoryTheory.Abelian.SpectralObject.spectralSequence_page_d_fromE`: the differentials
  of the pages of the spectral sequence on representatives.

## References

* J.-L. Verdier, _Des catégories dérivées des catégories abéliennes_, Astérisque 239 (1996), II.4.
* J. McCleary, _A User's Guide to Spectral Sequences_, 2nd ed., Cambridge Studies in Advanced
  Mathematics 58, Cambridge University Press, 2001, §2.2.
-/

public section

namespace CategoryTheory.Abelian.SpectralObject

open Limits ComposableArrows

variable {C : Type*} [Category* C] [Abelian C]

section

variable {ι : Type*} [Category* ι] (X : SpectralObject C ι)
  {i₀ i₁ i₂ i₃ : ι} (f₁ : i₀ ⟶ i₁) (f₂ : i₁ ⟶ i₂) (f₃ : i₂ ⟶ i₃)
  (f₁₂ : i₀ ⟶ i₂) (h₁₂ : f₁ ≫ f₂ = f₁₂) (f₂₃ : i₁ ⟶ i₃) (h₂₃ : f₂ ≫ f₃ = f₂₃)
  (n₀ n₁ n₂ : ℤ)

/-- The epimorphism $`H^{n_1}(f_{12}) \longrightarrow E^{n_1}(f_1, f_2, f_3)` for
$`f_{12} = f_1 \gg f_2`: the elements of $`H^{n_1}(f_{12})` represent the elements of
$`E^{n_1}(f_1, f_2, f_3)`. It is the second map of Mathlib's exact sequence
{name}`CategoryTheory.Abelian.SpectralObject.cokernelSequenceE` of $`X`, named here as a morphism in
its own right. -/
noncomputable def toE (hn₁ : n₀ + 1 = n₁ := by lia) (hn₂ : n₁ + 1 = n₂ := by lia) :
    (X.H n₁).obj (mk₁ f₁₂) ⟶ X.E f₁ f₂ f₃ n₀ n₁ n₂ hn₁ hn₂ :=
  X.toCycles f₁ f₂ f₁₂ h₁₂ n₁ ≫ X.πE f₁ f₂ f₃ n₀ n₁ n₂ hn₁ hn₂

/-- The composite of {name}`toCycles` and {name}`πE` of Mathlib's API is the epimorphism
{forward}`CategoryTheory.Abelian.SpectralObject.toE` of $`X`. -/
@[reassoc]
lemma toCycles_πE (hn₁ : n₀ + 1 = n₁ := by lia) (hn₂ : n₁ + 1 = n₂ := by lia) :
    X.toCycles f₁ f₂ f₁₂ h₁₂ n₁ ≫ X.πE f₁ f₂ f₃ n₀ n₁ n₂ hn₁ hn₂ =
      X.toE f₁ f₂ f₃ f₁₂ h₁₂ n₀ n₁ n₂ hn₁ hn₂ :=
  (rfl)

instance (hn₁ : n₀ + 1 = n₁) (hn₂ : n₁ + 1 = n₂) :
    Epi (X.toE f₁ f₂ f₃ f₁₂ h₁₂ n₀ n₁ n₂ hn₁ hn₂) := by
  rw [toE]
  infer_instance

/-- Mathlib's {name}`CategoryTheory.Abelian.SpectralObject.descE` of $`X` is the factorization of a
morphism through the epimorphism {forward}`CategoryTheory.Abelian.SpectralObject.toE` of $`X`. -/
@[reassoc (attr := simp)]
lemma toE_descE {A : C} (x : (X.H n₁).obj (mk₁ f₁₂) ⟶ A)
    (h : (X.H n₁).map (twoδ₂Toδ₁ f₁ f₂ f₁₂ h₁₂) ≫ x = 0) (hn₁ : n₀ + 1 = n₁)
    (h' : X.δ f₁₂ f₃ n₀ n₁ hn₁ ≫ x = 0) (hn₂ : n₁ + 1 = n₂ := by lia) :
    X.toE f₁ f₂ f₃ f₁₂ h₁₂ n₀ n₁ n₂ hn₁ hn₂ ≫
      X.descE f₁ f₂ f₃ f₁₂ h₁₂ n₀ n₁ n₂ x h hn₁ h' hn₂ = x := by
  simp [toE]

/-- The monomorphism $`E^{n_1}(f_1, f_2, f_3) \longrightarrow H^{n_1}(f_{23})` for
$`f_{23} = f_2 \gg f_3`. It is the first map of Mathlib's exact sequence
{name}`CategoryTheory.Abelian.SpectralObject.kernelSequenceE` of $`X`, named here as a morphism in
its own right. -/
noncomputable def fromE (hn₁ : n₀ + 1 = n₁ := by lia) (hn₂ : n₁ + 1 = n₂ := by lia) :
    X.E f₁ f₂ f₃ n₀ n₁ n₂ hn₁ hn₂ ⟶ (X.H n₁).obj (mk₁ f₂₃) :=
  X.ιE f₁ f₂ f₃ n₀ n₁ n₂ hn₁ hn₂ ≫ X.fromOpcycles f₂ f₃ f₂₃ h₂₃ n₁

/-- The composite of {name}`ιE` and {name}`fromOpcycles` of Mathlib's API is the monomorphism
{forward}`CategoryTheory.Abelian.SpectralObject.fromE` of $`X`. -/
@[reassoc]
lemma ιE_fromOpcycles (hn₁ : n₀ + 1 = n₁ := by lia) (hn₂ : n₁ + 1 = n₂ := by lia) :
    X.ιE f₁ f₂ f₃ n₀ n₁ n₂ hn₁ hn₂ ≫ X.fromOpcycles f₂ f₃ f₂₃ h₂₃ n₁ =
      X.fromE f₁ f₂ f₃ f₂₃ h₂₃ n₀ n₁ n₂ hn₁ hn₂ :=
  (rfl)

instance (hn₁ : n₀ + 1 = n₁) (hn₂ : n₁ + 1 = n₂) :
    Mono (X.fromE f₁ f₂ f₃ f₂₃ h₂₃ n₀ n₁ n₂ hn₁ hn₂) := by
  rw [fromE]
  infer_instance

/-- Mathlib's {name}`CategoryTheory.Abelian.SpectralObject.liftE` of $`X` is the factorization of a
morphism through the monomorphism {forward}`CategoryTheory.Abelian.SpectralObject.fromE` of $`X`. -/
@[reassoc (attr := simp)]
lemma liftE_fromE {A : C} (x : A ⟶ (X.H n₁).obj (mk₁ f₂₃))
    (h : x ≫ (X.H n₁).map (twoδ₁Toδ₀ f₂ f₃ f₂₃ h₂₃) = 0) (hn₂ : n₁ + 1 = n₂)
    (h' : x ≫ X.δ f₁ f₂₃ n₁ n₂ hn₂ = 0) (hn₁ : n₀ + 1 = n₁ := by lia) :
    X.liftE f₁ f₂ f₃ f₂₃ h₂₃ n₀ n₁ n₂ x h hn₂ h' hn₁ ≫
      X.fromE f₁ f₂ f₃ f₂₃ h₂₃ n₀ n₁ n₂ hn₁ hn₂ = x := by
  simp [fromE]

/-- The epimorphism {forward}`CategoryTheory.Abelian.SpectralObject.toE` of $`X` followed by the
monomorphism {forward}`CategoryTheory.Abelian.SpectralObject.fromE` of $`X` is the map
$`H^{n_1}(f_{12}) \longrightarrow H^{n_1}(f_{23})` induced by the morphism of arrows
$`(f_1, f_3) : f_{12} \longrightarrow f_{23}`. -/
@[reassoc (attr := simp)]
lemma toE_fromE (hn₁ : n₀ + 1 = n₁ := by lia) (hn₂ : n₁ + 1 = n₂ := by lia) :
    X.toE f₁ f₂ f₃ f₁₂ h₁₂ n₀ n₁ n₂ hn₁ hn₂ ≫ X.fromE f₁ f₂ f₃ f₂₃ h₂₃ n₀ n₁ n₂ hn₁ hn₂ =
      (X.H n₁).map (twoδ₁Toδ₀ f₁ f₂ f₁₂ h₁₂ ≫ twoδ₂Toδ₁ f₂ f₃ f₂₃ h₂₃) := by
  simp [toE, fromE]

/-- *$`E^{n_1}(f_1, f_2, f_3)` is the image of
$`H^{n_1}(f_1 \gg f_2) \longrightarrow H^{n_1}(f_2 \gg f_3)`*, the map induced by the morphism of
arrows $`(f_1, f_3) : f_1 \gg f_2 \longrightarrow f_2 \gg f_3`. -/
noncomputable def EIsoImage (hn₁ : n₀ + 1 = n₁ := by lia) (hn₂ : n₁ + 1 = n₂ := by lia) :
    X.E f₁ f₂ f₃ n₀ n₁ n₂ hn₁ hn₂ ≅
      Limits.image ((X.H n₁).map (twoδ₁Toδ₀ f₁ f₂ f₁₂ h₁₂ ≫ twoδ₂Toδ₁ f₂ f₃ f₂₃ h₂₃)) :=
  have := strongEpi_of_epi (X.toE f₁ f₂ f₃ f₁₂ h₁₂ n₀ n₁ n₂ hn₁ hn₂)
  image.isoStrongEpiMono _ _ (X.toE_fromE f₁ f₂ f₃ f₁₂ h₁₂ f₂₃ h₂₃ n₀ n₁ n₂ hn₁ hn₂)

/-- Through {forward}`CategoryTheory.Abelian.SpectralObject.EIsoImage` of $`X`, the epimorphism
{forward}`CategoryTheory.Abelian.SpectralObject.toE` of $`X` is the factorization through the image.
-/
@[reassoc (attr := simp)]
lemma toE_EIsoImage_hom (hn₁ : n₀ + 1 = n₁ := by lia) (hn₂ : n₁ + 1 = n₂ := by lia) :
    X.toE f₁ f₂ f₃ f₁₂ h₁₂ n₀ n₁ n₂ hn₁ hn₂ ≫
        (X.EIsoImage f₁ f₂ f₃ f₁₂ h₁₂ f₂₃ h₂₃ n₀ n₁ n₂ hn₁ hn₂).hom =
      factorThruImage _ := by
  simp [← cancel_mono (Limits.image.ι _), EIsoImage]

/-- Through {forward}`CategoryTheory.Abelian.SpectralObject.EIsoImage` of $`X`, the monomorphism
{forward}`CategoryTheory.Abelian.SpectralObject.fromE` of $`X` is the inclusion of the image. -/
@[reassoc (attr := simp)]
lemma EIsoImage_hom_ι (hn₁ : n₀ + 1 = n₁ := by lia) (hn₂ : n₁ + 1 = n₂ := by lia) :
    (X.EIsoImage f₁ f₂ f₃ f₁₂ h₁₂ f₂₃ h₂₃ n₀ n₁ n₂ hn₁ hn₂).hom ≫ Limits.image.ι _ =
      X.fromE f₁ f₂ f₃ f₂₃ h₂₃ n₀ n₁ n₂ hn₁ hn₂ :=
  have := strongEpi_of_epi (X.toE f₁ f₂ f₃ f₁₂ h₁₂ n₀ n₁ n₂ hn₁ hn₂)
  image.isoStrongEpiMono_hom_comp_ι _ _ (X.toE_fromE f₁ f₂ f₃ f₁₂ h₁₂ f₂₃ h₂₃ n₀ n₁ n₂ hn₁ hn₂)

end

/-- The identification {name}`EIsoH` of $`E^n(𝟙, f, 𝟙)` with $`H^n(f)` is the embedding
{forward}`CategoryTheory.Abelian.SpectralObject.fromE` of $`X`. -/
lemma EIsoH_hom_eq_fromE {ι : Type*} [Category* ι] (X : SpectralObject C ι) {i j : ι}
    (f : i ⟶ j) (n₀ n₁ n₂ : ℤ) (hn₁ : n₀ + 1 = n₁ := by lia) (hn₂ : n₁ + 1 = n₂ := by lia) :
    (X.EIsoH f n₀ n₁ n₂ hn₁ hn₂).hom =
      X.fromE (𝟙 i) f (𝟙 j) f (Category.comp_id f) n₀ n₁ n₂ hn₁ hn₂ := by
  rw [← cancel_mono (X.opcyclesIsoH f n₀ n₁ hn₁).inv, EIsoH_hom_opcyclesIsoH_inv,
    ← X.ιE_fromOpcycles (𝟙 i) f (𝟙 j) f (Category.comp_id f) n₀ n₁ n₂ hn₁ hn₂, Category.assoc,
    X.opcyclesIsoH_hom_inv_id f n₀ n₁ hn₁, Category.comp_id]

section Naturality

variable {ι : Type*} [Category* ι] (X : SpectralObject C ι)
  {i₀ i₁ i₂ i₃ : ι} (f₁ : i₀ ⟶ i₁) (f₂ : i₁ ⟶ i₂) (f₃ : i₂ ⟶ i₃)
  (f₁₂ : i₀ ⟶ i₂) (h₁₂ : f₁ ≫ f₂ = f₁₂) (f₂₃ : i₁ ⟶ i₃) (h₂₃ : f₂ ≫ f₃ = f₂₃)
  {i₀' i₁' i₂' i₃' : ι} (f₁' : i₀' ⟶ i₁') (f₂' : i₁' ⟶ i₂') (f₃' : i₂' ⟶ i₃')
  (f₁₂' : i₀' ⟶ i₂') (h₁₂' : f₁' ≫ f₂' = f₁₂') (f₂₃' : i₁' ⟶ i₃') (h₂₃' : f₂' ≫ f₃' = f₂₃')
  (α : mk₃ f₁ f₂ f₃ ⟶ mk₃ f₁' f₂' f₃') (n₀ n₁ n₂ : ℤ)

/-- *Naturality of the representatives.* The map
$`E^{n_1}(f_1, f_2, f_3) \longrightarrow E^{n_1}(f_1', f_2', f_3')` induced by {lean}`α` sends the
element represented by $`x \in H^{n_1}(f_1 \gg f_2)` to the element represented by the image of $`x`
in $`H^{n_1}(f_1' \gg f_2')`. -/
@[reassoc]
lemma toE_map (β : mk₁ f₁₂ ⟶ mk₁ f₁₂') (hβ₀ : β.app 0 = α.app 0 := by cat_disch)
    (hβ₁ : β.app 1 = α.app 2 := by cat_disch)
    (hn₁ : n₀ + 1 = n₁ := by lia) (hn₂ : n₁ + 1 = n₂ := by lia) :
    X.toE f₁ f₂ f₃ f₁₂ h₁₂ n₀ n₁ n₂ hn₁ hn₂ ≫ X.map f₁ f₂ f₃ f₁' f₂' f₃' α n₀ n₁ n₂ hn₁ hn₂ =
      (X.H n₁).map β ≫ X.toE f₁' f₂' f₃' f₁₂' h₁₂' n₀ n₁ n₂ hn₁ hn₂ := by
  simp only [toE, Category.assoc]
  rw [X.πE_map f₁ f₂ f₃ f₁' f₂' f₃' α (homMk₂ (α.app 0) (α.app 1) (α.app 2)
      (naturality' α 0 1) (naturality' α 1 2)) n₀ n₁ n₂ rfl hn₁ hn₂,
    X.toCycles_cyclesMap_assoc (β := β) (hβ₀ := hβ₀) (hβ₁ := hβ₁)]

/-- *Naturality of the embedding into $`H^{n_1}(f_2 \gg f_3)`.* The map
$`E^{n_1}(f_1, f_2, f_3) \longrightarrow E^{n_1}(f_1', f_2', f_3')` induced by {lean}`α`, followed
by {forward}`CategoryTheory.Abelian.SpectralObject.fromE` of $`X`, is
{forward}`CategoryTheory.Abelian.SpectralObject.fromE` of $`X` followed by the map
$`H^{n_1}(f_2 \gg f_3) \longrightarrow H^{n_1}(f_2' \gg f_3')` induced by {lean}`α`. -/
@[reassoc]
lemma map_fromE (β : mk₁ f₂₃ ⟶ mk₁ f₂₃') (hβ₀ : β.app 0 = α.app 1 := by cat_disch)
    (hβ₁ : β.app 1 = α.app 3 := by cat_disch)
    (hn₁ : n₀ + 1 = n₁ := by lia) (hn₂ : n₁ + 1 = n₂ := by lia) :
    X.map f₁ f₂ f₃ f₁' f₂' f₃' α n₀ n₁ n₂ hn₁ hn₂ ≫ X.fromE f₁' f₂' f₃' f₂₃' h₂₃' n₀ n₁ n₂ hn₁ hn₂ =
      X.fromE f₁ f₂ f₃ f₂₃ h₂₃ n₀ n₁ n₂ hn₁ hn₂ ≫ (X.H n₁).map β := by
  simp only [fromE]
  rw [X.map_ιE_assoc f₁ f₂ f₃ f₁' f₂' f₃' α (homMk₂ (α.app 1) (α.app 2) (α.app 3)
      (naturality' α 1 2) (naturality' α 2 3)) n₀ n₁ n₂ rfl hn₁ hn₂, Category.assoc,
    X.opcyclesMap_fromOpcycles (β := β) (hβ₀ := hβ₀) (hβ₁ := hβ₁)]

/-- *Naturality of the representatives in the spectral object.* The map
$`E^{n_1}(f_1, f_2, f_3) \longrightarrow E^{n_1}(f_1, f_2, f_3)` of a morphism of spectral objects
$`\varphi : X \longrightarrow Y` sends the element represented by $`x \in H^{n_1}(f_1 \gg f_2)` to
the element represented by the image of $`x` under {lean}`φ`. -/
@[reassoc (attr := simp)]
lemma toE_EMap {Y : SpectralObject C ι} (φ : X ⟶ Y) (hn₁ : n₀ + 1 = n₁ := by lia)
    (hn₂ : n₁ + 1 = n₂ := by lia) :
    X.toE f₁ f₂ f₃ f₁₂ h₁₂ n₀ n₁ n₂ hn₁ hn₂ ≫ EMap φ f₁ f₂ f₃ n₀ n₁ n₂ hn₁ hn₂ =
      (φ.hom n₁).app (mk₁ f₁₂) ≫ Y.toE f₁ f₂ f₃ f₁₂ h₁₂ n₀ n₁ n₂ hn₁ hn₂ := by
  simp only [toE, Category.assoc, πE_EMap, toCycles_cyclesMapOfHom_assoc]

/-- *Naturality of the embedding in the spectral object.* The map
$`E^{n_1}(f_1, f_2, f_3) \longrightarrow E^{n_1}(f_1, f_2, f_3)` of a morphism of spectral objects
$`\varphi : X \longrightarrow Y`, followed by {name}`CategoryTheory.Abelian.SpectralObject.fromE` of
$`Y`, is {forward}`CategoryTheory.Abelian.SpectralObject.fromE` of $`X` followed by the component of
{lean}`φ` at $`f_2 \gg f_3`. -/
@[reassoc (attr := simp)]
lemma EMap_fromE {Y : SpectralObject C ι} (φ : X ⟶ Y) (hn₁ : n₀ + 1 = n₁ := by lia)
    (hn₂ : n₁ + 1 = n₂ := by lia) :
    EMap φ f₁ f₂ f₃ n₀ n₁ n₂ hn₁ hn₂ ≫ Y.fromE f₁ f₂ f₃ f₂₃ h₂₃ n₀ n₁ n₂ hn₁ hn₂ =
      X.fromE f₁ f₂ f₃ f₂₃ h₂₃ n₀ n₁ n₂ hn₁ hn₂ ≫ (φ.hom n₁).app (mk₁ f₂₃) := by
  rw [← cancel_epi (X.toE f₁ f₂ f₃ (f₁ ≫ f₂) rfl n₀ n₁ n₂ hn₁ hn₂),
    X.toE_EMap_assoc f₁ f₂ f₃ _ rfl n₀ n₁ n₂ φ hn₁ hn₂,
    Y.toE_fromE f₁ f₂ f₃ _ rfl f₂₃ h₂₃ n₀ n₁ n₂ hn₁ hn₂,
    X.toE_fromE_assoc f₁ f₂ f₃ _ rfl f₂₃ h₂₃ n₀ n₁ n₂ hn₁ hn₂]
  exact ((φ.hom n₁).naturality _).symm

end Naturality

section Preorder

variable {ι : Type*} [Preorder ι] (X : SpectralObject C ι) (i₀ i₁ i₂ i₃ i₄ : ι)
  (hi₀₁ : i₀ ≤ i₁) (hi₁₂ : i₁ ≤ i₂) (hi₂₃ : i₂ ≤ i₃) (hi₃₄ : i₃ ≤ i₄) (n₀ n₁ n₂ : ℤ)

/-- The canonical map
$`E^{n_1}(i_0 \le i_1 \le i_2 \le i_3) \longrightarrow E^{n_1}(i_0 \le i_1 \le i_2 \le i_4)`,
followed by {forward}`CategoryTheory.Abelian.SpectralObject.fromE` of $`X`, is
{forward}`CategoryTheory.Abelian.SpectralObject.fromE` of $`X` followed by the map
$`H^{n_1}(i_1 \le i_3) \longrightarrow H^{n_1}(i_1 \le i_4)`. -/
@[reassoc]
lemma mapFourδ₄Toδ₃'_fromE (hn₁ : n₀ + 1 = n₁ := by lia) (hn₂ : n₁ + 1 = n₂ := by lia) :
    X.mapFourδ₄Toδ₃' i₀ i₁ i₂ i₃ i₄ hi₀₁ hi₁₂ hi₂₃ hi₃₄ n₀ n₁ n₂ hn₁ hn₂ ≫
        X.fromE (homOfLE hi₀₁) (homOfLE hi₁₂) (homOfLE (hi₂₃.trans hi₃₄))
          (homOfLE (hi₁₂.trans (hi₂₃.trans hi₃₄))) rfl n₀ n₁ n₂ hn₁ hn₂ =
      X.fromE (homOfLE hi₀₁) (homOfLE hi₁₂) (homOfLE hi₂₃) (homOfLE (hi₁₂.trans hi₂₃)) rfl
          n₀ n₁ n₂ hn₁ hn₂ ≫
        (X.H n₁).map (twoδ₂Toδ₁' i₁ i₃ i₄ (hi₁₂.trans hi₂₃) hi₃₄) :=
  X.map_fromE _ _ _ _ rfl _ _ _ _ rfl _ n₀ n₁ n₂ _ (Subsingleton.elim _ _) (Subsingleton.elim _ _)
    hn₁ hn₂

/-- The canonical map
$`E^{n_1}(i_0 \le i_2 \le i_3 \le i_4) \longrightarrow E^{n_1}(i_1 \le i_2 \le i_3 \le i_4)` for
$`i_0 \le i_1` commutes with the embeddings {forward}`CategoryTheory.Abelian.SpectralObject.fromE`
of $`X` into $`H^{n_1}(i_2 \le i_4)`. -/
@[reassoc]
lemma mapFourδ₁Toδ₀'_fromE (hn₁ : n₀ + 1 = n₁ := by lia) (hn₂ : n₁ + 1 = n₂ := by lia) :
    X.mapFourδ₁Toδ₀' i₀ i₁ i₂ i₃ i₄ hi₀₁ hi₁₂ hi₂₃ hi₃₄ n₀ n₁ n₂ hn₁ hn₂ ≫
        X.fromE (homOfLE hi₁₂) (homOfLE hi₂₃) (homOfLE hi₃₄) (homOfLE (hi₂₃.trans hi₃₄)) rfl
          n₀ n₁ n₂ hn₁ hn₂ =
      X.fromE (homOfLE (hi₀₁.trans hi₁₂)) (homOfLE hi₂₃) (homOfLE hi₃₄)
        (homOfLE (hi₂₃.trans hi₃₄)) rfl n₀ n₁ n₂ hn₁ hn₂ := by
  have h := X.map_fromE (homOfLE (hi₀₁.trans hi₁₂)) (homOfLE hi₂₃) (homOfLE hi₃₄)
    (homOfLE (hi₂₃.trans hi₃₄)) rfl (homOfLE hi₁₂) (homOfLE hi₂₃) (homOfLE hi₃₄)
    (homOfLE (hi₂₃.trans hi₃₄)) rfl (fourδ₁Toδ₀' i₀ i₁ i₂ i₃ i₄ hi₀₁ hi₁₂ hi₂₃ hi₃₄) n₀ n₁ n₂
    (𝟙 _) (Subsingleton.elim _ _) (Subsingleton.elim _ _) hn₁ hn₂
  rw [Functor.map_id, Category.comp_id] at h
  exact h

end Preorder

section

variable {ι : Type*} [Category* ι] (X : SpectralObject C ι)
  {i₀ i₁ i₂ i₃ i₄ i₅ : ι} (f₁ : i₀ ⟶ i₁) (f₂ : i₁ ⟶ i₂) (f₃ : i₂ ⟶ i₃)
  (f₄ : i₃ ⟶ i₄) (f₅ : i₄ ⟶ i₅) (f₁₂ : i₀ ⟶ i₂) (h₁₂ : f₁ ≫ f₂ = f₁₂)
  (f₂₃ : i₁ ⟶ i₃) (h₂₃ : f₂ ≫ f₃ = f₂₃) (f₃₄ : i₂ ⟶ i₄) (h₃₄ : f₃ ≫ f₄ = f₃₄)
  (f₄₅ : i₃ ⟶ i₅) (h₄₅ : f₄ ≫ f₅ = f₄₅) (n₀ n₁ n₂ n₃ : ℤ)

/-- *The differentials on representatives.* The differential
$`d : E^{n_1}(f_3, f_4, f_5) \longrightarrow E^{n_2}(f_1, f_2, f_3)` sends the element represented
by $`x \in H^{n_1}(f_3 \gg f_4)` to the element represented by the image
$`\delta x \in H^{n_2}(f_1 \gg f_2)` of $`x` under the connecting map of {lean}`X`. -/
@[reassoc]
lemma toE_d (hn₁ : n₀ + 1 = n₁ := by lia) (hn₂ : n₁ + 1 = n₂ := by lia)
    (hn₃ : n₂ + 1 = n₃ := by lia) :
    X.toE f₃ f₄ f₅ f₃₄ h₃₄ n₀ n₁ n₂ hn₁ hn₂ ≫ X.d f₁ f₂ f₃ f₄ f₅ n₀ n₁ n₂ n₃ hn₁ hn₂ hn₃ =
      X.δ f₁₂ f₃₄ n₁ n₂ hn₂ ≫ X.toE f₁ f₂ f₃ f₁₂ h₁₂ n₁ n₂ n₃ hn₂ hn₃ := by
  simp only [toE, Category.assoc]
  exact X.toCycles_πE_d f₁ f₂ f₃ f₄ f₅ f₁₂ h₁₂ f₃₄ h₃₄ n₀ n₁ n₂ n₃ hn₁ hn₂ hn₃

/-- *The differentials, dually.* The differential
$`d : E^{n_1}(f_3, f_4, f_5) \longrightarrow E^{n_2}(f_1, f_2, f_3)` followed by
$`\operatorname{fromE} : E^{n_2}(f_1, f_2, f_3) \longrightarrow H^{n_2}(f_2 \gg f_3)` is
{forward}`CategoryTheory.Abelian.SpectralObject.fromE` of $`X` followed by the connecting map
$`\delta : H^{n_1}(f_4 \gg f_5) \longrightarrow H^{n_2}(f_2 \gg f_3)` of {lean}`X`. -/
@[reassoc]
lemma d_fromE (hn₁ : n₀ + 1 = n₁ := by lia) (hn₂ : n₁ + 1 = n₂ := by lia)
    (hn₃ : n₂ + 1 = n₃ := by lia) :
    X.d f₁ f₂ f₃ f₄ f₅ n₀ n₁ n₂ n₃ hn₁ hn₂ hn₃ ≫ X.fromE f₁ f₂ f₃ f₂₃ h₂₃ n₁ n₂ n₃ hn₂ hn₃ =
      X.fromE f₃ f₄ f₅ f₄₅ h₄₅ n₀ n₁ n₂ hn₁ hn₂ ≫ X.δ f₂₃ f₄₅ n₁ n₂ hn₂ := by
  simp only [fromE, Category.assoc]
  exact X.d_ιE_fromOpcycles f₁ f₂ f₃ f₄ f₅ f₂₃ h₂₃ _ rfl f₄₅ h₄₅ n₀ n₁ n₂ n₃ hn₁ hn₂ hn₃

end

section SpectralSequence

variable {ι κ : Type*} [Preorder ι] (X : SpectralObject C ι)
  {c : ℤ → ComplexShape κ} {r₀ : ℤ} (data : SpectralSequenceDataCore ι c r₀)
  [X.HasSpectralSequence data]

/-- *The objects of the pages of the spectral sequence as images.* On page {lean}`r`, the object at
{lean}`pq` is the image of the map $`H^n(i_0 \le i_2) \longrightarrow H^n(i_1 \le i_3)`, where
$`i_0 \le i_1 \le i_2 \le i_3` are the indices {lean}`data.i₀ r pq ≤ data.i₁ pq`,
{lean}`data.i₁ pq ≤ data.i₂ pq`, {lean}`data.i₂ pq ≤ data.i₃ r pq` of {lean}`pq` and
{lean}`n = data.deg pq`.
-/
noncomputable def spectralSequencePageXIsoImage (r : ℤ) (hr : r₀ ≤ r) (pq : κ)
    (i₀ i₁ i₂ i₃ : ι) (h₀ : i₀ = data.i₀ r pq) (h₁ : i₁ = data.i₁ pq) (h₂ : i₂ = data.i₂ pq)
    (h₃ : i₃ = data.i₃ r pq) (n : ℤ) (hn : n = data.deg pq) :
    ((X.spectralSequence data).page r).X pq ≅
      Limits.image ((X.H n).map
        (twoδ₁Toδ₀ (homOfLE (data.le₀₁' r hr pq h₀ h₁)) (homOfLE (data.le₁₂' pq h₁ h₂))
            (homOfLE ((data.le₀₁' r hr pq h₀ h₁).trans (data.le₁₂' pq h₁ h₂))) rfl ≫
          twoδ₂Toδ₁ (homOfLE (data.le₁₂' pq h₁ h₂)) (homOfLE (data.le₂₃' r hr pq h₂ h₃))
            (homOfLE ((data.le₁₂' pq h₁ h₂).trans (data.le₂₃' r hr pq h₂ h₃))) rfl)) :=
  X.spectralSequencePageXIso data r hr pq i₀ i₁ i₂ i₃ h₀ h₁ h₂ h₃ (n - 1) n (n + 1) hn ≪≫
    X.EIsoImage _ _ _ _ rfl _ rfl (n - 1) n (n + 1)

/-- The isomorphism {name}`spectralSequencePageXIsoImage` is the identification of the page object
with $`E^n(i_0 \le i_1 \le i_2 \le i_3)` followed by {name}`EIsoImage`. -/
lemma spectralSequencePageXIsoImage_hom (r : ℤ) (hr : r₀ ≤ r) (pq : κ)
    (i₀ i₁ i₂ i₃ : ι) (h₀ : i₀ = data.i₀ r pq) (h₁ : i₁ = data.i₁ pq) (h₂ : i₂ = data.i₂ pq)
    (h₃ : i₃ = data.i₃ r pq) (n : ℤ) (hn : n = data.deg pq) :
    (X.spectralSequencePageXIsoImage data r hr pq i₀ i₁ i₂ i₃ h₀ h₁ h₂ h₃ n hn).hom =
      (X.spectralSequencePageXIso data r hr pq i₀ i₁ i₂ i₃ h₀ h₁ h₂ h₃ (n - 1) n (n + 1) hn).hom ≫
        (X.EIsoImage _ _ _ _ rfl _ rfl (n - 1) n (n + 1)).hom :=
  (rfl)

/-- *The differentials of the pages of the spectral sequence on representatives.* Let
{lean}`(c r).Rel pq pq'` and let $`i_0 \le \cdots \le i_5` be the indices with
$`i_2 \le i_3 \le i_4 \le i_5` those of {lean}`pq` and $`i_0 \le i_1 \le i_2 \le i_3` those of
{lean}`pq'` on page {lean}`r`. The differential from {lean}`pq` to {lean}`pq'` sends the element
represented by $`x \in H^n(i_2 \le i_4)` to the element represented by the image
$`\delta x \in H^{n+1}(i_0 \le i_2)` of $`x` under the connecting map of {lean}`X`. -/
@[reassoc]
lemma toE_spectralSequence_page_d (r : ℤ) (hr : r₀ ≤ r) (pq pq' : κ) (hpq : (c r).Rel pq pq')
    {i₀ i₁ i₂ i₃ i₄ i₅ : ι} (f₁ : i₀ ⟶ i₁) (f₂ : i₁ ⟶ i₂) (f₃ : i₂ ⟶ i₃)
    (f₄ : i₃ ⟶ i₄) (f₅ : i₄ ⟶ i₅) (f₁₂ : i₀ ⟶ i₂) (f₃₄ : i₂ ⟶ i₄)
    (h₀ : i₀ = data.i₀ r pq') (h₁ : i₁ = data.i₁ pq') (h₂ : i₂ = data.i₀ r pq)
    (h₃ : i₃ = data.i₁ pq) (h₄ : i₄ = data.i₂ pq) (h₅ : i₅ = data.i₃ r pq)
    (n₀ n₁ n₂ n₃ : ℤ) (hn₁' : n₁ = data.deg pq) (hn₁ : n₀ + 1 = n₁ := by lia)
    (hn₂ : n₁ + 1 = n₂ := by lia) (hn₃ : n₂ + 1 = n₃ := by lia) :
    X.toE f₃ f₄ f₅ f₃₄ (Subsingleton.elim _ _) n₀ n₁ n₂ hn₁ hn₂ ≫
        (X.spectralSequencePageXIso data r hr _ _ _ _ _ h₂ h₃ h₄ h₅ _ _ _ hn₁').inv ≫
        ((X.spectralSequence data).page r).d pq pq' =
      X.δ f₁₂ f₃₄ n₁ n₂ hn₂ ≫ X.toE f₁ f₂ f₃ f₁₂ (Subsingleton.elim _ _) n₁ n₂ n₃ hn₂ hn₃ ≫
        (X.spectralSequencePageXIso data r hr _ _ _ _ _ h₀ h₁
          (by rw [h₂, ← data.hc₀₂ r pq pq' hpq]) (by rw [h₃, data.hc₁₃ r pq pq' hpq]) _ _ _
            (by simpa only [← hn₂, hn₁'] using data.hc r pq pq' hpq)).inv := by
  -- Morphisms in a preorder are unique; we replace `f₃`, `f₄`, `f₅` by the morphisms in the
  -- identification of the page object at `pq`, so that the identification cancels syntactically.
  obtain rfl : f₃ = homOfLE (data.le₀₁' r hr pq h₂ h₃) := Subsingleton.elim _ _
  obtain rfl : f₄ = homOfLE (data.le₁₂' pq h₃ h₄) := Subsingleton.elim _ _
  obtain rfl : f₅ = homOfLE (data.le₂₃' r hr pq h₄ h₅) := Subsingleton.elim _ _
  rw [X.spectralSequence_page_d_eq data r hr pq pq' hpq f₁ f₂
    (homOfLE (data.le₀₁' r hr pq h₂ h₃)) (homOfLE (data.le₁₂' pq h₃ h₄))
    (homOfLE (data.le₂₃' r hr pq h₄ h₅)) h₀ h₁ h₂ h₃ h₄ h₅ n₀ n₁ n₂ n₃ hn₁' hn₁ hn₂ hn₃,
    Iso.inv_hom_id_assoc]
  exact X.toE_d_assoc f₁ f₂ _ _ _ f₁₂ _ f₃₄ _ n₀ n₁ n₂ n₃ hn₁ hn₂ hn₃ _

/-- *The differentials of the pages of the spectral sequence, dually.* With the indices of
{name}`toE_spectralSequence_page_d`, the differential from {lean}`pq` to {lean}`pq'` followed by
$`\operatorname{fromE} : E^{n+1}(i_0 \le i_1 \le i_2 \le i_3) \to H^{n+1}(i_1 \le i_3)` is
{forward}`CategoryTheory.Abelian.SpectralObject.fromE` of $`X` followed by the connecting map
$`\delta : H^n(i_3 \le i_5) \longrightarrow H^{n+1}(i_1 \le i_3)` of {lean}`X`. -/
@[reassoc]
lemma spectralSequence_page_d_fromE (r : ℤ) (hr : r₀ ≤ r) (pq pq' : κ)
    (hpq : (c r).Rel pq pq') {i₀ i₁ i₂ i₃ i₄ i₅ : ι} (f₁ : i₀ ⟶ i₁) (f₂ : i₁ ⟶ i₂)
    (f₃ : i₂ ⟶ i₃) (f₄ : i₃ ⟶ i₄) (f₅ : i₄ ⟶ i₅) (f₂₃ : i₁ ⟶ i₃) (f₄₅ : i₃ ⟶ i₅)
    (h₀ : i₀ = data.i₀ r pq') (h₁ : i₁ = data.i₁ pq') (h₂ : i₂ = data.i₀ r pq)
    (h₃ : i₃ = data.i₁ pq) (h₄ : i₄ = data.i₂ pq) (h₅ : i₅ = data.i₃ r pq)
    (n₀ n₁ n₂ n₃ : ℤ) (hn₁' : n₁ = data.deg pq) (hn₁ : n₀ + 1 = n₁ := by lia)
    (hn₂ : n₁ + 1 = n₂ := by lia) (hn₃ : n₂ + 1 = n₃ := by lia) :
    ((X.spectralSequence data).page r).d pq pq' ≫
        (X.spectralSequencePageXIso data r hr _ _ _ _ _ h₀ h₁
          (by rw [h₂, ← data.hc₀₂ r pq pq' hpq]) (by rw [h₃, data.hc₁₃ r pq pq' hpq]) _ _ _
            (by simpa only [← hn₂, hn₁'] using data.hc r pq pq' hpq)).hom ≫
        X.fromE f₁ f₂ f₃ f₂₃ (Subsingleton.elim _ _) n₁ n₂ n₃ hn₂ hn₃ =
      (X.spectralSequencePageXIso data r hr _ _ _ _ _ h₂ h₃ h₄ h₅ _ _ _ hn₁').hom ≫
        X.fromE f₃ f₄ f₅ f₄₅ (Subsingleton.elim _ _) n₀ n₁ n₂ hn₁ hn₂ ≫
          X.δ f₂₃ f₄₅ n₁ n₂ hn₂ := by
  -- As in `toE_spectralSequence_page_d`, we replace `f₁`, …, `f₅` by the morphisms in the
  -- identifications of the page objects at `pq'` and `pq`, so that the identification at `pq'`
  -- cancels syntactically.
  obtain rfl : f₁ = homOfLE (data.le₀₁' r hr pq' h₀ h₁) := Subsingleton.elim _ _
  obtain rfl : f₂ = homOfLE (data.le₁₂' pq' h₁ (by rw [h₂, ← data.hc₀₂ r pq pq' hpq])) :=
    Subsingleton.elim _ _
  obtain rfl : f₃ = homOfLE (data.le₀₁' r hr pq h₂ h₃) := Subsingleton.elim _ _
  obtain rfl : f₄ = homOfLE (data.le₁₂' pq h₃ h₄) := Subsingleton.elim _ _
  obtain rfl : f₅ = homOfLE (data.le₂₃' r hr pq h₄ h₅) := Subsingleton.elim _ _
  rw [X.spectralSequence_page_d_eq data r hr pq pq' hpq _ _
    (homOfLE (data.le₀₁' r hr pq h₂ h₃)) (homOfLE (data.le₁₂' pq h₃ h₄))
    (homOfLE (data.le₂₃' r hr pq h₄ h₅)) h₀ h₁ h₂ h₃ h₄ h₅ n₀ n₁ n₂ n₃ hn₁' hn₁ hn₂ hn₃,
    Category.assoc, Category.assoc, Iso.inv_hom_id_assoc]
  exact congrArg _ (X.d_fromE _ _ _ _ _ f₂₃ _ f₄₅ _ n₀ n₁ n₂ n₃ hn₁ hn₂ hn₃)

end SpectralSequence

end CategoryTheory.Abelian.SpectralObject
