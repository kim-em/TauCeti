/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Adjunction.Basic
public import TauCeti.CategoryTheory.Bicategory.Basic
public import TauCeti.CategoryTheory.Bicategory.Biequivalence
public import TauCeti.CategoryTheory.Bicategory.FunctorBicategory.Precomp

import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Adjunction
import scripts.DocRoles

set_option doc.verso true

/-!
# The biequivalence of families induced by an equivalence of indexing categories

For a bicategory $`B` and a functor $`f \colon \Gamma \to \Lambda`, the pseudofunctor
{name}`CategoryTheory.Pseudofunctor.precomp` of $`B` and $`f`, from
$`\operatorname{LocallyDiscrete}(\Lambda) \Rightarrow_{\mathrm{ps}} B` to
$`\operatorname{LocallyDiscrete}(\Gamma) \Rightarrow_{\mathrm{ps}} B`, pulls families of objects
of $`B` indexed by $`\Lambda` back to $`\Gamma`. This file shows that pulling back is
pseudofunctorial in $`f`, and deduces that an equivalence $`e \colon \Gamma \simeq \Lambda` induces
a biequivalence ({name}`TauCeti.Biequivalence`)

{forward}`CategoryTheory.Pseudofunctor.precompBiequivalence` of $`B` and $`e`, between
$`\operatorname{LocallyDiscrete}(\Gamma) \Rightarrow_{\mathrm{ps}} B` and
$`\operatorname{LocallyDiscrete}(\Lambda) \Rightarrow_{\mathrm{ps}} B`,

whose pseudofunctors pull back along {name}`CategoryTheory.Equivalence.inverse` of $`e` and
{name}`CategoryTheory.Equivalence.functor` of $`e`. For
{forward_lean (ns := CategoryTheory.Pseudofunctor)}`B = Cat` this transports families of categories,
with their transport functors and all coherence data, along an equivalence of parameter groupoids.
Applied to {name}`CategoryTheory.Equivalence.prod` of $`e` and
{name}`CategoryTheory.Equivalence.refl`, it relates pseudofunctors on
$`\Gamma \times \operatorname{SingleObj}(H)` and on $`\Lambda \times \operatorname{SingleObj}(H)`,
the joint pseudofunctors of equivariant families of categories.

Pulling a family $`F` back along $`𝟭 \Gamma` gives a pseudofunctor with the same objects,
$`1`-morphisms and $`2`-morphisms as $`F`, but with unit and composition comparisons that are equal
to those of $`F` only after a computation. The strong transformations
{name}`CategoryTheory.Pseudofunctor.pullbackIdHom` of $`F` and
{name}`CategoryTheory.Pseudofunctor.pullbackIdInv` of $`F` between the two have identity components;
so do {name}`CategoryTheory.Pseudofunctor.pullbackCompHom` and
{name}`CategoryTheory.Pseudofunctor.pullbackCompInv` of $`f`, $`g` and $`F` between the
pullbacks along $`f \ggg g` and along $`g` then $`f`. They are natural in $`F`, giving the adjoint
equivalences

* {forward}`CategoryTheory.Pseudofunctor.precompIdEquiv` of $`B` and $`\Gamma`, between
  $`\operatorname{precomp}_B(𝟭 \Gamma)` and the identity pseudofunctor,
* {forward}`CategoryTheory.Pseudofunctor.precompCompEquiv` of $`B`, $`f` and $`g`, between
  $`\operatorname{precomp}_B(f \ggg g)` and the composite
  $`\operatorname{precomp}_B(f) \circ \operatorname{precomp}_B(g)` (pull back along $`g`, then
  along $`f`),

in bicategories of pseudofunctors. With the equivalences that
{name}`CategoryTheory.Pseudofunctor.precompNatIso` gives from
{name}`CategoryTheory.Equivalence.unitIso` and {name}`CategoryTheory.Equivalence.counitIso` of $`e`,
they assemble into the unit and counit of
{forward (full := CategoryTheory.Pseudofunctor.precompBiequivalence)}`precompBiequivalence`.

## Main definitions

* {forward}`CategoryTheory.Pseudofunctor.precompIdEquiv`: pulling back along the identity functor is
  equivalent to the identity pseudofunctor;
* {forward}`CategoryTheory.Pseudofunctor.precompCompEquiv`: pulling back along a composite functor
  is equivalent to the composite of the pullbacks;
* {forward}`CategoryTheory.Pseudofunctor.precompBiequivalence`: the biequivalence induced by an
  equivalence of indexing categories.

## References

* Niles Johnson and Donald Yau, _2-Dimensional Categories_, Oxford University Press (2021),
  [arXiv:2002.06055](https://arxiv.org/abs/2002.06055): pseudofunctors, strong
  transformations, modifications and biequivalences.
* Edward Frenkel,
  [Langlands Correspondence for Loop Groups](https://math.berkeley.edu/~frenkel/loop.pdf),
  Cambridge Studies in Advanced Mathematics 103 (2007): families of local categories over the
  groupoid of local Langlands parameters, and their descent to local systems.
-/

public section

namespace CategoryTheory.Pseudofunctor

open Bicategory StrongTrans

universe w₃ v₃ u₃ v₂ u₂ v₁ u₁ v₄ u₄

variable {B : Type u₃} [Bicategory.{w₃, v₃} B] {Γ : Type u₁} [Category.{v₁} Γ]
  {Λ : Type u₂} [Category.{v₂} Λ] {Λ' : Type u₄} [Category.{v₄} Λ']

/-! ### Pulling back along the identity functor -/

variable (B Γ) in
/-- The strong transformation {lean}`precomp B (𝟭 Γ).toPseudofunctor ⟶ Pseudofunctor.id _` with
components {name}`CategoryTheory.Pseudofunctor.pullbackIdHom` of $`F`. Its naturality isomorphisms
are given by the unitors. -/
-- The body is exposed so that the components of the unit and counit of `precompIdEquiv`, whose
-- types mention the components of this transformation, can be stated.
@[expose] def precompIdHom :
    precomp B (𝟭 Γ).toPseudofunctor ⟶ Pseudofunctor.id (LocallyDiscrete Γ ⥤ᵖ B) where
  app F := pullbackIdHom F
  naturality {F G} η := isoMk (fun x => ρ_ (η.app x) ≪≫ (λ_ (η.app x)).symm)
    (fun φ => rightUnitor_trans_leftUnitor_symm_naturality_whisker _ _ _ _
      (η.naturality φ).hom)
  naturality_naturality Θ := by
    ext x
    exact rightUnitor_trans_leftUnitor_symm_naturality (Θ.as.app x)
  naturality_id F := by
    ext x
    exact rightUnitor_trans_leftUnitor_symm_naturality_id _ _ rfl
      (whiskerLeftId_hom_as_app _ _ _)
  naturality_comp η θ := by
    ext x
    exact rightUnitor_trans_leftUnitor_symm_naturality_comp _ _ _ _ rfl
      (whiskerLeftComp_hom_as_app _ _ _ _)

@[simp]
lemma precompIdHom_app (F : LocallyDiscrete Γ ⥤ᵖ B) :
    (precompIdHom B Γ).app F = F.pullbackIdHom :=
  (rfl)

@[simp]
lemma precompIdHom_naturality_hom_as_app {F G : LocallyDiscrete Γ ⥤ᵖ B} (η : F ⟶ G)
    (x : LocallyDiscrete Γ) :
    ((precompIdHom B Γ).naturality η).hom.as.app x = (ρ_ (η.app x)).hom ≫ (λ_ (η.app x)).inv :=
  (rfl)

@[simp]
lemma precompIdHom_naturality_inv_as_app {F G : LocallyDiscrete Γ ⥤ᵖ B} (η : F ⟶ G)
    (x : LocallyDiscrete Γ) :
    ((precompIdHom B Γ).naturality η).inv.as.app x = (λ_ (η.app x)).hom ≫ (ρ_ (η.app x)).inv :=
  (rfl)

variable (B Γ) in
/-- The strong transformation {lean}`Pseudofunctor.id _ ⟶ precomp B (𝟭 Γ).toPseudofunctor` with
components {name}`CategoryTheory.Pseudofunctor.pullbackIdInv` of $`F`. Its naturality isomorphisms
are given by the unitors. -/
-- The body is exposed so that the components of the unit and counit of `precompIdEquiv`, whose
-- types mention the components of this transformation, can be stated.
@[expose] def precompIdInv :
    Pseudofunctor.id (LocallyDiscrete Γ ⥤ᵖ B) ⟶ precomp B (𝟭 Γ).toPseudofunctor where
  app F := pullbackIdInv F
  naturality {F G} η := isoMk (fun x => ρ_ (η.app x) ≪≫ (λ_ (η.app x)).symm)
    (fun φ => rightUnitor_trans_leftUnitor_symm_naturality_whisker _ _ _ _
      (η.naturality φ).hom)
  naturality_naturality Θ := by
    ext x
    exact rightUnitor_trans_leftUnitor_symm_naturality (Θ.as.app x)
  naturality_id F := by
    ext x
    exact rightUnitor_trans_leftUnitor_symm_naturality_id _ _
      (whiskerLeftId_hom_as_app _ _ _) rfl
  naturality_comp η θ := by
    ext x
    exact rightUnitor_trans_leftUnitor_symm_naturality_comp _ _ _ _
      (whiskerLeftComp_hom_as_app _ _ _ _) rfl

@[simp]
lemma precompIdInv_app (F : LocallyDiscrete Γ ⥤ᵖ B) :
    (precompIdInv B Γ).app F = F.pullbackIdInv :=
  (rfl)

@[simp]
lemma precompIdInv_naturality_hom_as_app {F G : LocallyDiscrete Γ ⥤ᵖ B} (η : F ⟶ G)
    (x : LocallyDiscrete Γ) :
    ((precompIdInv B Γ).naturality η).hom.as.app x = (ρ_ (η.app x)).hom ≫ (λ_ (η.app x)).inv :=
  (rfl)

@[simp]
lemma precompIdInv_naturality_inv_as_app {F G : LocallyDiscrete Γ ⥤ᵖ B} (η : F ⟶ G)
    (x : LocallyDiscrete Γ) :
    ((precompIdInv B Γ).naturality η).inv.as.app x = (λ_ (η.app x)).hom ≫ (ρ_ (η.app x)).inv :=
  (rfl)

variable (B Γ) in
/-- Pulling back along the identity functor is equivalent to the identity pseudofunctor of the
bicategory of families indexed by {lean}`Γ`, through {name}`precompIdHom` and {name}`precompIdInv`.
The unit and counit at $`F` and $`x` are the inverse and forward left unitor of
$`\mathbb{1}_{F(x)}`, respectively. -/
-- The body is exposed so that the types of the components of its unit and counit, which
-- mention its `1`-morphisms, can be computed.
@[expose] def precompIdEquiv :
    Bicategory.Equivalence (precomp B (𝟭 Γ).toPseudofunctor)
      (Pseudofunctor.id (LocallyDiscrete Γ ⥤ᵖ B)) where
  hom := precompIdHom B Γ
  inv := precompIdInv B Γ
  unit := StrongTrans.isoMk (fun (F : LocallyDiscrete Γ ⥤ᵖ B) ↦
    StrongTrans.isoMk (fun (x : LocallyDiscrete Γ) ↦ (λ_ (𝟙 (F.obj x))).symm)
      (fun φ ↦ rightUnitor_trans_leftUnitor_symm_naturality_leftUnitor_inv _))
    (fun η ↦ by
      ext x
      exact rightUnitor_trans_leftUnitor_symm_naturality_leftUnitor_inv (η.app x))
  counit := StrongTrans.isoMk (fun (F : LocallyDiscrete Γ ⥤ᵖ B) ↦
    StrongTrans.isoMk (fun (x : LocallyDiscrete Γ) ↦ λ_ (𝟙 (F.obj x)))
      (fun φ ↦ rightUnitor_trans_leftUnitor_symm_naturality_leftUnitor _))
    (fun η ↦ by
      ext x
      exact rightUnitor_trans_leftUnitor_symm_naturality_leftUnitor (η.app x))
  left_triangle := by
    apply Iso.ext
    apply (left_triangle_iff_components _ _).mpr
    intro F
    apply (left_triangle_iff_components _ _).mpr
    intro x
    -- Both modifications evaluate at F and x to the left unitors of the identity on F.obj x.
    let X := F.obj x
    change leftZigzag (λ_ (𝟙 X)).inv (λ_ (𝟙 X)).hom = _
    rw [unitors_inv_equal, unitors_equal]
    exact (Bicategory.Adjunction.id X).left_triangle

@[simp]
lemma precompIdEquiv_hom : (precompIdEquiv B Γ).hom = precompIdHom B Γ :=
  (rfl)

@[simp]
lemma precompIdEquiv_inv : (precompIdEquiv B Γ).inv = precompIdInv B Γ :=
  (rfl)

@[simp]
lemma precompIdEquiv_unit_hom_as_app_as_app (F : LocallyDiscrete Γ ⥤ᵖ B) (x : LocallyDiscrete Γ) :
    (((precompIdEquiv B Γ).unit.hom.as.app F).as.app x) = (λ_ (𝟙 (F.obj x))).inv :=
  (rfl)

@[simp]
lemma precompIdEquiv_unit_inv_as_app_as_app (F : LocallyDiscrete Γ ⥤ᵖ B) (x : LocallyDiscrete Γ) :
    (((precompIdEquiv B Γ).unit.inv.as.app F).as.app x) = (λ_ (𝟙 (F.obj x))).hom :=
  (rfl)

@[simp]
lemma precompIdEquiv_counit_hom_as_app_as_app (F : LocallyDiscrete Γ ⥤ᵖ B) (x : LocallyDiscrete Γ) :
    (((precompIdEquiv B Γ).counit.hom.as.app F).as.app x) = (λ_ (𝟙 (F.obj x))).hom :=
  (rfl)

@[simp]
lemma precompIdEquiv_counit_inv_as_app_as_app (F : LocallyDiscrete Γ ⥤ᵖ B) (x : LocallyDiscrete Γ) :
    (((precompIdEquiv B Γ).counit.inv.as.app F).as.app x) = (λ_ (𝟙 (F.obj x))).inv :=
  (rfl)

/-! ### Pulling back along a composite functor -/

-- The unit and composition comparisons of the composite of two precomposition pseudofunctors
-- have identity components.
private lemma precomp_comp_mapId_hom_as_app (f : Γ ⥤ Λ) (g : Λ ⥤ Λ')
    (F : LocallyDiscrete Λ' ⥤ᵖ B) (x : LocallyDiscrete Γ) :
    (((precomp B g.toPseudofunctor).comp (precomp B f.toPseudofunctor)).mapId F).hom.as.app x =
      𝟙 _ :=
  -- The component is `𝟙 _ ≫ 𝟙 _`, the components of the two whiskered unit comparisons.
  (congrArg₂ (· ≫ ·) (whiskerLeftId_hom_as_app g.toPseudofunctor F (f.toPseudofunctor.obj x))
    (whiskerLeftId_hom_as_app f.toPseudofunctor (g.toPseudofunctor.comp F) x)).trans
      (Category.comp_id _)

private lemma precomp_comp_mapComp_hom_as_app (f : Γ ⥤ Λ) (g : Λ ⥤ Λ')
    {F G H : LocallyDiscrete Λ' ⥤ᵖ B} (η : F ⟶ G) (θ : G ⟶ H) (x : LocallyDiscrete Γ) :
    (((precomp B g.toPseudofunctor).comp (precomp B f.toPseudofunctor)).mapComp η θ).hom.as.app
      x = 𝟙 _ :=
  -- The component is `𝟙 _ ≫ 𝟙 _`, the components of the two whiskered composition comparisons.
  (congrArg₂ (· ≫ ·)
    (whiskerLeftComp_hom_as_app g.toPseudofunctor η θ (f.toPseudofunctor.obj x))
    (whiskerLeftComp_hom_as_app f.toPseudofunctor (g.toPseudofunctor.whiskerLeft η)
      (g.toPseudofunctor.whiskerLeft θ) x)).trans (Category.comp_id _)

variable (B) in
/-- The strong transformation from pulling back along {lean}`f ⋙ g` to the composite of pulling back
along {lean}`g` and along {lean}`f`, with components
{name}`CategoryTheory.Pseudofunctor.pullbackCompHom` of $`F`, $`f` and $`g`. Its naturality
isomorphisms are given by the unitors. -/
-- The body is exposed so that the components of the unit and counit of `precompCompEquiv`, whose
-- types mention the components of this transformation, can be stated.
@[expose] def precompCompHom (f : Γ ⥤ Λ) (g : Λ ⥤ Λ') :
    precomp B (f ⋙ g).toPseudofunctor ⟶
      (precomp B g.toPseudofunctor).comp (precomp B f.toPseudofunctor) where
  app F := pullbackCompHom f g F
  naturality {F G} η := isoMk (fun x => ρ_ (η.app ⟨g.obj (f.obj x.as)⟩) ≪≫ (λ_ _).symm)
    (fun φ => rightUnitor_trans_leftUnitor_symm_naturality_whisker _ _ _ _
      (η.naturality _).hom)
  naturality_naturality Θ := by
    ext x
    exact rightUnitor_trans_leftUnitor_symm_naturality (Θ.as.app _)
  naturality_id F := by
    ext x
    exact rightUnitor_trans_leftUnitor_symm_naturality_id _ _
      (precomp_comp_mapId_hom_as_app f g F x)
      (whiskerLeftId_hom_as_app _ _ _)
  naturality_comp η θ := by
    ext x
    exact rightUnitor_trans_leftUnitor_symm_naturality_comp _ _ _ _
      (precomp_comp_mapComp_hom_as_app f g η θ x)
      (whiskerLeftComp_hom_as_app _ _ _ _)

@[simp]
lemma precompCompHom_app (f : Γ ⥤ Λ) (g : Λ ⥤ Λ') (F : LocallyDiscrete Λ' ⥤ᵖ B) :
    (precompCompHom B f g).app F = F.pullbackCompHom f g :=
  (rfl)

@[simp]
lemma precompCompHom_naturality_hom_as_app (f : Γ ⥤ Λ) (g : Λ ⥤ Λ')
    {F G : LocallyDiscrete Λ' ⥤ᵖ B} (η : F ⟶ G) (x : LocallyDiscrete Γ) :
    ((precompCompHom B f g).naturality η).hom.as.app x =
      (ρ_ (η.app ⟨g.obj (f.obj x.as)⟩)).hom ≫ (λ_ (η.app ⟨g.obj (f.obj x.as)⟩)).inv :=
  (rfl)

@[simp]
lemma precompCompHom_naturality_inv_as_app (f : Γ ⥤ Λ) (g : Λ ⥤ Λ')
    {F G : LocallyDiscrete Λ' ⥤ᵖ B} (η : F ⟶ G) (x : LocallyDiscrete Γ) :
    ((precompCompHom B f g).naturality η).inv.as.app x =
      (λ_ (η.app ⟨g.obj (f.obj x.as)⟩)).hom ≫ (ρ_ (η.app ⟨g.obj (f.obj x.as)⟩)).inv :=
  (rfl)

variable (B) in
/-- The strong transformation from the composite of pulling back along {lean}`g` and along {lean}`f`
to pulling back along {lean}`f ⋙ g`, with components
{name}`CategoryTheory.Pseudofunctor.pullbackCompInv` of $`F`, $`f` and $`g`. Its naturality
isomorphisms are given by the unitors. -/
-- The body is exposed so that the components of the unit and counit of `precompCompEquiv`, whose
-- types mention the components of this transformation, can be stated.
@[expose] def precompCompInv (f : Γ ⥤ Λ) (g : Λ ⥤ Λ') :
    (precomp B g.toPseudofunctor).comp (precomp B f.toPseudofunctor) ⟶
      precomp B (f ⋙ g).toPseudofunctor where
  app F := pullbackCompInv f g F
  naturality {F G} η := isoMk (fun x => ρ_ (η.app ⟨g.obj (f.obj x.as)⟩) ≪≫ (λ_ _).symm)
    (fun φ => rightUnitor_trans_leftUnitor_symm_naturality_whisker _ _ _ _
      (η.naturality _).hom)
  naturality_naturality Θ := by
    ext x
    exact rightUnitor_trans_leftUnitor_symm_naturality (Θ.as.app _)
  naturality_id F := by
    ext x
    exact rightUnitor_trans_leftUnitor_symm_naturality_id _ _
      (whiskerLeftId_hom_as_app _ _ _)
      (precomp_comp_mapId_hom_as_app f g F x)
  naturality_comp η θ := by
    ext x
    exact rightUnitor_trans_leftUnitor_symm_naturality_comp _ _ _ _
      (whiskerLeftComp_hom_as_app _ _ _ _)
      (precomp_comp_mapComp_hom_as_app f g η θ x)

@[simp]
lemma precompCompInv_app (f : Γ ⥤ Λ) (g : Λ ⥤ Λ') (F : LocallyDiscrete Λ' ⥤ᵖ B) :
    (precompCompInv B f g).app F = F.pullbackCompInv f g :=
  (rfl)

@[simp]
lemma precompCompInv_naturality_hom_as_app (f : Γ ⥤ Λ) (g : Λ ⥤ Λ')
    {F G : LocallyDiscrete Λ' ⥤ᵖ B} (η : F ⟶ G) (x : LocallyDiscrete Γ) :
    ((precompCompInv B f g).naturality η).hom.as.app x =
      (ρ_ (η.app ⟨g.obj (f.obj x.as)⟩)).hom ≫ (λ_ (η.app ⟨g.obj (f.obj x.as)⟩)).inv :=
  (rfl)

@[simp]
lemma precompCompInv_naturality_inv_as_app (f : Γ ⥤ Λ) (g : Λ ⥤ Λ')
    {F G : LocallyDiscrete Λ' ⥤ᵖ B} (η : F ⟶ G) (x : LocallyDiscrete Γ) :
    ((precompCompInv B f g).naturality η).inv.as.app x =
      (λ_ (η.app ⟨g.obj (f.obj x.as)⟩)).hom ≫ (ρ_ (η.app ⟨g.obj (f.obj x.as)⟩)).inv :=
  (rfl)

variable (B) in
/-- Pulling back along a composite functor {lean}`f ⋙ g` is equivalent to pulling back along
{lean}`g` and then along {lean}`f`, through {name}`precompCompHom` and {name}`precompCompInv`. The
unit and counit at $`F` are those of $`\operatorname{pullbackCompEquiv}(f, g, F)`. -/
-- The body is exposed so that the types of the components of its unit and counit, which
-- mention its `1`-morphisms, can be computed.
@[expose] def precompCompEquiv (f : Γ ⥤ Λ) (g : Λ ⥤ Λ') :
    Bicategory.Equivalence (precomp B (f ⋙ g).toPseudofunctor)
      ((precomp B g.toPseudofunctor).comp (precomp B f.toPseudofunctor)) where
  hom := precompCompHom B f g
  inv := precompCompInv B f g
  unit := StrongTrans.isoMk (fun (F : LocallyDiscrete Λ' ⥤ᵖ B) ↦ (pullbackCompEquiv f g F).unit)
    (fun η ↦ by
      ext x
      exact rightUnitor_trans_leftUnitor_symm_naturality_leftUnitor_inv (η.app _))
  counit := StrongTrans.isoMk (fun (F : LocallyDiscrete Λ' ⥤ᵖ B) ↦ (pullbackCompEquiv f g F).counit)
    (fun η ↦ by
      ext x
      exact rightUnitor_trans_leftUnitor_symm_naturality_leftUnitor (η.app _))
  left_triangle := by
    apply Iso.ext
    apply (left_triangle_iff_components _ _).mpr
    exact fun F ↦ (pullbackCompEquiv f g F).left_triangle_hom

@[simp]
lemma precompCompEquiv_hom (f : Γ ⥤ Λ) (g : Λ ⥤ Λ') :
    (precompCompEquiv B f g).hom = precompCompHom B f g :=
  (rfl)

@[simp]
lemma precompCompEquiv_inv (f : Γ ⥤ Λ) (g : Λ ⥤ Λ') :
    (precompCompEquiv B f g).inv = precompCompInv B f g :=
  (rfl)

@[simp]
lemma precompCompEquiv_unit_hom_as_app_as_app (f : Γ ⥤ Λ) (g : Λ ⥤ Λ')
    (F : LocallyDiscrete Λ' ⥤ᵖ B) (x : LocallyDiscrete Γ) :
    (((precompCompEquiv B f g).unit.hom.as.app F).as.app x) =
      (λ_ (𝟙 (F.obj ⟨g.obj (f.obj x.as)⟩))).inv :=
  (rfl)

@[simp]
lemma precompCompEquiv_unit_inv_as_app_as_app (f : Γ ⥤ Λ) (g : Λ ⥤ Λ')
    (F : LocallyDiscrete Λ' ⥤ᵖ B) (x : LocallyDiscrete Γ) :
    (((precompCompEquiv B f g).unit.inv.as.app F).as.app x) =
      (λ_ (𝟙 (F.obj ⟨g.obj (f.obj x.as)⟩))).hom :=
  (rfl)

@[simp]
lemma precompCompEquiv_counit_hom_as_app_as_app (f : Γ ⥤ Λ) (g : Λ ⥤ Λ')
    (F : LocallyDiscrete Λ' ⥤ᵖ B) (x : LocallyDiscrete Γ) :
    (((precompCompEquiv B f g).counit.hom.as.app F).as.app x) =
      (λ_ (𝟙 (F.obj ⟨g.obj (f.obj x.as)⟩))).hom :=
  (rfl)

@[simp]
lemma precompCompEquiv_counit_inv_as_app_as_app (f : Γ ⥤ Λ) (g : Λ ⥤ Λ')
    (F : LocallyDiscrete Λ' ⥤ᵖ B) (x : LocallyDiscrete Γ) :
    (((precompCompEquiv B f g).counit.inv.as.app F).as.app x) =
      (λ_ (𝟙 (F.obj ⟨g.obj (f.obj x.as)⟩))).inv :=
  (rfl)

/-! ### The biequivalence induced by an equivalence of indexing categories -/

variable (B) in
/-- An equivalence {lean}`e : Γ ≌ Λ` induces a biequivalence between the bicategories of families
{lean}`LocallyDiscrete Γ ⥤ᵖ B` and {lean}`LocallyDiscrete Λ ⥤ᵖ B`, with pseudofunctors pulling back
along {lean}`e.inverse` and along {lean}`e.functor`. Its unit is the composite of
{lean}`(precompIdEquiv B Γ).symm`, the equivalence {lean}`precompNatIso B e.unitIso` and
{lean}`precompCompEquiv B e.functor e.inverse`; its counit is the composite of
{lean}`(precompCompEquiv B e.inverse e.functor).symm`, {lean}`precompNatIso B e.counitIso` and
{lean}`precompIdEquiv B Λ`. -/
-- The body is exposed so that the types of the unit and counit equivalences, which mention the
-- two pseudofunctors, can be computed in `precompBiequivalence_unitEquiv_hom` and its siblings.
@[expose] def precompBiequivalence (e : Γ ≌ Λ) :
    TauCeti.Biequivalence (LocallyDiscrete Γ ⥤ᵖ B) (LocallyDiscrete Λ ⥤ᵖ B) where
  functor := precomp B e.inverse.toPseudofunctor
  inverse := precomp B e.functor.toPseudofunctor
  unitEquiv := (precompIdEquiv B Γ).symm.trans
    ((precompNatIso B e.unitIso).trans (precompCompEquiv B e.functor e.inverse))
  counitEquiv := (precompCompEquiv B e.inverse e.functor).symm.trans
    ((precompNatIso B e.counitIso).trans (precompIdEquiv B Λ))

@[simp]
lemma precompBiequivalence_functor (e : Γ ≌ Λ) :
    (precompBiequivalence B e).functor = precomp B e.inverse.toPseudofunctor :=
  (rfl)

@[simp]
lemma precompBiequivalence_inverse (e : Γ ≌ Λ) :
    (precompBiequivalence B e).inverse = precomp B e.functor.toPseudofunctor :=
  (rfl)

@[simp]
lemma precompBiequivalence_unitEquiv_hom (e : Γ ≌ Λ) :
    (precompBiequivalence B e).unitEquiv.hom =
      precompIdInv B Γ ≫ precompNatTrans B e.unit ≫ precompCompHom B e.functor e.inverse := by
  simp [precompBiequivalence]

@[simp]
lemma precompBiequivalence_unitEquiv_inv (e : Γ ≌ Λ) :
    (precompBiequivalence B e).unitEquiv.inv =
      (precompCompInv B e.functor e.inverse ≫ precompNatTrans B e.unitInv) ≫
        precompIdHom B Γ := by
  simp [precompBiequivalence]

@[simp]
lemma precompBiequivalence_counitEquiv_hom (e : Γ ≌ Λ) :
    (precompBiequivalence B e).counitEquiv.hom =
      precompCompInv B e.inverse e.functor ≫ precompNatTrans B e.counit ≫ precompIdHom B Λ := by
  simp [precompBiequivalence]

@[simp]
lemma precompBiequivalence_counitEquiv_inv (e : Γ ≌ Λ) :
    (precompBiequivalence B e).counitEquiv.inv =
      (precompIdInv B Λ ≫ precompNatTrans B e.counitInv) ≫
        precompCompHom B e.inverse e.functor := by
  simp [precompBiequivalence]

end CategoryTheory.Pseudofunctor
