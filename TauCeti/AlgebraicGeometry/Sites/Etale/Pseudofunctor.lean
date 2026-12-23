/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.Descent.DescentData
public import TauCeti.AlgebraicGeometry.Sites.Etale.BaseChange
public import TauCeti.CategoryTheory.Bicategory.Functor.LocallyDiscrete
public import TauCeti.CategoryTheory.Comma.Over.Pullback
import scripts.DocRoles

set_option doc.verso true

/-!
# Pseudofunctorial coherence and square comparisons for small étale base change

This file establishes the pseudofunctorial coherence laws for the base-change functors
{forward_lean (ns := AlgebraicGeometry.Scheme.Hom)}`smallEtaleBaseChange f`, from étale
$`Y`-schemes to étale $`X`-schemes, constructed in
{module}`TauCeti.AlgebraicGeometry.Sites.Etale.Over.Basic`, together with base-change comparison
isomorphisms across commutative and Cartesian squares and the resulting contravariant
pseudofunctor on schemes.

Specifically, for composable morphisms $`W --f-\to X --g-\to Y --h-\to Z`, the unit and composition
isomorphisms {forward_lean (ns := AlgebraicGeometry.Scheme.Hom)}`smallEtaleBaseChangeId X` and
{forward_lean (ns := AlgebraicGeometry.Scheme.Hom)}`smallEtaleBaseChangeComp f g` satisfy the
associativity pentagon
({forward (full := AlgebraicGeometry.Scheme.Hom.smallEtaleBaseChangeComp_associativity)}`smallEtaleBaseChangeComp_associativity`,
{forward (full := AlgebraicGeometry.Scheme.Hom.smallEtaleBaseChange_associativity)}`smallEtaleBaseChange_associativity`)
and the left and right unit laws
({forward (full := AlgebraicGeometry.Scheme.Hom.smallEtaleBaseChangeComp_id_comp)}`smallEtaleBaseChangeComp_id_comp`,
{forward (full := AlgebraicGeometry.Scheme.Hom.smallEtaleBaseChange_id_comp)}`smallEtaleBaseChange_id_comp`,
{forward (full := AlgebraicGeometry.Scheme.Hom.smallEtaleBaseChangeComp_comp_id)}`smallEtaleBaseChangeComp_comp_id`,
{forward (full := AlgebraicGeometry.Scheme.Hom.smallEtaleBaseChange_comp_id)}`smallEtaleBaseChange_comp_id`).
These are packaged via {name}`CategoryTheory.LocallyDiscrete.mkCatPseudofunctor` as the
contravariant pseudofunctor
{forward}`TauCeti.AlgebraicGeometry.Scheme.smallEtalePseudofunctor` from
$`\operatorname{LocallyDiscrete}(\operatorname{Scheme}_{u}^{\mathrm{op}})` to
$`\operatorname{Cat}_{u, u + 1}`.

Any commutative square $`g_X \gg f = f' \gg g` induces a natural isomorphism
{forward}`AlgebraicGeometry.Scheme.Hom.smallEtaleBaseChangeCommSq` between the two iterated
base-change functors (specializing to
{forward_lean (ns := AlgebraicGeometry.Scheme.Hom)}`smallEtaleBaseChangePullback f g` on a
canonical fibre product), compatible with identities, transposition, and pasting of squares.

For a Cartesian square $`f' \gg j = g' \gg p` with $`j` étale, base change along $`f'` followed by
postcomposition with $`g'` agrees with postcomposition with $`j` followed by base change along $`p`
({forward}`AlgebraicGeometry.Scheme.Hom.smallEtaleBaseChangeCompMapIso`). Its mate under the
adjunctions {forward_lean (ns := AlgebraicGeometry.Scheme.Hom)}`smallEtaleMapBaseChangeAdj` is the
comparison
{forward (full := AlgebraicGeometry.Scheme.Hom.smallEtaleBaseChangeCommSq)}`smallEtaleBaseChangeCommSq`
of the square
({forward}`AlgebraicGeometry.Scheme.Hom.mateEquiv_smallEtaleBaseChangeCompMapIso_hom`).

## Main definitions

* {forward}`AlgebraicGeometry.Scheme.Hom.smallEtaleBaseChangeCommSq` and
  {forward}`AlgebraicGeometry.Scheme.Hom.smallEtaleBaseChangePullback`: base-change comparison
  isomorphisms for a commutative square and for a canonical pullback square.
* {forward}`AlgebraicGeometry.Scheme.Hom.smallEtaleBaseChangeCompMapIso`: the Beck–Chevalley
  isomorphism between base change and étale postcomposition across a Cartesian square.
* {forward}`TauCeti.AlgebraicGeometry.Scheme.smallEtalePseudofunctor`: the contravariant
  pseudofunctor
  $`\operatorname{LocallyDiscrete}(\operatorname{Scheme}_{u}^{\mathrm{op}}) \to \operatorname{Cat}_{u, u + 1}`
  sending $`X` to
  {name (scope := "Mathlib.AlgebraicGeometry.Morphisms.Etale")}`AlgebraicGeometry.Scheme.Etale` of
  $`X` and $`f^{\mathrm{op}}` to
  {name (scope := "TauCeti.AlgebraicGeometry.Sites.Etale.Over.Basic")}`AlgebraicGeometry.Scheme.Hom.smallEtaleBaseChange`
  of $`f`.

## Main results

* {forward}`AlgebraicGeometry.Scheme.Hom.smallEtaleBaseChange_associativity`,
  {forward}`AlgebraicGeometry.Scheme.Hom.smallEtaleBaseChange_id_comp`, and
  {forward}`AlgebraicGeometry.Scheme.Hom.smallEtaleBaseChange_comp_id`: pseudofunctorial coherence
  of {forward_lean (ns := AlgebraicGeometry.Scheme.Hom)}`smallEtaleBaseChangeComp` and
  {forward_lean (ns := AlgebraicGeometry.Scheme.Hom)}`smallEtaleBaseChangeId`.
* {forward}`AlgebraicGeometry.Scheme.Hom.smallEtaleBaseChangeCommSq_symm`,
  {forward}`AlgebraicGeometry.Scheme.Hom.smallEtaleBaseChangeCommSq_id_hom_app`,
  {forward}`AlgebraicGeometry.Scheme.Hom.smallEtaleBaseChangeCommSq_paste`, and
  {forward}`AlgebraicGeometry.Scheme.Hom.smallEtaleBaseChangeCommSq_vert_comp_hom_app`:
  compatibility of
  {forward (full := AlgebraicGeometry.Scheme.Hom.smallEtaleBaseChangeCommSq)}`smallEtaleBaseChangeCommSq`
  with transposition, identity squares, and pasting.

## References

* The Stacks Project, [Tag 021I](https://stacks.math.columbia.edu/tag/021I) and
  [Tag 021J](https://stacks.math.columbia.edu/tag/021J), the small étale site and functoriality.
-/

public section

open CategoryTheory Bicategory Limits MorphismProperty Opposite

universe u

namespace AlgebraicGeometry.Scheme.Hom

/-! ### Pseudofunctorial coherence laws -/

/-- Componentwise associativity of {name}`smallEtaleBaseChangeComp` across any composable triple
$`W --f-\to X --g-\to Y --h-\to Z` and arbitrary factorizations. -/
@[reassoc]
theorem smallEtaleBaseChangeComp_associativity {W X Y Z : Scheme.{u}}
    (f : W ⟶ X) (g : X ⟶ Y) (h : Y ⟶ Z) (fg : W ⟶ Y) (gh : X ⟶ Z) (fgh : W ⟶ Z)
    (hfg : fg = f ≫ g) (hgh : gh = g ≫ h) (hfgh : fgh = fg ≫ h) (hfgh' : fgh = f ≫ gh)
    (V : Z.Etale) :
    (f.smallEtaleBaseChangeComp gh fgh hfgh').hom.app V ≫
        f.smallEtaleBaseChange.map ((g.smallEtaleBaseChangeComp h gh hgh).hom.app V) =
      (fg.smallEtaleBaseChangeComp h fgh hfgh).hom.app V ≫
        (f.smallEtaleBaseChangeComp g fg hfg).hom.app (h.smallEtaleBaseChange.obj V) := by
  rw [← cancel_mono ((f.smallEtaleBaseChangeComp g fg hfg).inv.app (h.smallEtaleBaseChange.obj V) ≫
    (fg.smallEtaleBaseChangeComp h fgh hfgh).inv.app V)]
  simp only [Category.assoc, Iso.hom_inv_id_app_assoc, Iso.hom_inv_id_app]
  apply fgh.smallEtaleBaseChange_hom_ext
  let v : V.left ⟶ Z := V.hom
  let a₁ : pullback v fgh ⟶ pullback (pullback.snd v gh) f :=
    ((f.smallEtaleBaseChangeComp gh fgh hfgh').hom.app V).left
  let a₂ : pullback v gh ⟶ pullback (pullback.snd v h) g :=
    ((g.smallEtaleBaseChangeComp h gh hgh).hom.app V).left
  let m : pullback (pullback.snd v gh) f ⟶ pullback (pullback.snd (pullback.snd v h) g) f :=
    (f.smallEtaleBaseChange.map ((g.smallEtaleBaseChangeComp h gh hgh).hom.app V)).left
  let b₂i : pullback (pullback.snd (pullback.snd v h) g) f ⟶ pullback (pullback.snd v h) fg :=
    ((f.smallEtaleBaseChangeComp g fg hfg).inv.app (h.smallEtaleBaseChange.obj V)).left
  let b₁i : pullback (pullback.snd v h) fg ⟶ pullback v fgh :=
    ((fg.smallEtaleBaseChangeComp h fgh hfgh).inv.app V).left
  have ha₁ : a₁ ≫ pullback.fst (pullback.snd v gh) f ≫ pullback.fst v gh = pullback.fst v fgh :=
    f.smallEtaleBaseChangeComp_hom_app_left_fst_fst gh fgh hfgh' V
  have ha₂ : a₂ ≫ pullback.fst (pullback.snd v h) g ≫ pullback.fst v h = pullback.fst v gh :=
    g.smallEtaleBaseChangeComp_hom_app_left_fst_fst h gh hgh V
  have hm : m ≫ pullback.fst (pullback.snd (pullback.snd v h) g) f =
      pullback.fst (pullback.snd v gh) f ≫ a₂ :=
    f.smallEtaleBaseChange_map_left_fst ((g.smallEtaleBaseChangeComp h gh hgh).hom.app V)
  have hb₂i : b₂i ≫ pullback.fst (pullback.snd v h) fg =
      pullback.fst (pullback.snd (pullback.snd v h) g) f ≫ pullback.fst (pullback.snd v h) g :=
    f.smallEtaleBaseChangeComp_inv_app_left_fst g fg hfg (h.smallEtaleBaseChange.obj V)
  have hb₁i : b₁i ≫ pullback.fst v fgh = pullback.fst (pullback.snd v h) fg ≫ pullback.fst v h :=
    fg.smallEtaleBaseChangeComp_inv_app_left_fst h fgh hfgh V
  -- Rewrite the composite of `.left` projections on `pullback`-typed factors so `simp` and
  -- `reassoc_of%` can reassociate compositions without unfolding `smallEtaleBaseChange`.
  change (a₁ ≫ m ≫ b₂i ≫ b₁i) ≫ pullback.fst v fgh = 𝟙 (pullback v fgh) ≫ pullback.fst v fgh
  simp [hb₁i, reassoc_of% hb₂i, reassoc_of% hm, ha₂, ha₁]

/-- Associativity pentagon for {name}`smallEtaleBaseChangeComp` across
$`W --f-\to X --g-\to Y --h-\to Z`. -/
@[reassoc]
theorem smallEtaleBaseChange_associativity {W X Y Z : Scheme.{u}}
    (f : W ⟶ X) (g : X ⟶ Y) (h : Y ⟶ Z) (V : Z.Etale) :
    (smallEtaleBaseChangeCongr (Category.assoc f g h)).hom.app V ≫
        (f.smallEtaleBaseChangeComp (g ≫ h)).hom.app V ≫
        f.smallEtaleBaseChange.map ((g.smallEtaleBaseChangeComp h).hom.app V) =
      (smallEtaleBaseChangeComp (f ≫ g) h).hom.app V ≫
        (f.smallEtaleBaseChangeComp g).hom.app (h.smallEtaleBaseChange.obj V) := by
  have h' := smallEtaleBaseChangeComp_associativity f g h (f ≫ g) (g ≫ h) ((f ≫ g) ≫ h)
    rfl rfl rfl (Category.assoc f g h) V
  rw [smallEtaleBaseChangeComp_eq_congr_trans f (g ≫ h) ((f ≫ g) ≫ h) (Category.assoc f g h)] at h'
  simpa [Category.assoc] using h'

/-- Right-unit coherence for {name}`smallEtaleBaseChangeComp` along $`f = f \gg 𝟙 Y`. -/
@[reassoc]
theorem smallEtaleBaseChangeComp_comp_id {X Y : Scheme.{u}} (f : X ⟶ Y) (hf : f = f ≫ 𝟙 Y)
    (V : Y.Etale) :
    (f.smallEtaleBaseChangeComp (𝟙 Y) f hf).hom.app V ≫
        f.smallEtaleBaseChange.map ((smallEtaleBaseChangeId Y).hom.app V) =
      𝟙 (f.smallEtaleBaseChange.obj V) := by
  apply f.smallEtaleBaseChange_hom_ext
  exact ((Category.assoc _ _ _).trans <|
    (congrArg (((f.smallEtaleBaseChangeComp (𝟙 Y) f hf).hom.app V).left ≫ ·) <|
      (f.smallEtaleBaseChange_map_left_fst ((smallEtaleBaseChangeId Y).hom.app V)).trans <|
        congrArg (pullback.fst (pullback.snd V.hom (𝟙 Y)) f ≫ ·)
          (smallEtaleBaseChangeId_hom_app_left Y V)).trans <|
      f.smallEtaleBaseChangeComp_hom_app_left_fst_fst (𝟙 Y) f hf V).trans (Category.id_comp _).symm

/-- Right-unit coherence for {name}`smallEtaleBaseChangeComp` and {name}`smallEtaleBaseChangeId`. -/
@[reassoc]
theorem smallEtaleBaseChange_comp_id {X Y : Scheme.{u}} (f : X ⟶ Y) (V : Y.Etale) :
    (f.smallEtaleBaseChangeComp (𝟙 Y)).hom.app V ≫
        f.smallEtaleBaseChange.map ((smallEtaleBaseChangeId Y).hom.app V) =
      (smallEtaleBaseChangeCongr (Category.comp_id f)).hom.app V := by
  have h := smallEtaleBaseChangeComp_comp_id f (Category.comp_id f).symm V
  rw [smallEtaleBaseChangeComp_eq_congr_trans f (𝟙 Y) f (Category.comp_id f).symm,
    smallEtaleBaseChangeCongr_symm (Category.comp_id f)] at h
  have h' := congrArg ((smallEtaleBaseChangeCongr (Category.comp_id f)).hom.app V ≫ ·) h
  simpa [Category.assoc] using h'

/-- Left-unit coherence for {name}`smallEtaleBaseChangeComp` along $`f = 𝟙 X \gg f`. -/
@[reassoc]
theorem smallEtaleBaseChangeComp_id_comp {X Y : Scheme.{u}} (f : X ⟶ Y) (hf : f = 𝟙 X ≫ f)
    (V : Y.Etale) :
    (smallEtaleBaseChangeComp (𝟙 X) f f hf).hom.app V ≫
        (smallEtaleBaseChangeId X).hom.app (f.smallEtaleBaseChange.obj V) =
      𝟙 (f.smallEtaleBaseChange.obj V) := by
  apply f.smallEtaleBaseChange_hom_ext
  exact ((Category.assoc _ _ _).trans <|
    (congrArg (((smallEtaleBaseChangeComp (𝟙 X) f f hf).hom.app V).left ≫ · ≫
        pullback.fst V.hom f)
      (smallEtaleBaseChangeId_hom_app_left X (f.smallEtaleBaseChange.obj V))).trans <|
      smallEtaleBaseChangeComp_hom_app_left_fst_fst (𝟙 X) f f hf V).trans (Category.id_comp _).symm

/-- Left-unit coherence for {name}`smallEtaleBaseChangeComp` and {name}`smallEtaleBaseChangeId`. -/
@[reassoc]
theorem smallEtaleBaseChange_id_comp {X Y : Scheme.{u}} (f : X ⟶ Y) (V : Y.Etale) :
    (smallEtaleBaseChangeComp (𝟙 X) f).hom.app V ≫
        (smallEtaleBaseChangeId X).hom.app (f.smallEtaleBaseChange.obj V) =
      (smallEtaleBaseChangeCongr (Category.id_comp f)).hom.app V := by
  have h := smallEtaleBaseChangeComp_id_comp f (Category.id_comp f).symm V
  rw [smallEtaleBaseChangeComp_eq_congr_trans (𝟙 X) f f (Category.id_comp f).symm,
    smallEtaleBaseChangeCongr_symm (Category.id_comp f)] at h
  have h' := congrArg ((smallEtaleBaseChangeCongr (Category.id_comp f)).hom.app V ≫ ·) h
  simpa [Category.assoc] using h'

/-! ### Base-change comparison across commutative and Cartesian squares -/

/-- Any commutative square {lean}`gX ≫ f = f' ≫ g` of schemes induces a canonical natural
isomorphism between the iterated base-change functors
{lean}`f.smallEtaleBaseChange ⋙ gX.smallEtaleBaseChange` and
{lean}`g.smallEtaleBaseChange ⋙ f'.smallEtaleBaseChange`. -/
noncomputable def smallEtaleBaseChangeCommSq {X' X Y' Y : Scheme.{u}}
    {gX : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y} (w : gX ≫ f = f' ≫ g) :
    f.smallEtaleBaseChange ⋙ gX.smallEtaleBaseChange ≅
      g.smallEtaleBaseChange ⋙ f'.smallEtaleBaseChange :=
  (gX.smallEtaleBaseChangeComp f).symm ≪≫ smallEtaleBaseChangeCongr w ≪≫
    f'.smallEtaleBaseChangeComp g

/-- {lean}`smallEtaleBaseChangeCommSq w` factors through
{lean}`(gX.smallEtaleBaseChangeComp f).symm`, {lean}`smallEtaleBaseChangeCongr w`, and
{lean}`f'.smallEtaleBaseChangeComp g`. -/
theorem smallEtaleBaseChangeCommSq_def {X' X Y' Y : Scheme.{u}}
    {gX : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y} (w : gX ≫ f = f' ≫ g) :
    smallEtaleBaseChangeCommSq w =
      (gX.smallEtaleBaseChangeComp f).symm ≪≫ smallEtaleBaseChangeCongr w ≪≫
        f'.smallEtaleBaseChangeComp g :=
  (rfl)

/-- Composing the forward component of {lean}`smallEtaleBaseChangeCommSq w` at {lean}`V : Y.Etale`
with the two first projections recovers the two first projections on the opposite path of the
square. -/
@[simp]
theorem smallEtaleBaseChangeCommSq_hom_app_left_fst_fst {X' X Y' Y : Scheme.{u}}
    {gX : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y} (w : gX ≫ f = f' ≫ g) (V : Y.Etale) :
    dsimp% ((smallEtaleBaseChangeCommSq w).hom.app V).left ≫
        pullback.fst (pullback.snd V.hom g) f' ≫ pullback.fst V.hom g =
      pullback.fst (pullback.snd V.hom f) gX ≫ pullback.fst V.hom f :=
  (Category.assoc _ _ _).trans <|
    (congrArg (((gX.smallEtaleBaseChangeComp f).inv.app V).left ≫ ·) <|
      (Category.assoc _ _ _).trans <|
        (congrArg (((smallEtaleBaseChangeCongr w).hom.app V).left ≫ ·)
          (f'.smallEtaleBaseChangeComp_hom_app_left_fst_fst g (f' ≫ g) rfl V)).trans <|
          smallEtaleBaseChangeCongr_hom_app_left_fst w V).trans <|
      gX.smallEtaleBaseChangeComp_inv_app_left_fst f (gX ≫ f) rfl V

/-- Composing the forward component of {lean}`smallEtaleBaseChangeCommSq w` at {lean}`V : Y.Etale`
with the outer second projection to {lean}`X'` recovers the outer second projection on the opposite
path. -/
@[simp]
theorem smallEtaleBaseChangeCommSq_hom_app_left_snd {X' X Y' Y : Scheme.{u}}
    {gX : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y} (w : gX ≫ f = f' ≫ g) (V : Y.Etale) :
    dsimp% ((smallEtaleBaseChangeCommSq w).hom.app V).left ≫
        pullback.snd (pullback.snd V.hom g) f' =
      pullback.snd (pullback.snd V.hom f) gX :=
  MorphismProperty.Over.w ((smallEtaleBaseChangeCommSq w).hom.app V)

/-- Composing the forward component of {lean}`smallEtaleBaseChangeCommSq w` at {lean}`V : Y.Etale`
with the middle projection
{lean}`pullback.fst (pullback.snd V.hom g) f' ≫ pullback.snd V.hom g` recovers
{lean}`pullback.snd (pullback.snd V.hom f) gX ≫ f'`. -/
@[simp]
theorem smallEtaleBaseChangeCommSq_hom_app_left_fst_snd {X' X Y' Y : Scheme.{u}}
    {gX : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y} (w : gX ≫ f = f' ≫ g) (V : Y.Etale) :
    dsimp% ((smallEtaleBaseChangeCommSq w).hom.app V).left ≫
        pullback.fst (pullback.snd V.hom g) f' ≫ pullback.snd V.hom g =
      pullback.snd (pullback.snd V.hom f) gX ≫ f' :=
  (congrArg (((smallEtaleBaseChangeCommSq w).hom.app V).left ≫ ·) pullback.condition).trans <|
    (Category.assoc _ _ _).symm.trans <|
      congrArg (· ≫ f') (smallEtaleBaseChangeCommSq_hom_app_left_snd w V)

/-- Composing the inverse component of {lean}`smallEtaleBaseChangeCommSq w` at {lean}`V : Y.Etale`
with the two first projections recovers the two first projections on the opposite path of the
square. -/
@[simp]
theorem smallEtaleBaseChangeCommSq_inv_app_left_fst_fst {X' X Y' Y : Scheme.{u}}
    {gX : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y} (w : gX ≫ f = f' ≫ g) (V : Y.Etale) :
    dsimp% ((smallEtaleBaseChangeCommSq w).inv.app V).left ≫
        pullback.fst (pullback.snd V.hom f) gX ≫ pullback.fst V.hom f =
      pullback.fst (pullback.snd V.hom g) f' ≫ pullback.fst V.hom g :=
  (Category.assoc _ _ _).trans <|
    (congrArg ((((f'.smallEtaleBaseChangeComp g).inv.app V).left ≫
        ((smallEtaleBaseChangeCongr w).inv.app V).left) ≫ ·)
      (gX.smallEtaleBaseChangeComp_hom_app_left_fst_fst f (gX ≫ f) rfl V)).trans <|
      (Category.assoc _ _ _).trans <|
        (congrArg (((f'.smallEtaleBaseChangeComp g).inv.app V).left ≫ ·)
          (smallEtaleBaseChangeCongr_inv_app_left_fst w V)).trans <|
          f'.smallEtaleBaseChangeComp_inv_app_left_fst g (f' ≫ g) rfl V

/-- Composing the inverse component of {lean}`smallEtaleBaseChangeCommSq w` at {lean}`V : Y.Etale`
with the outer second projection to {lean}`X'` recovers the outer second projection on the opposite
path. -/
@[simp]
theorem smallEtaleBaseChangeCommSq_inv_app_left_snd {X' X Y' Y : Scheme.{u}}
    {gX : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y} (w : gX ≫ f = f' ≫ g) (V : Y.Etale) :
    dsimp% ((smallEtaleBaseChangeCommSq w).inv.app V).left ≫
        pullback.snd (pullback.snd V.hom f) gX =
      pullback.snd (pullback.snd V.hom g) f' :=
  MorphismProperty.Over.w ((smallEtaleBaseChangeCommSq w).inv.app V)

/-- Composing the inverse component of {lean}`smallEtaleBaseChangeCommSq w` at {lean}`V : Y.Etale`
with the middle projection
{lean}`pullback.fst (pullback.snd V.hom f) gX ≫ pullback.snd V.hom f` recovers
{lean}`pullback.snd (pullback.snd V.hom g) f' ≫ gX`. -/
@[simp]
theorem smallEtaleBaseChangeCommSq_inv_app_left_fst_snd {X' X Y' Y : Scheme.{u}}
    {gX : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y} (w : gX ≫ f = f' ≫ g) (V : Y.Etale) :
    dsimp% ((smallEtaleBaseChangeCommSq w).inv.app V).left ≫
        pullback.fst (pullback.snd V.hom f) gX ≫ pullback.snd V.hom f =
      pullback.snd (pullback.snd V.hom g) f' ≫ gX :=
  (congrArg (((smallEtaleBaseChangeCommSq w).inv.app V).left ≫ ·) pullback.condition).trans <|
    (Category.assoc _ _ _).symm.trans <|
      congrArg (· ≫ gX) (smallEtaleBaseChangeCommSq_inv_app_left_snd w V)

/-- Transposing a commutative square inverts {name}`smallEtaleBaseChangeCommSq`. -/
theorem smallEtaleBaseChangeCommSq_symm {X' X Y' Y : Scheme.{u}}
    {gX : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y} (w : gX ≫ f = f' ≫ g) :
    (smallEtaleBaseChangeCommSq w).symm = smallEtaleBaseChangeCommSq w.symm := by
  simp [smallEtaleBaseChangeCommSq, ← smallEtaleBaseChangeCongr_symm]

/-- Along the trivial identity-base-change square $`𝟙 X \gg f = f \gg 𝟙 Y`,
{name}`smallEtaleBaseChangeCommSq` reduces to the left and right unit comparisons
{lean}`smallEtaleBaseChangeId X` and {lean}`smallEtaleBaseChangeId Y`. -/
theorem smallEtaleBaseChangeCommSq_id_hom_app {X Y : Scheme.{u}} (f : X ⟶ Y) (V : Y.Etale) :
    (smallEtaleBaseChangeCommSq
        ((Category.id_comp f).trans (Category.comp_id f).symm)).hom.app V =
      (smallEtaleBaseChangeId X).hom.app (f.smallEtaleBaseChange.obj V) ≫
        f.smallEtaleBaseChange.map ((smallEtaleBaseChangeId Y).inv.app V) := by
  rw [smallEtaleBaseChangeCommSq_def,
    smallEtaleBaseChangeCongr_trans (Category.id_comp f) (Category.comp_id f).symm,
    smallEtaleBaseChangeCongr_symm (Category.comp_id f)]
  simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Category.assoc]
  rw [← smallEtaleBaseChange_id_comp_assoc f V, Iso.inv_hom_id_app_assoc]
  congr 1
  have h := congrArg
    ((smallEtaleBaseChangeCongr (Category.comp_id f)).inv.app V ≫ · ≫
      f.smallEtaleBaseChange.map ((smallEtaleBaseChangeId Y).inv.app V))
    (smallEtaleBaseChange_comp_id f V)
  simpa [← Functor.map_comp, Category.assoc] using h

/-- Pasting two composable commutative squares {lean}`gX' ≫ gX ≫ f` $`= \ldots`
($`X'' \longrightarrow X' \longrightarrow X` over $`Y'' \longrightarrow Y' \longrightarrow Y`)
commutes with {name}`smallEtaleBaseChangeCommSq` via {name}`smallEtaleBaseChangeComp`. -/
@[reassoc]
theorem smallEtaleBaseChangeCommSq_paste {X'' X' X Y'' Y' Y : Scheme.{u}}
    {gX' : X'' ⟶ X'} {gX : X' ⟶ X} {f'' : X'' ⟶ Y''} {f' : X' ⟶ Y'} {f : X ⟶ Y}
    {g' : Y'' ⟶ Y'} {g : Y' ⟶ Y} (w₁ : gX ≫ f = f' ≫ g) (w₂ : gX' ≫ f' = f'' ≫ g')
    (V : Y.Etale) :
    (gX'.smallEtaleBaseChangeComp gX).hom.app (f.smallEtaleBaseChange.obj V) ≫
        gX'.smallEtaleBaseChange.map ((smallEtaleBaseChangeCommSq w₁).hom.app V) ≫
        (smallEtaleBaseChangeCommSq w₂).hom.app (g.smallEtaleBaseChange.obj V) ≫
        f''.smallEtaleBaseChange.map ((g'.smallEtaleBaseChangeComp g).inv.app V) =
      (smallEtaleBaseChangeCommSq
        (by rw [Category.assoc, w₁, ← Category.assoc, w₂, Category.assoc])).hom.app V := by
  apply f''.smallEtaleBaseChange_comp_hom_ext (g' ≫ g)
  let v : V.left ⟶ Y := V.hom
  let c₁ : pullback (pullback.snd v f) (gX' ≫ gX) ⟶
      pullback (pullback.snd (pullback.snd v f) gX) gX' :=
    ((gX'.smallEtaleBaseChangeComp gX).hom.app (f.smallEtaleBaseChange.obj V)).left
  let s₁ : pullback (pullback.snd v f) gX ⟶ pullback (pullback.snd v g) f' :=
    ((smallEtaleBaseChangeCommSq w₁).hom.app V).left
  let m₁ : pullback (pullback.snd (pullback.snd v f) gX) gX' ⟶
      pullback (pullback.snd (pullback.snd v g) f') gX' :=
    (gX'.smallEtaleBaseChange.map ((smallEtaleBaseChangeCommSq w₁).hom.app V)).left
  let s₂ : pullback (pullback.snd (pullback.snd v g) f') gX' ⟶
      pullback (pullback.snd (pullback.snd v g) g') f'' :=
    ((smallEtaleBaseChangeCommSq w₂).hom.app (g.smallEtaleBaseChange.obj V)).left
  let ci : pullback (pullback.snd v g) g' ⟶ pullback v (g' ≫ g) :=
    ((g'.smallEtaleBaseChangeComp g).inv.app V).left
  let m₂ : pullback (pullback.snd (pullback.snd v g) g') f'' ⟶
      pullback (pullback.snd v (g' ≫ g)) f'' :=
    (f''.smallEtaleBaseChange.map ((g'.smallEtaleBaseChangeComp g).inv.app V)).left
  let s₁₂ : pullback (pullback.snd v f) (gX' ≫ gX) ⟶ pullback (pullback.snd v (g' ≫ g)) f'' :=
    ((smallEtaleBaseChangeCommSq
      (by rw [Category.assoc, w₁, ← Category.assoc, w₂, Category.assoc])).hom.app V).left
  have hc₁ : c₁ ≫ pullback.fst (pullback.snd (pullback.snd v f) gX) gX' ≫
      pullback.fst (pullback.snd v f) gX = pullback.fst (pullback.snd v f) (gX' ≫ gX) :=
    gX'.smallEtaleBaseChangeComp_hom_app_left_fst_fst gX (gX' ≫ gX) rfl
      (f.smallEtaleBaseChange.obj V)
  have hs₁ : s₁ ≫ pullback.fst (pullback.snd v g) f' ≫ pullback.fst v g =
      pullback.fst (pullback.snd v f) gX ≫ pullback.fst v f :=
    smallEtaleBaseChangeCommSq_hom_app_left_fst_fst w₁ V
  have hm₁ : m₁ ≫ pullback.fst (pullback.snd (pullback.snd v g) f') gX' =
      pullback.fst (pullback.snd (pullback.snd v f) gX) gX' ≫ s₁ :=
    gX'.smallEtaleBaseChange_map_left_fst ((smallEtaleBaseChangeCommSq w₁).hom.app V)
  have hs₂ : s₂ ≫ pullback.fst (pullback.snd (pullback.snd v g) g') f'' ≫
      pullback.fst (pullback.snd v g) g' =
      pullback.fst (pullback.snd (pullback.snd v g) f') gX' ≫ pullback.fst (pullback.snd v g) f' :=
    smallEtaleBaseChangeCommSq_hom_app_left_fst_fst w₂ (g.smallEtaleBaseChange.obj V)
  have hci : ci ≫ pullback.fst v (g' ≫ g) =
      pullback.fst (pullback.snd v g) g' ≫ pullback.fst v g :=
    g'.smallEtaleBaseChangeComp_inv_app_left_fst g (g' ≫ g) rfl V
  have hm₂ : m₂ ≫ pullback.fst (pullback.snd v (g' ≫ g)) f'' =
      pullback.fst (pullback.snd (pullback.snd v g) g') f'' ≫ ci :=
    f''.smallEtaleBaseChange_map_left_fst ((g'.smallEtaleBaseChangeComp g).inv.app V)
  have hs₁₂ : s₁₂ ≫ pullback.fst (pullback.snd v (g' ≫ g)) f'' ≫ pullback.fst v (g' ≫ g) =
      pullback.fst (pullback.snd v f) (gX' ≫ gX) ≫ pullback.fst v f :=
    smallEtaleBaseChangeCommSq_hom_app_left_fst_fst
      (by rw [Category.assoc, w₁, ← Category.assoc, w₂, Category.assoc]) V
  -- Rewrite the composite of `.left` projections on `pullback`-typed factors so `simp` and
  -- `reassoc_of%` can reassociate compositions without unfolding `smallEtaleBaseChange`.
  change (c₁ ≫ m₁ ≫ s₂ ≫ m₂) ≫ pullback.fst (pullback.snd v (g' ≫ g)) f'' ≫
      pullback.fst v (g' ≫ g) =
    s₁₂ ≫ pullback.fst (pullback.snd v (g' ≫ g)) f'' ≫ pullback.fst v (g' ≫ g)
  simp [hs₁₂, reassoc_of% hm₂, hci, reassoc_of% hs₂, reassoc_of% hm₁, hs₁, reassoc_of% hc₁]

/-- For the vertical pasting of two commutative squares ($`X'' \longrightarrow X' \longrightarrow X`
over $`Y'' \longrightarrow Y' \longrightarrow Y`), the forward component of
{name}`smallEtaleBaseChangeCommSq` factors through those of the two smaller squares and the
composition comparisons {name}`smallEtaleBaseChangeComp`. This is the transposed, inverted form of
{name}`smallEtaleBaseChangeCommSq_paste`. -/
theorem smallEtaleBaseChangeCommSq_vert_comp_hom_app {X'' X' X Y'' Y' Y : Scheme.{u}}
    {gX' : X'' ⟶ X'} {gX : X' ⟶ X} {f'' : X'' ⟶ Y''} {f' : X' ⟶ Y'} {f : X ⟶ Y}
    {g' : Y'' ⟶ Y'} {g : Y' ⟶ Y} (w₁ : f' ≫ g = gX ≫ f) (w₂ : f'' ≫ g' = gX' ≫ f')
    (V : Y.Etale) :
    (smallEtaleBaseChangeCommSq ((CommSq.mk w₂).vert_comp (CommSq.mk w₁)).w).hom.app V =
      f''.smallEtaleBaseChange.map ((g'.smallEtaleBaseChangeComp g).hom.app V) ≫
        (smallEtaleBaseChangeCommSq w₂).hom.app (g.smallEtaleBaseChange.obj V) ≫
        gX'.smallEtaleBaseChange.map ((smallEtaleBaseChangeCommSq w₁).hom.app V) ≫
        (gX'.smallEtaleBaseChangeComp gX).inv.app (f.smallEtaleBaseChange.obj V) := by
  rw [← smallEtaleBaseChangeCommSq_symm w₁.symm, ← smallEtaleBaseChangeCommSq_symm w₂.symm,
    ← smallEtaleBaseChangeCommSq_symm (((CommSq.mk w₂).vert_comp (CommSq.mk w₁)).w.symm)]
  simp only [Iso.symm_hom]
  rw [← Iso.app_inv]
  apply Iso.inv_ext
  rw [Iso.app_hom, ← smallEtaleBaseChangeCommSq_paste w₁.symm w₂.symm V]
  simp [← Functor.map_comp_assoc]

/-- Base-change comparison across the canonical pullback square of $`f : X \longrightarrow Y` and
$`g : Y' \longrightarrow Y`: pulling an étale {lean}`Y`-scheme back along {lean}`f` and then
{lean}`pullback.fst f g` is canonically isomorphic to pulling it back along {lean}`g` and then
{lean}`pullback.snd f g`. -/
noncomputable abbrev smallEtaleBaseChangePullback {X Y' Y : Scheme.{u}}
    (f : X ⟶ Y) (g : Y' ⟶ Y) :
    f.smallEtaleBaseChange ⋙ smallEtaleBaseChange (pullback.fst f g) ≅
      g.smallEtaleBaseChange ⋙ smallEtaleBaseChange (pullback.snd f g) :=
  smallEtaleBaseChangeCommSq pullback.condition

/-! ### Postcomposition and base change across Cartesian squares -/

section CompMap

variable {X' X Y' Y : Scheme.{u}} {f' : X' ⟶ Y'} {g' : X' ⟶ X} {j : Y' ⟶ Y} {p : X ⟶ Y}

/-- For a Cartesian square $`f' \gg j = g' \gg p` with {lean}`j` étale, base change along {lean}`f'`
followed by postcomposition with {lean}`g'` is canonically isomorphic to postcomposition with
{lean}`j` followed by base change along {lean}`p`. This is the Beck–Chevalley isomorphism
{name}`IsPullback.overPullbackCompMapIso` of the square, lifted through the fully faithful forgetful
functor {lean}`Etale.forget X`. -/
noncomputable def smallEtaleBaseChangeCompMapIso (sq : IsPullback f' g' j p) [Etale j]
    [Etale g'] :
    f'.smallEtaleBaseChange ⋙ g'.smallEtaleMap ≅ j.smallEtaleMap ⋙ p.smallEtaleBaseChange :=
  ((Etale.forgetFullyFaithful X).whiskeringRight _).preimageIso
    (Functor.isoWhiskerLeft (Etale.forget Y') sq.overPullbackCompMapIso)

/-- On underlying schemes, {lean}`smallEtaleBaseChangeCompMapIso sq` is the Beck–Chevalley
isomorphism of the slice categories. -/
theorem smallEtaleBaseChangeCompMapIso_hom_app_left (sq : IsPullback f' g' j p) [Etale j]
    [Etale g'] (V : Y'.Etale) :
    ((smallEtaleBaseChangeCompMapIso sq).hom.app V).left =
      (sq.overPullbackCompMapIso.hom.app ((Etale.forget Y').obj V)).left :=
  (rfl)

/-- The first projection of the forward component of {lean}`smallEtaleBaseChangeCompMapIso sq`. -/
@[simp]
theorem smallEtaleBaseChangeCompMapIso_hom_app_left_fst (sq : IsPullback f' g' j p) [Etale j]
    [Etale g'] (V : Y'.Etale) :
    ((smallEtaleBaseChangeCompMapIso sq).hom.app V).left ≫ pullback.fst (V.hom ≫ j) p =
      pullback.fst V.hom f' :=
  sq.overPullbackCompMapIso_hom_app_left_fst ((Etale.forget Y').obj V)

/-- The second projection of the forward component of {lean}`smallEtaleBaseChangeCompMapIso sq`. -/
@[simp]
theorem smallEtaleBaseChangeCompMapIso_hom_app_left_snd (sq : IsPullback f' g' j p) [Etale j]
    [Etale g'] (V : Y'.Etale) :
    ((smallEtaleBaseChangeCompMapIso sq).hom.app V).left ≫ pullback.snd (V.hom ≫ j) p =
      pullback.snd V.hom f' ≫ g' :=
  sq.overPullbackCompMapIso_hom_app_left_snd ((Etale.forget Y').obj V)

/-- The mate of the postcomposition and base-change comparison of a Cartesian square is the
comparison {name}`smallEtaleBaseChangeCommSq` between its two iterated base changes. -/
theorem mateEquiv_smallEtaleBaseChangeCompMapIso_hom (sq : IsPullback f' g' j p) [Etale j]
    [Etale g'] :
    mateEquiv j.smallEtaleMapBaseChangeAdj g'.smallEtaleMapBaseChangeAdj
        (smallEtaleBaseChangeCompMapIso sq).hom =
      (smallEtaleBaseChangeCommSq sq.w).hom := by
  ext V : 2
  apply (g'.smallEtaleMapBaseChangeAdj.homEquiv _ _).symm.injective
  simp only [Adjunction.homEquiv_counit, mateEquiv_counit]
  apply MorphismProperty.Over.Hom.ext
  rw [Etale.comp_left, Etale.comp_left, smallEtaleMap_map_left,
    smallEtaleMapBaseChangeAdj_counit_app_left]
  let W := j.smallEtaleBaseChange.obj V
  let t := j.smallEtaleMapBaseChangeAdj.counit.app V
  let β := (smallEtaleBaseChangeCommSq sq.w).hom.app V
  let e := ((smallEtaleBaseChangeCompMapIso sq).hom.app W).left
  let m := (p.smallEtaleBaseChange.map t).left
  -- The projection lemmas are composed by hand: the targets of `e` and `m` only reduce to
  -- `pullback` objects after unfolding the site functors, so `simp` cannot reassociate them.
  apply pullback.hom_ext (f := V.hom) (g := p)
  · have h₁ := (Category.assoc e m (pullback.fst V.hom p)).trans
        (congrArg (e ≫ ·) (p.smallEtaleBaseChange_map_left_fst t))
    have h₂ : e ≫ pullback.fst (W.hom ≫ j) p ≫ t.left =
        pullback.fst W.hom f' ≫ pullback.fst V.hom j :=
      (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ t.left) (smallEtaleBaseChangeCompMapIso_hom_app_left_fst sq W)).trans
          (congrArg (_ ≫ ·) (j.smallEtaleMapBaseChangeAdj_counit_app_left V)))
    exact h₁.trans (h₂.trans ((smallEtaleBaseChangeCommSq_hom_app_left_fst_fst sq.w V).symm.trans
      (Category.assoc β.left _ _).symm))
  · have h₁ := (Category.assoc e m (pullback.snd V.hom p)).trans
        (congrArg (e ≫ ·) (p.smallEtaleBaseChange_map_left_snd t))
    exact h₁.trans ((smallEtaleBaseChangeCompMapIso_hom_app_left_snd sq W).trans
      ((smallEtaleBaseChangeCommSq_hom_app_left_fst_snd sq.w V).symm.trans
        (Category.assoc β.left _ _).symm))

end CompMap

end AlgebraicGeometry.Scheme.Hom

/-! ### The contravariant small étale pseudofunctor -/

namespace TauCeti.AlgebraicGeometry.Scheme

open _root_.AlgebraicGeometry

-- Exposed so that `smallEtalePseudofunctor.obj X` and `.map f` unfold to `Cat.of X.as.unop.Etale`
-- and `f.as.unop.smallEtaleBaseChange` for consumers stating componentwise 2-morphism equations.
/-- The contravariant pseudofunctor {lean}`LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u + 1}` sending
each scheme $`X` to its category {forward_lean}`Scheme.Etale X` of étale $`X`-schemes and each
morphism $`f : X \longrightarrow Y` to
{forward_lean}`(Scheme.Hom.smallEtaleBaseChange f : Scheme.Etale Y ⥤ Scheme.Etale X)`, built via
{name}`CategoryTheory.LocallyDiscrete.mkCatPseudofunctor`. -/
@[expose]
noncomputable def smallEtalePseudofunctor :
    LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u + 1} :=
  LocallyDiscrete.mkCatPseudofunctor
    (obj := fun X ↦ Cat.of X.unop.Etale)
    (fun f ↦ f.unop.smallEtaleBaseChange)
    (fun X ↦ Scheme.Hom.smallEtaleBaseChangeId X.unop)
    (fun f g fg hfg ↦ g.unop.smallEtaleBaseChangeComp f.unop fg.unop (Quiver.Hom.op_inj hfg).symm)
    (fun _ _ _ _ _ _ hfg hgh hfgh V ↦
      Scheme.Hom.smallEtaleBaseChangeComp_associativity _ _ _ _ _ _
        (Quiver.Hom.op_inj hgh).symm (Quiver.Hom.op_inj hfg).symm
        (Quiver.Hom.op_inj (Category.comp_eq_of_comp_eq hfg hgh hfgh)).symm
        (Quiver.Hom.op_inj hfgh).symm V)
    (fun _ V ↦ Scheme.Hom.smallEtaleBaseChangeComp_comp_id _ (by simp) V)
    (fun _ V ↦ Scheme.Hom.smallEtaleBaseChangeComp_id_comp _ (by simp) V)

/-- {name}`smallEtalePseudofunctor` evaluates on {lean}`X` to {lean}`Cat.of X.as.unop.Etale`. -/
@[simp]
theorem smallEtalePseudofunctor_obj (X : LocallyDiscrete Scheme.{u}ᵒᵖ) :
    smallEtalePseudofunctor.obj X = Cat.of X.as.unop.Etale :=
  rfl

/-- {name}`smallEtalePseudofunctor` sends a $`1`-morphism {lean}`f` to
{lean}`f.as.unop.smallEtaleBaseChange`. -/
@[simp]
theorem smallEtalePseudofunctor_map_toFunctor {X Y : LocallyDiscrete Scheme.{u}ᵒᵖ} (f : X ⟶ Y) :
    (smallEtalePseudofunctor.map f).toFunctor = f.as.unop.smallEtaleBaseChange :=
  rfl

/-- The forward unit comparison of {name}`smallEtalePseudofunctor` at {lean}`X` is
{lean}`Scheme.Hom.smallEtaleBaseChangeId X.as.unop`. -/
@[simp]
theorem smallEtalePseudofunctor_mapId_hom_toNatTrans_app (X : LocallyDiscrete Scheme.{u}ᵒᵖ)
    (V : X.as.unop.Etale) :
    (smallEtalePseudofunctor.mapId X).hom.toNatTrans.app V =
      (Scheme.Hom.smallEtaleBaseChangeId X.as.unop).hom.app V :=
  rfl

/-- The inverse unit comparison of {name}`smallEtalePseudofunctor` at {lean}`X` is
{lean}`(Scheme.Hom.smallEtaleBaseChangeId X.as.unop).inv`. -/
@[simp]
theorem smallEtalePseudofunctor_mapId_inv_toNatTrans_app (X : LocallyDiscrete Scheme.{u}ᵒᵖ)
    (V : X.as.unop.Etale) :
    (smallEtalePseudofunctor.mapId X).inv.toNatTrans.app V =
      (Scheme.Hom.smallEtaleBaseChangeId X.as.unop).inv.app V :=
  rfl

/-- The forward composition comparison of {name}`smallEtalePseudofunctor` at $`f, g` agrees with
{name (full := AlgebraicGeometry.Scheme.Hom.smallEtaleBaseChangeComp)}`smallEtaleBaseChangeComp`. -/
@[simp]
theorem smallEtalePseudofunctor_mapComp_hom_toNatTrans_app {X Y Z : LocallyDiscrete Scheme.{u}ᵒᵖ}
    (f : X ⟶ Y) (g : Y ⟶ Z) (V : X.as.unop.Etale) :
    (smallEtalePseudofunctor.mapComp f g).hom.toNatTrans.app V =
      ((g.as.unop.smallEtaleBaseChangeComp f.as.unop).hom.app V) :=
  rfl

/-- The inverse composition comparison of {name}`smallEtalePseudofunctor` at $`f, g` agrees with
{forward_lean (ns := AlgebraicGeometry.Scheme.Hom)}`(smallEtaleBaseChangeComp _ _).inv`. -/
@[simp]
theorem smallEtalePseudofunctor_mapComp_inv_toNatTrans_app {X Y Z : LocallyDiscrete Scheme.{u}ᵒᵖ}
    (f : X ⟶ Y) (g : Y ⟶ Z) (V : X.as.unop.Etale) :
    (smallEtalePseudofunctor.mapComp f g).inv.toNatTrans.app V =
      ((g.as.unop.smallEtaleBaseChangeComp f.as.unop).inv.app V) :=
  rfl

end TauCeti.AlgebraicGeometry.Scheme

namespace AlgebraicGeometry.Scheme.Hom

open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat TauCeti.AlgebraicGeometry.Scheme

variable {X Y Z : Scheme.{u}} (a : X ⟶ Y) (b : Y ⟶ Z) (d : X ⟶ Z) (h : a ≫ b = d)

/-- The étale composition comparison is the slice pullback comparison after forgetting. -/
theorem smallEtaleBaseChangeComp_forget_app (U : Z.Etale) :
    (Etale.forget X).mapIso ((a.smallEtaleBaseChangeComp b d h.symm).app U) =
      ((Over.pullbackCompIsoOfEq h).symm.app ((Etale.forget Z).obj U)) := by
  apply Iso.ext
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · apply pullback.hom_ext
    · exact (a.smallEtaleBaseChangeComp_hom_app_left_fst_fst b d h.symm U).trans
        (Over.pullbackCompIsoOfEq_inv_app_left_fst_fst h ((Etale.forget Z).obj U)).symm
    · exact (a.smallEtaleBaseChangeComp_hom_app_left_fst_snd b d h.symm U).trans (by
        erw [Category.assoc, pullback.condition, ← Category.assoc,
          Over.pullbackCompIsoOfEq_inv_app_left_snd h ((Etale.forget Z).obj U)]
        rfl)
  · exact (a.smallEtaleBaseChangeComp_hom_app_left_snd b d h.symm U).trans
      (Over.pullbackCompIsoOfEq_inv_app_left_snd h ((Etale.forget Z).obj U)).symm

private lemma smallEtalePseudofunctor_mapComp'_eq :
    smallEtalePseudofunctor.mapComp' b.op.toLoc a.op.toLoc d.op.toLoc
      (by subst d; rfl) = Cat.Hom.isoMk (a.smallEtaleBaseChangeComp b d h.symm) := by
  subst d
  erw [Pseudofunctor.mapComp'_eq_mapComp]
  rfl

/-- Forgetting the étale property turns coherent pullback of maps into the comparison
used for pullbacks in the scheme over-category. -/
theorem smallEtalePullHom_forget_eq {U V : Z.Etale}
    (φ : b.smallEtaleBaseChange.obj U ⟶ b.smallEtaleBaseChange.obj V) :
    (Etale.forget X).map (pullHom (F := smallEtalePseudofunctor) φ a d d h h) =
      (Over.pullbackCompIsoOfEq h).inv.app ((Etale.forget Z).obj U) ≫
        (Over.pullback a).map ((Etale.forget Y).map φ) ≫
        (Over.pullbackCompIsoOfEq h).hom.app ((Etale.forget Z).obj V) := by
  unfold pullHom
  erw [smallEtalePseudofunctor_mapComp'_eq a b d h,
    Functor.map_comp, Functor.map_comp]
  exact congrArg₂ (· ≫ ·)
    (congrArg Iso.hom (smallEtaleBaseChangeComp_forget_app a b d h U))
    (congrArg (_ ≫ ·) (congrArg Iso.inv (smallEtaleBaseChangeComp_forget_app a b d h V)))

end AlgebraicGeometry.Scheme.Hom
