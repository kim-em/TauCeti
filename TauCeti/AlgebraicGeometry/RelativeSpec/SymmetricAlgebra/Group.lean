/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
public import TauCeti.AlgebraicGeometry.RelativeSpec.SymmetricAlgebra.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The additive group structure of $`\operatorname{Spec}_X(\operatorname{Sym} F)`

For a quasicoherent sheaf $`F` on a scheme $`X`, the relative spectrum
$`\mathbb{V}(F) = \operatorname{Spec}_X(\operatorname{Sym} F)` represents the functor
$`T \mapsto \operatorname{Hom}_{\mathcal{O}_X}(F, q_* \mathcal{O}_T)` on schemes
$`q : T \longrightarrow X` over $`X`
({forward_lean (ns := TauCeti.AlgebraicGeometry)}`relativeSpecSymmetricAlgebraHomEquiv`). These hom
sets are abelian groups, and composing with a morphism over $`X` is additive, so by the Yoneda lemma
$`\mathbb{V}(F)` is a commutative group object of the cartesian monoidal category
{name (full := CategoryTheory.Over)}`Over` $`X`, a commutative group scheme over $`X` (Stacks
Project, Tag 01M1, and EGA II, 1.7). Its zero section $`X \longrightarrow \mathbb{V}(F)` corresponds
to the zero map $`F \longrightarrow \mathcal{O}_X`, and its addition
$`\mathbb{V}(F) \times_X \mathbb{V}(F) \longrightarrow \mathbb{V}(F)` corresponds to the sum of the
maps $`F \longrightarrow q_* \mathcal{O}` of the two projections. The group structure is natural in
$`F`.

## Main declarations

* {forward}`TauCeti.AlgebraicGeometry.addGrpObjRelativeSpecSymmetricAlgebra` and
  {forward}`TauCeti.AlgebraicGeometry.isCommAddMonObjRelativeSpecSymmetricAlgebra`:
  $`\operatorname{Spec}_X(\operatorname{Sym} F)` is a commutative additive group object of
  {name (full := CategoryTheory.Over)}`Over` $`X`;
* {forward}`TauCeti.AlgebraicGeometry.relativeSpecSymmetricAlgebraHomAddEquiv`: its group of
  $`T`-points is the group $`\operatorname{Hom}(F, q_* \mathcal{O}_T)`, naturally in $`T` and in
  $`F`;
* {forward}`TauCeti.AlgebraicGeometry.relativeSpecSymmetricAlgebraPullbackHomAddEquiv`:
  equivalently, the group $`\operatorname{Hom}(q^* F, \mathcal{O}_T)` of linear functionals on
  $`q^* F`;
* {forward}`TauCeti.AlgebraicGeometry.relativeSpecSymmetricAlgebraHomAddEquiv_zero_eq_zero` and
  {forward}`TauCeti.AlgebraicGeometry.relativeSpecSymmetricAlgebraHomAddEquiv_add_eq_add_fst_snd`:
  the zero section and the addition morphism in terms of module maps;
* {forward}`TauCeti.AlgebraicGeometry.isAddMonHom_relativeSpec_map` and
  {forward}`TauCeti.AlgebraicGeometry.relativeSpecSymmetricAlgebraAddGrp`: a map
  $`F' \longrightarrow F` induces a homomorphism of group schemes
  $`\operatorname{Spec}_X(\operatorname{Sym} F) \longrightarrow \operatorname{Spec}_X(\operatorname{Sym} F')`,
  functorially.

## References

* The Stacks Project, [Tag 01M1](https://stacks.math.columbia.edu/tag/01M1).
* A. Grothendieck, J. Dieudonné, _Éléments de géométrie algébrique II_, 1.7.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite AddMonObj

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

noncomputable section

variable {X : Scheme.{u}}

variable (X) in
/-- The presheaf of abelian groups $`T \mapsto \operatorname{Hom}(F, q_* \mathcal{O}_T)` on schemes
$`q : T \longrightarrow X` over {lean}`X`, contravariant in the quasicoherent sheaf $`F`. By the
adjunction between pullback and pushforward, these are the linear functionals
$`q^* F \longrightarrow \mathcal{O}_T`. -/
-- exposed so that its groups are seen to be groups of module maps `F ⟶ q_* 𝒪_T`
@[expose]
def linearFunctionalsPresheaf : (QuasicoherentSheaf X)ᵒᵖ ⥤ (Over X)ᵒᵖ ⥤ AddCommGrpCat.{u} :=
  (ObjectProperty.ι _ : QuasicoherentSheaf X ⥤ X.Modules).op ⋙ preadditiveCoyoneda ⋙
    (Functor.whiskeringLeft _ _ _).obj (overFunctions X ⋙ CommMon.forget X.Modules)

/-- The restriction maps of {name}`linearFunctionalsPresheaf` compose a module map
$`F \longrightarrow q_* \mathcal{O}_T` with pullback of regular functions along a morphism
$`g : T' \longrightarrow T` over {lean}`X`. -/
@[simp]
lemma linearFunctionalsPresheaf_obj_map_apply (F : (QuasicoherentSheaf X)ᵒᵖ) {T' T : Over X}
    (g : T' ⟶ T) (φ : ToType (((linearFunctionalsPresheaf X).obj F).obj (op T))) :
    ((linearFunctionalsPresheaf X).obj F).map g.op φ =
      (φ : F.unop.obj ⟶ (Scheme.Modules.pushforward T.hom).obj (𝟙_ T.left.Modules)) ≫
        (Scheme.Hom.pushforwardStructureAlgebraMap g.left (Over.w g)).hom.hom :=
  (rfl)

/-- The map of {name}`linearFunctionalsPresheaf` induced by $`a : F' \longrightarrow F` precomposes
module maps with {lean}`a`. -/
@[simp]
lemma linearFunctionalsPresheaf_map_app_apply {F' F : QuasicoherentSheaf X} (a : F' ⟶ F)
    (T : (Over X)ᵒᵖ) (φ : ToType (((linearFunctionalsPresheaf X).obj (op F)).obj T)) :
    ((linearFunctionalsPresheaf X).map a.op).app T φ =
      a.hom ≫ (φ : F.obj ⟶ (Scheme.Modules.pushforward T.unop.hom).obj
        (𝟙_ T.unop.left.Modules)) :=
  (rfl)

variable (F : QuasicoherentSheaf X)

/-- $`\operatorname{Spec}_X(\operatorname{Sym} F)` represents the presheaf
$`T \mapsto \operatorname{Hom}(F, q_* \mathcal{O}_T)`. -/
def relativeSpecSymmetricAlgebraRepresentableBy :
    ((linearFunctionalsPresheaf X).obj (op F) ⋙ forget _).RepresentableBy
      ((MorphismProperty.Over.forget _ _ X).obj
        ((relativeSpec X).obj (op ((symmetricAlgebra X).obj F)))) where
  homEquiv {T} := relativeSpecSymmetricAlgebraHomEquiv F T
  homEquiv_comp g t := relativeSpecSymmetricAlgebraHomEquiv_comp F g t

/-- *$`\operatorname{Spec}_X(\operatorname{Sym} F)` is an additive group scheme over {lean}`X`.* Its
group structure, as an object of the cartesian monoidal category {lean}`Over X`, is the one for
which $`T`-points form the group $`\operatorname{Hom}(F, q_* \mathcal{O}_T)`
({forward}`relativeSpecSymmetricAlgebraHomAddEquiv`). -/
instance addGrpObjRelativeSpecSymmetricAlgebra :
    AddGrpObj ((MorphismProperty.Over.forget _ _ X).obj
      ((relativeSpec X).obj (op ((symmetricAlgebra X).obj F)))) :=
  .ofRepresentableBy _ ((linearFunctionalsPresheaf X).obj (op F) ⋙ forget₂ _ _)
    (relativeSpecSymmetricAlgebraRepresentableBy F)

/-- *The group of points of $`\operatorname{Spec}_X(\operatorname{Sym} F)`.* For a scheme
$`q : T \longrightarrow X` over {lean}`X`, the group of morphisms
$`T \longrightarrow \operatorname{Spec}_X(\operatorname{Sym} F)` over {lean}`X`, for the additive
group structure of {name}`addGrpObjRelativeSpecSymmetricAlgebra`, is the group
$`\operatorname{Hom}(F, q_* \mathcal{O}_T)` of module maps. -/
def relativeSpecSymmetricAlgebraHomAddEquiv (T : Over X) :
    (T ⟶ (MorphismProperty.Over.forget _ _ X).obj
        ((relativeSpec X).obj (op ((symmetricAlgebra X).obj F)))) ≃+
      ToType (((linearFunctionalsPresheaf X).obj (op F)).obj (op T)) where
  toEquiv := (relativeSpecSymmetricAlgebraRepresentableBy F).homEquiv'
  map_add' := ((yonedaAddGrpObjIsoOfRepresentableBy _
    ((linearFunctionalsPresheaf X).obj (op F) ⋙ forget₂ _ _)
      (relativeSpecSymmetricAlgebraRepresentableBy F)).hom.app (op T)).hom.map_add

/-- The module map of a point of $`\operatorname{Spec}_X(\operatorname{Sym} F)` in the group
$`\operatorname{Hom}(F, q_* \mathcal{O}_T)` is the one given by the universal property
{name}`relativeSpecSymmetricAlgebraHomEquiv`. -/
lemma relativeSpecSymmetricAlgebraHomAddEquiv_apply (T : Over X)
    (t : T ⟶ (MorphismProperty.Over.forget _ _ X).obj
      ((relativeSpec X).obj (op ((symmetricAlgebra X).obj F)))) :
    relativeSpecSymmetricAlgebraHomAddEquiv F T t = relativeSpecSymmetricAlgebraHomEquiv F T t :=
  (rfl)

/-- The point of $`\operatorname{Spec}_X(\operatorname{Sym} F)` of a module map in
$`\operatorname{Hom}(F, q_* \mathcal{O}_T)` is the one given by the universal property
{name}`relativeSpecSymmetricAlgebraHomEquiv`. -/
lemma relativeSpecSymmetricAlgebraHomAddEquiv_symm_apply (T : Over X)
    (φ : ToType (((linearFunctionalsPresheaf X).obj (op F)).obj (op T))) :
    (relativeSpecSymmetricAlgebraHomAddEquiv F T).symm φ =
      (relativeSpecSymmetricAlgebraHomEquiv F T).symm φ :=
  (rfl)

/-- The module map of a sum of points of $`\operatorname{Spec}_X(\operatorname{Sym} F)` is the sum
of their module maps. -/
lemma relativeSpecSymmetricAlgebraHomEquiv_add (T : Over X)
    (t₁ t₂ : T ⟶ (MorphismProperty.Over.forget _ _ X).obj
      ((relativeSpec X).obj (op ((symmetricAlgebra X).obj F)))) :
    relativeSpecSymmetricAlgebraHomEquiv F T (t₁ + t₂) =
      -- the sum is taken in the group `Hom(F, q_* 𝒪_T)` of `linearFunctionalsPresheaf`: instance
      -- search finds no addition on these morphisms, whose source is a `SheafOfModules` and whose
      -- target is an object of `X.Modules`
      HAdd.hAdd (α := ToType (((linearFunctionalsPresheaf X).obj (op F)).obj (op T)))
        (β := ToType (((linearFunctionalsPresheaf X).obj (op F)).obj (op T)))
        (relativeSpecSymmetricAlgebraHomEquiv F T t₁)
        (relativeSpecSymmetricAlgebraHomEquiv F T t₂) :=
  map_add (relativeSpecSymmetricAlgebraHomAddEquiv F T) t₁ t₂

/-- The isomorphism {name}`relativeSpecSymmetricAlgebraHomAddEquiv` is natural in the scheme over
{lean}`X`: composing with $`g : T' \longrightarrow T` over {lean}`X` corresponds to composing the
module map with pullback of regular functions along {lean}`g`. -/
lemma relativeSpecSymmetricAlgebraHomAddEquiv_comp {T' T : Over X} (g : T' ⟶ T)
    (t : T ⟶ (MorphismProperty.Over.forget _ _ X).obj
      ((relativeSpec X).obj (op ((symmetricAlgebra X).obj F)))) :
    relativeSpecSymmetricAlgebraHomAddEquiv F T' (g ≫ t) =
      ((linearFunctionalsPresheaf X).obj (op F)).map g.op
        (relativeSpecSymmetricAlgebraHomAddEquiv F T t) :=
  (relativeSpecSymmetricAlgebraRepresentableBy F).homEquiv'_comp g t

/-- The zero section $`X \longrightarrow \operatorname{Spec}_X(\operatorname{Sym} F)` corresponds to
the zero module map from {lean}`F` to the pushforward of $`\mathcal{O}_X` along the identity. -/
lemma relativeSpecSymmetricAlgebraHomAddEquiv_zero_eq_zero :
    relativeSpecSymmetricAlgebraHomAddEquiv F (𝟙_ (Over X))
      (ζ : 𝟙_ (Over X) ⟶ (MorphismProperty.Over.forget _ _ X).obj
        ((relativeSpec X).obj (op ((symmetricAlgebra X).obj F)))) = 0 :=
  -- `ζ` is by definition `homEquiv'.symm 0`, the `zero` field of `AddMonObj.ofRepresentableBy`
  (relativeSpecSymmetricAlgebraRepresentableBy F).homEquiv'.apply_symm_apply 0

/-- The addition morphism
$`\operatorname{Spec}_X(\operatorname{Sym} F) \times_X \operatorname{Spec}_X(\operatorname{Sym} F) \longrightarrow \operatorname{Spec}_X(\operatorname{Sym} F)`
corresponds to the sum of the module maps of the two projections. -/
lemma relativeSpecSymmetricAlgebraHomAddEquiv_add_eq_add_fst_snd :
    relativeSpecSymmetricAlgebraHomAddEquiv F _
      (σ : _ ⟶ (MorphismProperty.Over.forget _ _ X).obj
        ((relativeSpec X).obj (op ((symmetricAlgebra X).obj F)))) =
      relativeSpecSymmetricAlgebraHomAddEquiv F _ (fst _ _) +
        relativeSpecSymmetricAlgebraHomAddEquiv F _ (snd _ _) :=
  -- `σ` is by definition `homEquiv'.symm (homEquiv' (fst _ _) + homEquiv' (snd _ _))`, the `add`
  -- field of `AddMonObj.ofRepresentableBy`
  (relativeSpecSymmetricAlgebraRepresentableBy F).homEquiv'.apply_symm_apply _

/-- The module map of a morphism {lean}`f` into
$`\operatorname{Spec}_X(\operatorname{Sym} F) \times_X \operatorname{Spec}_X(\operatorname{Sym} F)`
followed by the addition morphism is the sum of the module maps of the two components of {lean}`f`.
-/
lemma relativeSpecSymmetricAlgebraHomAddEquiv_comp_add_eq_add_comp_fst_comp_snd {T : Over X}
    (f : T ⟶ (MorphismProperty.Over.forget _ _ X).obj
        ((relativeSpec X).obj (op ((symmetricAlgebra X).obj F))) ⊗
      (MorphismProperty.Over.forget _ _ X).obj
        ((relativeSpec X).obj (op ((symmetricAlgebra X).obj F)))) :
    relativeSpecSymmetricAlgebraHomAddEquiv F T (f ≫ σ) =
      relativeSpecSymmetricAlgebraHomAddEquiv F T (f ≫ fst _ _) +
        relativeSpecSymmetricAlgebraHomAddEquiv F T (f ≫ snd _ _) := by
  simp only [relativeSpecSymmetricAlgebraHomAddEquiv_comp,
    relativeSpecSymmetricAlgebraHomAddEquiv_add_eq_add_fst_snd, map_add]

/-- *The additive group structure of $`\operatorname{Spec}_X(\operatorname{Sym} F)` is commutative.*
-/
instance isCommAddMonObjRelativeSpecSymmetricAlgebra :
    IsCommAddMonObj ((MorphismProperty.Over.forget _ _ X).obj
      ((relativeSpec X).obj (op ((symmetricAlgebra X).obj F)))) where
  add_comm := (relativeSpecSymmetricAlgebraHomAddEquiv F _).injective (by
    simp only [relativeSpecSymmetricAlgebraHomAddEquiv_comp_add_eq_add_comp_fst_comp_snd,
      braiding_hom_fst, braiding_hom_snd,
      relativeSpecSymmetricAlgebraHomAddEquiv_add_eq_add_fst_snd]
    exact add_comm _ _)

/-- The isomorphism {name}`relativeSpecSymmetricAlgebraHomAddEquiv` is natural in the quasicoherent
sheaf: composing with the relative-spectrum map of $`\operatorname{Sym} a` for
$`a : F' \longrightarrow F` corresponds to precomposing the module map with {lean}`a`. -/
lemma relativeSpecSymmetricAlgebraHomAddEquiv_comp_relativeSpec_map {F' F : QuasicoherentSheaf X}
    (a : F' ⟶ F) (T : Over X) (t : T ⟶ (MorphismProperty.Over.forget _ _ X).obj
      ((relativeSpec X).obj (op ((symmetricAlgebra X).obj F)))) :
    relativeSpecSymmetricAlgebraHomAddEquiv F' T
        (t ≫ (MorphismProperty.Over.forget _ _ X).map
          ((relativeSpec X).map ((symmetricAlgebra X).map a).op)) =
      ((linearFunctionalsPresheaf X).map a.op).app (op T)
        (relativeSpecSymmetricAlgebraHomAddEquiv F T t) :=
  relativeSpecSymmetricAlgebraHomEquiv_comp_relativeSpec_map a T t

/-- *The morphism
$`\operatorname{Spec}_X(\operatorname{Sym} F) \longrightarrow \operatorname{Spec}_X(\operatorname{Sym} F')`
induced by $`a : F' \longrightarrow F` is a homomorphism of group schemes over {lean}`X`.* -/
instance isAddMonHom_relativeSpec_map {F' F : QuasicoherentSheaf X} (a : F' ⟶ F) :
    IsAddMonHom ((MorphismProperty.Over.forget _ _ X).map
      ((relativeSpec X).map ((symmetricAlgebra X).map a).op)) where
  zero_hom := (relativeSpecSymmetricAlgebraHomAddEquiv F' _).injective (by
    rw [relativeSpecSymmetricAlgebraHomAddEquiv_comp_relativeSpec_map,
      relativeSpecSymmetricAlgebraHomAddEquiv_zero_eq_zero,
      relativeSpecSymmetricAlgebraHomAddEquiv_zero_eq_zero, map_zero])
  add_hom := (relativeSpecSymmetricAlgebraHomAddEquiv F' _).injective (by
    -- both sides have module map `a ≫ φ₁ + a ≫ φ₂`, for `φᵢ` the module maps of the projections
    simp only [relativeSpecSymmetricAlgebraHomAddEquiv_comp_add_eq_add_comp_fst_comp_snd,
      tensorHom_fst, tensorHom_snd, relativeSpecSymmetricAlgebraHomAddEquiv_comp_relativeSpec_map,
      relativeSpecSymmetricAlgebraHomAddEquiv_add_eq_add_fst_snd, map_add])

variable (X) in
/-- $`F \mapsto \operatorname{Spec}_X(\operatorname{Sym} F)` as a contravariant functor from
quasicoherent sheaves on {lean}`X` to group schemes over {lean}`X`: the relative-spectrum map of
$`\operatorname{Sym} a` for $`a : F' \longrightarrow F` is a homomorphism of group schemes by
{name}`isAddMonHom_relativeSpec_map`. Each object is moreover commutative, by
{name}`isCommAddMonObjRelativeSpecSymmetricAlgebra`. -/
-- exposed so that its underlying objects are seen to be those of relative Spec: without this, the
-- statement of `relativeSpecSymmetricAlgebraAddGrp_map_hom_hom` does not typecheck
@[expose]
def relativeSpecSymmetricAlgebraAddGrp : (QuasicoherentSheaf X)ᵒᵖ ⥤ AddGrp (Over X) where
  obj F := .mk ((MorphismProperty.Over.forget _ _ X).obj
    ((relativeSpec X).obj (op ((symmetricAlgebra X).obj F.unop))))
  map a := AddGrp.ofHom ((MorphismProperty.Over.forget _ _ X).map
    ((relativeSpec X).map ((symmetricAlgebra X).map a.unop).op))
  map_id F := by
    ext1
    simp
  map_comp a b := by
    ext1
    simp

/-- The group scheme {lean}`(relativeSpecSymmetricAlgebraAddGrp X).obj F` is
$`\operatorname{Spec}_X(\operatorname{Sym} F)`. -/
@[simp]
lemma relativeSpecSymmetricAlgebraAddGrp_obj_X (F : (QuasicoherentSheaf X)ᵒᵖ) :
    ((relativeSpecSymmetricAlgebraAddGrp X).obj F).X = (MorphismProperty.Over.forget _ _ X).obj
      ((relativeSpec X).obj (op ((symmetricAlgebra X).obj F.unop))) :=
  (rfl)

/-- The homomorphism of group schemes {lean}`(relativeSpecSymmetricAlgebraAddGrp X).map a` is the
relative-spectrum map of $`\operatorname{Sym} a`. -/
@[simp]
lemma relativeSpecSymmetricAlgebraAddGrp_map_hom_hom {F G : (QuasicoherentSheaf X)ᵒᵖ}
    (a : F ⟶ G) :
    ((relativeSpecSymmetricAlgebraAddGrp X).map a).hom.hom =
      (MorphismProperty.Over.forget _ _ X).map
        ((relativeSpec X).map ((symmetricAlgebra X).map a.unop).op) :=
  (rfl)

/-- *The group of points of $`\operatorname{Spec}_X(\operatorname{Sym} F)` as linear functionals.*
For a scheme $`q : T \longrightarrow X` over {lean}`X`, the group of morphisms
$`T \longrightarrow \operatorname{Spec}_X(\operatorname{Sym} F)` over {lean}`X` is the group of
morphisms of $`\mathcal{O}_T`-modules $`q^* F \longrightarrow \mathcal{O}_T`. It is
{name}`relativeSpecSymmetricAlgebraHomAddEquiv` followed by the adjunction between pullback and
pushforward of modules. -/
def relativeSpecSymmetricAlgebraPullbackHomAddEquiv (T : Over X) :
    (T ⟶ (MorphismProperty.Over.forget _ _ X).obj
        ((relativeSpec X).obj (op ((symmetricAlgebra X).obj F)))) ≃+
      ((Scheme.Modules.pullback T.hom).obj F.obj ⟶ 𝟙_ T.left.Modules) :=
  (relativeSpecSymmetricAlgebraHomAddEquiv F T).trans
    ((Scheme.Modules.pullbackPushforwardAdjunction T.hom).homAddEquiv _ _).symm

/-- The linear functional of a point of $`\operatorname{Spec}_X(\operatorname{Sym} F)` in the group
$`\operatorname{Hom}(q^* F, \mathcal{O}_T)` is the one given by
{name}`relativeSpecSymmetricAlgebraPullbackHomEquiv`. -/
lemma relativeSpecSymmetricAlgebraPullbackHomAddEquiv_apply (T : Over X)
    (t : T ⟶ (MorphismProperty.Over.forget _ _ X).obj
      ((relativeSpec X).obj (op ((symmetricAlgebra X).obj F)))) :
    relativeSpecSymmetricAlgebraPullbackHomAddEquiv F T t =
      relativeSpecSymmetricAlgebraPullbackHomEquiv F T t :=
  (relativeSpecSymmetricAlgebraPullbackHomEquiv_apply F T t).symm

/-- The point of $`\operatorname{Spec}_X(\operatorname{Sym} F)` of a linear functional in the group
$`\operatorname{Hom}(q^* F, \mathcal{O}_T)` is the one given by
{name}`relativeSpecSymmetricAlgebraPullbackHomEquiv`. -/
lemma relativeSpecSymmetricAlgebraPullbackHomAddEquiv_symm_apply (T : Over X)
    (φ : (Scheme.Modules.pullback T.hom).obj F.obj ⟶ 𝟙_ T.left.Modules) :
    (relativeSpecSymmetricAlgebraPullbackHomAddEquiv F T).symm φ =
      (relativeSpecSymmetricAlgebraPullbackHomEquiv F T).symm φ :=
  (relativeSpecSymmetricAlgebraPullbackHomEquiv_symm_apply F T φ).symm

end

end TauCeti.AlgebraicGeometry
