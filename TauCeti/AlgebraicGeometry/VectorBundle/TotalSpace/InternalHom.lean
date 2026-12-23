/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.VectorBundle.Sections
public import TauCeti.CategoryTheory.Monoidal.Closed.Curry
import scripts.DocRoles

set_option doc.verso true

/-!
# Points of the total spaces of internal-Hom and dual bundles

For finite locally free sheaves $`E` and $`F` on a scheme $`X`, the internal Hom
$`\mathcal{H}om(E, F)` is finite locally free, and its geometric total space
$`\mathbb{V}(\mathcal{H}om(E, F)) = \operatorname{Spec}_X(\operatorname{Sym} \mathcal{H}om(E, F)^\vee)`
is the vector bundle of homomorphisms from $`E` to $`F`. This file identifies its points: for a
scheme $`q : T \longrightarrow X` over $`X`, morphisms
$`T \longrightarrow \mathbb{V}(\mathcal{H}om(E, F))` over $`X` correspond to morphisms
$`q^* E \longrightarrow q^* F` of $`\mathcal{O}_T`-modules
({forward (full := TauCeti.AlgebraicGeometry.totalSpaceIhomHomEquiv)}`totalSpaceIhomHomEquiv`). The
correspondence is natural in both bundles: postcomposition with $`b : F \longrightarrow F'` acts on
points as $`q^* b` acts on morphisms, and precomposition with $`a : E \longrightarrow E'` acts as
$`q^* a`
({forward (full := TauCeti.AlgebraicGeometry.totalSpaceIhomHomEquiv_comp_map_ihom_map)}`totalSpaceIhomHomEquiv_comp_map_ihom_map`,
{forward (full := TauCeti.AlgebraicGeometry.totalSpaceIhomHomEquiv_comp_map_pre_app)}`totalSpaceIhomHomEquiv_comp_map_pre_app`).
Over the identity of $`X`, the sections of $`\mathbb{V}(\mathcal{H}om(E, F)) \to X` are the
morphisms $`E \longrightarrow F`
({forward (full := TauCeti.AlgebraicGeometry.totalSpaceIhomSectionEquiv)}`totalSpaceIhomSectionEquiv`).

Taking $`F = \mathcal{O}_X` gives the dual bundle: points $`T \longrightarrow \mathbb{V}(E^\vee)`
over $`X` are linear functionals $`q^* E \longrightarrow \mathcal{O}_T`
({forward (full := TauCeti.AlgebraicGeometry.totalSpaceDualHomEquiv)}`totalSpaceDualHomEquiv`), and
sections of $`\mathbb{V}(E^\vee) \to X` are linear functionals $`E \longrightarrow \mathcal{O}_X`.
This description of the points of $`\mathbb{V}(E^\vee)` agrees with the section-valued one of
$`\operatorname{totalSpaceHomEquiv}(\operatorname{dual}(E))`: evaluating the section of a point
$`e'` of $`\mathbb{V}(E^\vee)` by the linear functional on $`q^* E^\vee` of a point $`e` of
$`\mathbb{V}(E)` is applying the linear functional of $`e'` to the section of $`e`
({forward (full := TauCeti.AlgebraicGeometry.totalSpaceHomEquiv_dual_comp_functional)}`totalSpaceHomEquiv_dual_comp_functional`).

Through the biduality $`E \cong E^{\vee\vee}`
({name (full := TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.evalIso)}`FiniteLocallyFreeSheaf.evalIso`),
the two descriptions of the points of $`\mathbb{V}(E^\vee)` and of $`\mathbb{V}(E)` by linear
functionals correspond. The linear functional on $`q^* E` of a point $`e'` of
$`\mathbb{V}(E^\vee) = \operatorname{Spec}_X(\operatorname{Sym} E^{\vee\vee})` is its linear
functional on $`q^* E^{\vee\vee}` precomposed with $`q^*` of biduality
({forward (full := TauCeti.AlgebraicGeometry.totalSpaceDualHomEquiv_eq_pullback_map_evalIso_hom_comp)}`totalSpaceDualHomEquiv_eq_pullback_map_evalIso_hom_comp`).
Dually, the image of a point $`e` of $`\mathbb{V}(E)` in $`\mathbb{V}(E^{\vee\vee})` has as linear
functional on $`q^* E^\vee` the linear functional of $`e`
({forward (full := TauCeti.AlgebraicGeometry.totalSpaceDualHomEquiv_comp_map_evalIso_hom)}`totalSpaceDualHomEquiv_comp_map_evalIso_hom`).

The bijections combine the section-valued universal property
{forward_lean (ns := TauCeti.AlgebraicGeometry)}`totalSpaceHomEquiv` of the total space with the
base change $`q^* \mathcal{H}om(E, F) \cong \mathcal{H}om(q^* E, q^* F)` for finite locally free
$`E`
({name (full := TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullbackIhomIso)}`FiniteLocallyFreeSheaf.pullbackIhomIso`)
and Mathlib's identification
{name (full := CategoryTheory.MonoidalClosed.curryHomEquiv')}`MonoidalClosed.curryHomEquiv'` of
global sections of an internal Hom with morphisms.

Here $`\mathbb{V}(E)` means $`\operatorname{Spec}_X(\operatorname{Sym} E^\vee)`, covariantly in the
sheaf of sections $`E`; see {name}`TauCeti.AlgebraicGeometry.totalSpaceScheme`. In the convention
$`V(F) = \operatorname{Spec}_X(\operatorname{Sym} F)` of the references,
$`\mathbb{V}(\mathcal{H}om(E, F))` is $`V(\mathcal{H}om(E, F)^\vee)`.

## References

* A. Grothendieck, J. Dieudonné, _Éléments de géométrie algébrique II_, 1.7.
* The Stacks Project, [Tag 01M1](https://stacks.math.columbia.edu/tag/01M1).
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry FiniteLocallyFreeSheaf

universe u

noncomputable section

variable {X : Scheme.{u}}

/-- *Points of the internal-Hom bundle are bundle maps.* For finite locally free sheaves {lean}`E`
and {lean}`F` on {lean}`X` and a scheme $`q : T \longrightarrow X` over {lean}`X`, morphisms
$`T \longrightarrow \mathbb{V}(\mathcal{H}om(E, F))` over {lean}`X` correspond to morphisms
$`q^* E \longrightarrow q^* F` of $`\mathcal{O}_T`-modules. -/
def totalSpaceIhomHomEquiv (E F : FiniteLocallyFreeSheaf X) (T : Over X) :
    (T ⟶ (MorphismProperty.Over.forget _ _ X).obj ((totalSpaceScheme X).obj ((ihom E).obj F))) ≃
      ((Scheme.Modules.pullback T.hom).obj E.obj ⟶ (Scheme.Modules.pullback T.hom).obj F.obj) :=
  (totalSpaceHomEquiv ((ihom E).obj F) T).trans <|
    ((Iso.refl _).homCongr ((pullbackIhomIso E T.hom).app F.obj)).trans curryHomEquiv'.symm

/-- The morphism of a point $`t : T \longrightarrow \mathbb{V}(\mathcal{H}om(E, F))` is obtained
from the section of $`q^* \mathcal{H}om(E, F)` given by {lean}`t`: the base-change comparison
carries it to a section of $`\mathcal{H}om(q^* E, q^* F)`, which is then uncurried. -/
theorem totalSpaceIhomHomEquiv_apply (E F : FiniteLocallyFreeSheaf X) (T : Over X)
    (t : T ⟶ (MorphismProperty.Over.forget _ _ X).obj ((totalSpaceScheme X).obj ((ihom E).obj F))) :
    totalSpaceIhomHomEquiv E F T t =
      uncurry' (totalSpaceHomEquiv ((ihom E).obj F) T t ≫
        ((Scheme.Modules.pullback T.hom).ihomComparison E.obj).app F.obj) :=
  -- Unfolding the bijection leaves the identity of the conjugation by `Iso.refl`.
  congrArg uncurry' ((Category.id_comp _).trans
    (congrArg (_ ≫ ·) (NatTrans.congr_app (pullbackIhomIso_hom E T.hom) F.obj)))

/-- The point of $`\mathbb{V}(\mathcal{H}om(E, F))` of a morphism
$`\varphi : q^* E \longrightarrow q^* F` is the point whose section of
$`q^* \mathcal{H}om(E, F) \cong \mathcal{H}om(q^* E, q^* F)` is the curried form of {lean}`φ`. -/
theorem totalSpaceIhomHomEquiv_symm_apply (E F : FiniteLocallyFreeSheaf X) (T : Over X)
    (φ : (Scheme.Modules.pullback T.hom).obj E.obj ⟶ (Scheme.Modules.pullback T.hom).obj F.obj) :
    (totalSpaceIhomHomEquiv E F T).symm φ =
      (totalSpaceHomEquiv ((ihom E).obj F) T).symm
        (curry' φ ≫ (pullbackIhomIso E T.hom).inv.app F.obj) := by
  rw [Equiv.symm_apply_eq, totalSpaceIhomHomEquiv_apply, Equiv.apply_symm_apply,
    ← pullbackIhomIso_hom]
  -- `rw` cannot cancel the isomorphism here: the composite mixes the `X.Modules` and functor
  -- composition forms of its objects, so the cancellation is applied as a term.
  exact (uncurry'_curry' φ).symm.trans (congrArg uncurry' ((Category.comp_id _).symm.trans
    ((congrArg (curry' φ ≫ ·) (Iso.inv_hom_id_app (pullbackIhomIso E T.hom) F.obj)).symm.trans
      (Category.assoc _ _ _).symm)))

/-- *Naturality in the target bundle.* Composing a point of $`\mathbb{V}(\mathcal{H}om(E, F))` with
the map of total spaces induced by postcomposition with $`b : F \longrightarrow F'` corresponds to
postcomposing its morphism $`q^* E \longrightarrow q^* F` with $`q^* b`. -/
theorem totalSpaceIhomHomEquiv_comp_map_ihom_map (E : FiniteLocallyFreeSheaf X)
    {F F' : FiniteLocallyFreeSheaf X} (b : F ⟶ F') (T : Over X)
    (t : T ⟶ (MorphismProperty.Over.forget _ _ X).obj ((totalSpaceScheme X).obj ((ihom E).obj F))) :
    totalSpaceIhomHomEquiv E F' T (t ≫ (MorphismProperty.Over.forget _ _ X).map
        ((totalSpaceScheme X).map ((ihom E).map b))) =
      totalSpaceIhomHomEquiv E F T t ≫ (Scheme.Modules.pullback T.hom).map b.hom := by
  rw [totalSpaceIhomHomEquiv_apply, totalSpaceIhomHomEquiv_apply, totalSpaceHomEquiv_comp_map]
  -- Compare curried forms: postcomposition with `q^* b` becomes the internal-Hom map, which
  -- commutes with the base-change comparison.
  apply curry'_injective
  rw [curry'_uncurry', ← curry'_ihom_map, curry'_uncurry']
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    (((Scheme.Modules.pullback T.hom).ihomComparison E.obj).naturality b.hom)).trans
      (Category.assoc _ _ _).symm)

/-- *Naturality in the source bundle.* Composing a point of $`\mathbb{V}(\mathcal{H}om(E', F))` with
the map of total spaces induced by precomposition with $`a : E \longrightarrow E'` corresponds to
precomposing its morphism $`q^* E' \longrightarrow q^* F` with $`q^* a`. -/
theorem totalSpaceIhomHomEquiv_comp_map_pre_app {E E' : FiniteLocallyFreeSheaf X} (a : E ⟶ E')
    (F : FiniteLocallyFreeSheaf X) (T : Over X)
    (t : T ⟶ (MorphismProperty.Over.forget _ _ X).obj
      ((totalSpaceScheme X).obj ((ihom E').obj F))) :
    totalSpaceIhomHomEquiv E F T (t ≫ (MorphismProperty.Over.forget _ _ X).map
        ((totalSpaceScheme X).map ((pre a).app F))) =
      (Scheme.Modules.pullback T.hom).map a.hom ≫ totalSpaceIhomHomEquiv E' F T t := by
  rw [totalSpaceIhomHomEquiv_apply, totalSpaceIhomHomEquiv_apply, totalSpaceHomEquiv_comp_map,
    ObjectProperty.pre_app_hom]
  -- Compare curried forms: precomposition with `q^* a` becomes precomposition of internal Homs,
  -- which commutes with the base-change comparison.
  apply curry'_injective
  rw [curry'_uncurry', ← curry'_pre_app, curry'_uncurry']
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    ((Scheme.Modules.pullback T.hom).map_pre_app_comp_ihomComparison_app a.hom F.obj)).trans
      (Category.assoc _ _ _).symm)

/-- *Sections of the internal-Hom bundle are bundle maps.* Sections of
$`\mathbb{V}(\mathcal{H}om(E, F)) \to X`, represented by morphisms from the identity of {lean}`X` in
{lean}`Over X`, correspond to morphisms $`E \longrightarrow F` of finite locally free sheaves. -/
def totalSpaceIhomSectionEquiv (E F : FiniteLocallyFreeSheaf X) :
    (Over.mk (𝟙 X) ⟶
      (MorphismProperty.Over.forget _ _ X).obj ((totalSpaceScheme X).obj ((ihom E).obj F))) ≃
        (E ⟶ F) :=
  (totalSpaceSectionEquiv ((ihom E).obj F)).trans <|
    ((ObjectProperty.fullyFaithfulι (Scheme.Modules.isFiniteLocallyFree X)).homEquiv
      (X := 𝟙_ _) (Y := (ihom E).obj F)).symm.trans curryHomEquiv'.symm

/-- The bundle map of a section of $`\mathbb{V}(\mathcal{H}om(E, F)) \to X` is the uncurried global
section $`\mathcal{O}_X \longrightarrow \mathcal{H}om(E, F)` of the section. -/
theorem totalSpaceIhomSectionEquiv_apply_hom (E F : FiniteLocallyFreeSheaf X)
    (s : Over.mk (𝟙 X) ⟶
      (MorphismProperty.Over.forget _ _ X).obj ((totalSpaceScheme X).obj ((ihom E).obj F))) :
    (totalSpaceIhomSectionEquiv E F s).hom = uncurry' (totalSpaceSectionEquiv ((ihom E).obj F) s) :=
  (rfl)

/-- *Points of the dual bundle are linear functionals.* For a finite locally free sheaf {lean}`E` on
{lean}`X` and a scheme $`q : T \longrightarrow X` over {lean}`X`, morphisms
$`T \longrightarrow \mathbb{V}(E^\vee)` over {lean}`X` correspond to linear functionals
$`q^* E \longrightarrow \mathcal{O}_T`. -/
def totalSpaceDualHomEquiv (E : FiniteLocallyFreeSheaf X) (T : Over X) :
    (T ⟶ (MorphismProperty.Over.forget _ _ X).obj ((totalSpaceScheme X).obj (dual E))) ≃
      ((Scheme.Modules.pullback T.hom).obj E.obj ⟶ 𝟙_ T.left.Modules) :=
  -- `dual E` is the internal Hom from `E` into the unit by definition (`ihom_obj_unit_eq_dual`).
  (totalSpaceIhomHomEquiv E (𝟙_ _) T).trans
    ((Iso.refl _).homCongr (Scheme.Modules.pullbackObjUnitIso T.hom))

/-- The linear functional of a point $`t : T \longrightarrow \mathbb{V}(E^\vee)` is its morphism
$`q^* E \longrightarrow q^* \mathcal{O}_X`, read through the identification
$`q^* \mathcal{O}_X \cong \mathcal{O}_T`. -/
theorem totalSpaceDualHomEquiv_apply (E : FiniteLocallyFreeSheaf X) (T : Over X)
    (t : T ⟶ (MorphismProperty.Over.forget _ _ X).obj ((totalSpaceScheme X).obj (dual E))) :
    totalSpaceDualHomEquiv E T t =
      totalSpaceIhomHomEquiv E (𝟙_ _) T t ≫ (Scheme.Modules.pullbackObjUnitIso T.hom).hom :=
  -- Unfolding the bijection leaves the identity of the conjugation by `Iso.refl`.
  Category.id_comp (totalSpaceIhomHomEquiv E (𝟙_ _) T t ≫
    (Scheme.Modules.pullbackObjUnitIso T.hom).hom)

/-- The linear functional of a point $`t : T \longrightarrow \mathbb{V}(E^\vee)` is the uncurried
form of the section of $`q^* E^\vee` given by {lean}`t`, carried to
$`\mathcal{H}om(q^* E, q^* \mathcal{O}_X)` by the base-change comparison and read through the
identification $`q^* \mathcal{O}_X \cong \mathcal{O}_T`. -/
theorem totalSpaceDualHomEquiv_eq_uncurry' (E : FiniteLocallyFreeSheaf X) (T : Over X)
    (t : T ⟶ (MorphismProperty.Over.forget _ _ X).obj ((totalSpaceScheme X).obj (dual E))) :
    totalSpaceDualHomEquiv E T t =
      uncurry' (totalSpaceHomEquiv (dual E) T t ≫
          ((Scheme.Modules.pullback T.hom).ihomComparison E.obj).app (𝟙_ X.Modules)) ≫
        (Scheme.Modules.pullbackObjUnitIso T.hom).hom :=
  (totalSpaceDualHomEquiv_apply E T t).trans
    (congrArg (· ≫ _) (totalSpaceIhomHomEquiv_apply E (𝟙_ _) T t))

/-- The point of $`\mathbb{V}(E^\vee)` of a linear functional
$`\varphi : q^* E \longrightarrow \mathcal{O}_T` is the point of the internal-Hom bundle of the
morphism $`q^* E \longrightarrow q^* \mathcal{O}_X` obtained from {lean}`φ`. -/
theorem totalSpaceDualHomEquiv_symm_apply (E : FiniteLocallyFreeSheaf X) (T : Over X)
    (φ : (Scheme.Modules.pullback T.hom).obj E.obj ⟶ 𝟙_ T.left.Modules) :
    (totalSpaceDualHomEquiv E T).symm φ =
      (totalSpaceIhomHomEquiv E (𝟙_ _) T).symm
        (φ ≫ (Scheme.Modules.pullbackObjUnitIso T.hom).inv) :=
  congrArg (totalSpaceIhomHomEquiv E (𝟙_ _) T).symm
    (Category.id_comp (φ ≫ (Scheme.Modules.pullbackObjUnitIso T.hom).inv))

/-- *Naturality of the dual-bundle points.* Composing a point of $`\mathbb{V}(E'^\vee)` with the map
of total spaces induced by the dual $`E'^\vee \longrightarrow E^\vee` of $`a : E \longrightarrow E'`
corresponds to precomposing its linear functional on $`q^* E'` with $`q^* a`. -/
theorem totalSpaceDualHomEquiv_comp_map {E E' : FiniteLocallyFreeSheaf X} (a : E ⟶ E')
    (T : Over X)
    (t : T ⟶ (MorphismProperty.Over.forget _ _ X).obj ((totalSpaceScheme X).obj (dual E'))) :
    totalSpaceDualHomEquiv E T (t ≫ (MorphismProperty.Over.forget _ _ X).map
        ((totalSpaceScheme X).map (dualFunctor.map a.op))) =
      (Scheme.Modules.pullback T.hom).map a.hom ≫ totalSpaceDualHomEquiv E' T t := by
  -- The dual of `a` is precomposition with `a` on internal Homs into `𝒪_X`.
  have h : dualFunctor.map a.op = (pre a).app (𝟙_ (FiniteLocallyFreeSheaf X)) :=
    ObjectProperty.hom_ext _ ((dualFunctor_map_hom a.op).trans
      (ObjectProperty.pre_app_hom a (𝟙_ (FiniteLocallyFreeSheaf X))).symm)
  rw [totalSpaceDualHomEquiv_apply, totalSpaceDualHomEquiv_apply, h]
  exact (congrArg (· ≫ _) (totalSpaceIhomHomEquiv_comp_map_pre_app a (𝟙_ _) T t)).trans
    (Category.assoc _ _ _)

/-- Let {lean}`e` be a point of $`\mathbb{V}(E) = \operatorname{Spec}_X(\operatorname{Sym} E^\vee)`,
with section $`s` of $`q^* E` and linear functional $`\psi` on $`q^* E^\vee`, and let {lean}`e'` be
a point of $`\mathbb{V}(E^\vee) = \operatorname{Spec}_X(\operatorname{Sym} E^{\vee\vee})`, with
section $`s'` of $`q^* E^\vee` and linear functional $`\varphi` on $`q^* E`. Then
$`\psi \circ s' = \varphi \circ s`. This compares the two descriptions of the points of
$`\mathbb{V}(E^\vee)`, through {lean}`totalSpaceHomEquiv (dual E)` (giving $`s'`) and through
{lean}`totalSpaceDualHomEquiv E` (giving $`\varphi`). -/
@[reassoc]
theorem totalSpaceHomEquiv_dual_comp_functional (E : FiniteLocallyFreeSheaf X) {T : Over X}
    (e : T ⟶ (MorphismProperty.Over.forget _ _ X).obj ((totalSpaceScheme X).obj E))
    (e' : T ⟶ (MorphismProperty.Over.forget _ _ X).obj ((totalSpaceScheme X).obj (dual E))) :
    totalSpaceHomEquiv (dual E) T e' ≫
        relativeSpecSymmetricAlgebraPullbackHomEquiv ((toQuasicoherent X).obj (dual E)) T e =
      totalSpaceHomEquiv E T e ≫ totalSpaceDualHomEquiv E T e' := by
  rw [totalSpaceDualHomEquiv_eq_uncurry', totalSpaceHomEquiv_apply E T e]
  rw [← uncurry'_natural_right, Scheme.Modules.comp_uncurry'_eq_comp_dualHomUnitEquiv_symm,
    Equiv.symm_apply_apply]
  simp only [Category.assoc, IsIso.hom_inv_id_assoc]

/-- *Points of the dual bundle through biduality.* The linear functional on $`q^* E` of a point
{lean}`e'` of $`\mathbb{V}(E^\vee) = \operatorname{Spec}_X(\operatorname{Sym} E^{\vee\vee})` is its
linear functional on $`q^* E^{\vee\vee}`, as a point of the relative spectrum, precomposed with
$`q^*` of the biduality $`E \cong E^{\vee\vee}`. -/
theorem totalSpaceDualHomEquiv_eq_pullback_map_evalIso_hom_comp (E : FiniteLocallyFreeSheaf X)
    {T : Over X}
    (e' : T ⟶ (MorphismProperty.Over.forget _ _ X).obj ((totalSpaceScheme X).obj (dual E))) :
    totalSpaceDualHomEquiv E T e' =
      (Scheme.Modules.pullback T.hom).map (evalIso E).hom.hom ≫
        relativeSpecSymmetricAlgebraPullbackHomEquiv ((toQuasicoherent X).obj (dual (dual E)))
          T e' := by
  -- the functional on `q^* E^∨∨` of `e'` is evaluation at the section `s` of `q^* E^∨` of `e'`
  have hR : relativeSpecSymmetricAlgebraPullbackHomEquiv ((toQuasicoherent X).obj (dual (dual E)))
      T e' = (((Scheme.Modules.pullback T.hom).ihomComparison (dual E).obj).app (𝟙_ X.Modules) ≫
        (ihom ((Scheme.Modules.pullback T.hom).obj (dual E).obj)).map
          (Scheme.Modules.pullbackObjUnitIso T.hom).hom) ≫
        (Scheme.Modules.dualHomUnitEquiv ((Scheme.Modules.pullback T.hom).obj (dual E).obj)).symm
          (totalSpaceHomEquiv (dual E) T e') := by
    rw [totalSpaceHomEquiv_apply, Equiv.symm_apply_apply, IsIso.hom_inv_id_assoc]
  -- pulled-back biduality followed by evaluation at `s` is the uncurried form of `s`
  rw [totalSpaceDualHomEquiv_eq_uncurry', hR, evalIso_hom_hom,
    Scheme.Modules.dualHomUnitEquiv_symm_apply]
  simp only [Category.assoc, ← Scheme.Modules.pullback_η]
  rw [Functor.map_doubleDualMap_comp_ihomComparison_app_assoc, leftUnitor_inv_naturality_assoc,
    whisker_exchange_assoc, id_tensor_pre_app_comp_ev, ← comp_whiskerRight_assoc,
    doubleDualMap_comp_whiskerRight_comp_ev, ← Category.assoc, uncurry'_natural_right]

/-- *Points of the total space through biduality.* For a point {lean}`e` of $`\mathbb{V}(E)`, the
linear functional on $`q^* E^\vee` of its image in $`\mathbb{V}(E^{\vee\vee})` under the biduality
$`E \cong E^{\vee\vee}` is the linear functional of {lean}`e`, as a point of
$`\mathbb{V}(E) = \operatorname{Spec}_X(\operatorname{Sym} E^\vee)`. -/
theorem totalSpaceDualHomEquiv_comp_map_evalIso_hom (E : FiniteLocallyFreeSheaf X) {T : Over X}
    (e : T ⟶ (MorphismProperty.Over.forget _ _ X).obj ((totalSpaceScheme X).obj E)) :
    totalSpaceDualHomEquiv (dual E) T
        (e ≫ (MorphismProperty.Over.forget _ _ X).map ((totalSpaceScheme X).map (evalIso E).hom)) =
      relativeSpecSymmetricAlgebraPullbackHomEquiv ((toQuasicoherent X).obj (dual E)) T e := by
  have key := relativeSpecSymmetricAlgebraPullbackHomEquiv_comp_relativeSpec_map
    ((toQuasicoherent X).map
      (dualFunctor.map (X := .op (dual (dual E))) (Y := .op E) (evalIso E).hom.op)) T e
  have htri : (evalIso (dual E)).hom.hom ≫
      (dualFunctor.map (X := .op (dual (dual E))) (Y := .op E) (evalIso E).hom.op).hom = 𝟙 _ :=
    congrArg (fun f ↦ f.hom) (evalIso_hom_dual_comp_dualFunctor_map E)
  -- `rw` cannot rewrite these composites: their objects mix the `X.Modules` and underlying sheaf
  -- category instances, so the steps are applied as terms.
  refine (totalSpaceDualHomEquiv_eq_pullback_map_evalIso_hom_comp (dual E) _).trans
    ((congrArg (_ ≫ ·) key).trans ?_)
  exact (Functor.map_comp_assoc _ _ _ _).symm.trans
    ((congrArg (fun g ↦ (Scheme.Modules.pullback T.hom).map g ≫ _) htri).trans
      ((congrArg (· ≫ _) ((Scheme.Modules.pullback T.hom).map_id _)).trans (Category.id_comp _)))

end

end TauCeti.AlgebraicGeometry
