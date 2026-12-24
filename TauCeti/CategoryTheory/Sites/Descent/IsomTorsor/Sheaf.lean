/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.ForgetCorepresentable
public import Mathlib.CategoryTheory.Monoidal.Cartesian.FunctorCategory
public import Mathlib.CategoryTheory.Monoidal.Types.Basic
public import Mathlib.CategoryTheory.Sites.CartesianMonoidal
public import TauCeti.CategoryTheory.Sites.Descent.IsPrestack
public import TauCeti.CategoryTheory.Sites.Descent.IsomTorsor.Basic
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Abelian.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The sheaf of isomorphisms of a banded gerbe is a torsor

Let $`b` be an $`A`-banding of a pseudofunctor $`F` from
$`\operatorname{LocallyDiscrete}(C^{\mathrm{op}})` to $`\mathbf{Cat}` whose fibres are groupoids,
for instance a gerbe, and let $`x` and $`y` be objects over $`U`. Mathlib's presheaf of morphisms
{name}`CategoryTheory.Pseudofunctor.presheafHom` of $`F`, applied to $`x` and $`y`, on
$`\operatorname{Over}(U)` is then the presheaf of isomorphisms $`\operatorname{Isom}(x, y)`, and
$`A|_U` acts on it by {name (full := CategoryTheory.Pseudofunctor.AbelianBanding.homAct)}`homAct`.
This file shows that the action is principal at the level of presheaves and of sheaves: the map
$`(p, a) \mapsto (p, p \cdot a)` is an isomorphism from $`\operatorname{Hom}(x, y) \times A|_U` onto
$`\operatorname{Hom}(x, y) \times \operatorname{Hom}(x, y)`
({forward (full := CategoryTheory.Pseudofunctor.AbelianBanding.principalPresheafIso)}`AbelianBanding.principalPresheafIso`),
with inverse $`(p, q) \mapsto (p, q - p)`, and for a prestack both sides are sheaves for the
topology {name}`CategoryTheory.GrothendieckTopology.over` induced by $`J` over $`U`
({forward (full := CategoryTheory.Pseudofunctor.AbelianBanding.principalSheafIso)}`AbelianBanding.principalSheafIso`);
its components are
{name (full := CategoryTheory.Pseudofunctor.AbelianBanding.homPrincipalEquiv)}`AbelianBanding.homPrincipalEquiv`.
This needs no isomorphism between $`x` and $`y`, local or global.

If moreover $`x` and $`y` are locally isomorphic, as any two objects of a gerbe are,
$`\operatorname{Isom}(x, y)` is a torsor under the restriction of $`A` to $`\operatorname{Over}(U)`
(Olsson, Lemma 31.3 and Remark 31.5): the local isomorphisms make it locally nonempty
({name (full := CategoryTheory.Pseudofunctor.coversTop_presheafHom)}`Pseudofunctor.coversTop_presheafHom`),
and the action is simply transitive on sections over every $`T` because the action of the band on
isomorphisms is. The torsor is trivial exactly when $`x` and $`y` are isomorphic over $`U`.

## Main declarations

In the namespace {name}`CategoryTheory.Pseudofunctor.AbelianBanding`:

* {forward (full := CategoryTheory.Pseudofunctor.AbelianBanding.coefficientPresheaf)}`coefficientPresheaf`,
  {forward (full := CategoryTheory.Pseudofunctor.AbelianBanding.actionPresheaf)}`actionPresheaf`,
  {forward (full := CategoryTheory.Pseudofunctor.AbelianBanding.pairPresheaf)}`pairPresheaf`: the
  presheaves $`A|_U`, $`\operatorname{Hom}(x, y) \times A|_U` and
  $`\operatorname{Hom}(x, y) \times \operatorname{Hom}(x, y)` on $`\operatorname{Over}(U)`.
* {forward (full := CategoryTheory.Pseudofunctor.AbelianBanding.principalPresheafIso)}`principalPresheafIso`:
  the principal comparison of presheaves.
* {forward (full := CategoryTheory.Pseudofunctor.AbelianBanding.coefficientSheaf)}`coefficientSheaf`:
  the sheaf $`A|_U` on the topology {name}`CategoryTheory.GrothendieckTopology.over` induced by $`J`
  over $`U`.
* {forward (full := CategoryTheory.Pseudofunctor.AbelianBanding.principalSheafIso)}`principalSheafIso`:
  the same comparison for the tensor products of sheaves on the topology
  {name}`CategoryTheory.GrothendieckTopology.over` induced by $`J` over $`U`.
* {forward (full := CategoryTheory.Pseudofunctor.AbelianBanding.sheafHomTorsor)}`sheafHomTorsor`:
  $`\operatorname{Isom}(x, y)` as a torsor under the restriction of $`A` to
  $`\operatorname{Over}(U)`.
* {forward (full := CategoryTheory.Pseudofunctor.AbelianBanding.sheafHomTorsorEquiv)}`sheafHomTorsorEquiv`:
  local morphisms as torsor sections, compatible with restriction and action.
* {forward (full := CategoryTheory.Pseudofunctor.AbelianBanding.mk_sheafHomTorsor_eq_one_iff)}`mk_sheafHomTorsor_eq_one_iff`:
  this torsor is trivial if and only if $`x` and $`y` are isomorphic.

## References

* [Martin Olsson, _Stacks_ (lecture notes, notes by A. Geraschenko et
  al.)](https://stacky.net/files/written/Stacks/Stacks.pdf), Definition 31.1, Lemma 31.3 and Remark
  31.5
-/

public section

universe v u v' u'

open CategoryTheory Opposite Bicategory MonoidalCategory

namespace CategoryTheory.Pseudofunctor.AbelianBanding

open LocallyDiscreteOpToCat

variable {C : Type u} [Category.{v} C] {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}}
  {J : GrothendieckTopology C} {A : Sheaf J AddCommGrpCat.{v'}} (b : F.AbelianBanding J A)
  {U : C} {x y : F.obj (.mk (op U))}

/-! ### Presheaves on $`\operatorname{Over}(U)` -/

variable (A U) in
/-- The coefficient presheaf $`A|_U` on {lean}`Over U`, with values in types. -/
abbrev coefficientPresheaf : (Over U)ᵒᵖ ⥤ Type v' :=
  (Over.forget U).op ⋙ A.obj ⋙ forget AddCommGrpCat

variable (F x y) in
/-- The presheaf $`\operatorname{Hom}(x, y) \times \operatorname{Hom}(x, y)` of pairs of local
morphisms. -/
abbrev pairPresheaf : (Over U)ᵒᵖ ⥤ Type v' :=
  F.presheafHom x y ⊗ F.presheafHom x y

variable (A x y) in
/-- The presheaf $`\operatorname{Hom}(x, y) \times A|_U` of local morphisms with a coefficient. -/
abbrev actionPresheaf : (Over U)ᵒᵖ ⥤ Type v' :=
  F.presheafHom x y ⊗ coefficientPresheaf A U

variable (x y) in
/-- *The principal comparison of presheaves*
$`\operatorname{Hom}(x, y) \times A|_U \cong \operatorname{Hom}(x, y) \times \operatorname{Hom}(x, y)`,
$`(p, a) \mapsto (p, \operatorname{homAct}(p, a))`, when every fibre is a groupoid. -/
noncomputable def principalPresheafIso [∀ V : C, IsGroupoid (F.obj (.mk (op V)))] :
    actionPresheaf A x y ≅ pairPresheaf F x y :=
  NatIso.ofComponents
    (fun T ↦ Equiv.toIso ((Equiv.prodCongr (Equiv.refl _) Multiplicative.ofAdd).trans
      (b.homPrincipalEquiv _ _)))
    (fun {T₁ T₂} g ↦ by
      ext ⟨p, a⟩
      -- Evaluate both components by `homPrincipalEquiv_apply`. The restriction maps of the
      -- product presheaves act on pairs componentwise, and that of `F.presheafHom x y` is
      -- `pullHom` along `g.unop.left` (Mathlib's `Pseudofunctor.presheafHom_map`, generated by
      -- `@[simps]` on `presheafHom`), so the two sides agree by `pullHom_homAct`.
      refine (b.homPrincipalEquiv_apply _).trans (.trans ?_ (congrArg
        (ConcreteCategory.hom ((pairPresheaf F x y).map g))
        (b.homPrincipalEquiv_apply (p, .ofAdd a))).symm)
      exact Prod.ext rfl (b.pullHom_homAct p (.ofAdd a) g.unop.left T₂.unop.hom T₂.unop.hom
        (Over.w g.unop) (Over.w g.unop)).symm)

/-- The principal comparison sends $`(p, a)` to $`(p, \operatorname{homAct}(p, a))`. -/
theorem principalPresheafIso_hom_app [∀ V : C, IsGroupoid (F.obj (.mk (op V)))]
    (T : (Over U)ᵒᵖ) (pa : (actionPresheaf A x y).obj T) :
    (b.principalPresheafIso x y).hom.app T pa =
      (pa.1, b.homAct pa.1 (.ofAdd pa.2)) :=
  b.homPrincipalEquiv_apply (pa.1, .ofAdd pa.2)

/-- The inverse comparison sends $`(p, q)` to $`(p, \operatorname{difference}(p, q))`. -/
theorem principalPresheafIso_inv_app [∀ V : C, IsGroupoid (F.obj (.mk (op V)))]
    (T : (Over U)ᵒᵖ) (pq : (pairPresheaf F x y).obj T) :
    (b.principalPresheafIso x y).inv.app T pq =
      (pq.1, (b.difference (asIso pq.1) (asIso pq.2)).toAdd) :=
  congrArg (Prod.map _root_.id Multiplicative.toAdd) (b.homPrincipalEquiv_symm_apply pq)

/-! ### Sheaves on the topology {name}`CategoryTheory.GrothendieckTopology.over` induced by $`J`
over $`U` -/

variable (J A U) in
/-- The coefficient sheaf $`A|_U` on {lean}`J.over U`, with values in types. -/
abbrev coefficientSheaf : Sheaf (J.over U) (Type v') :=
  (sheafCompose (J.over U) (forget AddCommGrpCat.{v'})).obj
    ((J.overPullback AddCommGrpCat U).obj A)

variable [F.IsPrestack J]

variable (x y) in
/-- *The principal comparison of sheaves*
$`\operatorname{Hom}(x, y) \times A|_U \cong \operatorname{Hom}(x, y) \times \operatorname{Hom}(x, y)`
on {lean}`J.over U`, whose underlying morphism of presheaves is {name}`principalPresheafIso`. -/
noncomputable def principalSheafIso [∀ V : C, IsGroupoid (F.obj (.mk (op V)))] :
    F.sheafHom J x y ⊗ coefficientSheaf J A U ≅ F.sheafHom J x y ⊗ F.sheafHom J x y :=
  (fullyFaithfulSheafToPresheaf (J.over U) (Type v')).preimageIso (b.principalPresheafIso x y)

@[simp]
theorem principalSheafIso_hom_hom [∀ V : C, IsGroupoid (F.obj (.mk (op V)))] :
    (b.principalSheafIso x y).hom.hom = (b.principalPresheafIso x y).hom :=
  (rfl)

@[simp]
theorem principalSheafIso_inv_hom [∀ V : C, IsGroupoid (F.obj (.mk (op V)))] :
    (b.principalSheafIso x y).inv.hom = (b.principalPresheafIso x y).inv :=
  (rfl)

/-! ### The torsor of isomorphisms -/

variable (x y) in
/-- The action of the sections over {lean}`T` of the restriction of {lean}`A` to {lean}`Over U`,
viewed as a sheaf of groups, on the sections over {lean}`T` of $`\operatorname{Isom}(x, y)`: the
action {name}`AbelianBanding.homAct` of the corresponding coefficient of
{lean}`A.obj.obj (op T.unop.left)`. -/
@[implicit_reducible]
noncomputable def sheafHomMulAction (T : (Over U)ᵒᵖ) :
    MulAction (((abelianSheafToGrpSheaf (J.over U)).obj
      ((J.overPullback AddCommGrpCat.{v'} U).obj A)).obj.obj T) ((F.sheafHom J x y).obj.obj T) where
  smul a p := b.homAct p ((abelianSheafToGrpSheafObjEquiv _ T).symm a)
  one_smul p := (congrArg (b.homAct p) (map_one _)).trans (b.homAct_one p)
  mul_smul a c p := (congrArg (b.homAct p) (map_mul _ a c)).trans (b.homAct_mul p _ _)

/-- A coefficient acts on a section of $`\operatorname{Isom}(x, y)` by
{name}`AbelianBanding.homAct`. -/
@[simp]
lemma sheafHomMulAction_smul {T : (Over U)ᵒᵖ}
    (a : ((abelianSheafToGrpSheaf (J.over U)).obj
      ((J.overPullback AddCommGrpCat.{v'} U).obj A)).obj.obj T) (p : (F.sheafHom J x y).obj.obj T) :
    letI := b.sheafHomMulAction x y T
    a • p = b.homAct p ((abelianSheafToGrpSheafObjEquiv _ T).symm a) :=
  (rfl)

variable [∀ V : C, IsGroupoid (F.obj (.mk (op V)))]

variable (x y) in
/-- If {lean}`x` and {lean}`y` become isomorphic after pullback along every arrow of a covering
sieve of {lean}`U`, as any two objects of a gerbe do, the sheaf $`\operatorname{Isom}(x, y)` on the
slice site {lean}`J.over U` is a torsor under the restriction of {lean}`A` to {lean}`Over U`, acting
by {name}`AbelianBanding.homAct` (Olsson, Lemma 31.3 and Remark 31.5). For a gerbe,
{name (scope := "TauCeti.CategoryTheory.Sites.Descent.IsGerbe")}`IsGerbe.exists_covering_iso`
applied to {lean}`x` and {lean}`y` supplies the hypothesis.

The body is exposed because the sections of this torsor are, by definition, the sections of
{lean}`F.sheafHom J x y`, that is morphisms of fibres; statements about its action apply
{name}`AbelianBanding.homAct` to them. Use {forward}`sheafHomTorsorEquiv` to identify sections
explicitly, and {forward}`sheafHomTorsor_sheaf` and {forward}`sheafHomTorsor_smul` for the sheaf and
its action, rather than unfolding it. -/
@[expose] noncomputable def sheafHomTorsor
    (h : ∃ R ∈ J U, ∀ ⦃V : C⦄ (f : V ⟶ U), R f →
      Nonempty ((F.map f.op.toLoc).toFunctor.obj x ≅ (F.map f.op.toLoc).toFunctor.obj y)) :
    Sheaf.Torsor
      ((abelianSheafToGrpSheaf (J.over U)).obj ((J.overPullback AddCommGrpCat.{v'} U).obj A)) where
  sheaf := F.sheafHom J x y
  mulAction := b.sheafHomMulAction x y
  map_smul T T' f a p := by
    obtain ⟨a, rfl⟩ := (abelianSheafToGrpSheafObjEquiv _ T).surjective a
    rw [sheafHomMulAction_smul, sheafHomMulAction_smul,
      abelianSheafToGrpSheaf_map_abelianSheafToGrpSheafObjEquiv, MulEquiv.symm_apply_apply,
      MulEquiv.symm_apply_apply]
    exact b.pullHom_homAct p a f.unop.left _ _ (Over.w f.unop) (Over.w f.unop)
  coversTop := coversTop_presheafHom
    (h.imp fun _ ⟨hR, hxy⟩ ↦ ⟨hR, fun _ f hf ↦ (hxy f hf).map Iso.hom⟩)
  bijective T := by
    let E : ((abelianSheafToGrpSheaf (J.over U)).obj
        ((J.overPullback AddCommGrpCat.{v'} U).obj A)).obj.obj T × (F.sheafHom J x y).obj.obj T ≃
        (F.sheafHom J x y).obj.obj T × (F.sheafHom J x y).obj.obj T :=
      (((abelianSheafToGrpSheafObjEquiv _ T).symm.toEquiv.prodCongr (Equiv.refl _)).trans
        ((Equiv.prodComm _ _).trans ((b.homPrincipalEquiv _ _).trans (Equiv.prodComm _ _))))
    -- `E` sends `(a, p)` to `(a • p, p)` by the definitions of `sheafHomMulAction` and
    -- `homPrincipalEquiv`, whose body is exposed.
    exact E.bijective

/-- The underlying sheaf of the torsor $`\operatorname{Isom}(x, y)` is Mathlib's sheaf of morphisms.
-/
@[simp]
lemma sheafHomTorsor_sheaf
    (h : ∃ R ∈ J U, ∀ ⦃V : C⦄ (f : V ⟶ U), R f →
      Nonempty ((F.map f.op.toLoc).toFunctor.obj x ≅ (F.map f.op.toLoc).toFunctor.obj y)) :
    (b.sheafHomTorsor x y h).sheaf = F.sheafHom J x y :=
  (rfl)

/-- A coefficient acts on a section of the torsor $`\operatorname{Isom}(x, y)` by
{name}`AbelianBanding.homAct`. -/
@[simp]
lemma sheafHomTorsor_smul
    (h : ∃ R ∈ J U, ∀ ⦃V : C⦄ (f : V ⟶ U), R f →
      Nonempty ((F.map f.op.toLoc).toFunctor.obj x ≅ (F.map f.op.toLoc).toFunctor.obj y))
    {T : (Over U)ᵒᵖ} (a : ((abelianSheafToGrpSheaf (J.over U)).obj
      ((J.overPullback AddCommGrpCat.{v'} U).obj A)).obj.obj T)
    (p : (b.sheafHomTorsor x y h).sheaf.obj.obj T) :
    a • p = b.homAct p ((abelianSheafToGrpSheafObjEquiv _ T).symm a) :=
  (rfl)

/-- The inverse slice comparison is equivariant for the actions on the original Hom torsors. -/
lemma overMapCompPresheafHomIso_inv_app_smul {V : C} (f : V ⟶ U)
    (h : ∃ R ∈ J U, ∀ ⦃W : C⦄ (g : W ⟶ U), R g →
      Nonempty ((F.map g.op.toLoc).toFunctor.obj x ≅ (F.map g.op.toLoc).toFunctor.obj y))
    (h' : ∃ R ∈ J V, ∀ ⦃W : C⦄ (g : W ⟶ V), R g →
      Nonempty ((F.map g.op.toLoc).toFunctor.obj ((F.map f.op.toLoc).toFunctor.obj x) ≅
        (F.map g.op.toLoc).toFunctor.obj ((F.map f.op.toLoc).toFunctor.obj y)))
    (T : (Over V)ᵒᵖ)
    (a : ((abelianSheafToGrpSheaf (J.over V)).obj
      ((J.overPullback AddCommGrpCat V).obj A)).obj.obj T)
    (p : (F.presheafHom ((F.map f.op.toLoc).toFunctor.obj x)
      ((F.map f.op.toLoc).toFunctor.obj y)).obj T) :
    (F.overMapCompPresheafHomIso x y f).inv.app T
        (((b.sheafHomTorsor _ _ h').mulAction T).smul a p) =
      ((b.sheafHomTorsor x y h).mulAction ((Over.map f).op.obj T)).smul a
        ((F.overMapCompPresheafHomIso x y f).inv.app T p) :=
  (congrArg ((F.overMapCompPresheafHomIso x y f).inv.app T)
    (b.sheafHomTorsor_smul h' a p)).trans
      ((b.overMapCompPresheafHomIso_inv_app_homAct f T _ p).trans
        (b.sheafHomTorsor_smul (T := (Over.map f).op.obj T) h a _).symm)

/-- An additive band coefficient acts on the Isom torsor by {name}`homAct`. -/
lemma sheafHomTorsor_smul_ofAdd
    (h : ∃ R ∈ J U, ∀ ⦃V : C⦄ (f : V ⟶ U), R f →
      Nonempty ((F.map f.op.toLoc).toFunctor.obj x ≅ (F.map f.op.toLoc).toFunctor.obj y))
    {T : (Over U)ᵒᵖ} (a : A.obj.obj (op T.unop.left))
    (p : (b.sheafHomTorsor x y h).sheaf.obj.obj T) :
    abelianSheafToGrpSheafObjEquiv ((J.overPullback AddCommGrpCat.{v'} U).obj A) T
      (.ofAdd a) • p = b.homAct p (.ofAdd a) := by
  exact (b.sheafHomTorsor_smul h _ p).trans
    (congrArg (b.homAct p) ((abelianSheafToGrpSheafObjEquiv _ T).symm_apply_apply _))

/-- Local morphisms as sections of the isomorphism torsor. Restriction and the band action
are respected by {forward}`sheafHomTorsorEquiv_map` and {forward}`sheafHomTorsorEquiv_smul`. -/
def sheafHomTorsorEquiv
    (h : ∃ R ∈ J U, ∀ ⦃V : C⦄ (f : V ⟶ U), R f →
      Nonempty ((F.map f.op.toLoc).toFunctor.obj x ≅ (F.map f.op.toLoc).toFunctor.obj y))
    (T : (Over U)ᵒᵖ) :
    ((F.map T.unop.hom.op.toLoc).toFunctor.obj x ⟶
      (F.map T.unop.hom.op.toLoc).toFunctor.obj y) ≃
        (b.sheafHomTorsor x y h).sheaf.obj.obj T :=
  -- The sections of `sheafHomTorsor` are definitionally those of `presheafHom`,
  -- as recorded by `sheafHomTorsor_sheaf`, `sheafHom_obj` and `presheafHom_obj`.
  Equiv.refl _

/-- The identification sends a local morphism to the same section of the torsor. -/
@[simp]
lemma sheafHomTorsorEquiv_apply
    (h : ∃ R ∈ J U, ∀ ⦃V : C⦄ (f : V ⟶ U), R f →
      Nonempty ((F.map f.op.toLoc).toFunctor.obj x ≅ (F.map f.op.toLoc).toFunctor.obj y))
    (T : (Over U)ᵒᵖ) (p : (F.map T.unop.hom.op.toLoc).toFunctor.obj x ⟶
      (F.map T.unop.hom.op.toLoc).toFunctor.obj y) :
    b.sheafHomTorsorEquiv h T p = p := (rfl)

/-- The identification of local morphisms with torsor sections commutes with restriction. -/
lemma sheafHomTorsorEquiv_map
    (h : ∃ R ∈ J U, ∀ ⦃V : C⦄ (f : V ⟶ U), R f →
      Nonempty ((F.map f.op.toLoc).toFunctor.obj x ≅ (F.map f.op.toLoc).toFunctor.obj y))
    {T T' : (Over U)ᵒᵖ} (f : T ⟶ T') (p : (F.presheafHom x y).obj T) :
    (b.sheafHomTorsor x y h).sheaf.obj.map f (b.sheafHomTorsorEquiv h T p) =
      b.sheafHomTorsorEquiv h T' ((F.presheafHom x y).map f p) := (rfl)

/-- The identification of local morphisms with torsor sections intertwines the band action. -/
lemma sheafHomTorsorEquiv_smul
    (h : ∃ R ∈ J U, ∀ ⦃V : C⦄ (f : V ⟶ U), R f →
      Nonempty ((F.map f.op.toLoc).toFunctor.obj x ≅ (F.map f.op.toLoc).toFunctor.obj y))
    {T : (Over U)ᵒᵖ} (a : ((abelianSheafToGrpSheaf (J.over U)).obj
      ((J.overPullback AddCommGrpCat U).obj A)).obj.obj T) (p : (F.presheafHom x y).obj T) :
    a • b.sheafHomTorsorEquiv h T p =
      b.sheafHomTorsorEquiv h T
        (b.homAct p ((abelianSheafToGrpSheafObjEquiv _ T).symm a)) := (rfl)

/-- Translating both local isomorphisms multiplies their coefficients under composition. -/
lemma sheafHomTorsor_smul_comp_smul {z : F.obj (.mk (op U))}
    (hxy : ∃ R ∈ J U, ∀ ⦃V : C⦄ (f : V ⟶ U), R f →
      Nonempty ((F.map f.op.toLoc).toFunctor.obj x ≅ (F.map f.op.toLoc).toFunctor.obj y))
    (hyz : ∃ R ∈ J U, ∀ ⦃V : C⦄ (f : V ⟶ U), R f →
      Nonempty ((F.map f.op.toLoc).toFunctor.obj y ≅ (F.map f.op.toLoc).toFunctor.obj z))
    {T : (Over U)ᵒᵖ} (p : (b.sheafHomTorsor x y hxy).sheaf.obj.obj T)
    (q : (b.sheafHomTorsor y z hyz).sheaf.obj.obj T)
    (g h : ((abelianSheafToGrpSheaf (J.over U)).obj
      ((J.overPullback AddCommGrpCat U).obj A)).obj.obj T) :
    (b.sheafHomTorsorEquiv hxy T).symm (g • p) ≫
        (b.sheafHomTorsorEquiv hyz T).symm (h • q) =
      b.homAct ((b.sheafHomTorsorEquiv hxy T).symm p ≫
        (b.sheafHomTorsorEquiv hyz T).symm q)
        ((abelianSheafToGrpSheafObjEquiv _ T).symm (g * h)) := by
  obtain ⟨p, rfl⟩ := (b.sheafHomTorsorEquiv hxy T).surjective p
  obtain ⟨q, rfl⟩ := (b.sheafHomTorsorEquiv hyz T).surjective q
  simp only [sheafHomTorsorEquiv_smul, Equiv.symm_apply_apply]
  calc
    _ = b.homAct (b.homAct p _ ≫ q) _ := b.comp_homAct _ q _
    _ = b.homAct (b.homAct (p ≫ q) _) _ :=
      congrArg (b.homAct · _) (b.homAct_comp_hom p (asIso q) _)
    _ = b.homAct (p ≫ q) _ := (b.homAct_mul _ _ _).symm
    _ = _ := congrArg (b.homAct (p ≫ q))
      ((map_mul (abelianSheafToGrpSheafObjEquiv _ T).symm h g).symm.trans
        (congrArg (abelianSheafToGrpSheafObjEquiv _ T).symm (mul_comm h g)))

/-- The torsor $`\operatorname{Isom}(x, y)` is trivial, that is has a global section, if and only if
{lean}`x` and {lean}`y` are isomorphic over {lean}`U`. -/
theorem mk_sheafHomTorsor_eq_one_iff
    (h : ∃ R ∈ J U, ∀ ⦃V : C⦄ (f : V ⟶ U), R f →
      Nonempty ((F.map f.op.toLoc).toFunctor.obj x ≅ (F.map f.op.toLoc).toFunctor.obj y)) :
    Sheaf.NonabelianH1.mk (b.sheafHomTorsor x y h) = 1 ↔ Nonempty (x ≅ y) := by
  rw [Sheaf.NonabelianH1.mk_eq_one_iff, sheafHomTorsor_sheaf]
  refine ⟨fun ⟨s, _⟩ ↦ ⟨asIso (F.presheafHomObjHomEquiv.symm (s (op (Over.mk (𝟙 U)))))⟩,
    fun ⟨e⟩ ↦ ?_⟩
  refine ⟨fun T ↦ (F.sheafHom J x y).obj.map (Over.mkIdTerminal.from T.unop).op
    (F.presheafHomObjHomEquiv e.hom), fun {T T'} g ↦ ?_⟩
  exact (Functor.map_comp_apply (F.sheafHom J x y).obj _ _ _).symm.trans
    (congrArg (fun φ ↦ (F.sheafHom J x y).obj.map φ (F.presheafHomObjHomEquiv e.hom))
      (Quiver.Hom.unop_inj (Over.mkIdTerminal.hom_ext _ _)))

end CategoryTheory.Pseudofunctor.AbelianBanding
