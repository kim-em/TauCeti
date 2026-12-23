/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.FunctorCategory
public import TauCeti.AlgebraicGeometry.ModularCurve.Ell
import scripts.DocRoles

set_option doc.verso true

/-!
# Moduli problems over $`\operatorname{Ell}/B`

Following Katz and Mazur, a *moduli problem* over the category $`\operatorname{Ell}/B` of elliptic
curves over $`B`-schemes is a contravariant functor $`\mathcal{P}` from $`\operatorname{Ell}/B` to
types: it assigns to an elliptic curve $`E` over a $`B`-scheme $`S` a type $`\mathcal{P}(E/S)` of
"level structures" on $`E`, and to every cartesian arrow $`(E'/S') \longrightarrow (E/S)` a
pull-back map $`\mathcal{P}(E/S) \longrightarrow \mathcal{P}(E'/S')`.

For an object $`X = (E/S)` of $`\operatorname{Ell}/B`, the *fibre*
$`\operatorname{fibre}_{\mathcal{P}}(X)` is the functor $`T \mapsto \mathcal{P}(E_T/T)` on schemes
over $`S`. The problem $`\mathcal{P}` is *relatively representable* when every fibre is
representable by a scheme $`\mathcal{P}_{E/S}` over $`S`;
{forward (full := TauCeti.AlgebraicGeometry.ModuliProblem.RelRepData)}`ModuliProblem.RelRepData`
packages a choice of these representing schemes. This is the notion all later constructions of
moduli schemes are phrased in: a relatively representable problem is _affine_, _finite_, _flat_,
_étale_, … over $`\operatorname{Ell}/B` when every representing morphism
$`\mathcal{P}_{E/S} \longrightarrow S` is
({forward (full := TauCeti.AlgebraicGeometry.ModuliProblem.RelRepData.HasProperty)}`RelRepData.HasProperty`).

Relative representability is a condition on each elliptic curve separately: unlike Mathlib's
{name (scope := "Mathlib.CategoryTheory.MorphismProperty.Representable")}`CategoryTheory.Functor.relativelyRepresentable`,
whose representing objects lie in the source category of a fixed functor, the representing objects
here are schemes over the varying bases $`S`. Because every arrow of $`\operatorname{Ell}/B` is
cartesian, these representing schemes are automatically compatible with base change
({forward (full := TauCeti.AlgebraicGeometry.ModuliProblem.RelRepData.isPullback)}`RelRepData.isPullback`),
so any base-change-stable property of the representing morphisms propagates along arrows of
$`\operatorname{Ell}/B`
({forward (full := TauCeti.AlgebraicGeometry.ModuliProblem.RelRepData.rep_mem_of_hom)}`RelRepData.rep_mem_of_hom`),
and
{forward (full := TauCeti.AlgebraicGeometry.ModuliProblem.RelRepData.HasProperty)}`RelRepData.HasProperty`
does not depend on the choice of representing schemes
({forward (full := TauCeti.AlgebraicGeometry.ModuliProblem.RelRepData.hasProperty_congr)}`RelRepData.hasProperty_congr`).

The trivial problem $`[\Gamma(1)]` is the terminal presheaf $`\mathbb{1}`, relatively represented by
the identities of the bases
({forward (full := TauCeti.AlgebraicGeometry.ModuliProblem.RelRepData.tensorUnit)}`RelRepData.tensorUnit`);
every problem with exactly one level structure on each object is isomorphic to it
({forward (full := TauCeti.AlgebraicGeometry.ModuliProblem.isoTensorUnitOfUnique)}`ModuliProblem.isoTensorUnitOfUnique`).
The simultaneous problem $`(\mathcal{P}, \mathcal{Q})` is the product presheaf
$`\mathcal{P} \otimes \mathcal{Q}`, relatively represented by the fibre products
$`\mathcal{P}_{E/S} \times_S \mathcal{Q}_{E/S}`
({forward (full := TauCeti.AlgebraicGeometry.ModuliProblem.RelRepData.tensor)}`RelRepData.tensor`).

A moduli problem is *rigid* when no automorphism of an elliptic curve $`E/S` other than the identity
fixes a level structure on $`E/S`
({forward (full := TauCeti.AlgebraicGeometry.ModuliProblem.IsRigid)}`ModuliProblem.IsRigid`).
Rigidity passes to every problem with a morphism to a rigid one
({forward (full := TauCeti.AlgebraicGeometry.ModuliProblem.IsRigid.of_hom)}`IsRigid.of_hom`), in
particular to simultaneous problems, and every problem representable by an object of
$`\operatorname{Ell}/B` is rigid
({forward (full := TauCeti.AlgebraicGeometry.ModuliProblem.isRigid_of_representableBy)}`isRigid_of_representableBy`).

## Main definitions

* {forward_lean}`TauCeti.AlgebraicGeometry.ModuliProblem B`: moduli problems over
  $`\operatorname{Ell}/B`.
* {forward}`TauCeti.AlgebraicGeometry.ModuliProblem.fibre`: the functor
  $`T \mapsto \mathcal{P}(E_T/T)` on schemes over the base of $`E`.
* {forward}`TauCeti.AlgebraicGeometry.ModuliProblem.RelRepData`: relative-representability data.
* {forward}`TauCeti.AlgebraicGeometry.ModuliProblem.RelRepData.universal`: the universal level
  structure over the representing scheme $`\mathcal{P}_{E/S}`.
* {forward}`TauCeti.AlgebraicGeometry.ModuliProblem.RelRepData.HasProperty`: a property of morphisms
  of schemes holds for every representing morphism.
* {forward}`TauCeti.AlgebraicGeometry.ModuliProblem.IsRigid`: rigidity.
* {forward}`TauCeti.AlgebraicGeometry.ModuliProblem.isoTensorUnitOfUnique`: a moduli problem with
  exactly one level structure on every object is the trivial problem $`[\Gamma(1)]`.

## Main results

* {forward}`TauCeti.AlgebraicGeometry.ModuliProblem.RelRepData.isPullback`: for an arrow
  $`(E'/S') \longrightarrow (E/S)` of $`\operatorname{Ell}/B`, $`\mathcal{P}_{E'/S'}` is the base
  change of $`\mathcal{P}_{E/S}` along $`S' \longrightarrow S`.
* {forward}`TauCeti.AlgebraicGeometry.ModuliProblem.RelRepData.hasProperty_surjective_iff`: a
  relatively representable problem is surjective over $`\operatorname{Ell}/B` exactly when every
  point of the base of every object lies under a scheme over which the base-changed curve carries a
  level structure.
* {forward}`TauCeti.AlgebraicGeometry.ModuliProblem.RelRepData.tensor` and
  {forward}`TauCeti.AlgebraicGeometry.ModuliProblem.RelRepData.HasProperty.tensor`: the simultaneous
  problem of two relatively representable problems is relatively representable, and inherits every
  property stable under base change and composition.
* {forward}`TauCeti.AlgebraicGeometry.ModuliProblem.isRigid_of_representableBy`: a representable
  moduli problem is rigid.

## References

* N. M. Katz and B. Mazur, _Arithmetic Moduli of Elliptic Curves_, Chapter 4, and Appendix A.4.1.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry

/-- A *moduli problem* over $`\operatorname{Ell}/B`: a contravariant functor from the category
$`\operatorname{Ell}/B` of elliptic curves over {lean}`B`-schemes to types. Its values lie in
{lean}`Type (u + 1)`, one universe above the schemes, so that level structures may carry
scheme-valued data such as subgroup schemes. -/
abbrev ModuliProblem (B : Scheme.{u}) := (EllObj B)ᵒᵖ ⥤ Type (u + 1)

namespace ModuliProblem

variable {B : Scheme.{u}} (P Q : ModuliProblem B) {X Y : EllObj B}

/-- The *fibre* of a moduli problem $`\mathcal{P}` over an object $`X = (E/S)` of
$`\operatorname{Ell}/B`: the functor $`T \mapsto \mathcal{P}(E_T/T)` on schemes over $`S`, where
$`E_T` is the base change of $`E` along $`T \longrightarrow S`. -/
@[expose, simps!]
noncomputable def fibre (X : EllObj B) : (Over X.base)ᵒᵖ ⥤ Type (u + 1) :=
  X.baseChangeFunctor.op ⋙ P

/-- *Base change of fibres along an arrow of $`\operatorname{Ell}/B`.* For an arrow
$`f : X \longrightarrow Y` of $`\operatorname{Ell}/B` over {lean}`f.base` from $`S'` to $`S`, the
fibre of $`\mathcal{P}` over {lean}`X` is the fibre of $`\mathcal{P}` over {lean}`Y` restricted to
schemes over $`S'`, through {name}`EllObj.baseChangeFunctorIso`. -/
noncomputable def fibreIso (f : X ⟶ Y) : P.fibre X ≅ (Over.map f.base).op ⋙ P.fibre Y :=
  Functor.isoWhiskerRight (NatIso.op (EllObj.baseChangeFunctorIso f)).symm P

@[simp]
theorem fibreIso_hom_app (f : X ⟶ Y) (T : (Over X.base)ᵒᵖ) :
    (P.fibreIso f).hom.app T = P.map ((EllObj.baseChangeFunctorIso f).inv.app T.unop).op :=
  (rfl)

/-- *A moduli problem with exactly one level structure on every object is trivial*: if
$`\mathcal{P}(E/S)` has exactly one element for every object $`(E/S)` of $`\operatorname{Ell}/B`,
then $`\mathcal{P}` is the trivial moduli problem $`[\Gamma(1)]`, the terminal presheaf
$`\mathbb{1}`. -/
noncomputable def isoTensorUnitOfUnique [∀ X, Unique (P.obj X)] : P ≅ 𝟙_ (ModuliProblem B) where
  hom := toUnit _
  inv :=
    { app X := TypeCat.ofHom fun _ ↦ default
      naturality _ _ _ := by ext; exact Subsingleton.elim _ _ }
  hom_inv_id := by ext; exact Subsingleton.elim _ _
  inv_hom_id := toUnit_unique _ _

/-- *Relative-representability data* for a moduli problem $`\mathcal{P}` (Katz–Mazur 4.2): for every
object $`X = (E/S)` of $`\operatorname{Ell}/B`, a scheme
$`\operatorname{rep}(X) = \mathcal{P}_{E/S}` over $`S` representing the fibre
$`T \mapsto \mathcal{P}(E_T/T)`. -/
structure RelRepData where
  /-- The representing scheme $`\mathcal{P}_{E/S}` over the base $`S` of $`X = (E/S)`. -/
  rep (X : EllObj B) : Over X.base
  /-- The scheme
  {forward_lean (ns := TauCeti.AlgebraicGeometry.ModuliProblem.RelRepData.HasProperty)}`rep X`
  represents the fibre of the problem over {lean}`X`. -/
  representableBy (X : EllObj B) : (P.fibre X).RepresentableBy (rep X)

namespace RelRepData

variable {P Q} (D : P.RelRepData)

/-- The *universal level structure* of a relatively representable moduli problem $`\mathcal{P}` over
an object $`X = (E/S)` of $`\operatorname{Ell}/B`: the $`\mathcal{P}`-structure on the base change
of $`E` to the representing scheme $`\mathcal{P}_{E/S}` which corresponds to the identity of
$`\mathcal{P}_{E/S}`. Every level structure on a base change of $`E` is pulled back from it
({name}`Functor.RepresentableBy.homEquiv_eq` together with
{forward}`RelRepData.representableBy_homEquiv_id`). -/
noncomputable def universal (X : EllObj B) : P.obj (op (X.baseChangeFunctor.obj (D.rep X))) :=
  (D.representableBy X).homEquiv (𝟙 (D.rep X))

/-- The universal level structure corresponds to the identity of the representing scheme. -/
theorem representableBy_homEquiv_id (X : EllObj B) :
    (D.representableBy X).homEquiv (𝟙 (D.rep X)) = D.universal X :=
  (rfl)

/-- Along an arrow $`f : X \longrightarrow Y` of $`\operatorname{Ell}/B`, the base change of the
representing scheme over {lean}`Y` along {lean}`f.base` represents the fibre of the problem over
{lean}`X`. -/
noncomputable def representableByPullback (f : X ⟶ Y) :
    (P.fibre X).RepresentableBy ((Over.pullback f.base).obj (D.rep Y)) :=
  Functor.RepresentableBy.ofIso
    { homEquiv := ((Over.mapPullbackAdj f.base).homEquiv _ _).symm.trans
        (D.representableBy Y).homEquiv
      homEquiv_comp g h := by
        simp [Adjunction.homEquiv_naturality_left_symm, (D.representableBy Y).homEquiv_comp] }
    (P.fibreIso f).symm

/-- *Representing schemes commute with base change.* For an arrow $`f : X \longrightarrow Y` of
$`\operatorname{Ell}/B`, the representing scheme over {lean}`X` is the base change of the
representing scheme over {lean}`Y` along {lean}`f.base`. -/
noncomputable def repIsoPullback (f : X ⟶ Y) : D.rep X ≅ (Over.pullback f.base).obj (D.rep Y) :=
  (D.representableBy X).uniqueUpToIso (D.representableByPullback f)

/-- *Representing schemes commute with base change*, as a pullback square: for an arrow
$`f : (E'/S') \longrightarrow (E/S)` of $`\operatorname{Ell}/B`, the square formed by
$`\mathcal{P}_{E'/S'} \longrightarrow \mathcal{P}_{E/S}`, the two representing morphisms and
{lean}`f.base` from $`S'` to $`S` is cartesian. -/
theorem isPullback (f : X ⟶ Y) :
    IsPullback ((D.repIsoPullback f).hom.left ≫ pullback.fst (D.rep Y).hom f.base)
      (D.rep X).hom (D.rep Y).hom f.base := by
  have h : (D.repIsoPullback f).hom.left ≫ pullback.snd (D.rep Y).hom f.base = (D.rep X).hom :=
    Over.w (D.repIsoPullback f).hom
  refine .of_iso_pullback ⟨?_⟩ ((Over.forget _).mapIso (D.repIsoPullback f)) rfl h
  rw [Category.assoc, pullback.condition, ← h, Category.assoc]

/-- A property of morphisms of schemes which is stable under base change propagates from the
representing morphism over {lean}`Y` to the representing morphism over {lean}`X`, along any arrow
$`X \longrightarrow Y` of $`\operatorname{Ell}/B`. -/
theorem rep_mem_of_hom {W : MorphismProperty Scheme.{u}} [W.IsStableUnderBaseChange]
    (f : X ⟶ Y) (h : W (D.rep Y).hom) : W (D.rep X).hom :=
  W.of_isPullback (D.isPullback f) h

/-- A relatively representable moduli problem *has the property* {lean}`W` of morphisms of schemes
over $`\operatorname{Ell}/B` (for instance is affine, finite, flat or étale over
$`\operatorname{Ell}/B`) when every representing morphism $`\mathcal{P}_{E/S} \longrightarrow S` has
{lean}`W`. -/
def HasProperty (W : MorphismProperty Scheme.{u}) : Prop :=
  ∀ X : EllObj B, W (D.rep X).hom

/-- The defining condition of {name}`RelRepData.HasProperty`: every representing morphism has
{lean}`W`. -/
theorem hasProperty_iff {W : MorphismProperty Scheme.{u}} :
    D.HasProperty W ↔ ∀ X : EllObj B, W (D.rep X).hom :=
  Iff.rfl

/-- For a property {lean}`W` respecting isomorphisms, {forward_lean}`HasProperty W` does not depend
on the choice of representing schemes. -/
theorem hasProperty_congr (D' : P.RelRepData) (W : MorphismProperty Scheme.{u}) [W.RespectsIso] :
    D.HasProperty W ↔ D'.HasProperty W := by
  refine forall_congr' fun X ↦ ?_
  let e := (D.representableBy X).uniqueUpToIso (D'.representableBy X)
  rw [← Over.w e.hom, W.cancel_left_of_respectsIso]

/-- Transport relative-representability data along an isomorphism of moduli problems. -/
noncomputable def ofIso (D : P.RelRepData) (e : P ≅ Q) : Q.RelRepData where
  rep X := D.rep X
  representableBy X :=
    (D.representableBy X).ofIso (Functor.isoWhiskerLeft X.baseChangeFunctor.op e)

@[simp]
theorem ofIso_rep (D : P.RelRepData) (e : P ≅ Q) (X : EllObj B) :
    (D.ofIso e).rep X = D.rep X :=
  (rfl)

/-- Isomorphic moduli problems have the same isomorphism-invariant properties of representing
morphisms. -/
theorem hasProperty_iff_of_iso (D : P.RelRepData) (D' : Q.RelRepData) (e : P ≅ Q)
    (W : MorphismProperty Scheme.{u}) [W.RespectsIso] :
    D.HasProperty W ↔ D'.HasProperty W :=
  (D.ofIso e).hasProperty_congr D' W

/-- *Surjectivity over $`\operatorname{Ell}/B`.* A relatively representable moduli problem
$`\mathcal{P}` is surjective over $`\operatorname{Ell}/B`, that is, every representing morphism
$`\mathcal{P}_{E/S} \longrightarrow S` is surjective, exactly when every point $`s` of the base of
every object $`(E/S)` lies in the image of a scheme $`T` over $`S` such that the base change $`E_T`
carries a $`\mathcal{P}`-structure. -/
theorem hasProperty_surjective_iff :
    D.HasProperty @Surjective ↔ ∀ (X : EllObj B) (s : X.base), ∃ T : Over X.base,
      s ∈ Set.range T.hom ∧ Nonempty (P.obj (op (X.baseChangeFunctor.obj T))) := by
  refine ⟨fun h X s ↦ ⟨D.rep X, (h X).surj s, ⟨D.universal X⟩⟩, fun h X ↦ ⟨fun s ↦ ?_⟩⟩
  obtain ⟨T, ⟨p, rfl⟩, ⟨α⟩⟩ := h X s
  let u := (D.representableBy X).homEquiv.symm α
  exact ⟨u.left p, by rw [← Scheme.Hom.comp_apply, Over.w u]⟩

variable (B) in
/-- The trivial moduli problem $`[\Gamma(1)]`, the terminal presheaf $`\mathbb{1}` on
$`\operatorname{Ell}/B`, is relatively representable: its fibre over $`(E/S)` is represented by $`S`
itself. -/
noncomputable def tensorUnit : (𝟙_ (ModuliProblem B)).RelRepData where
  rep X := 𝟙_ (Over X.base)
  representableBy _ :=
    { homEquiv :=
        { toFun _ := PUnit.unit
          invFun _ := toUnit _
          left_inv _ := toUnit_unique _ _
          right_inv _ := rfl }
      homEquiv_comp _ _ := rfl }

@[simp]
theorem tensorUnit_rep (X : EllObj B) : (tensorUnit B).rep X = 𝟙_ (Over X.base) :=
  (rfl)

/-- The trivial moduli problem has every property of morphisms of schemes which holds for
identities. -/
theorem hasProperty_tensorUnit (W : MorphismProperty Scheme.{u}) [W.ContainsIdentities] :
    (tensorUnit B).HasProperty W :=
  fun X ↦ W.id_mem X.base

/-- *The simultaneous problem $`(\mathcal{P}, \mathcal{Q})`*, the product presheaf
$`\mathcal{P} \otimes \mathcal{Q}`, of two relatively representable moduli problems is relatively
representable: its fibre over $`(E/S)` is represented by the fibre product
$`\mathcal{P}_{E/S} \times_S \mathcal{Q}_{E/S}` of the two representing schemes. -/
noncomputable def tensor (D : P.RelRepData) (D' : Q.RelRepData) : (P ⊗ Q).RelRepData where
  rep X := D.rep X ⊗ D'.rep X
  representableBy X :=
    Functor.Monoidal.RepresentableBy.tensorObj (D.representableBy X) (D'.representableBy X)

@[simp]
theorem tensor_rep (D : P.RelRepData) (D' : Q.RelRepData) (X : EllObj B) :
    (D.tensor D').rep X = D.rep X ⊗ D'.rep X :=
  (rfl)

/-- The simultaneous problem of two relatively representable moduli problems with a property of
morphisms of schemes stable under base change and composition has that property. -/
theorem HasProperty.tensor {D : P.RelRepData} {D' : Q.RelRepData} {W : MorphismProperty Scheme.{u}}
    [W.IsStableUnderBaseChange] [W.IsStableUnderComposition] (h : D.HasProperty W)
    (h' : D'.HasProperty W) : (D.tensor D').HasProperty W :=
  fun X ↦ W.comp_mem _ _ (W.pullback_fst _ _ (h' X)) (h X)

end RelRepData

/-- A moduli problem $`\mathcal{P}` is *rigid* when, for every elliptic curve $`E/S`, the
automorphism group of $`E/S` acts freely on $`\mathcal{P}(E/S)`: an arrow
$`\sigma : X \longrightarrow X` of $`\operatorname{Ell}/B` over the identity of the base (such an
arrow is an automorphism, by {name}`EllObj.isIso_iff_isIso_base`) which fixes some level structure
$`\alpha \in \mathcal{P}(X)` is the identity. -/
def IsRigid : Prop :=
  ∀ ⦃X : EllObj B⦄ (σ : X ⟶ X), σ.base = 𝟙 X.base →
    ∀ α : P.obj (op X), P.map σ.op α = α → σ = 𝟙 X

/-- The defining condition of {name}`IsRigid`: an arrow over the identity of the base fixing some
level structure is the identity. -/
theorem isRigid_iff : P.IsRigid ↔ ∀ ⦃X : EllObj B⦄ (σ : X ⟶ X), σ.base = 𝟙 X.base →
    ∀ α : P.obj (op X), P.map σ.op α = α → σ = 𝟙 X :=
  Iff.rfl

variable {P Q}

/-- A moduli problem with a morphism to a rigid moduli problem is rigid. -/
theorem IsRigid.of_hom (φ : P ⟶ Q) (hQ : Q.IsRigid) : P.IsRigid :=
  fun _ σ hσ α hα ↦ hQ σ hσ (φ.app _ α) (by rw [← NatTrans.naturality_apply, hα])

/-- For a rigid $`\mathcal{P}`, two arrows $`\sigma \tau : X \longrightarrow Y` of
$`\operatorname{Ell}/B` with the same morphism of bases, with {lean}`τ` an isomorphism, which pull
back some level structure $`\alpha \in \mathcal{P}(Y)` to the same element, are equal: the
automorphism $`\sigma \gg \tau^{-1}` of {lean}`X` lies over the identity and fixes $`\tau^* \alpha`.
-/
theorem IsRigid.eq_of_base_eq_of_map_eq (hP : P.IsRigid) (σ τ : X ⟶ Y) [IsIso τ]
    (hb : σ.base = τ.base) (α : P.obj (op Y)) (h : P.map σ.op α = P.map τ.op α) : σ = τ := by
  rw [← comp_inv_eq_id τ]
  refine P.isRigid_iff.1 hP _ (by simp [hb]) (P.map τ.op α) ?_
  have hinv : P.map (inv τ).op (P.map τ.op α) = α := by
    rw [← Functor.map_comp_apply, ← op_comp, IsIso.inv_hom_id, op_id, Functor.map_id_apply]
  rw [op_comp, Functor.map_comp_apply, hinv, h]

/-- The simultaneous problem $`(\mathcal{P}, \mathcal{Q})` is rigid when $`\mathcal{P}` is. -/
theorem IsRigid.tensor_left (hP : P.IsRigid) : (P ⊗ Q).IsRigid :=
  hP.of_hom (fst P Q)

/-- The simultaneous problem $`(\mathcal{P}, \mathcal{Q})` is rigid when $`\mathcal{Q}` is. -/
theorem IsRigid.tensor_right (hQ : Q.IsRigid) : (P ⊗ Q).IsRigid :=
  hQ.of_hom (snd P Q)

/-- *A representable moduli problem is rigid* (Katz–Mazur A.4.1.2): if $`\mathcal{P}` is represented
by an object {lean}`U` of $`\operatorname{Ell}/B`, in the sense that arrows $`X \longrightarrow U`
of $`\operatorname{Ell}/B` correspond naturally to elements of $`\mathcal{P}(X)`, then
$`\mathcal{P}` is rigid. -/
theorem isRigid_of_representableBy {U : EllObj B} (R : P.RepresentableBy U) : P.IsRigid := by
  intro X σ hσ α hα
  refine EllObj.hom_ext_of_comp (R.homEquiv.symm α) ?_ (hσ.trans (EllObj.id_base X).symm)
  rw [R.comp_homEquiv_symm, Category.id_comp]
  exact congrArg R.homEquiv.symm hα

end ModuliProblem

end TauCeti.AlgebraicGeometry
