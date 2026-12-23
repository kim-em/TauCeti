/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import TauCeti.AlgebraicGeometry.FiniteEtale.Basic
public import TauCeti.AlgebraicGeometry.ResidueField
public import TauCeti.CategoryTheory.Comma.Over.Pullback
import TauCeti.AlgebraicGeometry.Morphisms.Etale.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Rank
import scripts.DocRoles

set_option doc.verso true

/-!
# Base change and geometric fibres of finite étale schemes

Finite étale morphisms are stable under base change, so pulling back along
$`f : T \longrightarrow S` restricts Mathlib's
{name (full := CategoryTheory.Over.pullback)}`Over.pullback` along $`f` to a functor
{forward_lean (ns := TauCeti.FiniteEtaleScheme)}`FiniteEtaleScheme.pullback f` from finite étale
$`S`-schemes to finite étale $`T`-schemes. Base change along identities and composites is identified
with the identity and with composites of base changes by
{forward (full := TauCeti.FiniteEtaleScheme.pullbackId)}`pullbackId` and
{forward (full := TauCeti.FiniteEtaleScheme.pullbackComp)}`pullbackComp`, whose components are those
of {name (full := CategoryTheory.Over.pullbackId)}`Over.pullbackId` and
{name (full := CategoryTheory.Over.pullbackComp)}`Over.pullbackComp`. These identifications are
coherent:
{forward_lean (ns := TauCeti.FiniteEtaleScheme)}`pullbackComp (x : _ ⟶ S) (CategoryTheory.CategoryStruct.id S)`
is the base change of
{forward (full := TauCeti.FiniteEtaleScheme.pullbackId)}`pullbackId`
({forward (full := TauCeti.FiniteEtaleScheme.pullbackComp_id_inv_app_comp_eqToHom)}`pullbackComp_id_inv_app_comp_eqToHom`),
and the two identifications of base change along a triple composite agree
({forward (full := TauCeti.FiniteEtaleScheme.pullbackComp_comp_inv_app_comp_eqToHom)}`pullbackComp_comp_inv_app_comp_eqToHom`),
up to the equalities $`x \gg 𝟙 S = x` and $`x \gg f \gg g = (x \gg f) \gg g`. In particular, base
change along a scheme isomorphism is an equivalence of categories
({forward (full := TauCeti.FiniteEtaleScheme.pullbackIsoEquiv)}`pullbackIsoEquiv`).

For a geometric point $`x : \operatorname{Spec} \Omega \longrightarrow S`, with $`\Omega` a
separably closed field, the _geometric fibre functor_
{forward (full := TauCeti.FiniteEtaleScheme.fiber)}`FiniteEtaleScheme.fiber` at $`x` sends a finite
étale $`S`-scheme $`X` to the finite set attached to $`X \times_S \operatorname{Spec} \Omega` by the
classification of finite étale schemes over a separably closed field. Its automorphism group is the
étale fundamental group $`\pi_1(S, x)`
({forward (full := TauCeti.FiniteEtaleScheme.EtaleFundamentalGroup)}`FiniteEtaleScheme.EtaleFundamentalGroup`
at $`x`), and an étale path from $`x` to a geometric point
$`y : \operatorname{Spec} \Omega' \longrightarrow S`
({forward (full := TauCeti.FiniteEtaleScheme.EtalePath)}`FiniteEtaleScheme.EtalePath` from $`x` to
$`y`) is a natural isomorphism $`\operatorname{fiber}(x) \cong \operatorname{fiber}(y)`. Paths are
not required to stay in a connected component and no base points are chosen, so the paths between
all geometric points of $`S` form a groupoid whose identity, inverse and composition are
{name (full := CategoryTheory.Iso.refl)}`Iso.refl`,
{name (full := CategoryTheory.Iso.symm)}`Iso.symm` and
{name (full := CategoryTheory.Iso.trans)}`Iso.trans`.

Further structure on these is developed elsewhere.
{module -checked}`TauCeti.CategoryTheory.Aut.Torsor` makes $`\pi_1(S, y)` act simply transitively on
the paths from $`x` to $`y` by postcomposition, and $`\pi_1(S, x)^{mop}` by precomposition; a path
$`\gamma` from $`x` to $`y` identifies $`\pi_1(S, x)` with $`\pi_1(S, y)` by conjugation,
{name (full := CategoryTheory.Iso.conjAut)}`Iso.conjAut` γ, which is a homeomorphism for the
profinite topologies
({name (scope := "TauCeti.CategoryTheory.Galois.Topology")}`CategoryTheory.Iso.continuousConjAut`,
in {module -checked}`TauCeti.CategoryTheory.Galois.Topology`). Over a connected base any two
geometric points are joined by a path
({name (scope := "TauCeti.AlgebraicGeometry.FiniteEtale.Galois.Category")}`TauCeti.FiniteEtaleScheme.nonempty_fiber_iso`,
in {module -checked}`TauCeti.AlgebraicGeometry.FiniteEtale.Galois.Category`), so the paths from $`x`
to $`y` form a torsor under $`\pi_1(S, y)`; over a disconnected base,
{module -checked}`TauCeti.AlgebraicGeometry.FiniteEtale.Galois.Component` describes which geometric
points are joined by paths.

A finite étale scheme has as many points in a geometric fibre as its rank at the underlying base
point
({forward (full := TauCeti.FiniteEtaleScheme.natCard_fiber_obj)}`FiniteEtaleScheme.natCard_fiber_obj`),
so the count is locally constant. The formula uses
{name}`AlgebraicGeometry.Scheme.Hom.natCard_eq_finrank_of_etale` over the separably closed field and
Mathlib's base-change theorem {name}`AlgebraicGeometry.Scheme.Hom.finrank_pullback_snd`. Over a
connected base, a count of one at a chosen geometric point characterizes isomorphisms by Mathlib's
rank-one criterion {name}`AlgebraicGeometry.Scheme.Hom.isIso_iff_finrank_eq`.

The fibre functor is corepresented by the geometric point itself:
{forward (full := TauCeti.FiniteEtaleScheme.fiberCompInclIso)}`FiniteEtaleScheme.fiberCompInclIso`
identifies $`\operatorname{fiber}(x)` with the set of lifts of $`x` to $`X`, that is, with morphisms
{forward_lean}`CategoryTheory.Over.mk (x : (T : AlgebraicGeometry.Scheme) ⟶ S) ⟶ X` in
{name (full := CategoryTheory.Over)}`Over` $`S`. Its proof combines the adjunction
{forward_lean}`CategoryTheory.Over.map (x : (T : AlgebraicGeometry.Scheme) ⟶ S) ⊣ CategoryTheory.Over.pullback x`
with
{forward_lean (ns := TauCeti.FiniteEtaleScheme)}`equivOfIsSepClosedFunctorCompInclIso`, which
identifies the finite set attached to a finite étale $`\operatorname{Spec} \Omega`-scheme with its
set of sections; the lift attached to a point is that section composed with the projection
$`X \times_S \operatorname{Spec} \Omega \longrightarrow X`
({forward (full := TauCeti.FiniteEtaleScheme.fiberCompInclIso_hom_app_left)}`fiberCompInclIso_hom_app_left`).
Changing the geometric point along a morphism of bases is
{forward (full := TauCeti.FiniteEtaleScheme.pullbackCompFiberIso)}`pullbackCompFiberIso`, compatibly
with identities and composites
({forward (full := TauCeti.FiniteEtaleScheme.pullbackCompFiberIso_id_hom_app)}`pullbackCompFiberIso_id_hom_app`,
{forward (full := TauCeti.FiniteEtaleScheme.pullbackCompFiberIso_comp_hom_app)}`pullbackCompFiberIso_comp_hom_app`).
On lifts, {forward (full := TauCeti.FiniteEtaleScheme.pullbackCompFiberIso)}`pullbackCompFiberIso`
composes a lift to $`X \times_S T` with the projection to $`X`
({forward (full := TauCeti.FiniteEtaleScheme.fiberCompInclIso_hom_app_pullbackCompFiberIso_hom_app_left)}`fiberCompInclIso_hom_app_pullbackCompFiberIso_hom_app_left`).
These compatibilities make the étale fundamental group functorial in the scheme.

## Main definitions

* {forward}`TauCeti.FiniteEtaleScheme.pullback`: base change of finite étale schemes.
* {forward}`TauCeti.FiniteEtaleScheme.fiber`: the geometric fibre functor at a geometric point.
* {forward}`TauCeti.FiniteEtaleScheme.EtaleFundamentalGroup` at $`x`: the étale fundamental group
  $`\pi_1(S, x)`.
* {forward}`TauCeti.FiniteEtaleScheme.EtalePath` from $`x` to $`y`: étale paths from $`x` to $`y`.

## References

* A. Grothendieck, _SGA 1_, Exposé V, §§4–7.
* H. W. Lenstra, _Galois theory for schemes_, Section 5.
* The Stacks Project, Section 58.5 (_Finite étale covers of schemes_) and Section 58.6
  (tag 0BND, _Fundamental groups of schemes_).
-/

public section

open CategoryTheory Limits AlgebraicGeometry Opposite

universe u

namespace TauCeti.FiniteEtaleScheme

variable {S T U V : Scheme.{u}}

/-- Base change of finite étale schemes along $`f : T \longrightarrow S`, sending $`X` to
$`X \times_S T` over {lean}`T`. On underlying objects over the bases it is Mathlib's
{lean}`Over.pullback f`. -/
@[expose] noncomputable def pullback (f : T ⟶ S) : FiniteEtaleScheme S ⥤ FiniteEtaleScheme T :=
  (finiteEtaleSchemeProperty T).lift ((finiteEtaleSchemeProperty S).ι ⋙ Over.pullback f)
    fun X ↦ (finiteEtaleSchemeProperty_iff _).mpr
      ⟨inferInstanceAs (IsFinite (Limits.pullback.snd X.obj.hom f)),
        inferInstanceAs (Etale (Limits.pullback.snd X.obj.hom f))⟩

/-- Forgetting finiteness and étaleness, base change is {name}`Over.pullback`. -/
@[simp]
theorem pullback_comp_ι (f : T ⟶ S) :
    pullback f ⋙ (finiteEtaleSchemeProperty T).ι =
      (finiteEtaleSchemeProperty S).ι ⋙ Over.pullback f :=
  (rfl)

/-- The scheme over {lean}`T` underlying a base change is {lean}`Over.pullback f` of the original.
-/
@[simp]
theorem pullback_obj_obj (f : T ⟶ S) (X : FiniteEtaleScheme S) :
    ((pullback f).obj X).obj = (Over.pullback f).obj X.obj :=
  (rfl)

/-- On morphisms, base change is {lean}`Over.pullback f`. -/
@[simp]
theorem pullback_map_hom (f : T ⟶ S) {X Y : FiniteEtaleScheme S} (g : X ⟶ Y) :
    ((pullback f).map g).hom = (Over.pullback f).map g.hom :=
  (rfl)

/-- Base change along the identity is the identity, with components those of
{name}`Over.pullbackId`. -/
noncomputable def pullbackId : pullback (𝟙 S) ≅ 𝟭 _ :=
  NatIso.ofComponents (fun X ↦ ObjectProperty.isoMk _ (Over.pullbackId.app X.obj))
    fun f ↦ ObjectProperty.hom_ext _ (Over.pullbackId.hom.naturality f.hom)

/-- The components of {lean}`pullbackId.hom` are those of
{lean}`(Over.pullbackId : Over.pullback (𝟙 S) ≅ 𝟭 _).hom`. -/
@[simp]
theorem pullbackId_hom_app_hom (X : FiniteEtaleScheme S) :
    (pullbackId.hom.app X).hom = Over.pullbackId.hom.app X.obj :=
  (rfl)

/-- The components of {lean}`pullbackId.inv` are those of
{lean}`(Over.pullbackId : Over.pullback (𝟙 S) ≅ 𝟭 _).inv`. -/
@[simp]
theorem pullbackId_inv_app_hom (X : FiniteEtaleScheme S) :
    (pullbackId.inv.app X).hom = Over.pullbackId.inv.app X.obj :=
  (rfl)

/-- Base change along a composite is the composite of the base changes, with components those
of {name}`Over.pullbackComp`. -/
noncomputable def pullbackComp (f : T ⟶ S) (g : S ⟶ U) :
    pullback (f ≫ g) ≅ pullback g ⋙ pullback f :=
  NatIso.ofComponents (fun X ↦ ObjectProperty.isoMk _ ((Over.pullbackComp f g).app X.obj))
    fun h ↦ ObjectProperty.hom_ext _ ((Over.pullbackComp f g).hom.naturality h.hom)

/-- The components of {lean}`(pullbackComp f g).hom` are those of {name}`Over.pullbackComp`. -/
@[simp]
theorem pullbackComp_hom_app_hom (f : T ⟶ S) (g : S ⟶ U) (X : FiniteEtaleScheme U) :
    ((pullbackComp f g).hom.app X).hom = (Over.pullbackComp f g).hom.app X.obj :=
  (rfl)

/-- The components of {lean}`(pullbackComp f g).inv` are those of {name}`Over.pullbackComp`. -/
@[simp]
theorem pullbackComp_inv_app_hom (f : T ⟶ S) (g : S ⟶ U) (X : FiniteEtaleScheme U) :
    ((pullbackComp f g).inv.app X).hom = (Over.pullbackComp f g).inv.app X.obj :=
  (rfl)

/-- Base change along $`x : T \longrightarrow S` of the identification {name}`pullbackId` of base
change along the identity is the composition isomorphism {lean}`pullbackComp x (𝟙 S)`, up to the
equality $`x \gg 𝟙 S = x`. -/
@[reassoc]
theorem pullbackComp_id_inv_app_comp_eqToHom (x : T ⟶ S) (X : FiniteEtaleScheme S) :
    (pullbackComp x (𝟙 S)).inv.app X ≫
        eqToHom (congrArg (fun x ↦ (pullback x).obj X) (Category.comp_id x)) =
      (pullback x).map (pullbackId.hom.app X) :=
  -- Morphisms of finite étale schemes, and `eqToHom` between them, are those of `Over T`.
  ObjectProperty.hom_ext _ (Over.pullbackComp_id_inv_app_comp_eqToHom x X.obj)

/-- The two ways of identifying base change along $`x \gg f \gg g` with the composite of the base
changes along {lean}`g`, {lean}`f` and {lean}`x` agree, up to the equality
$`x \gg f \gg g = (x \gg f) \gg g`. -/
@[reassoc]
theorem pullbackComp_comp_inv_app_comp_eqToHom (x : V ⟶ T) (f : T ⟶ S) (g : S ⟶ U)
    (X : FiniteEtaleScheme U) :
    (pullbackComp x (f ≫ g)).inv.app X ≫
        eqToHom (congrArg (fun x ↦ (pullback x).obj X) (Category.assoc x f g).symm) =
      (pullback x).map ((pullbackComp f g).hom.app X) ≫
        (pullbackComp x f).inv.app ((pullback g).obj X) ≫ (pullbackComp (x ≫ f) g).inv.app X :=
  -- As above, the identity is checked in `Over V`. The component lemmas reduce it to the coherence
  -- of `Over.pullbackCompIsoOfEq`, whose objects agree with these by `pullback_obj_obj`.
  ObjectProperty.hom_ext _ (by
    have h := Over.pullbackCompIsoOfEq_hom_app_eq (a := f) (b := g) (x := x)
      rfl rfl rfl (Category.assoc x f g).symm X.obj
    simp only [Over.pullbackCompIsoOfEq_hom_app, Over.pullbackCompIsoOfEq_rfl, Iso.symm_hom,
      Iso.symm_inv] at h
    simp only [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.eqToHom_hom,
      pullbackComp_inv_app_hom, pullbackComp_hom_app_hom, pullback_map_hom]
    exact h)

private lemma eqToIso_congrArg_pullback_hom_app_hom {f g : T ⟶ S} (h : f = g)
    (X : FiniteEtaleScheme S) :
    ((eqToIso (congrArg pullback h)).hom.app X).hom =
      eqToHom (congrArg (fun k ↦ (Over.pullback k).obj X.obj) h) := by
  subst h; rfl

/-- Base change of finite étale schemes along a scheme isomorphism is an equivalence, with unit and
counit given directly by {name}`pullbackId` and {name}`pullbackComp`. -/
noncomputable def pullbackIsoEquiv (e : T ≅ S) :
    FiniteEtaleScheme S ≌ FiniteEtaleScheme T where
  functor := pullback e.hom
  inverse := pullback e.inv
  unitIso := pullbackId.symm ≪≫ eqToIso (congrArg pullback e.inv_hom_id.symm) ≪≫
    pullbackComp e.inv e.hom
  counitIso := (pullbackComp e.hom e.inv).symm ≪≫ eqToIso (congrArg pullback e.hom_inv_id) ≪≫
    pullbackId
  functor_unitIso_comp X := by
    apply ObjectProperty.hom_ext
    simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
      ObjectProperty.FullSubcategory.comp_hom, pullback_map_hom, pullbackId_inv_app_hom,
      pullbackId_hom_app_hom, pullbackComp_hom_app_hom, pullbackComp_inv_app_hom,
      ObjectProperty.FullSubcategory.id_hom]
    rw [eqToIso_congrArg_pullback_hom_app_hom e.inv_hom_id.symm,
      eqToIso_congrArg_pullback_hom_app_hom e.hom_inv_id]
    exact Over.pullback_iso_triangle e X.obj

/-- The forward functor of {lean}`pullbackIsoEquiv e` is base change along {lean}`e.hom`. -/
@[simp]
theorem pullbackIsoEquiv_functor (e : T ≅ S) :
    (pullbackIsoEquiv e).functor = pullback e.hom :=
  (rfl)

/-- The inverse functor of {lean}`pullbackIsoEquiv e` is base change along {lean}`e.inv`. -/
@[simp]
theorem pullbackIsoEquiv_inverse (e : T ≅ S) :
    (pullbackIsoEquiv e).inverse = pullback e.inv :=
  (rfl)

/-- The unit of {lean}`pullbackIsoEquiv e` is built from {name}`pullbackId` and
{lean}`pullbackComp e.inv e.hom`. -/
@[simp]
theorem pullbackIsoEquiv_unitIso (e : T ≅ S) :
    (pullbackIsoEquiv e).unitIso ≪≫ eqToIso (by
      rw [pullbackIsoEquiv_functor, pullbackIsoEquiv_inverse]) =
      pullbackId.symm ≪≫ eqToIso (congrArg pullback e.inv_hom_id.symm) ≪≫
        pullbackComp e.inv e.hom := by
  apply Iso.ext; apply NatTrans.ext; funext X
  exact Category.comp_id _

/-- The counit of {lean}`pullbackIsoEquiv e` is built from {lean}`pullbackComp e.hom e.inv` and
{name}`pullbackId`. -/
@[simp]
theorem pullbackIsoEquiv_counitIso (e : T ≅ S) :
    eqToIso (by rw [pullbackIsoEquiv_functor, pullbackIsoEquiv_inverse]) ≪≫
      (pullbackIsoEquiv e).counitIso =
      (pullbackComp e.hom e.inv).symm ≪≫ eqToIso (congrArg pullback e.hom_inv_id) ≪≫
        pullbackId := by
  apply Iso.ext; apply NatTrans.ext; funext X
  exact Category.id_comp _

/-- Base change of finite étale schemes along an isomorphism is an equivalence of categories. -/
instance isEquivalence_pullback (f : T ⟶ S) [IsIso f] : (pullback f).IsEquivalence := by
  rw [← asIso_hom f, ← pullbackIsoEquiv_functor]
  exact (pullbackIsoEquiv (asIso f)).isEquivalence_functor

/-- Faithfulness of {name}`FiniteEtaleScheme.pullback` composes along any factorization
$`h \gg f = g` of base morphisms. -/
theorem faithful_pullback_of_fac (h : T ⟶ S) (f : S ⟶ U) (g : T ⟶ U) (hfac : h ≫ f = g)
    [(pullback h).Faithful] [(pullback f).Faithful] : (pullback g).Faithful :=
  Functor.Faithful.of_iso (eqToIso (congrArg pullback hfac.symm) ≪≫ pullbackComp h f).symm

/-- Fullness of {name}`FiniteEtaleScheme.pullback` composes along any factorization $`h \gg f = g`
of base morphisms. -/
theorem full_pullback_of_fac (h : T ⟶ S) (f : S ⟶ U) (g : T ⟶ U) (hfac : h ≫ f = g)
    [(pullback h).Full] [(pullback f).Full] : (pullback g).Full :=
  Functor.Full.of_iso (eqToIso (congrArg pullback hfac.symm) ≪≫ pullbackComp h f).symm

variable {Ω : Type u} [Field Ω] [IsSepClosed Ω]

/-- The geometric fibre functor at a geometric point
$`x : \operatorname{Spec} \Omega \longrightarrow S`, for {lean}`Ω` separably closed: a finite étale
{lean}`S`-scheme $`X` goes to the finite set classifying $`X \times_S \operatorname{Spec} \Omega`.
-/
@[expose] noncomputable def fiber (x : Spec (.of Ω) ⟶ S) : FiniteEtaleScheme S ⥤ FintypeCat.{u} :=
  pullback x ⋙ (equivOfIsSepClosed Ω).functor

/-- The geometric fibre functor is base change to the geometric point followed by the
classification of finite étale schemes over a separably closed field. -/
theorem fiber_def (x : Spec (.of Ω) ⟶ S) :
    fiber x = pullback x ⋙ (equivOfIsSepClosed Ω).functor :=
  (rfl)

/-- The cardinality of a geometric fibre of a finite étale scheme is its rank at the
underlying point of the base. -/
@[simp]
theorem natCard_fiber_obj (Y : FiniteEtaleScheme S) (x : Spec (.of Ω) ⟶ S) :
    Nat.card ((fiber x).obj Y) = Y.obj.hom.finrank (x default) := by
  rw [fiber_def, Functor.comp_obj]
  let Z := (pullback x).obj Y
  let e : Z.obj ≅ Over.mk Z.obj.hom := Over.isoMk (Iso.refl _)
  calc
    Nat.card ((equivOfIsSepClosed Ω).functor.obj Z) = Nat.card (Over.mk (𝟙 _) ⟶ Z.obj) :=
      Nat.card_congr ((equivOfIsSepClosedFunctorCompInclIso Ω).app Z).toEquiv
    _ = Nat.card (Over.mk (𝟙 _) ⟶ Over.mk Z.obj.hom) :=
      Nat.card_congr (Iso.homCongr (Iso.refl _) e)
    _ = Z.obj.hom.finrank default := Z.obj.hom.natCard_eq_finrank_of_etale default
    _ = Y.obj.hom.finrank (x default) := by
      rw [pullback_obj_obj]
      exact (congrArg (fun g ↦ Scheme.Hom.finrank g (default : Spec (.of Ω)))
        (Over.pullback_obj_hom x Y.obj)).trans
        (Y.obj.hom.finrank_pullback_snd x default)

/-- The cardinality of the geometric fibre is locally constant along a family of geometric points
whose underlying points vary continuously. -/
theorem isLocallyConstant_natCard_fiber_obj_of_continuous (Y : FiniteEtaleScheme S)
    {T : Type*} [TopologicalSpace T] {K : T → Type u} [∀ t, Field (K t)] [∀ t, IsSepClosed (K t)]
    (x : ∀ t, Spec (.of (K t)) ⟶ S) (hx : Continuous fun t ↦ x t default) :
    IsLocallyConstant fun t ↦ Nat.card ((fiber (x t)).obj Y) := by
  simpa only [natCard_fiber_obj, Function.comp_def] using
    Y.obj.hom.isLocallyConstant_finrank.comp_continuous hx

/-- The cardinality of the fibre over the geometric point defined by an algebraic closure of the
residue field is locally constant as the underlying base point varies. -/
theorem isLocallyConstant_natCard_fiber_obj (Y : FiniteEtaleScheme S) :
    IsLocallyConstant fun s : S ↦ Nat.card ((fiber (S.fromSpecAlgebraicClosure s)).obj Y) := by
  apply Y.isLocallyConstant_natCard_fiber_obj_of_continuous
  simpa only [Scheme.fromSpecAlgebraicClosure_apply] using (continuous_id' (X := S))

/-- A finite étale scheme over a connected base maps isomorphically to the base exactly when
its fibre at one chosen geometric point has cardinality one. -/
theorem isIso_hom_iff_natCard_fiber_obj_eq_one [PreconnectedSpace S] (Y : FiniteEtaleScheme S)
    (x : Spec (.of Ω) ⟶ S) : IsIso Y.obj.hom ↔ Nat.card ((fiber x).obj Y) = 1 := by
  rw [natCard_fiber_obj, Y.obj.hom.isIso_iff_finrank_eq_one (x default)]

/-- The *étale fundamental group* $`\pi_1(S, x)` of a scheme {lean}`S` at a geometric point
$`x : \operatorname{Spec} \Omega \longrightarrow S`: the group of automorphisms of the geometric
fibre functor at {lean}`x` on finite étale {lean}`S`-schemes. Its profinite topology is Mathlib's
topology on automorphism groups of functors to finite sets, available by importing
{module -checked}`Mathlib.CategoryTheory.Galois.Topology`. -/
abbrev EtaleFundamentalGroup (x : Spec (.of Ω) ⟶ S) :=
  Aut (fiber x)

/-- The *étale paths* from a geometric point {lean}`x` to a geometric point {lean}`y` of a scheme
{lean}`S`: the natural isomorphisms between their geometric fibre functors on finite étale
{lean}`S`-schemes. -/
abbrev EtalePath (x : Spec (.of Ω) ⟶ S) {Ω' : Type u} [Field Ω'] [IsSepClosed Ω']
    (y : Spec (.of Ω') ⟶ S) :=
  fiber x ≅ fiber y

/-- The geometric fibre functor at {lean}`x` is corepresented by {lean}`x`: the fibre of $`X` is
naturally the set of lifts of {lean}`x` to $`X`, that is, of morphisms from {lean}`Over.mk x` to
$`X` over {lean}`S`. -/
noncomputable def fiberCompInclIso (x : Spec (.of Ω) ⟶ S) :
    fiber x ⋙ FintypeCat.incl ≅
      (finiteEtaleSchemeProperty S).ι ⋙ coyoneda.obj (op (Over.mk x)) :=
  Iso.symm <| Functor.isoWhiskerLeft _
      (coyoneda.mapIso (Over.isoMk (Iso.refl _) :
          (Over.map x).obj (Over.mk (𝟙 _)) ≅ Over.mk x).op ≪≫
        (Over.mapPullbackAdj x).compCoyonedaIso.app (op (Over.mk (𝟙 _)))) ≪≫
    Functor.isoWhiskerLeft (pullback x) (equivOfIsSepClosedFunctorCompInclIso Ω).symm

/-- A lift {lean}`(g : Over.mk x ⟶ X.obj)` of the geometric point {lean}`x` gives the point of the
fibre corresponding, under {name}`equivOfIsSepClosedFunctorCompInclIso`, to the section of
$`X \times_S \operatorname{Spec} \Omega` adjoint to {lean}`g` under
{lean}`Over.map x ⊣ Over.pullback x`. -/
theorem fiberCompInclIso_inv_app_apply (x : Spec (.of Ω) ⟶ S) (X : FiniteEtaleScheme S)
    (g : Over.mk x ⟶ X.obj) :
    (fiberCompInclIso x).inv.app X g =
      (equivOfIsSepClosedFunctorCompInclIso Ω).inv.app ((pullback x).obj X)
        ((Over.mapPullbackAdj x).homEquiv _ _ (Over.homMk (𝟙 _) ≫ g)) :=
  (rfl)

/-- A point {lean}`y` of the fibre gives the lift of {lean}`x` adjoint, under
{lean}`Over.map x ⊣ Over.pullback x`, to the section of $`X \times_S \operatorname{Spec} \Omega`
corresponding to {lean}`y` under {name}`equivOfIsSepClosedFunctorCompInclIso`. -/
theorem fiberCompInclIso_hom_app_apply (x : Spec (.of Ω) ⟶ S) (X : FiniteEtaleScheme S)
    (y : (fiber x).obj X) :
    (fiberCompInclIso x).hom.app X y =
      Over.homMk (𝟙 _) ≫ ((Over.mapPullbackAdj x).homEquiv _ _).symm
        ((equivOfIsSepClosedFunctorCompInclIso Ω).hom.app ((pullback x).obj X) y) :=
  (rfl)

/-- The lift of {lean}`x` given by a point {lean}`y` of the fibre is the section of
$`X \times_S \operatorname{Spec} \Omega` corresponding to {lean}`y` under
{name}`equivOfIsSepClosedFunctorCompInclIso`, composed with the projection
$`X \times_S \operatorname{Spec} \Omega \longrightarrow X`. -/
theorem fiberCompInclIso_hom_app_left (x : Spec (.of Ω) ⟶ S) (X : FiniteEtaleScheme S)
    (y : (fiber x).obj X) :
    ((fiberCompInclIso x).hom.app X y).left =
      ((equivOfIsSepClosedFunctorCompInclIso Ω).hom.app ((pullback x).obj X) y).left ≫
        Limits.pullback.fst _ _ := by
  rw [fiberCompInclIso_hom_app_apply]
  simp only [Over.comp_left, Over.homMk_left, Category.id_comp]
  -- `Over.mapPullbackAdj` has no projection lemma for its hom-equivalence; this is the
  -- computation rule in its definition.
  rfl

variable (Ω) in
/-- The geometric fibre functor of $`\operatorname{Spec} \Omega` at its identity point is the
classification of finite étale schemes over the separably closed field {lean}`Ω` by finite sets. -/
noncomputable def fiberIdIso : fiber (𝟙 (Spec (.of Ω))) ≅ (equivOfIsSepClosed Ω).functor :=
  Functor.isoWhiskerRight pullbackId _ ≪≫ Functor.leftUnitor _

variable (Ω) in
/-- The components of {name}`fiberIdIso` are the images of those of {name}`pullbackId`. -/
@[simp]
theorem fiberIdIso_hom_app (X : FiniteEtaleScheme (Spec (.of Ω))) :
    (fiberIdIso Ω).hom.app X = (equivOfIsSepClosed Ω).functor.map (pullbackId.hom.app X) :=
  (rfl)

variable (Ω) in
/-- The components of {lean}`(fiberIdIso Ω).inv` are the images of those of {lean}`pullbackId.inv`.
-/
@[simp]
theorem fiberIdIso_inv_app (X : FiniteEtaleScheme (Spec (.of Ω))) :
    (fiberIdIso Ω).inv.app X = (equivOfIsSepClosed Ω).functor.map (pullbackId.inv.app X) :=
  (rfl)

/-- Base change along $`f : T \longrightarrow S` followed by the geometric fibre at
$`x : \operatorname{Spec} \Omega \longrightarrow T` is the geometric fibre at the composite
geometric point $`x \gg f`. -/
noncomputable def pullbackCompFiberIso (f : T ⟶ S) (x : Spec (.of Ω) ⟶ T) :
    pullback f ⋙ fiber x ≅ fiber (x ≫ f) :=
  Functor.isoWhiskerRight (pullbackComp x f).symm _

/-- The components of {name}`pullbackCompFiberIso` are the images of those of {name}`pullbackComp`.
-/
@[simp]
theorem pullbackCompFiberIso_hom_app (f : T ⟶ S) (x : Spec (.of Ω) ⟶ T)
    (X : FiniteEtaleScheme S) :
    (pullbackCompFiberIso f x).hom.app X =
      (equivOfIsSepClosed Ω).functor.map ((pullbackComp x f).inv.app X) :=
  (rfl)

/-- The components of {lean}`(pullbackCompFiberIso f x).inv` are the images of those of
{name}`pullbackComp`. -/
@[simp]
theorem pullbackCompFiberIso_inv_app (f : T ⟶ S) (x : Spec (.of Ω) ⟶ T)
    (X : FiniteEtaleScheme S) :
    (pullbackCompFiberIso f x).inv.app X =
      (equivOfIsSepClosed Ω).functor.map ((pullbackComp x f).hom.app X) :=
  (rfl)

/-- Changing the geometric point along the identity: {lean}`pullbackCompFiberIso (𝟙 S) x` is the
geometric fibre of {name}`pullbackId`, up to the equality $`x \gg 𝟙 S = x`. -/
@[reassoc]
theorem pullbackCompFiberIso_id_hom_app (x : Spec (.of Ω) ⟶ S) (X : FiniteEtaleScheme S) :
    (pullbackCompFiberIso (𝟙 S) x).hom.app X ≫
        eqToHom (congrArg (fun x ↦ (fiber x).obj X) (Category.comp_id x)) =
      (fiber x).map (pullbackId.hom.app X) := by
  -- The geometric fibre is base change followed by `(equivOfIsSepClosed Ω).functor`
  -- (`fiber_def`), so this is the image of `pullbackComp_id_inv_app_comp_eqToHom` under it.
  have := congrArg (equivOfIsSepClosed Ω).functor.map (pullbackComp_id_inv_app_comp_eqToHom x X)
  rw [Functor.map_comp, eqToHom_map] at this
  exact this

/-- Changing the geometric point along a composite $`f \gg g` is changing it along {lean}`f` and
then along {lean}`g`, up to the equality $`x \gg f \gg g = (x \gg f) \gg g`. -/
@[reassoc]
theorem pullbackCompFiberIso_comp_hom_app (f : T ⟶ S) (g : S ⟶ U) (x : Spec (.of Ω) ⟶ T)
    (X : FiniteEtaleScheme U) :
    (pullbackCompFiberIso (f ≫ g) x).hom.app X ≫
        eqToHom (congrArg (fun x ↦ (fiber x).obj X) (Category.assoc x f g).symm) =
      (fiber x).map ((pullbackComp f g).hom.app X) ≫
        (pullbackCompFiberIso f x).hom.app ((pullback g).obj X) ≫
          (pullbackCompFiberIso g (x ≫ f)).hom.app X := by
  -- As above, this is the image of `pullbackComp_comp_inv_app_comp_eqToHom` under
  -- `(equivOfIsSepClosed Ω).functor`.
  have := congrArg (equivOfIsSepClosed Ω).functor.map
    (pullbackComp_comp_inv_app_comp_eqToHom x f g X)
  rw [Functor.map_comp, eqToHom_map, Functor.map_comp, Functor.map_comp] at this
  exact this

/-- A point of the geometric fibre at {lean}`x` of the base change $`X \times_S T` is a lift of
{lean}`x` to $`X \times_S T`. Its image under {name}`pullbackCompFiberIso`, a point of the geometric
fibre of {lean}`X` at $`x \gg f`, is the lift of $`x \gg f` obtained by composing with the
projection $`X \times_S T \longrightarrow X`. -/
theorem fiberCompInclIso_hom_app_pullbackCompFiberIso_hom_app_left (f : T ⟶ S)
    (x : Spec (.of Ω) ⟶ T) (X : FiniteEtaleScheme S) (z : (fiber x).obj ((pullback f).obj X)) :
    ((fiberCompInclIso (x ≫ f)).hom.app X ((pullbackCompFiberIso f x).hom.app X z)).left =
      ((fiberCompInclIso x).hom.app ((pullback f).obj X) z).left ≫
        Limits.pullback.fst _ _ := by
  have h := NatTrans.naturality_apply (equivOfIsSepClosedFunctorCompInclIso Ω).hom
    ((pullbackComp x f).inv.app X) z
  have key
      (s : Over.mk (𝟙 (Spec (.of Ω))) ⟶ (Over.pullback x).obj ((Over.pullback f).obj X.obj)) :
      (s ≫ (Over.pullbackComp x f).inv.app X.obj).left ≫ Limits.pullback.fst X.obj.hom (x ≫ f) =
        (s.left ≫ Limits.pullback.fst _ x) ≫ Limits.pullback.fst X.obj.hom f := by
    simp [Over.pullbackComp]
  rw [fiberCompInclIso_hom_app_left, fiberCompInclIso_hom_app_left, pullbackCompFiberIso_hom_app]
  -- `erw`: the naturality square is stated for the composite `equivOfIsSepClosed Ω ⋙ incl`.
  erw [h]
  -- The coyoneda functor acts on a section by postcomposition, and the components of
  -- `pullbackComp` are those of `Over.pullbackComp` (`pullbackComp_inv_app_hom`).
  exact key _

end TauCeti.FiniteEtaleScheme
