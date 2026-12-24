/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.RingedSpace.LocallyRingedSpace
public import Mathlib.Topology.Category.TopCat.ULift
public import TauCeti.Algebra.Category.Ring.ULift
public import TauCeti.Topology.Sheaves.Homeomorph
public import Mathlib.Geometry.RingedSpace.OpenImmersion
public import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.CategoryTheory.Filtered.Final
import scripts.DocRoles

set_option doc.verso true

/-!
# The universe lift of a locally ringed space

For a locally ringed space $`X` in universe $`u`,
{forward_lean}`AlgebraicGeometry.LocallyRingedSpace.ulift X` is the locally ringed space in universe
$`\max(u, v)` whose points are {forward_lean}`ULift X` and whose ring of sections over the open set
corresponding to $`U \subseteq X` is $`\operatorname{ULift}(\mathcal{O}_X(U))`. This transports
locally ringed spaces built from types in universe $`0`, such as spaces of holomorphic functions on
open subsets of $`\mathbb{C}^n`, to any universe.

## Main definitions

* {forward_lean}`AlgebraicGeometry.LocallyRingedSpace.uliftOpensEquiv X`: the open sets of
  {forward_lean}`ULift X` are those of $`X`.
* {forward_lean}`AlgebraicGeometry.LocallyRingedSpace.ulift X`: the universe lift of $`X`.
* {forward_lean}`AlgebraicGeometry.LocallyRingedSpace.uliftStalkIso X x`: the stalk of
  {forward_lean}`AlgebraicGeometry.LocallyRingedSpace.ulift X` at {forward_lean}`ULift.up x` is
  {name}`ULift` of the stalk of $`X` at $`x`;
  {forward_lean (ns := AlgebraicGeometry.LocallyRingedSpace)}`uliftStalkRingEquiv X x` is the
  resulting ring isomorphism with the stalk of $`X` at $`x`.
* {forward_lean}`AlgebraicGeometry.LocallyRingedSpace.uliftΓIso X`: the global sections of
  {forward_lean}`AlgebraicGeometry.LocallyRingedSpace.ulift X` are {name}`ULift` of those of $`X`.
* {forward_lean}`AlgebraicGeometry.LocallyRingedSpace.uliftMap f`: the universe lift of a morphism
  $`f`, which is an open immersion when $`f` is one; its maps of global sections and of stalks are
  the universe lifts of those of $`f`
  ({forward}`AlgebraicGeometry.LocallyRingedSpace.uliftΓIso_inv_comp_Γ_map_uliftMap`, and
  {forward}`AlgebraicGeometry.LocallyRingedSpace.uliftMap_stalkMap_comp_uliftStalkIso_hom` through
  the stalk isomorphisms
  {forward (full := AlgebraicGeometry.LocallyRingedSpace.uliftStalkIso)}`uliftStalkIso`). It
  commutes with the morphisms to $`\operatorname{Spec}(\operatorname{ULift}(R))` induced by
  compatible ring maps to global sections
  ({forward}`AlgebraicGeometry.LocallyRingedSpace.uliftMap_comp_toΓSpec_comp_locallyRingedSpaceMap`).

The sheaf condition is transported along {name}`CommRingCat.uliftFunctor`, which preserves
$`u`-small limits, and along the equivalence of the sites of open sets. The stalks are computed with
{name}`CommRingCat.uliftFunctor`, which preserves $`u`-small filtered colimits, and with the
finality of the corresponding functor between open neighbourhoods.
-/

public noncomputable section

universe v u

open CategoryTheory Limits TopologicalSpace Opposite

namespace AlgebraicGeometry.LocallyRingedSpace

variable (X : LocallyRingedSpace.{u})

/-- The open sets of the universe lift {lean}`ULift X` of the underlying space of {lean}`X`
correspond to those of {lean}`X`, by taking preimages along {name}`ULift.up`. -/
@[expose]
def uliftOpensEquiv : Opens (TopCat.uliftFunctor.{v}.obj X.carrier) ≌ Opens X.carrier :=
  (TopCat.uliftFunctorObjHomeo.{v} X.carrier).symm.opensCongr.equivalence

/-- A point {lean}`x` lies in the open set of {lean}`X` corresponding to an open set {lean}`U` of
{lean}`ULift X` exactly when {lean}`ULift.up x` lies in {lean}`U`. -/
@[simp]
theorem mem_uliftOpensEquiv_functor_obj {U : Opens (TopCat.uliftFunctor.{v}.obj X.carrier)}
    {x : X.carrier} : x ∈ (uliftOpensEquiv.{v} X).functor.obj U ↔ ULift.up x ∈ U :=
  Iff.rfl

/-- A point {lean}`ULift.up x` lies in the open set of {lean}`ULift X` corresponding to an open set
{lean}`V` of {lean}`X` exactly when {lean}`x` lies in {lean}`V`. -/
@[simp]
theorem up_mem_uliftOpensEquiv_inverse_obj {V : Opens X.carrier} {x : X.carrier} :
    (ULift.up x : TopCat.uliftFunctor.{v}.obj X.carrier) ∈ (uliftOpensEquiv.{v} X).inverse.obj V ↔
      x ∈ V :=
  Iff.rfl

/-- The whole space of {lean}`ULift X` corresponds to the whole space of {lean}`X`. -/
@[simp]
theorem uliftOpensEquiv_functor_obj_top :
    (uliftOpensEquiv.{v} X).functor.obj ⊤ = ⊤ :=
  (rfl)

/-- The correspondence of open sets is a continuous functor of sites, by
{name}`Homeomorph.opensCongr_isDenseSubsite`; this transports the sheaf condition from {lean}`X` to
its universe lift. -/
instance : (uliftOpensEquiv.{v} X).functor.IsContinuous (Opens.grothendieckTopology _)
    (Opens.grothendieckTopology _) :=
  inferInstanceAs
    ((TopCat.uliftFunctorObjHomeo.{v} X.carrier).symm.opensCongr.equivalence.functor.IsContinuous
      (Opens.grothendieckTopology _) (Opens.grothendieckTopology _))

/-- The structure presheaf of the universe lift: its sections over an open set $`U` of
{lean}`ULift X` are {name}`ULift` of the sections of {lean}`X` over the corresponding open set of
{lean}`X`. -/
@[expose]
def uliftPresheaf :
    (TopCat.uliftFunctor.{v}.obj X.carrier).Presheaf CommRingCat.{max u v} :=
  (uliftOpensEquiv.{v} X).functor.op ⋙ X.presheaf ⋙ CommRingCat.uliftFunctor.{v}

/-- The sections of the lifted structure presheaf over {lean}`U` are {name}`ULift` of the sections
of {lean}`X` over the corresponding open set. -/
theorem uliftPresheaf_obj (U : Opens (TopCat.uliftFunctor.{v}.obj X.carrier)) :
    (uliftPresheaf.{v} X).obj (op U) =
      CommRingCat.uliftFunctor.{v}.obj
        (X.presheaf.obj (op ((uliftOpensEquiv.{v} X).functor.obj U))) :=
  (rfl)

/-- The lifted structure presheaf is a sheaf. -/
theorem isSheaf_uliftPresheaf : (uliftPresheaf.{v} X).IsSheaf :=
  Functor.op_comp_isSheaf_of_isSheaf _ _ _ _ (Presheaf.isSheaf_comp_of_isSheaf _ _ _ X.IsSheaf)

/-- Open neighbourhoods of {lean}`ULift.up x` in {lean}`ULift X` give open neighbourhoods of
{lean}`x` in {lean}`X`. -/
def uliftOpenNhdsFunctor (x : X.carrier) :
    OpenNhds (TopCat.uliftFunctorObjHomeo.{v} X.carrier x) ⥤ OpenNhds x :=
  Monotone.functor (f := fun U ↦ (⟨(uliftOpensEquiv.{v} X).functor.obj U.val, U.property⟩ :
      OpenNhds x))
    fun _ _ h ↦ ((uliftOpensEquiv.{v} X).functor.map (homOfLE h)).le

/-- Every open neighbourhood of {lean}`x` contains one coming from {lean}`ULift X`, so stalks of the
universe lift may be computed on the neighbourhoods of {lean}`x`. -/
instance (x : X.carrier) : (uliftOpenNhdsFunctor.{v} X x).op.Final := by
  refine Functor.final_of_exists_of_isFiltered _ (fun U ↦ ?_) fun _ _ ↦ ?_
  · exact ⟨op ⟨(uliftOpensEquiv.{v} X).inverse.obj U.unop.val, U.unop.property⟩,
      ⟨(homOfLE ((uliftOpensEquiv.{v} X).counitIso.hom.app U.unop.val).le).op⟩⟩
  · exact ⟨_, 𝟙 _, Subsingleton.elim _ _⟩

/-- The stalk of the lifted structure presheaf, computed as the image of the stalk of {lean}`X`
under {name}`CommRingCat.uliftFunctor`; {forward}`uliftStalkIso` restates it for {lean}`X.ulift`. -/
private def uliftPresheafStalkIso (x : X.carrier) :
    (uliftPresheaf.{v} X).stalk (ULift.up x) ≅
      CommRingCat.uliftFunctor.{v}.obj (X.presheaf.stalk x) :=
  (colimit.isColimit _).coconePointUniqueUpToIso
    ((Functor.Final.isColimitWhiskerEquiv (uliftOpenNhdsFunctor.{v} X x).op _).symm
      (isColimitOfPreserves CommRingCat.uliftFunctor.{v}
        (colimit.isColimit ((OpenNhds.inclusion x).op ⋙ X.presheaf))))

/-- *The universe lift of a locally ringed space.* The points of {lean}`X.ulift` are
{lean}`ULift X`, and its sections over an open set $`U` are {name}`ULift` of the sections of
{lean}`X` over the corresponding open set {forward_lean}`(uliftOpensEquiv X).functor.obj U` of
{lean}`X`. -/
@[expose, pp_with_univ]
def ulift : LocallyRingedSpace.{max u v} where
  carrier := TopCat.uliftFunctor.{v}.obj X.carrier
  presheaf := uliftPresheaf.{v} X
  IsSheaf := isSheaf_uliftPresheaf.{v} X
  isLocalRing := by
    rintro ⟨x⟩
    have : IsLocalRing (CommRingCat.uliftFunctor.{v}.obj (X.presheaf.stalk x)) :=
      ULift.ringEquiv.symm.isLocalRing
    exact (uliftPresheafStalkIso.{v} X x).symm.commRingCatIsoToRingEquiv.isLocalRing

/-- The underlying space of the universe lift is {name}`ULift` of the underlying space. -/
@[simp]
theorem ulift_carrier : (ulift.{v} X).carrier = TopCat.uliftFunctor.{v}.obj X.carrier :=
  (rfl)

/-- The structure sheaf of the universe lift is {name}`uliftPresheaf`. -/
@[simp]
theorem ulift_presheaf : (ulift.{v} X).presheaf = uliftPresheaf.{v} X :=
  (rfl)

/-- The stalk of the universe lift at {lean}`ULift.up x` is {name}`ULift` of the stalk of {lean}`X`
at {lean}`x`. -/
def uliftStalkIso (x : X.carrier) :
    (ulift.{v} X).presheaf.stalk (ULift.up x) ≅
      CommRingCat.uliftFunctor.{v}.obj (X.presheaf.stalk x) :=
  uliftPresheafStalkIso.{v} X x

/-- The stalk isomorphism of the universe lift sends the germ of a section at {lean}`ULift.up x` to
the lift of its germ at {lean}`x`. -/
@[reassoc (attr := simp), elementwise (attr := simp)]
theorem germ_uliftStalkIso_hom (U : Opens (ulift.{v} X).carrier) (x : X.carrier)
    (hx : ULift.up x ∈ U) :
    (ulift.{v} X).presheaf.germ U (ULift.up x) hx ≫ (uliftStalkIso.{v} X x).hom =
      CommRingCat.uliftFunctor.{v}.map
        (X.presheaf.germ ((uliftOpensEquiv.{v} X).functor.obj U) x hx) :=
  IsColimit.comp_coconePointUniqueUpToIso_hom _ _
    (op (⟨U, hx⟩ : OpenNhds (TopCat.uliftFunctorObjHomeo.{v} X.carrier x)))

/-- The stalk of the universe lift at {lean}`ULift.up x` is isomorphic, as a ring, to the stalk of
{lean}`X` at {lean}`x`. -/
def uliftStalkRingEquiv (x : X.carrier) :
    (ulift.{v} X).presheaf.stalk (ULift.up x) ≃+* X.presheaf.stalk x :=
  (uliftStalkIso.{v} X x).commRingCatIsoToRingEquiv.trans ULift.ringEquiv

/-- The stalk ring isomorphism of the universe lift sends the germ of a section at
{lean}`ULift.up x` to the germ at {lean}`x` of the corresponding section of {lean}`X`. -/
@[simp]
theorem uliftStalkRingEquiv_germ (U : Opens (ulift.{v} X).carrier) (x : X.carrier)
    (hx : ULift.up x ∈ U) (f : (ulift.{v} X).presheaf.obj (op U)) :
    uliftStalkRingEquiv.{v} X x ((ulift.{v} X).presheaf.germ U (ULift.up x) hx f) =
      X.presheaf.germ ((uliftOpensEquiv.{v} X).functor.obj U) x hx f.down :=
  congrArg ULift.down (germ_uliftStalkIso_hom_apply.{v} X U x hx f)

/-- The global sections of the universe lift are {name}`ULift` of the global sections. -/
def uliftΓIso :
    Γ.obj (op (ulift.{v} X)) ≅ CommRingCat.uliftFunctor.{v}.obj (Γ.obj (op X)) :=
  Iso.refl _

/-- The global sections isomorphism of the universe lift is the identity on underlying values. -/
theorem uliftΓIso_hom_apply (f : Γ.obj (op (ulift.{v} X))) :
    (uliftΓIso.{v} X).hom f = ULift.up (ULift.down f : Γ.obj (op X)) :=
  (rfl)

/-- The inverse global sections isomorphism of the universe lift is the identity on underlying
values. -/
theorem uliftΓIso_inv_apply (f : CommRingCat.uliftFunctor.{v}.obj (Γ.obj (op X))) :
    (uliftΓIso.{v} X).inv f = (ULift.up f.down : (ulift.{v} X).presheaf.obj (op ⊤)) :=
  (rfl)

/-! ### Morphisms -/

section Hom

variable {X} {Y : LocallyRingedSpace.{u}} (f : X ⟶ Y)

/-- The stalk maps of a morphism of presheafed spaces which is {forward_lean}`ULift.map f` on points
and the universe lift of the section maps of {lean}`f` on sections are the universe lifts of the
stalk maps of {lean}`f`. This describes the stalk maps of {lean}`uliftMap f` before
{lean}`uliftMap f` itself is defined, since their locality is a field of {lean}`uliftMap f`. -/
private theorem stalkMap_mk_comp_uliftStalkIso_hom
    (c : (ulift.{v} Y).presheaf ⟶ (TopCat.uliftFunctor.{v}.map f.base) _* (ulift.{v} X).presheaf)
    (hc : ∀ V, c.app V = CommRingCat.uliftFunctor.{v}.map
      (f.c.app (op ((uliftOpensEquiv.{v} Y).functor.obj V.unop))))
    (x : X.carrier) :
    PresheafedSpace.Hom.stalkMap (X := (ulift.{v} X).toPresheafedSpace)
        (Y := (ulift.{v} Y).toPresheafedSpace) ⟨TopCat.uliftFunctor.{v}.map f.base, c⟩
        (ULift.up x) ≫ (uliftStalkIso.{v} X x).hom =
      (uliftStalkIso.{v} Y (f.base x)).hom ≫
        CommRingCat.uliftFunctor.{v}.map (f.stalkMap x) := by
  refine TopCat.Presheaf.stalk_hom_ext _ fun V hV ↦ ?_
  -- The points of `X.ulift` are only definitionally those of `ULift X`, so these rewrites need
  -- `erw`.
  erw [PresheafedSpace.stalkMap_germ_assoc, germ_uliftStalkIso_hom_assoc, germ_uliftStalkIso_hom,
    hc]
  exact (CommRingCat.uliftFunctor.{v}.map_comp _ _).symm.trans
    ((congrArg CommRingCat.uliftFunctor.{v}.map
      (PresheafedSpace.stalkMap_germ f.toHom _ x hV).symm).trans
      (CommRingCat.uliftFunctor.{v}.map_comp _ _))

/-- The stalk maps of the morphism of presheafed spaces in
{name}`stalkMap_mk_comp_uliftStalkIso_hom` are local. -/
private theorem isLocalHom_stalkMap_mk
    (c : (ulift.{v} Y).presheaf ⟶ (TopCat.uliftFunctor.{v}.map f.base) _* (ulift.{v} X).presheaf)
    (hc : ∀ V, c.app V = CommRingCat.uliftFunctor.{v}.map
      (f.c.app (op ((uliftOpensEquiv.{v} Y).functor.obj V.unop))))
    (p : (ulift.{v} X).carrier) :
    IsLocalHom (PresheafedSpace.Hom.stalkMap (X := (ulift.{v} X).toPresheafedSpace)
        (Y := (ulift.{v} Y).toPresheafedSpace) ⟨TopCat.uliftFunctor.{v}.map f.base, c⟩ p).hom := by
  obtain ⟨x⟩ := p
  have : IsLocalHom (CommRingCat.uliftFunctor.{v}.map (f.stalkMap x)).hom :=
    ⟨fun a ha ↦ (IsLocalHom.map_nonunit (f := (f.stalkMap x).hom) a.down
      (ha.map ULift.ringEquiv)).map ULift.ringEquiv.symm⟩
  have key : IsLocalHom (((uliftStalkIso.{v} Y (f.base x)).hom ≫
      CommRingCat.uliftFunctor.{v}.map (f.stalkMap x)) ≫ (uliftStalkIso.{v} X x).inv).hom := by
    simp only [CommRingCat.hom_comp]
    infer_instance
  exact ((Iso.eq_comp_inv _).mpr (stalkMap_mk_comp_uliftStalkIso_hom f c hc x)) ▸ key

/-- *The universe lift of a morphism of locally ringed spaces.* On points it is {name}`ULift.map` of
the underlying map, and on the sections over the open set corresponding to $`V` it is the universe
lift of the section map of {lean}`f` over $`V`.

Its points and sections are definitionally those of {lean}`f` ({forward}`uliftMap_base_apply`,
{forward}`uliftMap_c_app`). Its stalk maps agree with the universe lifts of the stalk maps of
{lean}`f` only through the stalk isomorphisms {name}`uliftStalkIso`
({forward}`uliftMap_stalkMap_comp_uliftStalkIso_hom`).

The body is exposed because the statement of {forward}`uliftMap_stalkMap_comp_uliftStalkIso_hom`
composes the stalk map at {forward_lean}`(uliftMap f).base (ULift.up x)` with a map out of the stalk
at {forward_lean}`ULift.up (f.base x)`, which typechecks only when these points are
definitionally equal. -/
@[expose] def uliftMap : ulift.{v} X ⟶ ulift.{v} Y where
  base := TopCat.uliftFunctor.{v}.map f.base
  c :=
    { app V := CommRingCat.uliftFunctor.{v}.map
        (f.c.app (op ((uliftOpensEquiv.{v} Y).functor.obj V.unop)))
      naturality _ _ i :=
        (CommRingCat.uliftFunctor.{v}.map_comp _ _).symm.trans
          ((congrArg CommRingCat.uliftFunctor.{v}.map
            (f.c.naturality ((uliftOpensEquiv.{v} Y).functor.map i.unop).op)).trans
            (CommRingCat.uliftFunctor.{v}.map_comp _ _)) }
  prop p := by exact isLocalHom_stalkMap_mk f _ (fun _ ↦ rfl) p

/-- The universe lift of the identity is the identity. -/
@[simp]
theorem uliftMap_id : uliftMap.{v} (𝟙 X) = 𝟙 (ulift.{v} X) :=
  (rfl)

/-- The universe lift of a composite is the composite of the universe lifts. -/
@[simp]
theorem uliftMap_comp {Z : LocallyRingedSpace.{u}} (g : Y ⟶ Z) :
    uliftMap.{v} (f ≫ g) = uliftMap.{v} f ≫ uliftMap.{v} g :=
  (rfl)

/-- On points, the universe lift of {lean}`f` is {forward_lean}`ULift.map f`. -/
@[simp]
theorem uliftMap_base_apply (x : X.carrier) :
    (uliftMap.{v} f).base (ULift.up x) = ULift.up (f.base x) :=
  (rfl)

/-- On sections, the universe lift of {lean}`f` is the universe lift of the section maps of
{lean}`f`. -/
theorem uliftMap_c_app (V : Opens (ulift.{v} Y).carrier) :
    (uliftMap.{v} f).c.app (op V) =
      CommRingCat.uliftFunctor.{v}.map (f.c.app (op ((uliftOpensEquiv.{v} Y).functor.obj V))) :=
  (rfl)

/-- On global sections, the universe lift of {lean}`f` is the universe lift of the map of global
sections of {lean}`f`. -/
@[reassoc]
theorem uliftΓIso_inv_comp_Γ_map_uliftMap :
    (uliftΓIso.{v} Y).inv ≫ Γ.map (uliftMap.{v} f).op =
      CommRingCat.uliftFunctor.{v}.map (Γ.map f.op) ≫ (uliftΓIso.{v} X).inv :=
  (rfl)

/-- *Universe lifts of morphisms over affine spectra.* If $`f : X \longrightarrow Y` pulls a ring
map {lean}`(φY : R ⟶ Γ.obj (op Y))` back to {lean}`(φX : R ⟶ Γ.obj (op X))`, then the universe lift
of {lean}`f` commutes with the morphisms to $`\operatorname{Spec}(\operatorname{ULift}(R))` induced
by the universe lifts of {lean}`φX` and {lean}`φY`. -/
theorem uliftMap_comp_toΓSpec_comp_locallyRingedSpaceMap {R : CommRingCat.{u}}
    (φX : R ⟶ Γ.obj (op X)) (φY : R ⟶ Γ.obj (op Y)) (h : φY ≫ Γ.map f.op = φX) :
    uliftMap.{v} f ≫ (ulift.{v} Y).toΓSpec ≫ Spec.locallyRingedSpaceMap
        (CommRingCat.uliftFunctor.{v}.map φY ≫ (uliftΓIso.{v} Y).inv) =
      (ulift.{v} X).toΓSpec ≫ Spec.locallyRingedSpaceMap
        (CommRingCat.uliftFunctor.{v}.map φX ≫ (uliftΓIso.{v} X).inv) := by
  have hnat : uliftMap.{v} f ≫ (ulift.{v} Y).toΓSpec =
      (ulift.{v} X).toΓSpec ≫ Spec.locallyRingedSpaceMap (Γ.map (uliftMap.{v} f).op) :=
    identityToΓSpec.naturality _
  rw [reassoc_of% hnat, ← Spec.locallyRingedSpaceMap_comp, Category.assoc,
    uliftΓIso_inv_comp_Γ_map_uliftMap, ← Functor.map_comp_assoc, h]

/-- On stalks, the universe lift of {lean}`f` is the universe lift of the stalk maps of {lean}`f`,
through the stalk isomorphisms {name}`uliftStalkIso`. -/
@[reassoc]
theorem uliftMap_stalkMap_comp_uliftStalkIso_hom (x : X.carrier) :
    (uliftMap.{v} f).stalkMap (ULift.up x) ≫ (uliftStalkIso.{v} X x).hom =
      (uliftStalkIso.{v} Y (f.base x)).hom ≫
        CommRingCat.uliftFunctor.{v}.map (f.stalkMap x) :=
  stalkMap_mk_comp_uliftStalkIso_hom f _ (fun _ ↦ rfl) x

/-- The stalk-ring equivalences intertwine a lifted stalk map with the original stalk map. -/
theorem uliftStalkRingEquiv_stalkMap (x : X.carrier)
    (s : (ulift.{v} Y).presheaf.stalk (ULift.up (f.base x))) :
    uliftStalkRingEquiv.{v} X x (((uliftMap.{v} f).stalkMap (ULift.up x)).hom s) =
      (f.stalkMap x).hom (uliftStalkRingEquiv.{v} Y (f.base x) s) := by
  -- The ring equivalence applies the hom of `uliftStalkIso` and then takes `ULift.down`.
  exact congrArg (fun m ↦ (m.hom s).down) (uliftMap_stalkMap_comp_uliftStalkIso_hom.{v} f x)

/-- The universe lift of an open immersion is an open immersion. -/
instance [H : IsOpenImmersion f] : IsOpenImmersion (uliftMap.{v} f) := by
  refine IsOpenImmersion.of_stalk_iso _ ((Homeomorph.ulift.symm.isOpenEmbedding.comp
    H.base_open).comp Homeomorph.ulift.isOpenEmbedding) (stalk_iso := ?_)
  rintro ⟨x⟩
  have : IsIso (f.stalkMap x) := IsOpenImmersion.stalk_iso f x
  have key : IsIso (((uliftStalkIso.{v} Y (f.base x)).hom ≫
      CommRingCat.uliftFunctor.{v}.map (f.stalkMap x)) ≫ (uliftStalkIso.{v} X x).inv) :=
    inferInstance
  exact ((Iso.eq_comp_inv _).mpr (uliftMap_stalkMap_comp_uliftStalkIso_hom.{v} f x)) ▸ key

end Hom

end AlgebraicGeometry.LocallyRingedSpace
