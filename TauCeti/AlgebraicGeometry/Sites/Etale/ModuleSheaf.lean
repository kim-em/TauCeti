/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.FGModuleCat.Basic
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.AlgebraicGeometry.Sites.EtalePoint
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Exact
public import TauCeti.Algebra.Category.ModuleCat.ForgetCorepresentable
public import TauCeti.AlgebraicGeometry.Sites.Etale.LocallyConstant
import scripts.DocRoles

set_option doc.verso true

/-!
# Étale sheaves of modules: geometric stalks and finite lisse sheaves

Let $`S` be a scheme and $`\Lambda` a ring. This file studies sheaves of $`\Lambda`-modules on the
small étale site of $`S` through their stalks at geometric points, and defines finite lisse sheaves.

A geometric point $`s : \operatorname{Spec} \Omega \longrightarrow S`, with $`\Omega` a separably
closed field, is a point {forward_lean}`AlgebraicGeometry.Scheme.pointSmallEtale s` of the small étale site
(Mathlib). Its fibre functor on sheaves of $`\Lambda`-modules is the stalk functor
{forward_lean}`TauCeti.AlgebraicGeometry.Scheme.etaleStalk Λ s`, with values in
$`\Lambda`-modules. Its underlying set is the stalk of the underlying sheaf of sets. The stalk functor is exact, and the stalks at a
family of geometric points meeting every point of $`S` are jointly conservative, because the
corresponding points of the étale site form a conservative family (Mathlib's
{name}`AlgebraicGeometry.Scheme.isConservative_pointSmallEtale`). Hence exactness of a sequence of
étale sheaves of modules can be tested on stalks. For a morphism of schemes
$`f : X \longrightarrow Y`, the inverse image functor
{name}`AlgebraicGeometry.Scheme.Hom.smallEtalePullback` of f with values in {name}`ModuleCat` Λ (in
universe u) commutes with
{forward (full := TauCeti.AlgebraicGeometry.Scheme.etaleStalk)}`etaleStalk` up to natural
isomorphism ({forward}`AlgebraicGeometry.Scheme.Hom.smallEtalePullbackCompEtaleStalkIso`) and
preserves short exact sequences
({forward}`AlgebraicGeometry.Scheme.Hom.shortExact_map_smallEtalePullback`).

A sheaf of $`\Lambda`-modules is _finite lisse_ if it is étale locally isomorphic to the constant
sheaf on a finitely generated $`\Lambda`-module ({forward}`CategoryTheory.Sheaf.IsFiniteLisse`); for
a finite ring $`\Lambda` these are the étale locally constant sheaves with finite fibres. Its stalks
are finitely generated $`\Lambda`-modules, and being finite lisse is stable under pullback along
arbitrary morphisms of schemes ({forward}`CategoryTheory.Sheaf.IsFiniteLisse.smallEtalePullback`)
and satisfies étale and Zariski descent
({forward}`CategoryTheory.Sheaf.isFiniteLisse_iff_of_etaleCover`,
{forward}`CategoryTheory.Sheaf.isFiniteLisse_iff_of_openCover`). No invertibility hypothesis on
$`\Lambda` is needed.

## Main declarations

* {forward}`TauCeti.AlgebraicGeometry.Scheme.etaleStalk`: the stalk at a geometric point, as a
  functor to $`\Lambda`-modules.
* {forward}`TauCeti.AlgebraicGeometry.Scheme.etaleStalkCompForgetIso`: the underlying set of the
  stalk is the stalk of the underlying sheaf of sets.
* {forward}`TauCeti.AlgebraicGeometry.Scheme.shortExact_map_etaleStalk`: stalks preserve short exact
  sequences.
* {forward}`AlgebraicGeometry.Scheme.Hom.smallEtalePullbackCompEtaleStalkIso`,
  {forward}`AlgebraicGeometry.Scheme.Hom.shortExact_map_smallEtalePullback`: étale inverse image of
  module sheaves commutes with geometric stalks and preserves short exact sequences.
* {forward}`TauCeti.AlgebraicGeometry.Scheme.jointlyReflectIsomorphisms_etaleStalk`,
  {forward}`TauCeti.AlgebraicGeometry.Scheme.isIso_of_forall_isIso_etaleStalk`: stalks at geometric
  points whose images cover $`S` jointly reflect isomorphisms.
* {forward}`CategoryTheory.ShortComplex.exact_iff_exact_map_etaleStalk`,
  {forward}`CategoryTheory.ShortComplex.shortExact_iff_shortExact_map_etaleStalk`: a short complex
  of étale sheaves of modules is (short) exact if and only if it is so on the stalks at a family of
  geometric points whose images cover $`S`;
  {forward (full := CategoryTheory.ShortComplex.exact_iff_forall_exact_map_etaleStalk)}`exact_iff_forall_exact_map_etaleStalk`
  and
  {forward (full := CategoryTheory.ShortComplex.shortExact_iff_forall_shortExact_map_etaleStalk)}`shortExact_iff_forall_shortExact_map_etaleStalk`
  use all geometric points.
* {forward}`CategoryTheory.Sheaf.IsFiniteLisse`: finite lisse étale sheaves of modules.
* {forward}`CategoryTheory.Sheaf.IsFiniteLisse.finite_etaleStalk`: the stalks of a finite lisse
  sheaf are finitely generated.
* {forward}`CategoryTheory.Sheaf.isFiniteLisse_constantSheaf_iff`: on a scheme with a geometric
  point, the constant sheaf on a $`\Lambda`-module $`M` is finite lisse exactly when $`M` is
  finitely generated.
* {forward}`CategoryTheory.Sheaf.isFiniteLisse_iff`,
  {forward}`CategoryTheory.Sheaf.IsFiniteLisse.smallEtalePullback`,
  {forward}`CategoryTheory.Sheaf.isFiniteLisse_iff_of_etaleCover`,
  {forward}`CategoryTheory.Sheaf.isFiniteLisse_iff_of_openCover`: geometric characterization,
  base-change stability, and étale/Zariski descent for finite lisse sheaves.

## References

* A. Grothendieck, M. Artin, J.-L. Verdier, _SGA 4_, Exposé VIII, §3, for stalks at geometric
  points, and Exposé IX, §2, for locally constant sheaves.
* The Stacks Project, Section 59.29, Stalks of étale sheaves, and Section 59.64, Locally constant
  sheaves.
-/

public section

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry Scheme

namespace TauCeti.AlgebraicGeometry.Scheme

variable {S : Scheme.{u}} (Λ : Type u) [Ring Λ]

section Stalk

variable {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ S)

/-- The stalk at the geometric point $`s : \operatorname{Spec} \Omega \longrightarrow S` of an étale
sheaf of {lean}`Λ`-modules, as a {lean}`Λ`-module: the fibre functor of the point
{lean}`pointSmallEtale s` of the small étale site. -/
noncomputable abbrev etaleStalk :
    Sheaf (smallEtaleTopology S) (ModuleCat.{u} Λ) ⥤ ModuleCat.{u} Λ :=
  (pointSmallEtale s).sheafFiber

/-- The underlying set of the stalk of an étale sheaf of {lean}`Λ`-modules at a geometric point is
the stalk of its underlying sheaf of sets. -/
noncomputable def etaleStalkCompForgetIso :
    etaleStalk Λ s ⋙ CategoryTheory.forget (ModuleCat.{u} Λ) ≅
      sheafCompose (smallEtaleTopology S) (CategoryTheory.forget (ModuleCat.{u} Λ)) ⋙
        (pointSmallEtale s).sheafFiber :=
  ((pointSmallEtale s).sheafFiberCompIso (CategoryTheory.forget (ModuleCat.{u} Λ))).symm

variable {Λ}

/-- Under the inverse of {name}`etaleStalkCompForgetIso`, the germ of a section of the underlying
sheaf of sets is the underlying element of its germ as a section of the sheaf of {lean}`Λ`-modules.
-/
@[reassoc (attr := simp), elementwise (attr := simp)]
lemma toPresheafFiber_etaleStalkCompForgetIso_inv_app
    (F : Sheaf (smallEtaleTopology S) (ModuleCat.{u} Λ)) (U : S.Etale)
    (u : (pointSmallEtale s).fiber.obj U) :
    (pointSmallEtale s).toPresheafFiber U u (F.obj ⋙ CategoryTheory.forget (ModuleCat.{u} Λ)) ≫
        (etaleStalkCompForgetIso Λ s).inv.app F =
      (CategoryTheory.forget (ModuleCat.{u} Λ)).map
        ((pointSmallEtale s).toPresheafFiber U u F.obj) :=
  (pointSmallEtale s).toPresheafFiber_presheafFiberCompIso_hom_app _ U u F.obj

/-- Under {name}`etaleStalkCompForgetIso`, the underlying element of the germ of a section of a
sheaf of {lean}`Λ`-modules is its germ as a section of the underlying sheaf of sets. -/
@[reassoc (attr := simp), elementwise (attr := simp)]
lemma toPresheafFiber_etaleStalkCompForgetIso_hom_app
    (F : Sheaf (smallEtaleTopology S) (ModuleCat.{u} Λ)) (U : S.Etale)
    (u : (pointSmallEtale s).fiber.obj U) :
    (CategoryTheory.forget (ModuleCat.{u} Λ)).map
        ((pointSmallEtale s).toPresheafFiber U u F.obj) ≫ (etaleStalkCompForgetIso Λ s).hom.app F =
      (pointSmallEtale s).toPresheafFiber U u (F.obj ⋙ CategoryTheory.forget (ModuleCat.{u} Λ)) :=
  ((Iso.comp_inv_eq ((etaleStalkCompForgetIso Λ s).app F)).1
    (toPresheafFiber_etaleStalkCompForgetIso_inv_app s F U u)).symm

/-- *Stalks are exact.* The stalk functor at a geometric point sends short exact sequences of
étale sheaves of {lean}`Λ`-modules to short exact sequences of {lean}`Λ`-modules. -/
theorem shortExact_map_etaleStalk
    {T : ShortComplex (Sheaf (smallEtaleTopology S) (ModuleCat.{u} Λ))} (hT : T.ShortExact) :
    (T.map (etaleStalk Λ s)).ShortExact :=
  hT.map_of_exact _

end Stalk

section Conservative

variable {Λ}

/-- Stalks at a family of geometric points of {lean}`S` whose images cover {lean}`S` jointly reflect
isomorphisms of étale sheaves of {lean}`Λ`-modules. -/
theorem jointlyReflectIsomorphisms_etaleStalk {ι : Type*} {Ω : ι → Type u}
    [∀ i, Field (Ω i)] [∀ i, IsSepClosed (Ω i)] (s : ∀ i, Spec (.of (Ω i)) ⟶ S)
    (hs : ⋃ i, Set.range (s i) = .univ) :
    JointlyReflectIsomorphisms fun i ↦ etaleStalk Λ (s i) where
  isIso f h :=
    have : ∀ Φ : (ObjectProperty.ofObj fun i ↦ pointSmallEtale (s i)).FullSubcategory,
        IsIso (Φ.obj.sheafFiber.map f) := by
      rintro ⟨_, ⟨i⟩⟩
      exact h i
    ((isConservative_pointSmallEtale s hs).jointlyReflectIsomorphisms (ModuleCat.{u} Λ)).isIso f

/-- *Stalks are conservative.* A morphism of étale sheaves of {lean}`Λ`-modules on {lean}`S` is an
isomorphism as soon as it induces isomorphisms on the stalks at all geometric points. -/
theorem isIso_of_forall_isIso_etaleStalk {F G : Sheaf (smallEtaleTopology S) (ModuleCat.{u} Λ)}
    (φ : F ⟶ G) (h : ∀ (Ω : Type u) [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ S),
      IsIso ((etaleStalk Λ s).map φ)) :
    IsIso φ := by
  rw [((isConservativeFamilyOfPoints_pointSmallEtale' S).jointlyReflectIsomorphisms
    (ModuleCat.{u} Λ)).isIso_iff]
  rintro ⟨_, ⟨_⟩⟩
  exact h _ _

end Conservative

end TauCeti.AlgebraicGeometry.Scheme

namespace AlgebraicGeometry.Scheme.Hom

open TauCeti.AlgebraicGeometry.Scheme

/-- At a geometric point $`s : \operatorname{Spec} \Omega \longrightarrow X`, the stalk of
{lean}`(f.smallEtalePullback (ModuleCat.{u} Λ)).obj (F : Sheaf (smallEtaleTopology Y) _)` as a
{lean}`Λ`-module identifies naturally with the stalk of $`F` at $`s \gg f`. -/
noncomputable abbrev smallEtalePullbackCompEtaleStalkIso {X Y : Scheme.{u}} (f : X ⟶ Y)
    (Λ : Type u) [Ring Λ] {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X) :
    f.smallEtalePullback (ModuleCat.{u} Λ) ⋙ etaleStalk Λ s ≅ etaleStalk Λ (s ≫ f) :=
  f.smallEtalePullbackCompSheafFiberIso (ModuleCat.{u} Λ) s

/-- *Inverse image of étale module sheaves is exact.* Pulling back along any morphism of schemes
$`f : X \longrightarrow Y` sends short exact sequences of étale sheaves of {lean}`Λ`-modules on
{lean}`Y` to short exact sequences on {lean}`X`. -/
theorem shortExact_map_smallEtalePullback {X Y : Scheme.{u}} (f : X ⟶ Y) {Λ : Type u} [Ring Λ]
    {T : ShortComplex (Sheaf (smallEtaleTopology Y) (ModuleCat.{u} Λ))} (hT : T.ShortExact) :
    (T.map (f.smallEtalePullback (ModuleCat.{u} Λ))).ShortExact :=
  hT.map_of_exact _

end AlgebraicGeometry.Scheme.Hom

namespace CategoryTheory.ShortComplex

open TauCeti.AlgebraicGeometry.Scheme

variable {S : Scheme.{u}} {Λ : Type u} [Ring Λ]
  (T : ShortComplex (Sheaf (smallEtaleTopology S) (ModuleCat.{u} Λ)))

/-- *Exactness is tested on stalks.* A short complex of étale sheaves of {lean}`Λ`-modules on
{lean}`S` is exact if and only if it is exact on the stalks at a family of geometric points whose
images cover {lean}`S`. -/
theorem exact_iff_exact_map_etaleStalk {ι : Type*} {Ω : ι → Type u} [∀ i, Field (Ω i)]
    [∀ i, IsSepClosed (Ω i)] (s : ∀ i, Spec (.of (Ω i)) ⟶ S)
    (hs : ⋃ i, Set.range (s i) = .univ) :
    T.Exact ↔ ∀ i, (T.map (etaleStalk Λ (s i))).Exact :=
  (jointlyReflectIsomorphisms_etaleStalk s hs).exact_iff T

/-- A short complex of étale sheaves of {lean}`Λ`-modules on {lean}`S` is short exact if and only if
it is short exact on the stalks at a family of geometric points whose images cover {lean}`S`. -/
theorem shortExact_iff_shortExact_map_etaleStalk {ι : Type*} {Ω : ι → Type u}
    [∀ i, Field (Ω i)] [∀ i, IsSepClosed (Ω i)] (s : ∀ i, Spec (.of (Ω i)) ⟶ S)
    (hs : ⋃ i, Set.range (s i) = .univ) :
    T.ShortExact ↔ ∀ i, (T.map (etaleStalk Λ (s i))).ShortExact :=
  (jointlyReflectIsomorphisms_etaleStalk s hs).shortExact_iff T

/-- A short complex of étale sheaves of {lean}`Λ`-modules on {lean}`S` is exact if and only if it is
exact on the stalks at all geometric points. -/
theorem exact_iff_forall_exact_map_etaleStalk :
    T.Exact ↔ ∀ (Ω : Type u) [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ S),
      (T.map (etaleStalk Λ s)).Exact := by
  refine ⟨fun hT _ _ _ s ↦ hT.map _, fun h ↦ ?_⟩
  rw [((isConservativeFamilyOfPoints_pointSmallEtale' S).jointlyReflectIsomorphisms
    (ModuleCat.{u} Λ)).exact_iff]
  rintro ⟨_, ⟨_⟩⟩
  exact h _ _

/-- A short complex of étale sheaves of {lean}`Λ`-modules on {lean}`S` is short exact if and only if
it is short exact on the stalks at all geometric points. -/
theorem shortExact_iff_forall_shortExact_map_etaleStalk :
    T.ShortExact ↔ ∀ (Ω : Type u) [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ S),
      (T.map (etaleStalk Λ s)).ShortExact := by
  refine ⟨fun hT _ _ _ s ↦ shortExact_map_etaleStalk s hT, fun h ↦ ?_⟩
  rw [((isConservativeFamilyOfPoints_pointSmallEtale' S).jointlyReflectIsomorphisms
    (ModuleCat.{u} Λ)).shortExact_iff]
  rintro ⟨_, ⟨_⟩⟩
  exact h _ _

end CategoryTheory.ShortComplex

namespace CategoryTheory.Sheaf

open TauCeti.AlgebraicGeometry.Scheme

variable {S : Scheme.{u}} {Λ : Type u} [Ring Λ]

/-- An étale sheaf of {lean}`Λ`-modules on {lean}`S` is _finite lisse_ if it is étale locally
isomorphic to the constant sheaf on a finitely generated {lean}`Λ`-module: every étale
{lean}`S`-scheme is covered by étale maps $`V \longrightarrow U` over which the sheaf is the
constant sheaf on a finitely generated module. -/
abbrev IsFiniteLisse (F : Sheaf (smallEtaleTopology S) (ModuleCat.{u} Λ)) : Prop :=
  F.IsLocallyConstantIn (smallEtaleTopology S) (ModuleCat.isFG Λ)

/-- The constant étale sheaf on a finitely generated {lean}`Λ`-module is finite lisse. -/
theorem isFiniteLisse_constantSheaf (M : ModuleCat.{u} Λ) [Module.Finite Λ M] :
    ((constantSheaf (smallEtaleTopology S) (ModuleCat.{u} Λ)).obj M).IsFiniteLisse :=
  isLocallyConstantIn_constantSheaf (P := ModuleCat.isFG Λ) ‹_›

theorem IsFiniteLisse.of_iso {F G : Sheaf (smallEtaleTopology S) (ModuleCat.{u} Λ)}
    (e : F ≅ G) (hF : F.IsFiniteLisse) : G.IsFiniteLisse :=
  IsLocallyConstantIn.of_iso e hF

/-- Being finite lisse is invariant under isomorphism of sheaves. -/
instance : ObjectProperty.IsClosedUnderIsomorphisms
    fun F : Sheaf (smallEtaleTopology S) (ModuleCat.{u} Λ) ↦ F.IsFiniteLisse :=
  ⟨fun e h ↦ h.of_iso e⟩

/-- The stalks of a finite lisse étale sheaf of {lean}`Λ`-modules at geometric points are finitely
generated {lean}`Λ`-modules. -/
theorem IsFiniteLisse.finite_etaleStalk {F : Sheaf (smallEtaleTopology S) (ModuleCat.{u} Λ)}
    (hF : F.IsFiniteLisse) {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ S) :
    Module.Finite Λ ((etaleStalk Λ s).obj F) := by
  obtain ⟨M, hM, ⟨e⟩⟩ := IsLocallyConstantIn.exists_sheafFiber_iso hF (pointSmallEtale s)
  have := M.isFG_iff.1 hM
  exact Module.Finite.equiv e.symm.toLinearEquiv

/-- On a scheme with a geometric point, the constant étale sheaf on a {lean}`Λ`-module {lean}`M` is
finite lisse exactly when {lean}`M` is finitely generated: its stalk at the point is {lean}`M`. -/
theorem isFiniteLisse_constantSheaf_iff {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (s : Spec (.of Ω) ⟶ S) (M : ModuleCat.{u} Λ) :
    ((constantSheaf (smallEtaleTopology S) (ModuleCat.{u} Λ)).obj M).IsFiniteLisse ↔
      Module.Finite Λ M :=
  ⟨fun h ↦ have := h.finite_etaleStalk s
    .equiv ((pointSmallEtale s).sheafFiberConstantSheafIso M).toLinearEquiv,
    fun _ ↦ isFiniteLisse_constantSheaf M⟩

/-- An étale sheaf of {lean}`Λ`-modules on {lean}`S` is finite lisse as soon as it becomes
isomorphic to constant sheaves on finitely generated {lean}`Λ`-modules along a jointly surjective
family of étale morphisms {lean}`u : ∀ i, U i ⟶ S`. -/
theorem IsFiniteLisse.of_etaleCover_constantSheaf
    {F : Sheaf (smallEtaleTopology S) (ModuleCat.{u} Λ)}
    {ι : Type*} {U : ι → Scheme.{u}} (u : ∀ i, U i ⟶ S) [∀ i, Etale (u i)]
    (hu : ⋃ i, Set.range (u i) = .univ)
    (h : ∀ i, ∃ M : ModuleCat.{u} Λ, Module.Finite Λ M ∧
      Nonempty (((u i).smallEtalePullback (ModuleCat.{u} Λ)).obj F ≅
        (constantSheaf (smallEtaleTopology (U i)) (ModuleCat.{u} Λ)).obj M)) :
    F.IsFiniteLisse :=
  IsLocallyConstantIn.of_etaleCover_constantSheaf u hu h

/-- *Geometric characterization of finite lisse sheaves.* An étale sheaf of {lean}`Λ`-modules on
{lean}`S` is finite lisse if and only if there exists a {lean}`Type u`-indexed jointly surjective
family of étale morphisms $`(u_i : U_i \longrightarrow S)_i` over each of which $`(u_i)^* F` is
isomorphic to the constant sheaf on a finitely generated {lean}`Λ`-module. -/
theorem isFiniteLisse_iff (F : Sheaf (smallEtaleTopology S) (ModuleCat.{u} Λ)) :
    F.IsFiniteLisse ↔
      ∃ (ι : Type u) (U : ι → Scheme.{u}) (u : ∀ i, U i ⟶ S) (_ : ∀ i, Etale (u i)),
        (⋃ i, Set.range (u i) = .univ) ∧
          ∀ i, ∃ M : ModuleCat.{u} Λ, Module.Finite Λ M ∧
            Nonempty (((u i).smallEtalePullback (ModuleCat.{u} Λ)).obj F ≅
              (constantSheaf (smallEtaleTopology (U i)) (ModuleCat.{u} Λ)).obj M) :=
  F.isLocallyConstantIn_smallEtaleTopology_iff _

/-- *Stability of finite lisse sheaves under base change.* Pulling back a finite lisse étale sheaf
of {lean}`Λ`-modules along any morphism of schemes $`f : X \longrightarrow Y` yields a finite lisse
sheaf on {lean}`X`. -/
theorem IsFiniteLisse.smallEtalePullback {X Y : Scheme.{u}}
    {F : Sheaf (smallEtaleTopology Y) (ModuleCat.{u} Λ)} (hF : F.IsFiniteLisse) (f : X ⟶ Y) :
    ((f.smallEtalePullback (ModuleCat.{u} Λ)).obj F).IsFiniteLisse :=
  IsLocallyConstantIn.smallEtalePullback hF f

section Descent

variable (F : Sheaf (smallEtaleTopology S) (ModuleCat.{u} Λ))

/-- *Étale descent for finite lisse sheaves.* An étale sheaf of {lean}`Λ`-modules on {lean}`S` is
finite lisse if and only if its pullbacks along a jointly surjective étale family
{lean}`u : ∀ i, U i ⟶ S` are finite lisse. -/
theorem isFiniteLisse_iff_of_etaleCover {ι : Type*} {U : ι → Scheme.{u}}
    (u : ∀ i, U i ⟶ S) [∀ i, Etale (u i)] (hu : ⋃ i, Set.range (u i) = .univ) :
    F.IsFiniteLisse ↔ ∀ i, (((u i).smallEtalePullback (ModuleCat.{u} Λ)).obj F).IsFiniteLisse :=
  F.isLocallyConstantIn_smallEtaleTopology_iff_of_etaleCover _ u hu

/-- An étale sheaf of {lean}`Λ`-modules on {lean}`S` is finite lisse if and only if its pullback
along a surjective étale morphism $`u : U \longrightarrow S` is finite lisse. -/
theorem isFiniteLisse_iff_of_etale_of_surjective {U : Scheme.{u}} (u : U ⟶ S)
    [Etale u] [Surjective u] :
    F.IsFiniteLisse ↔ ((u.smallEtalePullback (ModuleCat.{u} Λ)).obj F).IsFiniteLisse :=
  F.isLocallyConstantIn_smallEtaleTopology_iff_of_etale_of_surjective _ u

/-- *Zariski descent for finite lisse sheaves.* An étale sheaf of {lean}`Λ`-modules on {lean}`S` is
finite lisse if and only if its restrictions to the pieces of an open cover {lean}`𝒰 : S.OpenCover`
are finite lisse. -/
theorem isFiniteLisse_iff_of_openCover (𝒰 : S.OpenCover) :
    F.IsFiniteLisse ↔ ∀ i, (((𝒰.f i).smallEtalePullback (ModuleCat.{u} Λ)).obj F).IsFiniteLisse :=
  F.isLocallyConstantIn_smallEtaleTopology_iff_of_openCover _ 𝒰

end Descent

end CategoryTheory.Sheaf
