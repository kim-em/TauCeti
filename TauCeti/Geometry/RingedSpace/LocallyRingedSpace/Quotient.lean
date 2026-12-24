/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.RingedSpace.LocallyRingedSpace
public import Mathlib.Geometry.RingedSpace.OpenImmersion
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Ideal.Quotient
public import TauCeti.Geometry.RingedSpace.PresheafedSpace.Stalks
import scripts.DocRoles

set_option doc.verso true

/-!
# The quotient of a locally ringed space by an ideal sheaf

Let $`X` be a locally ringed space and $`\mathcal{J} \subseteq O_X` an ideal sheaf which is a proper
ideal over every nonempty open set. Then the quotient sheaf $`O_X / \mathcal{J}`
({name}`SheafOfModules.Submodule.quotient`) on the underlying space of $`X` has local stalks, and
$`(X, O_X / \mathcal{J})`
({forward_lean (ns := AlgebraicGeometry.LocallyRingedSpace)}`quotient X 𝒥 h`)
is a locally ringed space with a morphism
{forward_lean (ns := AlgebraicGeometry.LocallyRingedSpace)}`quotientι X 𝒥 h : quotient X 𝒥 h ⟶ X`
which

* is the identity on underlying spaces
  ({forward (full := AlgebraicGeometry.LocallyRingedSpace.quotientι_base_apply)}`quotientι_base_apply`);
* has kernel $`\mathcal{J}`: a section of $`O_X` maps to zero exactly when it is a section of
  $`\mathcal{J}`
  ({forward (full := AlgebraicGeometry.LocallyRingedSpace.quotientι_c_app_eq_zero_iff)}`quotientι_c_app_eq_zero_iff`);
* is surjective on stalks
  ({forward (full := AlgebraicGeometry.LocallyRingedSpace.quotientι_stalkMap_surjective)}`quotientι_stalkMap_surjective`).

It is the closed subspace of $`X` cut out by $`\mathcal{J}`, whose support is all of $`X`: a
morphism of locally ringed spaces $`g : T \longrightarrow X` whose sheaf map kills $`\mathcal{J}`
factors uniquely through
{forward_lean (ns := AlgebraicGeometry.LocallyRingedSpace)}`quotientι X 𝒥 h`
({forward (full := AlgebraicGeometry.LocallyRingedSpace.quotientLift)}`quotientLift`,
{forward (full := AlgebraicGeometry.LocallyRingedSpace.quotientLift_quotientι)}`quotientLift_quotientι`,
{forward (full := AlgebraicGeometry.LocallyRingedSpace.quotientι_hom_ext)}`quotientι_hom_ext`).
These three properties determine the quotient: a morphism $`g : T \longrightarrow X` which is a
homeomorphism on underlying spaces, is surjective on stalks and has kernel exactly $`\mathcal{J}`
induces an isomorphism $`T \cong X_{\mathcal{J}}` with $`X_{\mathcal{J}}` the quotient
{forward}`AlgebraicGeometry.LocallyRingedSpace.quotient`
({forward (full := AlgebraicGeometry.LocallyRingedSpace.isIso_quotientLift)}`isIso_quotientLift`).
For an ideal of definition $`\mathcal{J}` of a formal scheme $`X` this is the space
$`X_{\mathcal{J}} = (X, O_X / \mathcal{J})` underlying the thickenings of $`X`.

## References

* A. Grothendieck and J. Dieudonné, _Éléments de géométrie algébrique I_, Ch. I, 10.5.2.
* K. Fujiwara and F. Kato, _Foundations of Rigid Geometry I_, Ch. I, 1.1.19–1.1.20.
-/

public section

open CategoryTheory TopologicalSpace Opposite
open TauCeti.SheafOfModules

namespace AlgebraicGeometry.LocallyRingedSpace

universe u

variable (X : LocallyRingedSpace.{u}) (𝒥 : (SheafOfModules.unit (ringCatSheaf X.sheaf)).Submodule)

/-! ### Stalks of the quotient sheaf -/

/-- The projection $`O_X \longrightarrow O_X / \mathcal{J}` is surjective on every stalk. -/
theorem stalkFunctor_map_toQuotient_surjective (x : X) :
    Function.Surjective ((TopCat.Presheaf.stalkFunctor CommRingCat x).map 𝒥.toQuotient.hom) :=
  (TopCat.Presheaf.locally_surjective_iff_surjective_on_stalks _).mp
    (SheafOfModules.Submodule.isLocallySurjective_toQuotient 𝒥) x

variable {X 𝒥}

/-- The stalks of $`O_X / \mathcal{J}` are nonzero when {lean}`𝒥` is a proper ideal over every
nonempty open set. -/
theorem nontrivial_stalk_quotient (h𝒥 : ∀ U : Opens X, 𝒥.sections (op U) = ⊤ → U = ⊥)
    (x : X) :
    Nontrivial (TopCat.Presheaf.stalk (C := CommRingCat) 𝒥.quotient.obj x) := by
  refine ⟨⟨1, 0, fun h ↦ ?_⟩⟩
  -- the germs of `1` and `0` agree, so `1` maps to zero in the quotient over a neighbourhood `W`
  obtain ⟨W, hxW, i, j, hW⟩ := TopCat.Presheaf.germ_eq (C := CommRingCat) 𝒥.quotient.obj x
    (U := ⊤) (V := ⊤) trivial trivial 1 0 (by rw [map_one, map_zero]; exact h)
  have h1 : 𝒥.toQuotient.hom.app (op W) 1 = 0 := by
    rw [map_one]
    simpa using hW
  have hW' := h𝒥 W ((Ideal.eq_top_iff_one _).mpr
    ((SheafOfModules.Submodule.toQuotient_app_eq_zero_iff 𝒥).mp h1))
  subst hW'
  exact hxW

/-- The stalks of $`O_X / \mathcal{J}` are local rings: they are nonzero quotients of the local
rings $`O_{X,x}`. -/
theorem isLocalRing_stalk_quotient (h𝒥 : ∀ U : Opens X, 𝒥.sections (op U) = ⊤ → U = ⊥)
    (x : X) :
    IsLocalRing (TopCat.Presheaf.stalk (C := CommRingCat) 𝒥.quotient.obj x) :=
  have := nontrivial_stalk_quotient h𝒥 x
  have : IsLocalRing ((TopCat.Presheaf.stalkFunctor CommRingCat x).obj X.sheaf.obj) :=
    X.isLocalRing x
  IsLocalRing.of_surjective' _ (stalkFunctor_map_toQuotient_surjective X 𝒥 x)

/-! ### The quotient locally ringed space -/

variable (X 𝒥)

/-- The quotient $`(X, O_X / \mathcal{J})` of a locally ringed space by an ideal sheaf {lean}`𝒥`
which is a proper ideal over every nonempty open set: the closed subspace of {lean}`X` cut out by
{lean}`𝒥`, with the same underlying space as {lean}`X`. -/
@[expose] noncomputable def quotient (h𝒥 : ∀ U : Opens X, 𝒥.sections (op U) = ⊤ → U = ⊥) :
    LocallyRingedSpace.{u} where
  carrier := X.carrier
  presheaf := 𝒥.quotient.obj
  IsSheaf := 𝒥.quotient.property
  isLocalRing := isLocalRing_stalk_quotient h𝒥

variable (h𝒥 : ∀ U : Opens X, 𝒥.sections (op U) = ⊤ → U = ⊥)

/-- The underlying space of the quotient is that of {lean}`X`. -/
@[simp]
theorem quotient_carrier : (X.quotient 𝒥 h𝒥).carrier = X.carrier :=
  (rfl)

/-- The structure sheaf of the quotient is $`O_X / \mathcal{J}`. -/
@[simp]
theorem quotient_presheaf : (X.quotient 𝒥 h𝒥).presheaf = 𝒥.quotient.obj :=
  (rfl)

/-- The morphism of presheafed spaces underlying {forward}`quotientι`: the identity of the
underlying space, with the projection $`O_X \longrightarrow O_X / \mathcal{J}` as sheaf map. -/
private noncomputable def quotientιHom :
    (X.quotient 𝒥 h𝒥).toPresheafedSpace ⟶ X.toPresheafedSpace where
  base := 𝟙 (X.quotient 𝒥 h𝒥).carrier
  c := 𝒥.toQuotient.hom

/-- The stalk maps of {name}`quotientιHom` are surjective: it is the identity on spaces and its
sheaf map, the projection $`O_X \longrightarrow O_X / \mathcal{J}`, is locally surjective. -/
private theorem stalkMap_surjective_aux (x : X.quotient 𝒥 h𝒥) :
    Function.Surjective ((quotientιHom X 𝒥 h𝒥).stalkMap x) :=
  PresheafedSpace.stalkMap_surjective_of_isInducing_of_isLocallySurjective _
    Topology.IsInducing.id (SheafOfModules.Submodule.isLocallySurjective_toQuotient 𝒥) x

/-- The canonical morphism {lean}`X.quotient 𝒥 h𝒥 ⟶ X`: the identity on underlying spaces, with the
projection $`O_X \longrightarrow O_X / \mathcal{J}` as sheaf map. -/
@[expose] noncomputable def quotientι : X.quotient 𝒥 h𝒥 ⟶ X where
  base := 𝟙 (X.quotient 𝒥 h𝒥).carrier
  c := 𝒥.toQuotient.hom
  prop x := by
    have := nontrivial_stalk_quotient h𝒥 x
    exact IsLocalHom.of_surjective _ (stalkMap_surjective_aux X 𝒥 h𝒥 x)

/-- The morphism of presheafed spaces underlying {name}`quotientι` is {name}`quotientιHom`. -/
private theorem quotientι_toHom : (X.quotientι 𝒥 h𝒥).toHom = quotientιHom X 𝒥 h𝒥 :=
  (rfl)

/-- The canonical morphism to {lean}`X` is the identity on underlying points. -/
@[simp]
theorem quotientι_base_apply (x : X.quotient 𝒥 h𝒥) : (X.quotientι 𝒥 h𝒥).base x = x :=
  (rfl)

/-- The sheaf map of the canonical morphism to {lean}`X` is the projection
$`O_X \longrightarrow O_X / \mathcal{J}`. -/
@[simp]
theorem quotientι_c : (X.quotientι 𝒥 h𝒥).c = 𝒥.toQuotient.hom :=
  (rfl)

/-- *The kernel of the quotient map.* A section of $`O_X` maps to zero in $`O_X / \mathcal{J}`
exactly when it is a section of {lean}`𝒥`. -/
theorem quotientι_c_app_eq_zero_iff {U : Opens X} {s : X.presheaf.obj (op U)} :
    (X.quotientι 𝒥 h𝒥).c.app (op U) s = 0 ↔ s ∈ 𝒥.sections (op U) :=
  SheafOfModules.Submodule.toQuotient_app_eq_zero_iff 𝒥

/-- The canonical morphism to {lean}`X` is surjective on stalks. -/
theorem quotientι_stalkMap_surjective (x : X.quotient 𝒥 h𝒥) :
    Function.Surjective ((X.quotientι 𝒥 h𝒥).stalkMap x) := by
  dsimp only [Hom.stalkMap, Hom.toShHom, InducedCategory.homMk_hom]
  rw [quotientι_toHom]
  exact stalkMap_surjective_aux X 𝒥 h𝒥 x

/-! ### The universal property -/

variable {X 𝒥 h𝒥} {T : LocallyRingedSpace.{u}}

/-- A morphism whose sheaf map kills the sections of {lean}`𝒥` has ideal kernel containing
{lean}`𝒥`. -/
theorem le_idealKernel_c (g : T ⟶ X)
    (hg : ∀ (U : Opens X) (s : X.presheaf.obj (op U)), s ∈ 𝒥.sections (op U) →
      g.c.app (op U) s = 0) :
    𝒥 ≤ Sheaf.idealKernel
      (⟨g.c⟩ : X.sheaf ⟶ (TopCat.Sheaf.pushforward CommRingCat g.base).obj T.sheaf) :=
  (Sheaf.le_idealKernel_iff
    (⟨g.c⟩ : X.sheaf ⟶ (TopCat.Sheaf.pushforward CommRingCat g.base).obj T.sheaf) 𝒥).mpr
    fun U s hs ↦ hg U.unop s ((SheafOfModules.Submodule.mem_sections (R := X.sheaf)).mpr hs)

/-- The morphism of presheafed spaces underlying {forward}`quotientLift`. -/
private noncomputable def quotientLiftHom (g : T ⟶ X)
    (hg : ∀ (U : Opens X) (s : X.presheaf.obj (op U)), s ∈ 𝒥.sections (op U) →
      g.c.app (op U) s = 0) :
    T.toPresheafedSpace ⟶ (X.quotient 𝒥 h𝒥).toPresheafedSpace where
  base := g.base
  c := (𝒥.quotientLift _ (le_idealKernel_c g hg)).hom

/-- A composite with {name}`quotientιHom`, which is the identity on underlying spaces, has the same
underlying map, and its sheaf map is the projection $`O_X \longrightarrow O_X / \mathcal{J}`
followed by the sheaf map of the first factor. This holds by definition: the composite
{lean}`f.base ≫ 𝟙 _` in {name}`TopCat` is {lean}`f.base`, and pushforward along it agrees with
pushforward along {lean}`f.base` on objects. All later identifications of composites with
{name}`quotientιHom` go through this lemma. -/
private theorem comp_quotientιHom (f : T.toPresheafedSpace ⟶ (X.quotient 𝒥 h𝒥).toPresheafedSpace) :
    f ≫ quotientιHom X 𝒥 h𝒥 = { base := f.base, c := 𝒥.toQuotient.hom ≫ f.c } :=
  (rfl)

private theorem quotientLiftHom_comp_quotientιHom (g : T ⟶ X)
    (hg : ∀ (U : Opens X) (s : X.presheaf.obj (op U)), s ∈ 𝒥.sections (op U) →
      g.c.app (op U) s = 0) :
    quotientLiftHom (h𝒥 := h𝒥) g hg ≫ quotientιHom X 𝒥 h𝒥 = g.toHom := by
  -- the sheaf map of the composite is the projection to `O_X ⧸ 𝒥` followed by the lift, i.e. `g.c`
  have hc : 𝒥.toQuotient.hom ≫ (𝒥.quotientLift _ (le_idealKernel_c g hg)).hom = g.c := by
    rw [← ObjectProperty.FullSubcategory.comp_hom, 𝒥.toQuotient_quotientLift]
  rw [comp_quotientιHom]
  exact congrArg (PresheafedSpace.Hom.mk g.base) hc

/-- *The universal property of the quotient.* A morphism of locally ringed spaces
$`g : T \longrightarrow X` whose sheaf map kills {lean}`𝒥` factors through {lean}`X.quotient 𝒥 h𝒥`
({forward}`quotientLift_quotientι`), uniquely ({forward}`quotientι_hom_ext`). -/
@[expose] noncomputable def quotientLift (g : T ⟶ X)
    (hg : ∀ (U : Opens X) (s : X.presheaf.obj (op U)), s ∈ 𝒥.sections (op U) →
      g.c.app (op U) s = 0) :
    T ⟶ X.quotient 𝒥 h𝒥 where
  base := g.base
  c := (𝒥.quotientLift _ (le_idealKernel_c g hg)).hom
  prop x := by
    -- the stalk map of `g` is the surjective stalk map of `quotientι` followed by that of the lift
    have hg' : IsLocalHom
        ((quotientLiftHom (h𝒥 := h𝒥) g hg ≫ quotientιHom X 𝒥 h𝒥).stalkMap x).hom := by
      rw [quotientLiftHom_comp_quotientιHom]
      exact g.prop x
    rw [PresheafedSpace.stalkMap.comp] at hg'
    refine ⟨fun a ha ↦ ?_⟩
    obtain ⟨b, rfl⟩ := stalkMap_surjective_aux X 𝒥 h𝒥 ((quotientLiftHom g hg).base x) a
    exact (hg'.map_nonunit b ha).map _

/-- The morphism of presheafed spaces underlying {name}`quotientLift` is {name}`quotientLiftHom`. -/
private theorem quotientLift_toHom (g : T ⟶ X)
    (hg : ∀ (U : Opens X) (s : X.presheaf.obj (op U)), s ∈ 𝒥.sections (op U) →
      g.c.app (op U) s = 0) :
    (quotientLift (h𝒥 := h𝒥) g hg).toHom = quotientLiftHom g hg :=
  (rfl)

/-- The lift agrees with the given morphism on underlying spaces. -/
@[simp]
theorem quotientLift_base (g : T ⟶ X)
    (hg : ∀ (U : Opens X) (s : X.presheaf.obj (op U)), s ∈ 𝒥.sections (op U) →
      g.c.app (op U) s = 0) :
    (quotientLift (h𝒥 := h𝒥) g hg).base = g.base :=
  (rfl)

/-- The sheaf map of the lift is the morphism out of the quotient sheaf induced by the sheaf map
of {lean}`g`. -/
@[simp]
theorem quotientLift_c (g : T ⟶ X)
    (hg : ∀ (U : Opens X) (s : X.presheaf.obj (op U)), s ∈ 𝒥.sections (op U) →
      g.c.app (op U) s = 0) :
    (quotientLift (h𝒥 := h𝒥) g hg).c = (𝒥.quotientLift _ (le_idealKernel_c g hg)).hom :=
  (rfl)

/-- The lift composed with the canonical morphism to {lean}`X` is the given morphism. -/
@[reassoc (attr := simp)]
theorem quotientLift_quotientι (g : T ⟶ X)
    (hg : ∀ (U : Opens X) (s : X.presheaf.obj (op U)), s ∈ 𝒥.sections (op U) →
      g.c.app (op U) s = 0) :
    quotientLift (h𝒥 := h𝒥) g hg ≫ X.quotientι 𝒥 h𝒥 = g :=
  Hom.ext' (by
    rw [comp_toHom, quotientLift_toHom, quotientι_toHom]
    exact quotientLiftHom_comp_quotientιHom g hg)

/-- Morphisms into the quotient agree when they agree after the canonical morphism to {lean}`X`. -/
theorem quotientι_hom_ext {f₁ f₂ : T ⟶ X.quotient 𝒥 h𝒥}
    (h : f₁ ≫ X.quotientι 𝒥 h𝒥 = f₂ ≫ X.quotientι 𝒥 h𝒥) : f₁ = f₂ := by
  obtain ⟨⟨b₁, c₁⟩, _⟩ := f₁
  obtain ⟨⟨b₂, c₂⟩, _⟩ := f₂
  -- composing with `quotientι` keeps the underlying map and precomposes the sheaf map with the
  -- projection `O_X ⟶ O_X ⧸ 𝒥`
  have h' := congrArg Hom.toHom h
  rw [comp_toHom, comp_toHom, quotientι_toHom, comp_quotientιHom, comp_quotientιHom] at h'
  injection h' with hb hc
  subst hb
  -- the projection `O_X ⟶ O_X ⧸ 𝒥` is an epimorphism of sheaves
  have := 𝒥.quotient_hom_ext (S := (TopCat.Sheaf.pushforward CommRingCat b₁).obj T.sheaf)
    (ψ₁ := ⟨c₁⟩) (ψ₂ := ⟨c₂⟩) (by ext1; exact eq_of_heq hc)
  cases this
  rfl

/-- The canonical morphism from the quotient to {lean}`X` is a monomorphism. -/
instance : Mono (X.quotientι 𝒥 h𝒥) :=
  ⟨fun _ _ h ↦ quotientι_hom_ext h⟩

/-! ### Uniqueness of the quotient -/

/-- If $`g : T \longrightarrow X` is a homeomorphism on underlying spaces whose kernel is contained
in {lean}`𝒥`, then a germ killed by the stalk map of {lean}`g` is killed by the stalk map of the
quotient morphism. -/
private theorem quotientι_stalkMap_eq_zero_of_stalkMap_eq_zero (g : T ⟶ X)
    (hg : ∀ (U : Opens X) (s : X.presheaf.obj (op U)), g.c.app (op U) s = 0 →
      s ∈ 𝒥.sections (op U))
    (hb : IsHomeomorph g.base) {x : T} {b : X.presheaf.stalk (g.base x)}
    (hb0 : g.stalkMap x b = 0) : (X.quotientι 𝒥 h𝒥).stalkMap (g.base x) b = 0 := by
  obtain ⟨W, hxW, s, rfl⟩ := X.presheaf.exists_germ_eq b
  rw [stalkMap_germ_apply] at hb0
  -- the image of `s` vanishes on a neighbourhood `V` of `x`, hence `s` lies in `𝒥` on `g '' V`
  obtain ⟨V, hxV, iV, i0, hV⟩ := T.presheaf.germ_eq (U := (Opens.map g.base).obj W)
    (V := (Opens.map g.base).obj W) x hxW hxW _ 0 (hb0.trans (map_zero _).symm)
  rw [map_zero] at hV
  let W' : Opens X := ⟨g.base '' V, hb.isOpenMap _ V.isOpen⟩
  have hW'W : W' ≤ W := by
    rintro _ ⟨y, hy, rfl⟩
    exact iV.le hy
  have hpre : (Opens.map g.base).obj W' ≤ V := fun y hy ↦ by
    obtain ⟨z, hz, hzy⟩ := hy
    exact hb.injective hzy ▸ hz
  have hs' : g.c.app (op W') (X.presheaf.map (homOfLE hW'W).op s) = 0 := by
    rw [NatTrans.naturality_apply]
    -- the restriction from `g⁻¹ W` to `g⁻¹ W'` factors through `V`
    have h := congrArg (T.presheaf.map (homOfLE hpre).op) hV
    rw [map_zero, ← ConcreteCategory.comp_apply, ← T.presheaf.map_comp] at h
    exact h
  rw [← X.presheaf.germ_res_apply (homOfLE hW'W) _ ⟨x, hxV, rfl⟩]
  refine (stalkMap_germ_apply (X.quotientι 𝒥 h𝒥) W' (g.base x) ⟨x, hxV, rfl⟩ _).trans ?_
  rw [(quotientι_c_app_eq_zero_iff X 𝒥 h𝒥).mpr (hg W' _ hs'), map_zero]

/-- *Uniqueness of the quotient.* A morphism of locally ringed spaces $`g : T \longrightarrow X`
which is a homeomorphism on underlying spaces, is surjective on stalks, and whose sheaf map has
kernel exactly {lean}`𝒥`, induces an isomorphism {lean}`T ≅ X.quotient 𝒥 h𝒥` over {lean}`X`. -/
theorem isIso_quotientLift (g : T ⟶ X)
    (hg : ∀ (U : Opens X) (s : X.presheaf.obj (op U)), s ∈ 𝒥.sections (op U) ↔
      g.c.app (op U) s = 0)
    (hb : IsHomeomorph g.base) (hs : ∀ x, Function.Surjective (g.stalkMap x)) :
    IsIso (quotientLift (h𝒥 := h𝒥) g fun U s ↦ (hg U s).mp) := by
  set φ := quotientLift (h𝒥 := h𝒥) g fun U s ↦ (hg U s).mp
  have hφ : φ ≫ X.quotientι 𝒥 h𝒥 = g := quotientLift_quotientι _ _
  have hstalk (x : T) : IsIso (φ.stalkMap x) := by
    have e1 (b) : φ.stalkMap x ((X.quotientι 𝒥 h𝒥).stalkMap (φ.base x) b) =
        (φ ≫ X.quotientι 𝒥 h𝒥).stalkMap x b := by
      rw [stalkMap_comp]
      exact (CommRingCat.comp_apply _ _ b).symm
    refine (ConcreteCategory.isIso_iff_bijective _).mpr ⟨?_, ?_⟩
    · -- a germ killed by `φ` comes from a germ killed by `g`, hence killed by `quotientι`
      refine (injective_iff_map_eq_zero (φ.stalkMap x).hom).mpr fun a ha ↦ ?_
      obtain ⟨b, rfl⟩ := quotientι_stalkMap_surjective X 𝒥 h𝒥 (φ.base x) a
      have K := fun b (hb0 : g.stalkMap x b = 0) ↦
        quotientι_stalkMap_eq_zero_of_stalkMap_eq_zero (h𝒥 := h𝒥) g (fun U s ↦ (hg U s).mpr) hb
          hb0
      rw [← hφ] at K
      exact K b ((e1 b).symm.trans ha)
    · -- the stalk maps of `g` are surjective and factor through those of `φ`
      have hsurj : Function.Surjective ((φ ≫ X.quotientι 𝒥 h𝒥).stalkMap x) := by
        rw [hφ]
        exact hs x
      intro c
      obtain ⟨b, rfl⟩ := hsurj c
      exact ⟨_, e1 b⟩
  have : IsOpenImmersion φ := IsOpenImmersion.of_stalk_iso φ hb.isOpenEmbedding
  have : Epi φ.base := (TopCat.epi_iff_surjective _).mpr hb.surjective
  exact IsOpenImmersion.to_iso φ

end AlgebraicGeometry.LocallyRingedSpace
