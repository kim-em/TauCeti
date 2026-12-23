/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import TauCeti.AlgebraicGeometry.Neron.MappingProperty
import scripts.DocRoles

set_option doc.verso true

/-!
# Marked Néron models

Let $`j : \eta \longrightarrow S` be a morphism of schemes and $`A` an object of
$`\operatorname{Over}(\eta)`. A _Néron model_ of $`A` is a smooth, separated, quasi-compact
$`S`-scheme $`X` together with an identification (the _marking_) of its base change along $`j` with
$`A`, such that $`X` has the Néron mapping property relative to $`j`. Smoothness already gives local
finite presentation, so quasi-compactness is exactly what makes the model of finite type over $`S`.
A _weak Néron model_ carries the same data but only the weak Néron mapping property, tested against
étale $`S`-schemes. We define both at once as
{forward_lean (ns := TauCeti.AlgebraicGeometry.Neron.NeronModel)}`Model P j A` for a class $`P` of
test morphisms: {forward_lean (ns := TauCeti.AlgebraicGeometry.Neron.NeronModel)}`NeronModel j A` is
{forward_lean (ns := TauCeti.AlgebraicGeometry.Neron)}`Model @AlgebraicGeometry.Smooth j A` and
{forward_lean (ns := TauCeti.AlgebraicGeometry.Neron.NeronModel)}`WeakNeronModel j A` is
{forward_lean (ns := TauCeti.AlgebraicGeometry.Neron)}`Model @AlgebraicGeometry.Etale j A`.

The mapping property makes models canonical. Every morphism from the base change of a test object
$`Y` to $`A` extends uniquely to an $`S`-morphism $`Y \longrightarrow X`
({forward (full := TauCeti.AlgebraicGeometry.Neron.Model.extend)}`Model.extend`). A model for a
class $`Q` is a model for every smaller class $`P`
({forward (full := TauCeti.AlgebraicGeometry.Neron.Model.ofLE)}`Model.ofLE`); in particular every
Néron model is a weak Néron model
({forward (full := TauCeti.AlgebraicGeometry.Neron.WeakNeronModel.ofNeronModel)}`WeakNeronModel.ofNeronModel`).
For Néron models, every morphism $`A \longrightarrow B` extends uniquely to a morphism between Néron
models of $`A` and $`B`
({forward (full := TauCeti.AlgebraicGeometry.Neron.NeronModel.extendHom)}`NeronModel.extendHom`),
compatibly with identities and composition, and any two Néron models of the same $`A` are related by
exactly one isomorphism compatible with the markings
({forward (full := TauCeti.AlgebraicGeometry.Neron.NeronModel.existsUnique_iso)}`NeronModel.existsUnique_iso`).
These are the formal consequences of the mapping property on which the group law of a Néron model
and the extension of homomorphisms rest. Weak Néron models are not unique: blowing up a closed point
of the special fibre of a good elliptic model and taking the smooth locus gives a weak Néron model
that is not a Néron model. They are the output of the smoothening process, and a weak Néron model of
an abelian variety is upgraded to a Néron model using the group law.

## Main definitions

* {forward_lean}`TauCeti.AlgebraicGeometry.Neron.Model P j A`: a marked finite-type model of $`A`
  with the mapping property for test morphisms in $`P`.
* {forward_lean}`TauCeti.AlgebraicGeometry.Neron.NeronModel j A`: a marked finite-type Néron model
  of $`A`.
* {forward_lean}`TauCeti.AlgebraicGeometry.Neron.WeakNeronModel j A`: a marked finite-type weak
  Néron model of $`A`.
* {forward (full := TauCeti.AlgebraicGeometry.Neron.Model.homEquiv)}`Model.homEquiv`: the bijection
  between $`S`-morphisms from $`Y` to the total space
  {forward}`TauCeti.AlgebraicGeometry.Neron.Model.model` of a model $`M` and morphisms
  {forward_lean (ns := CategoryTheory)}`(Over.pullback (j : (η : AlgebraicGeometry.Scheme) ⟶ S)).obj Y ⟶ A`,
  for a test object $`Y`.
* {forward (full := TauCeti.AlgebraicGeometry.Neron.Model.extend)}`Model.extend`: the unique
  extension of a generic morphism from a test object.
* {forward (full := TauCeti.AlgebraicGeometry.Neron.Model.genericι)}`Model.genericι`: the morphism
  from the marked fibre to the total space of the model.
* {forward (full := TauCeti.AlgebraicGeometry.Neron.Model.ofIso)}`Model.ofIso`: a model with its
  marking transported along an isomorphism of generic fibres.
* {forward (full := TauCeti.AlgebraicGeometry.Neron.Model.ofLE)}`Model.ofLE`: a model for a class of
  test morphisms, regarded as a model for a smaller class.
* {forward (full := TauCeti.AlgebraicGeometry.Neron.WeakNeronModel.ofNeronModel)}`WeakNeronModel.ofNeronModel`:
  a Néron model, regarded as a weak Néron model.
* {forward (full := TauCeti.AlgebraicGeometry.Neron.Model.ofIsTerminal)}`Model.ofIsTerminal`: the
  base $`S` is the model of a terminal object of $`\operatorname{Over}(\eta)`.
* {forward (full := TauCeti.AlgebraicGeometry.Neron.NeronModel.extendHom)}`NeronModel.extendHom`,
  {forward (full := TauCeti.AlgebraicGeometry.Neron.NeronModel.extendIso)}`NeronModel.extendIso`:
  the extension of a generic morphism or isomorphism to Néron models.

## Main results

* {forward (full := TauCeti.AlgebraicGeometry.Neron.Model.hom_ext)}`Model.hom_ext`: morphisms from a
  test object are determined by their marked restrictions.
* {forward (full := TauCeti.AlgebraicGeometry.Neron.Model.existsUnique_extend)}`Model.existsUnique_extend`:
  each morphism from the base change of a test object to $`A` is the marked restriction of exactly
  one morphism to the model.
* {forward (full := TauCeti.AlgebraicGeometry.Neron.Model.extend_comp_extend)}`Model.extend_comp_extend`:
  extension into one model followed by the extension of a morphism $`\varphi : A \longrightarrow B`
  into a second model is extension into the second model; for a weak Néron model and a Néron model
  this compares extensions along the canonical morphism between them.
* {forward (full := TauCeti.AlgebraicGeometry.Neron.NeronModel.extendHom_id)}`NeronModel.extendHom_id`,
  {forward (full := TauCeti.AlgebraicGeometry.Neron.NeronModel.extendHom_comp)}`NeronModel.extendHom_comp`:
  extension is functorial.
* {forward (full := TauCeti.AlgebraicGeometry.Neron.NeronModel.existsUnique_iso)}`NeronModel.existsUnique_iso`:
  uniqueness of marked Néron models up to unique marked isomorphism.

## References

* S. Bosch, W. Lütkebohmert, M. Raynaud, _Néron Models_, Ergebnisse der Mathematik und ihrer
  Grenzgebiete (3) 21, Springer, 1990, §1.2, Definition 1 and Proposition 2, and §3.5,
  Definition 1.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.Neron

universe u

variable {η S : Scheme.{u}}

/-- A marked finite-type _model_ of an object {lean}`A` of {lean}`Over η` relative to
$`j : \eta \longrightarrow S` for the class {lean}`P` of test morphisms: an {lean}`S`-scheme with
smooth, separated and quasi-compact structure morphism, an isomorphism of its base change along
{lean}`j` with {lean}`A`, and the mapping property relative to {lean}`j` for test objects in
{lean}`P`. -/
structure Model (P : ∀ ⦃X Y : Scheme.{u}⦄, (X ⟶ Y) → Prop) (j : η ⟶ S) (A : Over η) where
  /-- The total space of the model, as an {lean}`S`-scheme. -/
  model : Over S
  /-- The marking: an identification of the base change of the model along {lean}`j` with {lean}`A`.
-/
  genericIso : (Over.pullback j).obj model ≅ A
  /-- The structure morphism of the model is smooth. -/
  smooth : Smooth model.hom
  /-- The structure morphism of the model is separated. -/
  isSeparated : IsSeparated model.hom
  /-- The structure morphism of the model is quasi-compact. -/
  quasiCompact : QuasiCompact model.hom
  /-- The model has the mapping property relative to {lean}`j` for test objects in {lean}`P`. -/
  mappingProperty : MappingProperty P j model

/-- A marked finite-type _Néron model_ of an object {lean}`A` of {lean}`Over η` relative to
$`j : \eta \longrightarrow S`: an {lean}`S`-scheme with smooth, separated and quasi-compact
structure morphism, an isomorphism of its base change along {lean}`j` with {lean}`A`, and the Néron
mapping property relative to {lean}`j` (Bosch–Lütkebohmert–Raynaud, _Néron Models_, §1.2, Definition
1). -/
abbrev NeronModel (j : η ⟶ S) (A : Over η) :=
  Model @Smooth j A

/-- A marked finite-type _weak Néron model_ of an object {lean}`A` of {lean}`Over η` relative to
$`j : \eta \longrightarrow S`: an {lean}`S`-scheme with smooth, separated and quasi-compact
structure morphism, an isomorphism of its base change along {lean}`j` with {lean}`A`, and the weak
Néron mapping property relative to {lean}`j` (compare Bosch–Lütkebohmert–Raynaud, _Néron Models_,
§3.5, Definition 1). Unlike a Néron model, a weak Néron model is not unique. -/
abbrev WeakNeronModel (j : η ⟶ S) (A : Over η) :=
  Model @Etale j A

namespace Model

attribute [instance] smooth isSeparated quasiCompact

variable {P Q : ∀ ⦃X Y : Scheme.{u}⦄, (X ⟶ Y) → Prop} {j : η ⟶ S} {A B : Over η} (M : Model P j A)

/-- The morphism from the marked fibre to the total space of the model. -/
def genericι : A.left ⟶ M.model.left :=
  M.genericIso.inv.left ≫ pullback.fst M.model.hom j

/-- The marking followed by the map to the total space is the base change projection. -/
@[reassoc (attr := simp)]
theorem genericIso_hom_left_genericι :
    M.genericIso.hom.left ≫ M.genericι = pullback.fst M.model.hom j := by
  simp [genericι]

/-- The inverse marking followed by the base change projection is the map to the total space. -/
@[reassoc (attr := simp)]
theorem genericIso_inv_left_fst :
    M.genericIso.inv.left ≫ pullback.fst M.model.hom j = M.genericι :=
  (rfl)

/-- The marked fibre sits over the given base morphism. -/
@[reassoc (attr := simp)]
theorem genericι_comp_hom : M.genericι ≫ M.model.hom = A.hom ≫ j := by
  rw [genericι, Category.assoc, pullback.condition, ← Category.assoc]
  exact congrArg (· ≫ j) (Over.w M.genericIso.inv)

/-- The square determined by the marking is cartesian. -/
theorem isPullback_genericι : IsPullback M.genericι A.hom M.model.hom j :=
  .of_iso_pullback ⟨M.genericι_comp_hom⟩ ((Over.forget η).mapIso M.genericIso.symm) rfl
    (Over.w M.genericIso.inv)

/-- The marked fibre map is affine when the base morphism is affine. -/
instance isAffineHom_genericι [IsAffineHom j] : IsAffineHom M.genericι :=
  MorphismProperty.of_isPullback M.isPullback_genericι.flip inferInstance

/-- The marked fibre map is an open immersion when the base morphism is an open immersion. -/
instance isOpenImmersion_genericι [IsOpenImmersion j] : IsOpenImmersion M.genericι :=
  MorphismProperty.of_isPullback M.isPullback_genericι.flip inferInstance

/-- Two {lean}`S`-morphisms from a test object into a model are equal as soon as their marked
restrictions to {lean}`A` are. -/
theorem hom_ext {Y : Over S} (hY : P Y.hom) {f g : Y ⟶ M.model}
    (h : (Over.pullback j).map f ≫ M.genericIso.hom =
      (Over.pullback j).map g ≫ M.genericIso.hom) : f = g :=
  M.mappingProperty.hom_ext hY ((cancel_mono _).1 h)

/-- For a test object {lean}`Y`, marked restriction is a bijection from the {lean}`S`-morphisms
{lean}`Y ⟶ M.model` to the morphisms from the base change of {lean}`Y` to {lean}`A`. -/
def homEquiv (Y : Over S) (hY : P Y.hom) :
    (Y ⟶ M.model) ≃ ((Over.pullback j).obj Y ⟶ A) :=
  (Equiv.ofBijective _ (M.mappingProperty.bijective Y hY)).trans
    ((Iso.refl _).homCongr M.genericIso)

/-- {name}`Model.homEquiv` is marked restriction. -/
@[simp]
theorem homEquiv_apply {Y : Over S} (hY : P Y.hom) (g : Y ⟶ M.model) :
    M.homEquiv Y hY g = (Over.pullback j).map g ≫ M.genericIso.hom := by
  simp [homEquiv]

/-- The extension of a morphism {lean}`f` from the base change of a test object {lean}`Y` to
{lean}`A`: the unique {lean}`S`-morphism {lean}`Y ⟶ M.model` whose marked restriction is {lean}`f`.
-/
def extend (Y : Over S) (hY : P Y.hom) (f : (Over.pullback j).obj Y ⟶ A) : Y ⟶ M.model :=
  (M.homEquiv Y hY).symm f

/-- The inverse of {name}`Model.homEquiv` is extension. -/
@[simp]
theorem homEquiv_symm_apply {Y : Over S} (hY : P Y.hom) (f : (Over.pullback j).obj Y ⟶ A) :
    (M.homEquiv Y hY).symm f = M.extend Y hY f :=
  (rfl)

/-- The marked restriction of the extension of {lean}`f` is {lean}`f`. -/
@[reassoc (attr := simp)]
theorem map_extend {Y : Over S} (hY : P Y.hom) (f : (Over.pullback j).obj Y ⟶ A) :
    (Over.pullback j).map (M.extend Y hY f) ≫ M.genericIso.hom = f := by
  rw [← homEquiv_apply _ hY, extend, Equiv.apply_symm_apply]

/-- The base change of the extension of {lean}`f` is {lean}`f` followed by the inverse of the
marking. -/
theorem map_extend_eq_comp_inv {Y : Over S} (hY : P Y.hom) (f : (Over.pullback j).obj Y ⟶ A) :
    (Over.pullback j).map (M.extend Y hY f) = f ≫ M.genericIso.inv := by
  simp [← cancel_mono M.genericIso.hom]

/-- A morphism into a model is the extension of {lean}`f` if and only if its marked restriction is
{lean}`f`. -/
theorem eq_extend_iff {Y : Over S} {hY : P Y.hom} {f : (Over.pullback j).obj Y ⟶ A}
    {g : Y ⟶ M.model} :
    g = M.extend Y hY f ↔ (Over.pullback j).map g ≫ M.genericIso.hom = f := by
  rw [extend, Equiv.eq_symm_apply, homEquiv_apply]

/-- A morphism extends {lean}`f` if and only if the square with the marked fibre map commutes. -/
theorem eq_extend_iff_genericι {Y : Over S} {hY : P Y.hom}
    {f : (Over.pullback j).obj Y ⟶ A} {g : Y ⟶ M.model} :
    g = M.extend Y hY f ↔ pullback.fst Y.hom j ≫ g.left = f.left ≫ M.genericι := by
  rw [M.eq_extend_iff]
  have hfst : ((Over.pullback j).map g ≫ M.genericIso.hom).left ≫ M.genericι =
      pullback.fst Y.hom j ≫ g.left := by
    simp [Over.pullback_map_left]
  rw [← hfst]
  refine ⟨fun h ↦ by rw [h], fun h ↦ Over.OverMorphism.ext ?_⟩
  exact M.isPullback_genericι.hom_ext h (by simp)

/-- Precomposing an extension with the base change projection gives the original morphism to
the marked fibre followed by its map to the total space. -/
@[reassoc (attr := simp)]
theorem fst_comp_extend_left {Y : Over S} (hY : P Y.hom) (f : (Over.pullback j).obj Y ⟶ A) :
    pullback.fst Y.hom j ≫ (M.extend Y hY f).left = f.left ≫ M.genericι :=
  M.eq_extend_iff_genericι.mp rfl

/-- Every section of the marked fibre extends uniquely to a section of the model when the
base itself belongs to the test class. -/
theorem existsUnique_section (hP : P (𝟙 S)) (x : Over.mk (𝟙 η) ⟶ A) :
    ∃! s : Over.mk (𝟙 S) ⟶ M.model, j ≫ s.left = x.left ≫ M.genericι := by
  let q : (Over.pullback j).obj (Over.mk (𝟙 S)) ⟶ Over.mk (𝟙 η) :=
    Over.homMk (pullback.snd (𝟙 S) j) (by simp)
  have hf : pullback.fst (𝟙 S) j = pullback.snd (𝟙 S) j ≫ j := by
    simpa using pullback.condition (f := 𝟙 S) (g := j)
  have hsection (s : Over.mk (𝟙 S) ⟶ M.model) :
      s = M.extend _ hP (q ≫ x) ↔ j ≫ s.left = x.left ≫ M.genericι := by
    rw [M.eq_extend_iff_genericι]
    simp only [Over.mk_hom, hf, Over.comp_left, q, Over.homMk_left, Category.assoc, cancel_epi]
  exact ⟨_, (hsection _).1 rfl, fun s hs ↦ (hsection s).2 hs⟩

/-- Uniqueness of the extension: a morphism whose marked restriction is {lean}`f` is the extension
of {lean}`f`. -/
theorem extend_unique {Y : Over S} {hY : P Y.hom} {f : (Over.pullback j).obj Y ⟶ A}
    {g : Y ⟶ M.model} (hg : (Over.pullback j).map g ≫ M.genericIso.hom = f) :
    g = M.extend Y hY f :=
  M.eq_extend_iff.2 hg

/-- Every morphism from the base change of a test object {lean}`Y` to {lean}`A` is the marked
restriction of exactly one {lean}`S`-morphism {lean}`Y ⟶ M.model` (Bosch–Lütkebohmert–Raynaud, §1.2,
Proposition 2). -/
theorem existsUnique_extend {Y : Over S} (hY : P Y.hom) (f : (Over.pullback j).obj Y ⟶ A) :
    ∃! g : Y ⟶ M.model, (Over.pullback j).map g ≫ M.genericIso.hom = f := by
  simpa using (M.homEquiv Y hY).bijective.existsUnique f

/-- Extending the marked restriction of an {lean}`S`-morphism returns that morphism. -/
@[simp]
theorem extend_map {Y : Over S} (hY : P Y.hom) (g : Y ⟶ M.model) :
    M.extend Y hY ((Over.pullback j).map g ≫ M.genericIso.hom) = g :=
  (M.extend_unique (hY := hY) rfl).symm

/-- Extending the marking of {lean}`M` from {lean}`M.model` itself gives the identity. -/
@[simp]
theorem extend_genericIso_hom (hM : P M.model.hom) :
    M.extend M.model hM M.genericIso.hom = 𝟙 M.model :=
  (M.extend_unique (by simp)).symm

/-- Extension commutes with precomposition by a morphism of test objects. -/
theorem extend_map_comp {Y Z : Over S} (hY : P Y.hom) (hZ : P Z.hom) (g : Z ⟶ Y)
    (f : (Over.pullback j).obj Y ⟶ A) :
    M.extend Z hZ ((Over.pullback j).map g ≫ f) = g ≫ M.extend Y hY f :=
  (M.extend_unique (by simp)).symm

/-- The identity is the only endomorphism of a model that is a test object and is compatible
with the marking. -/
theorem eq_id_of_map_comp_genericIso_hom (hM : P M.model.hom) {f : M.model ⟶ M.model}
    (hf : (Over.pullback j).map f ≫ M.genericIso.hom = M.genericIso.hom) : f = 𝟙 M.model :=
  (M.extend_unique (hY := hM) hf).trans (M.extend_genericIso_hom hM)

/-- Extension into a model {lean}`M` of {lean}`A` for the class {lean}`P`, followed by the extension
{lean}`M.model ⟶ N.model` of a morphism $`\varphi : A \longrightarrow B` into a model {lean}`N` of
{lean}`B` for the class {lean}`Q`, is the extension into {lean}`N` of the composite with {lean}`φ`.
For a weak Néron model {lean}`M`, a Néron model {lean}`N` and $`\varphi = 𝟙 A` this says that
extensions into a weak Néron model become extensions into the Néron model under the canonical
morphism between them ({forward}`extend_comp_extend_genericIso_hom`). -/
@[reassoc (attr := simp)]
theorem extend_comp_extend (N : Model Q j B) {Y : Over S} (hY : P Y.hom) (hY' : Q Y.hom)
    (hM : Q M.model.hom) (f : (Over.pullback j).obj Y ⟶ A) (φ : A ⟶ B) :
    M.extend Y hY f ≫ N.extend M.model hM (M.genericIso.hom ≫ φ) = N.extend Y hY' (f ≫ φ) :=
  N.extend_unique (by simp)

/-- Extension into a model {lean}`M` of {lean}`A` for the class {lean}`P`, followed by the canonical
morphism {lean}`M.model ⟶ N.model` into a model {lean}`N` of {lean}`A` for the class {lean}`Q`, is
extension into {lean}`N`. -/
@[reassoc (attr := simp)]
theorem extend_comp_extend_genericIso_hom (N : Model Q j A) {Y : Over S} (hY : P Y.hom)
    (hY' : Q Y.hom) (hM : Q M.model.hom) (f : (Over.pullback j).obj Y ⟶ A) :
    M.extend Y hY f ≫ N.extend M.model hM M.genericIso.hom = N.extend Y hY' f := by
  simpa using M.extend_comp_extend N hY hY' hM f (𝟙 A)

-- Exposed and implicit-reducible so the transported fibre map and extensions have the original
-- total space definitionally in importing modules, including during simplification.
/-- Transport the marking along an isomorphism of generic fibres, preserving the total space
and its mapping property. -/
@[expose, implicit_reducible] def ofIso (e : A ≅ B) : Model P j B where
  model := M.model
  genericIso := M.genericIso ≪≫ e
  smooth := M.smooth
  isSeparated := M.isSeparated
  quasiCompact := M.quasiCompact
  mappingProperty := M.mappingProperty

/-- Transporting the marking preserves the total space. -/
@[simp]
theorem ofIso_model (e : A ≅ B) : (M.ofIso e).model = M.model :=
  (rfl)

/-- The transported marking is the original marking followed by the given isomorphism. -/
@[simp]
theorem ofIso_genericIso (e : A ≅ B) : (M.ofIso e).genericIso = M.genericIso ≪≫ e :=
  (rfl)

/-- The marked fibre map for the transported model is precomposed with the inverse isomorphism. -/
@[simp]
theorem ofIso_genericι (e : A ≅ B) : (M.ofIso e).genericι = e.inv.left ≫ M.genericι := by
  -- The pullback projection depends on the total space. Use the original space for reassociation.
  change (e.inv ≫ M.genericIso.inv).left ≫ pullback.fst M.model.hom j =
    e.inv.left ≫ M.genericIso.inv.left ≫ pullback.fst M.model.hom j
  rw [Over.comp_left, Category.assoc]

/-- Extension into the transported model first composes with the inverse isomorphism. -/
@[simp]
theorem ofIso_extend (e : A ≅ B) {Y : Over S} (hY : P Y.hom)
    (f : (Over.pullback j).obj Y ⟶ B) :
    (M.ofIso e).extend Y hY f = M.extend Y hY (f ≫ e.inv) := by
  symm
  apply (M.ofIso e).extend_unique
  -- Use the original codomain so `map_extend_assoc` matches the base-changed extension.
  change (Over.pullback j).map (M.extend Y hY (f ≫ e.inv)) ≫ M.genericIso.hom ≫ e.hom = f
  simp only [M.map_extend_assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

-- Exposed so that importing modules see `(M.ofLE hPQ).model` as definitionally `M.model`, for
-- instance to compose morphisms into the converted model with morphisms out of `M.model`.
/-- A model for the class {lean}`Q` of test morphisms, regarded as a model for a smaller class
{lean}`P` with the same total space and marking. -/
@[expose] def ofLE (M : Model Q j A) (hPQ : ∀ ⦃X Y : Scheme.{u}⦄ (f : X ⟶ Y), P f → Q f) :
    Model P j A where
  model := M.model
  genericIso := M.genericIso
  smooth := M.smooth
  isSeparated := M.isSeparated
  quasiCompact := M.quasiCompact
  mappingProperty := M.mappingProperty.of_le hPQ

@[simp]
theorem ofLE_model (M : Model Q j A) (hPQ : ∀ ⦃X Y : Scheme.{u}⦄ (f : X ⟶ Y), P f → Q f) :
    (M.ofLE hPQ).model = M.model :=
  (rfl)

@[simp]
theorem ofLE_genericIso (M : Model Q j A) (hPQ : ∀ ⦃X Y : Scheme.{u}⦄ (f : X ⟶ Y), P f → Q f) :
    (M.ofLE hPQ).genericIso = M.genericIso :=
  (rfl)

/-- Weakening the test class preserves the map from the marked fibre to the total space. -/
@[simp]
theorem ofLE_genericι (M : Model Q j A) (hPQ : ∀ ⦃X Y : Scheme.{u}⦄ (f : X ⟶ Y), P f → Q f) :
    (M.ofLE hPQ).genericι = M.genericι :=
  (rfl)

/-- Extension into a model, regarded as a model for a smaller class of test morphisms, is its
original extension. -/
@[simp]
theorem ofLE_extend (M : Model Q j A) (hPQ : ∀ ⦃X Y : Scheme.{u}⦄ (f : X ⟶ Y), P f → Q f)
    {Y : Over S} (hY : P Y.hom) (f : (Over.pullback j).obj Y ⟶ A) :
    (M.ofLE hPQ).extend Y hY f = M.extend Y (hPQ _ hY) f :=
  M.extend_unique ((M.ofLE hPQ).map_extend hY f)

/-- The base {lean}`S`, as the terminal object of {lean}`Over S`, is the model of any terminal
object of {lean}`Over η`, that is, of the trivial group over {lean}`η`. -/
def ofIsTerminal (P : ∀ ⦃X Y : Scheme.{u}⦄, (X ⟶ Y) → Prop) (j : η ⟶ S) {A : Over η}
    (hA : IsTerminal A) : Model P j A where
  model := Over.mk (𝟙 S)
  genericIso := (Over.mkIdTerminal.isTerminalObj (Over.pullback j) _).uniqueUpToIso hA
  smooth := by dsimp; infer_instance
  isSeparated := by dsimp; infer_instance
  quasiCompact := by dsimp; infer_instance
  mappingProperty := .of_isTerminal Over.mkIdTerminal

@[simp]
theorem ofIsTerminal_model (P : ∀ ⦃X Y : Scheme.{u}⦄, (X ⟶ Y) → Prop) (j : η ⟶ S) {A : Over η}
    (hA : IsTerminal A) : (ofIsTerminal P j hA).model = Over.mk (𝟙 S) :=
  (rfl)

end Model

/-- A Néron model, regarded as a weak Néron model with the same total space and marking: étale
test objects are smooth. -/
abbrev WeakNeronModel.ofNeronModel {j : η ⟶ S} {A : Over η} (M : NeronModel j A) :
    WeakNeronModel j A :=
  M.ofLE fun _ _ _ (_ : Etale _) ↦ inferInstance

namespace NeronModel

variable {j : η ⟶ S} {A B C : Over η} (M : NeronModel j A)

/-- The extension of a morphism $`\varphi : A \longrightarrow B` to Néron models of {lean}`A` and
{lean}`B`: the unique {lean}`S`-morphism of models whose marked restriction is {lean}`φ`. -/
def extendHom (N : NeronModel j B) (φ : A ⟶ B) : M.model ⟶ N.model :=
  N.extend M.model M.smooth (M.genericIso.hom ≫ φ)

/-- The extension of {lean}`φ` restricts to {lean}`φ` along the markings. -/
@[reassoc (attr := simp)]
theorem map_extendHom (N : NeronModel j B) (φ : A ⟶ B) :
    (Over.pullback j).map (M.extendHom N φ) ≫ N.genericIso.hom = M.genericIso.hom ≫ φ :=
  N.map_extend _ _

/-- Extension of a morphism commutes with the maps from the marked fibres to the total spaces. -/
@[reassoc (attr := simp)]
theorem genericι_comp_extendHom_left (N : NeronModel j B) (φ : A ⟶ B) :
    M.genericι ≫ (M.extendHom N φ).left = φ.left ≫ N.genericι := by
  simpa only [Over.comp_left, Category.assoc, Model.genericIso_hom_left_genericι,
    Over.pullback_map_left, pullback.lift_fst, Model.genericIso_inv_left_fst_assoc,
    Over.inv_left_hom_left_assoc] using
    congrArg (fun f ↦ M.genericIso.inv.left ≫ f.left ≫ N.genericι) (M.map_extendHom N φ)

/-- A morphism of Néron models is the extension of {lean}`φ` if and only if it restricts to
{lean}`φ` along the markings. -/
theorem eq_extendHom_iff {N : NeronModel j B} {φ : A ⟶ B} {g : M.model ⟶ N.model} :
    g = M.extendHom N φ ↔
      (Over.pullback j).map g ≫ N.genericIso.hom = M.genericIso.hom ≫ φ :=
  N.eq_extend_iff

/-- Extending a generic morphism and then a morphism $`\varphi : A \longrightarrow B` to models is
the extension of the composite. -/
@[reassoc (attr := simp)]
theorem extend_comp_extendHom (N : NeronModel j B) {Y : Over S} (hY : Smooth Y.hom)
    (f : (Over.pullback j).obj Y ⟶ A) (φ : A ⟶ B) :
    M.extend Y hY f ≫ M.extendHom N φ = N.extend Y hY (f ≫ φ) :=
  M.extend_comp_extend N hY hY _ f φ

/-- The extension of the identity of {lean}`A` is the identity of the model. -/
@[simp]
theorem extendHom_id : M.extendHom M (𝟙 A) = 𝟙 M.model := by
  simp [extendHom]

/-- Extension of morphisms to Néron models is compatible with composition. -/
@[reassoc (attr := simp)]
theorem extendHom_comp (N : NeronModel j B) (P : NeronModel j C) (φ : A ⟶ B) (ψ : B ⟶ C) :
    M.extendHom N φ ≫ N.extendHom P ψ = M.extendHom P (φ ≫ ψ) :=
  M.eq_extendHom_iff.2 (by simp)

/-- The isomorphism of Néron models extending an isomorphism $`e : A \cong B`. -/
def extendIso (N : NeronModel j B) (e : A ≅ B) : M.model ≅ N.model where
  hom := M.extendHom N e.hom
  inv := N.extendHom M e.inv

@[simp]
theorem extendIso_hom (N : NeronModel j B) (e : A ≅ B) :
    (M.extendIso N e).hom = M.extendHom N e.hom :=
  (rfl)

@[simp]
theorem extendIso_inv (N : NeronModel j B) (e : A ≅ B) :
    (M.extendIso N e).inv = N.extendHom M e.inv :=
  (rfl)

instance isIso_extendHom (N : NeronModel j B) (φ : A ⟶ B) [IsIso φ] :
    IsIso (M.extendHom N φ) :=
  (M.extendIso N (asIso φ)).isIso_hom

/-- Uniqueness of marked Néron models: two Néron models of the same {lean}`A` are related by exactly
one isomorphism compatible with the markings (Bosch–Lütkebohmert–Raynaud, _Néron Models_,
§1.2, Proposition 2). -/
theorem existsUnique_iso (N : NeronModel j A) :
    ∃! e : M.model ≅ N.model,
      (Over.pullback j).map e.hom ≫ N.genericIso.hom = M.genericIso.hom :=
  ⟨M.extendIso N (Iso.refl A), by simp, fun e he ↦
    Iso.ext (M.eq_extendHom_iff.2 (by simpa using he))⟩

end NeronModel

end TauCeti.AlgebraicGeometry.Neron
