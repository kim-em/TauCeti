/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.CartanMap.Basic
public import TauCeti.CategoryTheory.Functor.MapBijective
public import TauCeti.CategoryTheory.ObjectProperty.Retract
public import TauCeti.CategoryTheory.Preadditive.AdditiveClosure.Basic
public import TauCeti.CategoryTheory.Preadditive.Yoneda
import scripts.DocRoles

set_option doc.verso true

/-!
# Projectivization

Let $`C` be a preadditive category with finite biproducts, $`M` an object of $`C` and
$`\Gamma = \operatorname{End} M`. The *additive closure* $`\operatorname{add}(M)`
({name}`TauCeti.additiveClosure` applied to $`M`, in
{module}`TauCeti.CategoryTheory.Preadditive.AdditiveClosure.Basic`) consists of the direct summands
of finite biproducts $`M^n`. The functor $`\operatorname{Hom}(M, -)` takes values in right
$`\Gamma`-modules, that is in $`\Gamma^{mop}`-modules (Mathlib's
{name}`CategoryTheory.preadditiveCoyonedaObj` applied to $`M`), and *projectivization* says that it
identifies $`\operatorname{add}(M)` with the finitely generated projective right $`\Gamma`-modules:

* $`\operatorname{Hom}(M, -)` is fully faithful on $`\operatorname{add}(M)`
  ({forward}`TauCeti.fullyFaithfulPreadditiveCoyonedaObjAdditiveClosure`): for $`X` in
  $`\operatorname{add}(M)`, every $`\Gamma`-linear map
  $`\operatorname{Hom}(M, X) \to \operatorname{Hom}(M, Y)` is composition with a unique morphism
  $`X \longrightarrow Y` ({forward}`TauCeti.preadditiveCoyonedaObj_map_bijective`). For $`X = M`
  this is the Yoneda argument $`\varphi(f) = \varphi(f \gg 𝟙) = f \gg \varphi(𝟙)`
  ({name}`CategoryTheory.preadditiveCoyonedaObj_map_bijective_self`), and the general case follows
  by passing to finite biproducts and retracts;
* $`\operatorname{Hom}(M, M^n)` is the free module $`\Gamma^{mopn}`
  ({forward}`TauCeti.preadditiveCoyonedaObjBiproductIso`), so $`\operatorname{Hom}(M, X)` is
  finitely generated and projective for $`X` in $`\operatorname{add}(M)`;
* if idempotents split in $`C`, every finitely generated projective right $`\Gamma`-module is
  $`\operatorname{Hom}(M, X)` for some $`X` in $`\operatorname{add}(M)`: it is a direct summand of
  some $`\Gamma^{mopn} = \operatorname{Hom}(M, M^n)`, and the corresponding idempotent of $`M^n`
  splits.

Together these make $`\operatorname{Hom}(M, -)` an equivalence
{forward}`TauCeti.projectivizationFunctor` applied to $`M` between $`\operatorname{add}(M)` and the
finitely generated projective $`\Gamma^{mop}`-modules when idempotents split in $`C`. For the module
category of a ring $`A`, which is abelian and hence idempotent complete, and an $`A`-module $`M`,
this identifies the direct summands of the modules $`M^n` with the finitely generated projective
right modules over $`\operatorname{End}_A(M)`.

Dually, $`\operatorname{Hom}(-, M)` takes values in left $`\Gamma`-modules (Mathlib's
{name}`CategoryTheory.preadditiveYonedaObj` applied to $`M`), and the same three steps, run through
morphisms _into_ $`M` and its finite biproducts, make it an anti-equivalence
{forward}`TauCeti.contravariantProjectivizationFunctor` applied to $`M` between
$`\operatorname{add}(M)` and the finitely generated projective left $`\Gamma`-modules when
idempotents split in $`C`.

## Main definitions

* {forward}`TauCeti.fullyFaithfulPreadditiveCoyonedaObjAdditiveClosure` applied to $`M`:
  $`\operatorname{Hom}(M, -)` is fully faithful on $`\operatorname{add}(M)`.
* {forward}`TauCeti.preadditiveCoyonedaObjBiproductIso` applied to $`M` and $`n`:
  $`\operatorname{Hom}(M, M^n) \cong \Gamma^{mopn}`.
* {forward}`TauCeti.projectivizationFunctor` applied to $`M`: $`\operatorname{Hom}(M, -)` from
  $`\operatorname{add}(M)` to the finitely generated projective $`\Gamma^{mop}`-modules; it is an
  equivalence in an idempotent-complete category.
* {forward}`TauCeti.fullyFaithfulPreadditiveYonedaObjAdditiveClosure` applied to $`M`:
  $`\operatorname{Hom}(-, M)` is fully faithful on the opposite of $`\operatorname{add}(M)`.
* {forward}`TauCeti.preadditiveYonedaObjBiproductIso` applied to $`M` and $`n`:
  $`\operatorname{Hom}(M^n, M) \cong \Gamma^n`.
* {forward}`TauCeti.contravariantProjectivizationFunctor` applied to $`M`:
  $`\operatorname{Hom}(-, M)` from the opposite of $`\operatorname{add}(M)` to the finitely
  generated projective $`\Gamma`-modules; it is an equivalence in an idempotent-complete category.

## Main results

* {forward}`TauCeti.preadditiveCoyonedaObj_map_bijective`: for $`X` in $`\operatorname{add}(M)`,
  composition identifies $`X \longrightarrow Y` with the $`\Gamma^{mop}`-linear maps
  $`\operatorname{Hom}(M, X) \to \operatorname{Hom}(M, Y)`.
* {forward}`TauCeti.finiteProjectiveModules_preadditiveCoyonedaObj_obj`: $`\operatorname{Hom}(M, X)`
  is finitely generated and projective for $`X` in $`\operatorname{add}(M)`.
* {forward}`TauCeti.finiteProjectiveModules_le_essImage`: in an idempotent-complete category, every
  finitely generated projective $`\Gamma^{mop}`-module is $`\operatorname{Hom}(M, X)` for some $`X`
  in $`\operatorname{add}(M)`.
* {forward}`TauCeti.preadditiveYonedaObj_map_bijective`,
  {forward}`TauCeti.finiteProjectiveModules_preadditiveYonedaObj_obj` and
  {forward}`TauCeti.finiteProjectiveModules_le_essImage_preadditiveYonedaObj`: the same three
  statements for $`\operatorname{Hom}(-, M)` and the finitely generated projective
  $`\Gamma`-modules.

## References

* M. Auslander, I. Reiten, S. O. Smalø, _Representation Theory of Artin Algebras_, Cambridge
  University Press (1995), Proposition II.2.1.
-/

public section

namespace TauCeti

open CategoryTheory CategoryTheory.Limits Opposite

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]

variable {M : C}

/-! ### $`\operatorname{Hom}(M, -)` is fully faithful on the additive closure -/

/-- For {lean}`X` in the additive closure of {lean}`M`, composition identifies the morphisms
$`X \longrightarrow Y` with the $`\Gamma^{mop}`-linear maps
$`\operatorname{Hom}(M, X) \to \operatorname{Hom}(M, Y)`, where $`\Gamma = \operatorname{End} M`. -/
theorem preadditiveCoyonedaObj_map_bijective {X : C} (hX : additiveClosure M X) (Y : C) :
    Function.Bijective ((preadditiveCoyonedaObj M).map : (X ⟶ Y) → _) := by
  obtain ⟨n, ⟨e⟩⟩ := additiveClosure_iff.mp hX
  exact (preadditiveCoyonedaObj M).map_bijective_of_retract e
    ((preadditiveCoyonedaObj M).map_bijective_biproduct _ fun _ ↦
      preadditiveCoyonedaObj_map_bijective_self M Y)

instance : ((additiveClosure M).ι ⋙ preadditiveCoyonedaObj M).Full where
  map_surjective {X Y} φ :=
    have ⟨g, hg⟩ := (preadditiveCoyonedaObj_map_bijective X.property Y.obj).2 φ
    ⟨ObjectProperty.homMk g, hg⟩

instance : ((additiveClosure M).ι ⋙ preadditiveCoyonedaObj M).Faithful where
  map_injective {X Y} _ _ h :=
    ObjectProperty.hom_ext _ ((preadditiveCoyonedaObj_map_bijective X.property Y.obj).1 h)

variable (M) in
/-- $`\operatorname{Hom}(M, -)` is fully faithful on the additive closure of {lean}`M`. -/
noncomputable def fullyFaithfulPreadditiveCoyonedaObjAdditiveClosure :
    ((additiveClosure M).ι ⋙ preadditiveCoyonedaObj M).FullyFaithful :=
  .ofFullyFaithful _

/-! ### The image consists of the finitely generated projective modules -/

variable (M) in
/-- $`\operatorname{Hom}(M, M^n)` is the free $`\Gamma^{mop}`-module of rank {lean}`n`, where
$`\Gamma = \operatorname{End} M`. -/
noncomputable def preadditiveCoyonedaObjBiproductIso (n : ℕ) :
    (preadditiveCoyonedaObj M).obj (⨁ fun _ : Fin n ↦ M) ≅
      ModuleCat.of (End M)ᵐᵒᵖ (Fin n → (End M)ᵐᵒᵖ) :=
  (preadditiveCoyonedaObj M).mapBiproduct _ ≪≫ ModuleCat.biproductIsoPi _ ≪≫
    (LinearEquiv.piCongrRight fun _ ↦ Preadditive.homSelfLinearEquivEndMulOpposite M).toModuleIso

/-- {name}`TauCeti.preadditiveCoyonedaObjBiproductIso` sends $`f : M \longrightarrow M^n` to its
components {lean}`f ≫ biproduct.π _ j`, viewed in $`\Gamma^{mop}`. -/
@[simp]
theorem preadditiveCoyonedaObjBiproductIso_hom_apply {n : ℕ} (f : M ⟶ ⨁ fun _ : Fin n ↦ M)
    (j : Fin n) :
    (preadditiveCoyonedaObjBiproductIso M n).hom.hom f j =
      MulOpposite.op (End.of (f ≫ biproduct.π _ j)) := by
  let g := ((preadditiveCoyonedaObj M).mapBiproduct fun _ : Fin n ↦ M).hom.hom f
  have h := congr(($(ModuleCat.biproductIsoPi_inv_comp_π _ j)).hom
    ((ModuleCat.biproductIsoPi ((preadditiveCoyonedaObj M).obj ∘ fun _ : Fin n ↦ M)).hom.hom g))
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom, LinearMap.proj_apply,
    Iso.hom_inv_id_apply] at h
  -- Unfold the composite: `LinearEquiv.piCongrRight` acts componentwise.
  change Preadditive.homSelfLinearEquivEndMulOpposite M
    ((ModuleCat.biproductIsoPi _).hom.hom g j) = _
  rw [← h]
  -- By definition, `Hom(M, π_j)` is postcomposition with `π_j`, and
  -- `Preadditive.homSelfLinearEquivEndMulOpposite M` is `g ↦ op (End.of g)`.
  exact congr(Preadditive.homSelfLinearEquivEndMulOpposite M (ModuleCat.Hom.hom
    $(biproduct.lift_π (fun j ↦ (preadditiveCoyonedaObj M).map (biproduct.π _ j)) j) f))

/-- The inverse of {name}`TauCeti.preadditiveCoyonedaObjBiproductIso` sends a vector {lean}`v` of
elements of $`\Gamma^{mop}` to the morphism $`M \longrightarrow M^n` with components
{lean}`fun j => (v j).unop`.
-/
@[simp]
theorem preadditiveCoyonedaObjBiproductIso_inv_apply {n : ℕ} (v : Fin n → (End M)ᵐᵒᵖ) :
    (preadditiveCoyonedaObjBiproductIso M n).inv.hom v =
      biproduct.lift fun j ↦ (v j).unop.asHom := by
  have hv : v = (preadditiveCoyonedaObjBiproductIso M n).hom.hom
      (biproduct.lift fun j ↦ (v j).unop.asHom) := by
    ext j
    rw [preadditiveCoyonedaObjBiproductIso_hom_apply, biproduct.lift_π]
    exact (MulOpposite.op_unop _).symm
  conv_lhs => rw [hv]
  exact ModuleCat.inv_hom_apply _ _

/-- For {lean}`X` in the additive closure of {lean}`M`, $`\operatorname{Hom}(M, X)` is a finitely
generated projective $`\Gamma^{mop}`-module, where $`\Gamma = \operatorname{End} M`. -/
theorem finiteProjectiveModules_preadditiveCoyonedaObj_obj {X : C} (hX : additiveClosure M X) :
    finiteProjectiveModules (End M)ᵐᵒᵖ ((preadditiveCoyonedaObj M).obj X) := by
  obtain ⟨n, ⟨e⟩⟩ := additiveClosure_iff.mp hX
  refine (finiteProjectiveModules _).prop_of_retract (e.map _) ?_
  exact (finiteProjectiveModules _).prop_of_iso (preadditiveCoyonedaObjBiproductIso M n).symm
    (finiteProjectiveModules_iff.mpr ⟨inferInstance, inferInstance⟩)

/-- In an idempotent-complete category, every finitely generated projective $`\Gamma^{mop}`-module
is isomorphic to $`\operatorname{Hom}(M, X)` for some $`X` in the additive closure of {lean}`M`,
where $`\Gamma = \operatorname{End} M`. -/
theorem finiteProjectiveModules_le_essImage [IsIdempotentComplete C] :
    finiteProjectiveModules (End M)ᵐᵒᵖ ≤
      ((additiveClosure M).ι ⋙ preadditiveCoyonedaObj M).essImage := by
  intro P hP
  obtain ⟨_, _⟩ := finiteProjectiveModules_iff.mp hP
  obtain ⟨n, f, s, -, -, hs⟩ := Module.Finite.exists_comp_eq_id_of_projective (End M)ᵐᵒᵖ P
  let r : Retract P (ModuleCat.of (End M)ᵐᵒᵖ (Fin n → (End M)ᵐᵒᵖ)) :=
    { i := ModuleCat.ofHom s
      r := ModuleCat.ofHom f
      retract := by ext x; exact congr($hs x) }
  exact ObjectProperty.prop_of_retract _
    (r.trans (preadditiveCoyonedaObjBiproductIso M n).symm.retract)
    ⟨⟨_, additiveClosure_biproduct n⟩, ⟨Iso.refl _⟩⟩

/-! ### Projectivization -/

variable (M) in
/-- $`\operatorname{Hom}(M, -)` on the additive closure of {lean}`M`, as a functor to the finitely
generated projective $`\Gamma^{mop}`-modules, where $`\Gamma = \operatorname{End} M`. -/
@[expose] noncomputable def projectivizationFunctor :
    (additiveClosure M).FullSubcategory ⥤ (finiteProjectiveModules (End M)ᵐᵒᵖ).FullSubcategory :=
  (finiteProjectiveModules (End M)ᵐᵒᵖ).lift ((additiveClosure M).ι ⋙ preadditiveCoyonedaObj M)
    fun X ↦ finiteProjectiveModules_preadditiveCoyonedaObj_obj X.property

@[simp]
theorem projectivizationFunctor_obj_obj (X : (additiveClosure M).FullSubcategory) :
    ((projectivizationFunctor M).obj X).obj = (preadditiveCoyonedaObj M).obj X.obj :=
  (rfl)

@[simp]
theorem projectivizationFunctor_map_hom {X Y : (additiveClosure M).FullSubcategory} (f : X ⟶ Y) :
    ((projectivizationFunctor M).map f).hom = (preadditiveCoyonedaObj M).map f.hom :=
  (rfl)

/-- {lean}`TauCeti.projectivizationFunctor M` followed by the inclusion of the finitely generated
projective modules is $`\operatorname{Hom}(M, -)` on the additive closure. -/
noncomputable def projectivizationFunctorCompιIso :
    projectivizationFunctor M ⋙ (finiteProjectiveModules (End M)ᵐᵒᵖ).ι ≅
      (additiveClosure M).ι ⋙ preadditiveCoyonedaObj M :=
  ObjectProperty.liftCompιIso _ _ _

@[simp]
theorem projectivizationFunctorCompιIso_hom_app (X : (additiveClosure M).FullSubcategory) :
    (projectivizationFunctorCompιIso (M := M)).hom.app X = 𝟙 _ :=
  (rfl)

@[simp]
theorem projectivizationFunctorCompιIso_inv_app (X : (additiveClosure M).FullSubcategory) :
    (projectivizationFunctorCompιIso (M := M)).inv.app X = 𝟙 _ :=
  (rfl)

instance : (projectivizationFunctor M).Full :=
  inferInstanceAs (ObjectProperty.lift _ _ _).Full

instance : (projectivizationFunctor M).Faithful :=
  inferInstanceAs (ObjectProperty.lift _ _ _).Faithful

/-- *Projectivization.* In an idempotent-complete preadditive category with finite biproducts,
$`\operatorname{Hom}(M, -)` is an equivalence between the additive closure $`\operatorname{add}(M)`
and the finitely generated projective $`\Gamma^{mop}`-modules, that is the finitely generated
projective right $`\Gamma`-modules, where $`\Gamma = \operatorname{End} M`. -/
instance [IsIdempotentComplete C] : (projectivizationFunctor M).IsEquivalence :=
  have : (projectivizationFunctor M).EssSurj :=
    (ObjectProperty.essSurj_lift_iff _ _ _).mpr finiteProjectiveModules_le_essImage
  { }

/-! ### The contravariant projectivization -/

/-- For {lean}`X` in the additive closure of {lean}`M`, composition identifies the morphisms
$`Y \longrightarrow X`, the morphisms {lean}`op X ⟶ op Y` of $`C^{\mathrm{op}}`, with the
$`\Gamma`-linear maps $`\operatorname{Hom}(X, M) \to \operatorname{Hom}(Y, M)`, where
$`\Gamma = \operatorname{End} M`. -/
theorem preadditiveYonedaObj_map_bijective {X : C} (hX : additiveClosure M X) (Y : C) :
    Function.Bijective ((preadditiveYonedaObj M).map : (op X ⟶ op Y) → _) := by
  obtain ⟨n, ⟨e⟩⟩ := additiveClosure_iff.mp hX
  exact (preadditiveYonedaObj M).map_bijective_of_retract e.op
    ((preadditiveYonedaObj M).map_bijective_op_biproduct _ fun _ ↦
      preadditiveYonedaObj_map_bijective_self M Y)

instance : ((additiveClosure M).ι.op ⋙ preadditiveYonedaObj M).Full where
  map_surjective {X Y} φ :=
    have ⟨g, hg⟩ := (preadditiveYonedaObj_map_bijective X.unop.property Y.unop.obj).2 φ
    ⟨(ObjectProperty.homMk g.unop).op, hg⟩

instance : ((additiveClosure M).ι.op ⋙ preadditiveYonedaObj M).Faithful where
  map_injective {X Y} _ _ h :=
    Quiver.Hom.unop_inj (ObjectProperty.hom_ext _ (Quiver.Hom.op_inj
      ((preadditiveYonedaObj_map_bijective X.unop.property Y.unop.obj).1 h)))

variable (M) in
/-- $`\operatorname{Hom}(-, M)` is fully faithful on the opposite of the additive closure of
{lean}`M`. -/
noncomputable def fullyFaithfulPreadditiveYonedaObjAdditiveClosure :
    ((additiveClosure M).ι.op ⋙ preadditiveYonedaObj M).FullyFaithful :=
  .ofFullyFaithful _

variable (M) in
/-- $`\operatorname{Hom}(M^n, M)` is the free $`\Gamma`-module of rank {lean}`n`, where
$`\Gamma = \operatorname{End} M`: a morphism $`M^n \longrightarrow M` is determined by its
components on the summands. -/
noncomputable def preadditiveYonedaObjBiproductIso (n : ℕ) :
    (preadditiveYonedaObj M).obj (op (⨁ fun _ : Fin n ↦ M)) ≅
      ModuleCat.of (End M) (Fin n → End M) :=
  LinearEquiv.toModuleIso
    { toFun f j := .of (biproduct.ι (fun _ : Fin n ↦ M) j ≫ f)
      invFun v := biproduct.desc fun j ↦ (v j).asHom
      map_add' f g := by
        ext j
        simp
      map_smul' r f := by
        ext j
        simp [End.smul_right]
      left_inv f := biproduct.hom_ext' _ _ fun j ↦ biproduct.ι_desc _ j
      right_inv v := by
        ext j
        simp }

/-- {name}`TauCeti.preadditiveYonedaObjBiproductIso` sends $`f : M^n \longrightarrow M` to its
components {lean}`biproduct.ι _ j ≫ f`, viewed in $`\Gamma`. -/
@[simp]
theorem preadditiveYonedaObjBiproductIso_hom_apply {n : ℕ} (f : (⨁ fun _ : Fin n ↦ M) ⟶ M)
    (j : Fin n) :
    (preadditiveYonedaObjBiproductIso M n).hom.hom f j = End.of (biproduct.ι _ j ≫ f) :=
  (rfl)

/-- The inverse of {name}`TauCeti.preadditiveYonedaObjBiproductIso` sends a vector {lean}`v` of
elements of $`\Gamma` to the morphism $`M^n \longrightarrow M` with components
{lean}`fun j => (v j).asHom`. -/
@[simp]
theorem preadditiveYonedaObjBiproductIso_inv_apply {n : ℕ} (v : Fin n → End M) :
    (preadditiveYonedaObjBiproductIso M n).inv.hom v = biproduct.desc fun j ↦ (v j).asHom :=
  (rfl)

/-- For {lean}`X` in the additive closure of {lean}`M`, $`\operatorname{Hom}(X, M)` is a finitely
generated projective $`\Gamma`-module, where $`\Gamma = \operatorname{End} M`. -/
theorem finiteProjectiveModules_preadditiveYonedaObj_obj {X : C} (hX : additiveClosure M X) :
    finiteProjectiveModules (End M) ((preadditiveYonedaObj M).obj (op X)) := by
  obtain ⟨n, ⟨e⟩⟩ := additiveClosure_iff.mp hX
  refine (finiteProjectiveModules _).prop_of_retract (e.op.map _) ?_
  exact (finiteProjectiveModules _).prop_of_iso (preadditiveYonedaObjBiproductIso M n).symm
    (finiteProjectiveModules_iff.mpr ⟨inferInstance, inferInstance⟩)

/-- In an idempotent-complete category, every finitely generated projective $`\Gamma`-module is
isomorphic to $`\operatorname{Hom}(X, M)` for some $`X` in the additive closure of {lean}`M`, where
$`\Gamma = \operatorname{End} M`. -/
theorem finiteProjectiveModules_le_essImage_preadditiveYonedaObj [IsIdempotentComplete C] :
    finiteProjectiveModules (End M) ≤
      ((additiveClosure M).ι.op ⋙ preadditiveYonedaObj M).essImage := by
  intro P hP
  obtain ⟨_, _⟩ := finiteProjectiveModules_iff.mp hP
  obtain ⟨n, f, s, -, -, hs⟩ := Module.Finite.exists_comp_eq_id_of_projective (End M) P
  let r : Retract P (ModuleCat.of (End M) (Fin n → End M)) :=
    { i := ModuleCat.ofHom s
      r := ModuleCat.ofHom f
      retract := by ext x; exact congr($hs x) }
  exact ObjectProperty.prop_of_retract _
    (r.trans (preadditiveYonedaObjBiproductIso M n).symm.retract)
    ⟨op ⟨_, additiveClosure_biproduct n⟩, ⟨Iso.refl _⟩⟩

variable (M) in
/-- $`\operatorname{Hom}(-, M)` on the opposite of the additive closure of {lean}`M`, as a functor
to the finitely generated projective $`\Gamma`-modules, where $`\Gamma = \operatorname{End} M`. -/
@[expose] noncomputable def contravariantProjectivizationFunctor :
    (additiveClosure M).FullSubcategoryᵒᵖ ⥤ (finiteProjectiveModules (End M)).FullSubcategory :=
  (finiteProjectiveModules (End M)).lift ((additiveClosure M).ι.op ⋙ preadditiveYonedaObj M)
    fun X ↦ finiteProjectiveModules_preadditiveYonedaObj_obj X.unop.property

@[simp]
theorem contravariantProjectivizationFunctor_obj_obj (X : (additiveClosure M).FullSubcategoryᵒᵖ) :
    ((contravariantProjectivizationFunctor M).obj X).obj =
      (preadditiveYonedaObj M).obj (op X.unop.obj) :=
  (rfl)

@[simp]
theorem contravariantProjectivizationFunctor_map_hom
    {X Y : (additiveClosure M).FullSubcategoryᵒᵖ} (f : X ⟶ Y) :
    ((contravariantProjectivizationFunctor M).map f).hom =
      (preadditiveYonedaObj M).map f.unop.hom.op :=
  (rfl)

/-- {lean}`TauCeti.contravariantProjectivizationFunctor M` followed by the inclusion of the finitely
generated projective modules is $`\operatorname{Hom}(-, M)` on the opposite of the additive closure.
-/
noncomputable def contravariantProjectivizationFunctorCompιIso :
    contravariantProjectivizationFunctor M ⋙ (finiteProjectiveModules (End M)).ι ≅
      (additiveClosure M).ι.op ⋙ preadditiveYonedaObj M :=
  ObjectProperty.liftCompιIso _ _ _

@[simp]
theorem contravariantProjectivizationFunctorCompιIso_hom_app
    (X : (additiveClosure M).FullSubcategoryᵒᵖ) :
    (contravariantProjectivizationFunctorCompιIso (M := M)).hom.app X = 𝟙 _ :=
  (rfl)

@[simp]
theorem contravariantProjectivizationFunctorCompιIso_inv_app
    (X : (additiveClosure M).FullSubcategoryᵒᵖ) :
    (contravariantProjectivizationFunctorCompιIso (M := M)).inv.app X = 𝟙 _ :=
  (rfl)

instance : (contravariantProjectivizationFunctor M).Full :=
  inferInstanceAs (ObjectProperty.lift _ _ _).Full

instance : (contravariantProjectivizationFunctor M).Faithful :=
  inferInstanceAs (ObjectProperty.lift _ _ _).Faithful

/-- *Contravariant projectivization.* In an idempotent-complete preadditive category with finite
biproducts, $`\operatorname{Hom}(-, M)` is an anti-equivalence between the additive closure
$`\operatorname{add}(M)` and the finitely generated projective left $`\Gamma`-modules, where
$`\Gamma = \operatorname{End} M`. -/
instance [IsIdempotentComplete C] : (contravariantProjectivizationFunctor M).IsEquivalence :=
  have : (contravariantProjectivizationFunctor M).EssSurj :=
    (ObjectProperty.essSurj_lift_iff _ _ _).mpr
      finiteProjectiveModules_le_essImage_preadditiveYonedaObj
  { }

end TauCeti
