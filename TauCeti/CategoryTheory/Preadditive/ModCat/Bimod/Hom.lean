/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Preadditive.ModCat.Bimod.Tensor
public import TauCeti.CategoryTheory.Functor.LocallySmall
public import TauCeti.CategoryTheory.Preadditive.ShrinkYoneda

set_option doc.verso true

/-!
# Hom functors of bimodules over preadditive categories

For a $`(D, C)`-bimodule $`M`, maps into or out of the slices of $`M` define three functors:

* {forward}`TauCeti.ModCat.Bimod.homLeft`
  $`M : (\operatorname{ModCat} D)^{\mathrm{op}} \to \operatorname{ModCat} C^{\mathrm{op}}`, sending
  a left $`D`-module $`P` to the right $`C`-module $`c \mapsto \operatorname{Hom}(P, M(-, c))`;
* {forward}`TauCeti.ModCat.Bimod.homRight`
  $`M : (\operatorname{ModCat} C^{\mathrm{op}})^{\mathrm{op}} \to \operatorname{ModCat} D`, sending
  a right $`C`-module $`G` to the left $`D`-module $`d \mapsto \operatorname{Hom}(G, M(d, -))`;
* {forward}`TauCeti.ModCat.Bimod.homCovLeft`
  $`M : \operatorname{ModCat} D \to \operatorname{ModCat} C`, sending a left $`D`-module $`Q` to the
  left $`C`-module $`c \mapsto \operatorname{Hom}(M(-, c), Q)`.

The Hom groups between modules over an essentially small category are small, so these values are
taken in the module universe through {name}`TauCeti.shrinkPreadditiveCoyoneda`. The main result is
the tensor–Hom adjunction {forward}`TauCeti.ModCat.Bimod.tensorLeftHomAdjunction`
$`: \operatorname{tensorLeft} M \dashv \operatorname{homCovLeft} M`: a map
$`\psi : M \otimes_C F \longrightarrow Q` of left $`D`-modules corresponds to the map
$`F \longrightarrow \operatorname{Hom}(M, Q)` sending $`y \in F(c)` to
$`m \mapsto \psi (m \otimes y)`.

## References

* B. Mitchell, _Rings with several objects_, Adv. Math. 8 (1972), 1–161, §6, isomorphism (2), p. 26:
  for a small additive category $`V` and a cocomplete additive category $`\mathcal{A}`, maps
  $`F \otimes_V G \longrightarrow A` correspond to maps from $`G` to the functor
  $`p \mapsto \mathcal{A}(F(p), A)`. Here $`V = C`, $`\mathcal{A}` is the category of left
  $`D`-modules and $`F` is $`c \mapsto M(-, c)`.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Functor Opposite

namespace TauCeti.ModCat.Bimod

universe w u₁ u₂ v₁ v₂

variable {D : Type u₁} [Category.{v₁} D] [Preadditive D]
  {C : Type u₂} [Category.{v₂} C] [Preadditive C]

section HomLeft

variable [EssentiallySmall.{w} D]

/-- Maps from a left {lean}`D`-module $`P` into the left slices of a $`(D, C)`-bimodule {lean}`M`
form the right {lean}`C`-module $`c \mapsto \operatorname{Hom}(P, M(-, c))`, contravariant in $`P`.
-/
def homLeft (M : Bimod.{w} D C) : (ModCat.{w} D)ᵒᵖ ⥤ ModCat.{w} Cᵒᵖ :=
  ObjectProperty.lift _ (shrinkPreadditiveCoyoneda.{w} ⋙ (whiskeringLeft _ _ _).obj (leftSlices M))
    (fun P ↦ (additiveFunctor_iff _).2
      (inferInstanceAs (leftSlices M ⋙ shrinkPreadditiveCoyoneda.{w}.obj P).Additive))

/-- The value of {lean}`homLeft M` at {lean}`P` and {lean}`c` is the group of maps from {lean}`P` to
the left slice of {lean}`M` at {lean}`c`. -/
def homLeftObjObjEquiv (M : Bimod.{w} D C) (P : (ModCat.{w} D)ᵒᵖ) (c : Cᵒᵖᵒᵖ) :
    ((homLeft M).obj P).obj.obj c ≃+ (P.unop ⟶ M.sliceLeft c.unop.unop) :=
  shrinkPreadditiveCoyonedaObjObjEquiv

/-- A morphism of {lean}`C` acts on {lean}`homLeft M` by postcomposition with the induced map of
slices. -/
@[simp]
theorem homLeftObjObjEquiv_obj_map (M : Bimod.{w} D C) (P : (ModCat.{w} D)ᵒᵖ) {c c' : Cᵒᵖᵒᵖ}
    (g : c ⟶ c') (x : ((homLeft M).obj P).obj.obj c) :
    homLeftObjObjEquiv M P c' (((homLeft M).obj P).obj.map g x) =
      homLeftObjObjEquiv M P c x ≫ (leftSlices M).map g :=
  shrinkPreadditiveCoyonedaObjObjEquiv_obj_map _ _ _

/-- A morphism of left {lean}`D`-modules acts on {lean}`homLeft M` by precomposition. -/
@[simp]
theorem homLeftObjObjEquiv_map_app (M : Bimod.{w} D C) {P P' : (ModCat.{w} D)ᵒᵖ}
    (f : P ⟶ P') (c : Cᵒᵖᵒᵖ) (x : ((homLeft M).obj P).obj.obj c) :
    homLeftObjObjEquiv M P' c (((homLeft M).map f).hom.app c x) =
      f.unop ≫ homLeftObjObjEquiv M P c x :=
  shrinkPreadditiveCoyonedaObjObjEquiv_map_app _ _ _

instance (M : Bimod.{w} D C) : (homLeft M).Additive := by
  unfold homLeft
  infer_instance

end HomLeft

section HomRight

variable [EssentiallySmall.{w} C]

/-- Maps from a right {lean}`C`-module $`G` into the right slices of a $`(D, C)`-bimodule {lean}`M`
form the left {lean}`D`-module $`d \mapsto \operatorname{Hom}(G, M(d, -))`, contravariant in $`G`.
-/
def homRight (M : Bimod.{w} D C) : (ModCat.{w} Cᵒᵖ)ᵒᵖ ⥤ ModCat.{w} D :=
  ObjectProperty.lift _ (shrinkPreadditiveCoyoneda.{w} ⋙ (whiskeringLeft _ _ _).obj (rightSlices M))
    (fun G ↦ (additiveFunctor_iff _).2
      (inferInstanceAs (rightSlices M ⋙ shrinkPreadditiveCoyoneda.{w}.obj G).Additive))

/-- The value of {lean}`homRight M` at {lean}`G` and {lean}`d` is the group of maps from {lean}`G`
to the right slice of {lean}`M` at {lean}`d`. -/
def homRightObjObjEquiv (M : Bimod.{w} D C) (G : (ModCat.{w} Cᵒᵖ)ᵒᵖ) (d : Dᵒᵖ) :
    ((homRight M).obj G).obj.obj d ≃+ (G.unop ⟶ M.sliceRight d.unop) :=
  shrinkPreadditiveCoyonedaObjObjEquiv

/-- A morphism of {lean}`D` acts on {lean}`homRight M` by postcomposition with the induced map of
slices. -/
@[simp]
theorem homRightObjObjEquiv_obj_map (M : Bimod.{w} D C) (G : (ModCat.{w} Cᵒᵖ)ᵒᵖ) {d d' : Dᵒᵖ}
    (f : d ⟶ d') (x : ((homRight M).obj G).obj.obj d) :
    homRightObjObjEquiv M G d' (((homRight M).obj G).obj.map f x) =
      homRightObjObjEquiv M G d x ≫ (rightSlices M).map f :=
  shrinkPreadditiveCoyonedaObjObjEquiv_obj_map _ _ _

/-- A morphism of right {lean}`C`-modules acts on {lean}`homRight M` by precomposition. -/
@[simp]
theorem homRightObjObjEquiv_map_app (M : Bimod.{w} D C) {G G' : (ModCat.{w} Cᵒᵖ)ᵒᵖ}
    (f : G ⟶ G') (d : Dᵒᵖ) (x : ((homRight M).obj G).obj.obj d) :
    homRightObjObjEquiv M G' d (((homRight M).map f).hom.app d x) =
      f.unop ≫ homRightObjObjEquiv M G d x :=
  shrinkPreadditiveCoyonedaObjObjEquiv_map_app _ _ _

instance (M : Bimod.{w} D C) : (homRight M).Additive := by
  unfold homRight
  infer_instance

end HomRight

section HomCovLeft

variable [EssentiallySmall.{w} D]

/-- Maps from the left slices of a $`(D, C)`-bimodule {lean}`M` to a left {lean}`D`-module $`Q` form
the left {lean}`C`-module $`c \mapsto \operatorname{Hom}(M(-, c), Q)`, covariant in $`Q`. -/
def homCovLeft (M : Bimod.{w} D C) : ModCat.{w} D ⥤ ModCat.{w} C :=
  ObjectProperty.lift _
    (shrinkPreadditiveCoyoneda.{w}.flip ⋙ (whiskeringLeft _ _ _).obj (leftSlices M).rightOp)
    (fun Q ↦ (additiveFunctor_iff _).2
      (inferInstanceAs
        ((leftSlices M).rightOp ⋙ shrinkPreadditiveCoyoneda.{w}.flip.obj Q).Additive))

/-- The value of {lean}`homCovLeft M` at {lean}`Q` and {lean}`c` is the group of maps from the left
slice of {lean}`M` at {lean}`c` to {lean}`Q`. -/
def homCovLeftObjObjEquiv (M : Bimod.{w} D C) (Q : ModCat.{w} D) (c : Cᵒᵖ) :
    ((homCovLeft M).obj Q).obj.obj c ≃+ (M.sliceLeft c.unop ⟶ Q) :=
  shrinkPreadditiveCoyonedaObjObjEquiv

/-- A morphism of {lean}`C` acts on {lean}`homCovLeft M` by precomposition with the induced map of
slices. -/
@[simp]
theorem homCovLeftObjObjEquiv_obj_map (M : Bimod.{w} D C) (Q : ModCat.{w} D) {c c' : Cᵒᵖ}
    (g : c ⟶ c') (x : ((homCovLeft M).obj Q).obj.obj c) :
    homCovLeftObjObjEquiv M Q c' (((homCovLeft M).obj Q).obj.map g x) =
      (leftSlices M).map g.op ≫ homCovLeftObjObjEquiv M Q c x :=
  shrinkPreadditiveCoyonedaObjObjEquiv_map_app _ _ _

/-- A morphism of left {lean}`D`-modules acts on {lean}`homCovLeft M` by postcomposition. -/
@[simp]
theorem homCovLeftObjObjEquiv_map_app (M : Bimod.{w} D C) {Q Q' : ModCat.{w} D}
    (f : Q ⟶ Q') (c : Cᵒᵖ) (x : ((homCovLeft M).obj Q).obj.obj c) :
    homCovLeftObjObjEquiv M Q' c (((homCovLeft M).map f).hom.app c x) =
      homCovLeftObjObjEquiv M Q c x ≫ f :=
  shrinkPreadditiveCoyonedaObjObjEquiv_obj_map _ _ _

instance (M : Bimod.{w} D C) : (homCovLeft M).Additive := by
  unfold homCovLeft
  infer_instance

end HomCovLeft

section Adjunction

variable [EssentiallySmall.{w} C] {M : Bimod.{w} D C} {F : ModCat.{w} C} {Q : ModCat.{w} D}

/-- The map $`M(-, c) \longrightarrow Q` sending $`m` to $`\psi (m \otimes y)`, for $`y \in F(c)`.
-/
private def curryHom (ψ : (tensorLeft M).obj F ⟶ Q) (c : C) (y : F.obj.obj (op c)) :
    M.sliceLeft c ⟶ Q :=
  ObjectProperty.homMk
    { app d := AddCommGrpCat.ofHom ((ψ.hom.app d).hom.comp
        ((ModCat.tmulLinear (G := M.sliceRight d.unop) (F := F) c).flip y).toAddMonoidHom)
      naturality d d' f := by
        ext m
        exact (congrArg (ψ.hom.app d') (tensorLeft_obj_obj_map_tmul M F f c m y)).symm.trans
          (ConcreteCategory.congr_hom (ψ.hom.naturality f) _) }

private theorem curryHom_hom_app_apply (ψ : (tensorLeft M).obj F ⟶ Q) (c : C)
    (y : F.obj.obj (op c)) (d : Dᵒᵖ) (m : M.eval d.unop c) :
    (curryHom ψ c y).hom.app d m = ψ.hom.app d (ModCat.tmul (G := M.sliceRight d.unop) c m y) :=
  rfl

private theorem curryHom_comp (ψ : (tensorLeft M).obj F ⟶ Q) {Q' : ModCat.{w} D} (g : Q ⟶ Q')
    (c : C) (y : F.obj.obj (op c)) :
    curryHom (ψ ≫ g) c y = curryHom ψ c y ≫ g := by
  ext d m
  exact curryHom_hom_app_apply (ψ ≫ g) c y d m

/-- {name}`curryHom` as an additive map in the element of {lean}`F`. -/
private def curryAddHom (ψ : (tensorLeft M).obj F ⟶ Q) (c : C) :
    F.obj.obj (op c) →+ (M.sliceLeft c ⟶ Q) :=
  AddMonoidHom.mk' (curryHom ψ c) fun y y' ↦ by
    ext d m
    -- Sums of maps of modules are evaluated componentwise, and `curryHom` evaluates `ψ` on
    -- pure tensors; Mathlib has no lemma for sums of maps in a full subcategory.
    change ψ.hom.app d (ModCat.tmul (G := M.sliceRight d.unop) c m (y + y')) =
      ψ.hom.app d (ModCat.tmul c m y) + ψ.hom.app d (ModCat.tmul c m y')
    exact (congrArg (ψ.hom.app d) (ModCat.tmul_add c m y y')).trans (map_add _ _ _)

/-- Evaluation of a map of left {lean}`D`-modules at an element of a left slice. -/
private def evalAddHom (d : Dᵒᵖ) {c : C} (m : M.eval d.unop c) :
    (M.sliceLeft c ⟶ Q) →+ Q.obj.obj d :=
  AddMonoidHom.mk' (fun α ↦ α.hom.app d m) fun _ _ ↦ rfl

variable [EssentiallySmall.{w} D]

/-- The map $`F \longrightarrow \operatorname{Hom}(M, Q)` corresponding to
$`\psi : M \otimes_C F \longrightarrow Q`. -/
private def curry (ψ : (tensorLeft M).obj F ⟶ Q) : F ⟶ (homCovLeft M).obj Q :=
  ObjectProperty.homMk
    { app c := AddCommGrpCat.ofHom
        ((homCovLeftObjObjEquiv M Q c).symm.toAddMonoidHom.comp (curryAddHom ψ c.unop))
      naturality c c' g := by
        ext y
        apply (homCovLeftObjObjEquiv M Q c').injective
        -- Unfold the components being defined, which are `curryHom` read through the equivalence.
        change homCovLeftObjObjEquiv M Q c' ((homCovLeftObjObjEquiv M Q c').symm
            (curryHom ψ c'.unop (F.obj.map g y))) =
          homCovLeftObjObjEquiv M Q c' (((homCovLeft M).obj Q).obj.map g
            ((homCovLeftObjObjEquiv M Q c).symm (curryHom ψ c.unop y)))
        rw [homCovLeftObjObjEquiv_obj_map, AddEquiv.apply_symm_apply,
          AddEquiv.apply_symm_apply]
        ext d m
        refine (curryHom_hom_app_apply ψ _ _ d m).trans ((congrArg (ψ.hom.app d) ?_).trans
          (curryHom_hom_app_apply ψ c.unop y d (((leftSlices M).map g.op).hom.app d m)).symm)
        rw [leftSlices_map_hom_app_eq_sliceRight_obj_map]
        exact (ModCat.tmul_balance (G := M.sliceRight d.unop) g.unop m y).symm }

private theorem homCovLeftObjObjEquiv_curry_app (ψ : (tensorLeft M).obj F ⟶ Q) (c : Cᵒᵖ)
    (y : F.obj.obj c) :
    homCovLeftObjObjEquiv M Q c ((curry ψ).hom.app c y) = curryHom ψ c.unop y :=
  AddEquiv.apply_symm_apply _ _

omit [EssentiallySmall.{w} C] in
/-- The bilinear map $`m, y \mapsto \varphi(y)(m)` on the values of $`M(d, -)` and {lean}`F` at
{lean}`c`. -/
private def uncurryLinear (φ : F ⟶ (homCovLeft M).obj Q) (d : Dᵒᵖ) (c : C) :
    M.eval d.unop c →ₗ[ℤ] F.obj.obj (op c) →ₗ[ℤ] Q.obj.obj d :=
  let e : F.obj.obj (op c) →+ (M.sliceLeft c ⟶ Q) :=
    (homCovLeftObjObjEquiv M Q (op c)).toAddMonoidHom.comp (φ.hom.app (op c)).hom
  LinearMap.mk₂ ℤ (fun m y ↦ evalAddHom d m (e y))
    (fun m m' y ↦ map_add ((e y).hom.app d).hom m m')
    (fun z m y ↦ map_zsmul ((e y).hom.app d).hom z m)
    (fun m y y' ↦ map_add ((evalAddHom d m).comp e) y y')
    (fun z m y ↦ map_zsmul ((evalAddHom d m).comp e) z y)

omit [EssentiallySmall.{w} C] in
private theorem uncurryLinear_apply_apply (φ : F ⟶ (homCovLeft M).obj Q) (d : Dᵒᵖ) (c : C)
    (m : M.eval d.unop c) (y : F.obj.obj (op c)) :
    uncurryLinear φ d c m y = (homCovLeftObjObjEquiv M Q (op c) (φ.hom.app (op c) y)).hom.app d m :=
  rfl

/-- The component at {lean}`d` of the map $`M \otimes_C F \longrightarrow Q` corresponding to
$`\varphi : F \longrightarrow \operatorname{Hom}(M, Q)`. -/
private def uncurryApp (φ : F ⟶ (homCovLeft M).obj Q) (d : Dᵒᵖ) :
    tensorObj (M.sliceRight d.unop) F ⟶ Q.obj.obj d :=
  ModCat.tensorDesc (G := M.sliceRight d.unop) (F := F) (uncurryLinear φ d)
    (fun c c' f m y ↦ by
      refine (uncurryLinear_apply_apply φ d c' _ y).trans
        (Eq.trans ?_ (uncurryLinear_apply_apply φ d c m _).symm)
      rw [← leftSlices_map_hom_app_eq_sliceRight_obj_map M f.op.op d,
        show φ.hom.app (op c) (F.obj.map f.op y) =
          ((homCovLeft M).obj Q).obj.map f.op (φ.hom.app (op c') y) from
        ConcreteCategory.congr_hom (φ.hom.naturality f.op) y]
      exact (congrArg (fun α ↦ α.hom.app d m) (homCovLeftObjObjEquiv_obj_map M Q f.op _)).symm)

private theorem uncurryApp_tmul (φ : F ⟶ (homCovLeft M).obj Q) (d : Dᵒᵖ) (c : C)
    (m : M.eval d.unop c) (y : F.obj.obj (op c)) :
    uncurryApp φ d (ModCat.tmul (G := M.sliceRight d.unop) c m y) =
      (homCovLeftObjObjEquiv M Q (op c) (φ.hom.app (op c) y)).hom.app d m :=
  ModCat.tensorDesc_tmul (G := M.sliceRight d.unop) (F := F) _ _ c m y

/-- The map $`M \otimes_C F \longrightarrow Q` corresponding to
$`\varphi : F \longrightarrow \operatorname{Hom}(M, Q)`.
-/
private def uncurry (φ : F ⟶ (homCovLeft M).obj Q) : (tensorLeft M).obj F ⟶ Q :=
  ObjectProperty.homMk
    { app := uncurryApp φ
      naturality d d' f := by
        apply ModCat.tensorObj_hom_ext
        intro c m y
        let α := homCovLeftObjObjEquiv M Q (op c) (φ.hom.app (op c) y)
        exact (congrArg (uncurryApp φ d') (tensorLeft_obj_obj_map_tmul M F f c m y)).trans
          ((uncurryApp_tmul φ d' c _ y).trans
            ((ConcreteCategory.congr_hom (α.hom.naturality f) m).trans
              (congrArg (Q.obj.map f) (uncurryApp_tmul φ d c m y).symm))) }

private theorem uncurry_app_tmul (φ : F ⟶ (homCovLeft M).obj Q) (d : Dᵒᵖ) (c : C)
    (m : M.eval d.unop c) (y : F.obj.obj (op c)) :
    (uncurry φ).hom.app d (ModCat.tmul (G := M.sliceRight d.unop) c m y) =
      (homCovLeftObjObjEquiv M Q (op c) (φ.hom.app (op c) y)).hom.app d m :=
  uncurryApp_tmul φ d c m y

variable (M F Q) in
/-- Currying identifies maps $`M \otimes_C F \longrightarrow Q` with maps
$`F \longrightarrow \operatorname{Hom}(M, Q)`.
-/
private def curryEquiv : ((tensorLeft M).obj F ⟶ Q) ≃ (F ⟶ (homCovLeft M).obj Q) where
  toFun := curry
  invFun := uncurry
  left_inv ψ := by
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext d
    apply ModCat.tensorObj_hom_ext
    intro c m y
    exact (uncurry_app_tmul (curry ψ) d c m y).trans
      (congrArg (fun α ↦ α.hom.app d m) (homCovLeftObjObjEquiv_curry_app ψ (op c) y))
  right_inv φ := by
    ext c y
    apply (homCovLeftObjObjEquiv M Q c).injective
    rw [homCovLeftObjObjEquiv_curry_app]
    ext d m
    exact uncurry_app_tmul φ d c.unop m y

/-- Tensoring with a $`(D, C)`-bimodule {lean}`M` is left adjoint to the functor of maps out of the
left slices of {lean}`M`. -/
def tensorLeftHomAdjunction (M : Bimod.{w} D C) : tensorLeft M ⊣ homCovLeft M :=
  Adjunction.mkOfHomEquiv
    { homEquiv F Q := curryEquiv M F Q
      homEquiv_naturality_left_symm {F F' Q} f φ := by
        apply ObjectProperty.hom_ext
        apply NatTrans.ext
        funext d
        apply ModCat.tensorObj_hom_ext
        intro c m y
        exact (uncurry_app_tmul (f ≫ φ) d c m y).trans
          ((uncurry_app_tmul φ d c m _).symm.trans
            (congrArg ((uncurry φ).hom.app d) (tensorLeft_map_hom_app_tmul M f d c m y).symm))
      homEquiv_naturality_right {F Q Q'} ψ g := by
        ext c y
        apply (homCovLeftObjObjEquiv M Q' c).injective
        -- The equivalence of the adjunction is `curryEquiv`, whose forward map is `curry`.
        change homCovLeftObjObjEquiv M Q' c ((curry (ψ ≫ g)).hom.app c y) =
          homCovLeftObjObjEquiv M Q' c
            (((homCovLeft M).map g).hom.app c ((curry ψ).hom.app c y))
        rw [homCovLeftObjObjEquiv_map_app, homCovLeftObjObjEquiv_curry_app,
          homCovLeftObjObjEquiv_curry_app, curryHom_comp] }

/-- The map $`F \longrightarrow \operatorname{Hom}(M, Q)` corresponding to
$`\psi : M \otimes_C F \longrightarrow Q` sends {lean}`y` to $`m \mapsto \psi (m \otimes y)`. -/
@[simp]
theorem tensorLeftHomAdjunction_homEquiv_apply (ψ : (tensorLeft M).obj F ⟶ Q) (c : Cᵒᵖ)
    (y : F.obj.obj c) (d : Dᵒᵖ) (m : M.eval d.unop c.unop) :
    (homCovLeftObjObjEquiv M Q c
        ((((tensorLeftHomAdjunction M).homEquiv F Q ψ).hom.app c) y)).hom.app d m =
      ψ.hom.app d (ModCat.tmul (G := M.sliceRight d.unop) c.unop m y) := by
  simp only [tensorLeftHomAdjunction, Adjunction.mkOfHomEquiv_homEquiv]
  exact congrArg (fun α ↦ α.hom.app d m) (homCovLeftObjObjEquiv_curry_app ψ c y)

/-- The map $`M \otimes_C F \longrightarrow Q` corresponding to
$`\varphi : F \longrightarrow \operatorname{Hom}(M, Q)` sends $`m \otimes y` to $`\varphi(y)(m)`. -/
@[simp]
theorem tensorLeftHomAdjunction_homEquiv_symm_apply_tmul (φ : F ⟶ (homCovLeft M).obj Q)
    (d : Dᵒᵖ) (c : C) (m : M.eval d.unop c) (y : F.obj.obj (op c)) :
    (((tensorLeftHomAdjunction M).homEquiv F Q).symm φ).hom.app d
        (ModCat.tmul (G := M.sliceRight d.unop) c m y) =
      (homCovLeftObjObjEquiv M Q (op c) (φ.hom.app (op c) y)).hom.app d m := by
  simp only [tensorLeftHomAdjunction, Adjunction.mkOfHomEquiv_homEquiv]
  exact uncurry_app_tmul φ d c m y

/-- The unit of {lean}`tensorLeft M ⊣ homCovLeft M` sends $`y \in F(c)` to the map
$`m \mapsto m \otimes y`. -/
-- Reduce the composite and identity functors in the implicit types so the simp rule applies.
@[simp]
theorem tensorLeftHomAdjunction_unit_app_apply (F : ModCat.{w} C) (c : Cᵒᵖ) (y : F.obj.obj c)
    (d : Dᵒᵖ) (m : M.eval d.unop c.unop) :
    dsimp% only [Functor.comp_obj, Functor.id_obj]
      ((homCovLeftObjObjEquiv M ((tensorLeft M).obj F) c
        (((tensorLeftHomAdjunction M).unit.app F).hom.app c y)).hom.app d m =
      ModCat.tmul (G := M.sliceRight d.unop) c.unop m y) := by
  rw [← Adjunction.homEquiv_id, tensorLeftHomAdjunction_homEquiv_apply,
    ObjectProperty.FullSubcategory.id_hom, NatTrans.id_app]
  exact AddCommGrpCat.id_apply _ _

/-- The counit of {lean}`tensorLeft M ⊣ homCovLeft M` sends $`m \otimes \alpha` to $`\alpha(m)`. -/
-- Reduce the composite and identity functors in the implicit types so the simp rule applies.
@[simp]
theorem tensorLeftHomAdjunction_counit_app_tmul (Q : ModCat.{w} D) (d : Dᵒᵖ) (c : C)
    (m : M.eval d.unop c) (α : ((homCovLeft M).obj Q).obj.obj (op c)) :
    dsimp% only [Functor.comp_obj, Functor.id_obj]
      (((tensorLeftHomAdjunction M).counit.app Q).hom.app d
        (ModCat.tmul (G := M.sliceRight d.unop) c m α) =
      (homCovLeftObjObjEquiv M Q (op c) α).hom.app d m) := by
  rw [← Adjunction.homEquiv_symm_id, tensorLeftHomAdjunction_homEquiv_symm_apply_tmul,
    ObjectProperty.FullSubcategory.id_hom, NatTrans.id_app, AddCommGrpCat.id_apply]

instance (M : Bimod.{w} D C) : (tensorLeft M).IsLeftAdjoint :=
  (tensorLeftHomAdjunction M).isLeftAdjoint

instance (M : Bimod.{w} D C) : (homCovLeft M).IsRightAdjoint :=
  (tensorLeftHomAdjunction M).isRightAdjoint

end Adjunction

end TauCeti.ModCat.Bimod
