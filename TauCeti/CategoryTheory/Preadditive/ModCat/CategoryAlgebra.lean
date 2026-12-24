/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Biproducts
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import TauCeti.CategoryTheory.Preadditive.CategoryAlgebra
public import TauCeti.CategoryTheory.Preadditive.ModCat.Basic
public import TauCeti.Data.Finite.Opposite
public import TauCeti.RingTheory.Idempotents.Module
import scripts.DocRoles

set_option doc.verso true

/-!
# Modules over the category algebra of a category with finitely many objects

Let $`C` be a preadditive category with finitely many objects, and let $`\Lambda` =
{name}`TauCeti.CategoryAlgebra` $`C` be its category algebra, with the complete family of orthogonal
idempotents $`e_x = \operatorname{single}(x, x, \mathbb{1}_x)`. By \[Mitchell, Theorem 7.1\], left
$`\Lambda`-modules are the same as modules over $`C`, that is, contravariant additive functors
$`C^{\mathrm{op}}` to {name}`AddCommGrpCat`.

A $`\Lambda`-module $`M` gives the $`C`-module $`x \mapsto e_x M` of its corners, written
$`e_x \cdot (\top : \operatorname{Submodule}(\mathbb{Z}, M))` as in
{module}`TauCeti.RingTheory.Idempotents.Module`, on which $`f : x \longrightarrow y` acts from
$`e_y M` to $`e_x M` by the matrix unit $`\operatorname{single}(x, y, f)`. This is the functor
{forward}`TauCeti.CategoryAlgebra.toModCat` $`C`. It is fully faithful, since
$`M = \bigoplus_x e_x M`, and it is essentially surjective: a $`C`-module $`F` is the image of
$`\bigoplus_x F(x)`, on which $`\operatorname{single}(x, y, f)` acts through
$`F(f) : F(y) \longrightarrow F(x)`. This gives the inverse functor
{forward}`TauCeti.CategoryAlgebra.ofModCat` $`C`. Modules over the opposite category
$`C^{\mathrm{op}}`, the covariant additive functors on $`C`, are right $`\Lambda`-modules: the
category algebra of $`C^{\mathrm{op}}` is the opposite ring of $`\Lambda`
({forward}`TauCeti.CategoryAlgebra.opRingEquiv` $`C`), so they correspond to right
$`\Lambda`-modules through {forward}`TauCeti.CategoryAlgebra.moduleCatMulOppositeEquivModCatOp`
$`C`.

The equivalences hold in every module universe $`w`, with no smallness assumption on the Hom
groups of $`C`.

## Main definitions

* {forward}`TauCeti.CategoryAlgebra.toModCat` $`C`, the functor
  $`\operatorname{ModuleCat}(\Lambda) \to \operatorname{ModCat}(C)` sending $`M` to
  $`x \mapsto e_x M`.
* {forward}`TauCeti.CategoryAlgebra.ofModCat` $`C`, the functor
  $`\operatorname{ModCat}(C) \to \operatorname{ModuleCat}(\Lambda)` sending $`F` to
  $`\bigoplus_x F(x)`, with the natural isomorphism
  {forward}`TauCeti.CategoryAlgebra.ofModCatCompToModCatIso` $`C` from
  $`\operatorname{toModCat}(C) \circ \operatorname{ofModCat}(C)` to the identity functor.
* {forward}`TauCeti.CategoryAlgebra.moduleCatEquivModCat` $`C`, the equivalence of categories
  $`\operatorname{ModuleCat}(\Lambda) \simeq \operatorname{ModCat}(C)`, whose functor is
  {forward}`TauCeti.CategoryAlgebra.toModCat` $`C` and whose inverse is
  {forward}`TauCeti.CategoryAlgebra.ofModCat` $`C`.
* {forward}`TauCeti.CategoryAlgebra.moduleCatMulOppositeEquivModCatOp` $`C`, the equivalence of
  categories $`\operatorname{ModuleCat}(\Lambda^{\mathrm{mop}}) \simeq
  \operatorname{ModCat}(C^{\mathrm{op}})`.
* {forward}`TauCeti.CategoryAlgebra.rightPieceSubtype` $`M\ x` and
  {forward}`TauCeti.CategoryAlgebra.rightPieceRetraction` $`M\ x`: the inclusion of the value
  $`M e_x` at $`x` of the right $`C`-module of $`M` into $`M`, and right multiplication by $`e_x`
  onto it.

## References

* B. Mitchell, _Rings with several objects_, Adv. Math. 8 (1972), 1–161, §7, Theorem 7.1, p. 33 (for
  an additive category $`\mathcal{C}`, Mitchell's functor $`T` sends a right $`[\mathcal{C}]`-module
  $`M` to $`p \mapsto M 1_p`, and is an equivalence when $`\mathcal{C}` has finitely many objects;
  Mitchell's functors are covariant and his modules are right modules, so we apply it to
  $`C^{\mathrm{op}}`, and the additivity of $`\mathcal{C}` is not used).
-/

public section

noncomputable section

universe w v u

open CategoryTheory Limits Opposite

open scoped Pointwise

namespace TauCeti

namespace CategoryAlgebra

variable {C : Type u} [Category.{v} C] [Preadditive C]

variable [Finite C]

/-! ### Pieces cut out by the identities -/

section Pieces

variable {M : Type*} [AddCommGroup M] [Module (CategoryAlgebra C) M]

/-- On the piece $`e_y M`, an element {lean}`a` of the category algebra acts through the entries
$`a(x, y)` of its column at {lean}`y`. -/
theorem smul_eq_finsum_of_mem_smul_top (a : CategoryAlgebra C) {y : C} {m : M}
    (hm : m ∈ single y y (𝟙 y) • (⊤ : Submodule ℤ M)) :
    a • m = ∑ᶠ x, single x y (a (x, y)) • m := by
  have := Fintype.ofFinite C
  calc a • m = ((∑ x, single x x (𝟙 x)) * a * single y y (𝟙 y)) • m := by
        rw [← one_eq_sum, one_mul, mul_smul,
          (isIdempotentElem_single_id y).smul_eq_self_of_mem_smul_top hm]
    _ = _ := by simp [finsum_eq_sum_of_fintype, Finset.sum_mul, Finset.sum_smul]

/-- Left multiplication by $`e_y` kills the piece $`e_x M` for $`y \ne x`. -/
theorem smulTopRetraction_single_id_coe_of_ne {x y : C} (h : y ≠ x)
    (m : ↥(single x x (𝟙 x) • (⊤ : Submodule ℤ M))) :
    smulTopRetraction (S := ℤ) (single y y (𝟙 y)) (m : M) = 0 :=
  Subtype.ext ((coe_smulTopRetraction_apply _ _).trans
    (smul_eq_zero_of_ne_of_mem_smul_top orthogonalIdempotents_single_id h m.property))

/-- For $`x \ne y`, left multiplication by $`e_x` kills the image {lean}`single y z f • m` (which
lies in $`e_y M`) of left multiplication by the matrix unit of $`f : y \longrightarrow z`. -/
theorem smulTopRetraction_single_id_single_smul_of_ne {x y z : C} (h : x ≠ y) (f : y ⟶ z)
    (m : M) : smulTopRetraction (S := ℤ) (single x x (𝟙 x)) (single y z f • m) = 0 :=
  Subtype.ext (by simp [smul_smul, single_mul_single_of_ne h])

end Pieces

/-! ### Mitchell's functor -/

section ToModCat

variable (C) in
/-- *Mitchell's functor* (\[Mitchell, Theorem 7.1\]): a module $`M` over the category algebra gives
the {lean}`C`-module $`x \mapsto e_x M` of the pieces cut out by the idempotents
$`e_x = \operatorname{single}(x, x, \mathbb{1}_x)`, on which $`f : x \longrightarrow y` acts from
$`e_y M` to $`e_x M` by the matrix unit $`\operatorname{single}(x, y, f)`. It is an equivalence,
{forward}`TauCeti.CategoryAlgebra.moduleCatEquivModCat`. -/
@[expose] def toModCat : ModuleCat.{w} (CategoryAlgebra C) ⥤ ModCat.{w} C where
  obj M := ⟨{
      obj X := AddCommGrpCat.of ↥(single X.unop X.unop (𝟙 X.unop) • (⊤ : Submodule ℤ M))
      map {X Y} g := AddCommGrpCat.ofHom
        { toFun m := ⟨single Y.unop X.unop g.unop • (m : M),
            smul_mem_smul_top_of_mul_eq_self (single_id_mul_single _) _⟩
          map_zero' := Subtype.ext (smul_zero _)
          map_add' m n := Subtype.ext (smul_add _ (m : M) n) }
      map_id X := by
        ext m
        exact (isIdempotentElem_single_id X.unop).smul_eq_self_of_mem_smul_top m.property
      map_comp {X Y Z} g h := by
        ext m
        simp [smul_smul] },
    (additiveFunctor_iff _).2 ⟨fun {X Y f g} ↦ by
      ext m
      simp [add_smul]⟩⟩
  map {M N} φ := ObjectProperty.homMk
    { app X := AddCommGrpCat.ofHom (smulTopMap ℤ (single X.unop X.unop (𝟙 X.unop)) φ.hom)
      naturality {X Y} g := by
        ext m
        simp }

variable {M N : ModuleCat.{w} (CategoryAlgebra C)}

/-- The value of {lean}`toModCat C` on {lean}`M` at $`x` is the piece $`e_x M`. -/
theorem toModCat_obj_obj_obj (M : ModuleCat.{w} (CategoryAlgebra C)) (X : Cᵒᵖ) :
    ((toModCat C).obj M).obj.obj X =
      AddCommGrpCat.of ↥(single X.unop X.unop (𝟙 X.unop) • (⊤ : Submodule ℤ M)) :=
  (rfl)

/-- A morphism $`g : X \longrightarrow Y` of $`C^{\mathrm{op}}` acts on the pieces by the matrix
unit of {lean}`g.unop`. -/
@[simp]
theorem coe_toModCat_obj_map_apply {X Y : Cᵒᵖ} (g : X ⟶ Y)
    (m : ↥(single X.unop X.unop (𝟙 X.unop) • (⊤ : Submodule ℤ M))) :
    Subtype.val ((((toModCat C).obj M).obj.map g).hom m) = single Y.unop X.unop g.unop • (m : M) :=
  rfl

/-- {lean}`toModCat C` sends a linear map to its restrictions to the pieces. -/
@[simp]
theorem coe_toModCat_map_app_apply (φ : M ⟶ N) (X : Cᵒᵖ)
    (m : ↥(single X.unop X.unop (𝟙 X.unop) • (⊤ : Submodule ℤ M))) :
    Subtype.val ((((toModCat C).map φ).hom.app X).hom m) = φ m :=
  coe_smulTopMap_apply _ φ.hom m

/-- When {lean}`C` is linear over {lean}`R`, the scalar endomorphism $`r \cdot 𝟙 X` acts on the
piece at {lean}`X` as the scalar $`\operatorname{algebraMap}(R, \Lambda, r)` of the category
algebra: Mitchell's functor matches the {lean}`R`-actions. -/
theorem coe_toModCat_obj_map_smul_id_apply {R : Type*} [CommSemiring R] [Linear R C] (r : R)
    (X : Cᵒᵖ) (m : ↥(single X.unop X.unop (𝟙 X.unop) • (⊤ : Submodule ℤ M))) :
    Subtype.val ((((toModCat C).obj M).obj.map (r • 𝟙 X)).hom m) =
      algebraMap R (CategoryAlgebra C) r • (m : M) := by
  rw [coe_toModCat_obj_map_apply, Linear.unop_smul, unop_id, ← smul_single,
    ← (isIdempotentElem_single_id X.unop).smul_eq_self_of_mem_smul_top m.property, smul_smul,
    smul_smul, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, smul_mul_assoc, one_mul,
    (isIdempotentElem_single_id X.unop).eq]

/-- Left multiplication by the matrix unit of $`f : y \longrightarrow z` sends {lean}`M` into the
piece $`e_y M`, as {lean}`f` acts on the pieces of {lean}`(toModCat C).obj M`. -/
theorem smulTopRetraction_single_id_single_smul {y z : C} (f : y ⟶ z) (m : M) :
    smulTopRetraction (S := ℤ) (single y y (𝟙 y)) (single y z f • m) =
      ((toModCat C).obj M).obj.map f.op (smulTopRetraction (S := ℤ) (single z z (𝟙 z)) m) :=
  Subtype.ext (by simp [smul_smul, single_mul_single_same])

/-- The components of a morphism
$`\eta : \operatorname{toModCat}(M) \longrightarrow \operatorname{toModCat}(N)`, as maps of pieces.
-/
private def appHom (η : (toModCat C).obj M ⟶ (toModCat C).obj N) (x : C) :
    ↥(single x x (𝟙 x) • (⊤ : Submodule ℤ M)) →+ ↥(single x x (𝟙 x) • (⊤ : Submodule ℤ N)) :=
  (η.hom.app (op x)).hom

/-- A morphism $`\eta : \operatorname{toModCat}(M) \longrightarrow \operatorname{toModCat}(N)`
commutes with the matrix units. -/
private theorem single_smul_appHom (η : (toModCat C).obj M ⟶ (toModCat C).obj N) {x y : C}
    (f : x ⟶ y) (m : ↥(single y y (𝟙 y) • (⊤ : Submodule ℤ M))) :
    single x y f • (appHom η y m : N) =
      appHom η x ⟨single x y f • (m : M),
        smul_mem_smul_top_of_mul_eq_self (single_id_mul_single f) _⟩ := by
  exact (congrArg Subtype.val (ConcreteCategory.congr_hom (η.hom.naturality f.op) m)).symm

/-- The additive map $`m \mapsto \sum_x \eta_x(e_x m)` underlying the preimage of {lean}`η` under
{lean}`toModCat C`. -/
private def preimageAddHom (η : (toModCat C).obj M ⟶ (toModCat C).obj N) : M →+ N :=
  ∑ᶠ x, (single x x (𝟙 x) • (⊤ : Submodule ℤ N)).subtype.toAddMonoidHom.comp
    ((appHom η x).comp (smulTopRetraction (S := ℤ) (single x x (𝟙 x))).toAddMonoidHom)

private theorem preimageAddHom_apply [Fintype C] (η : (toModCat C).obj M ⟶ (toModCat C).obj N)
    (m : M) : preimageAddHom η m =
      ∑ x, (appHom η x (smulTopRetraction (S := ℤ) (single x x (𝟙 x)) m) : N) := by
  simp only [preimageAddHom, finsum_eq_sum_of_fintype, AddMonoidHom.finsetSum_apply,
    AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, Submodule.coe_subtype]

private theorem preimageAddHom_smul (η : (toModCat C).obj M ⟶ (toModCat C).obj N)
    (a : CategoryAlgebra C) (m : M) : preimageAddHom η (a • m) = a • preimageAddHom η m := by
  have := Fintype.ofFinite C
  rw [preimageAddHom_apply, preimageAddHom_apply, Finset.smul_sum]
  -- Expand `a` on each piece of `N` along its column, and move the matrix units through `η`.
  simp_rw [smul_eq_finsum_of_mem_smul_top a (appHom η _ _).property, finsum_eq_sum_of_fintype,
    single_smul_appHom η]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← Submodule.coe_sum, ← map_sum]
  congr 2
  apply Subtype.ext
  simp only [coe_smulTopRetraction_apply, Submodule.coe_sum, smul_smul]
  calc (single x x (𝟙 x) * a) • m
      = (single x x (𝟙 x) * a * ∑ y, single y y (𝟙 y)) • m := by rw [← one_eq_sum, mul_one]
    _ = _ := by simp [Finset.mul_sum, Finset.sum_smul]

/-- On the piece $`e_x M`, the preimage of {lean}`η` is its component at {lean}`x`. -/
private theorem preimageAddHom_of_mem_smul_top (η : (toModCat C).obj M ⟶ (toModCat C).obj N)
    (x : C) (m : ↥(single x x (𝟙 x) • (⊤ : Submodule ℤ M))) :
    preimageAddHom η m = appHom η x m := by
  have := Fintype.ofFinite C
  rw [preimageAddHom_apply, Finset.sum_eq_single x]
  · congr 2
    exact Subtype.ext ((coe_smulTopRetraction_apply _ _).trans
      ((isIdempotentElem_single_id x).smul_eq_self_of_mem_smul_top m.property))
  · intro y _ hy
    rw [smulTopRetraction_single_id_coe_of_ne hy, map_zero, ZeroMemClass.coe_zero]
  · simp

/-- The preimage of $`\eta : \operatorname{toModCat}(M) \longrightarrow \operatorname{toModCat}(N)`
is the linear map $`m \mapsto \sum_x \eta_x(e_x m)`. -/
private def preimage (η : (toModCat C).obj M ⟶ (toModCat C).obj N) : M ⟶ N :=
  ModuleCat.ofHom
    { toFun := preimageAddHom η
      map_add' := map_add _
      map_smul' := preimageAddHom_smul η }

private theorem preimageAddHom_map (φ : M ⟶ N) (m : M) :
    preimageAddHom ((toModCat C).map φ) m = φ m := by
  have := Fintype.ofFinite C
  rw [preimageAddHom_apply]
  calc ∑ x, (appHom ((toModCat C).map φ) x (smulTopRetraction (S := ℤ) (single x x (𝟙 x)) m) : N)
      = ∑ x, φ (single x x (𝟙 x) • m) := Finset.sum_congr rfl fun x _ ↦
        (coe_toModCat_map_app_apply φ (op x) _).trans (congrArg φ (coe_smulTopRetraction_apply _ _))
    _ = φ m := by rw [← map_sum, sum_smul_eq_self_of_sum_eq_one one_eq_sum.symm]

variable (C) in
/-- *Mitchell's functor is fully faithful* (\[Mitchell, Theorem 7.1\]): a morphism of
{lean}`C`-modules $`x \mapsto e_x M` to $`x \mapsto e_x N` is induced by a unique linear map
$`M \to N`, as $`M = \bigoplus_x e_x M`. -/
def fullyFaithfulToModCat : (toModCat.{w} C).FullyFaithful where
  preimage := preimage
  map_preimage {M N} η := by
    ext X m
    apply Subtype.ext
    exact (coe_toModCat_map_app_apply _ X m).trans (preimageAddHom_of_mem_smul_top η X.unop m)
  preimage_map {M N} φ := by
    ext m
    exact preimageAddHom_map φ m

instance : (toModCat.{w} C).Full :=
  (fullyFaithfulToModCat C).full

instance : (toModCat.{w} C).Faithful :=
  (fullyFaithfulToModCat C).faithful

end ToModCat

/-! ### The inverse: direct sums -/

section OfModCat

variable (F : ModCat.{w} C)

/-- $`f : x \longrightarrow y` acts on $`\bigoplus_z F(z)` by $`\pi_y \gg F(f) \gg \iota_x`. -/
private def actionHom (x y : C) : (x ⟶ y) →+ End (⨁ fun z : C ↦ F.obj.obj (op z)) where
  toFun f := .of (biproduct.π (fun z : C ↦ F.obj.obj (op z)) y ≫ F.obj.map f.op ≫
    biproduct.ι (fun z : C ↦ F.obj.obj (op z)) x)
  map_zero' := by
    ext1
    simp
  map_add' f g := by
    ext1
    simp

private theorem actionHom_comp {x y z : C} (f : x ⟶ y) (g : y ⟶ z) :
    actionHom F x z (f ≫ g) = actionHom F x y f * actionHom F y z g := by
  ext1
  simp [actionHom]

private theorem actionHom_mul_eq_zero {x y y' z : C} (f : x ⟶ y) (g : y' ⟶ z) (h : y ≠ y') :
    actionHom F x y f * actionHom F y' z g = 0 := by
  ext1
  simp [actionHom, biproduct.ι_π_ne_assoc _ (Ne.symm h)]

private theorem lift_one :
    lift (actionHom F) (actionHom_comp F) (actionHom_mul_eq_zero F) 1 = 1 := by
  have := Fintype.ofFinite C
  rw [one_eq_sum, map_sum]
  ext1
  simp [lift_single (actionHom F) (actionHom_comp F) (actionHom_mul_eq_zero F), actionHom,
    End.sum_asHom, biproduct.total]

/-- The action of the category algebra on $`\bigoplus_x F(x)`, in which
$`\operatorname{single}(x, y, f)` acts by $`\pi_y \gg F(f) \gg \iota_x`
({forward}`TauCeti.CategoryAlgebra.ofModCatAction_single`). -/
def ofModCatAction : CategoryAlgebra C →+* End (⨁ fun x : C ↦ F.obj.obj (op x)) :=
  { lift (actionHom F) (actionHom_comp F) (actionHom_mul_eq_zero F) with
    map_one' := lift_one F }

@[simp]
theorem ofModCatAction_single {x y : C} (f : x ⟶ y) :
    (ofModCatAction F (single x y f)).asHom =
      biproduct.π (fun z : C ↦ F.obj.obj (op z)) y ≫ F.obj.map f.op ≫
        biproduct.ι (fun z : C ↦ F.obj.obj (op z)) x :=
  congrArg End.asHom (lift_single (actionHom F) (actionHom_comp F) (actionHom_mul_eq_zero F) f)

/-- A morphism $`\eta : F \longrightarrow G` of {lean}`C`-modules, applied summandwise, commutes
with the actions of the category algebra on $`\bigoplus_x F(x)` and $`\bigoplus_x G(x)`. -/
theorem biproduct_map_comp_ofModCatAction {G : ModCat.{w} C} (η : F ⟶ G)
    (a : CategoryAlgebra C) :
    biproduct.map (fun x : C ↦ η.hom.app (op x)) ≫ (ofModCatAction G a).asHom =
      (ofModCatAction F a).asHom ≫ biproduct.map (fun x : C ↦ η.hom.app (op x)) := by
  induction a using induction_on with
  | h0 => simp
  | hsingle x y f => simp
  | hadd a b ha hb => simp [ha, hb]

end OfModCat

variable (C) in
/-- *Mitchell's inverse functor* (\[Mitchell, Theorem 7.1\]): a {lean}`C`-module $`F` gives the
module $`\bigoplus_x F(x)` over the category algebra, in which $`\operatorname{single}(x, y, f)`
acts by $`F(f) : F(y) \longrightarrow F(x)` between the summands
({name}`TauCeti.CategoryAlgebra.ofModCatAction_single`), and a morphism $`\eta` gives
$`\bigoplus_x \eta_x`. -/
@[expose] def ofModCat : ModCat.{w} C ⥤ ModuleCat.{w} (CategoryAlgebra C) where
  obj F := ModuleCat.mkOfSMul (ofModCatAction F)
  map {F G} η := ModuleCat.homMk (biproduct.map fun x : C ↦ η.hom.app (op x))
    (biproduct_map_comp_ofModCatAction F η)
  -- `ModuleCat.forget₂_map_homMk` does not rewrite here: the module `mkOfSMul (ofModCatAction F)`
  -- is only a type synonym of `⨁_x F(x)`, so we state its conclusion with `change`.
  map_id F := (forget₂ (ModuleCat (CategoryAlgebra C)) AddCommGrpCat).map_injective <| by
    change biproduct.map (fun x : C ↦ (𝟙 F : F ⟶ F).hom.app (op x)) =
      𝟙 (⨁ fun x : C ↦ F.obj.obj (op x))
    exact biproduct.hom_ext _ _ fun x ↦ by simp
  map_comp η θ := (forget₂ (ModuleCat (CategoryAlgebra C)) AddCommGrpCat).map_injective <| by
    change biproduct.map (fun x : C ↦ (η ≫ θ).hom.app (op x)) =
      biproduct.map (fun x : C ↦ η.hom.app (op x)) ≫ biproduct.map (fun x : C ↦ θ.hom.app (op x))
    exact biproduct.hom_ext _ _ fun x ↦ by simp

section OfModCat

variable (F : ModCat.{w} C)

/-- The module {lean}`(ofModCat C).obj F` is $`\bigoplus_x F(x)` with the action
{lean}`ofModCatAction F`. -/
theorem ofModCat_obj : (ofModCat C).obj F = ModuleCat.mkOfSMul (ofModCatAction F) :=
  (rfl)

/-- On {lean}`(ofModCat C).obj F`, which is $`\bigoplus_x F(x)`, an element {lean}`a` of the
category algebra acts by {lean}`ofModCatAction F a`. -/
@[simp]
theorem ofModCat_obj_smul (a : CategoryAlgebra C) (v : (ofModCat C).obj F) :
    a • v = (ofModCatAction F a).asHom v :=
  (rfl)

/-- {lean}`ofModCat C` sends a morphism {lean}`η` to $`\bigoplus_x \eta_x`. -/
@[simp]
theorem ofModCat_map_hom_apply {G : ModCat.{w} C} (η : F ⟶ G) (v : (ofModCat C).obj F) :
    ((ofModCat C).map η).hom v = (biproduct.map fun x : C ↦ η.hom.app (op x)) v :=
  (rfl)

/-- {lean}`ofModCat C` sends a morphism {lean}`η` to $`\bigoplus_x \eta_x`, as a morphism of abelian
groups. -/
theorem forget₂_map_ofModCat_map {G : ModCat.{w} C} (η : F ⟶ G) :
    (forget₂ (ModuleCat (CategoryAlgebra C)) AddCommGrpCat).map ((ofModCat C).map η) =
      biproduct.map fun x : C ↦ η.hom.app (op x) :=
  (rfl)

/-- The direct sum $`\bigoplus_x F(x)` is the underlying group of {lean}`(ofModCat C).obj F`. -/
private def toOfModCat : ((⨁ fun z : C ↦ F.obj.obj (op z) : AddCommGrpCat.{w}) : Type w) ≃+
    (ofModCat C).obj F :=
  AddEquiv.refl _

private theorem single_smul_toOfModCat {x y : C} (f : x ⟶ y)
    (v : ((⨁ fun z : C ↦ F.obj.obj (op z) : AddCommGrpCat.{w}) : Type w)) :
    single x y f • toOfModCat F v = toOfModCat F (biproduct.ι (fun z : C ↦ F.obj.obj (op z)) x
      (F.obj.map f.op (biproduct.π (fun z : C ↦ F.obj.obj (op z)) y v))) := by
  rw [ofModCat_obj_smul, ofModCatAction_single]
  -- `toOfModCat F` is `AddEquiv.refl` between `⨁_z F(z)` and its type synonym
  -- `(ofModCat C).obj F`, so the two sides agree after unfolding it and applying the composite
  -- `π_y ≫ F(f) ≫ ι_x`; its type is not syntactically `⨁_z F(z)`, so `AddEquiv.refl_apply`
  -- does not rewrite here.
  rfl

/-- The corner of $`\bigoplus_y F(y)` at {lean}`x` is the summand $`F(x)`. -/
private def cornerOfModCatAddEquiv (x : C) :
    ↥(single x x (𝟙 x) • (⊤ : Submodule ℤ ((ofModCat C).obj F))) ≃+ F.obj.obj (op x) where
  toFun v := biproduct.π (fun z : C ↦ F.obj.obj (op z)) x ((toOfModCat F).symm v)
  invFun m := ⟨toOfModCat F (biproduct.ι (fun z : C ↦ F.obj.obj (op z)) x m), by
    rw [(isIdempotentElem_single_id x).mem_smul_top_iff_smul_eq_self, single_smul_toOfModCat,
      op_id, F.obj.map_id, CategoryTheory.id_apply,
      ← CategoryTheory.comp_apply (biproduct.ι (fun z : C ↦ F.obj.obj (op z)) x),
      biproduct.ι_π_self, CategoryTheory.id_apply]⟩
  left_inv := by
    rintro ⟨_, hv⟩
    obtain ⟨v, rfl⟩ := (toOfModCat F).surjective ‹_›
    rw [(isIdempotentElem_single_id x).mem_smul_top_iff_smul_eq_self, single_smul_toOfModCat,
      op_id, F.obj.map_id, CategoryTheory.id_apply] at hv
    exact Subtype.ext hv
  right_inv m := by
    dsimp only
    rw [AddEquiv.symm_apply_apply, ← CategoryTheory.comp_apply, biproduct.ι_π_self,
      CategoryTheory.id_apply]
  map_add' v w := map_add (biproduct.π (fun z : C ↦ F.obj.obj (op z)) x).hom _ _

/-- The identification of the corners of $`\bigoplus_y F(y)` with the summands is compatible with
the actions of {lean}`C`. -/
private theorem cornerOfModCatAddEquiv_single_smul {x y : C} (f : x ⟶ y)
    (v : ↥(single y y (𝟙 y) • (⊤ : Submodule ℤ ((ofModCat C).obj F)))) :
    cornerOfModCatAddEquiv F x ⟨single x y f • (v : (ofModCat C).obj F),
        smul_mem_smul_top_of_mul_eq_self (single_id_mul_single f) _⟩ =
      F.obj.map f.op (cornerOfModCatAddEquiv F y v) := by
  obtain ⟨_, hv⟩ := v
  obtain ⟨v, rfl⟩ := (toOfModCat F).surjective ‹_›
  -- `simp` cannot unfold `cornerOfModCatAddEquiv` here: `(ofModCat C).obj F` is only a type
  -- synonym of `⨁_z F(z)`, so the unfolded terms are not type correct at reducible transparency.
  change biproduct.π (fun z : C ↦ F.obj.obj (op z)) x
      ((toOfModCat F).symm (single x y f • toOfModCat F v)) =
    F.obj.map f.op (biproduct.π (fun z : C ↦ F.obj.obj (op z)) y v)
  rw [single_smul_toOfModCat, AddEquiv.symm_apply_apply, ← CategoryTheory.comp_apply,
    biproduct.ι_π_self, CategoryTheory.id_apply]

/-- *Mitchell's functor is essentially surjective* (\[Mitchell, Theorem 7.1\]): the {lean}`C`-module
of corners of $`\bigoplus_x F(x)` is {lean}`F`. -/
def toModCatObjOfModCatIso : (toModCat C).obj ((ofModCat C).obj F) ≅ F :=
  ObjectProperty.isoMk _ <| NatIso.ofComponents
    (fun X ↦ (cornerOfModCatAddEquiv F X.unop).toAddCommGrpIso) fun {X Y} g ↦ by
      ext v
      exact cornerOfModCatAddEquiv_single_smul F g.unop v

/-- The isomorphism {lean}`toModCatObjOfModCatIso F` is the projection of $`\bigoplus_y F(y)` onto
$`F(x)` on the corner at $`x`. -/
@[simp]
theorem toModCatObjOfModCatIso_hom_app_apply (X : Cᵒᵖ)
    (v : ↥(single X.unop X.unop (𝟙 X.unop) • (⊤ : Submodule ℤ ((ofModCat C).obj F)))) :
    ((toModCatObjOfModCatIso F).hom.hom.app X).hom v =
      biproduct.π (fun z : C ↦ F.obj.obj (op z)) X.unop (Subtype.val v) := by
  rfl

/-- The isomorphisms {name}`toModCatObjOfModCatIso` commute with $`\bigoplus_x \eta_x` on the
corners. -/
private theorem toModCatObjOfModCatIso_hom_app_map_apply {G : ModCat.{w} C} (η : F ⟶ G)
    (X : Cᵒᵖ) (v : ↥(single X.unop X.unop (𝟙 X.unop) • (⊤ : Submodule ℤ ((ofModCat C).obj F)))) :
    ((toModCatObjOfModCatIso G).hom.hom.app X).hom
        ((((toModCat C).map ((ofModCat C).map η)).hom.app X).hom v) =
      (η.hom.app X).hom (((toModCatObjOfModCatIso F).hom.hom.app X).hom v) :=
  (toModCatObjOfModCatIso_hom_app_apply G X _).trans <| by
    rw [toModCatObjOfModCatIso_hom_app_apply, coe_toModCat_map_app_apply, ofModCat_map_hom_apply]
    exact ConcreteCategory.congr_hom (biproduct.map_π (fun x : C ↦ η.hom.app (op x)) X.unop)
      (v : (ofModCat C).obj F)

instance : (toModCat.{w} C).EssSurj :=
  ⟨fun F ↦ ⟨(ofModCat C).obj F, ⟨toModCatObjOfModCatIso F⟩⟩⟩

end OfModCat

instance : (toModCat.{w} C).IsEquivalence where

variable (C) in
/-- The isomorphisms {name}`TauCeti.CategoryAlgebra.toModCatObjOfModCatIso` $`F` are natural in
$`F`: Mitchell's functor {lean}`TauCeti.CategoryAlgebra.toModCat C` undoes
{lean}`TauCeti.CategoryAlgebra.ofModCat C`. -/
def ofModCatCompToModCatIso : ofModCat.{w} C ⋙ toModCat C ≅ 𝟭 (ModCat.{w} C) :=
  NatIso.ofComponents toModCatObjOfModCatIso fun {F G} η ↦ by
    ext X v
    exact toModCatObjOfModCatIso_hom_app_map_apply F η X v

/-- The component of {lean}`ofModCatCompToModCatIso C` at {lean}`F` is
{lean}`toModCatObjOfModCatIso F`. -/
@[simp]
theorem ofModCatCompToModCatIso_app (F : ModCat.{w} C) :
    (ofModCatCompToModCatIso C).app F = toModCatObjOfModCatIso F :=
  (rfl)

/-! ### The equivalences -/

variable (C) in
/-- *Mitchell's theorem* (\[Mitchell, Theorem 7.1\]): for a preadditive category {lean}`C` with
finitely many objects, left modules over the category algebra are modules over {lean}`C`, through
$`M \mapsto (x \mapsto e_x M)`. The inverse is {lean}`TauCeti.CategoryAlgebra.ofModCat C`, sending
$`F` to $`\bigoplus_x F(x)`. -/
@[expose] def moduleCatEquivModCat : ModuleCat.{w} (CategoryAlgebra C) ≌ ModCat.{w} C :=
  .mk (toModCat C) (ofModCat C)
    (((fullyFaithfulToModCat C).whiskeringRight _).preimageIso
      (Functor.leftUnitor _ ≪≫ (Functor.rightUnitor _).symm ≪≫
        Functor.isoWhiskerLeft (toModCat C) (ofModCatCompToModCatIso C).symm ≪≫
        (Functor.associator _ _ _).symm))
    (ofModCatCompToModCatIso C)

@[simp]
theorem moduleCatEquivModCat_functor : (moduleCatEquivModCat.{w} C).functor = toModCat C :=
  (rfl)

/-- The inverse of {lean}`moduleCatEquivModCat C` is {lean}`ofModCat C`, sending $`F` to
$`\bigoplus_x F(x)`.
-/
@[simp]
theorem moduleCatEquivModCat_inverse : (moduleCatEquivModCat.{w} C).inverse = ofModCat C :=
  (rfl)

/-- The counit of {lean}`moduleCatEquivModCat C` identifies the corners of $`\bigoplus_x F(x)` with
$`F`. -/
@[simp]
theorem moduleCatEquivModCat_counitIso :
    (moduleCatEquivModCat.{w} C).counitIso = ofModCatCompToModCatIso C :=
  (rfl)

/-- Mitchell's functor preserves addition of morphisms. -/
instance : (toModCat.{w} C).Additive :=
  (toModCat.{w} C).additive_of_preserves_binary_products

instance : (moduleCatEquivModCat.{w} C).functor.Additive :=
  inferInstanceAs (toModCat.{w} C).Additive

instance : (ofModCat.{w} C).Additive :=
  inferInstanceAs (moduleCatEquivModCat.{w} C).inverse.Additive

variable (C) in
/-- *Mitchell's theorem for right modules*: for a preadditive category {lean}`C` with finitely many
objects, right modules over the category algebra are covariant additive functors on {lean}`C`, that
is, modules over $`C^{\mathrm{op}}`, through {name}`TauCeti.CategoryAlgebra.opRingEquiv` and
{name}`TauCeti.CategoryAlgebra.moduleCatEquivModCat` for $`C^{\mathrm{op}}`. -/
def moduleCatMulOppositeEquivModCatOp :
    ModuleCat.{w} (CategoryAlgebra C)ᵐᵒᵖ ≌ ModCat.{w} Cᵒᵖ :=
  (ModuleCat.restrictScalarsEquivalenceOfRingEquiv (opRingEquiv C)).trans
    (moduleCatEquivModCat Cᵒᵖ)

/-- The functor of {lean}`moduleCatMulOppositeEquivModCatOp C` restricts scalars along
{lean}`opRingEquiv C` and then applies Mitchell's functor for $`C^{\mathrm{op}}`. -/
@[simp]
theorem moduleCatMulOppositeEquivModCatOp_functor :
    (moduleCatMulOppositeEquivModCatOp.{w} C).functor =
      ModuleCat.restrictScalars (opRingEquiv C : CategoryAlgebra Cᵒᵖ →+* (CategoryAlgebra C)ᵐᵒᵖ) ⋙
        toModCat Cᵒᵖ :=
  (rfl)

/-- The inverse of {lean}`moduleCatMulOppositeEquivModCatOp C` sends a covariant functor $`F` on
{lean}`C` to $`\bigoplus_x F(x)`, with scalars restricted along the inverse of
{lean}`opRingEquiv C`. -/
@[simp]
theorem moduleCatMulOppositeEquivModCatOp_inverse :
    (moduleCatMulOppositeEquivModCatOp.{w} C).inverse =
      ofModCat Cᵒᵖ ⋙ ModuleCat.restrictScalars
        ((opRingEquiv C).symm : (CategoryAlgebra C)ᵐᵒᵖ →+* CategoryAlgebra Cᵒᵖ) :=
  (rfl)

/-- The functor of {lean}`moduleCatMulOppositeEquivModCatOp C` preserves addition of morphisms. -/
instance : (moduleCatMulOppositeEquivModCatOp.{w} C).functor.Additive := by
  rw [moduleCatMulOppositeEquivModCatOp_functor]
  infer_instance

section RightPieces

variable (M : ModuleCat.{w} (CategoryAlgebra C)ᵐᵒᵖ)

-- The carrier of `M` with scalars restricted along `opRingEquiv C` is definitionally that of `M`,
-- and the piece `M e_x` is a submodule of the restricted module.
/-- The inclusion into {lean}`M` of its piece $`M e_x`, the value at {lean}`x` of the right
{lean}`C`-module {lean}`(moduleCatMulOppositeEquivModCatOp C).functor.obj M`. -/
def rightPieceSubtype (x : C) :
    ((moduleCatMulOppositeEquivModCatOp C).functor.obj M).obj.obj (op (op x)) →ₗ[ℤ] M :=
  Submodule.subtype _

-- As for `rightPieceSubtype`, `M` is definitionally the carrier of the restricted module.
/-- Right multiplication by $`e_x`, as a map from {lean}`M` onto its piece $`M e_x`, the value at
{lean}`x` of the right {lean}`C`-module {lean}`(moduleCatMulOppositeEquivModCatOp C).functor.obj M`.
-/
def rightPieceRetraction (x : C) :
    M →ₗ[ℤ] ((moduleCatMulOppositeEquivModCatOp C).functor.obj M).obj.obj (op (op x)) :=
  smulTopRetraction (S := ℤ) (M := (ModuleCat.restrictScalars (opRingEquiv C).toRingHom).obj M)
    (single (op x) (op x) (𝟙 (op x)))

variable {M}

-- Private: its statement unfolds the unexposed `moduleCatMulOppositeEquivModCatOp`.
/-- The inclusion of $`M e_x` into {lean}`M` takes an element of the piece to its underlying
element. -/
private theorem rightPieceSubtype_apply (x : C)
    (m : ((moduleCatMulOppositeEquivModCatOp C).functor.obj M).obj.obj (op (op x))) :
    rightPieceSubtype M x m = Subtype.val m :=
  Submodule.subtype_apply m

/-- The piece $`M e_x` is a subgroup of {lean}`M`. -/
theorem rightPieceSubtype_injective (x : C) : Function.Injective (rightPieceSubtype M x) :=
  Subtype.val_injective

/-- The retraction onto $`M e_x` followed by the inclusion is right multiplication by $`e_x`. -/
@[simp]
theorem rightPieceSubtype_rightPieceRetraction (x : C) (m : M) :
    rightPieceSubtype M x (rightPieceRetraction M x m) = MulOpposite.op (single x x (𝟙 x)) • m := by
  rw [rightPieceSubtype_apply]
  -- `rightPieceRetraction` is `smulTopRetraction` on `M` with scalars restricted along
  -- `opRingEquiv C`, whose carrier is definitionally that of `M`.
  refine (coe_smulTopRetraction_apply (S := ℤ)
    (M := (ModuleCat.restrictScalars (opRingEquiv C).toRingHom).obj M) _ m).trans ?_
  rw [ModuleCat.restrictScalars.smul_def']
  exact congrArg (· • m) (by simp)

/-- Right multiplication by $`e_x` fixes the piece $`M e_x`. -/
@[simp]
theorem rightPieceRetraction_rightPieceSubtype (x : C)
    (m : ((moduleCatMulOppositeEquivModCatOp C).functor.obj M).obj.obj (op (op x))) :
    rightPieceRetraction M x (rightPieceSubtype M x m) = m :=
  LinearMap.congr_fun ((isIdempotentElem_single_id (op x)).smulTopRetraction_comp_subtype
    (S := ℤ) (M := (ModuleCat.restrictScalars (opRingEquiv C).toRingHom).obj M)) m

/-- Right multiplication by $`e_y` kills the piece $`M e_x` for $`y \ne x`. -/
theorem rightPieceRetraction_rightPieceSubtype_of_ne {x y : C} (h : y ≠ x)
    (m : ((moduleCatMulOppositeEquivModCatOp C).functor.obj M).obj.obj (op (op x))) :
    rightPieceRetraction M y (rightPieceSubtype M x m) = 0 :=
  smulTopRetraction_single_id_coe_of_ne (C := Cᵒᵖ)
    (M := (ModuleCat.restrictScalars (opRingEquiv C).toRingHom).obj M) (op_injective.ne h) m

-- Apply this rule before simplifying the functor in its left-hand side.
/-- A morphism $`f : x \longrightarrow y` acts on the right {lean}`C`-module $`x \mapsto M e_x` by
right multiplication by the matrix unit of {lean}`f`. -/
@[simp↓]
theorem rightPieceSubtype_map {x y : C} (f : x ⟶ y)
    (m : ((moduleCatMulOppositeEquivModCatOp C).functor.obj M).obj.obj (op (op x))) :
    rightPieceSubtype M y
        (((moduleCatMulOppositeEquivModCatOp C).functor.obj M).obj.map f.op.op m) =
      MulOpposite.op (single x y f) • rightPieceSubtype M x m := by
  rw [rightPieceSubtype_apply y]
  -- The functor restricts scalars along `opRingEquiv C`, which keeps the carrier of `M`, and then
  -- applies `toModCat Cᵒᵖ` (`moduleCatMulOppositeEquivModCatOp_functor`).
  refine (coe_toModCat_obj_map_apply
    (M := (ModuleCat.restrictScalars (opRingEquiv C).toRingHom).obj M) f.op.op m).trans ?_
  refine (ModuleCat.restrictScalars.smul_def' _ (single (op y) (op x) f.op)
    (rightPieceSubtype M x m)).trans ?_
  exact congrArg (· • rightPieceSubtype M x m) (by simp)

-- Apply this rule before simplifying the functor in its left-hand side.
/-- A morphism of right modules acts on the pieces through its restrictions. -/
@[simp↓]
theorem rightPieceSubtype_functor_map_app {M' : ModuleCat.{w} (CategoryAlgebra C)ᵐᵒᵖ}
    (φ : M ⟶ M') (x : C)
    (m : ((moduleCatMulOppositeEquivModCatOp C).functor.obj M).obj.obj (op (op x))) :
    rightPieceSubtype M' x
        (((moduleCatMulOppositeEquivModCatOp C).functor.map φ).hom.app (op (op x)) m) =
      φ (rightPieceSubtype M x m) := by
  rw [rightPieceSubtype_apply, rightPieceSubtype_apply]
  -- The functor sends `φ` to `toModCat Cᵒᵖ` of its restriction of scalars, which acts on elements
  -- as `φ` does (`moduleCatMulOppositeEquivModCatOp_functor`).
  exact coe_toModCat_map_app_apply ((ModuleCat.restrictScalars (opRingEquiv C).toRingHom).map φ)
    (op (op x)) m

/-- Right multiplication by the matrix unit of $`f : y \longrightarrow z` sends {lean}`M` into the
piece $`M e_z`. -/
theorem rightPieceRetraction_op_single_smul {y z : C} (f : y ⟶ z) (m : M) :
    rightPieceRetraction M z (MulOpposite.op (single y z f) • m) =
      ((moduleCatMulOppositeEquivModCatOp C).functor.obj M).obj.map f.op.op
        (rightPieceRetraction M y m) :=
  rightPieceSubtype_injective z (by
    simp [rightPieceSubtype_map, smul_smul, ← MulOpposite.op_mul, single_mul_single_same])

/-- For $`z \ne x`, right multiplication by $`e_x` kills the image
$`m \cdot \operatorname{single}(y, z, f)` (which lies in $`M e_z`) of right multiplication by the
matrix unit of $`f : y \longrightarrow z`. -/
theorem rightPieceRetraction_op_single_smul_of_ne {x y z : C} (h : z ≠ x) (f : y ⟶ z) (m : M) :
    rightPieceRetraction M x (MulOpposite.op (single y z f) • m) = 0 :=
  rightPieceSubtype_injective x (by
    simp [smul_smul, ← MulOpposite.op_mul, single_mul_single_of_ne h])

end RightPieces

end CategoryAlgebra

end TauCeti
