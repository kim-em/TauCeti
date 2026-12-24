/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.Grp.FunctorTensor
public import TauCeti.Algebra.Homology.Ext.Basic
public import TauCeti.Algebra.Homology.Ext.Map.NatTrans
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Comparison

set_option doc.verso true

/-!
# External products of Ext groups of functors

For functors $`M, N : C \to \mathrm{AddCommGrpCat}`, write $`M \otimes N` for their objectwise
tensor product {name}`CategoryTheory.objectwiseTensor`, and recall that tensoring with a functor
of flat values ({name}`CategoryTheory.Functor.HasFlatValues`) is exact (both are in
{module}`TauCeti.Algebra.Category.Grp.FunctorTensor`).

For $`x \in \operatorname{Ext}^a(M, F)` and $`y \in \operatorname{Ext}^b(N, G)`, with $`M` and
$`G` of flat values, and a pairing $`\mu : F \otimes G \longrightarrow K`, the _external product_
{forward}`CategoryTheory.Abelian.Ext.externalProduct`
$`\mu\,x\,y \in \operatorname{Ext}^{a+b}(M \otimes N, K)` is the push-forward by $`\mu` of the
Yoneda product of $`M \otimes y \in \operatorname{Ext}^b(M \otimes N, M \otimes G)` and
$`x \otimes G \in \operatorname{Ext}^a(M \otimes G, F \otimes G)`. It is biadditive
({forward}`CategoryTheory.Abelian.Ext.add_externalProduct`,
{forward}`CategoryTheory.Abelian.Ext.externalProduct_add` and the zero, negation and subtraction
variants {forward}`CategoryTheory.Abelian.Ext.zero_externalProduct`,
{forward}`CategoryTheory.Abelian.Ext.externalProduct_zero`,
{forward}`CategoryTheory.Abelian.Ext.neg_externalProduct`,
{forward}`CategoryTheory.Abelian.Ext.externalProduct_neg`,
{forward}`CategoryTheory.Abelian.Ext.sub_externalProduct` and
{forward}`CategoryTheory.Abelian.Ext.externalProduct_sub`; bundled as
{forward}`CategoryTheory.Abelian.Ext.externalProductAddHom`), natural in both arguments
({forward}`CategoryTheory.Abelian.Ext.mk₀_comp_externalProduct`) and in the coefficients
({forward}`CategoryTheory.Abelian.Ext.externalProduct_comp_mk₀_left_right`,
{forward}`CategoryTheory.Abelian.Ext.externalProduct_comp_mk₀_eq_of_balanced`), commutes with
restriction along a functor, and comparison maps ({name}`CategoryTheory.Functor.extComparison`)
carry external products to external products when they carry the pairing to the pairing
({forward}`CategoryTheory.Functor.extComparison_externalProduct`), including the whiskered form
along a natural transformation $`\eta : \Theta' \longrightarrow \Theta \circ \varphi`
({forward}`CategoryTheory.Functor.extComparison_externalProduct_whiskerRight`).

## References

* ShortProof: grh-lean, https://github.com/lsernau/grh-lean (commit
  e4a38e1fd292c45690e455458c58cca52d646a87, Apache 2.0, Copyright 2026 Anthropic, PBC), files
  src/Lib/Cohomology/Hodge/CupProduct.lean (the source's cup product, its naturality and its
  compatibility with comparison pullbacks) and src/Lib/Cohomology/Hodge/Kunneth.lean (the
  source's lemma that cross products commute with composition). The definitions and results are
  adapted from these declarations.
* C. A. Weibel, _An Introduction to Homological Algebra_, Cambridge Studies in Advanced
  Mathematics 38, Cambridge University Press, 1994, Section 3.4 (Yoneda Ext and its products).
-/

public section

open CategoryTheory Limits Abelian

universe t t' w v u v' u' v'' u''

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]

/-! ### The external product -/

namespace Abelian.Ext

variable [HasExt.{t} (C ⥤ AddCommGrpCat.{w})] {M N F G K : C ⥤ AddCommGrpCat.{w}} {a b n : ℕ}

local notation "T" => objectwiseTensor C

/-- The _external product_ of $`x \in \operatorname{Ext}^a(M, F)` and
$`y \in \operatorname{Ext}^b(N, G)` along a pairing $`\mu : F \otimes G \longrightarrow K`, for
{lean}`M` and {lean}`G` of flat values: the class in $`\operatorname{Ext}^{a+b}(M \otimes N, K)`
obtained by pushing forward along {lean}`μ` the Yoneda product of
$`M \otimes y \in \operatorname{Ext}^b(M \otimes N, M \otimes G)` and
$`x \otimes G \in \operatorname{Ext}^a(M \otimes G, F \otimes G)`. -/
noncomputable def externalProduct [M.HasFlatValues] [G.HasFlatValues]
    (μ : ((T).obj F).obj G ⟶ K) (x : Ext.{t} M F a) (y : Ext.{t} N G b) (h : a + b = n) :
    Ext.{t} (((T).obj M).obj N) K n :=
  ((y.mapExactFunctor ((T).obj M)).comp (x.mapExactFunctor ((T).flip.obj G))
    (by lia)).comp (mk₀ μ) (add_zero n)

/-- Unfolding lemma for {name}`externalProduct`. -/
lemma externalProduct_def [M.HasFlatValues] [G.HasFlatValues]
    (μ : ((T).obj F).obj G ⟶ K) (x : Ext.{t} M F a) (y : Ext.{t} N G b) (h : a + b = n) :
    externalProduct μ x y h =
      ((y.mapExactFunctor ((T).obj M)).comp (x.mapExactFunctor ((T).flip.obj G))
        (by lia)).comp (mk₀ μ) (add_zero n) := by
  rfl

/-- The external product is additive in the first argument. -/
lemma add_externalProduct [M.HasFlatValues] [G.HasFlatValues] (μ : ((T).obj F).obj G ⟶ K)
    (x x' : Ext.{t} M F a) (y : Ext.{t} N G b) (h : a + b = n) :
    externalProduct μ (x + x') y h = externalProduct μ x y h + externalProduct μ x' y h := by
  simp only [externalProduct, mapExactFunctor_add, comp_add, add_comp]

/-- The external product is additive in the second argument. -/
lemma externalProduct_add [M.HasFlatValues] [G.HasFlatValues] (μ : ((T).obj F).obj G ⟶ K)
    (x : Ext.{t} M F a) (y y' : Ext.{t} N G b) (h : a + b = n) :
    externalProduct μ x (y + y') h = externalProduct μ x y h + externalProduct μ x y' h := by
  simp only [externalProduct, mapExactFunctor_add, add_comp]

@[simp]
lemma zero_externalProduct [M.HasFlatValues] [G.HasFlatValues] (μ : ((T).obj F).obj G ⟶ K)
    (y : Ext.{t} N G b) (h : a + b = n) :
    externalProduct μ (0 : Ext.{t} M F a) y h = 0 := by
  simp only [externalProduct, mapExactFunctor_zero, comp_zero, zero_comp]

@[simp]
lemma externalProduct_zero [M.HasFlatValues] [G.HasFlatValues] (μ : ((T).obj F).obj G ⟶ K)
    (x : Ext.{t} M F a) (h : a + b = n) :
    externalProduct μ x (0 : Ext.{t} N G b) h = 0 := by
  simp only [externalProduct, mapExactFunctor_zero, zero_comp]

/-- The external product, as a biadditive map. -/
noncomputable def externalProductAddHom [M.HasFlatValues] [G.HasFlatValues]
    (μ : ((T).obj F).obj G ⟶ K)
    (h : a + b = n) : Ext.{t} M F a →+ Ext.{t} N G b →+ Ext.{t} (((T).obj M).obj N) K n :=
  AddMonoidHom.mk' (fun x ↦ AddMonoidHom.mk' (fun y ↦ externalProduct μ x y h)
    fun y y' ↦ externalProduct_add μ x y y' h)
    fun x x' ↦ AddMonoidHom.ext fun y ↦ add_externalProduct μ x x' y h

@[simp]
lemma externalProductAddHom_apply_apply [M.HasFlatValues] [G.HasFlatValues]
    (μ : ((T).obj F).obj G ⟶ K)
    (h : a + b = n) (x : Ext.{t} M F a) (y : Ext.{t} N G b) :
    externalProductAddHom μ h x y = externalProduct μ x y h :=
  (rfl)

@[simp]
lemma neg_externalProduct [M.HasFlatValues] [G.HasFlatValues] (μ : ((T).obj F).obj G ⟶ K)
    (x : Ext.{t} M F a) (y : Ext.{t} N G b) (h : a + b = n) :
    externalProduct μ (-x) y h = -externalProduct μ x y h := by
  have := DFunLike.congr_fun ((externalProductAddHom μ h).map_neg x) y
  rwa [AddMonoidHom.neg_apply, externalProductAddHom_apply_apply,
    externalProductAddHom_apply_apply] at this

@[simp]
lemma externalProduct_neg [M.HasFlatValues] [G.HasFlatValues] (μ : ((T).obj F).obj G ⟶ K)
    (x : Ext.{t} M F a) (y : Ext.{t} N G b) (h : a + b = n) :
    externalProduct μ x (-y) h = -externalProduct μ x y h :=
  (externalProductAddHom μ h x).map_neg y

lemma sub_externalProduct [M.HasFlatValues] [G.HasFlatValues] (μ : ((T).obj F).obj G ⟶ K)
    (x x' : Ext.{t} M F a) (y : Ext.{t} N G b) (h : a + b = n) :
    externalProduct μ (x - x') y h = externalProduct μ x y h - externalProduct μ x' y h := by
  have := DFunLike.congr_fun ((externalProductAddHom μ h).map_sub x x') y
  rwa [AddMonoidHom.sub_apply, externalProductAddHom_apply_apply,
    externalProductAddHom_apply_apply, externalProductAddHom_apply_apply] at this

lemma externalProduct_sub [M.HasFlatValues] [G.HasFlatValues] (μ : ((T).obj F).obj G ⟶ K)
    (x : Ext.{t} M F a) (y y' : Ext.{t} N G b) (h : a + b = n) :
    externalProduct μ x (y - y') h = externalProduct μ x y h - externalProduct μ x y' h :=
  (externalProductAddHom μ h x).map_sub y y'

/-- Pushing an external product forward along $`\kappa : K \longrightarrow K'` changes the pairing
to $`\mu \gg \kappa`. -/
lemma externalProduct_comp_mk₀ [M.HasFlatValues] [G.HasFlatValues] {K' : C ⥤ AddCommGrpCat.{w}}
    (μ : ((T).obj F).obj G ⟶ K) (κ : K ⟶ K') (x : Ext.{t} M F a) (y : Ext.{t} N G b)
    (h : a + b = n) :
    (externalProduct μ x y h).comp (mk₀ κ) (add_zero n) = externalProduct (μ ≫ κ) x y h := by
  unfold externalProduct
  rw [comp_assoc_of_third_deg_zero, mk₀_comp_mk₀]

/-- The external product is natural in the coefficients: pushing {lean}`x` forward along
$`\beta_1 : F \longrightarrow F'` and {lean}`y` along $`\beta_2 : G \longrightarrow G'` and pairing
by {lean}`μ'` is pairing {lean}`x` and {lean}`y` by $`(\beta_1 \otimes \beta_2) \gg \mu'`. -/
lemma externalProduct_comp_mk₀_left_right [M.HasFlatValues] [G.HasFlatValues]
    {F' G' : C ⥤ AddCommGrpCat.{w}} [G'.HasFlatValues] (β₁ : F ⟶ F') (β₂ : G ⟶ G')
    (μ' : ((T).obj F').obj G' ⟶ K) (x : Ext.{t} M F a) (y : Ext.{t} N G b) (h : a + b = n) :
    externalProduct μ' (x.comp (mk₀ β₁) (add_zero a)) (y.comp (mk₀ β₂) (add_zero b)) h =
      externalProduct (((T).map β₁).app G ≫ ((T).obj F').map β₂ ≫ μ') x y h := by
  have hτ := mapExactFunctor_comp_mk₀_comp ((T).flip.map β₂) x
    (mk₀ (((T).flip.obj G').map β₁ ≫ μ')) (add_zero a)
  unfold externalProduct
  simp only [mapExactFunctor_comp, mapExactFunctor_mk₀, comp_assoc_of_third_deg_zero,
    comp_assoc_of_second_deg_zero, mk₀_comp_mk₀]
  rw [← Functor.flip_map_app, ← hτ, mk₀_comp_mk₀,
    ← Category.assoc, ← Category.assoc]
  congr 4
  exact (objectwiseTensor.map_app_comp_map β₁ β₂).symm

/-- *Balanced coefficient pushforward on {name}`Ext.externalProduct`.* If
$`\beta : F \longrightarrow F'` and $`\gamma : G \longrightarrow G'` satisfy
$`(\beta \otimes G) \gg \mu = (F \otimes \gamma) \gg \mu'`, then pushing the first factor forward
along {lean}`β` and pairing by {lean}`μ` agrees with pushing the second factor forward along
{lean}`γ` and pairing by {lean}`μ'`. -/
lemma externalProduct_comp_mk₀_eq_of_balanced [M.HasFlatValues] [G.HasFlatValues]
    {F' G' : C ⥤ AddCommGrpCat.{w}} [G'.HasFlatValues] (β : F ⟶ F') (γ : G ⟶ G')
    (μ : ((T).obj F').obj G ⟶ K) (μ' : ((T).obj F).obj G' ⟶ K)
    (hbal : ((T).map β).app G ≫ μ = ((T).obj F).map γ ≫ μ')
    (x : Ext.{t} M F a) (y : Ext.{t} N G b) (h : a + b = n) :
    externalProduct μ (x.comp (mk₀ β) (add_zero a)) y h =
      externalProduct μ' x (y.comp (mk₀ γ) (add_zero b)) h := by
  have hl := externalProduct_comp_mk₀_left_right β (𝟙 G) μ x y h
  have hr := externalProduct_comp_mk₀_left_right (𝟙 F) γ μ' x y h
  rw [comp_mk₀_id] at hl hr
  simp only [hl, hr, Functor.map_id, NatTrans.id_app, Category.id_comp, hbal]

/-- *Naturality of the external product in both arguments.* For $`\alpha : M' \longrightarrow M`,
$`\beta : N' \longrightarrow N` and $`\gamma : L \longrightarrow M \otimes N` equal to
$`\gamma' : L \longrightarrow M' \otimes N'` followed by $`\alpha \otimes \beta`, pulling back the
external product of {lean}`x` and {lean}`y` along {lean}`γ` is pulling back the external product of
$`\alpha^* x` and $`\beta^* y` along {lean}`γ'`. -/
lemma mk₀_comp_externalProduct [M.HasFlatValues] [G.HasFlatValues]
    {M' N' L : C ⥤ AddCommGrpCat.{w}} [M'.HasFlatValues] (μ : ((T).obj F).obj G ⟶ K)
    (x : Ext.{t} M F a) (y : Ext.{t} N G b) (h : a + b = n) (α : M' ⟶ M) (β : N' ⟶ N)
    {γ : L ⟶ ((T).obj M).obj N} {γ' : L ⟶ ((T).obj M').obj N'}
    (hγ : γ' ≫ ((T).map α).app N' ≫ ((T).obj M).map β = γ) :
    (mk₀ γ).comp (externalProduct μ x y h) (zero_add n) =
      (mk₀ γ').comp (externalProduct μ ((mk₀ α).comp x (zero_add a))
        ((mk₀ β).comp y (zero_add b)) h) (zero_add n) := by
  have hτ := mapExactFunctor_comp_mk₀_comp ((T).map α) y
    ((x.mapExactFunctor ((T).flip.obj G)).comp (mk₀ μ) (add_zero a)) (by lia : b + a = n)
  unfold externalProduct
  simp only [mapExactFunctor_comp, mapExactFunctor_mk₀, comp_assoc_of_third_deg_zero,
    mk₀_comp_mk₀_assoc, comp_assoc_of_first_deg_zero]
  rw [Functor.flip_obj_map, hτ, mk₀_comp_mk₀_assoc,
    ← hγ, Category.assoc, objectwiseTensor.map_app_comp_map]

/-- Restriction along a functor {lean}`φ : C' ⥤ C` commutes with external products: the restriction
of the external product of {lean}`x` and {lean}`y` along {lean}`μ` is the external product of the
restrictions along the restricted pairing {lean}`φ.whiskerLeft μ`. -/
lemma mapExactFunctor_whiskeringLeft_externalProduct {C' : Type u'} [Category.{v'} C']
    [HasExt.{t'} (C' ⥤ AddCommGrpCat.{w})] (φ : C' ⥤ C) [M.HasFlatValues] [G.HasFlatValues]
    (μ : ((T).obj F).obj G ⟶ K) (x : Ext.{t} M F a) (y : Ext.{t} N G b) (h : a + b = n) :
    (externalProduct μ x y h).mapExactFunctor
        ((Functor.whiskeringLeft C' C AddCommGrpCat.{w}).obj φ) =
      externalProduct (Functor.whiskerLeft φ μ)
        (x.mapExactFunctor ((Functor.whiskeringLeft C' C AddCommGrpCat.{w}).obj φ))
        (y.mapExactFunctor ((Functor.whiskeringLeft C' C AddCommGrpCat.{w}).obj φ)) h := by
  unfold externalProduct
  rw [mapExactFunctor_comp, mapExactFunctor_comp, mapExactFunctor_mk₀, ← comp_mapExactFunctor,
    ← comp_mapExactFunctor, ← comp_mapExactFunctor, ← comp_mapExactFunctor]
  -- The two sides differ only in the exact functors `(T).obj M ⋙ restrict` against
  -- `restrict ⋙ (T').obj (φ ⋙ M)`, and `(T).flip.obj G ⋙ restrict` against
  -- `restrict ⋙ (T').flip.obj (φ ⋙ G)`, which are equal by
  -- `objectwiseTensor.obj_comp_whiskeringLeft` and `objectwiseTensor.flip_obj_comp_whiskeringLeft`.
  -- The type of `Ext.mapExactFunctor` depends on the functor, so these equalities cannot be
  -- rewritten under it; both hold by `rfl`, and so does the goal.
  rfl

end Abelian.Ext

open Abelian.Ext in
/-- *Comparison maps respect external products.* Let $`(\varphi, \beta_F)`, $`(\varphi, \beta_G)`
and $`(\varphi, \beta_K)` be comparisons from {lean}`F`, {lean}`G`, {lean}`K` on {lean}`C` to
{lean}`F'`, {lean}`G'`, {lean}`K'` on {lean}`C'` along the same functor {lean}`φ`, carrying the
pairing $`\mu : F \otimes G \longrightarrow K` to $`\mu' : F' \otimes G' \longrightarrow K'`, in the
sense that
$`(\beta_F \otimes \beta_G) \gg \mu' = \operatorname{whiskerLeft}(\varphi, \mu) \gg \beta_K`. For
$`x \in \operatorname{Ext}^a(M, F)`, $`y \in \operatorname{Ext}^b(M', G)` and maps
{lean}`α₁ : N₁ ⟶ φ ⋙ M`, {lean}`α₂ : N₂ ⟶ φ ⋙ M'`, the comparison map for $`\beta_K` along
$`\alpha_1 \otimes \alpha_2` sends the external product of {lean}`x` and {lean}`y` to the external
product of the comparison images of {lean}`x` and {lean}`y`. The case $`F = G = K` with
$`\beta_F = \beta_G = \beta_K`, and of functors $`M = \Theta \ggg N`, $`M' = \Theta \ggg N'`
restricted from a third category along $`\Theta : C \to A`, with {lean}`α₁` and {lean}`α₂` induced
by a natural transformation $`\eta : \Theta' \longrightarrow \varphi \ggg \Theta`, is the
compatibility of comparisons with products of the cohomology of functors on $`A`. -/
theorem Functor.extComparison_externalProduct {C' : Type u'} [Category.{v'} C']
    [HasExt.{t} (C ⥤ AddCommGrpCat.{w})] [HasExt.{t'} (C' ⥤ AddCommGrpCat.{w})]
    {F G K M M' : C ⥤ AddCommGrpCat.{w}} {F' G' K' N₁ N₂ : C' ⥤ AddCommGrpCat.{w}}
    [G.HasFlatValues] [G'.HasFlatValues] [M.HasFlatValues] [N₁.HasFlatValues] (φ : C' ⥤ C)
    (βF : φ ⋙ F ⟶ F') (βG : φ ⋙ G ⟶ G') (βK : φ ⋙ K ⟶ K')
    {μ : ((objectwiseTensor C).obj F).obj G ⟶ K}
    {μ' : ((objectwiseTensor C').obj F').obj G' ⟶ K'}
    (hμ : ((objectwiseTensor C').map βF).app (φ ⋙ G) ≫ ((objectwiseTensor C').obj F').map βG ≫
      μ' = φ.whiskerLeft μ ≫ βK)
    {a b n : ℕ} (x : Ext.{t} M F a) (y : Ext.{t} M' G b) (α₁ : N₁ ⟶ φ ⋙ M) (α₂ : N₂ ⟶ φ ⋙ M')
    (h : a + b = n) :
    extComparison φ βK (((objectwiseTensor C').map α₁).app N₂ ≫
        ((objectwiseTensor C').obj (φ ⋙ M)).map α₂ :
          _ ⟶ φ ⋙ ((objectwiseTensor C).obj M).obj M') n (externalProduct μ x y h) =
      externalProduct μ' (extComparison φ βF α₁ a x) (extComparison φ βG α₂ b y) h := by
  -- Restriction along `φ` commutes with the product (`h₁`); pushing forward along `β_K` turns the
  -- pairing into `φ.whiskerLeft μ ≫ β_K` (`h₂`), which `hμ` rewrites as `β_F` and `β_G` pushed
  -- onto the two factors (`h₄`); naturality in the source moves `α₁ ⊗ α₂` onto them (`h₃`).
  set x' := x.mapExactFunctor ((Functor.whiskeringLeft C' C AddCommGrpCat.{w}).obj φ)
  set y' := y.mapExactFunctor ((Functor.whiskeringLeft C' C AddCommGrpCat.{w}).obj φ)
  have h₁ := mapExactFunctor_whiskeringLeft_externalProduct φ μ x y h
  have h₂ := externalProduct_comp_mk₀ (φ.whiskerLeft μ) βK x' y' h
  have h₄ := (congrArg (fun m ↦ externalProduct m x' y' h) hμ.symm).trans
    (externalProduct_comp_mk₀_left_right βF βG μ' x' y' h).symm
  have h₃ := mk₀_comp_externalProduct μ' (x'.comp (mk₀ βF) (add_zero a))
    (y'.comp (mk₀ βG) (add_zero b)) h α₁ α₂ (γ' := 𝟙 _) (Category.id_comp _)
  rw [mk₀_id_comp] at h₃
  rw [extComparison_apply, h₁, extComparison_apply, extComparison_apply]
  -- The pull-back map `α₁ ⊗ α₂` has target `φ ⋙ (M ⊗ M')` only up to unfolding
  -- `objectwiseTensor`, so `h₂` and `h₄` are applied under it by `congrArg` rather than `rw`.
  exact (congrArg (fun z ↦ (mk₀ _).comp z (zero_add n)) (h₂.trans h₄)).trans h₃

open Abelian.Ext in
/-- *Comparison maps respect external products along right-whiskered natural transformations.* For
{lean}`η : Θ' ⟶ φ ⋙ Θ` and {lean}`N`, {lean}`N' : A ⥤ AddCommGrpCat` with {lean}`N` of flat values,
pulling back {lean}`Ext.externalProduct μ x y h` along {lean}`(φ, βK)` and
{lean}`Functor.whiskerRight η (((objectwiseTensor A).obj N).obj N')` equals the {lean}`μ'`-product
of the pull-backs along $`\operatorname{whiskerRight}(\eta, N)` and
$`\operatorname{whiskerRight}(\eta, N')`. -/
theorem Functor.extComparison_externalProduct_whiskerRight {C' : Type u'} [Category.{v'} C']
    {A : Type*} [Category* A] [HasExt.{t} (C ⥤ AddCommGrpCat.{w})]
    [HasExt.{t'} (C' ⥤ AddCommGrpCat.{w})]
    {F G K : C ⥤ AddCommGrpCat.{w}} {F' G' K' : C' ⥤ AddCommGrpCat.{w}}
    [G.HasFlatValues] [G'.HasFlatValues] {N N' : A ⥤ AddCommGrpCat.{w}} [N.HasFlatValues]
    (φ : C' ⥤ C) (βF : φ ⋙ F ⟶ F') (βG : φ ⋙ G ⟶ G') (βK : φ ⋙ K ⟶ K')
    {μ : ((objectwiseTensor C).obj F).obj G ⟶ K}
    {μ' : ((objectwiseTensor C').obj F').obj G' ⟶ K'}
    (hμ : ((objectwiseTensor C').map βF).app (φ ⋙ G) ≫ ((objectwiseTensor C').obj F').map βG ≫
      μ' = φ.whiskerLeft μ ≫ βK)
    {Θ : C ⥤ A} {Θ' : C' ⥤ A} (η : Θ' ⟶ φ ⋙ Θ) {a b n : ℕ}
    (x : Ext.{t} (Θ ⋙ N) F a) (y : Ext.{t} (Θ ⋙ N') G b) (h : a + b = n) :
    extComparison φ βK (whiskerRight η (((objectwiseTensor A).obj N).obj N')) n
        (externalProduct μ x y h) =
      externalProduct μ' (extComparison φ βF (whiskerRight η N) a x)
        (extComparison φ βG (whiskerRight η N') b y) h := by
  -- The codomain retyping of `objectwiseTensor.whiskerRight_obj_obj` to
  -- `φ ⋙ ((objectwiseTensor C).obj (Θ ⋙ N)).obj (Θ ⋙ N')` holds by
  -- `objectwiseTensor.comp_obj_obj` (`rfl`).
  have hη : whiskerRight η (((objectwiseTensor A).obj N).obj N') =
      (((objectwiseTensor C').map (whiskerRight η N)).app (Θ' ⋙ N') ≫
        ((objectwiseTensor C').obj (φ ⋙ Θ ⋙ N)).map (whiskerRight η N') :
          _ ⟶ φ ⋙ ((objectwiseTensor C).obj (Θ ⋙ N)).obj (Θ ⋙ N')) :=
    objectwiseTensor.whiskerRight_obj_obj η N N'
  rw [hη]
  exact extComparison_externalProduct φ βF βG βK hμ x y
    (whiskerRight η N) (whiskerRight η N') h

end CategoryTheory
