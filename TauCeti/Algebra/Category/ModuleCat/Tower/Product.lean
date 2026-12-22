/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.CategoryTheory.Abelian.Exact
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import TauCeti.Algebra.Category.ModuleCat.Tower.Exact
import scripts.DocRoles

set_option doc.verso true

/-!
# The product functor on towers of modules

The product $`\prod_n A_n` of the terms of a tower $`A` of $`R`-modules is functorial in $`A`. This
file packages it as an additive functor from towers of $`R`-modules to $`R`-modules, shows that it
is exact (products of modules are exact), hence preserves homology, and records the shift maps
$`\delta(x)_n = x_n - \varphi_n(x_{n+1})` and the projections $`\prod_k A_k \to A_n` as natural
transformations. The limit $`\lim A` is likewise functorial, and its inclusion into $`\prod_n A_n`
is a natural transformation whose composite with the shift vanishes; for a tower with vanishing
$`\lim^1`, for instance one with surjective transitions, the resulting sequence
$`0 \to \lim A \to \prod_n A_n \to \prod_n A_n \to 0` is short exact.

## Main declarations

* {forward}`TauCeti.ModuleTower.productFunctor`: the product functor $`A \mapsto \prod_n A_n` on
  towers, which is exact ({forward}`TauCeti.ModuleTower.exact_map_productFunctor`) and preserves
  homology.
* {forward}`TauCeti.ModuleTower.shiftNatTrans`: the shift maps $`\delta`, as a natural endomorphism
  of the product functor.
* {forward}`TauCeti.ModuleTower.productπ`: the projections $`\prod_k A_k \to A_n`, related to the
  shift by {forward}`TauCeti.ModuleTower.shiftNatTrans_comp_productπ`.
* {forward}`TauCeti.ModuleTower.limFunctor`: the limit functor $`A \mapsto \lim A` on towers, with
  the inclusion {forward}`TauCeti.ModuleTower.limι`$`\colon \lim A \to \prod_n A_n`.
* {forward}`TauCeti.ModuleTower.shortExact_limι_shiftNatTrans`: for a tower with vanishing
  $`\lim^1`, $`0 \to \lim A \to \prod_n A_n \to \prod_n A_n \to 0` is short exact.
-/

public section

noncomputable section

namespace TauCeti

open CategoryTheory Opposite

universe v u

namespace ModuleTower

variable (R : Type u) [Ring R]

/-- The product functor $`A \mapsto \prod_n A_n` on towers of {lean}`R`-modules. -/
@[expose, simps]
def productFunctor : ModuleTower.{v} R ⥤ ModuleCat.{v} R where
  obj F := ModuleCat.of R F.Product
  map f := ModuleCat.ofHom (productMap f)
  map_id F := by
    ext1
    exact productMap_id
  map_comp f g := by
    ext1
    exact productMap_comp f g

instance : (productFunctor.{v} R).Additive where
  map_add {_ _ f g} := by
    ext1
    exact productMap_add f g

variable {R} in
/-- The product functor is exact: it sends exact short complexes of towers to exact short
complexes of modules. -/
theorem exact_map_productFunctor {S : ShortComplex (ModuleTower.{v} R)} (hS : S.Exact) :
    (S.map (productFunctor R)).Exact := by
  rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
  exact exact_productMap fun n ↦
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
      (hS.map ((evaluation ℕᵒᵖ (ModuleCat.{v} R)).obj (op n)))

instance : (productFunctor.{v} R).PreservesHomology :=
  Functor.preservesHomology_of_map_exact _ fun _ hS ↦ exact_map_productFunctor hS

/-- The shift maps $`\delta(x)_n = x_n - \varphi_n(x_{n+1})`, as a natural endomorphism of the
product functor. -/
@[expose, simps]
def shiftNatTrans : productFunctor.{v} R ⟶ productFunctor.{v} R where
  app F := ModuleCat.ofHom F.shift
  naturality _ _ f := by
    ext1
    exact shift_natural f

/-- The projection $`\prod_k A_k \to A_n`, as a natural transformation from the product functor to
the evaluation at {lean}`n`. -/
@[expose, simps]
def productπ (n : ℕ) :
    productFunctor.{v} R ⟶ (evaluation ℕᵒᵖ (ModuleCat.{v} R)).obj (op n) where
  app F := ModuleCat.ofHom (LinearMap.proj n)
  naturality _ _ f := by
    ext x : 2
    exact productMap_apply f x n

/-- The shift followed by the projection onto $`A_n` is the projection onto $`A_n` minus the
projection onto $`A_{n+1}` followed by the transition $`A_{n+1} \to A_n`. -/
theorem shiftNatTrans_comp_productπ (n : ℕ) :
    shiftNatTrans.{v} R ≫ productπ R n =
      productπ R n - productπ R (n + 1) ≫
        (evaluation ℕᵒᵖ (ModuleCat.{v} R)).map (homOfLE (Nat.le_succ n)).op := by
  ext F : 2
  ext x
  -- Both sides are `xₙ - φₙ(xₙ₊₁)`, by `shift_apply` and `transition_def`.
  exact (F.shift_apply x n).trans (by rw [transition_def]; rfl)

/-- The limit functor $`A \mapsto \lim A` on towers of {lean}`R`-modules. -/
@[expose, simps]
def limFunctor : ModuleTower.{v} R ⥤ ModuleCat.{v} R where
  obj F := ModuleCat.of R F.lim
  map f := ModuleCat.ofHom (limMap f)
  map_id F := by
    ext1
    exact limMap_id
  map_comp f g := by
    ext1
    exact limMap_comp f g

instance : (limFunctor.{v} R).Additive where
  map_add {_ _ f g} := by
    ext1
    exact limMap_add f g

/-- The inclusion $`\lim A \to \prod_n A_n`, as a natural transformation from the limit functor to
the product functor. -/
def limι : limFunctor.{v} R ⟶ productFunctor.{v} R where
  app F := ModuleCat.ofHom F.lim.subtype
  naturality _ _ f := by
    ext x : 2
    exact coe_limMap_apply f x

@[simp]
theorem limι_app (F : ModuleTower.{v} R) :
    (limι R).app F = ModuleCat.ofHom F.lim.subtype :=
  (rfl)

/-- The inclusion of the limit followed by the shift vanishes: $`\lim A` is the kernel of $`\delta`.
-/
@[reassoc]
theorem limι_app_comp_shiftNatTrans_app (F : ModuleTower.{v} R) :
    (limι R).app F ≫ (shiftNatTrans R).app F = 0 := by
  ext x : 2
  exact (exact_lim_subtype_shift F).apply_apply_eq_zero x

variable {R} in
/-- For a tower with vanishing $`\lim^1`, $`0 \to \lim A \to \prod_n A_n \to \prod_n A_n \to 0` is
short exact, the second map being the shift $`\delta`. This applies to towers with surjective
transitions ({name}`TauCeti.ModuleTower.subsingleton_limOne_of_surjective`). -/
theorem shortExact_limι_shiftNatTrans {F : ModuleTower.{v} R} (hF : Subsingleton F.limOne) :
    (ShortComplex.mk _ _ (limι_app_comp_shiftNatTrans_app R F)).ShortExact where
  exact := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).2
    (exact_lim_subtype_shift F)
  mono_f := (ModuleCat.mono_iff_injective _).2 F.lim.injective_subtype
  epi_g := (ModuleCat.epi_iff_surjective _).2 (F.subsingleton_limOne_iff.1 hF)

end ModuleTower

end TauCeti
