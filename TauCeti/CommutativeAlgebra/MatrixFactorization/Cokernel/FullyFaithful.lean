/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CommutativeAlgebra.MatrixFactorization.Cokernel.GorensteinProjective
public import TauCeti.CommutativeAlgebra.MatrixFactorization.Cokernel.BaseChange
import scripts.DocRoles

set_option doc.verso true

/-!
# The cokernel functor on matrix factorizations is fully faithful

Let $`w` be a non-zero-divisor of a commutative ring $`S` and put $`R = S/(w)`. Reducing a
finite-projective matrix factorization $`X = (X_0 --d_0-\to X_1 --d_1-\to X_0)` modulo $`w` and
taking the cokernel of $`d_0'` gives a finitely generated Gorenstein-projective $`R`-module $`M_X`
({name}`TauCeti.MatrixFactorization.quotientGorensteinProjectiveCokernel`). This file shows that the
induced functor $`\operatorname{HMF}(S,w) \to \operatorname{stable}(\operatorname{Gproj}\text{-}R)`
is fully faithful.

Everything rests on the composite $`p_X : X_1 \to X_1' \to M_X`, $`y \mapsto [1 \otimes y]`, an
$`S`-linear surjection whose kernel is the image of $`d_0`
({name}`TauCeti.MatrixFactorization.quotientCokernelπ` and
{name}`TauCeti.MatrixFactorization.exact_d₀_quotientCokernelπ`). The non-zero-divisor hypothesis
makes $`d_0` injective on the projective module $`X_0`
({name}`TauCeti.MatrixFactorization.d₀_injective`).

* *Fullness.* An $`R`-linear map $`\varphi : M_X \to M_Y` lifts along $`p_Y` to an $`S`-linear
  $`f_1 : X_1 \to Y_1`, since $`X_1` is projective. Then $`f_1 \circ d_0` lands in the image of
  $`d_0`, so it lifts to $`f_0 : X_0 \to Y_0` with $`d_0 f_0 = f_1 d_0`, and the second square
  commutes because $`d_0` is injective. The pair $`(f_0, f_1)` is a morphism of factorizations
  inducing $`\varphi`; already before passing to stable categories, the cokernel functor is full
  ({forward}`TauCeti.MatrixFactorization.quotientGorensteinProjectiveCokernel_full`).
* *Faithfulness.* Suppose the cokernel of $`g : X \longrightarrow Y` factors through a projective
  $`R`-module. Lifting through the projection $`Y_1' \to M_Y` and then through the reduction
  $`Y_1 \to Y_1'` gives $`h : X_1 \to Y_1` such that $`g_1 - h` lands in the image of $`d_0` and
  $`h \circ d_0` lands in $`w Y_1`. Write $`g_1 - h = d_0 k` and $`h d_0 = w t`. Since $`w` is a
  non-zero-divisor on $`Y_1`, $`h = t d_1`, so $`g_1 = t d_1 + d_0 k`, and injectivity of $`d_0`
  gives $`g_0 = k d_0 + d_1 t`. Thus $`g` is the null-homotopic map of the odd map $`(t, k)`
  ({forward (full := TauCeti.MatrixFactorization.quotientGorensteinProjectiveCokernel_map_mem_projectiveStableIdeal_iff)}`quotientGorensteinProjectiveCokernel_map_mem_projectiveStableIdeal_iff`).

No noetherian, local, or regularity hypothesis is used. Essential surjectivity needs more: when
$`S` has finite global dimension, as Eisenbud's regular local rings do, it holds and the functor is
an equivalence
({module -checked}`TauCeti.CommutativeAlgebra.MatrixFactorization.Cokernel.Equivalence`).

## Main results

In the namespace {name}`TauCeti.MatrixFactorization`:

* {forward (full := TauCeti.MatrixFactorization.quotientGorensteinProjectiveCokernel_full)}`quotientGorensteinProjectiveCokernel_full`:
  every $`R`-linear map between cokernels is induced by a morphism of matrix factorizations.
* {forward (full := TauCeti.MatrixFactorization.quotientGorensteinProjectiveCokernel_map_mem_projectiveStableIdeal_iff)}`quotientGorensteinProjectiveCokernel_map_mem_projectiveStableIdeal_iff`:
  the cokernel of a morphism factors through a projective module exactly when the morphism is
  null-homotopic.
* {forward (full := TauCeti.MatrixFactorization.HomotopyCategory.quotientGorensteinProjectiveStableCokernel_full)}`HomotopyCategory.quotientGorensteinProjectiveStableCokernel_full`
  and
  {forward (full := TauCeti.MatrixFactorization.HomotopyCategory.quotientGorensteinProjectiveStableCokernel_faithful)}`HomotopyCategory.quotientGorensteinProjectiveStableCokernel_faithful`:
  the cokernel functor
  $`\operatorname{HMF}(S,w) \to \operatorname{stable}(\operatorname{Gproj}\text{-}S/(w))` is full
  and faithful.
* {forward (full := TauCeti.MatrixFactorization.HomotopyCategory.fullyFaithfulQuotientGorensteinProjectiveStableCokernel)}`HomotopyCategory.fullyFaithfulQuotientGorensteinProjectiveStableCokernel`:
  the same functor as a {name (full := CategoryTheory.Functor.FullyFaithful)}`Functor.FullyFaithful`
  structure.

## References

* D. Eisenbud, *Homological algebra on a complete intersection, with an application to group
  representations*, Trans. Amer. Math. Soc. *260* (1980), Section 6: the cokernel functor from
  matrix factorizations to stable maximal Cohen–Macaulay modules.
* R.-O. Buchweitz, _Maximal Cohen–Macaulay Modules and Tate Cohomology_, Mathematical Surveys
  and Monographs *262* (2021), Section 4.
-/

public section

noncomputable section

universe u

namespace TauCeti.MatrixFactorization

open CategoryTheory Limits
open scoped TensorProduct ChangeOfRings

variable {S : Type u} [CommRing S] {w : S}

/-! ### Fullness -/

/-- For a non-zero-divisor {lean}`w`, every map between the cokernels of the reductions of two
matrix factorizations is induced by a morphism of matrix factorizations. -/
theorem exists_cokernelFunctor_map_baseChangeFunctor_map_eq (hw : w ∈ nonZeroDivisors S)
    {X Y : MatrixFactorization S w}
    (φ : cokernelFunctor.obj ((baseChangeFunctor (Ideal.Quotient.mk (Ideal.span {w}))).obj X) ⟶
      cokernelFunctor.obj ((baseChangeFunctor (Ideal.Quotient.mk (Ideal.span {w}))).obj Y)) :
    ∃ g : X ⟶ Y,
      cokernelFunctor.map ((baseChangeFunctor (Ideal.Quotient.mk (Ideal.span {w}))).map g) = φ := by
  have : Epi (quotientCokernelπ Y) :=
    (ModuleCat.epi_iff_surjective _).2 (quotientCokernelπ_surjective Y)
  -- The odd component lifts `φ` along `y ↦ [1 ⊗ y]`.
  let a := quotientCokernelπ X ≫
    (ModuleCat.restrictScalars (Ideal.Quotient.mk (Ideal.span {w}))).map φ.hom
  let f₁ := Projective.factorThru a (quotientCokernelπ Y)
  have hf₁ (y : X.obj.X₁) : quotientCokernelπ Y (f₁ y) =
      (ModuleCat.restrictScalars (Ideal.Quotient.mk (Ideal.span {w}))).map φ.hom
        (quotientCokernelπ X y) :=
    ConcreteCategory.congr_hom (Projective.factorThru_comp a (quotientCokernelπ Y)) y
  -- The even component lifts `f₁ ∘ d₀` along `d₀`.
  have hrange (x : X.obj.X₀) : f₁ (X.obj.d₀.hom x) ∈ LinearMap.range Y.obj.d₀.hom.hom := by
    refine (exact_d₀_quotientCokernelπ Y _).1 ?_
    rw [hf₁, (exact_d₀_quotientCokernelπ X _).2 ⟨x, rfl⟩, map_zero]
  obtain ⟨f₀, hf₀⟩ := Module.projective_lifting_property Y.obj.d₀.hom.hom.rangeRestrict
    ((f₁.hom ∘ₗ X.obj.d₀.hom.hom).codRestrict _ hrange) (LinearMap.surjective_rangeRestrict _)
  have hf₀' (x : X.obj.X₀) : Y.obj.d₀.hom (f₀ x) = f₁ (X.obj.d₀.hom x) :=
    congrArg Subtype.val (LinearMap.congr_fun hf₀ x)
  refine ⟨ObjectProperty.homMk
    { f₀ := ObjectProperty.homMk (ModuleCat.ofHom f₀)
      f₁ := ObjectProperty.homMk f₁
      comm₀ := by
        ext x
        exact hf₀' x
      comm₁ := by
        -- Both sides agree after the injective map `d₀`, where they become `w • f₁ y`.
        ext y
        apply d₀_injective hw Y
        simp only [ObjectProperty.FullSubcategory.comp_hom, ModuleCat.hom_comp,
          LinearMap.comp_apply, ObjectProperty.homMk_hom, ModuleCat.hom_ofHom]
        rw [d₁_comp_d₀_apply, hf₀', d₁_comp_d₀_apply, map_smul] }, ?_⟩
  apply ObjectProperty.hom_ext
  ext m
  obtain ⟨y, rfl⟩ := quotientCokernelπ_surjective X m
  exact (quotientCokernelπ_naturality_apply _ y).trans (hf₁ y)

/-- *The cokernel functor is full.* For a non-zero-divisor {lean}`w`, every map between the
Gorenstein-projective $`S/(w)`-modules attached to two finite-projective matrix factorizations of
{lean}`w` is the cokernel of a morphism of matrix factorizations. -/
theorem quotientGorensteinProjectiveCokernel_full (hw : w ∈ nonZeroDivisors S) :
    (quotientGorensteinProjectiveCokernel hw).Full := by
  have : (quotientGorensteinProjectiveCokernel hw ⋙
      (IsGorensteinProjective (S ⧸ Ideal.span {w})).ι).Full := by
    rw [quotientGorensteinProjectiveCokernel_comp_ι]
    refine ⟨fun {X Y} φ ↦ ?_⟩
    obtain ⟨g, hg⟩ := exists_cokernelFunctor_map_baseChangeFunctor_map_eq hw
      ((forget₂ (FGModuleCat.{u} (S ⧸ Ideal.span {w})) (ModuleCat.{u} _)).preimage φ)
    exact ⟨g, by rw [Functor.comp_map, Functor.comp_map, hg, Functor.map_preimage]⟩
  exact Functor.Full.of_comp_faithful _ (IsGorensteinProjective (S ⧸ Ideal.span {w})).ι

/-! ### Faithfulness -/

/-- A morphism of matrix factorizations whose reduced cokernel map factors through a projective
module agrees, modulo $`d_0` and modulo {lean}`w`, with a homotopy-like map $`h : X_1 \to Y_1`:
$`g_1 - h` lands in the image of $`d_0`, and $`h \circ d_0` lands in $`w \cdot Y_1`. -/
private theorem exists_sub_mem_range_d₀_and_comp_d₀_mem_range_smul
    {X Y : MatrixFactorization S w} (g : X ⟶ Y) {Q : ModuleCat.{u} (S ⧸ Ideal.span {w})}
    [Projective Q]
    (i : (cokernelFunctor.obj
      ((baseChangeFunctor (Ideal.Quotient.mk (Ideal.span {w}))).obj X)).obj ⟶ Q)
    (p : Q ⟶ (cokernelFunctor.obj
      ((baseChangeFunctor (Ideal.Quotient.mk (Ideal.span {w}))).obj Y)).obj)
    (hg : (cokernelFunctor.map
      ((baseChangeFunctor (Ideal.Quotient.mk (Ideal.span {w}))).map g)).hom = i ≫ p) :
    ∃ h : X.obj.X₁.obj ⟶ Y.obj.X₁.obj,
      (∀ y : X.obj.X₁, g.hom.f₁.hom y - h y ∈ LinearMap.range Y.obj.d₀.hom.hom) ∧
      ∀ x : X.obj.X₀, h (X.obj.d₀.hom x) ∈
        LinearMap.range (w • LinearMap.id : Y.obj.X₁ →ₗ[S] Y.obj.X₁) := by
  -- Lift `p` through the cokernel projection of the reduction of `Y`.
  let p' := Projective.factorThru p
    (cokernelπ ((baseChangeFunctor (Ideal.Quotient.mk (Ideal.span {w}))).obj Y))
  have hp' := Projective.factorThru_comp p
    (cokernelπ ((baseChangeFunctor (Ideal.Quotient.mk (Ideal.span {w}))).obj Y))
  -- Lift the composite `X₁ → M_X → Q → Y₁'` through the reduction `u : Y₁ → Y₁'` to `h`.
  let u : Y.obj.X₁.obj ⟶ (ModuleCat.restrictScalars (Ideal.Quotient.mk (Ideal.span {w}))).obj
      ((baseChangeFunctor (Ideal.Quotient.mk (Ideal.span {w}))).obj Y).obj.X₁.obj :=
    (ModuleCat.extendRestrictScalarsAdj.{u} (Ideal.Quotient.mk (Ideal.span {w}))).unit.app
      Y.obj.X₁.obj
  have : Epi u := (ModuleCat.epi_iff_surjective _).2 fun z ↦ by
    obtain ⟨y, rfl⟩ := TensorProduct.exists_one_tmul_eq (M := Y.obj.X₁) (Ideal.span {w}) z
    exact ⟨y, rfl⟩
  let a := quotientCokernelπ X ≫
    (ModuleCat.restrictScalars (Ideal.Quotient.mk (Ideal.span {w}))).map (i ≫ p')
  let h := Projective.factorThru a u
  have hh (y : X.obj.X₁) : u (h y) =
      (ModuleCat.restrictScalars (Ideal.Quotient.mk (Ideal.span {w}))).map (i ≫ p')
        (quotientCokernelπ X y) :=
    ConcreteCategory.congr_hom (Projective.factorThru_comp a u) y
  -- `g₁ - h` vanishes in the cokernel, so it is `d₀ k`.
  have ha (y : X.obj.X₁) : g.hom.f₁.hom y - h y ∈ LinearMap.range Y.obj.d₀.hom.hom := by
    refine (exact_d₀_quotientCokernelπ Y _).1 ?_
    rw [map_sub, sub_eq_zero]
    exact (quotientCokernelπ_naturality_apply g y).symm.trans
      ((ConcreteCategory.congr_hom hg (quotientCokernelπ X y)).trans
        ((ConcreteCategory.congr_hom hp' (i (quotientCokernelπ X y))).symm.trans
          ((congrArg (cokernelπ ((baseChangeFunctor (Ideal.Quotient.mk (Ideal.span {w}))).obj Y))
            (hh y).symm).trans (quotientCokernelπ_apply Y (h y)).symm)))
  have hb (x : X.obj.X₀) : h (X.obj.d₀.hom x) ∈
      LinearMap.range (w • LinearMap.id : Y.obj.X₁ →ₗ[S] Y.obj.X₁) := by
    have : u (h (X.obj.d₀.hom x)) = 0 := by
      rw [hh, (exact_d₀_quotientCokernelπ X _).2 ⟨x, rfl⟩, map_zero]
    obtain ⟨y', hy'⟩ := (TensorProduct.one_tmul_eq_zero_iff_exists_smul_eq w _).1 this
    exact ⟨y', hy'⟩
  exact ⟨h, ha, hb⟩

/-- For a non-zero-divisor {lean}`w`, if the cokernel of the reduction of {lean}`g` factors through
a projective $`S/(w)`-module, then {lean}`g` is null-homotopic. -/
theorem mem_nullHomotopic_of_cokernelFunctor_map_baseChangeFunctor_map_eq_comp
    (hw : w ∈ nonZeroDivisors S)
    {X Y : MatrixFactorization S w} (g : X ⟶ Y) {Q : ModuleCat.{u} (S ⧸ Ideal.span {w})}
    [Projective Q]
    (i : (cokernelFunctor.obj
      ((baseChangeFunctor (Ideal.Quotient.mk (Ideal.span {w}))).obj X)).obj ⟶ Q)
    (p : Q ⟶ (cokernelFunctor.obj
      ((baseChangeFunctor (Ideal.Quotient.mk (Ideal.span {w}))).obj Y)).obj)
    (hg : (cokernelFunctor.map
      ((baseChangeFunctor (Ideal.Quotient.mk (Ideal.span {w}))).map g)).hom = i ≫ p) :
    g ∈ (nullHomotopic (S := S) (w := w)).hom X Y := by
  have hr : IsSMulRegular Y.obj.X₁ w := Module.Flat.isSMulRegular_of_nonZeroDivisors hw
  obtain ⟨h, ha, hb⟩ := exists_sub_mem_range_d₀_and_comp_d₀_mem_range_smul g i p hg
  obtain ⟨k, hk⟩ := Module.projective_lifting_property Y.obj.d₀.hom.hom.rangeRestrict
    ((g.hom.f₁.hom.hom - h.hom).codRestrict _ ha) (LinearMap.surjective_rangeRestrict _)
  have hk' (y : X.obj.X₁) : Y.obj.d₀.hom (k y) = g.hom.f₁.hom y - h y :=
    congrArg Subtype.val (LinearMap.congr_fun hk y)
  -- `h ∘ d₀` vanishes after reduction, so it is `w • t`.
  obtain ⟨t, ht⟩ := Module.projective_lifting_property
    (w • LinearMap.id : Y.obj.X₁ →ₗ[S] Y.obj.X₁).rangeRestrict
    ((h.hom ∘ₗ X.obj.d₀.hom.hom).codRestrict _ hb) (LinearMap.surjective_rangeRestrict _)
  have ht' (x : X.obj.X₀) : w • t x = h (X.obj.d₀.hom x) :=
    congrArg Subtype.val (LinearMap.congr_fun ht x)
  -- Cancelling the non-zero-divisor `w` on `Y₁` gives `h = t ∘ d₁`.
  have hc (y : X.obj.X₁) : h y = t (X.obj.d₁.hom y) := by
    apply hr
    simp only [ht', d₁_comp_d₀_apply, map_smul]
  rw [mem_nullHomotopic_iff]
  refine ⟨ObjectProperty.homMk (ModuleCat.ofHom t), ObjectProperty.homMk (ModuleCat.ofHom k), ?_⟩
  apply CurvedDuplex.hom_ext
  · ext x
    simp only [CurvedDuplex.nullHomotopicMap_f₀, ObjectProperty.add_hom,
      ObjectProperty.FullSubcategory.comp_hom, ModuleCat.hom_add, ModuleCat.hom_comp,
      LinearMap.add_apply, LinearMap.comp_apply, ObjectProperty.homMk_hom, ModuleCat.hom_ofHom]
    apply d₀_injective hw Y
    rw [map_add, hk', d₁_comp_d₀_apply, ht', comm₀_apply, sub_add_cancel]
  · ext y
    simp only [CurvedDuplex.nullHomotopicMap_f₁, ObjectProperty.add_hom,
      ObjectProperty.FullSubcategory.comp_hom, ModuleCat.hom_add, ModuleCat.hom_comp,
      LinearMap.add_apply, LinearMap.comp_apply, ObjectProperty.homMk_hom, ModuleCat.hom_ofHom]
    rw [hk', ← hc, add_sub_cancel]

/-- For a non-zero-divisor {lean}`w`, the Gorenstein-projective cokernel of a morphism of
finite-projective matrix factorizations factors through a projective $`S/(w)`-module exactly when
the morphism is null-homotopic. -/
theorem quotientGorensteinProjectiveCokernel_map_mem_projectiveStableIdeal_iff
    (hw : w ∈ nonZeroDivisors S) {X Y : MatrixFactorization S w} (g : X ⟶ Y) :
    (quotientGorensteinProjectiveCokernel hw).map g ∈
        (GorensteinProjectiveModuleCat.exactStructure
          (S ⧸ Ideal.span {w})).projectiveStableIdeal.hom _ _ ↔
      g ∈ (nullHomotopic (S := S) (w := w)).hom X Y := by
  refine ⟨fun hg ↦ ?_, quotientGorensteinProjectiveCokernel_map_mem_projectiveStableIdeal hw⟩
  rw [ExactStructure.mem_projectiveStableIdeal_iff, ObjectProperty.factorsThrough_iff] at hg
  obtain ⟨Q, hQ, i, p, hip⟩ := hg
  have : Projective Q.obj :=
    (GorensteinProjectiveModuleCat.exactStructure_isProjective_iff Q).1 hQ
  -- Transport the factorization along the identification of the cokernel functor, followed by
  -- the inclusion into all modules, with the cokernel of the reduction.
  have hip' : (quotientGorensteinProjectiveCokernel hw ⋙
      (IsGorensteinProjective (S ⧸ Ideal.span {w})).ι).map g = i.hom ≫ p.hom := by
    rw [Functor.comp_map, hip, ObjectProperty.ι_map, ObjectProperty.FullSubcategory.comp_hom]
  have e := Functor.congr_hom (quotientGorensteinProjectiveCokernel_comp_ι hw).symm g
  rw [hip', Category.assoc, ← Category.assoc] at e
  exact mem_nullHomotopic_of_cokernelFunctor_map_baseChangeFunctor_map_eq_comp hw g _ _ e

namespace HomotopyCategory

/-- *The stable cokernel functor is full.* For a non-zero-divisor {lean}`w`, every stable map
between the cokernels of two finite-projective matrix factorizations comes from
$`\operatorname{HMF}(S,w)`. -/
theorem quotientGorensteinProjectiveStableCokernel_full (hw : w ∈ nonZeroDivisors S) :
    (quotientGorensteinProjectiveStableCokernel hw).Full := by
  have := quotientGorensteinProjectiveCokernel_full hw
  have : ((nullHomotopic (S := S) (w := w)).quotientFunctor ⋙
      quotientGorensteinProjectiveStableCokernel hw).Full := by
    rw [quotientFunctor_comp_quotientGorensteinProjectiveStableCokernel]
    infer_instance
  exact Functor.full_of_comp_essSurj _ (nullHomotopic (S := S) (w := w)).quotientFunctor
    fun _ _ φ ↦ ⟨(nullHomotopic (S := S) (w := w)).quotientFunctor.map
      (((nullHomotopic (S := S) (w := w)).quotientFunctor ⋙
        quotientGorensteinProjectiveStableCokernel hw).preimage φ),
      Functor.map_preimage ((nullHomotopic (S := S) (w := w)).quotientFunctor ⋙
        quotientGorensteinProjectiveStableCokernel hw) φ⟩

/-- *The stable cokernel functor is faithful.* For a non-zero-divisor {lean}`w`, two morphisms of
$`\operatorname{HMF}(S,w)` with the same stable cokernel are equal. -/
theorem quotientGorensteinProjectiveStableCokernel_faithful (hw : w ∈ nonZeroDivisors S) :
    (quotientGorensteinProjectiveStableCokernel hw).Faithful := by
  refine Functor.faithful_of_comp_essSurj _ (nullHomotopic (S := S) (w := w)).quotientFunctor
    fun X Y f g hfg ↦ ?_
  obtain ⟨f, rfl⟩ := (nullHomotopic (S := S) (w := w)).quotientFunctor.map_surjective f
  obtain ⟨g, rfl⟩ := (nullHomotopic (S := S) (w := w)).quotientFunctor.map_surjective g
  rw [MorphismIdeal.quotientFunctor_map_eq_iff,
    ← quotientGorensteinProjectiveCokernel_map_mem_projectiveStableIdeal_iff hw, Functor.map_sub,
    ← MorphismIdeal.quotientFunctor_map_eq_iff]
  -- The composite with the quotient functor is only propositionally the cokernel followed by
  -- the stable quotient, so generalize it before substituting.
  have key : ∀ Φ : MatrixFactorization S w ⥤ _,
      Φ = (nullHomotopic (S := S) (w := w)).quotientFunctor ⋙
        quotientGorensteinProjectiveStableCokernel hw → Φ.map f = Φ.map g := by
    rintro _ rfl
    exact hfg
  exact key _ (quotientFunctor_comp_quotientGorensteinProjectiveStableCokernel hw).symm

/-- *The stable cokernel functor is fully faithful.* For a non-zero-divisor {lean}`w` of a
commutative ring {lean}`S`, the functor
$`\operatorname{HMF}(S,w) \to \operatorname{stable}(\operatorname{Gproj}\text{-}S/(w))` sending a
finite-projective matrix factorization to the cokernel of its reduction modulo {lean}`w` is fully
faithful. -/
def fullyFaithfulQuotientGorensteinProjectiveStableCokernel (hw : w ∈ nonZeroDivisors S) :
    (quotientGorensteinProjectiveStableCokernel hw).FullyFaithful :=
  haveI := quotientGorensteinProjectiveStableCokernel_full hw
  haveI := quotientGorensteinProjectiveStableCokernel_faithful hw
  .ofFullyFaithful _

end HomotopyCategory

end TauCeti.MatrixFactorization
