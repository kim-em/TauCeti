/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.LinearMap.Range
public import TauCeti.Algebra.Category.GradedModuleCat.CartanMap.Ideal
public import TauCeti.Algebra.Category.GradedModuleCat.Idempotent.Induction
public import TauCeti.Algebra.Category.GradedModuleCat.CartanMap.HomCoordinate
import TauCeti.CategoryTheory.Adjunction.Linear
import scripts.DocRoles

set_option doc.verso true

/-!
# Graded induction on $`K_0^{\mathrm{gr}}(\operatorname{proj})`

Let $`A` and $`B` be graded $`k`-algebras, $`e` an idempotent of $`B` of degree zero, and $`\varphi`
(a $`k`-algebra map from $`A` to $`eBe`) a degree-preserving homomorphism into the graded corner.
Graded induction $`N \mapsto Be \otimes_A N` ({name}`IsIdempotentElem.gradedInductionFunctor`) sends
finitely generated graded projective $`A`-modules to finitely generated graded projective
$`B`-modules. Every conflation of finite graded projectives splits, and induction is additive and
commutes with the grading shift, so it induces a $`\mathbb{Z}[q,q^{-1}]`-linear map

```
K₀^gr(proj A) → K₀^gr(proj B),   [P] ↦ [Be ⊗_A P].
```

On the graded projective $`Af` of an idempotent $`f` of degree zero it is
$`[Af] \mapsto [B \varphi(f)]`
({forward}`IsIdempotentElem.gradedFiniteProjectiveModulesK0Induction_gradedIdempotentProjective`),
since $`Be \otimes_A Af \cong B \varphi(f)` as graded modules
({name}`IsIdempotentElem.gradedInductionSpanSingletonIso`).

For $`e = 1` and a graded algebra map $`f : A \to B`, read in the corner of $`B` at $`1`
({name}`GradedAlgHom.toCornerOne`), this is graded extension of scalars on projective $`K_0`,
$`[P] \mapsto [B \otimes_A P]` ({forward}`GradedAlgHom.gradedFiniteProjectiveModulesK0Extend`), the
graded counterpart of
{name (scope := "TauCeti.Algebra.Category.ModuleCat.CartanMap.ExtendScalars")}`RingHom.finiteProjectiveModulesK0Extend`;
it sends $`[Ae]` to $`[B f(e)]`. No field, finiteness or flatness hypothesis is used. The algebras
$`A` and $`B` lie in one universe, that of the modules whose classes are taken.

Over a field, graded Frobenius reciprocity
$`\operatorname{Hom}(Be \otimes_A P, N) \cong \operatorname{Hom}(P, eN)` reads on classes as an
adjunction: pairing $`[Be \otimes_A P]` with a finite-dimensional graded $`B`-module $`N` by graded
Hom dimensions ({name}`TauCeti.gradedHomShiftCoordinate`) is pairing $`[P]` with $`eN`, a graded
$`A`-module through $`\varphi`.

## Main definitions

* {forward}`IsIdempotentElem.gradedFiniteProjectiveModulesInduction`: graded induction on finite
  graded projectives.
* {forward}`IsIdempotentElem.gradedConflationExactGradedFiniteProjectiveModulesInduction`: it is
  graded conflation-exact.
* {forward}`IsIdempotentElem.gradedFiniteProjectiveModulesK0Induction`: the induced map of graded
  Grothendieck groups.
* {forward}`GradedAlgHom.gradedFiniteProjectiveModulesK0Extend`: graded extension of scalars on
  $`K_0^{\mathrm{gr}}(\operatorname{proj})` along a graded algebra map.

## Main results

* {forward}`IsIdempotentElem.gradedFiniteProjectiveModulesK0Induction_gradedIdempotentProjective`:
  $`[Af] \mapsto [B \varphi(f)]`.
* {forward}`IsIdempotentElem.gradedHomShiftCoordinate_gradedFiniteProjectiveModulesK0Induction`:
  Frobenius reciprocity on graded Hom dimensions.
* {forward}`GradedAlgHom.gradedFiniteProjectiveModulesK0Extend_gradedIdempotentProjective`:
  $`[Ae] \mapsto [B f(e)]`.
* {forward}`GradedAlgHom.gradedFiniteProjectiveModulesK0Extend_surjective_of_span`: surjectivity
  from spanning by images of degree-zero idempotent projectives.

## References

* C. A. Weibel, _The K-book_, Chapter II, §2, for the functoriality of $`K_0` by extension of
  scalars.
* M. Khovanov and A. Lauda, _A diagrammatic approach to categorification of quantum groups I_,
  §2.6, for induction along non-unital embeddings and its effect on idempotent projectives.
-/

public section

noncomputable section

namespace IsIdempotentElem

open CategoryTheory TauCeti TauCeti.GradedModuleCat

universe uk uA

variable {k : Type uk} {A : Type uA} {B : Type uA} [CommRing k] [Ring A] [Ring B]
  [Algebra k A] [Algebra k B] {𝒜 : ℤ → Submodule k A} {ℬ : ℤ → Submodule k B}
  [GradedAlgebra 𝒜] [GradedAlgebra ℬ]
  {e : B} (he : IsIdempotentElem e) (he₀ : e ∈ ℬ 0)
  (φ : A →ₐ[k] he.Corner) (hφ : ∀ ⦃i : ℤ⦄ ⦃a : A⦄, a ∈ 𝒜 i → φ a ∈ he.grading ℬ i)

attribute [local instance] Induction.baseModule Induction.baseModule_isScalarTower

/-! ### Induction on finite graded projectives -/

/-- *Graded induction on finite graded projectives*: $`Be \otimes_A P` is finitely generated and
projective over {lean}`B` when $`P` is over {lean}`A`. Exposed so its morphism computation rules can
identify the induced objects with the underlying tensor modules. -/
@[expose]
def gradedFiniteProjectiveModulesInduction :
    (gradedFiniteProjectiveModules 𝒜).FullSubcategory ⥤
      (gradedFiniteProjectiveModules ℬ).FullSubcategory :=
  (gradedFiniteProjectiveModules ℬ).lift
    ((gradedFiniteProjectiveModules 𝒜).ι ⋙
      he.gradedInductionFunctor.{uA} he₀ φ hφ)
    fun X ↦
      have : Module.Finite A X.obj := (gradedFiniteProjectiveModules_iff.1 X.property).1
      have : Module.Projective A X.obj := (gradedFiniteProjectiveModules_iff.1 X.property).2
      gradedFiniteProjectiveModules_iff.2
        ⟨inferInstanceAs (Module.Finite B (he.Induction (RingHomClass.toRingHom φ) X.obj)),
        inferInstanceAs (Module.Projective B (he.Induction (RingHomClass.toRingHom φ) X.obj))⟩

@[simp]
theorem gradedFiniteProjectiveModulesInduction_obj_obj
    (X : (gradedFiniteProjectiveModules 𝒜).FullSubcategory) :
    ((he.gradedFiniteProjectiveModulesInduction he₀ φ hφ).obj X).obj =
      he.gradedInductionObj he₀ φ hφ X.obj :=
  (rfl)

/-- The underlying map of restricted induction is the graded induction map.
This is not a simp lemma, so pure-tensor simplification can use the next lemma. -/
theorem gradedFiniteProjectiveModulesInduction_map_hom
    {X Y : (gradedFiniteProjectiveModules 𝒜).FullSubcategory} (g : X ⟶ Y) :
    ((he.gradedFiniteProjectiveModulesInduction he₀ φ hφ).map g).hom =
      (he.gradedInductionFunctor he₀ φ hφ).map g.hom := rfl

/-- Restricted induction sends $`b \otimes x` to $`b \otimes g x`. -/
@[simp]
theorem gradedFiniteProjectiveModulesInduction_map_hom_tmul
    {X Y : (gradedFiniteProjectiveModules 𝒜).FullSubcategory} (g : X ⟶ Y)
    (b : B) (x : X.obj) :
    ((he.gradedFiniteProjectiveModulesInduction he₀ φ hφ).map g).hom.hom
        (Induction.tmul he (RingHomClass.toRingHom φ) b x) =
      Induction.tmul he (RingHomClass.toRingHom φ) b (g.hom.hom x) :=
  he.gradedInductionFunctor_map_hom_tmul he₀ φ hφ g.hom b x

instance : (he.gradedFiniteProjectiveModulesInduction he₀ φ hφ).Additive := by
  dsimp only [gradedFiniteProjectiveModulesInduction]
  infer_instance

/-- *Graded induction is graded conflation-exact on finite graded projectives.* Conflations of
finite graded projectives split, so the additive induction functor preserves them, and it
commutes with the grading shift ({name}`IsIdempotentElem.gradedInductionShiftIso`). -/
def gradedConflationExactGradedFiniteProjectiveModulesInduction :
    GradedConflationExact (gradedFiniteProjectiveModulesExactStructure 𝒜)
      (gradedFiniteProjectiveModulesExactStructure ℬ)
      (he.gradedFiniteProjectiveModulesInduction he₀ φ hφ) where
  isConflationExact := by
    rw [gradedFiniteProjectiveModulesExactStructure_eq_split,
      gradedFiniteProjectiveModulesExactStructure_eq_split]
    exact ExactStructure.isConflationExact_split _
  commShift :=
    (gradedFiniteProjectiveModules ℬ).fullyFaithfulι.whiskeringRight _ |>.preimageIso <|
      (CatCommSq.hComp' ⟨gradedFiniteProjectiveModulesExactStructureShiftFunctorCompιIso (𝒜 := 𝒜)⟩
          ⟨(gradedFiniteProjectiveModules ℬ).liftCompιIso _ _⟩).iso ≪≫
      Functor.isoWhiskerLeft _ (he.gradedInductionShiftIso he₀ φ hφ 1) ≪≫
      (CatCommSq.vComp' ⟨((gradedFiniteProjectiveModules ℬ).liftCompιIso _ _).symm⟩
          ⟨(gradedFiniteProjectiveModulesExactStructureShiftFunctorCompιIso (𝒜 := ℬ)).symm⟩).iso

/-- The shift comparison of restricted induction is the ambient induction comparison,
transported along the restricted-shift comparisons. -/
@[simp]
theorem gradedConflationExactGradedFiniteProjectiveModulesInduction_commShift_hom_app_hom
    (X : (gradedFiniteProjectiveModules 𝒜).FullSubcategory) :
    ((he.gradedConflationExactGradedFiniteProjectiveModulesInduction he₀ φ hφ).commShift.hom.app
      X).hom =
      (he.gradedInductionFunctor he₀ φ hφ).map
        ((gradedFiniteProjectiveModulesExactStructureShiftFunctorCompιIso (𝒜 := 𝒜)).hom.app X) ≫
      (he.gradedInductionShiftIso he₀ φ hφ 1).hom.app X.obj ≫
      (gradedFiniteProjectiveModulesExactStructureShiftFunctorCompιIso (𝒜 := ℬ)).inv.app
        ((he.gradedFiniteProjectiveModulesInduction he₀ φ hφ).obj X) := by
  rfl

/-- The inverse shift comparison of restricted induction is the inverse ambient comparison,
transported along the restricted-shift comparisons. -/
@[simp]
theorem gradedConflationExactGradedFiniteProjectiveModulesInduction_commShift_inv_app_hom
    (X : (gradedFiniteProjectiveModules 𝒜).FullSubcategory) :
    ((he.gradedConflationExactGradedFiniteProjectiveModulesInduction he₀ φ hφ).commShift.inv.app
      X).hom =
      (gradedFiniteProjectiveModulesExactStructureShiftFunctorCompιIso (𝒜 := ℬ)).hom.app
        ((he.gradedFiniteProjectiveModulesInduction he₀ φ hφ).obj X) ≫
      (he.gradedInductionShiftIso he₀ φ hφ 1).inv.app X.obj ≫
      (he.gradedInductionFunctor he₀ φ hφ).map
        ((gradedFiniteProjectiveModulesExactStructureShiftFunctorCompιIso (𝒜 := 𝒜)).inv.app X) := by
  rfl

/-- *Graded induction on $`K_0^{\mathrm{gr}}(\operatorname{proj})`*: the
$`\mathbb{Z}[q,q^{-1}]`-linear map
$`K_0^{\mathrm{gr}}(\operatorname{proj} A) \to K_0^{\mathrm{gr}}(\operatorname{proj} B)`,
$`[P] \mapsto [Be \otimes_A P]`. -/
def gradedFiniteProjectiveModulesK0Induction :
    LaurentK0.{uA} (gradedFiniteProjectiveModulesExactStructure 𝒜) →ₗ[LaurentPolynomial ℤ]
      LaurentK0.{uA} (gradedFiniteProjectiveModulesExactStructure ℬ) :=
  LaurentK0.map.{uA, uA} (he.gradedConflationExactGradedFiniteProjectiveModulesInduction he₀ φ hφ)

/-- Graded induction sends the class of $`P` to the class of $`Be \otimes_A P`. -/
@[simp]
theorem gradedFiniteProjectiveModulesK0Induction_of
    (X : (gradedFiniteProjectiveModules 𝒜).FullSubcategory) :
    he.gradedFiniteProjectiveModulesK0Induction he₀ φ hφ
        (LaurentK0.of.{uA} (gradedFiniteProjectiveModulesExactStructure 𝒜) X) =
      LaurentK0.of.{uA} (gradedFiniteProjectiveModulesExactStructure ℬ)
        ((he.gradedFiniteProjectiveModulesInduction he₀ φ hφ).obj X) :=
  LaurentK0.map_of.{uA, uA} _ X

/-- *Graded induction of $`[Af]` is $`[B \varphi(f)]`*, for an idempotent {lean}`f` of degree zero.
-/
@[simp↓]
theorem gradedFiniteProjectiveModulesK0Induction_gradedIdempotentProjective {f : A}
    (hf : IsIdempotentElem f) (hf₀ : f ∈ 𝒜 0) :
    he.gradedFiniteProjectiveModulesK0Induction he₀ φ hφ
        (LaurentK0.of.{uA} (gradedFiniteProjectiveModulesExactStructure 𝒜)
          (gradedIdempotentProjective hf hf₀)) =
      LaurentK0.of.{uA} (gradedFiniteProjectiveModulesExactStructure ℬ)
        (gradedIdempotentProjective (Corner.isIdempotentElem_val (hf.map φ))
          ((he.mem_grading_iff ℬ 0 _).1 (hφ hf₀))) := by
  rw [gradedFiniteProjectiveModulesK0Induction_of]
  exact LaurentK0.of_congr _ ((gradedFiniteProjectiveModules ℬ).isoMk
    (he.gradedInductionSpanSingletonIso he₀ φ hφ hf hf₀ rfl))

end IsIdempotentElem

/-! ### Frobenius reciprocity on graded Hom dimensions -/

namespace IsIdempotentElem

open CategoryTheory TauCeti TauCeti.GradedModuleCat

universe uk uA

variable {k : Type uk} {A : Type uA} {B : Type uA} [Field k] [Ring A] [Ring B]
  [Algebra k A] [Algebra k B] {𝒜 : ℤ → Submodule k A} {ℬ : ℤ → Submodule k B}
  [GradedAlgebra 𝒜] [GradedAlgebra ℬ]
  {e : B} (he : IsIdempotentElem e) (he₀ : e ∈ ℬ 0)
  (φ : A →ₐ[k] he.Corner) (hφ : ∀ ⦃i : ℤ⦄ ⦃a : A⦄, a ∈ 𝒜 i → φ a ∈ he.grading ℬ i)

/-- *Frobenius reciprocity on graded Hom dimensions*: for a finite-dimensional graded
{lean}`B`-module {lean}`N` and a class {lean}`x` of finite graded projective {lean}`A`-modules,
$`\sum_j \dim_k \operatorname{Hom}(Be \otimes_A P, N\{j\}) q^j = \sum_j \dim_k \operatorname{Hom}(P, (eN)\{j\}) q^j`
with $`[P] = x`, where $`eN` is a graded {lean}`A`-module through {lean}`φ`. Read through the
q-antilinear pairing of projective classes with modules, this says that graded induction on
$`K_0^{\mathrm{gr}}(\operatorname{proj})` is adjoint to graded restriction. -/
theorem gradedHomShiftCoordinate_gradedFiniteProjectiveModulesK0Induction
    (N : GradedModuleCat.{uA} ℬ) [Module.Finite k N]
    (x : LaurentK0.{uA} (gradedFiniteProjectiveModulesExactStructure 𝒜)) :
    gradedHomShiftCoordinate N (he.gradedFiniteProjectiveModulesK0Induction he₀ φ hφ x) =
      gradedHomShiftCoordinate
        ((restrictScalars φ hφ).obj ((he.gradedCornerFunctor he₀).obj N)) x := by
  rw [← LinearMap.comp_apply]
  refine LinearMap.congr_fun (LaurentK0.hom_ext _ fun P ↦ ?_) x
  rw [LinearMap.comp_apply, gradedFiniteProjectiveModulesK0Induction_of,
    gradedHomShiftCoordinate_of, gradedHomShiftCoordinate_of]
  exact gradedDimension_equiv _ fun j ↦
    ((he.gradedInductionAdjunction he₀ φ hφ).homLinearEquiv k P.obj (N.shiftObj j)).trans <|
      Linear.homCongr k (Iso.refl P.obj) <|
        (restrictScalars φ hφ).mapIso ((he.gradedCornerShiftIso he₀ j).app N) ≪≫
          (restrictScalarsShiftIso φ hφ j).app ((he.gradedCornerFunctor he₀).obj N)

end IsIdempotentElem

/-! ### Extension of scalars along a graded algebra map -/

namespace GradedAlgHom

open CategoryTheory TauCeti

universe uk uA

variable {k : Type uk} {A : Type uA} {B : Type uA} [CommRing k] [Ring A] [Ring B]
  [Algebra k A] [Algebra k B] {𝒜 : ℤ → Submodule k A} {ℬ : ℤ → Submodule k B}
  [GradedAlgebra 𝒜] [GradedAlgebra ℬ] (f : 𝒜 →ₐᵍ[k] ℬ)

/-- *Graded extension of scalars on $`K_0^{\mathrm{gr}}(\operatorname{proj})`* along a graded
algebra map $`f : A \to B`: the $`\mathbb{Z}[q,q^{-1}]`-linear map
$`K_0^{\mathrm{gr}}(\operatorname{proj} A) \to K_0^{\mathrm{gr}}(\operatorname{proj} B)`,
$`[P] \mapsto [B \otimes_A P]`. It is the graded counterpart of
{name (scope := "TauCeti.Algebra.Category.ModuleCat.CartanMap.ExtendScalars")}`RingHom.finiteProjectiveModulesK0Extend`.
-/
def gradedFiniteProjectiveModulesK0Extend :
    LaurentK0.{uA} (gradedFiniteProjectiveModulesExactStructure 𝒜) →ₗ[LaurentPolynomial ℤ]
      LaurentK0.{uA} (gradedFiniteProjectiveModulesExactStructure ℬ) :=
  IsIdempotentElem.one.gradedFiniteProjectiveModulesK0Induction (SetLike.one_mem_graded ℬ)
    f.toCornerOne f.toCornerOne_mem_grading

/-- Graded extension of scalars sends the class of $`P` to the class of $`B \otimes_A P`, the graded
module induced along {name}`GradedAlgHom.toCornerOne`. -/
@[simp]
theorem gradedFiniteProjectiveModulesK0Extend_of
    (X : (gradedFiniteProjectiveModules 𝒜).FullSubcategory) :
    f.gradedFiniteProjectiveModulesK0Extend
        (LaurentK0.of.{uA} (gradedFiniteProjectiveModulesExactStructure 𝒜) X) =
      LaurentK0.of.{uA} (gradedFiniteProjectiveModulesExactStructure ℬ)
        ((IsIdempotentElem.one.gradedFiniteProjectiveModulesInduction (SetLike.one_mem_graded ℬ)
          f.toCornerOne f.toCornerOne_mem_grading).obj X) :=
  IsIdempotentElem.gradedFiniteProjectiveModulesK0Induction_of _ _ _ _ X

/-- *Graded extension of scalars sends $`[Ae]` to $`[B f(e)]`*, for an idempotent {lean}`e` of
degree zero. -/
@[simp↓]
theorem gradedFiniteProjectiveModulesK0Extend_gradedIdempotentProjective {e : A}
    (he : IsIdempotentElem e) (he₀ : e ∈ 𝒜 0) :
    f.gradedFiniteProjectiveModulesK0Extend
        (LaurentK0.of.{uA} (gradedFiniteProjectiveModulesExactStructure 𝒜)
          (gradedIdempotentProjective he he₀)) =
      LaurentK0.of.{uA} (gradedFiniteProjectiveModulesExactStructure ℬ)
        (gradedIdempotentProjective (he.map f) (f.map_mem he₀)) := by
  rw [gradedFiniteProjectiveModulesK0Extend,
    IsIdempotentElem.gradedFiniteProjectiveModulesK0Induction_gradedIdempotentProjective]
  congr 2
  exact f.val_toCornerOne_apply e

/-- Graded extension of scalars is surjective if the images of degree-zero idempotent
projectives span the target Grothendieck group. -/
theorem gradedFiniteProjectiveModulesK0Extend_surjective_of_span
    (hspan : Submodule.span (LaurentPolynomial ℤ)
      (Set.range fun a : {a : A // a ∈ 𝒜 0 ∧ IsIdempotentElem a} =>
        LaurentK0.of.{uA} (gradedFiniteProjectiveModulesExactStructure ℬ)
          (gradedIdempotentProjective (a.property.2.map f) (f.map_mem a.property.1))) = ⊤) :
    Function.Surjective f.gradedFiniteProjectiveModulesK0Extend := by
  refine LinearMap.surjective_of_span_range_eq_top _ hspan fun a ↦ ?_
  exact ⟨_, f.gradedFiniteProjectiveModulesK0Extend_gradedIdempotentProjective
    a.property.2 a.property.1⟩

end GradedAlgHom
