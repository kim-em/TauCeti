/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Range
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import Mathlib.CategoryTheory.Monoidal.Functor
public import Mathlib.CategoryTheory.Monoidal.Linear
public import TauCeti.CategoryTheory.Monoidal.Preadditive
public import TauCeti.CategoryTheory.Monoidal.Scalar
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Derivations of a monoidal functor

Let $`F : C \to D` be a lax monoidal functor into an $`R`-linear monoidal category with
$`R`-bilinear tensor product. A _derivation_ of $`F` is a natural endomorphism
$`\theta : F \longrightarrow F` satisfying the Leibniz rule with respect to the tensorator $`\mu` of
$`F`:

$`\mu(X, Y) \gg \theta_{X \otimes Y} = (\theta_X \triangleright F(Y) + F(X) \triangleleft \theta_Y) \gg \mu(X, Y)`.

The derivations form an $`R`-submodule {forward}`CategoryTheory.Functor.derivations` applied to $`R`
and $`F` of $`F \longrightarrow F`. The Leibniz rule is the linearization of the condition
$`\mu X Y \gg \eta_{X \otimes Y} = (\eta_X \otimes \eta_Y) \gg \mu X Y` for a natural transformation
to be monoidal: for $`\eta = 𝟙 + \varepsilon \cdot \theta` with $`\varepsilon^2 = 0` it is the
coefficient of $`\varepsilon`.

Every endomorphism $`f` of the tensor unit gives an _inner derivation_
{forward}`CategoryTheory.Functor.innerDerivation` applied to $`R`, $`F` and $`f`, whose component at
$`X` is the difference of the right and left actions of $`f` on $`F(X)`:

$`(\rho_{F(X)})^{-1} \gg F(X) \triangleleft f \gg \rho_{F(X)} - (\lambda_{F(X)})^{-1} \gg f \triangleright F(X) \gg \lambda_{F(X)}`.

The inner derivation of $`f` vanishes exactly when $`f` acts in the same way on the left and on the
right of every $`F(X)`, that is when $`f` is central at every $`F(X)` in the sense of
{name}`TauCeti.CirclesCommuteAt` ({forward}`CategoryTheory.Functor.innerDerivation_eq_zero_iff`). So
every inner derivation vanishes when every endomorphism of $`𝟙_D` is a scalar, for instance when
$`D` is linear over an algebraically closed field with simple unit and finite-dimensional
endomorphisms of the unit
({name (scope := "TauCeti.CategoryTheory.Preadditive.Schur")}`TauCeti.bijective_algebraMap_end_of_simple`),
and also when $`D` is braided. Derivations modulo inner derivations are the first Davydov–Yetter
cohomology of $`F` with trivial coefficients.

## Main declarations

* {forward}`CategoryTheory.Functor.derivations`: the $`R`-module of derivations of a lax monoidal
  functor, with membership criterion {forward}`CategoryTheory.Functor.mem_derivations_iff`;
* {forward}`CategoryTheory.Functor.innerDerivation`: the $`R`-linear map from endomorphisms of the
  tensor unit to derivations, with components
  {forward}`CategoryTheory.Functor.innerDerivation_apply_app`;
* {forward}`CategoryTheory.Functor.range_innerDerivation_eq_bot`: there are no nonzero inner
  derivations when every endomorphism of the tensor unit is a scalar.

## References

* A. M. Gainutdinov, J. Haferkamp, C. Schweigert, *Davydov–Yetter cohomology, comonads and
  Ocneanu rigidity*, Adv. Math. 414 (2023), arXiv:1910.06094, Remark 3.7.
-/

public section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal TauCeti

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [Preadditive D] [MonoidalPreadditive D]

section

variable (R : Type*) [Semiring R] [CategoryTheory.Linear R D] [MonoidalLinear R D]
  (F : C ⥤ D) [F.LaxMonoidal]

/-- The derivations of a lax monoidal functor {lean}`F`: the natural endomorphisms $`\theta` of
{lean}`F` satisfying the Leibniz rule
$`\mu(X, Y) \gg \theta_{X \otimes Y} = (\theta_X \triangleright F(Y) + F(X) \triangleleft \theta_Y) \gg \mu(X, Y)`.
-/
def derivations : Submodule R (F ⟶ F) where
  carrier := {θ | ∀ X Y : C,
    μ F X Y ≫ θ.app (X ⊗ Y) = (θ.app X ▷ F.obj Y + F.obj X ◁ θ.app Y) ≫ μ F X Y}
  add_mem' {θ θ'} hθ hθ' X Y := by
    simp only [Set.mem_ofPred_eq] at hθ hθ' ⊢
    simp only [NatTrans.app_add, Preadditive.comp_add, hθ, hθ',
      MonoidalPreadditive.add_whiskerRight, MonoidalPreadditive.whiskerLeft_add,
      Preadditive.add_comp]
    abel
  zero_mem' X Y := by simp
  smul_mem' r θ hθ X Y := by
    simp only [Set.mem_ofPred_eq] at hθ ⊢
    simp only [NatTrans.app_smul, Linear.comp_smul, hθ, MonoidalLinear.smul_whiskerRight,
      MonoidalLinear.whiskerLeft_smul, ← smul_add, Linear.smul_comp]

variable {R F} in
@[simp]
theorem mem_derivations_iff {θ : F ⟶ F} :
    θ ∈ F.derivations R ↔ ∀ X Y : C,
      μ F X Y ≫ θ.app (X ⊗ Y) = (θ.app X ▷ F.obj Y + F.obj X ◁ θ.app Y) ≫ μ F X Y :=
  Iff.rfl

/-- The natural endomorphism of {lean}`F` by which an endomorphism {lean}`f` of the tensor unit acts
on the right minus the one by which it acts on the left. -/
private def innerDerivationNatTrans (f : 𝟙_ D ⟶ 𝟙_ D) : F ⟶ F where
  app X := (ρ_ (F.obj X)).inv ≫ F.obj X ◁ f ≫ (ρ_ (F.obj X)).hom -
    (λ_ (F.obj X)).inv ≫ f ▷ F.obj X ≫ (λ_ (F.obj X)).hom
  naturality X Y g := by
    simp only [Preadditive.comp_sub, Preadditive.sub_comp, Category.assoc,
      rightUnitor_inv_naturality_assoc, leftUnitor_inv_naturality_assoc, whisker_exchange_assoc,
      leftUnitor_naturality]
    rw [← whisker_exchange_assoc, rightUnitor_naturality]

private theorem innerDerivationNatTrans_mem (f : 𝟙_ D ⟶ 𝟙_ D) :
    innerDerivationNatTrans F f ∈ F.derivations R := by
  intro X Y
  -- The right action of `f` on `F X`, whiskered by `F Y`, is the left action of `f` on `F Y`,
  -- whiskered by `F X`; these two terms cancel.
  have h : ((ρ_ (F.obj X)).inv ≫ F.obj X ◁ f ≫ (ρ_ (F.obj X)).hom) ▷ F.obj Y =
      F.obj X ◁ ((λ_ (F.obj Y)).inv ≫ f ▷ F.obj Y ≫ (λ_ (F.obj Y)).hom) := by
    monoidal
  have hl : μ F X Y ≫ (λ_ (F.obj (X ⊗ Y))).inv ≫ f ▷ F.obj (X ⊗ Y) ≫ (λ_ (F.obj (X ⊗ Y))).hom =
      ((λ_ (F.obj X)).inv ≫ f ▷ F.obj X ≫ (λ_ (F.obj X)).hom) ▷ F.obj Y ≫ μ F X Y := by
    rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, leftUnitor_naturality]
    monoidal
  have hr : μ F X Y ≫ (ρ_ (F.obj (X ⊗ Y))).inv ≫ F.obj (X ⊗ Y) ◁ f ≫ (ρ_ (F.obj (X ⊗ Y))).hom =
      F.obj X ◁ ((ρ_ (F.obj Y)).inv ≫ F.obj Y ◁ f ≫ (ρ_ (F.obj Y)).hom) ≫ μ F X Y := by
    rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, rightUnitor_naturality]
    monoidal
  simp only [innerDerivationNatTrans, Preadditive.comp_sub, hl, hr,
    sub_whiskerRight, whiskerLeft_sub, h, Preadditive.add_comp, Preadditive.sub_comp]
  abel

/-- The inner derivation of {lean}`F` given by an endomorphism $`f` of the tensor unit: its
component at $`X` is the right action of $`f` on $`F(X)` minus its left action. -/
def innerDerivation : (𝟙_ D ⟶ 𝟙_ D) →ₗ[R] F.derivations R where
  toFun f := ⟨innerDerivationNatTrans F f, innerDerivationNatTrans_mem R F f⟩
  map_add' f g := by
    ext X
    simp only [innerDerivationNatTrans, AddMemClass.mk_add_mk, NatTrans.app_add,
      MonoidalPreadditive.whiskerLeft_add, MonoidalPreadditive.add_whiskerRight,
      Preadditive.add_comp, Preadditive.comp_add]
    abel
  map_smul' r f := by
    ext X
    simp [innerDerivationNatTrans, smul_sub]

@[simp]
theorem innerDerivation_apply_app (f : 𝟙_ D ⟶ 𝟙_ D) (X : C) :
    (innerDerivation R F f : F ⟶ F).app X =
      (ρ_ (F.obj X)).inv ≫ F.obj X ◁ f ≫ (ρ_ (F.obj X)).hom -
        (λ_ (F.obj X)).inv ≫ f ▷ F.obj X ≫ (λ_ (F.obj X)).hom :=
  (rfl)

/-- The inner derivation of {lean}`f` vanishes if and only if {lean}`f` acts in the same way on the
right and on the left of every value of {lean}`F`. -/
theorem innerDerivation_eq_zero_iff (f : 𝟙_ D ⟶ 𝟙_ D) :
    innerDerivation R F f = 0 ↔ ∀ X : C, CirclesCommuteAt f (F.obj X) := by
  rw [Subtype.ext_iff, ZeroMemClass.coe_zero, NatTrans.ext_iff, funext_iff]
  refine forall_congr' fun X ↦ ?_
  rw [innerDerivation_apply_app, NatTrans.app_zero, sub_eq_zero, circlesCommuteAt_iff]

/-- The inner derivation of the identity of the tensor unit vanishes. -/
@[simp]
theorem innerDerivation_id : innerDerivation R F (𝟙 (𝟙_ D)) = 0 :=
  (innerDerivation_eq_zero_iff R F _).2 fun _ ↦ circlesCommuteAt_id _

end

/-- When every endomorphism of the tensor unit is a scalar, every inner derivation vanishes. -/
theorem range_innerDerivation_eq_bot (R : Type*) [CommSemiring R] [CategoryTheory.Linear R D]
    [MonoidalLinear R D] (F : C ⥤ D) [F.LaxMonoidal]
    (h : Function.Surjective (algebraMap R (End (𝟙_ D)))) :
    LinearMap.range (innerDerivation R F) = ⊥ :=
  LinearMap.range_eq_bot.2 <| LinearMap.ext fun f ↦ (innerDerivation_eq_zero_iff R F f).2 fun _ ↦
    (circlesCommuteAt_iff _ _).2
      (leftUnitor_inv_scalar_whiskerRight_leftUnitor_hom_of_surjective h f _).symm

end CategoryTheory.Functor
