/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import TauCeti.Algebra.Category.ModuleCat.AuslanderReiten.Defect.Basic
public import TauCeti.Algebra.Category.ModuleCat.AuslanderReiten.MatlisDualTranspose
public import TauCeti.Algebra.Module.AuslanderReiten.Defect.Formula
public import TauCeti.Algebra.Module.Projective.FinitePresentation
public import TauCeti.CategoryTheory.Exact.Abelian
public import TauCeti.CategoryTheory.Exact.YonedaExt.Injective
public import TauCeti.CategoryTheory.Exact.YonedaExt.LocalDuality
import scripts.DocRoles

set_option doc.verso true

/-!
# The Auslander–Reiten formula

Let $`R` be a commutative ring, $`A` an $`R`-algebra, $`E` an injective $`R`-module and
$`D = \operatorname{Hom}_R(-, E)`. For an $`A`-module $`X` with a presentation
$`P_1 \to P_0 \to X \to 0` by finitely generated projectives, write
$`\tau X = D \operatorname{Tr} X` for the dual of its transpose. The *Auslander–Reiten formula* says
that for every $`A`-module $`N`,

$`D \operatorname{Ext}^1_A(X, N) \cong \operatorname{Hom}_A(N, \tau X)` modulo the maps factoring
through injectives,

naturally in $`N`. The right side is the $`\operatorname{Hom}` space of the quotient of
{name}`ModuleCat` $`A` by the ideal $`\mathcal{I}` of injectively trivial maps, those that extend
across every monomorphism.

We follow Krause's derivation from Auslander's defect formula. Take a short exact sequence
$`N \longrightarrow I \longrightarrow N'` with $`I` injective. Its contravariant defect at $`X`, the
cokernel of $`\operatorname{Hom}(X, I) \to \operatorname{Hom}(X, N')`, is
$`\operatorname{Ext}^1(X, N)`, and its covariant defect at $`\tau X`, the cokernel of
$`\operatorname{Hom}(I, \tau X) \to \operatorname{Hom}(N, \tau X)`, is
$`\operatorname{Hom}(N, \tau X)` modulo $`\mathcal{I}`
({module}`TauCeti.CategoryTheory.Exact.YonedaExt.Injective`). So the defect formula
$`D \delta^*(X) \cong \delta_*(\tau X)` gives
$`D \operatorname{Ext}^1(X, N) \cong (A/\mathcal{I})(N, \tau X)`, natural in the sequence.

The isomorphism is then made canonical. The *Auslander–Reiten form*
$`\operatorname{Ext}^1(X, \tau X) \to E` is the image of the identity of $`\tau X` for one chosen
sequence, and its pairing $`(a, \xi) \mapsto \varphi(a_* \xi)`
({name}`TauCeti.ExactStructure.costablePairing`) is perfect for every $`N`, by naturality applied to
a morphism of sequences extending $`a : N \longrightarrow \tau X`. Thus $`\tau X` represents
$`D \operatorname{Ext}^1(X, -)` on the injectively stable category.

No finiteness of $`R` or $`A` and no minimality of the presentation is needed.

The translate $`\tau X` is {name}`ModuleCat.matlisDualTranspose`, and the identifications of the
defects of $`N \longrightarrow I \longrightarrow N'` are in
{module}`TauCeti.Algebra.Category.ModuleCat.AuslanderReiten.Defect.Basic`.

## Main definitions

* {forward}`ModuleCat.dualExt1EquivCostableHom`:
  $`D \operatorname{Ext}^1(X, N) \cong (A/\mathcal{I})(N, \tau X)` from the defect formula of
  $`N \longrightarrow I \longrightarrow N'`.
* {forward}`ModuleCat.auslanderReitenForm` applied to $`R`, $`E` and $`P`: the Auslander–Reiten form
  $`\operatorname{Ext}^1(X, \tau X) \to E`.
* {forward}`ModuleCat.auslanderReitenFormula` applied to $`R`, $`E`, $`P` and $`N`: *the
  Auslander–Reiten formula* $`(A/\mathcal{I})(N, \tau X) \cong D \operatorname{Ext}^1(X, N)`.

## Main results

* {forward}`ModuleCat.dualExt1EquivCostableHom_naturality`: naturality in the sequence.
* {forward}`ModuleCat.auslanderReitenFormula_naturality`: naturality of the formula in $`N`.
* {forward}`ModuleCat.auslanderReitenFormula_comap`: naturality along a map lifted to the
  presentations of $`X` and $`X'`.
* {forward}`ModuleCat.bijective_costablePairing_auslanderReitenForm`: the pairing of the
  Auslander–Reiten form is perfect.

## References

* H. Krause, _A short proof for Auslander's defect formula_, Linear Algebra Appl. *365* (2003),
  267–270, Corollary.
* M. Auslander, I. Reiten, S. O. Smalø, _Representation Theory of Artin Algebras_, Cambridge
  University Press (1995), Section IV.2, for Artin algebras.
-/

public section

namespace ModuleCat

open CategoryTheory TauCeti TauCeti.ExactStructure LinearMap
open scoped ModuleCat.Algebra

universe u v w

variable (R : Type u) {A : Type v} (E : Type w) [CommRing R] [Ring A] [Algebra R A]
  [AddCommGroup E] [Module R E] {X : ModuleCat.{max v w} A}
  (P : FiniteProjectivePresentation X)

/-! ### The defect formula as $`D \operatorname{Ext}^1(X, N) \cong (A/\mathcal{I})(N, \tau X)` -/

variable {N N' : ModuleCat.{max v w} A} (e : (ExactStructure.abelian _).Extension N' N)
  (he : (ExactStructure.abelian _).isInjective e.obj)

variable [Module.Injective R E] [Small.{w} R]

/-- *Auslander's defect formula as the Auslander–Reiten formula.* For a short exact sequence
$`N \longrightarrow I \longrightarrow N'` with $`I` injective,
$`D \operatorname{Ext}^1(X, N) \cong (A/\mathcal{I})(N, \tau X)`, where
$`\tau X = D \operatorname{Tr} X`. -/
noncomputable def dualExt1EquivCostableHom :
    ((ExactStructure.abelian _).Ext1 X N →ₗ[R] E) ≃ₗ[R]
      ((ExactStructure.abelian _).injectivelyTrivialIdeal.quotientFunctor.obj N ⟶
        (ExactStructure.abelian _).injectivelyTrivialIdeal.quotientFunctor.obj
          (matlisDualTranspose R E P)) :=
  (contravariantDefectEquivExt1 R e he X).symm.arrowCongr (LinearEquiv.refl R E) ≪≫ₗ
    Function.Exact.dualContravariantDefectEquivCovariantDefect P.exact P.surjective
      e.shortExact.moduleCat_injective_f e.shortExact.moduleCat_surjective_g
      e.function_exact ≪≫ₗ
    covariantDefectEquivCostableHom R (matlisDualTransposeEquiv R E P) e he

/-- The defect formula applied to $`\chi \circ (\delta^*(X) \cong \operatorname{Ext}^1(X, N))`, read
in $`(A/\mathcal{I})(N, \tau X)`. -/
theorem dualExt1EquivCostableHom_apply
    (χ : (ExactStructure.abelian _).Ext1 X N →ₗ[R] E) :
    dualExt1EquivCostableHom R E P e he χ =
      covariantDefectEquivCostableHom R (matlisDualTransposeEquiv R E P) e he
        (Function.Exact.dualContravariantDefectEquivCovariantDefect P.exact P.surjective
          e.shortExact.moduleCat_injective_f e.shortExact.moduleCat_surjective_g
          e.function_exact
          (χ ∘ₗ (contravariantDefectEquivExt1 R e he X).toLinearMap)) :=
  (rfl)

variable {N'' N''' : ModuleCat.{max v w} A}
  (e' : (ExactStructure.abelian _).Extension N''' N'')
  (he' : (ExactStructure.abelian _).isInjective e'.obj)
  {a : N ⟶ N''} {a₂ : e.obj ⟶ e'.obj} {a₃ : N' ⟶ N'''}

/-- *Naturality of $`D \operatorname{Ext}^1(X, N) \cong (A/\mathcal{I})(N, \tau X)`* in the short
exact sequence. For a morphism $`(a, a_2, a_3)` from $`N \longrightarrow I \longrightarrow N'` to
$`N'' \longrightarrow I' \longrightarrow N'''`, both with injective middle terms, the dual of cobase
change along {lean}`a` corresponds to precomposition with {lean}`a`. -/
theorem dualExt1EquivCostableHom_naturality (h₁ : e.f ≫ a₂ = a ≫ e'.f)
    (h₂ : e.g ≫ a₃ = a₂ ≫ e'.g) (χ : (ExactStructure.abelian _).Ext1 X N'' →ₗ[R] E) :
    dualExt1EquivCostableHom R E P e he (χ ∘ₗ Ext1.pushoutLinearMap R a) =
      (ExactStructure.abelian _).injectivelyTrivialIdeal.quotientFunctor.map a ≫
        dualExt1EquivCostableHom R E P e' he' χ := by
  have k₁ : a₂.hom ∘ₗ e.f.hom = e'.f.hom ∘ₗ a.hom := congrArg Hom.hom h₁
  have k₂ : a₃.hom ∘ₗ e.g.hom = e'.g.hom ∘ₗ a₂.hom := congrArg Hom.hom h₂
  have hχ : (χ ∘ₗ Ext1.pushoutLinearMap R a) ∘ₗ
      (contravariantDefectEquivExt1 R e he X).toLinearMap =
        (χ ∘ₗ (contravariantDefectEquivExt1 R e' he' X).toLinearMap) ∘ₗ
          contravariantDefectMap R k₂ X := by
    refine LinearMap.ext fun x ↦ ?_
    obtain ⟨g, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, contravariantDefectEquivExt1_mk,
      Ext1.pushoutLinearMap_apply, contravariantDefectMap_mk]
    rw [← Ext1.pushout_pullback, Ext1.pushout_mk_eq_pullback_mk a₂ h₁ h₂.symm,
      Ext1.pullback_pullback]
    rfl
  rw [dualExt1EquivCostableHom_apply, hχ,
    Function.Exact.dualContravariantDefectEquivCovariantDefect_naturality _ _ _ _ _
      e'.shortExact.moduleCat_injective_f e'.shortExact.moduleCat_surjective_g
      e'.function_exact k₁ k₂,
    dualExt1EquivCostableHom_apply]
  generalize Function.Exact.dualContravariantDefectEquivCovariantDefect P.exact P.surjective
    e'.shortExact.moduleCat_injective_f e'.shortExact.moduleCat_surjective_g
    e'.function_exact
    (χ ∘ₗ (contravariantDefectEquivExt1 R e' he' X).toLinearMap) = y
  induction y using Submodule.Quotient.induction_on with
  | _ u =>
    rw [covariantDefectMap_mk, covariantDefectEquivCostableHom_mk,
      covariantDefectEquivCostableHom_mk, ← Functor.map_comp]
    rfl

/-! ### The Auslander–Reiten formula -/

/-- The *Auslander–Reiten form* $`\operatorname{Ext}^1(X, \tau X) \to E`, where
$`\tau X = D \operatorname{Tr} X`: the linear form corresponding to the identity of $`\tau X` under
$`D \operatorname{Ext}^1(X, \tau X) \cong (A/\mathcal{I})(\tau X, \tau X)`, for a chosen embedding
of $`\tau X` into an injective module. -/
noncomputable def auslanderReitenForm :
    (ExactStructure.abelian _).Ext1 X (matlisDualTranspose R E P) →ₗ[R] E :=
  (dualExt1EquivCostableHom R E P (InjectivePresentation.abelian _).extension
    (InjectivePresentation.abelian _).isInjective_extension_obj).symm (𝟙 _)

private theorem costablePairing_auslanderReitenForm_eq
    {N N' : ModuleCat.{max v w} A} (Q : (ExactStructure.abelian _).Extension N' N)
    (hQ : (ExactStructure.abelian _).isInjective Q.obj) :
    costablePairing (auslanderReitenForm R E P) N =
      (dualExt1EquivCostableHom R E P Q hQ).symm.toLinearMap := by
  let T := (InjectivePresentation.abelian (matlisDualTranspose R E P)).extension
  have hT : (ExactStructure.abelian _).isInjective T.obj :=
    (InjectivePresentation.abelian _).isInjective_extension_obj
  refine LinearMap.ext fun x ↦ ?_
  obtain ⟨a, rfl⟩ :=
    (ExactStructure.abelian _).injectivelyTrivialIdeal.quotientFunctor.map_surjective x
  rw [LinearEquiv.coe_toLinearMap, LinearEquiv.eq_symm_apply]
  -- Extend `a` to a morphism from `N ⟶ I ⟶ N'` to the chosen sequence of `τX`.
  let a₂ := hT.factorThru ((ExactStructure.abelian _).isInflation_f Q.conflation) (a ≫ T.f)
  have h₁ : Q.f ≫ a₂ = a ≫ T.f := isInjective.comp_factorThru _ _ _
  have hk : Q.f ≫ a₂ ≫ T.g = 0 := by rw [reassoc_of% h₁, T.zero, Limits.comp_zero]
  have h₂ := Q.isKernelCokernelPair.g_desc (a₂ ≫ T.g) hk
  have hφ : costablePairing (auslanderReitenForm R E P) N
      ((ExactStructure.abelian _).injectivelyTrivialIdeal.quotientFunctor.map a) =
        auslanderReitenForm R E P ∘ₗ Ext1.pushoutLinearMap R a :=
    LinearMap.ext fun ξ ↦ by simp
  rw [hφ, dualExt1EquivCostableHom_naturality R E P Q hQ T hT h₁ h₂, auslanderReitenForm,
    LinearEquiv.apply_symm_apply, Category.comp_id]

/-- *The Auslander–Reiten formula, as a perfect pairing.* The pairing
$`(A/\mathcal{I})(N, \tau X) \to D \operatorname{Ext}^1(X, N)`,
$`a \mapsto (\xi \mapsto \varphi(a_* \xi))`, of the Auslander–Reiten form $`\varphi` is bijective
for every module {lean}`N`. -/
theorem bijective_costablePairing_auslanderReitenForm (N : ModuleCat.{max v w} A) :
    Function.Bijective (costablePairing (auslanderReitenForm R E P) N) := by
  rw [costablePairing_auslanderReitenForm_eq R E P (InjectivePresentation.abelian N).extension
    (InjectivePresentation.abelian N).isInjective_extension_obj]
  exact LinearEquiv.bijective _

/-- *The Auslander–Reiten formula.* Let {lean}`A` be an algebra over a commutative ring {lean}`R`,
{lean}`E` an injective {lean}`R`-module and $`D = \operatorname{Hom}_R(-, E)`. For a module
{lean}`X` with a presentation {lean}`P` by finitely generated projectives and
$`\tau X = D \operatorname{Tr} X`, for every module {lean}`N`
$`D \operatorname{Ext}^1_A(X, N) \cong \operatorname{Hom}_A(N, \tau X)` modulo the maps factoring
through injectives, naturally in {lean}`N`: a morphism $`a : N \longrightarrow \tau X` corresponds
to $`\xi \mapsto \varphi(a_* \xi)`, for the Auslander–Reiten form $`\varphi`. -/
noncomputable def auslanderReitenFormula (N : ModuleCat.{max v w} A) :
    ((ExactStructure.abelian _).injectivelyTrivialIdeal.quotientFunctor.obj N ⟶
        (ExactStructure.abelian _).injectivelyTrivialIdeal.quotientFunctor.obj
          (matlisDualTranspose R E P)) ≃ₗ[R]
      ((ExactStructure.abelian _).Ext1 X N →ₗ[R] E) :=
  LinearEquiv.ofBijective _ (bijective_costablePairing_auslanderReitenForm R E P N)

/-- The Auslander–Reiten formula is the pairing of the Auslander–Reiten form. -/
@[simp]
theorem auslanderReitenFormula_apply (N : ModuleCat.{max v w} A)
    (x : (ExactStructure.abelian _).injectivelyTrivialIdeal.quotientFunctor.obj N ⟶
      (ExactStructure.abelian _).injectivelyTrivialIdeal.quotientFunctor.obj
        (matlisDualTranspose R E P)) :
    auslanderReitenFormula R E P N x = costablePairing (auslanderReitenForm R E P) N x :=
  (rfl)

/-- The inverse of the Auslander–Reiten pairing is the duality obtained from the defect
formula using any injective copresentation of the coefficient module. -/
theorem auslanderReitenFormula_symm_eq_dualExt1EquivCostableHom
    {N N' : ModuleCat.{max v w} A} (e : (ExactStructure.abelian _).Extension N' N)
    (he : (ExactStructure.abelian _).isInjective e.obj) :
    (auslanderReitenFormula R E P N).symm = dualExt1EquivCostableHom R E P e he := by
  suffices h : auslanderReitenFormula R E P N =
      (dualExt1EquivCostableHom R E P e he).symm by
    rw [h, LinearEquiv.symm_symm]
  ext x : 1
  rw [auslanderReitenFormula_apply, costablePairing_auslanderReitenForm_eq R E P e he,
    LinearEquiv.coe_toLinearMap]

/-- The Auslander–Reiten formula on the class of $`a : N \longrightarrow \tau X` evaluates the
Auslander–Reiten form on cobase changes along {lean}`a`. -/
theorem auslanderReitenFormula_map_apply {N : ModuleCat.{max v w} A}
    (a : N ⟶ matlisDualTranspose R E P) (ξ : (ExactStructure.abelian _).Ext1 X N) :
    auslanderReitenFormula R E P N
        ((ExactStructure.abelian _).injectivelyTrivialIdeal.quotientFunctor.map a) ξ =
      auslanderReitenForm R E P (ξ.pushout a) := by
  simp

/-- *Naturality of the Auslander–Reiten formula in {lean}`N`.* Precomposition with
$`b : N \longrightarrow N''` corresponds to the dual of cobase change along {lean}`b`. -/
theorem auslanderReitenFormula_naturality {N N'' : ModuleCat.{max v w} A} (b : N ⟶ N'')
    (x : (ExactStructure.abelian _).injectivelyTrivialIdeal.quotientFunctor.obj N'' ⟶
      (ExactStructure.abelian _).injectivelyTrivialIdeal.quotientFunctor.obj
        (matlisDualTranspose R E P)) :
    auslanderReitenFormula R E P N
        ((ExactStructure.abelian _).injectivelyTrivialIdeal.quotientFunctor.map b ≫ x) =
      auslanderReitenFormula R E P N'' x ∘ₗ Ext1.pushoutLinearMap R b := by
  obtain ⟨a, rfl⟩ :=
    (ExactStructure.abelian _).injectivelyTrivialIdeal.quotientFunctor.map_surjective x
  ext ξ
  rw [← Functor.map_comp, auslanderReitenFormula_map_apply, LinearMap.comp_apply,
    Ext1.pushoutLinearMap_apply, auslanderReitenFormula_map_apply, Ext1.pushout_pushout]

variable {X' : ModuleCat.{max v w} A} (P' : FiniteProjectivePresentation X')
  {t : X ⟶ X'} {t₀ : P.P₀ →ₗ[A] P'.P₀} {t₁ : P.P₁ →ₗ[A] P'.P₁}

/-- For a morphism lifted to finite projective presentations, the dual of pullback on
$`\operatorname{Ext}^1(-, N)` corresponds to postcomposition with the class of
$`D \operatorname{Tr}(t)`. -/
theorem dualExt1EquivCostableHom_comap {N N' : ModuleCat.{max v w} A}
    (e : (ExactStructure.abelian _).Extension N' N)
    (he : (ExactStructure.abelian _).isInjective e.obj)
    (ht₀ : P'.π ∘ₗ t₀ = t.hom ∘ₗ P.π) (ht₁ : t₀ ∘ₗ P.p = P'.p ∘ₗ t₁)
    (χ : (ExactStructure.abelian _).Ext1 X N →ₗ[R] E) :
    dualExt1EquivCostableHom R E P' e he (χ ∘ₗ Ext1.pullbackLinearMap R t) =
      dualExt1EquivCostableHom R E P e he χ ≫
        (ExactStructure.abelian _).injectivelyTrivialIdeal.quotientFunctor.map
          (matlisDualTransposeMap R E P P' ht₁) := by
  have hχ : (χ ∘ₗ Ext1.pullbackLinearMap R t) ∘ₗ
      (contravariantDefectEquivExt1 R e he X').toLinearMap =
        (χ ∘ₗ (contravariantDefectEquivExt1 R e he X).toLinearMap) ∘ₗ
          contravariantDefectComap R e.g.hom t.hom := by
    simp only [LinearMap.comp_assoc, contravariantDefectEquivExt1_comap R e he t]
  simp only [dualExt1EquivCostableHom_apply, hχ,
    Function.Exact.dualContravariantDefectEquivCovariantDefect_comap P.exact P.surjective
      P'.exact P'.surjective e.shortExact.moduleCat_injective_f e.shortExact.moduleCat_surjective_g
      e.function_exact ht₀ ht₁, matlisDualTransposeMap_eq]
  exact covariantDefectEquivCostableHom_homCokernelMap R (matlisDualTransposeEquiv R E P) e he
    (matlisDualTransposeEquiv R E P') _ _

/-- Pullback on $`\operatorname{Ext}^1(-, N)` along a morphism lifted to finite projective
presentations is adjoint under the Auslander–Reiten pairing to postcomposition with the class of
$`D \operatorname{Tr}(t)`. -/
theorem auslanderReitenFormula_comap (N : ModuleCat.{max v w} A)
    (ht₀ : P'.π ∘ₗ t₀ = t.hom ∘ₗ P.π) (ht₁ : t₀ ∘ₗ P.p = P'.p ∘ₗ t₁)
    (a : (ExactStructure.abelian _).injectivelyTrivialIdeal.quotientFunctor.obj N ⟶
      (ExactStructure.abelian _).injectivelyTrivialIdeal.quotientFunctor.obj
        (matlisDualTranspose R E P)) :
    auslanderReitenFormula R E P' N
        (a ≫ (ExactStructure.abelian _).injectivelyTrivialIdeal.quotientFunctor.map
          (matlisDualTransposeMap R E P P' ht₁)) =
      auslanderReitenFormula R E P N a ∘ₗ Ext1.pullbackLinearMap R t := by
  obtain ⟨χ, rfl⟩ := (auslanderReitenFormula R E P N).symm.surjective a
  rw [LinearEquiv.apply_symm_apply, ← LinearEquiv.eq_symm_apply,
    auslanderReitenFormula_symm_eq_dualExt1EquivCostableHom R E P
      (InjectivePresentation.abelian N).extension
      (InjectivePresentation.abelian N).isInjective_extension_obj,
    auslanderReitenFormula_symm_eq_dualExt1EquivCostableHom R E P'
      (InjectivePresentation.abelian N).extension
      (InjectivePresentation.abelian N).isInjective_extension_obj,
    dualExt1EquivCostableHom_comap R E P P' _ _ ht₀ ht₁]

end ModuleCat
