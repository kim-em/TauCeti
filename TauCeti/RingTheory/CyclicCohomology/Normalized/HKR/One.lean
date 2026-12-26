/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.CyclicCohomology.Normalized.Antisymmetrization
public import TauCeti.RingTheory.CyclicCohomology.Normalized.CoefficientAction
public import TauCeti.RingTheory.CyclicCohomology.Normalized.HKR.Basic
import TauCeti.RingTheory.CyclicCohomology.Normalized.Leibniz
import TauCeti.Algebra.Homology.ModuleCat.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The Hochschild–Kostant–Rosenberg isomorphism in degree one

For a commutative algebra $`A` over $`R`, the first normalized Hochschild homology is the module of
Kähler differentials: $`\operatorname{HH}_1(A/R) \simeq \Omega[A/R]`, with no smoothness hypothesis.
The isomorphism sends the class of $`a_0 \otimes a_1` to $`a_0 da_1`; it is the degree-one HKR
projection. Its inverse is the antisymmetrization $`\varepsilon_1`, the $`A`-linear map
$`\Omega[A/R] \to \operatorname{HH}_1(A/R)` induced by the derivation $`a \mapsto [1 \otimes a]`,
for the action of $`A` on the zeroth tensor factor.

## Main declarations

* {forward}`TauCeti.normalizedHochschildChains.hkrOneDerivation`: the derivation
  $`a \mapsto [1 \otimes a]` into $`\operatorname{HH}_1(A/R)`.
* {forward}`TauCeti.normalizedHochschildChains.hkrOneEquiv`: an $`R`-linear equivalence
  $`\operatorname{HH}_1(A/R) \simeq \Omega[A/R]`, sending $`[a_0 \otimes a_1]` to $`a_0 da_1`
  ({forward (full := TauCeti.normalizedHochschildChains.hkrOneEquiv_antisymmetrizedClass)}`hkrOneEquiv_antisymmetrizedClass`),
  with inverse the antisymmetrization
  ({forward (full := TauCeti.normalizedHochschildChains.hkrOneEquiv_symm_smul_D)}`hkrOneEquiv_symm_smul_D`,
  {forward (full := TauCeti.normalizedHochschildChains.hkrOneEquiv_symm_D)}`hkrOneEquiv_symm_D`). It
  is the degree-one {forward_lean (ns := TauCeti.normalizedHochschildChains)}`hkrHomologyProjection`
  ({forward (full := TauCeti.normalizedHochschildChains.hkrOneEquiv_apply)}`hkrOneEquiv_apply`) and
  is $`A`-linear for the zeroth-factor action
  ({forward (full := TauCeti.normalizedHochschildChains.hkrOneEquiv_zerothFactorHomologyAction)}`hkrOneEquiv_zerothFactorHomologyAction`).

## References

* V. Ginzburg, _Lectures on noncommutative geometry_, arXiv:math/0506603, §9.2.
-/

public section

open CategoryTheory CategoryTheory.Limits
open scoped KaehlerDifferential

noncomputable section

namespace TauCeti.normalizedHochschildChains

variable (R A : Type*) [CommRing R] [CommRing A] [Algebra R A]

/-- The derivation $`a \mapsto [1 \otimes a]` into the first Hochschild homology, an
{lean}`A`-module through the zeroth tensor factor. -/
def hkrOneDerivation :
    letI := zerothFactorHomologyModule R A 1
    Derivation R A ((chainComplex R A).homology 1) :=
  letI := zerothFactorHomologyModule R A 1
  { toLinearMap := (AlternatingMap.ofSubsingleton R A _ (0 : Fin 1)).symm
      (antisymmetrizedClass R A 1 1)
    map_one_eq_zero' := by
      rw [AlternatingMap.ofSubsingleton_symm_apply_apply]
      exact antisymmetrizedClass_eq_zero_of_eq_one R A 1 _ 0 rfl
    leibniz' x y := by
      simp only [AlternatingMap.ofSubsingleton_symm_apply_apply, zerothFactorHomologyModule_smul,
        zerothFactorHomologyAction_antisymmetrizedClass, antisymmetrizedClass_one_mul, one_mul,
        mul_one] }

/-- The derivation {name}`hkrOneDerivation` sends {lean}`a` to the class of $`1 \otimes a`. -/
@[simp]
theorem hkrOneDerivation_apply (a : A) :
    hkrOneDerivation R A a = antisymmetrizedClass R A 1 1 fun _ ↦ a :=
  AlternatingMap.ofSubsingleton_symm_apply_apply ..

/-- The antisymmetrization $`\varepsilon_1 : \Omega[A/R] \to \operatorname{HH}_1(A/R)`,
$`a_0 da_1 \mapsto [a_0 \otimes a_1]`. -/
private def hkrOneInv : Ω[A⁄R] →ₗ[R] (chainComplex R A).homology 1 :=
  letI := zerothFactorHomologyModule R A 1
  haveI := zerothFactorHomologyTower R A 1
  ((hkrOneDerivation R A).liftKaehlerDifferential).restrictScalars R

private theorem hkrOneInv_smul (x : A) (ω : Ω[A⁄R]) :
    hkrOneInv R A (x • ω) = zerothFactorHomologyAction R A 1 x (hkrOneInv R A ω) := by
  let _ := zerothFactorHomologyModule R A 1
  have _ := zerothFactorHomologyTower R A 1
  rw [hkrOneInv, LinearMap.restrictScalars_apply, LinearMap.restrictScalars_apply, map_smul,
    zerothFactorHomologyModule_smul]

private theorem hkrOneInv_smul_D (a₀ a : A) :
    hkrOneInv R A (a₀ • KaehlerDifferential.D R A a) =
      antisymmetrizedClass R A 1 a₀ fun _ ↦ a := by
  let _ := zerothFactorHomologyModule R A 1
  have _ := zerothFactorHomologyTower R A 1
  rw [hkrOneInv_smul, hkrOneInv, LinearMap.restrictScalars_apply]
  simp only [Derivation.liftKaehlerDifferential_comp_D, hkrOneDerivation_apply,
    zerothFactorHomologyAction_antisymmetrizedClass, mul_one]

/-- The degree-one HKR projection, $`[a_0 \otimes a_1] \mapsto a_0 da_1`. -/
private def hkrOneProj : (chainComplex R A).homology 1 →ₗ[R] Ω[A⁄R] :=
  ((exteriorPower.oneEquiv A (Ω[A⁄R])).toLinearMap.restrictScalars R) ∘ₗ
    hkrHomologyProjection R A 1

private theorem hkrOneProj_antisymmetrizedClass (a₀ a : A) :
    hkrOneProj R A (antisymmetrizedClass R A 1 a₀ fun _ ↦ a) =
      a₀ • KaehlerDifferential.D R A a := by
  rw [hkrOneProj, LinearMap.comp_apply, antisymmetrizedClass_apply,
    hkrHomologyProjection_homologyπ, iCycles_antisymmetrizedCycle, antisymmetrizedChain_one]
  simp

/-- The homology class of a normalized one-chain. -/
private theorem moduleCatHomologyClass_tensor (a : Fin 2 → A) :
    (chainComplex R A).moduleCatHomologyClass (ChainComplex.next_nat_succ 0)
        (chainComplexXIso R A 1).inv.hom (d_one_chainComplexXIso_inv R A) (tensor R A 1 a) =
      antisymmetrizedClass R A 1 (a 0) fun _ ↦ a 1 := by
  rw [HomologicalComplex.moduleCatHomologyClass_apply]
  refine (antisymmetrizedClass_eq_homologyπ_of_chain R A ?_).symm
  rw [HomologicalComplex.iCycles_moduleCatCyclesMk, antisymmetrizedChain_one,
    Iso.inv_hom_id_apply]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- *The HKR isomorphism in degree one*: $`\operatorname{HH}_1(A/R) \simeq \Omega[A/R]` for every
commutative {lean}`A`, sending the class of $`a_0 \otimes a_1` to $`a_0 da_1`. -/
def hkrOneEquiv : (chainComplex R A).homology 1 ≃ₗ[R] Ω[A⁄R] where
  __ := hkrOneProj R A
  invFun := hkrOneInv R A
  left_inv h := by
    -- Every normalized one-chain is a cycle, so every class is the class of a one-chain.
    obtain ⟨t, rfl⟩ := (chainComplex R A).moduleCatHomologyClass_surjective
      (ChainComplex.next_nat_succ 0) _ (d_one_chainComplexXIso_inv R A)
      (fun x _ ↦ ⟨(chainComplexXIso R A 1).hom x, Iso.hom_inv_id_apply _ x⟩) h
    refine LinearMap.congr_fun (f := hkrOneInv R A ∘ₗ hkrOneProj R A ∘ₗ _) (g := _)
      (hom_ext fun a ↦ ?_) t
    rw [LinearMap.comp_apply, LinearMap.comp_apply, moduleCatHomologyClass_tensor,
      hkrOneProj_antisymmetrizedClass, hkrOneInv_smul_D]
  right_inv ω := by
    suffices h : ∀ c : A, hkrOneProj R A (hkrOneInv R A (c • ω)) = c • ω by
      simpa using h 1
    have hmem : ω ∈ Submodule.span A (Set.range (KaehlerDifferential.D R A)) := by
      rw [KaehlerDifferential.span_range_derivation]
      trivial
    induction hmem using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, rfl⟩ := hx
      intro c
      rw [hkrOneInv_smul_D, hkrOneProj_antisymmetrizedClass]
    | zero => simp
    | add x y _ _ hx hy => intro c; simp [smul_add, hx, hy]
    | smul a x _ hx => intro c; rw [smul_smul, hx]

/-- {name}`hkrOneEquiv` is the degree-one HKR projection {name}`hkrHomologyProjection`, read in
{lean}`⋀[A]^1 Ω[A⁄R] ≃ Ω[A⁄R]`. -/
theorem hkrOneEquiv_apply (h : (chainComplex R A).homology 1) :
    hkrOneEquiv R A h = exteriorPower.oneEquiv A (Ω[A⁄R]) (hkrHomologyProjection R A 1 h) :=
  (rfl)

/-- {name}`hkrOneEquiv` sends the class of $`a_0 \otimes a_1` to $`a_0 da_1`. -/
@[simp]
theorem hkrOneEquiv_antisymmetrizedClass (a₀ a : A) :
    hkrOneEquiv R A (antisymmetrizedClass R A 1 a₀ fun _ ↦ a) =
      a₀ • KaehlerDifferential.D R A a :=
  hkrOneProj_antisymmetrizedClass R A a₀ a

/-- The inverse of {name}`hkrOneEquiv` sends $`a_0 da_1` to the class of $`a_0 \otimes a_1`. -/
@[simp]
theorem hkrOneEquiv_symm_smul_D (a₀ a : A) :
    (hkrOneEquiv R A).symm (a₀ • KaehlerDifferential.D R A a) =
      antisymmetrizedClass R A 1 a₀ fun _ ↦ a :=
  hkrOneInv_smul_D R A a₀ a

/-- The inverse of {name}`hkrOneEquiv` restricts along $`d` to {name}`hkrOneDerivation`. -/
@[simp]
theorem hkrOneEquiv_symm_D (a : A) :
    (hkrOneEquiv R A).symm (KaehlerDifferential.D R A a) = hkrOneDerivation R A a := by
  rw [← one_smul A (KaehlerDifferential.D R A a), hkrOneEquiv_symm_smul_D, hkrOneDerivation_apply]

private theorem coe_hkrOneEquiv_symm : ⇑(hkrOneEquiv R A).symm = hkrOneInv R A :=
  (rfl)

/-- {name}`hkrOneEquiv` is {lean}`A`-linear for the zeroth-factor action on
$`\operatorname{HH}_1(A/R)`. -/
theorem hkrOneEquiv_zerothFactorHomologyAction (x : A) (h : (chainComplex R A).homology 1) :
    hkrOneEquiv R A (zerothFactorHomologyAction R A 1 x h) = x • hkrOneEquiv R A h := by
  rw [← LinearEquiv.eq_symm_apply, coe_hkrOneEquiv_symm, hkrOneInv_smul,
    ← coe_hkrOneEquiv_symm, LinearEquiv.symm_apply_apply]

end TauCeti.normalizedHochschildChains
