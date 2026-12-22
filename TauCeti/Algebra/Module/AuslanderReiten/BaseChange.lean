/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.AuslanderReiten.Transpose
public import TauCeti.LinearAlgebra.Dual.BaseChange

import TauCeti.LinearAlgebra.TensorProduct.Quotient
import scripts.DocRoles

set_option doc.verso true

/-!
# Base change of the Auslander–Bridger transpose over commutative rings

Let $`R` be a commutative ring, $`A` a commutative $`R`-algebra, and $`f : P_1 \to P_0` an
$`R`-linear map between finitely generated projective $`R`-modules. For a finitely generated
projective module $`P`, scalar extension commutes with linear duality:
$`A \otimes_R \operatorname{Hom}_R(P, R)` is $`A`-linearly isomorphic to
$`\operatorname{Hom}_A(A \otimes_R P, A)` ({name}`TauCeti.Module.Dual.baseChangeEvaluationEquiv`).
Applying cokernel scalar extension
({name}`LinearMap.cokernelBaseChangeEquiv`) to the defining cokernel sequence
$`\operatorname{Hom}_R(P_0, R) \to \operatorname{Hom}_R(P_1, R) \to \operatorname{Tr} f \to 0`
therefore identifies the base change of the transpose with the transpose of the base-changed map:

  $`A \otimes_R \operatorname{Tr} f` is $`A`-linearly isomorphic to $`\operatorname{Tr}` of the base
  change of $`f` to $`A` ({name}`LinearMap.baseChange`).

This compatibility allows invariants of transposed presentations, such as Fitting ideals, to be
computed locally on $`\operatorname{Spec} R`, where finitely generated projective modules become
free.

## Main definitions

* {forward}`TauCeti.AuslanderReitenTranspose.baseChangeHom`: the canonical $`A`-linear comparison
  map from $`A \otimes_R \operatorname{Tr} f` to $`\operatorname{Tr}` of the base change of $`f` to
  $`A` ({name}`LinearMap.baseChange`), defined without finiteness or projectivity assumptions.
* {forward}`TauCeti.AuslanderReitenTranspose.baseChangeEquiv`: the $`A`-linear isomorphism when
  $`P_0` and $`P_1` are finitely generated projective $`R`-modules.

## Main results

* {forward}`TauCeti.AuslanderReitenTranspose.baseChangeHom_tmul_mk`,
  {forward}`TauCeti.AuslanderReitenTranspose.baseChangeEquiv_tmul_mk`, and
  {forward}`TauCeti.AuslanderReitenTranspose.baseChangeEquiv_symm_mk_baseChange`: action of the
  base-change comparison map and equivalence (and its inverse) on functional representatives.
* {forward}`TauCeti.AuslanderReitenTranspose.baseChangeEquiv_toLinearMap`:
  {forward (full := TauCeti.AuslanderReitenTranspose.baseChangeEquiv)}`baseChangeEquiv` has
  underlying linear map
  {forward (full := TauCeti.AuslanderReitenTranspose.baseChangeHom)}`baseChangeHom`.

## References

* M. Auslander, M. Bridger, _Stable module theory_, Mem. Amer. Math. Soc. 94 (1969), Section 2.1.
* S. Dasgupta, M. Kakde, _On the Brumer–Stark conjecture_, Ann. of Math. (2) 197 (2023),
  Appendix B.2, proof of Lemma B.4.
-/

public section

noncomputable section

open scoped TensorProduct

namespace TauCeti.AuslanderReitenTranspose

section CommRing

variable {R P₀ P₁ : Type*} [CommRing R] [AddCommMonoid P₀] [Module R P₀]
  [AddCommMonoid P₁] [Module R P₁]

variable (A : Type*) [CommRing A] [Algebra R A]

/-- The canonical {lean}`A`-linear comparison map
{lean}`A ⊗[R] AuslanderReitenTranspose f →ₗ[A] AuslanderReitenTranspose (f.baseChange A)`, sending
$`a \otimes [\varphi]` to $`a \cdot [\varphi_A]`. No finiteness or projectivity is needed to form
this map. -/
def baseChangeHom (f : P₁ →ₗ[R] P₀) :
    A ⊗[R] AuslanderReitenTranspose f →ₗ[A] AuslanderReitenTranspose (f.baseChange A) :=
  (cokernelDualMapEquiv (f.baseChange A)).symm.toLinearMap ∘ₗ
    Submodule.mapQ _ _ (TauCeti.Module.Dual.baseChangeEvaluation (R := R) (A := A) (M := P₁))
      (Submodule.map_le_iff_le_comap.1 (f.map_range_baseChange_dualMap_le (A := A))) ∘ₗ
    (f.dualMap.cokernelBaseChangeEquiv (S := A)).toLinearMap ∘ₗ
    ((cokernelDualMapEquiv f).baseChange R A _ _).toLinearMap

/-- {name}`baseChangeHom` sends a pure tensor $`a \otimes [\varphi]` to $`a \cdot [\varphi_A]`. -/
@[simp]
theorem baseChangeHom_tmul_mk (f : P₁ →ₗ[R] P₀) (a : A) (φ : Module.Dual R P₁) :
    baseChangeHom A f (a ⊗ₜ[R] mk f φ) =
      a • mk (f.baseChange A) (Module.Dual.baseChange A φ) := by
  simp [baseChangeHom, _root_.Module.Dual.baseChangeEvaluation_tmul_eq_smul]

section FiniteProjective

variable [Module.Finite R P₀] [Module.Projective R P₀]
  [Module.Finite R P₁] [Module.Projective R P₁]

private theorem baseChangeHom_bijective (f : P₁ →ₗ[R] P₀) :
    Function.Bijective (baseChangeHom A f) := by
  let q := Submodule.Quotient.equiv (LinearMap.range (f.dualMap.baseChange A))
    (LinearMap.range (f.baseChange A).dualMap)
    (TauCeti.Module.Dual.baseChangeEvaluationEquiv (R := R) (A := A) (M := P₁))
    (by
      rw [TauCeti.Module.Dual.baseChangeEvaluationEquiv_toLinearMap]
      exact f.map_range_baseChange_dualMap_eq)
  have hmapQ : Submodule.mapQ (LinearMap.range (f.dualMap.baseChange A))
      (LinearMap.range (f.baseChange A).dualMap)
      (TauCeti.Module.Dual.baseChangeEvaluation (R := R) (A := A) (M := P₁))
      (Submodule.map_le_iff_le_comap.1 (f.map_range_baseChange_dualMap_le (A := A))) =
      q.toLinearMap := by
    refine LinearMap.ext fun x ↦ Submodule.Quotient.induction_on _ x fun φ ↦ ?_
    simp [q, Submodule.Quotient.equiv_apply,
      TauCeti.Module.Dual.baseChangeEvaluationEquiv_toLinearMap]
  have hbi : Function.Bijective (Submodule.mapQ _ _
      (TauCeti.Module.Dual.baseChangeEvaluation (R := R) (A := A) (M := P₁))
      (Submodule.map_le_iff_le_comap.1 (f.map_range_baseChange_dualMap_le (A := A)))) :=
    hmapQ ▸ q.bijective
  exact ((cokernelDualMapEquiv (f.baseChange A)).symm.bijective).comp
    (hbi.comp ((f.dualMap.cokernelBaseChangeEquiv (S := A)).bijective.comp
      ((cokernelDualMapEquiv f).baseChange R A _ _).bijective))

/-- *Base change commutes with the transpose of a finite projective presentation.* For a commutative
ring {lean}`R`, a commutative {lean}`R`-algebra {lean}`A`, and a linear map {lean}`f : P₁ →ₗ[R] P₀`
between finitely generated projective {lean}`R`-modules, $`A \otimes_{R} \operatorname{Tr} f` is
canonically {lean}`A`-linearly isomorphic to $`\operatorname{Tr}` of {lean}`f.baseChange A`. -/
def baseChangeEquiv (f : P₁ →ₗ[R] P₀) :
    A ⊗[R] AuslanderReitenTranspose f ≃ₗ[A] AuslanderReitenTranspose (f.baseChange A) :=
  LinearEquiv.ofBijective (baseChangeHom A f) (baseChangeHom_bijective A f)

/-- The underlying linear map of {name}`baseChangeEquiv` is {name}`baseChangeHom`. -/
@[simp]
theorem baseChangeEquiv_toLinearMap (f : P₁ →ₗ[R] P₀) :
    (baseChangeEquiv A f).toLinearMap = baseChangeHom A f := by
  ext z
  simp [baseChangeEquiv]

/-- {name}`baseChangeEquiv` sends a pure tensor $`a \otimes [\varphi]` to $`a \cdot [\varphi_A]`. -/
@[simp]
theorem baseChangeEquiv_tmul_mk (f : P₁ →ₗ[R] P₀) (a : A) (φ : Module.Dual R P₁) :
    baseChangeEquiv A f (a ⊗ₜ[R] mk f φ) =
      a • mk (f.baseChange A) (Module.Dual.baseChange A φ) := by
  rw [← LinearEquiv.coe_toLinearMap, baseChangeEquiv_toLinearMap, baseChangeHom_tmul_mk]

/-- The inverse of {name}`baseChangeEquiv` carries the class of a base-changed functional
$`\varphi_A` back to $`1 \otimes [\varphi]`. -/
@[simp]
theorem baseChangeEquiv_symm_mk_baseChange (f : P₁ →ₗ[R] P₀) (φ : Module.Dual R P₁) :
    (baseChangeEquiv A f).symm (mk (f.baseChange A) (Module.Dual.baseChange A φ)) =
      1 ⊗ₜ[R] mk f φ := by
  apply (baseChangeEquiv A f).injective
  simp

end FiniteProjective

end CommRing

end TauCeti.AuslanderReitenTranspose
