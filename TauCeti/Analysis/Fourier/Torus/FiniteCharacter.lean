/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.LinearAlgebra.Matrix.Basis
public import TauCeti.Topology.Algebra.Module.Matrix
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Analysis.Fourier.Torus.FourierCoeff
import scripts.DocRoles

set_option doc.verso true

/-!
# Finite characters on the unit torus

Let $`X` be a lattice, that is, a free abelian group with a finite basis
$`b : \operatorname{Basis}(d, \mathbb{Z}, X)`. A finite character is an element
$`f = \sum_{\mu} m_{\mu} e^{\mu}` of the group algebra $`R[X]`, such as the formal character of a
finite-dimensional representation, whose coefficient $`m_{\mu}` is the multiplicity of the weight
$`\mu`. The basis identifies $`X` with $`\mathbb{Z}^d`, and so the weight $`\mu` with the Fourier
monomial $`\operatorname{mFourier}(\operatorname{repr}_b(\mu))` on the unit torus
$`\operatorname{UnitAddTorus}(d) = (\mathbb{R} / \mathbb{Z})^d`. Sending $`e^{\mu}` to it turns a
finite character into the continuous function

$`\chi_f(\theta) = \sum_{\mu} m_{\mu} \exp(2\pi i \langle \operatorname{repr}_b(\mu), \theta \rangle)`

on the torus ({forward}`Module.Basis.torusEval_coe_apply`). This is
{forward}`Module.Basis.torusEval`, an algebra homomorphism: addition and multiplication of finite
characters become pointwise addition and multiplication of functions, and the zero weight becomes
the constant function $`1`. Its values are continuous at every point of the torus, being finite sums
of continuous monomials.

By orthonormality of the monomials, the $`n`-th Fourier coefficient of $`\chi_f` is the image in
$`\mathbb{C}` of the multiplicity of the weight with coordinates $`n`
({forward}`Module.Basis.mFourierCoeff_torusEval`). So when
$`\operatorname{algebraMap}(R, \mathbb{C})` is injective, for instance for $`R = \mathbb{Z}`, a
finite character is recovered from its function on the torus
({forward}`Module.Basis.torusEval_injective`). Changing the lattice basis composes this function
with the map of tori induced by the transpose of the change-of-basis matrix
({forward}`Module.Basis.torusEval_eq_comp_smulVecHom`); since each basis reads off the multiplicity
of $`\mu` at the coordinates of $`\mu`, the Fourier coefficients of a weight do not depend on the
basis.

## Main definitions

* {forward}`Module.Basis.torusEval`: the evaluation of finite characters on the unit torus.

## Main results

* {forward}`Module.Basis.torusEval_single`: $`e^{\mu}` evaluates to the monomial at the coordinates
  of $`\mu`.
* {forward}`Module.Basis.mFourierCoeff_torusEval`: the Fourier coefficients of $`\chi_f` are the
  images in $`\mathbb{C}` of the coefficients of $`f`.
* {forward}`Module.Basis.torusEval_eq_comp_smulVecHom`: the change of lattice basis.
-/

public section

noncomputable section

open UnitAddTorus Complex Real

namespace Module.Basis

variable {d d' X R : Type*} [Fintype d] [Fintype d'] [AddCommGroup X]
  [CommSemiring R] [Algebra R ℂ]

/-- The Fourier monomials indexed by the coordinates in the basis {lean}`b`, as a monoid
homomorphism from {lean}`Multiplicative X`. -/
private def torusMonoidHom (b : Basis d ℤ X) : Multiplicative X →* C(UnitAddTorus d, ℂ) where
  toFun μ := mFourier (b.repr μ.toAdd)
  map_one' := by simp [mFourier_zero]
  map_mul' μ ν := by
    ext
    simp [mFourier_add]

/-- The evaluation of finite characters on the unit torus: for a lattice basis
{lean}`b : Basis d ℤ X`, the algebra homomorphism
$`R[X] \to C((\mathbb{R} / \mathbb{Z})^d, \mathbb{C})` sending $`e^{\mu}` to the Fourier monomial
$`\operatorname{mFourier}(\operatorname{repr}_b(\mu))`, so that $`\sum_{\mu} m_{\mu} e^{\mu}`
becomes the function
$`\theta \mapsto \sum_{\mu} m_{\mu} \exp(2\pi i \langle \operatorname{repr}_b(\mu), \theta \rangle)`.
-/
def torusEval (b : Basis d ℤ X) : AddMonoidAlgebra R X →ₐ[R] C(UnitAddTorus d, ℂ) :=
  AddMonoidAlgebra.lift R C(UnitAddTorus d, ℂ) X b.torusMonoidHom

/-- The weight {lean}`μ` with coefficient {lean}`r` evaluates to {lean}`r` times the Fourier
monomial at the coordinates of {lean}`μ`. -/
@[simp]
theorem torusEval_single (b : Basis d ℤ X) (μ : X) (r : R) :
    b.torusEval (AddMonoidAlgebra.single μ r) = r • mFourier (b.repr μ) := by
  simp [torusEval, torusMonoidHom]

/-- The value of the evaluation of $`f = \sum_{\mu} m_{\mu} e^{\mu}` at a point {lean}`z` of the
torus is $`\sum_{\mu} m_{\mu} \operatorname{mFourier}(\operatorname{repr}_b(\mu))(z)`. -/
theorem torusEval_apply (b : Basis d ℤ X) (f : AddMonoidAlgebra R X) (z : UnitAddTorus d) :
    b.torusEval f z = f.coeff.sum fun μ r ↦ algebraMap R ℂ r * mFourier (b.repr μ) z := by
  simp [torusEval, torusMonoidHom, AddMonoidAlgebra.lift_apply, Finsupp.sum, Algebra.smul_def]

/-- *The finite character on the torus.* At the image of $`x : d \to \mathbb{R}`, the evaluation of
$`f = \sum_{\mu} m_{\mu} e^{\mu}` is
$`\sum_{\mu} m_{\mu} \exp\left(2\pi i \sum_{i} \operatorname{repr}_b(\mu)(i) \cdot x(i)\right)`. -/
theorem torusEval_coe_apply (b : Basis d ℤ X) (f : AddMonoidAlgebra R X) (x : d → ℝ) :
    b.torusEval f (fun i ↦ (x i : UnitAddCircle)) = f.coeff.sum fun μ r ↦
      algebraMap R ℂ r * cexp (2 * π * I * ∑ i, (b.repr μ i : ℂ) * x i) := by
  simp [torusEval_apply, TauCeti.UnitAddTorus.mFourier_coe_apply]

/-- The Fourier coefficient of the evaluation of {lean}`f` at the coordinates of a weight {lean}`μ`
is the image in $`\mathbb{C}` of the multiplicity of {lean}`μ` in {lean}`f`, whichever lattice basis
is used. -/
@[simp↓ high]
theorem mFourierCoeff_torusEval_repr (b : Basis d ℤ X) (f : AddMonoidAlgebra R X) (μ : X) :
    mFourierCoeff (b.torusEval f) (b.repr μ) = algebraMap R ℂ (f.coeff μ) := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp [mFourierCoeff]
  | add f g hf hg =>
    simp [mFourierCoeff_add ((b.torusEval f).continuous.integrable_of_hasCompactSupport
      (.of_compactSpace _)) ((b.torusEval g).continuous.integrable_of_hasCompactSupport
      (.of_compactSpace _)), hf, hg]
  | single ν r =>
    rw [torusEval_single, ← algebraMap_smul ℂ r (mFourier _), FunLike.coe_smul,
      mFourierCoeff_smul, TauCeti.UnitAddTorus.mFourierCoeff_mFourier]
    by_cases h : ν = μ
    · subst h
      simp
    · simp [h, b.repr.injective.ne h]

/-- *Fourier coefficients of a finite character.* The {lean}`n`-th Fourier coefficient of the
evaluation of {lean}`f` on the torus is the image in $`\mathbb{C}` of the coefficient of {lean}`f`
at the weight with coordinates {lean}`n`. -/
@[simp↓]
theorem mFourierCoeff_torusEval (b : Basis d ℤ X) (f : AddMonoidAlgebra R X) (n : d → ℤ) :
    mFourierCoeff (b.torusEval f) n = algebraMap R ℂ (f.coeff (b.equivFun.symm n)) := by
  rw [← b.equivFun.apply_symm_apply n, equivFun_apply, mFourierCoeff_torusEval_repr,
    ← equivFun_apply, LinearEquiv.symm_apply_apply]

/-- A finite character is determined by its function on the torus, when the coefficient ring
embeds in $`\mathbb{C}`. -/
theorem torusEval_injective (b : Basis d ℤ X) (hR : Function.Injective (algebraMap R ℂ)) :
    Function.Injective (b.torusEval (R := R)) := fun f g h ↦ by
  ext μ
  apply hR
  rw [← mFourierCoeff_torusEval_repr b f μ, h, mFourierCoeff_torusEval_repr]

/-- *Change of lattice basis.* Evaluating a finite character with the basis {lean}`b'` is evaluating
it with the basis {lean}`b` and composing with the map of tori induced by the transpose of the
change-of-basis matrix {lean}`b'.toMatrix b`. -/
theorem torusEval_eq_comp_smulVecHom (b : Basis d ℤ X) (b' : Basis d' ℤ X)
    (f : AddMonoidAlgebra R X) :
    b'.torusEval f = (b.torusEval f).comp
      (ContinuousMap.ofClass ((b'.toMatrix b).transpose.smulVecHom UnitAddCircle) :
        C(UnitAddTorus d', UnitAddTorus d)) := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => simp [hf, hg]
  | single μ r => simp [toMatrix_mulVec_repr]

end Module.Basis
