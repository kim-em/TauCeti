/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.FundamentalVectorField.Translation
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.MomentMap

import TauCeti.Geometry.Manifold.DifferentialForm.MapCoeff
import TauCeti.Geometry.Manifold.VectorBundle.Cotangent.ModelSpace
import TauCeti.Geometry.Symplectic.Cotangent.SignConvention
import TauCeti.Geometry.Symplectic.Manifold.Rescale
import scripts.DocRoles

set_option doc.verso true

/-!
# Examples: the sign of the canonical form of $`T\cdot\mathbb{R}`

The cotangent bundle
$`T^*\mathbb{R}` = {lean}`TauCeti.CotangentBundle (modelWithCornersSelf ℝ ℝ) ℝ` of the line
carries the Liouville form
$`\lambda` = {name}`TauCeti.CotangentBundle.liouvilleForm` and the canonical symplectic form
$`\omega = -d\lambda` = {name}`TauCeti.CotangentBundle.symplecticForm`. Write $`p = z(1)` for the
momentum of a covector $`z`
({forward (full := TauCeti.Examples.CotangentCanonicalForm.momentum)}`momentum`), and
$`\partial_q = (1, 0)`, $`\partial_p = (0, 1)` for the coordinate vectors of the tangent space at
$`z`, read in the preferred chart at $`z`
({forward (full := TauCeti.Examples.CotangentCanonicalForm.partialQ)}`partialQ`,
{forward (full := TauCeti.Examples.CotangentCanonicalForm.partialP)}`partialP`). These examples test
the sign conventions of $`\omega` and of Hamiltonian vector fields, $`\iota_{X_H} \omega = dH`, on
the bundle itself.

* *$`\lambda = p\,dq` and $`\omega = dq \land dp`.* The Liouville form is
  $`\lambda(v) = p\,\delta q`
  ({forward (full := TauCeti.Examples.CotangentCanonicalForm.liouvilleForm_apply_line)}`liouvilleForm_apply_line`),
  and $`\omega(\partial_q, \partial_p) = 1`
  ({forward (full := TauCeti.Examples.CotangentCanonicalForm.eval₂_symplecticForm_partialQ_partialP)}`eval₂_symplecticForm_partialQ_partialP`).
  The opposite convention $`\omega = d\lambda` gives $`d\lambda(\partial_q, \partial_p) = -1`
  ({forward (full := TauCeti.Examples.CotangentCanonicalForm.mextDeriv_liouvilleForm_partialQ_partialP)}`mextDeriv_liouvilleForm_partialQ_partialP`).
* *The translations of the line.* The action of $`\mathbb{R}` on itself by translations lifts to
  $`T\cdot\mathbb{R}`. The moment map of the lifted action pairs its generator $`1` with $`p`
  ({forward (full := TauCeti.Examples.CotangentCanonicalForm.momentMap_translationGenerator)}`momentMap_translationGenerator`):
  its Hamiltonian is $`H = p`. The constant field $`\partial_q` satisfies
  $`\iota_{\partial_q} \omega = dp`
  ({forward (full := TauCeti.Examples.CotangentCanonicalForm.isHamiltonianVectorField_momentum)}`isHamiltonianVectorField_momentum`),
  so by nondegeneracy of $`\omega` the lifted field is $`\partial_q`
  ({forward (full := TauCeti.Examples.CotangentCanonicalForm.fundamentalVectorField_translationGenerator)}`fundamentalVectorField_translationGenerator`).
  Both sides of $`\iota_{\partial_q} \omega = dH` evaluate on $`\partial_p` to $`1`, whereas for
  $`d\lambda = -\omega` the left side is $`-1`: $`\partial_q` is not the Hamiltonian vector field of
  $`p` in the opposite convention
  ({forward (full := TauCeti.Examples.CotangentCanonicalForm.not_isHamiltonianVectorField_neg_symplecticForm_momentum)}`not_isHamiltonianVectorField_neg_symplecticForm_momentum`).
* *Symplecticity does not single out the canonical form.* The form $`2 dq \land dp = 2 \omega` is
  symplectic
  ({forward (full := TauCeti.Examples.CotangentCanonicalForm.isSymplectic_two_smul_symplecticForm)}`isSymplectic_two_smul_symplecticForm`),
  but it takes the value $`2` on $`(\partial_q, \partial_p)`
  ({forward (full := TauCeti.Examples.CotangentCanonicalForm.eval₂_two_smul_symplecticForm_partialQ_partialP)}`eval₂_two_smul_symplecticForm_partialQ_partialP`)
  while $`dp(\partial_p) = 1`, so $`\partial_q` is not the Hamiltonian vector field of $`p` for it
  ({forward (full := TauCeti.Examples.CotangentCanonicalForm.not_isHamiltonianVectorField_two_smul_symplecticForm_momentum)}`not_isHamiltonianVectorField_two_smul_symplecticForm_momentum`),
  and it fails the chart identity {name}`TauCeti.CotangentBundle.inChartAt_symplecticForm_apply` of
  $`\omega`
  ({forward (full := TauCeti.Examples.CotangentCanonicalForm.not_forall_inChartAt_two_smul_symplecticForm_apply)}`not_forall_inChartAt_two_smul_symplecticForm_apply`).

## References

* A. Cannas da Silva, _Lectures on Symplectic Geometry_, Lecture Notes in Mathematics 1764,
  Springer, 2001, Sections 2.2–2.3 (the tautological and canonical forms) and 22 (moment maps of
  cotangent lifts).
-/

public section

noncomputable section

open Bundle Set TauCeti.CotangentBundle
open scoped Manifold ContDiff

namespace TauCeti.Examples.CotangentCanonicalForm

/-- The momentum $`p = z(1)` of a covector {lean}`z` on the line. -/
def momentum (z : CotangentBundle 𝓘(ℝ) ℝ) : ℝ :=
  z.snd (1 : ℝ)

/-- The momentum of {lean}`z` is the value of {lean}`z` on the unit vector. -/
@[simp]
theorem momentum_apply (z : CotangentBundle 𝓘(ℝ) ℝ) : momentum z = z.snd (1 : ℝ) :=
  (rfl)

/-- The position direction $`\partial_q` of the tangent space of $`T\cdot\mathbb{R}` at a covector
{lean}`z`, read in the preferred chart at {lean}`z`. -/
def partialQ (z : CotangentBundle 𝓘(ℝ) ℝ) : TangentSpace (𝓘(ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)) z :=
  ((1 : ℝ), (0 : ℝ →L[ℝ] ℝ))

/-- The momentum direction $`\partial_p` of the tangent space of $`T\cdot\mathbb{R}` at a covector
{lean}`z`, read in the preferred chart at {lean}`z`. -/
def partialP (z : CotangentBundle 𝓘(ℝ) ℝ) : TangentSpace (𝓘(ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)) z :=
  ((0 : ℝ), (1 : ℝ →L[ℝ] ℝ))

/-- In the preferred chart, $`\partial_q` is the pair $`(1, 0)`. -/
theorem partialQ_eq (z : CotangentBundle 𝓘(ℝ) ℝ) :
    partialQ z = ((1 : ℝ), (0 : ℝ →L[ℝ] ℝ)) :=
  (rfl)

/-- In the preferred chart, $`\partial_p` is the pair $`(0, 1)`. -/
theorem partialP_eq (z : CotangentBundle 𝓘(ℝ) ℝ) :
    partialP z = ((0 : ℝ), (1 : ℝ →L[ℝ] ℝ)) :=
  (rfl)

/-- The position component of $`\partial_q` is $`1`. -/
@[simp]
theorem partialQ_fst (z : CotangentBundle 𝓘(ℝ) ℝ) : (partialQ z).1 = 1 :=
  (rfl)

/-- The momentum component of $`\partial_q` is $`0`. -/
@[simp]
theorem partialQ_snd (z : CotangentBundle 𝓘(ℝ) ℝ) : (partialQ z).2 = 0 :=
  (rfl)

/-- The position component of $`\partial_p` is $`0`. -/
@[simp]
theorem partialP_fst (z : CotangentBundle 𝓘(ℝ) ℝ) : (partialP z).1 = 0 :=
  (rfl)

/-- The momentum component of $`\partial_p` is the identity covector $`1`. -/
@[simp]
theorem partialP_snd (z : CotangentBundle 𝓘(ℝ) ℝ) : (partialP z).2 = 1 :=
  (rfl)

/-- *$`\lambda = p\,dq`.* The Liouville form of $`T\cdot\mathbb{R}` evaluates a tangent vector
$`(\delta q, \delta p)` at a covector of momentum $`p` to $`p\,\delta q`. -/
theorem liouvilleForm_apply_line (z : CotangentBundle 𝓘(ℝ) ℝ)
    (v : Fin 1 → TangentSpace (𝓘(ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)) z) :
    (liouvilleForm 𝓘(ℝ) ℝ).val z v = momentum z * (v 0).1 := by
  rw [liouvilleForm_apply, mfderiv_proj_apply, momentum_apply]
  -- A covector `p` on the line is multiplication by `p 1`.
  exact (Dual.apply_one_mul_eq z.snd.toLinearMap ((v 0).1)).symm

/-- *$`\omega(\partial_q, \partial_p) = 1`.* The canonical symplectic form of $`T\cdot\mathbb{R}` is
$`dq \land dp`. -/
theorem eval₂_symplecticForm_partialQ_partialP (z : CotangentBundle 𝓘(ℝ) ℝ) :
    SmoothBundleForm.eval₂ (symplecticForm 𝓘(ℝ) ℝ) z (partialQ z) (partialP z) = 1 := by
  rw [eval₂_symplecticForm, partialQ_eq, partialP_eq, strongDualCotangentSymplecticForm_real_dq_dp]

/-- *The opposite convention.* The exterior derivative $`d\lambda`, the canonical form of the
convention $`\omega = d\lambda`, takes the value $`-1` on $`(\partial_q, \partial_p)`. -/
theorem mextDeriv_liouvilleForm_partialQ_partialP (z : CotangentBundle 𝓘(ℝ) ℝ) :
    mextDeriv (liouvilleForm 𝓘(ℝ) ℝ).val z ![partialQ z, partialP z] = -1 := by
  have h := eval₂_symplecticForm_partialQ_partialP z
  rw [SmoothBundleForm.eval₂_apply, symplecticForm_eq_neg_mextDeriv, Pi.neg_apply,
    neg_apply] at h
  linarith

/-- The differential of the momentum $`p` reads off the momentum component of a tangent vector:
$`dp(\delta q, \delta p) = \delta p(1)`. -/
theorem mvfderiv_momentum (z : CotangentBundle 𝓘(ℝ) ℝ) (v : ℝ × (ℝ →L[ℝ] ℝ)) :
    mvfderiv (𝓘(ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)) momentum z v = v.2 1 := by
  -- In the global coordinates `T*ℝ ≃ ℝ × ℝ`, `(q, p) ↦ (q, p 1)`, the momentum is the second
  -- coordinate.
  have h : momentum = Prod.snd ∘ lineDiffeomorph ℝ := by
    ext z
    rw [momentum_apply, Function.comp_apply, lineDiffeomorph_apply]
  have hd : MDifferentiableAt (𝓘(ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)) 𝓘(ℝ, ℝ × ℝ) (lineDiffeomorph ℝ) z :=
    ((lineDiffeomorph ℝ).mdifferentiable (by simp)) z
  rw [h, mvfderiv_comp_apply_of_differentiableAt differentiableAt_snd hd v, fderiv_snd]
  exact congrArg Prod.snd (mfderiv_lineDiffeomorph_apply (𝕜 := ℝ) z v)

/-- $`dp(\partial_p) = 1`. -/
theorem mvfderiv_momentum_partialP (z : CotangentBundle 𝓘(ℝ) ℝ) :
    mvfderiv (𝓘(ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)) momentum z (partialP z) = 1 :=
  (mvfderiv_momentum z _).trans (by rw [partialP_snd, one_apply_eq_self])

/-- *$`\iota_{\partial_q} \omega = dp`.* The constant field $`\partial_q` is the Hamiltonian vector
field of the momentum $`p` for the canonical symplectic form of $`T\cdot\mathbb{R}`. -/
theorem isHamiltonianVectorField_momentum :
    (symplecticForm 𝓘(ℝ) ℝ).IsHamiltonianVectorField momentum partialQ := by
  refine SmoothTwoForm.isHamiltonianVectorField_iff.2 fun z v ↦ ?_
  rw [eval₂_symplecticForm, partialQ_eq]
  refine Eq.trans ?_ (mvfderiv_momentum z v).symm
  -- `ω((1, 0), (δq, δp)) = δp(1)`.
  have h (w : ℝ × (ℝ →L[ℝ] ℝ)) :
      strongDualCotangentSymplecticForm (V := ℝ) ((1 : ℝ), (0 : ℝ →L[ℝ] ℝ)) w = w.2 1 := by
    simp [strongDualCotangentSymplecticForm_apply]
  exact h v

/-- *In the opposite convention the sign of $`\partial_q` flips.* For the form
$`d\lambda = -\omega`, the field $`\partial_q` is not the Hamiltonian vector field of $`p`: on
$`\partial_p` the contraction $`d\lambda(\partial_q, \partial_p)` is $`-1`, whereas
$`dp(\partial_p) = 1`. -/
theorem not_isHamiltonianVectorField_neg_symplecticForm_momentum :
    ¬ (-symplecticForm 𝓘(ℝ) ℝ).IsHamiltonianVectorField momentum partialQ := by
  intro h
  have h₁ := SmoothTwoForm.isHamiltonianVectorField_iff.1 h ⟨0, 0⟩ (partialP _)
  rw [SmoothBundleForm.eval₂_neg, eval₂_symplecticForm_partialQ_partialP,
    mvfderiv_momentum_partialP] at h₁
  norm_num at h₁

/-- The generator $`1` of the Lie algebra of the translation group {lean}`Multiplicative ℝ` of the
line.
-/
def translationGenerator : GroupLieAlgebra 𝓘(ℝ) (Multiplicative ℝ) :=
  (tangentSpaceCastModel 𝓘(ℝ) (1 : Multiplicative ℝ)).symm 1

/-- The generator of the translations of the line is $`1`, read in the model space. -/
@[simp]
theorem tangentSpaceCastModel_translationGenerator :
    tangentSpaceCastModel 𝓘(ℝ) (1 : Multiplicative ℝ) translationGenerator = 1 :=
  ContinuousLinearEquiv.apply_symm_apply _ _

/-- *The Hamiltonian of the lifted translations is the momentum.* The moment map of the
cotangent lift of the translations of the line pairs their generator with $`p`. -/
theorem momentMap_translationGenerator (z : CotangentBundle 𝓘(ℝ) ℝ) :
    momentMap 𝓘(ℝ) (Multiplicative ℝ) z translationGenerator = momentum z := by
  rw [momentMap_apply, fundamentalVectorField_multiplicative,
    tangentSpaceCastModel_translationGenerator, momentum_apply]

/-- *The lifted translation field is $`\partial_q`.* The fundamental vector field of the cotangent
lift of the translations of the line is the constant field $`\partial_q` of $`T\cdot\mathbb{R}`:
both are Hamiltonian vector fields of the momentum for the nondegenerate form $`\omega`. -/
theorem fundamentalVectorField_translationGenerator :
    fundamentalVectorField (𝓘(ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)) (M := CotangentBundle 𝓘(ℝ) ℝ)
      translationGenerator = partialQ := by
  have h := (isEquivariantMomentMap_momentMap (IG := 𝓘(ℝ)) (G := Multiplicative ℝ)
    (I := 𝓘(ℝ)) (M := ℝ)).isHamiltonianVectorField translationGenerator
  simp only [momentMap_translationGenerator, InfinitesimalAction.fundamental_apply] at h
  exact h.unique isSymplectic_symplecticForm.isNondegenerate isHamiltonianVectorField_momentum

/-- The form $`2 dq \land dp = 2 \omega` on $`T\cdot\mathbb{R}` is symplectic. -/
theorem isSymplectic_two_smul_symplecticForm :
    ((2 : ℝ) • symplecticForm 𝓘(ℝ) ℝ).IsSymplectic :=
  isSymplectic_symplecticForm.smul 2 two_ne_zero

/-- The form $`2 dq \land dp` takes the value $`2` on $`(\partial_q, \partial_p)`. -/
theorem eval₂_two_smul_symplecticForm_partialQ_partialP (z : CotangentBundle 𝓘(ℝ) ℝ) :
    SmoothBundleForm.eval₂ ((2 : ℝ) • symplecticForm 𝓘(ℝ) ℝ) z (partialQ z) (partialP z) = 2 := by
  rw [SmoothForm.eval₂_smul, eval₂_symplecticForm_partialQ_partialP, smul_eq_mul, mul_one]

/-- For the symplectic form $`2 dq \land dp`, the field $`\partial_q` is not the Hamiltonian vector
field of the momentum: $`2\,dq \land dp\,(\partial_q, \partial_p) = 2`, whereas
$`dp(\partial_p) = 1`. -/
theorem not_isHamiltonianVectorField_two_smul_symplecticForm_momentum :
    ¬ ((2 : ℝ) • symplecticForm 𝓘(ℝ) ℝ).IsHamiltonianVectorField momentum partialQ := by
  intro h
  have h₁ := SmoothTwoForm.isHamiltonianVectorField_iff.1 h ⟨0, 0⟩ (partialP _)
  rw [eval₂_two_smul_symplecticForm_partialQ_partialP, mvfderiv_momentum_partialP] at h₁
  norm_num at h₁

/-- *$`2 dq \land dp` fails the chart identity of the canonical form.* The symplectic form
$`2 dq \land dp` is not the linear form {name}`TauCeti.strongDualCotangentSymplecticForm` in every
preferred chart of $`T\cdot\mathbb{R}`, unlike the canonical form
({name}`TauCeti.CotangentBundle.inChartAt_symplecticForm_apply`). -/
theorem not_forall_inChartAt_two_smul_symplecticForm_apply :
    ¬ ∀ (z₀ : CotangentBundle 𝓘(ℝ) ℝ) (w : ℝ × (ℝ →L[ℝ] ℝ)),
      w ∈ (extChartAt (𝓘(ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)) z₀).target →
      ∀ v : Fin 2 → ℝ × (ℝ →L[ℝ] ℝ),
        RoughForm.inChartAt ((2 : ℝ) • symplecticForm 𝓘(ℝ) ℝ).val z₀ w v =
          strongDualCotangentSymplecticForm (v 0) (v 1) := by
  intro h
  set z₀ : CotangentBundle 𝓘(ℝ) ℝ := ⟨0, 0⟩
  -- At the centre of the chart at `z₀` the chart expression is the form itself.
  have h₁ := h z₀ _ (mem_extChartAt_target z₀) ![partialQ z₀, partialP z₀]
  rw [RoughForm.inChartAt_extChartAt_self] at h₁
  have h₂ := eval₂_two_smul_symplecticForm_partialQ_partialP z₀
  rw [SmoothBundleForm.eval₂_apply] at h₂
  -- The linear form takes the value `1` on `(∂_q, ∂_p) = ((1, 0), (0, 1))`.
  have h₃ : strongDualCotangentSymplecticForm (V := ℝ) (![partialQ z₀, partialP z₀] 0)
      (![partialQ z₀, partialP z₀] 1) = 1 := by
    rw [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero, partialQ_eq,
      partialP_eq, strongDualCotangentSymplecticForm_real_dq_dp]
  have h₄ : (2 : ℝ) = 1 := (h₂.symm.trans h₁).trans h₃
  norm_num at h₄

end TauCeti.Examples.CotangentCanonicalForm
