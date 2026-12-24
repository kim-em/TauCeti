/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Extend
public import TauCeti.Analysis.Calculus.ContinuousMap.Basic
public import TauCeti.Analysis.Sobolev.Circle.OfContinuousMap
import Mathlib.Topology.ContinuousMap.Units
import scripts.DocRoles

set_option doc.verso true

/-!
# Multiplication by a loop of real-linear maps on $`H^0`

Let $`F` be a finite-dimensional complex inner product space and
$`S : \operatorname{AddCircle}(T) \to (F \to_{L[\mathbb{R}]} F)` a continuous loop of
_real_-linear maps, such as a loop $`J_t` of almost complex structures or the linearization
$`S_t` of a Hamiltonian vector field along a periodic orbit. This file constructs the operator
of pointwise multiplication by $`S` on the whole space $`H^0(F) = L^2` of
{module}`TauCeti.Analysis.Sobolev.Circle.Basic`,

$`a \mapsto (t \mapsto S(t)(a(t)))`,

as a bounded real-linear operator $`\operatorname{mulLoopL2}(T, S) : H^0(F) \to H^0(F)`. Elements of
$`H^0` need not be continuous, and $`S` need not be complex linear, so this is neither a Fourier
multiplier nor a pointwise product of continuous representatives. It is the continuous extension of
the map sending the class of a continuous loop $`f` to the class of the continuous loop
$`t \mapsto S(t)(f(t))` ({forward}`TauCeti.CircleSobolev.mulLoopL2_ofContinuousMap`). The classes of
continuous loops are dense in $`H^0` ({name}`TauCeti.CircleSobolev.denseRange_ofContinuousMap`), and
by Parseval's identity pointwise domination of loops is domination in $`H^0`
({name}`TauCeti.CircleSobolev.norm_ofContinuousMap_le_of_forall_norm_le`), so the map extends, with
operator norm at most $`\sup_t \|S t\|` ({forward}`TauCeti.CircleSobolev.opNorm_mulLoopL2_le`).

The operator is the bounded unital algebra homomorphism from the continuous loops
$`\operatorname{AddCircle}(T)` to the continuous real-linear maps from $`F` to $`F`, to the
continuous real-linear operators on $`H^0(F)` ({forward}`TauCeti.CircleSobolev.mulLoopL2AlgHom`):
multiplication by a pointwise product is the composite of the multiplications. So a loop of
invertible maps acts invertibly ({forward}`TauCeti.CircleSobolev.isUnit_mulLoopL2`); for instance,
when $`J_t^2 = -1` for every $`t`, multiplication by $`-J_t` is invertible on $`H^0`, with inverse
the multiplication by $`J_t`. Pointwise adjoints for the real inner product of $`F` give adjoints
for the real inner product of $`H^0` ({forward}`TauCeti.CircleSobolev.inner_mulLoopL2_left`), and a
loop of isometries acts isometrically ({forward}`TauCeti.CircleSobolev.norm_mulLoopL2_apply`). So a
loop of complex structures $`J_t` that are orthogonal for the real inner product of $`F`, such as
the constant multiplication by $`i`, satisfies $`J_t^* = J_t^{-1} = -J_t` pointwise, and acts on
$`H^0` by an orthogonal and skew-adjoint operator.

This is the pointwise factor of the weak $`L^2` gradient $`-J_t (\gamma' - X_H)` of the symplectic
action functional, a map $`H^1 \to H^0`: on $`H^s` with $`s > 1/2` the operator is the
multiplication of continuous representatives
{name (scope := "TauCeti.Analysis.Sobolev.Circle.LinearODE.Basic")}`TauCeti.CircleSobolev.mulLoop`
({name (scope := "TauCeti.Analysis.Sobolev.Circle.LinearODE.Basic")}`TauCeti.CircleSobolev.mulLoopL2_inclusion`,
in {module -checked}`TauCeti.Analysis.Sobolev.Circle.LinearODE.Basic`), and it extends that
multiplication to the whole of $`H^0`, where the expression $`\gamma' - X_H` of a loop
$`\gamma \in H^1` takes its values.

## Main definitions

* {forward}`TauCeti.CircleSobolev.mulLoopL2` applied to $`T` and $`S`: multiplication by the loop
  $`S` on $`H^0(F)`.
* {forward}`TauCeti.CircleSobolev.mulLoopL2AlgHom` applied to $`T`: the same, as an algebra
  homomorphism in $`S`.

## Main statements

* {forward}`TauCeti.CircleSobolev.mulLoopL2_ofContinuousMap`: on the class of a continuous loop $`f`
  it is the class of the loop $`t \mapsto S(t)(f(t))`.
* {forward}`TauCeti.CircleSobolev.norm_mulLoopL2_apply_le`,
  {forward}`TauCeti.CircleSobolev.opNorm_mulLoopL2_le`: the bound by the uniform norm of the loop.
* {forward}`TauCeti.CircleSobolev.mulLoopL2_one`, {forward}`TauCeti.CircleSobolev.mulLoopL2_mul`: it
  is unital and multiplicative in the loop, and
  {forward}`TauCeti.CircleSobolev.continuous_mulLoopL2`: it depends continuously on the loop.
* {forward}`TauCeti.CircleSobolev.isUnit_mulLoopL2`: a loop of invertible maps acts invertibly.
* {forward}`TauCeti.CircleSobolev.inner_mulLoopL2_left`: pointwise adjoint loops act by adjoint
  operators.
* {forward}`TauCeti.CircleSobolev.norm_mulLoopL2_apply`: a loop of isometries acts isometrically.

## References

* D. Salamon, _Lectures on Floer homology_, in _Symplectic geometry and topology_, IAS/Park City
  Math. Ser. 7 (1999), Lecture 1 (the $`L^2` metric $`\int \omega(\xi, J_t \eta)\, dt` on loops and
  the gradient $`-J_t (\gamma' - X_H)` of the symplectic action).
-/

public section

noncomputable section

open ContinuousMap (applyContinuousLinearMap applyContinuousLinearMap_apply)

namespace TauCeti

namespace CircleSobolev

variable (T : ℝ) [Fact (0 < T)] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [FiniteDimensional ℂ F]

/-- A finite-dimensional complex space is complete, as the extension to $`H^0` needs. -/
local instance instCompleteSpaceLoopMultiplication : CompleteSpace F :=
  FiniteDimensional.completeSpace ℂ F

/-- Pointwise domination $`\|S t\| \le M` of a loop of real-linear maps gives the same domination of
the classes in $`H^0` of the loops $`t \mapsto S(t)(f(t))` and {lean}`f`. -/
private theorem norm_ofContinuousMap_apply_le {S : C(AddCircle T, F →L[ℝ] F)} {M : ℝ}
    (hM : ∀ t, ‖S t‖ ≤ M) (f : C(AddCircle T, F)) :
    ‖ofContinuousMap T (applyContinuousLinearMap S f)‖ ≤ M * ‖ofContinuousMap T f‖ :=
  norm_ofContinuousMap_le_of_forall_norm_le T ((norm_nonneg _).trans (hM 0)) fun x ↦ by
    rw [applyContinuousLinearMap_apply]
    exact (S x).le_of_opNorm_le (hM x) (f x)

/-- *Multiplication by a loop of real-linear maps on $`H^0`.* For a continuous loop {lean}`S` of
real-linear maps of {lean}`F`, the bounded real-linear operator $`a \mapsto (t \mapsto S(t)(a(t)))`
on $`H^0(F) = L^2`. It is the continuous extension, from the dense classes of continuous loops, of
the map sending the class of $`f` to the class of $`t \mapsto S(t)(f(t))`
({forward}`CircleSobolev.mulLoopL2_ofContinuousMap`). -/
def mulLoopL2 (S : C(AddCircle T, F →L[ℝ] F)) :
    CircleSobolev 0 F →L[ℝ] CircleSobolev 0 F :=
  (((ofContinuousMap T).restrictScalars ℝ ∘L applyContinuousLinearMap S).toLinearMap).extendOfNorm
    ((ofContinuousMap T).restrictScalars ℝ).toLinearMap

/-- *Characteristic equation of {name}`mulLoopL2`.* On the class of a continuous loop {lean}`f`,
multiplication by {lean}`S` is the class of the continuous loop $`t \mapsto S(t)(f(t))`. -/
@[simp]
theorem mulLoopL2_ofContinuousMap (S : C(AddCircle T, F →L[ℝ] F)) (f : C(AddCircle T, F)) :
    mulLoopL2 T S (ofContinuousMap T f) = ofContinuousMap T (applyContinuousLinearMap S f) :=
  LinearMap.extendOfNorm_eq (denseRange_ofContinuousMap T)
    ⟨‖S‖, norm_ofContinuousMap_apply_le T S.norm_coe_le_norm⟩ f

/-- If $`\|S t\| \le M` for every $`t`, multiplication by {lean}`S` changes the $`H^0` norm by a
factor at most {lean}`M`. -/
theorem norm_mulLoopL2_apply_le {S : C(AddCircle T, F →L[ℝ] F)} {M : ℝ} (hM : ∀ t, ‖S t‖ ≤ M)
    (a : CircleSobolev 0 F) : ‖mulLoopL2 T S a‖ ≤ M * ‖a‖ :=
  LinearMap.norm_extendOfNorm_apply_le (denseRange_ofContinuousMap T) M
    (norm_ofContinuousMap_apply_le T hM) a

/-- The operator norm of multiplication by {lean}`S` on $`H^0` is at most the uniform norm of
{lean}`S`. -/
theorem opNorm_mulLoopL2_le (S : C(AddCircle T, F →L[ℝ] F)) : ‖mulLoopL2 T S‖ ≤ ‖S‖ :=
  (mulLoopL2 T S).opNorm_le_bound (norm_nonneg S) (norm_mulLoopL2_apply_le T S.norm_coe_le_norm)

/-! ### Dependence on the loop -/

@[simp]
theorem mulLoopL2_zero : mulLoopL2 T (0 : C(AddCircle T, F →L[ℝ] F)) = 0 :=
  continuousLinearMap_ext_ofContinuousMap T fun f ↦ by simp

@[simp]
theorem mulLoopL2_add (S₁ S₂ : C(AddCircle T, F →L[ℝ] F)) :
    mulLoopL2 T (S₁ + S₂) = mulLoopL2 T S₁ + mulLoopL2 T S₂ :=
  continuousLinearMap_ext_ofContinuousMap T fun f ↦ by simp

@[simp]
theorem mulLoopL2_neg (S : C(AddCircle T, F →L[ℝ] F)) :
    mulLoopL2 T (-S) = -mulLoopL2 T S :=
  continuousLinearMap_ext_ofContinuousMap T fun f ↦ by simp

@[simp]
theorem mulLoopL2_sub (S₁ S₂ : C(AddCircle T, F →L[ℝ] F)) :
    mulLoopL2 T (S₁ - S₂) = mulLoopL2 T S₁ - mulLoopL2 T S₂ :=
  continuousLinearMap_ext_ofContinuousMap T fun f ↦ by simp

@[simp]
theorem mulLoopL2_smul (c : ℝ) (S : C(AddCircle T, F →L[ℝ] F)) :
    mulLoopL2 T (c • S) = c • mulLoopL2 T S :=
  continuousLinearMap_ext_ofContinuousMap T fun f ↦ by simp

/-- Multiplication by the constant identity loop is the identity of $`H^0`. -/
@[simp]
theorem mulLoopL2_one : mulLoopL2 T (1 : C(AddCircle T, F →L[ℝ] F)) = 1 :=
  continuousLinearMap_ext_ofContinuousMap T fun f ↦ by
    rw [mulLoopL2_ofContinuousMap, one_apply_eq_self]
    congr 1
    ext x
    simp [applyContinuousLinearMap_apply]

/-- Multiplication by a pointwise product of loops is the composite of the multiplications. -/
@[simp]
theorem mulLoopL2_mul (S₁ S₂ : C(AddCircle T, F →L[ℝ] F)) :
    mulLoopL2 T (S₁ * S₂) = mulLoopL2 T S₁ * mulLoopL2 T S₂ :=
  continuousLinearMap_ext_ofContinuousMap T fun f ↦ by
    rw [mul_apply_eq_comp, mulLoopL2_ofContinuousMap, mulLoopL2_ofContinuousMap,
      mulLoopL2_ofContinuousMap]
    congr 1
    ext x
    simp [applyContinuousLinearMap_apply]

/-- Multiplication by loops on $`H^0`, as a unital algebra homomorphism from the continuous loops
$`\operatorname{AddCircle}(T)` to the continuous real-linear maps from $`F` to $`F`, to the
continuous real-linear operators on $`H^0(F)`. -/
def mulLoopL2AlgHom :
    C(AddCircle T, F →L[ℝ] F) →ₐ[ℝ] (CircleSobolev 0 F →L[ℝ] CircleSobolev 0 F) where
  toFun := mulLoopL2 T
  map_one' := mulLoopL2_one T
  map_mul' := mulLoopL2_mul T
  map_zero' := mulLoopL2_zero T
  map_add' := mulLoopL2_add T
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, mulLoopL2_smul,
      mulLoopL2_one]

@[simp]
theorem coe_mulLoopL2AlgHom : ⇑(mulLoopL2AlgHom (F := F) T) = mulLoopL2 T :=
  (rfl)

/-- Multiplication by loops on $`H^0` depends continuously on the loop, for the uniform norm. -/
@[fun_prop]
theorem continuous_mulLoopL2 : Continuous (mulLoopL2 (F := F) T) :=
  (LipschitzWith.of_dist_le_mul (K := 1) (f := mulLoopL2 (F := F) T) fun S S' ↦ by
    rw [dist_eq_norm, dist_eq_norm S S', NNReal.coe_one, one_mul, ← mulLoopL2_sub]
    exact opNorm_mulLoopL2_le T (S - S')).continuous

/-- *A loop of invertible maps acts invertibly on $`H^0`.* If every $`S(t)` is invertible, so is
multiplication by {lean}`S`. -/
theorem isUnit_mulLoopL2 {S : C(AddCircle T, F →L[ℝ] F)} (hS : ∀ t, IsUnit (S t)) :
    IsUnit (mulLoopL2 T S) :=
  ((ContinuousMap.isUnit_iff_forall_isUnit S).2 hS).map (mulLoopL2AlgHom T).toMonoidHom

/-! ### The real inner product -/

/-- *Pointwise adjoints act by adjoint operators.* If $`S'(t)` is the adjoint of $`S(t)` for the
real inner product $`\operatorname{Re} \langle x, y \rangle` of {lean}`F` at every $`t`,
multiplication by {lean}`S'` is the adjoint of multiplication by {lean}`S` for the real inner
product of $`H^0`. -/
theorem inner_mulLoopL2_left {S S' : C(AddCircle T, F →L[ℝ] F)}
    (h : ∀ t x y, (inner ℂ (S t x) y).re = (inner ℂ x (S' t y)).re) (a b : CircleSobolev 0 F) :
    inner ℝ (mulLoopL2 T S a) b = inner ℝ a (mulLoopL2 T S' b) := by
  refine (denseRange_ofContinuousMap T).induction_on₂
    (p := fun a b ↦ inner ℝ (mulLoopL2 T S a) b = inner ℝ a (mulLoopL2 T S' b))
    (isClosed_eq (by fun_prop) (by fun_prop)) (fun f g ↦ ?_) a b
  simp only [mulLoopL2_ofContinuousMap, real_inner_ofContinuousMap,
    applyContinuousLinearMap_apply]
  congr 1
  funext x
  exact h x (f x) (g x)

/-- *A loop of isometries acts isometrically on $`H^0`.* -/
theorem norm_mulLoopL2_apply {S : C(AddCircle T, F →L[ℝ] F)} (hS : ∀ t x, ‖S t x‖ = ‖x‖)
    (a : CircleSobolev 0 F) : ‖mulLoopL2 T S a‖ = ‖a‖ := by
  refine (denseRange_ofContinuousMap T).induction_on a
    (isClosed_eq (by fun_prop) continuous_norm) fun f ↦ ?_
  rw [mulLoopL2_ofContinuousMap, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
    norm_ofContinuousMap_sq, norm_ofContinuousMap_sq]
  simp only [applyContinuousLinearMap_apply, hS]

end CircleSobolev

end TauCeti
