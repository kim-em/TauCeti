/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.ContinuousMap.Family
public import TauCeti.Analysis.Sobolev.Circle.LinearODE.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Periodic nonlinear first-order differential operators on the circle Sobolev spaces

Let $`E` be a finite-dimensional complex normed space and
$`v : \operatorname{AddCircle}(T) \times E \to E` a continuous time-dependent vector field on $`E`,
periodic of period $`T` in time. The first-order operator

$`F_v \gamma = \gamma' - v(t, \gamma)`

acts on $`E`-valued loops of period $`T`, and its zeros are the periodic orbits of $`v`. This file
realizes it on the Fourier-coefficient Sobolev spaces of
{module}`TauCeti.Analysis.Sobolev.Circle.Basic` as a map $`H^1(E) \to H^0(E)`
({forward}`TauCeti.CircleSobolev.vectorFieldOperator`), which loses one derivative. An element of
$`H^1` is a continuous loop, the field is evaluated along it pointwise, and the resulting continuous
loop is sent to $`H^0(E)` by its Fourier coefficients
({name}`TauCeti.CircleSobolev.ofContinuousMap`); this only uses that $`v` is continuous.

When the field is differentiable in space, with a continuous derivative $`D(t, x)` of $`v(t, \cdot)`
at $`x`, the operator is continuously differentiable, and its derivative at $`\gamma` is the
periodic linear operator $`\zeta \mapsto \zeta' - D(t, \gamma(t)) \zeta` of the linearized equation
along $`\gamma` ({name}`TauCeti.CircleSobolev.loopOperator`). That operator is Fredholm of index
zero, invertible exactly when the linearized equation has no nonzero periodic solution. So the zeros
of $`F_v` at which its derivative is invertible are the periodic orbits of $`v` that are
nondegenerate in this sense. In Floer theory, for the Hamiltonian vector field of a time-dependent
Hamiltonian, $`F_v` is the expression $`\gamma' - X_{H_t}(\gamma)` which, up to the pointwise
complex structure $`J_t`, is the $`L^2` gradient of the action functional; its derivative at an
orbit is the loop operator which, composed with $`J_t`, is the asymptotic operator of the orbit.

The derivative is computed from the superposition operator $`f \mapsto (t \mapsto v(t, f(t)))` on
continuous loops ({name}`ContinuousMap.hasFDerivAt_comp_prodMk`), between the bounded inclusion
$`H^1 \to C` and the bounded map $`C \to H^0`.

## Main definitions

* {forward}`TauCeti.CircleSobolev.vectorFieldOperator` applied to $`T` and $`v`: the operator
  $`\gamma \mapsto \gamma' - v(t, \gamma)`, $`H^1(E) \to H^0(E)`.

## Main statements

* {forward}`TauCeti.CircleSobolev.vectorFieldOperator_eq_loopOperator`: for a field linear in space,
  $`v(t, x) = S_t x`, it is the linear operator {name}`TauCeti.CircleSobolev.loopOperator` applied
  to $`T` and $`S`.
* {forward}`TauCeti.CircleSobolev.vectorFieldOperator_eq_zero_iff`: its zeros are the elements whose
  continuous representative solves $`\gamma' = v(t, \gamma)` classically, and every continuous
  periodic solution arises this way
  ({forward}`TauCeti.CircleSobolev.exists_toContinuousMap_eq_and_vectorFieldOperator_eq_zero`).
* {forward}`TauCeti.CircleSobolev.hasFDerivAt_vectorFieldOperator`,
  {forward}`TauCeti.CircleSobolev.hasStrictFDerivAt_vectorFieldOperator`,
  {forward}`TauCeti.CircleSobolev.contDiff_vectorFieldOperator`: it is $`C^1`, with derivative at
  $`\gamma` the loop operator of the linearized field $`D(t, \gamma(t))`.
* {forward}`TauCeti.CircleSobolev.isInvertible_fderiv_vectorFieldOperator_iff`: its derivative at
  $`\gamma` is invertible exactly when the linearized equation $`\zeta' = D(t, \gamma(t)) \zeta` has
  no nonzero continuous periodic solution.

## References

* D. Salamon, _Lectures on Floer homology_, in _Symplectic geometry and topology_, IAS/Park City
  Math. Ser. 7 (1999), Lecture 1 (the gradient of the action functional on the loop space) and
  Lecture 2 (its linearization $`J_0 \partial_t + S` on $`W^{1,2}(S^1)` and its invertibility at
  nondegenerate orbits).
-/

public section

noncomputable section

open ContinuousMap (applyContinuousLinearMap applyContinuousLinearMap_apply)

namespace TauCeti

namespace CircleSobolev

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable (T : ℝ) [hT : Fact (0 < T)]

/-- The periodic first-order operator $`\gamma \mapsto \gamma' - v(t, \gamma)`,
$`H^1(E) \to H^0(E)`, for a continuous time-dependent vector field {lean}`v` on {lean}`E`, periodic
in time: the field is evaluated pointwise along the continuous representative of $`\gamma`, and the
resulting continuous loop is read in $`H^0(E)`. -/
def vectorFieldOperator (v : C(AddCircle T × E, E)) (a : CircleSobolev 1 E) : CircleSobolev 0 E :=
  derivative T (show (0 : ℝ) + 1 ≤ 1 by norm_num) a -
    ofContinuousMap T (v.comp ((ContinuousMap.id _).prodMk (toContinuousMap T (by norm_num) a)))

theorem vectorFieldOperator_apply (v : C(AddCircle T × E, E)) (a : CircleSobolev 1 E) :
    vectorFieldOperator T v a =
      derivative T (show (0 : ℝ) + 1 ≤ 1 by norm_num) a -
        ofContinuousMap T
          (v.comp ((ContinuousMap.id _).prodMk (toContinuousMap T (by norm_num) a))) :=
  (rfl)

/-- *A field linear in space gives the loop operator.* If $`v(t, x) = S_t x` for a continuous loop
{lean}`S` of real-linear maps, then $`\gamma \mapsto \gamma' - v(t, \gamma)` is the linear operator
$`\gamma \mapsto \gamma' - S_t \gamma`. -/
theorem vectorFieldOperator_eq_loopOperator {v : C(AddCircle T × E, E)}
    {S : C(AddCircle T, E →L[ℝ] E)} (hv : ∀ t x, v (t, x) = S t x) :
    vectorFieldOperator T v = loopOperator T S := by
  funext a
  rw [vectorFieldOperator_apply, loopOperator_apply, mulLoop_apply]
  congr 2
  ext t
  simp [hv]

/-- *The zeros of $`\gamma \mapsto \gamma' - v(t, \gamma)`.* An element $`a \in H^1(E)` is a zero
exactly when its continuous representative $`\gamma` solves $`\gamma' = v(t, \gamma)` classically.
-/
theorem vectorFieldOperator_eq_zero_iff (v : C(AddCircle T × E, E)) (a : CircleSobolev 1 E) :
    vectorFieldOperator T v a = 0 ↔ ∀ x : ℝ,
      HasDerivAt (fun y : ℝ ↦ toContinuousMap T (by norm_num) a y)
        (v (x, toContinuousMap T (by norm_num) a x)) x := by
  rw [vectorFieldOperator_apply, sub_eq_zero]
  refine ⟨fun h x ↦ by simpa using hasDerivAt_toContinuousMap_of_derivative_eq T a _ h x,
    fun h ↦ ?_⟩
  obtain ⟨b, hb, hdb⟩ := exists_toContinuousMap_eq_and_derivative_eq T
    (toContinuousMap T (by norm_num) a)
    (v.comp ((ContinuousMap.id _).prodMk (toContinuousMap T (by norm_num) a)))
    fun x ↦ by simpa using h x
  rwa [toContinuousMap_injective T _ hb] at hdb

/-- *Every periodic solution is a zero.* A continuous loop {lean}`γ` that solves
$`\gamma' = v(t, \gamma)` classically is the continuous representative of a zero of
$`\gamma \mapsto \gamma' - v(t, \gamma)` in $`H^1(E)`. -/
theorem exists_toContinuousMap_eq_and_vectorFieldOperator_eq_zero (v : C(AddCircle T × E, E))
    (γ : C(AddCircle T, E)) (hγ : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ γ y) (v (x, γ x)) x) :
    ∃ a : CircleSobolev 1 E, toContinuousMap T (by norm_num) a = γ ∧
      vectorFieldOperator T v a = 0 := by
  obtain ⟨a, ha, hda⟩ := exists_toContinuousMap_eq_and_derivative_eq T γ
    (v.comp ((ContinuousMap.id _).prodMk γ)) fun x ↦ by simpa using hγ x
  exact ⟨a, ha, by rw [vectorFieldOperator_apply, hda, ha, sub_self]⟩

section Derivative

variable {v : C(AddCircle T × E, E)} {D : C(AddCircle T × E, E →L[ℝ] E)}

/-- *The derivative of $`\gamma \mapsto \gamma' - v(t, \gamma)`.* If each $`v(t, \cdot)` has
derivative $`D(t, x)` at every $`x`, for a continuous family {lean}`D`, then the derivative at
$`a \in H^1(E)`, with continuous representative $`\gamma`, is the loop operator
$`\zeta \mapsto \zeta' - D(t, \gamma(t)) \zeta`. -/
theorem hasFDerivAt_vectorFieldOperator
    (hv : ∀ t x, HasFDerivAt (fun y ↦ v (t, y)) (D (t, x)) x) (a : CircleSobolev 1 E) :
    HasFDerivAt (vectorFieldOperator T v)
      (loopOperator T (D.comp ((ContinuousMap.id _).prodMk (toContinuousMap T (by norm_num) a))))
      a := by
  have h := ((derivative T (show (0 : ℝ) + 1 ≤ 1 by norm_num)).restrictScalars ℝ).hasFDerivAt.sub
    (((ofContinuousMap T).restrictScalars ℝ).hasFDerivAt.comp a
      ((ContinuousMap.hasFDerivAt_comp_prodMk hv _).comp a
        ((toContinuousMap (E := E) T (by norm_num)).restrictScalars ℝ).hasFDerivAt))
  refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun b ↦ ?_)).congr_fderiv ?_
  · simp [vectorFieldOperator_apply]
  · ext b : 1
    simp [loopOperator_apply, mulLoop_apply]

/-- The derivatives of $`\gamma \mapsto \gamma' - v(t, \gamma)` depend continuously on the point, in
operator norm. -/
theorem continuous_loopOperator_comp_prodMk (D : C(AddCircle T × E, E →L[ℝ] E)) :
    Continuous fun a : CircleSobolev 1 E ↦ loopOperator T
      (D.comp ((ContinuousMap.id _).prodMk (toContinuousMap T (by norm_num) a))) :=
  (continuous_loopOperator T).comp
    ((ContinuousMap.continuous_comp_prodMk D).comp (toContinuousMap T (by norm_num)).continuous)

/-- *$`\gamma \mapsto \gamma' - v(t, \gamma)` is strictly differentiable*, with the derivative of
{name}`TauCeti.CircleSobolev.hasFDerivAt_vectorFieldOperator`. -/
theorem hasStrictFDerivAt_vectorFieldOperator
    (hv : ∀ t x, HasFDerivAt (fun y ↦ v (t, y)) (D (t, x)) x) (a : CircleSobolev 1 E) :
    HasStrictFDerivAt (vectorFieldOperator T v)
      (loopOperator T (D.comp ((ContinuousMap.id _).prodMk (toContinuousMap T (by norm_num) a))))
      a :=
  hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt
    (Filter.Eventually.of_forall (hasFDerivAt_vectorFieldOperator T hv))
    (continuous_loopOperator_comp_prodMk T D).continuousAt

/-- *$`\gamma \mapsto \gamma' - v(t, \gamma)` is $`C^1`* when the field is differentiable in space
with a continuous derivative. -/
theorem contDiff_vectorFieldOperator
    (hv : ∀ t x, HasFDerivAt (fun y ↦ v (t, y)) (D (t, x)) x) :
    ContDiff ℝ 1 (vectorFieldOperator T v) :=
  contDiff_one_iff_hasFDerivAt.2
    ⟨_, continuous_loopOperator_comp_prodMk T D, hasFDerivAt_vectorFieldOperator T hv⟩

/-- *The derivative of $`\gamma \mapsto \gamma' - v(t, \gamma)` at {lean}`a`.* -/
theorem fderiv_vectorFieldOperator
    (hv : ∀ t x, HasFDerivAt (fun y ↦ v (t, y)) (D (t, x)) x) (a : CircleSobolev 1 E) :
    fderiv ℝ (vectorFieldOperator T v) a =
      loopOperator T (D.comp ((ContinuousMap.id _).prodMk (toContinuousMap T (by norm_num) a))) :=
  (hasFDerivAt_vectorFieldOperator T hv a).fderiv

/-- *Invertibility of the derivative.* The derivative of $`\gamma \mapsto \gamma' - v(t, \gamma)` at
$`a \in H^1(E)`, with continuous representative $`\gamma`, is invertible exactly when the linearized
equation $`\zeta' = D(t, \gamma(t)) \zeta` has no nonzero continuous periodic solution. -/
theorem isInvertible_fderiv_vectorFieldOperator_iff
    (hv : ∀ t x, HasFDerivAt (fun y ↦ v (t, y)) (D (t, x)) x) (a : CircleSobolev 1 E) :
    (fderiv ℝ (vectorFieldOperator T v) a).IsInvertible ↔
      ∀ ζ : C(AddCircle T, E), (∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ ζ y)
        (D (x, toContinuousMap T (by norm_num) a x) (ζ x)) x) → ζ = 0 := by
  rw [fderiv_vectorFieldOperator T hv, isInvertible_loopOperator_iff]
  simp

end Derivative

end CircleSobolev

end TauCeti
