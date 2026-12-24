/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Circle.LinearODE.Antiperiodic
public import TauCeti.Geometry.Symplectic.JHolomorphic.OrbitTorus.PeriodicSobolev
import TauCeti.Data.SignType.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The orbit-torus operator twisted along the orbit

Let $`\gamma` be a closed orbit of the suspension flow of a surface diffeomorphism and
$`C = S^1 \times \gamma` its orbit torus in $`S^1 \times Y_{\varphi}`. In a unitary trivialization
of the normal bundle, the normal operator of $`C` is

$`D u = \partial s u + A u`,  $`A \zeta = J_0 (\zeta' - S \zeta)`,

where $`A` acts on loops in the coordinate $`t` of period $`T`, $`J_0` is multiplication by $`I` on
the fibre $`F` and $`S` is a loop of real-linear maps, infinitesimally symplectic for
$`\operatorname{Im} \langle \cdot, \cdot \rangle`; the return map of $`w' = S w` is $`P = \Psi(T)`.
Of the four real sign characters of the torus, the one twisted along $`\gamma` only makes $`D` act
on maps periodic of period $`\mathcal{l}` in $`s` and antiperiodic in $`t`,
$`u(s, t + T) = -u(s, t)`. The operator untwisted along $`\gamma` is compared with $`\det (1 - P)`
in {module}`TauCeti.Geometry.Symplectic.JHolomorphic.OrbitTorus.PeriodicSobolev`; this file compares
the one twisted along $`\gamma` with $`\det (1 + P)`.

*The realization.* Multiplication by the phase $`u(t) = \exp(\pi(i, t) / T)`, which changes sign
over one period, identifies maps periodic in $`t` with maps antiperiodic in $`t`. It commutes with
$`\partial s` and with $`J_0`, and $`\zeta' - S \zeta = u (\eta' - S_a \eta)` for $`\zeta = u \eta`,
where $`S_a` is the periodic loop {name}`TauCeti.CircleSobolev.antiperiodicGaugeLoop` applied to
$`T` and $`S` ({name}`TauCeti.CircleSobolev.hasDerivAt_antiperiodicGaugeLoop_add_iff`). So the
twisted operator is realized on Sobolev spaces of maps periodic in both variables as
$`\operatorname{periodicTorusOperator}(T, \mathcal{l}, \operatorname{antiperiodicGaugeLoop}(T, S))`,
the operator $`\partial s + J_0 (\partial t - S_a)`. The loop $`S_a` is infinitesimally symplectic
with $`S` ({name}`TauCeti.CircleSobolev.im_inner_antiperiodicGaugeLoop_add_eq_zero`), so every
result of {module}`TauCeti.Geometry.Symplectic.JHolomorphic.OrbitTorus.PeriodicSobolev` applies to
it: it is Fredholm of index zero ({name}`TauCeti.isFredholm_periodicTorusOperator`,
{name}`TauCeti.index_periodicTorusOperator`). The return map of $`S_a` is $`-P`
({name}`TauCeti.CircleSobolev.dysonSeriesLeft_antiperiodicGaugeLoop_period`), so
$`1 - \Psi_a(T) = 1 + P`.

*The comparison with $`\det (1 + P)`.*

* Its kernel consists of the maps $`(a, 0)` independent of $`s` for which $`\exp(\pi i t / T) a(t)`
  is an antiperiodic solution of $`\zeta' = S \zeta`
  ({forward}`TauCeti.periodicTorusOperator_antiperiodicGaugeLoop_eq_zero_iff`).
* Its determinant line is identified with that of the endomorphism $`1 + P` of $`F`
  ({forward}`TauCeti.detLinePeriodicTorusOperatorAntiperiodicGaugeLoopEquiv`).
* It is invertible exactly when $`\det (1 + P) \ne 0`
  ({forward}`TauCeti.isInvertible_periodicTorusOperator_antiperiodicGaugeLoop_iff_det_one_add_ne_zero`).
* When it is invertible, the orientation of its determinant line induced by $`1 + P` and the one
  given by bijectivity differ by the sign of $`\det (1 + P)`
  ({forward}`TauCeti.sign_detLineEndEquiv_detLinePeriodicTorusOperatorAntiperiodicGaugeLoopEquiv`).

*The reference operator.* For $`S = 0` the loop $`S_a` is the constant $`-(\pi i / T)`
({name}`TauCeti.CircleSobolev.antiperiodicGaugeLoop_zero`), and the twisted operator
$`\partial s + J_0 (\partial t + \pi i / T)` is complex linear
({forward}`TauCeti.periodicTorusOperator_antiperiodicGaugeLoop_zero_apply_smul`) and invertible
({forward}`TauCeti.isInvertible_periodicTorusOperator_antiperiodicGaugeLoop_zero`), since $`P = 1`
and $`\det (1 + 1) > 0`. The loop $`S_a` depends continuously on $`S`
({name}`TauCeti.CircleSobolev.continuous_antiperiodicGaugeLoop`), so along $`\tau \mapsto \tau S`
the twisted operators form a continuous path of Fredholm operators from this complex-linear
reference to $`D`.

## Main results

* {forward}`TauCeti.periodicTorusOperator_antiperiodicGaugeLoop_eq_zero_iff`: the kernel of the
  twisted operator.
* {forward}`TauCeti.detLinePeriodicTorusOperatorAntiperiodicGaugeLoopEquiv`: its determinant line is
  that of $`1 + P`.
* {forward}`TauCeti.isInvertible_periodicTorusOperator_antiperiodicGaugeLoop_iff_det_one_add_ne_zero`:
  it is invertible exactly when $`\det (1 + P) \ne 0`.
* {forward}`TauCeti.detLineEndEquiv_detLinePeriodicTorusOperatorAntiperiodicGaugeLoopEquiv`,
  {forward}`TauCeti.sign_detLineEndEquiv_detLinePeriodicTorusOperatorAntiperiodicGaugeLoopEquiv`:
  for bijective operators, the two orientations of the determinant line differ by the sign of
  $`\det (1 + P)`.
* {forward}`TauCeti.periodicTorusOperator_antiperiodicGaugeLoop_zero_apply_smul`,
  {forward}`TauCeti.isInvertible_periodicTorusOperator_antiperiodicGaugeLoop_zero`: the reference
  operator is complex linear and invertible.

## References

* C. H. Taubes, _Counting pseudo-holomorphic submanifolds in dimension 4_,
  J. Differential Geom. 44 (1996), 818--893 (the twisted normal operators of tori and their
  determinant signs).
* D. Salamon, _Lectures on Floer homology_, in Symplectic Geometry and Topology, IAS/Park City Math.
  Ser. 7 (1999), Lecture 2 (the operator $`J_0 \partial t + S` and the return map).
-/

public section

noncomputable section

open Complex
open LinearMap (ker range)
open scoped Real

namespace TauCeti

open CircleSobolev

section Operator

variable (T : ℝ) [hT : Fact (0 < T)] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [FiniteDimensional ℂ F]

/-- *The twisted reference operator is complex linear.* For $`S = 0` the operator
$`\partial s + J_0 (\partial t + \pi i / T)` on maps periodic in $`s` and antiperiodic in $`t`
commutes with multiplication by complex scalars, the complex structure of the Sobolev spaces acting
by $`J_0`. -/
theorem periodicTorusOperator_antiperiodicGaugeLoop_zero_apply_smul (ℓ : ℝ) (c : ℂ)
    (x : CircleSobolev 1 F × torusModeSobolev F (periodicModeFrequency ℓ)) :
    periodicTorusOperator T ℓ (antiperiodicGaugeLoop T 0) (c • x) =
      c • periodicTorusOperator T ℓ (antiperiodicGaugeLoop T 0) x := by
  rw [antiperiodicGaugeLoop_zero]
  exact periodicTorusOperator_apply_smul T ℓ (loopOperator_const_smul_id_apply_smul T _) c x

end Operator

section Inner

variable (T : ℝ) [hT : Fact (0 < T)] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [FiniteDimensional ℂ F] {ℓ : ℝ}

/-- *The kernel of the operator twisted along the orbit.* For $`\mathcal{l} \ne 0` and an
infinitesimally symplectic loop {lean}`S`, an element $`x = (a, y)` of the domain lies in the kernel
of $`\partial s + J_0 (\partial t - S_a)` exactly when it has no modes of nonzero frequency along
$`s`, $`y = 0`, and the continuous representative of $`a`, multiplied by $`\exp(\pi(i, t) / T)`,
solves $`\zeta' = S \zeta`. That product is antiperiodic in $`t`, so the kernel is the space of
antiperiodic solutions of $`\zeta' = S \zeta`. -/
theorem periodicTorusOperator_antiperiodicGaugeLoop_eq_zero_iff (hℓ : ℓ ≠ 0)
    (S : C(AddCircle T, F →L[ℝ] F))
    (hS : ∀ t v w, (inner ℂ (S t v) w).im + (inner ℂ v (S t w)).im = 0)
    (x : CircleSobolev 1 F × torusModeSobolev F (periodicModeFrequency ℓ)) :
    periodicTorusOperator T ℓ (antiperiodicGaugeLoop T S) x = 0 ↔ x.2 = 0 ∧ ∀ t : ℝ,
      HasDerivAt (fun y : ℝ ↦ cexp (↑(π / T * y) * I) • toContinuousMap T (by norm_num) x.1 y)
        (S t (cexp (↑(π / T * t) * I) • toContinuousMap T (by norm_num) x.1 t)) t := by
  have hinj := (isInvertible_torusModeOperator_periodic T hℓ _
    (im_inner_antiperiodicGaugeLoop_add_eq_zero T hS)).injective
  rw [periodicTorusOperator_apply, Prod.mk_eq_zero, smul_eq_zero, map_eq_zero_iff _ hinj,
    loopOperator_antiperiodicGaugeLoop_eq_zero_iff]
  simp only [I_ne_zero, false_or]
  exact and_comm

/-- *The determinant line of the operator twisted along the orbit.* For $`\mathcal{l} \ne 0` and an
infinitesimally symplectic loop {lean}`S`, the determinant line of
$`\partial s + J_0 (\partial t - S_a)` on maps periodic in $`s`
({name}`TauCeti.detLinePeriodicTorusOperatorEquiv` for the loop $`S_a`) is identified with the
determinant line of $`1 - \Psi_a(T) = 1 + P`, where $`P = \Psi(T)` and
$`\Psi` given by {name}`TauCeti.dysonSeriesLeft` of {lean}`S`
({name}`TauCeti.CircleSobolev.one_sub_dysonSeriesLeft_antiperiodicGaugeLoop_period`). -/
def detLinePeriodicTorusOperatorAntiperiodicGaugeLoopEquiv (hℓ : ℓ ≠ 0)
    (S : C(AddCircle T, F →L[ℝ] F))
    (hS : ∀ t v w, (inner ℂ (S t v) w).im + (inner ℂ v (S t w)).im = 0) :
    (periodicTorusOperator T ℓ (antiperiodicGaugeLoop T S)).toLinearMap.detLine ≃ₗ[ℝ]
      (1 + (↑(dysonSeriesLeft (fun t : ℝ ↦ S t) T) : F →ₗ[ℝ] F)).detLine :=
  (detLinePeriodicTorusOperatorEquiv T hℓ _ (im_inner_antiperiodicGaugeLoop_add_eq_zero T hS)).trans
    (LinearMap.detLineCongrOfEq (one_sub_dysonSeriesLeft_antiperiodicGaugeLoop_period T S))

/-- {name}`TauCeti.detLinePeriodicTorusOperatorAntiperiodicGaugeLoopEquiv` is the identification of
the determinant line with that of $`1 - \Psi_a(T)`, followed by the equality
$`1 - \Psi_a(T) = 1 + P`. -/
theorem detLinePeriodicTorusOperatorAntiperiodicGaugeLoopEquiv_apply (hℓ : ℓ ≠ 0)
    (S : C(AddCircle T, F →L[ℝ] F))
    (hS : ∀ t v w, (inner ℂ (S t v) w).im + (inner ℂ v (S t w)).im = 0)
    (x : (periodicTorusOperator T ℓ (antiperiodicGaugeLoop T S)).toLinearMap.detLine) :
    detLinePeriodicTorusOperatorAntiperiodicGaugeLoopEquiv T hℓ S hS x =
      LinearMap.detLineCongrOfEq (one_sub_dysonSeriesLeft_antiperiodicGaugeLoop_period T S)
        (detLinePeriodicTorusOperatorEquiv T hℓ _
          (im_inner_antiperiodicGaugeLoop_add_eq_zero T hS) x) :=
  (rfl)

/-- *The Fredholm alternative for the operator twisted along the orbit.* For $`\mathcal{l} \ne 0`
and an infinitesimally symplectic loop {lean}`S`, the operator
$`\partial s + J_0 (\partial t - S_a)` is invertible exactly when $`\det (1 + P) \ne 0`, where
$`P = \Psi(T)`. In the geometric application, the normal operator of an orbit torus twisted along
the orbit only is invertible exactly when the linearized return map of the orbit does not have $`-1`
as an eigenvalue. -/
theorem isInvertible_periodicTorusOperator_antiperiodicGaugeLoop_iff_det_one_add_ne_zero
    (hℓ : ℓ ≠ 0) (S : C(AddCircle T, F →L[ℝ] F))
    (hS : ∀ t v w, (inner ℂ (S t v) w).im + (inner ℂ v (S t w)).im = 0) :
    (periodicTorusOperator T ℓ (antiperiodicGaugeLoop T S)).IsInvertible ↔
      LinearMap.det (1 + (↑(dysonSeriesLeft (fun t : ℝ ↦ S t) T) : F →ₗ[ℝ] F)) ≠ 0 := by
  rw [isInvertible_periodicTorusOperator_iff_det_ne_zero T hℓ _
    (im_inner_antiperiodicGaugeLoop_add_eq_zero T hS),
    one_sub_dysonSeriesLeft_antiperiodicGaugeLoop_period]

/-- *The twisted reference operator is invertible.* For $`\mathcal{l} \ne 0` the operator
$`\partial s + J_0 (\partial t + \pi i / T)` on maps periodic in $`s` and antiperiodic in $`t` is
invertible: for $`S = 0` the return map is $`P = 1`, and
$`\det(1 + 1) = 2^{\dim_{\mathbb{R}} F} \ne 0`. -/
theorem isInvertible_periodicTorusOperator_antiperiodicGaugeLoop_zero (hℓ : ℓ ≠ 0) :
    (periodicTorusOperator T ℓ
      (antiperiodicGaugeLoop T (0 : C(AddCircle T, F →L[ℝ] F)))).IsInvertible := by
  rw [isInvertible_periodicTorusOperator_antiperiodicGaugeLoop_iff_det_one_add_ne_zero T hℓ 0
    (fun _ _ _ ↦ by simp)]
  have hΨ : dysonSeriesLeft (fun t : ℝ ↦ (0 : C(AddCircle T, F →L[ℝ] F)) t) T = 1 := by
    simp [dysonSeriesLeft_const]
  rw [hΨ, ContinuousLinearMap.toLinearMap_one, ← two_smul ℝ (1 : F →ₗ[ℝ] F), LinearMap.det_smul,
    map_one, mul_one]
  exact pow_ne_zero _ two_ne_zero

/-- *The determinant line of a nondegenerate operator twisted along the orbit.* Let
$`\partial s + J_0 (\partial t - S_a)` be bijective, equivalently $`\det (1 + P) \ne 0`.
Transporting its determinant line to that of $`1 + P`
({name}`TauCeti.detLinePeriodicTorusOperatorAntiperiodicGaugeLoopEquiv`) and applying the canonical
trivialization of the determinant line of an endomorphism ({name}`LinearMap.detLineEndEquiv`) gives
$`(\det (1 + P))^{-1}` times the trivialization of the determinant line of the bijective operator
({name}`LinearMap.detLineEquivOfBijective`). -/
theorem detLineEndEquiv_detLinePeriodicTorusOperatorAntiperiodicGaugeLoopEquiv (hℓ : ℓ ≠ 0)
    (S : C(AddCircle T, F →L[ℝ] F))
    (hS : ∀ t v w, (inner ℂ (S t v) w).im + (inner ℂ v (S t w)).im = 0)
    (hD : Function.Bijective (periodicTorusOperator T ℓ (antiperiodicGaugeLoop T S)).toLinearMap)
    (x : (periodicTorusOperator T ℓ (antiperiodicGaugeLoop T S)).toLinearMap.detLine) :
    LinearMap.detLineEndEquiv (1 + (↑(dysonSeriesLeft (fun t : ℝ ↦ S t) T) : F →ₗ[ℝ] F))
        (detLinePeriodicTorusOperatorAntiperiodicGaugeLoopEquiv T hℓ S hS x) =
      (LinearMap.det (1 + (↑(dysonSeriesLeft (fun t : ℝ ↦ S t) T) : F →ₗ[ℝ] F)))⁻¹ *
        (periodicTorusOperator T ℓ (antiperiodicGaugeLoop T S)).toLinearMap.detLineEquivOfBijective
          hD x := by
  rw [detLinePeriodicTorusOperatorAntiperiodicGaugeLoopEquiv_apply,
    LinearMap.detLineEndEquiv_detLineCongrOfEq,
    detLineEndEquiv_detLinePeriodicTorusOperatorEquiv T hℓ _ _ hD x,
    one_sub_dysonSeriesLeft_antiperiodicGaugeLoop_period]

/-- *The orientation sign of a nondegenerate operator twisted along the orbit.* In the situation of
{name}`TauCeti.detLineEndEquiv_detLinePeriodicTorusOperatorAntiperiodicGaugeLoopEquiv`, the
orientation of the determinant line of $`\partial s + J_0 (\partial t - S_a)` induced by the
canonical trivialization for $`1 + P` and the orientation given by bijectivity differ by the sign of
$`\det (1 + P)`. -/
theorem sign_detLineEndEquiv_detLinePeriodicTorusOperatorAntiperiodicGaugeLoopEquiv (hℓ : ℓ ≠ 0)
    (S : C(AddCircle T, F →L[ℝ] F))
    (hS : ∀ t v w, (inner ℂ (S t v) w).im + (inner ℂ v (S t w)).im = 0)
    (hD : Function.Bijective (periodicTorusOperator T ℓ (antiperiodicGaugeLoop T S)).toLinearMap)
    (x : (periodicTorusOperator T ℓ (antiperiodicGaugeLoop T S)).toLinearMap.detLine) :
    SignType.sign (LinearMap.detLineEndEquiv
          (1 + (↑(dysonSeriesLeft (fun t : ℝ ↦ S t) T) : F →ₗ[ℝ] F))
          (detLinePeriodicTorusOperatorAntiperiodicGaugeLoopEquiv T hℓ S hS x)) =
      SignType.sign (LinearMap.det (1 + (↑(dysonSeriesLeft (fun t : ℝ ↦ S t) T) : F →ₗ[ℝ] F))) *
        SignType.sign ((periodicTorusOperator T ℓ
          (antiperiodicGaugeLoop T S)).toLinearMap.detLineEquivOfBijective hD x) := by
  rw [detLineEndEquiv_detLinePeriodicTorusOperatorAntiperiodicGaugeLoopEquiv T hℓ S hS hD x,
    sign_mul, TauCeti.sign_inv]

end Inner

end TauCeti
