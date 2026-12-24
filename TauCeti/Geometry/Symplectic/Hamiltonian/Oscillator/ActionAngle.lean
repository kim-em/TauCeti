/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.Oscillator.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.LinearAlgebra.BilinearForm.Isometry
import scripts.DocRoles

set_option doc.verso true

/-!
# Action–angle coordinates of the harmonic oscillator

A harmonic oscillator of mass $`m > 0` and angular frequency $`\nu > 0` has phase space the
standard symplectic plane $`\mathbb{R} \times \mathbb{R}` of positions $`q` and momenta $`p`, with
$`\omega_0 = dq \land dp`, and Hamiltonian

$`H(q, p) = p^2 / (2m) + m \nu^2 q^2 / 2`

({name}`TauCeti.oscillatorHamiltonian`, defined with Hamilton's equations $`q' = p / m`,
$`p' = -m \nu^2 q` in {module}`TauCeti.Geometry.Symplectic.Hamiltonian.Oscillator.Basic`).

Its action–angle parametrization ({forward}`TauCeti.oscillatorActionAngle`) is

$`(\theta, I) \mapsto (\sqrt{2I / (m \nu)} \sin \theta, \sqrt{2 m \nu I} \cos \theta)`.

For $`I > 0` this is a symplectic change of coordinates in which the oscillator becomes a uniform
rotation of the angle:

* it pulls $`H` back to $`\nu I`, so $`I` is the action $`E / \nu` of an orbit of energy $`E`;
* its derivative carries the standard form $`d\theta \land dI` to $`dq \land dp`, where $`\theta`
  plays the role of the position and $`I` that of the momentum, so $`\omega_0 = d\theta \land dI` in
  these coordinates;
* it carries the vector field $`\nu \partial_\theta` to the Hamiltonian vector field of $`H`, so
  $`t \mapsto (\theta + \nu t, I)` parametrizes an integral curve of Hamilton's equations through
  the point with coordinates $`(\theta, I)`.

The parametrization is $`2\pi`-periodic in $`\theta`. Conversely, every point of the plane has
action $`\operatorname{oscillatorAction}(m, \nu, x) = H(x) / \nu` and angle
{forward_lean}`TauCeti.oscillatorAngle m ν x`, a point of
{name}`Real.Angle` $`= \mathbb{R} / 2\pi\mathbb{Z}`, and is the image of every lift of its angle
together with its action. Off the origin, the action and the angle determine the point, so the
parametrization identifies $`\mathbb{R} \times (0, \infty)` modulo $`2\pi\mathbb{Z}` in the angle
with the punctured plane.

Every orbit of positive energy is periodic, with period lattice $`(2\pi / \nu) \mathbb{Z}`,
independent of the energy: the integral curve through $`(\theta, I)` returns to its starting point
at time $`t` exactly when $`t` is an integer multiple of $`2\pi / \nu`. Its action is the classical
loop integral $`I = \frac{1}{2\pi} \oint p \, dq` over one period.

For finitely many uncoupled oscillators, of masses $`m(i)` and frequencies $`\nu i`, applying the
parametrization in each phase plane at fixed actions $`I(i)` gives
{forward_lean}`TauCeti.oscillatorTorusEmbedding m ν I` from the angle torus
$`(\mathbb{R} / 2\pi\mathbb{Z})^\iota` to $`\iota \to \mathbb{R} \times \mathbb{R}`. For positive
masses, frequencies and actions it is a closed embedding onto the invariant torus
$`\{x \mid \forall i, \operatorname{oscillatorAction}(m(i), \nu(i), x(i)) = I(i)\}`.

## Main definitions

* {forward_lean}`TauCeti.oscillatorActionAngle m ν`: the action–angle parametrization.
* {forward_lean}`TauCeti.oscillatorAction m ν`, {forward_lean}`TauCeti.oscillatorAngle m ν`: the
  action and angle of a point.
* {forward_lean}`TauCeti.oscillatorTorusEmbedding m ν I`: the parametrization of an invariant torus
  of uncoupled oscillators by the angle torus.

## Main results

* {forward}`TauCeti.oscillatorHamiltonian_oscillatorActionAngle`: $`H` is $`\nu I` in action–angle
  coordinates.
* {forward}`TauCeti.stdSymplecticForm_fderiv_oscillatorActionAngle`: the parametrization is
  symplectic.
* {forward}`TauCeti.fderiv_oscillatorActionAngle_apply_frequency`: the Hamiltonian vector field is
  $`\nu \partial_\theta`.
* {forward}`TauCeti.hasDerivAt_oscillatorActionAngle`: $`t \mapsto (\theta + \nu t, I)` solves
  Hamilton's equations.
* {forward}`TauCeti.oscillatorActionAngle_eq_oscillatorActionAngle_iff`: off the origin, a point
  determines its action and its angle modulo $`2\pi`.
* {forward}`TauCeti.oscillatorActionAngle_oscillatorAction`: every point is the image of its angle
  and its action.
* {forward}`TauCeti.oscillatorActionAngle_add_eq_self_iff`: the period lattice is
  $`(2\pi / \nu) \mathbb{Z}`.
* {forward}`TauCeti.integral_oscillatorActionAngle_snd_mul_deriv_fst`: $`\oint p \, dq = 2\pi I`
  over one period.
* {forward}`TauCeti.isClosedEmbedding_oscillatorTorusEmbedding`,
  {forward}`TauCeti.range_oscillatorTorusEmbedding`: the angle torus is embedded onto the invariant
  torus of positive actions $`I`.

## References

* V. I. Arnold, _Mathematical Methods of Classical Mechanics_, second edition, Graduate Texts in
  Mathematics 60, Springer, 1989, §50 (action–angle variables of the harmonic oscillator).
* A. Cannas da Silva, _Lectures on Symplectic Geometry_, Lecture Notes in Mathematics 1764,
  Springer, 2001, §18.
-/

public section

noncomputable section

namespace TauCeti

open Real ContinuousLinearMap
open scoped Manifold ContDiff

variable {m ν : ℝ}

/-! ### The action–angle parametrization -/

/-- The *action–angle parametrization*
$`(\theta, I) \mapsto (\sqrt{2I / (m \nu)} \sin \theta, \sqrt{2 m \nu I} \cos \theta)` of the phase
plane of the harmonic oscillator of mass {lean}`m` and angular frequency {lean}`ν`. It is written as
$`(\sqrt{2I} \sin \theta / \sqrt{m \nu}, \sqrt{m \nu} \sqrt{2I} \cos \theta)`. -/
def oscillatorActionAngle (m ν : ℝ) (y : ℝ × ℝ) : ℝ × ℝ :=
  (√(2 * y.2) / √(m * ν) * Real.sin y.1, √(m * ν) * √(2 * y.2) * Real.cos y.1)

theorem oscillatorActionAngle_apply (m ν : ℝ) (y : ℝ × ℝ) :
    oscillatorActionAngle m ν y =
      (√(2 * y.2) / √(m * ν) * Real.sin y.1, √(m * ν) * √(2 * y.2) * Real.cos y.1) :=
  (rfl)

/-- The parametrization only depends on the angle modulo $`2\pi`. -/
theorem oscillatorActionAngle_eq_of_coe_eq {θ θ' : ℝ} (h : (θ : Real.Angle) = θ') (I : ℝ) :
    oscillatorActionAngle m ν (θ, I) = oscillatorActionAngle m ν (θ', I) := by
  have hs : Real.sin θ = Real.sin θ' := by rw [← Real.Angle.sin_coe, h, Real.Angle.sin_coe]
  have hc : Real.cos θ = Real.cos θ' := by rw [← Real.Angle.cos_coe, h, Real.Angle.cos_coe]
  simp [oscillatorActionAngle_apply, hs, hc]

/-- The parametrization vanishes where the action is nonpositive, or where $`m \nu` is nonpositive,
since then one of the two square roots is $`0`. -/
theorem oscillatorActionAngle_eq_zero (y : ℝ × ℝ) (h : y.2 ≤ 0 ∨ m * ν ≤ 0) :
    oscillatorActionAngle m ν y = 0 := by
  rcases h with h | h
  · simp [oscillatorActionAngle_apply, Real.sqrt_eq_zero_of_nonpos (by linarith : 2 * y.2 ≤ 0)]
  · simp [oscillatorActionAngle_apply, Real.sqrt_eq_zero_of_nonpos h]

/-- The parametrization vanishes unless both the action and $`m \nu` are positive. -/
theorem oscillatorActionAngle_eq_zero_of_not (y : ℝ × ℝ) (h : ¬(0 < y.2 ∧ 0 < m * ν)) :
    oscillatorActionAngle m ν y = 0 :=
  oscillatorActionAngle_eq_zero y ((not_and_or.1 h).imp not_lt.1 not_lt.1)

/-- At a fixed action {lean}`I`, the action–angle parametrization is $`2\pi`-periodic in the angle.
-/
theorem periodic_oscillatorActionAngle (m ν I : ℝ) :
    Function.Periodic (fun θ : ℝ ↦ oscillatorActionAngle m ν (θ, I)) (2 * π) :=
  fun θ ↦ by simp [oscillatorActionAngle_apply, Real.sin_add_two_pi, Real.cos_add_two_pi]

/-- In action–angle coordinates the energy is $`\nu I`. -/
theorem oscillatorHamiltonian_oscillatorActionAngle (hm : 0 < m) (hν : 0 < ν) {y : ℝ × ℝ}
    (hI : 0 ≤ y.2) : oscillatorHamiltonian m ν (oscillatorActionAngle m ν y) = ν * y.2 := by
  have hc : √(m * ν) ^ 2 = m * ν := sq_sqrt (by positivity)
  have hr : √(2 * y.2) ^ 2 = 2 * y.2 := sq_sqrt (by positivity)
  have hc0 : √(m * ν) ≠ 0 := by positivity
  rw [oscillatorHamiltonian_apply, oscillatorActionAngle_apply]
  field_simp
  rw [hc, hr]
  linear_combination 2 * m * ν * y.2 * (m * ν) * Real.sin_sq_add_cos_sq y.1 +
    2 * y.2 * Real.cos y.1 ^ 2 * (√(m * ν) ^ 2 + m * ν) * hc

/-- The real action–angle parametrization is smooth wherever the action is positive. -/
theorem contDiffOn_oscillatorActionAngle :
    ContDiffOn ℝ ∞ (oscillatorActionAngle m ν) {y | 0 < y.2} := by
  intro y hy
  have hr : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ ↦ √(2 * z.2)) y :=
    (contDiffAt_const.mul contDiffAt_snd).sqrt (mul_pos two_pos hy).ne'
  have heq : oscillatorActionAngle m ν = fun z : ℝ × ℝ ↦
      (√(2 * z.2) / √(m * ν) * Real.sin z.1, √(m * ν) * √(2 * z.2) * Real.cos z.1) :=
    funext (oscillatorActionAngle_apply m ν)
  rw [heq]
  exact ((hr.div_const _).mul (Real.contDiff_sin.contDiffAt.comp y contDiffAt_fst)).prodMk
    ((contDiffAt_const.mul hr).mul (Real.contDiff_cos.contDiffAt.comp y contDiffAt_fst))
    |>.contDiffWithinAt

/-- The derivative of the action–angle parametrization at a point of positive action. Writing
$`r = \sqrt{2I}` and $`c = \sqrt{m \nu}`, it sends $`(\delta\theta, \delta I)` to
$`(\delta\theta \, r \cos \theta / c + \delta I \sin \theta / (r c), -\delta\theta \, c r \sin \theta + \delta I \, c \cos \theta / r)`.
-/
theorem hasFDerivAt_oscillatorActionAngle (m ν : ℝ) {y : ℝ × ℝ} (hI : 0 < y.2) :
    HasFDerivAt (oscillatorActionAngle m ν)
      (((√(2 * y.2) * Real.cos y.1 / √(m * ν)) • fst ℝ ℝ ℝ +
          (Real.sin y.1 / (√(2 * y.2) * √(m * ν))) • snd ℝ ℝ ℝ).prod
        ((-(√(m * ν) * √(2 * y.2) * Real.sin y.1)) • fst ℝ ℝ ℝ +
          (√(m * ν) * Real.cos y.1 / √(2 * y.2)) • snd ℝ ℝ ℝ)) y := by
  by_cases hmν : 0 < m * ν
  swap
  · have hc : √(m * ν) = 0 := Real.sqrt_eq_zero_of_nonpos (not_lt.1 hmν)
    have h0 : oscillatorActionAngle m ν = fun _ ↦ 0 :=
      funext fun z ↦ oscillatorActionAngle_eq_zero z (.inr (not_lt.1 hmν))
    rw [h0]
    convert hasFDerivAt_const (0 : ℝ × ℝ) y using 1
    rw [hc]
    ext <;> simp
  have hc0 : √(m * ν) ≠ 0 := (Real.sqrt_pos.2 hmν).ne'
  have hsqrt : HasFDerivAt (fun z : ℝ × ℝ ↦ √(2 * z.2))
      ((1 / (2 * √(2 * y.2))) • ((2 : ℝ) • snd ℝ ℝ ℝ)) y :=
    ((hasFDerivAt_snd (p := y)).const_mul (2 : ℝ)).sqrt (mul_pos two_pos hI).ne'
  have hsin := (Real.hasDerivAt_sin y.1).comp_hasFDerivAt y (hasFDerivAt_fst (𝕜 := ℝ) (p := y))
  have hcos := (Real.hasDerivAt_cos y.1).comp_hasFDerivAt y (hasFDerivAt_fst (𝕜 := ℝ) (p := y))
  have h := ((hsqrt.mul_const (√(m * ν))⁻¹).mul hsin).prodMk ((hsqrt.const_mul √(m * ν)).mul hcos)
  refine (h.congr_fderiv ?_).congr_of_eventuallyEq (.of_forall fun z ↦ ?_)
  · ext <;> simp <;> field_simp
  · simp [oscillatorActionAngle_apply, div_eq_mul_inv]

/-- *The action–angle parametrization is symplectic*: at every point of positive action its
derivative pulls the standard form $`dq \land dp` back to the standard form $`d\theta \land dI`. -/
theorem stdSymplecticForm_fderiv_oscillatorActionAngle (hm : 0 < m) (hν : 0 < ν) {y : ℝ × ℝ}
    (hI : 0 < y.2) (u v : ℝ × ℝ) :
    stdSymplecticForm (fderiv ℝ (oscillatorActionAngle m ν) y u)
        (fderiv ℝ (oscillatorActionAngle m ν) y v) =
      stdSymplecticForm u v := by
  have hr0 : √(2 * y.2) ≠ 0 := by positivity
  have hc0 : √(m * ν) ≠ 0 := by positivity
  rw [(hasFDerivAt_oscillatorActionAngle m ν hI).fderiv]
  simp only [stdSymplecticForm_apply, RCLike.inner_apply, RCLike.conj_to_real,
    ContinuousLinearMap.prod_apply, add_apply, smul_apply, coe_fst', coe_snd', smul_eq_mul]
  field_simp
  linear_combination (u.1 * v.2 - u.2 * v.1) * √(2 * y.2) ^ 2 * Real.sin_sq_add_cos_sq y.1

/-- At positive action the real action–angle parametrization is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_oscillatorActionAngle (hm : 0 < m) (hν : 0 < ν)
    {y : ℝ × ℝ} (hy : 0 < y.2) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (oscillatorActionAngle m ν) y := by
  let L := fderiv ℝ (oscillatorActionAngle m ν) y
  let ι : (stdSymplecticForm (V := ℝ)).toBilinForm →bᵢ
      (stdSymplecticForm (V := ℝ)).toBilinForm :=
    { toLinearMap := L.toLinearMap
      map_app' := stdSymplecticForm_fderiv_oscillatorActionAngle hm hν hy }
  have hinj : Function.Injective L := ι.injective (stdSymplecticForm (V := ℝ)).nondegenerate.1
  let e := (LinearEquiv.ofBijective L.toLinearMap
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩).toContinuousLinearEquiv
  refine isLocalDiffeomorphAt_of_mfderiv_eq
    contDiffOn_oscillatorActionAngle.contMDiffOn (isOpen_lt continuous_const continuous_snd)
    hy BoundarylessManifold.isInteriorPoint (by simp)
    (e := (NormedSpace.fromTangentSpace y).trans
      (e.trans (NormedSpace.fromTangentSpace (oscillatorActionAngle m ν y)).symm)) ?_
  rw [mfderiv_eq_fderiv]
  -- The self-model tangent equivalences act as identities; `ofBijective` retains L's map.
  rfl

/-- Where the parametrization vanishes along the horizontal line through {lean}`y`, its derivative
vanishes in the $`\theta`-direction. -/
private theorem fderiv_oscillatorActionAngle_apply_frequency_of_eq_zero {y : ℝ × ℝ}
    (hz : ∀ a : ℝ, oscillatorActionAngle m ν (a, y.2) = 0) :
    fderiv ℝ (oscillatorActionAngle m ν) y (ν, 0) = 0 := by
  by_cases hd : DifferentiableAt ℝ (oscillatorActionAngle m ν) y
  · have hcurve : HasDerivAt (fun s : ℝ ↦ (y.1 + ν * s, y.2)) (ν, 0) 0 := by
      simpa only [mul_one] using
        (((hasDerivAt_id' (0 : ℝ)).const_mul ν).const_add y.1).prodMk (hasDerivAt_const 0 y.2)
    have hd' : HasFDerivAt (oscillatorActionAngle m ν) (fderiv ℝ (oscillatorActionAngle m ν) y)
        (y.1 + ν * 0, y.2) := by simpa using hd.hasFDerivAt
    have h1 := hd'.comp_hasDerivAt (0 : ℝ) hcurve
    have h2 : (oscillatorActionAngle m ν ∘ fun s : ℝ ↦ (y.1 + ν * s, y.2)) = fun _ ↦ 0 :=
      funext fun s ↦ hz _
    rw [h2] at h1
    exact h1.unique (hasDerivAt_const _ _)
  · simp [fderiv_zero_of_not_differentiableAt hd]

/-- *The Hamiltonian vector field is $`\nu \partial_\theta`*: the derivative of the parametrization
sends $`(\nu, 0)` to the Hamiltonian vector field of the energy. This is the interesting case at a
point of positive action; where the parametrization vanishes identically along the
$`\theta`-direction, both sides are $`0`. -/
theorem fderiv_oscillatorActionAngle_apply_frequency (m ν : ℝ) (y : ℝ × ℝ) :
    fderiv ℝ (oscillatorActionAngle m ν) y (ν, 0) =
      (stdSymplecticForm (V := ℝ)).hamiltonianVectorField (oscillatorHamiltonian m ν)
        (oscillatorActionAngle m ν y) := by
  by_cases h : 0 < y.2 ∧ 0 < m * ν
  · obtain ⟨hI, hmν⟩ := h
    have hc : √(m * ν) ^ 2 = m * ν := sq_sqrt hmν.le
    have hc0 : √(m * ν) ≠ 0 := (Real.sqrt_pos.2 hmν).ne'
    have hm0 : m ≠ 0 := left_ne_zero_of_mul hmν.ne'
    have hν0 : ν ≠ 0 := right_ne_zero_of_mul hmν.ne'
    rw [(hasFDerivAt_oscillatorActionAngle m ν hI).fderiv,
      stdSymplecticForm_hamiltonianVectorField_oscillatorHamiltonian, oscillatorActionAngle_apply]
    ext
    · simp
      field_simp
      linear_combination -Real.cos y.1 * hc
    · simp
      field_simp
      linear_combination Real.sin y.1 * hc
  · have hz (a : ℝ) : oscillatorActionAngle m ν (a, y.2) = 0 :=
      oscillatorActionAngle_eq_zero_of_not _ h
    have hy : oscillatorActionAngle m ν y = 0 := hz y.1
    rw [hy, stdSymplecticForm_hamiltonianVectorField_oscillatorHamiltonian]
    simp only [Prod.snd_zero, mul_zero, neg_zero, zero_div, Prod.fst_zero, Prod.mk_zero_zero]
    exact fderiv_oscillatorActionAngle_apply_frequency_of_eq_zero hz

/-- *Uniform rotation of the angle solves Hamilton's equations*: the curve
$`t \mapsto (\theta + \nu t, I)` in action–angle coordinates is an integral curve of the Hamiltonian
vector field of the energy. For $`I = 0` it is the constant curve at the equilibrium at the origin,
and so it is, by convention, whenever $`I \le 0` or $`m \nu \le 0`, where the parametrization
vanishes. -/
theorem hasDerivAt_oscillatorActionAngle (m ν θ I t : ℝ) :
    HasDerivAt (fun s ↦ oscillatorActionAngle m ν (θ + ν * s, I))
      ((stdSymplecticForm (V := ℝ)).hamiltonianVectorField (oscillatorHamiltonian m ν)
        (oscillatorActionAngle m ν (θ + ν * t, I))) t := by
  by_cases h : 0 < I ∧ 0 < m * ν
  swap
  · have h0 (s : ℝ) : oscillatorActionAngle m ν (s, I) = 0 :=
      oscillatorActionAngle_eq_zero_of_not _ h
    simp only [h0, stdSymplecticForm_hamiltonianVectorField_oscillatorHamiltonian, Prod.fst_zero,
      Prod.snd_zero, zero_div, mul_zero, neg_zero, Prod.mk_zero_zero]
    exact hasDerivAt_const t 0
  obtain ⟨hI, -⟩ := h
  have hcurve : HasDerivAt (fun s : ℝ ↦ (θ + ν * s, I)) (ν, 0) t := by
    simpa only [mul_one] using
      (((hasDerivAt_id' t).const_mul ν).const_add θ).prodMk (hasDerivAt_const t I)
  have hψ := hasFDerivAt_oscillatorActionAngle m ν (y := (θ + ν * t, I)) hI
  rw [← fderiv_oscillatorActionAngle_apply_frequency m ν, hψ.fderiv]
  exact hψ.comp_hasDerivAt t hcurve

/-! ### Action and angle of a point -/

/-- The *action* $`H / \nu` of a point of the phase plane of the harmonic oscillator. -/
def oscillatorAction (m ν : ℝ) (x : ℝ × ℝ) : ℝ :=
  oscillatorHamiltonian m ν x / ν

theorem oscillatorAction_apply (m ν : ℝ) (x : ℝ × ℝ) :
    oscillatorAction m ν x = oscillatorHamiltonian m ν x / ν :=
  (rfl)

/-- The complex number $`p / \sqrt{m \nu} + i \sqrt{m \nu} q` whose modulus and argument are
$`\sqrt{2I}` and the angle of $`(q, p)`. -/
private def oscillatorComplex (m ν : ℝ) (x : ℝ × ℝ) : ℂ :=
  ⟨x.2 / √(m * ν), √(m * ν) * x.1⟩

/-- The *angle* of a point of the phase plane of the harmonic oscillator, a point of
{name}`Real.Angle` $`= \mathbb{R} / 2\pi\mathbb{Z}`: the argument of
$`p / \sqrt{m \nu} + i \sqrt{m \nu} q`. -/
def oscillatorAngle (m ν : ℝ) (x : ℝ × ℝ) : Real.Angle :=
  Complex.arg (oscillatorComplex m ν x)

theorem oscillatorAngle_apply (m ν : ℝ) (x : ℝ × ℝ) :
    oscillatorAngle m ν x = (Complex.arg ⟨x.2 / √(m * ν), √(m * ν) * x.1⟩ : Real.Angle) :=
  (rfl)

/-- The angle of the origin is $`0`. -/
@[simp]
theorem oscillatorAngle_zero (m ν : ℝ) : oscillatorAngle m ν 0 = 0 := by
  have h : oscillatorComplex m ν 0 = 0 :=
    Complex.ext (by simp [oscillatorComplex]) (by simp [oscillatorComplex])
  rw [oscillatorAngle, h, Complex.arg_zero, Real.Angle.coe_zero]

private theorem norm_oscillatorComplex (hm : 0 < m) (hν : 0 < ν) (x : ℝ × ℝ) :
    ‖oscillatorComplex m ν x‖ = √(2 * oscillatorAction m ν x) := by
  have hc : √(m * ν) ^ 2 = m * ν := sq_sqrt (by positivity)
  have hc0 : √(m * ν) ≠ 0 := by positivity
  rw [Complex.norm_def, Complex.normSq_apply, oscillatorComplex, oscillatorAction_apply,
    oscillatorHamiltonian_apply]
  congr 1
  field_simp
  linear_combination (√(m * ν) ^ 2 * m * ν * x.1 ^ 2 - x.2 ^ 2) * hc

/-- The action is nonnegative. -/
theorem oscillatorAction_nonneg (hm : 0 < m) (hν : 0 < ν) (x : ℝ × ℝ) :
    0 ≤ oscillatorAction m ν x := by
  rw [oscillatorAction_apply, oscillatorHamiltonian_apply]
  positivity

/-- The action of the point with action–angle coordinates $`(\theta, I)` is $`I`. -/
@[simp]
theorem oscillatorAction_oscillatorActionAngle (hm : 0 < m) (hν : 0 < ν) {y : ℝ × ℝ}
    (hI : 0 ≤ y.2) : oscillatorAction m ν (oscillatorActionAngle m ν y) = y.2 := by
  rw [oscillatorAction_apply, oscillatorHamiltonian_oscillatorActionAngle hm hν hI,
    mul_div_cancel_left₀ _ hν.ne']

/-- The angle of the point with action–angle coordinates $`(\theta, I)`, $`I > 0`, is $`\theta`
modulo $`2\pi`. -/
@[simp]
theorem oscillatorAngle_oscillatorActionAngle (hm : 0 < m) (hν : 0 < ν) {y : ℝ × ℝ}
    (hI : 0 < y.2) : oscillatorAngle m ν (oscillatorActionAngle m ν y) = y.1 := by
  have hc0 : √(m * ν) ≠ 0 := by positivity
  have h : oscillatorComplex m ν (oscillatorActionAngle m ν y) =
      (√(2 * y.2) : ℝ) * (Real.Angle.cos y.1 + Real.Angle.sin y.1 * Complex.I) := by
    apply Complex.ext <;>
      simp [oscillatorComplex, oscillatorActionAngle_apply, Real.Angle.cos_coe,
        Real.Angle.sin_coe, Complex.cos_ofReal_re, Complex.sin_ofReal_re] <;> field_simp
  rw [oscillatorAngle, h, Complex.arg_mul_cos_add_sin_mul_I_coe_angle (by positivity)]

/-- *Every point is the image of its action and angle*: for every lift {lean}`θ` of the angle of
{lean}`x`, the point with action–angle coordinates $`(\theta, H x / \nu)` is {lean}`x`. This
includes the origin, whose action is $`0`. -/
theorem oscillatorActionAngle_oscillatorAction (hm : 0 < m) (hν : 0 < ν) {x : ℝ × ℝ} {θ : ℝ}
    (hθ : (θ : Real.Angle) = oscillatorAngle m ν x) :
    oscillatorActionAngle m ν (θ, oscillatorAction m ν x) = x := by
  have hc0 : √(m * ν) ≠ 0 := by positivity
  have hcos : Real.cos θ = Real.cos (Complex.arg (oscillatorComplex m ν x)) := by
    rw [← Real.Angle.cos_coe, hθ, oscillatorAngle, Real.Angle.cos_coe]
  have hsin : Real.sin θ = Real.sin (Complex.arg (oscillatorComplex m ν x)) := by
    rw [← Real.Angle.sin_coe, hθ, oscillatorAngle, Real.Angle.sin_coe]
  have hre := Complex.norm_mul_cos_arg (oscillatorComplex m ν x)
  have him := Complex.norm_mul_sin_arg (oscillatorComplex m ν x)
  rw [norm_oscillatorComplex hm hν] at hre him
  rw [oscillatorActionAngle_apply, hcos, hsin, mul_assoc, hre, div_mul_eq_mul_div, him]
  ext <;> simp [oscillatorComplex] <;> field_simp

/-- *Off the origin, a point determines its action and its angle.* A point {lean}`y` of positive
action has the same image as another point {lean}`y'` exactly when their actions agree and their
angles agree modulo $`2\pi`. -/
theorem oscillatorActionAngle_eq_oscillatorActionAngle_iff (hm : 0 < m) (hν : 0 < ν)
    {y y' : ℝ × ℝ} (hI : 0 < y.2) :
    oscillatorActionAngle m ν y = oscillatorActionAngle m ν y' ↔
      y.2 = y'.2 ∧ (y.1 : Real.Angle) = y'.1 := by
  refine ⟨fun h ↦ ?_, fun ⟨h₂, h₁⟩ ↦ ?_⟩
  · -- The image of `y` is nonzero, so `y'` has positive action too.
    have hI' : 0 < y'.2 := by
      by_contra hneg
      have h0 := oscillatorActionAngle_eq_zero (m := m) (ν := ν) y' (.inl (not_lt.1 hneg))
      have := oscillatorAction_oscillatorActionAngle hm hν hI.le
      rw [h, h0] at this
      simp [oscillatorAction_apply, oscillatorHamiltonian_apply] at this
      exact hI.ne' this.symm
    refine ⟨?_, ?_⟩
    · rw [← oscillatorAction_oscillatorActionAngle hm hν hI.le, h,
        oscillatorAction_oscillatorActionAngle hm hν hI'.le]
    · rw [← oscillatorAngle_oscillatorActionAngle hm hν hI, h,
        oscillatorAngle_oscillatorActionAngle hm hν hI']
  · rw [← Prod.mk.eta (p := y), ← Prod.mk.eta (p := y'), h₂,
      oscillatorActionAngle_eq_of_coe_eq h₁]

/-- The points of positive action are exactly the points off the origin. -/
theorem oscillatorAction_pos_iff (hm : 0 < m) (hν : 0 < ν) {x : ℝ × ℝ} :
    0 < oscillatorAction m ν x ↔ x ≠ 0 := by
  constructor
  · rintro h rfl
    simp [oscillatorAction_apply, oscillatorHamiltonian_apply] at h
  · intro h
    have hx : x.1 ≠ 0 ∨ x.2 ≠ 0 := by
      by_contra! h'
      exact h (Prod.ext h'.1 h'.2)
    rw [oscillatorAction_apply, oscillatorHamiltonian_apply]
    rcases hx with hx | hx <;> positivity

/-! ### The period lattice and the action integral -/

/-- *The period lattice of the harmonic oscillator* is $`(2\pi / \nu) \mathbb{Z}`: the integral
curve $`t \mapsto (\theta + \nu t, I)` of Hamilton's equations
({name}`TauCeti.hasDerivAt_oscillatorActionAngle`), $`I > 0`, is back at its starting point at time
{lean}`t` exactly when {lean}`t` is an integer multiple of $`2\pi / \nu`. The period does not depend
on the energy. -/
theorem oscillatorActionAngle_add_eq_self_iff (hm : 0 < m) (hν : 0 < ν) (θ : ℝ) {I : ℝ}
    (hI : 0 < I) (t : ℝ) :
    oscillatorActionAngle m ν (θ + ν * t, I) = oscillatorActionAngle m ν (θ, I) ↔
      t ∈ AddSubgroup.zmultiples (2 * π / ν) := by
  rw [oscillatorActionAngle_eq_oscillatorActionAngle_iff hm hν hI, Real.Angle.coe_add,
    add_eq_left, Real.Angle.coe_eq_zero_iff, AddSubgroup.mem_zmultiples_iff]
  simp only [true_and, zsmul_eq_mul]
  refine exists_congr fun n ↦ ?_
  rw [mul_div_assoc', div_eq_iff hν.ne', mul_comm t]

/-- *The action as a loop integral*: over one period of the orbit of action $`I \ge 0`,
parametrized by the angle, the integral $`\oint p \, dq` of the Liouville form is $`2\pi I`. -/
theorem integral_oscillatorActionAngle_snd_mul_deriv_fst (hm : 0 < m) (hν : 0 < ν) {I : ℝ}
    (hI : 0 ≤ I) :
    ∫ θ in (0 : ℝ)..2 * π, (oscillatorActionAngle m ν (θ, I)).2 *
        deriv (fun θ ↦ (oscillatorActionAngle m ν (θ, I)).1) θ =
      2 * π * I := by
  have hc0 : √(m * ν) ≠ 0 := by positivity
  have hr : √(2 * I) ^ 2 = 2 * I := sq_sqrt (by positivity)
  have hfst : (fun θ ↦ (oscillatorActionAngle m ν (θ, I)).1) =
      fun θ ↦ √(2 * I) / √(m * ν) * Real.sin θ := by
    ext θ
    simp [oscillatorActionAngle_apply]
  have hderiv (θ : ℝ) : deriv (fun θ ↦ (oscillatorActionAngle m ν (θ, I)).1) θ =
      √(2 * I) / √(m * ν) * Real.cos θ := by
    rw [hfst]
    exact ((Real.hasDerivAt_sin θ).const_mul _).deriv
  have hint (θ : ℝ) : (oscillatorActionAngle m ν (θ, I)).2 *
      deriv (fun θ ↦ (oscillatorActionAngle m ν (θ, I)).1) θ = 2 * I * Real.cos θ ^ 2 := by
    rw [hderiv, oscillatorActionAngle_apply]
    field_simp
    rw [hr]
  simp_rw [hint]
  rw [intervalIntegral.integral_const_mul, integral_cos_sq]
  simp
  ring

/-! ### Invariant tori of uncoupled oscillators -/

section InvariantTorus

open Set

variable {ι : Type*} {m ν I : ι → ℝ}

/-- The action–angle parametrization of the torus of actions {lean}`I`: the angle torus
$`(\mathbb{R} / 2\pi\mathbb{Z})^\iota` is sent to the point
$`\operatorname{oscillatorActionAngle}(m(i), \nu(i), (\varphi(i), I(i)))` in the $`i`-th phase
plane. For positive masses, frequencies and actions it is a closed embedding onto the invariant
torus $`\{x \mid \forall i, \operatorname{oscillatorAction}(m(i), \nu(i), x(i)) = I(i)\}`
({forward}`TauCeti.isClosedEmbedding_oscillatorTorusEmbedding`,
{forward}`TauCeti.range_oscillatorTorusEmbedding`).
-/
def oscillatorTorusEmbedding (m ν I : ι → ℝ) (φ : ι → AddCircle (2 * π)) :
    ι → ℝ × ℝ :=
  fun i ↦ (periodic_oscillatorActionAngle (m i) (ν i) (I i)).lift (φ i)

/-- The {lean}`i`-th coordinate of {name}`oscillatorTorusEmbedding` at an angle {lean}`a` whose
{lean}`i`-th entry is the class of $`\varphi : \mathbb{R}` is the action–angle parametrization at
{lean}`(φ, I i)`. This form applies to an arbitrary angle {lean}`a`; it is not a simp lemma because
{lean}`φ` does not occur on the left-hand side. -/
theorem oscillatorTorusEmbedding_apply_of_coe_eq {a : ι → AddCircle (2 * π)} {i : ι} {φ : ℝ}
    (h : (φ : AddCircle (2 * π)) = a i) :
    oscillatorTorusEmbedding m ν I a i = oscillatorActionAngle (m i) (ν i) (φ, I i) := by
  unfold oscillatorTorusEmbedding
  rw [← h]
  exact (periodic_oscillatorActionAngle _ _ _).lift_coe φ

/-- On angles lifted from $`\iota \to \mathbb{R}`, {name}`oscillatorTorusEmbedding` is the
action–angle parametrization in each coordinate. -/
@[simp]
theorem oscillatorTorusEmbedding_coe (m ν I : ι → ℝ) (φ : ι → ℝ) :
    oscillatorTorusEmbedding m ν I (fun i ↦ (φ i : AddCircle (2 * π))) =
      fun i ↦ oscillatorActionAngle (m i) (ν i) (φ i, I i) :=
  funext fun _ ↦ oscillatorTorusEmbedding_apply_of_coe_eq rfl

/-- The action–angle parametrization of a torus of actions is continuous. -/
theorem continuous_oscillatorTorusEmbedding (m ν I : ι → ℝ) :
    Continuous (oscillatorTorusEmbedding m ν I) := by
  refine continuous_pi fun i ↦ Continuous.comp ?_ (continuous_apply i)
  refine (QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples (2 * π))).continuous_iff.2 ?_
  have hc : Continuous fun φ : ℝ ↦ oscillatorActionAngle (m i) (ν i) (φ, I i) := by
    simp only [oscillatorActionAngle_apply]
    fun_prop
  exact hc.congr fun φ ↦ ((periodic_oscillatorActionAngle _ _ _).lift_coe φ).symm

/-- For positive masses, frequencies and actions, distinct angles give distinct points. -/
theorem injective_oscillatorTorusEmbedding (hm : ∀ i, 0 < m i) (hν : ∀ i, 0 < ν i)
    (hI : ∀ i, 0 < I i) : Function.Injective (oscillatorTorusEmbedding m ν I) := by
  intro a b hab
  funext i
  obtain ⟨α, hα⟩ := QuotientAddGroup.mk_surjective (a i)
  obtain ⟨β, hβ⟩ := QuotientAddGroup.mk_surjective (b i)
  have hab := congrFun hab i
  rw [oscillatorTorusEmbedding_apply_of_coe_eq hα, oscillatorTorusEmbedding_apply_of_coe_eq hβ]
    at hab
  have h := ((oscillatorActionAngle_eq_oscillatorActionAngle_iff (hm i) (hν i) (hI i)).1
    hab).2
  rw [← sub_eq_zero, ← Real.Angle.coe_sub, Real.Angle.coe_eq_zero_iff] at h
  rw [← hα, ← hβ, ← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  exact h

/-- For positive masses and frequencies and nonnegative actions {lean}`I`, the action–angle
parametrization covers exactly the level set of the actions {lean}`I`. -/
theorem range_oscillatorTorusEmbedding (hm : ∀ i, 0 < m i) (hν : ∀ i, 0 < ν i)
    (hI : ∀ i, 0 ≤ I i) :
    range (oscillatorTorusEmbedding m ν I) =
      {x | ∀ i, oscillatorAction (m i) (ν i) (x i) = I i} := by
  ext x
  constructor
  · rintro ⟨a, rfl⟩ i
    obtain ⟨φ, hφ⟩ := QuotientAddGroup.mk_surjective (a i)
    rw [oscillatorTorusEmbedding_apply_of_coe_eq hφ]
    exact oscillatorAction_oscillatorActionAngle (hm i) (hν i) (hI i)
  · intro hx
    refine ⟨fun i ↦ ((oscillatorAngle (m i) (ν i) (x i)).toReal : AddCircle (2 * π)), ?_⟩
    rw [oscillatorTorusEmbedding_coe]
    funext i
    rw [← hx i]
    exact oscillatorActionAngle_oscillatorAction (hm i) (hν i) (Real.Angle.coe_toReal _)

/-- For positive masses, frequencies and actions, the action–angle parametrization is a closed
embedding of the compact angle torus. -/
theorem isClosedEmbedding_oscillatorTorusEmbedding (hm : ∀ i, 0 < m i) (hν : ∀ i, 0 < ν i)
    (hI : ∀ i, 0 < I i) :
    Topology.IsClosedEmbedding (oscillatorTorusEmbedding m ν I) :=
  have : Fact (0 < 2 * π) := ⟨two_pi_pos⟩
  (continuous_oscillatorTorusEmbedding m ν I).isClosedEmbedding
    (injective_oscillatorTorusEmbedding hm hν hI)

end InvariantTorus

end TauCeti
