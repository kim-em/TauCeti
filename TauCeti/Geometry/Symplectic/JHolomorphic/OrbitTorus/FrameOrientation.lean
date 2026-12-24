/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.OrbitTorus.PeriodicOrientation
public import TauCeti.Geometry.Symplectic.JHolomorphic.OrbitTorus.Trivialization
import scripts.DocRoles

set_option doc.verso true

/-!
# The determinant signs of the orbit-torus operators of a surface map

Let $`x` be a periodic point of period $`d > 0` of a diffeomorphism of a surface preserving an area
form $`\sigma`, with linearized return map $`P = d\varphi^d_x` on the tangent plane $`V`, and let
$`K(t)` be the complex structures along the orbit, with the seam identity $`P K(t + d) = K(t) P`. A
_unitary frame_ is a $`C^1` path of isomorphisms $`\Phi(t) : W \to V`, complex linear for $`J_0` on
the model space $`W` and $`K(t)` on $`V`, pulling $`\sigma` back to
$`\langle J_0 \cdot, \cdot \rangle`, and compatible with the seam, $`P \Phi(t + d) = \Phi(t)`.
Unitary frames exist for every model space $`W` with an orthogonal complex structure $`J_0` of the
dimension of $`V`, such as $`W = \mathbb{C}` with $`J_0` multiplication by $`i`
({name}`TauCeti.exists_unitary_frame`). In such a frame the normal operator
$`\partial s + K(t) \partial t` of the orbit torus is conjugate to
$`\partial s + J_0 \partial t + S(t)` ({name}`TauCeti.orbitTorusVerticalOperator_frame_apply`), with
$`S` the connection of the frame ({name}`TauCeti.frameConnection`). Written as
$`\partial s + J_0 (\partial t - M(t))`, the form of {name}`TauCeti.periodicTorusOperator`, this is
the operator of the loop $`M(t) = J_0 S(t)`.

The determinant signs of these model operators are computed from the return map $`\Psi(d)` of the
loop equation $`\zeta' = M \zeta`: $`\operatorname{sgn} \det (1 - \Psi(d))` for the operator
periodic along both factors
({name}`TauCeti.sign_detLineEquivOfBijective_periodicTorusOperator_eq_sign_det`) and
$`\operatorname{sgn} \det (1 + \Psi(d))` for the one twisted along the orbit
({name}`TauCeti.sign_detLineEquivOfBijective_periodicTorusOperator_antiperiodicGaugeLoop_eq_sign_det`).
This file identifies these with the signs of the actual return map.

* *The loop.* $`M` is $`d`-periodic and continuous, so it is a loop on $`\mathbb{R} / d\mathbb{Z}`
  ({name}`TauCeti.exists_continuousMap_addCircle_eq_comp_frameConnection`). For a unitary frame from
  $`\mathbb{C}` it is infinitesimally symplectic,
  $`\operatorname{Im} \langle M v, w \rangle + \operatorname{Im} \langle v, M w \rangle = 0`,
  because $`S` is symmetric ({name}`TauCeti.im_inner_comp_frameConnection_add_eq_zero`); this is the
  hypothesis under which the model operators are Fredholm. It is linear in the loop, so it holds
  along the straight path $`\tau \mapsto \tau M` from the complex-linear zero loop to $`M`.
* *The return map.* The propagator of $`\zeta' = M \zeta` undoes the frame, so the seam identity
  gives $`\Phi(d) \Psi(d) = P \Phi(d)`
  ({name}`TauCeti.comp_dysonSeriesLeft_frameConnection_eq_comp`): $`\Psi(d)` is conjugate to $`P`,
  and $`\det (1 \mp \Psi(d)) = \det (1 \mp P)`
  ({name}`TauCeti.det_aeval_dysonSeriesLeft_frameConnection`).
* *The signs.* Along any path of infinitesimally symplectic loops from a complex-linear loop to
  $`M`, the complex orientation transports to an orientation of the determinant line of the
  untwisted operator of sign $`\operatorname{sgn} \det (1 - P)`
  ({forward}`TauCeti.sign_detLineEquivOfBijective_periodicTorusOperator_eq_sign_det_of_frame`), and
  to one of the operator twisted along the orbit of sign $`\operatorname{sgn} \det (1 + P)`, by
  {forward (full := TauCeti.sign_detLineEquivOfBijective_periodicTorusOperator_antiperiodicGaugeLoop_eq_sign_det_of_frame)}`sign_detLineEquivOfBijective_periodicTorusOperator_antiperiodicGaugeLoop_eq_sign_det_of_frame`.

So the signs of the two operators periodic along the circle factor do not depend on the frame, and
they are the signs
{name (scope := "TauCeti.Geometry.Symplectic.JHolomorphic.OrbitTorus.Weight")}`TauCeti.orbitTorusTwistSign`
attaches to the return map on the two sign characters trivial on the circle factor, which label the
orbit tori in the orbit zeta function
({name (scope := "TauCeti.Geometry.Symplectic.JHolomorphic.OrbitTorus.ClosedOrbit")}`TauCeti.SmoothMappingTorus.orbitZeta_closedOrbitHomologyClass_eq_mapRingHom_tprod_fixedPointDerivative`).
The two characters nontrivial on the circle factor have positive sign for every loop
({module -checked}`TauCeti.Geometry.Symplectic.JHolomorphic.OrbitTorus.AntiperiodicOrientation`).
The operators here are the Sobolev realizations of the model operators in the frame; the conjugation
by $`\Phi` is only the pointwise identity {name}`TauCeti.orbitTorusVerticalOperator_frame_apply` on
classical sections. Identifying these model operators with a Fredholm realization of the actual
normal operator of the orbit torus is not done here.

## Main results

* {forward}`TauCeti.sign_detLineEquivOfBijective_periodicTorusOperator_eq_sign_det_of_frame` and
  {forward (full := TauCeti.sign_detLineEquivOfBijective_periodicTorusOperator_antiperiodicGaugeLoop_eq_sign_det_of_frame)}`sign_detLineEquivOfBijective_periodicTorusOperator_antiperiodicGaugeLoop_eq_sign_det_of_frame`:
  the determinant signs $`\operatorname{sgn} \det (1 - P)` and $`\operatorname{sgn} \det (1 + P)`.

## References

* C. H. Taubes, _Counting pseudo-holomorphic submanifolds in dimension 4_,
  J. Differential Geom. 44 (1996), 818--893 (the determinant signs of the twisted normal operators
  of tori).
* E.-N. Ionel and T. H. Parker, _Gromov invariants and symplectic maps_, Math. Ann. 314 (1999),
  127--158, Lemma 3.2 (the local factors of the orbit tori of a mapping torus, read off from the
  return maps).
-/

public section

noncomputable section

open Complex ContinuousLinearMap
open Set (uIcc left_mem_uIcc right_mem_uIcc)
open scoped Real lp

namespace TauCeti

open CircleSobolev

section Sign

variable (d : ℝ) [Fact (0 < d)] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [FiniteDimensional ℂ F] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {ℓ : ℝ}
  {J₀ : F →L[ℝ] F} {Φ : ℝ → F →L[ℝ] V} {P : V →L[ℝ] V} {M : ℝ → C(AddCircle d, F →L[ℝ] F)}
  {a b : ℝ}

/-- The `L²` space of mode sequences, the target of `TauCeti.torusModeOperator`. -/
local notation "𝕐[" F "]" => ℓ²(ℕ, WithLp 2 (CircleSobolev 0 F × CircleSobolev 0 F))

/-- *The untwisted orbit-torus operator has determinant sign $`\operatorname{sgn} \det (1 - P)`.*
Let {lean}`Φ` be a $`C^1` frame compatible with the seam map {lean}`P`, $`P \Phi(t + d) = \Phi(t)`,
with $`J_0^2 = -1`, and let {lean}`M` be a path of infinitesimally symplectic loops, continuous on
$`[a, b]`, from a loop {lean}`M a` of complex-linear maps to the loop $`M b = J_0 S` of the frame.
If $`\partial s + J_0 (\partial t - M(b))` is bijective, every element {lean}`x` of its determinant
line in the orientation transported from the complex orientation of
$`\partial s + J_0 (\partial t - M(a))` reads, in the trivialization given by bijectivity, with the
sign of {lean}`det (1 - P)`. -/
theorem sign_detLineEquivOfBijective_periodicTorusOperator_eq_sign_det_of_frame (hℓ : ℓ ≠ 0)
    (hΦ1 : ContDiff ℝ 1 Φ) (hΦ : ∀ t, (Φ t).IsInvertible) (hJ₀sq : ∀ x, J₀ (J₀ x) = -x)
    (hseam : ∀ t, P ∘L Φ (t + d) = Φ t) (hM : ContinuousOn M (uIcc a b))
    (hMs : ∀ τ ∈ uIcc a b, ∀ t v w, (inner ℂ (M τ t v) w).im + (inner ℂ v (M τ t w)).im = 0)
    (hMa : ∀ t v, M a t (I • v) = I • M a t v)
    (hMb : ∀ t : ℝ, M b t = J₀ ∘L frameConnection J₀ Φ t)
    {f : CircleSobolev 1 F × torusModeSobolev F (periodicModeFrequency ℓ) →ₗ[ℂ]
      CircleSobolev 0 F × 𝕐[F]}
    (hf : f.restrictScalars ℝ = periodicTorusOperator d ℓ (M a))
    {z : (f.restrictScalars ℝ).detLine} (hz : f.IsComplexPositiveDetLine z)
    (hb : Function.Bijective (periodicTorusOperator d ℓ (M b)))
    {x : (periodicTorusOperator d ℓ (M b) :
      CircleSobolev 1 F × torusModeSobolev F (periodicModeFrequency ℓ) →ₗ[ℝ]
        CircleSobolev 0 F × 𝕐[F]).detLine} (hx : x ≠ 0)
    (hxz : rayOfNeZero ℝ x hx =
      detLineOrientationTransport (T := fun τ ↦ periodicTorusOperator d ℓ (M τ)) a b
        ((continuous_periodicTorusOperator d ℓ).comp_continuousOn hM)
        (fun τ hτ ↦ isFredholm_periodicTorusOperator d hℓ (M τ) (hMs τ hτ))
        (rayOfNeZero ℝ (LinearMap.detLineCongrOfEq hf z)
          (hz.detLineCongrOfEq_ne_zero_of_isFredholm hf
            (isFredholm_periodicTorusOperator d hℓ (M a) (hMs a left_mem_uIcc))))) :
    SignType.sign ((periodicTorusOperator d ℓ (M b) :
        CircleSobolev 1 F × torusModeSobolev F (periodicModeFrequency ℓ) →ₗ[ℝ]
          CircleSobolev 0 F × 𝕐[F]).detLineEquivOfBijective hb x) =
      SignType.sign (LinearMap.det (1 - (P : V →ₗ[ℝ] V))) := by
  rw [sign_detLineEquivOfBijective_periodicTorusOperator_eq_sign_det d hℓ hM hMs hMa hf hz hb hx
    hxz, funext hMb]
  congr 1
  have h := det_aeval_dysonSeriesLeft_frameConnection hΦ1 hΦ hJ₀sq hseam (1 - Polynomial.X)
  simpa only [map_sub (Polynomial.aeval _), map_one (Polynomial.aeval _), Polynomial.aeval_X]
    using h

/-- *The orbit-torus operator twisted along the orbit has determinant sign
$`\operatorname{sgn} \det (1 + P)`.* In the situation of
{name}`TauCeti.sign_detLineEquivOfBijective_periodicTorusOperator_eq_sign_det_of_frame`, on maps
periodic in $`s` and antiperiodic along the orbit, realized in the periodic gauge by the loops
{lean}`fun τ => TauCeti.CircleSobolev.antiperiodicGaugeLoop d (M τ)`: if the operator at {lean}`b`
is bijective, every element of its determinant line in the orientation transported from the complex
orientation at {lean}`a` reads, in the trivialization given by bijectivity, with the sign of
{lean}`det (1 + P)`.
-/
theorem
    sign_detLineEquivOfBijective_periodicTorusOperator_antiperiodicGaugeLoop_eq_sign_det_of_frame
    (hℓ : ℓ ≠ 0) (hΦ1 : ContDiff ℝ 1 Φ) (hΦ : ∀ t, (Φ t).IsInvertible)
    (hJ₀sq : ∀ x, J₀ (J₀ x) = -x) (hseam : ∀ t, P ∘L Φ (t + d) = Φ t)
    (hM : ContinuousOn M (uIcc a b))
    (hMs : ∀ τ ∈ uIcc a b, ∀ t v w, (inner ℂ (M τ t v) w).im + (inner ℂ v (M τ t w)).im = 0)
    (hMa : ∀ t v, M a t (I • v) = I • M a t v)
    (hMb : ∀ t : ℝ, M b t = J₀ ∘L frameConnection J₀ Φ t)
    {f : CircleSobolev 1 F × torusModeSobolev F (periodicModeFrequency ℓ) →ₗ[ℂ]
      CircleSobolev 0 F × 𝕐[F]}
    (hf : f.restrictScalars ℝ = periodicTorusOperator d ℓ (antiperiodicGaugeLoop d (M a)))
    {z : (f.restrictScalars ℝ).detLine} (hz : f.IsComplexPositiveDetLine z)
    (hb : Function.Bijective (periodicTorusOperator d ℓ (antiperiodicGaugeLoop d (M b))))
    {x : (periodicTorusOperator d ℓ (antiperiodicGaugeLoop d (M b)) :
      CircleSobolev 1 F × torusModeSobolev F (periodicModeFrequency ℓ) →ₗ[ℝ]
        CircleSobolev 0 F × 𝕐[F]).detLine} (hx : x ≠ 0)
    (hxz : rayOfNeZero ℝ x hx =
      detLineOrientationTransport
        (T := fun τ ↦ periodicTorusOperator d ℓ (antiperiodicGaugeLoop d (M τ))) a b
        ((continuous_periodicTorusOperator d ℓ).comp_continuousOn
          ((CircleSobolev.continuous_antiperiodicGaugeLoop d).comp_continuousOn hM))
        (fun τ hτ ↦ isFredholm_periodicTorusOperator d hℓ _
          (CircleSobolev.im_inner_antiperiodicGaugeLoop_add_eq_zero d (hMs τ hτ)))
        (rayOfNeZero ℝ (LinearMap.detLineCongrOfEq hf z)
          (hz.detLineCongrOfEq_ne_zero_of_isFredholm hf
            (isFredholm_periodicTorusOperator d hℓ _
              (CircleSobolev.im_inner_antiperiodicGaugeLoop_add_eq_zero d
                (hMs a left_mem_uIcc)))))) :
    SignType.sign ((periodicTorusOperator d ℓ (antiperiodicGaugeLoop d (M b)) :
        CircleSobolev 1 F × torusModeSobolev F (periodicModeFrequency ℓ) →ₗ[ℝ]
          CircleSobolev 0 F × 𝕐[F]).detLineEquivOfBijective hb x) =
      SignType.sign (LinearMap.det (1 + (P : V →ₗ[ℝ] V))) := by
  rw [sign_detLineEquivOfBijective_periodicTorusOperator_antiperiodicGaugeLoop_eq_sign_det d hℓ
    hM hMs hMa hf hz hb hx hxz, funext hMb]
  congr 1
  have h := det_aeval_dysonSeriesLeft_frameConnection hΦ1 hΦ hJ₀sq hseam (1 + Polynomial.X)
  simpa only [map_add (Polynomial.aeval _), map_one (Polynomial.aeval _), Polynomial.aeval_X]
    using h

end Sign

end TauCeti
