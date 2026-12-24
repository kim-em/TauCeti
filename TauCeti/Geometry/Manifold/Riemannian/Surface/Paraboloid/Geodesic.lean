/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Surface.Paraboloid.Polar
public import TauCeti.Geometry.Manifold.Riemannian.Surface.Revolution.EnergyMomentumMap
import scripts.DocRoles

set_option doc.verso true

/-!
# The radial equations of paraboloid geodesics

In polar coordinates $`(\theta, r)` away from its vertex, the paraboloid $`z = x^2 + y^2` has the
metric $`r^2 \, d\theta^2 + (1 + 4r^2) \, dr^2` of the surface of revolution of the profile
$`v \mapsto (v, v^2)` ({name}`TauCeti.Manifold.inner_fderiv_paraboloidGraph_polar`). The
energy–momentum map $`(E, L)` of its geodesic flow
({name}`TauCeti.SurfaceOfRevolution.geodesicEnergyMomentumMap`) consists of the energy
$`E = \tfrac{1}{2} (r^2 (\theta')^2 + (1 + 4r^2) (r')^2)` and the angular momentum
$`L = r^2 \theta'`, and both are constant along every geodesic. On the level set
$`\{E = E_0, L = a\}` the geodesic equations reduce to equations for the radius $`r` alone:

* the first-order radial equation $`(r')^2 = (2E_0 r^2 - a^2) / (r^2 (1 + 4r^2))`
  ({forward}`TauCeti.SurfaceOfRevolution.Paraboloid.sq_derivWithin_snd_eq`), which is
  $`(r')^2 = (r^2 - a^2) / (r^2 (1 + 4r^2))` at unit speed $`E_0 = \tfrac{1}{2}`;
* the second-order radial equation $`r'' = a^2 / (r^3 (1 + 4r^2)) - 4r (r')^2 / (1 + 4r^2)`
  ({forward}`TauCeti.SurfaceOfRevolution.Paraboloid.derivWithin_derivWithin_snd_eq`).

The radial velocity vanishes exactly where $`2E_0 r^2 = a^2`
({forward}`TauCeti.SurfaceOfRevolution.Paraboloid.derivWithin_snd_eq_zero_iff`), and there the
radial acceleration is $`r'' = 2E_0 / (r (1 + 4r^2))`, by
{forward}`TauCeti.SurfaceOfRevolution.Paraboloid.derivWithin_derivWithin_snd_eq_of_derivWithin_snd_eq_zero`;
for a unit-speed geodesic turning at the radius $`r = a > 0` this is $`1 / (a (1 + 4a^2)) > 0`. The
first-order equation only involves $`(r')^2`, so it does not determine the geodesics by itself: the
second-order equation is the one that makes the radius turn.

These equations are the first step of the proof that every nonmeridional geodesic of the
paraboloid meets itself infinitely often (Wilson, Problem 14).

## References

* L. I. Nicolaescu, _Lectures on the Geometry of Manifolds_,
  [electronic edition](https://academicweb.nd.edu/~lnicolae/Lectures.pdf),
  Theorem 5.1.17, p. 212 (Clairaut's relation, the conserved angular momentum $`r^2 \theta'`).
* P. M. H. Wilson,
  [_Differential Geometry, Examples 3_](https://www.dpmms.cam.ac.uk/~pmw1000/dg16.3.pdf),
  University of Cambridge, Part II, Lent 2016, Problem 14, p. 2.
-/

public noncomputable section

open Bundle Manifold TopologicalSpace
open scoped ContDiff

namespace TauCeti.SurfaceOfRevolution.Paraboloid

open TauCeti.Manifold

local notation "P" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, P)

variable {U : Opens P} [RiemannianBundle (fun p : U ↦ TangentSpace IP p)]
  [IsContMDiffRiemannianBundle IP 1 P (fun p : U ↦ TangentSpace IP p)]
  (hmetric : ∀ (p : U) (w z : TangentSpace IP p), inner ℝ w z =
    metric id (· ^ 2) p.val
      (NormedSpace.fromTangentSpace p.val (tangentSpaceOpenEquiv (I := IP) p w))
      (NormedSpace.fromTangentSpace p.val (tangentSpaceOpenEquiv (I := IP) p z)))
  {γ : ℝ → U} {s : Set ℝ}

include hmetric

/-- *The first-order radial equation.* Along a geodesic of the paraboloid in polar coordinates
$`(\theta, r)`, on a connected parameter set, whose energy and angular momentum are {lean}`E` and
{lean}`a` at one parameter, the radial velocity satisfies
$`(r')^2 = (2E r^2 - a^2) / (r^2 (1 + 4r^2))` at every parameter. At unit speed,
$`E = \tfrac{1}{2}`, this is $`(r')^2 = (r^2 - a^2) / (r^2 (1 + 4r^2))`. -/
theorem sq_derivWithin_snd_eq (hc : IsPreconnected s) (hγ : IsGeodesicCurveOn IP γ s)
    {t₀ t E a : ℝ} (ht₀ : t₀ ∈ s) (ht : t ∈ s)
    (h₀ : geodesicEnergyMomentumMap id (· ^ 2)
      ((γ t₀).val, derivWithin (fun r ↦ (γ r).val) s t₀) = ![E, a]) :
    (derivWithin (fun r ↦ (γ r).val) s t).2 ^ 2 =
      (2 * E * (γ t).val.2 ^ 2 - a ^ 2) / ((γ t).val.2 ^ 2 * (1 + 4 * (γ t).val.2 ^ 2)) := by
  have hx := (geodesicEnergyMomentumMap_eq_of_isGeodesicCurveOn hmetric
    (fun _ ↦ contDiffAt_id) (fun _ ↦ by fun_prop) hc hγ ht ht₀).trans h₀
  have h := sq_mul_profileSpeedSq_mul_sq_eq_of_geodesicEnergyMomentumMap_eq hx
  have hr := (radius_ne_zero_and_profileSpeedSq_pos hmetric (γ t)).1
  simp only [id_eq, profileSpeedSq_id_sq] at h hr
  rw [eq_div_iff (by positivity)]
  linear_combination h

/-- *The second-order radial equation.* Along a geodesic of the paraboloid in polar coordinates
$`(\theta, r)` whose angular momentum $`r^2 \theta'` is {lean}`a` at the parameter {lean}`t`, the
radial coordinate satisfies $`r'' = a^2 / (r^3 (1 + 4r^2)) - 4r (r')^2 / (1 + 4r^2)` there. -/
theorem derivWithin_derivWithin_snd_eq (hγ : IsGeodesicCurveOn IP γ s) {t a : ℝ} (ht : t ∈ s)
    (hL : angularMomentum id (γ t).val.2 (derivWithin (fun r ↦ (γ r).val) s t).1 = a) :
    (derivWithin (derivWithin (fun r ↦ (γ r).val) s) s t).2 =
      a ^ 2 / ((γ t).val.2 ^ 3 * (1 + 4 * (γ t).val.2 ^ 2)) -
        4 * (γ t).val.2 * (derivWithin (fun r ↦ (γ r).val) s t).2 ^ 2 /
          (1 + 4 * (γ t).val.2 ^ 2) := by
  have hsq : deriv (fun v : ℝ ↦ v ^ 2) = fun v ↦ 2 * v := by
    funext v
    simp
  rw [derivWithin_derivWithin_snd_eq_of_isGeodesicCurveOn hmetric (fun _ ↦ contDiffAt_id)
    (fun _ ↦ by fun_prop) hγ ht hL, hsq]
  simp only [deriv_id', deriv_const', profileSpeedSq_id_sq, id_eq, one_mul, mul_zero,
    deriv_const_mul_id', zero_add]
  ring

/-- *Turning points.* Along a geodesic of the paraboloid in polar coordinates $`(\theta, r)`, on a
connected parameter set, whose energy and angular momentum are {lean}`E` and {lean}`a` at one
parameter, the radial velocity vanishes exactly where $`2E r^2 = a^2`. At unit speed,
$`E = \tfrac{1}{2}`, these are the points of the circle $`r^2 = a^2`. -/
theorem derivWithin_snd_eq_zero_iff (hc : IsPreconnected s) (hγ : IsGeodesicCurveOn IP γ s)
    {t₀ t E a : ℝ} (ht₀ : t₀ ∈ s) (ht : t ∈ s)
    (h₀ : geodesicEnergyMomentumMap id (· ^ 2)
      ((γ t₀).val, derivWithin (fun r ↦ (γ r).val) s t₀) = ![E, a]) :
    (derivWithin (fun r ↦ (γ r).val) s t).2 = 0 ↔ 2 * E * (γ t).val.2 ^ 2 = a ^ 2 := by
  have hr : (γ t).val.2 ≠ 0 := (radius_ne_zero_and_profileSpeedSq_pos hmetric (γ t)).1
  have hden : (γ t).val.2 ^ 2 * (1 + 4 * (γ t).val.2 ^ 2) ≠ 0 := by positivity
  rw [← pow_eq_zero_iff two_ne_zero, sq_derivWithin_snd_eq hmetric hc hγ ht₀ ht h₀, div_eq_zero_iff,
    or_iff_left hden, sub_eq_zero]

/-- *The radial acceleration at a turning point.* Along a geodesic of the paraboloid in polar
coordinates $`(\theta, r)`, on a connected parameter set, whose energy and angular momentum are
{lean}`E` and {lean}`a` at one parameter, the radial acceleration is $`r'' = 2E / (r (1 + 4r^2))`
wherever the radial velocity vanishes. For a unit-speed geodesic turning at the radius $`r = a` this
is $`1 / (a (1 + 4a^2))`. -/
theorem derivWithin_derivWithin_snd_eq_of_derivWithin_snd_eq_zero (hc : IsPreconnected s)
    (hγ : IsGeodesicCurveOn IP γ s) {t₀ t E a : ℝ} (ht₀ : t₀ ∈ s) (ht : t ∈ s)
    (h₀ : geodesicEnergyMomentumMap id (· ^ 2)
      ((γ t₀).val, derivWithin (fun r ↦ (γ r).val) s t₀) = ![E, a])
    (hturn : (derivWithin (fun r ↦ (γ r).val) s t).2 = 0) :
    (derivWithin (derivWithin (fun r ↦ (γ r).val) s) s t).2 =
      2 * E / ((γ t).val.2 * (1 + 4 * (γ t).val.2 ^ 2)) := by
  have hx := (geodesicEnergyMomentumMap_eq_of_isGeodesicCurveOn hmetric
    (fun _ ↦ contDiffAt_id) (fun _ ↦ by fun_prop) hc hγ ht ht₀).trans h₀
  have hL : angularMomentum id (γ t).val.2 (derivWithin (fun r ↦ (γ r).val) s t).1 = a := by
    simpa using congrFun hx 1
  have hE := (derivWithin_snd_eq_zero_iff hmetric hc hγ ht₀ ht h₀).1 hturn
  have hr : (γ t).val.2 ≠ 0 := (radius_ne_zero_and_profileSpeedSq_pos hmetric (γ t)).1
  rw [derivWithin_derivWithin_snd_eq hmetric hγ ht hL, hturn, ← hE]
  field_simp
  ring

end TauCeti.SurfaceOfRevolution.Paraboloid
