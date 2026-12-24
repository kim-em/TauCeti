/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.DysonSeries.Parameter
public import TauCeti.Geometry.Symplectic.Floer.AsymptoticOperator
import scripts.DocRoles

set_option doc.verso true

/-!
# Crossing forms of families of asymptotic operators and of their return maps

Let $`(V, \omega)` be a finite-dimensional symplectic vector space and $`S \mu r` a family of
linearized Hamiltonian fields depending on a real parameter $`\mu`, with $`S \mu r` infinitesimally
symplectic, $`\omega(S v, w) + \omega(v, S w) = 0`. For each $`\mu` let $`\Psi_{\mu}`, given by
{name}`TauCeti.dysonSeriesLeft` of $`S \mu`, be the propagator of $`\zeta' = S \mu r \zeta`, a path
of symplectic maps, and $`A_{\mu} \zeta = J_r (\zeta' - S \mu r \zeta)` the asymptotic operator
({name}`TauCeti.Floer.asymptoticOperator`). A differentiable path $`\zeta` lies in the kernel of
$`A_{\mu}` exactly when it solves $`\zeta' = S \mu r \zeta`
({name}`TauCeti.Floer.asymptoticOperator_eq_zero_iff`), that is, when $`\zeta r = \Psi_{\mu}(r) v`
with $`v = \zeta 0`. For a one-periodic family $`S \mu`, a nonzero one-periodic loop lies in the
kernel exactly when $`\Psi_{\mu}(1)` has a nonzero fixed vector, by
{name (full := TauCeti.Floer.exists_ne_zero_asymptoticOperator_eq_zero_iff_exists_ne_zero_dysonSeriesLeft_apply_eq_self)}`Floer.exists_ne_zero_asymptoticOperator_eq_zero_iff_exists_ne_zero_dysonSeriesLeft_apply_eq_self`.

As $`\mu` varies, two families can cross the degenerate locus: for compatible $`J` and one-periodic
$`S \mu`, the self-adjoint operators $`A_{\mu}`, whose crossings are governed by the crossing form
$`\zeta \mapsto \int_0^1 g_r(\zeta, \partial_{\mu} A_{\mu} \zeta) \, dr` on their kernel, with
$`g_r = \omega(\cdot, J_r \cdot)`, and the path of symplectic return maps
$`\mu \mapsto \Psi_{\mu}(t)`, whose crossings are governed by the crossing form
$`v \mapsto \omega(v, \partial_{\mu} \Psi_{\mu}(t) v)` on the fixed vectors of $`\Psi_{\mu}(t)`. The
first enters the spectral flow of $`A_{\mu}`, the second the Conley–Zehnder index of the return
maps. This file proves an integral identity relating the two under $`\zeta = \Psi_{\mu}(\cdot) v`,
which for $`t = 1` says that the two forms agree:

* *The return map.* For $`\Psi_{\mu}(t) v = v`,
  $`\omega(v, \partial_{\mu} \Psi_{\mu}(t) v) = \int_0^t \omega(\Psi_{\mu}(r) v, \partial_{\mu} S \mu r (\Psi_{\mu}(r) v)) \, dr`
  ({forward}`TauCeti.Floer.apply_deriv_dysonSeriesLeft_apply_eq_integral_symplecticForm`). This is
  the case $`B = \omega` of the identity for any continuous bilinear map preserved by the
  propagators ({name}`TauCeti.apply_deriv_dysonSeriesLeft_apply_eq_integral`): by
  {name}`TauCeti.hasDerivAt_dysonSeriesLeft_parameter`,
  $`\partial_{\mu} \Psi_{\mu}(t) = \Psi_{\mu}(t) \int_0^t \Psi_{\mu}(r)^{-1} \partial_{\mu} S \Psi_{\mu}(r)`,
  and since $`\Psi_{\mu}(t)` and $`\Psi_{\mu}(r)` preserve $`\omega` and $`\Psi_{\mu}(t) v = v`, the
  outer $`\Psi_{\mu}(t)` and the inverse $`\Psi_{\mu}(r)^{-1}` move to the first slot of $`\omega`
  ({name}`TauCeti.apply_dysonSeries_neg_apply`).
* *The operators.* The parameter derivative of the asymptotic operator is
  $`\partial_{\mu} A_{\mu} \zeta = -J_r \partial_{\mu} S \zeta`
  ({forward}`TauCeti.Floer.hasDerivAt_asymptoticOperator_parameter`), and
  $`g_r(\zeta, -J_r w) = \omega(\zeta, w)` since $`J_r^2 = -1`. Hence the integral
  $`\int_0^t g_r(\zeta, \partial_{\mu} A_{\mu} \zeta) \, dr` along $`\zeta = \Psi_{\mu}(\cdot) v` is
  the crossing form of the return maps at $`v`
  ({forward}`TauCeti.Floer.apply_deriv_dysonSeriesLeft_apply_eq_integral_associatedBilinForm`). This
  integral identity needs no compatibility, continuity or periodicity of $`J`. Only for compatible
  $`J`, one-periodic $`S \mu` and $`t = 1` is $`\zeta` a kernel loop of the self-adjoint operators
  $`A_{\mu}` and the integral their crossing form.
* *Weights.* For the weighted fields $`S r - \delta J_r`, whose asymptotic operators are
  $`A - \delta` ({name}`TauCeti.Floer.asymptoticOperator_sub_smul`), the crossing form of the return
  maps is
  $`\omega(v, \partial_{\delta} \Psi_{\delta}(t) v) = -\int_0^t \omega(\zeta r, J_r \zeta r) \, dr`
  ({forward}`TauCeti.Floer.apply_deriv_dysonSeriesLeft_sub_smul_apply_eq_neg_integral`). For
  compatible $`J` and $`t > 0` it is negative definite
  ({forward}`TauCeti.Floer.apply_deriv_dysonSeriesLeft_sub_smul_apply_neg`): every weight at which a
  fixed vector appears is a regular crossing of the return maps, just as
  $`\delta \mapsto A - \delta` crosses each eigenvalue of $`A` regularly, with crossing form
  $`-\int g(\zeta, \zeta)`.

The sign conventions are those of the forms: the Conley–Zehnder crossing form of
{module -checked}`TauCeti.Analysis.Matrix.SymplecticGroup.ConleyZehnder.Crossing` and the spectral
crossing form of {module -checked}`TauCeti.Analysis.Fredholm.Spectral.RegularCrossings` are read off
from them after fixing the standard symplectic form in coordinates.

## References

* J. Robbin and D. Salamon, _The spectral flow and the Maslov index_, Bull. London Math. Soc.
  27 (1995), 1–33, Section 4 (the crossing forms of the operators $`\partial_t - S` and of their
  fundamental solutions).
* D. Salamon, _Lectures on Floer homology_, in _Symplectic geometry and topology_, IAS/Park City
  Math. Ser. 7 (1999), Lecture 2.
-/

public section

open Function Set intervalIntegral

namespace TauCeti

namespace Floer

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V}

/-- *The crossing form of a family of return maps.* Let $`S \mu r` be jointly continuous with a
jointly continuous parameter derivative $`S' \mu r`, and let $`S \mu r` be infinitesimally
symplectic at the parameter {lean}`μ`. If {lean}`v` is a fixed vector of the propagator
$`\Psi_{\mu}(t)` of $`\zeta' = S \mu r \zeta`, then
$`\omega(v, \partial_{\mu} \Psi_{\mu}(t) v) = \int_0^t \omega(\Psi_{\mu}(r) v, S' \mu r (\Psi_{\mu}(r) v)) \, dr`.
This is the case $`B = \omega` of {name}`TauCeti.apply_deriv_dysonSeriesLeft_apply_eq_integral`. -/
theorem apply_deriv_dysonSeriesLeft_apply_eq_integral_symplecticForm {S S' : ℝ → ℝ → V →L[ℝ] V}
    (hS : Continuous (uncurry S)) (hS' : Continuous (uncurry S'))
    (hd : ∀ μ r, HasDerivAt (fun μ ↦ S μ r) (S' μ r) μ) {μ t : ℝ}
    (hskew : ∀ r u w, ω (S μ r u) w + ω u (S μ r w) = 0) {v : V}
    (hv : dysonSeriesLeft (S μ) t v = v) :
    ω v (deriv (fun ν ↦ dysonSeriesLeft (S ν) t) μ v) =
      ∫ r in 0..t, ω (dysonSeriesLeft (S μ) r v) (S' μ r (dysonSeriesLeft (S μ) r v)) := by
  have hB (u w : V) : ω.toBilinForm.toContinuousBilinearMap u w = ω u w :=
    LinearMap.toContinuousBilinearMap_apply _ _ _
  simpa only [hB] using TauCeti.apply_deriv_dysonSeriesLeft_apply_eq_integral hS hS' hd
    ω.toBilinForm.toContinuousBilinearMap (by simpa only [hB] using hskew) hv

/-- *The parameter derivative of the asymptotic operator.* If $`\nu \mapsto S \nu t` has the
derivative {lean}`S'` at {lean}`μ`, then at a fixed loop {lean}`ζ` the asymptotic operators
$`A_{\nu} \zeta (t)` of $`S \nu` have the derivative $`-J_t (S'(\zeta t))` at {lean}`μ`. -/
theorem hasDerivAt_asymptoticOperator_parameter {J : ℝ → AlmostComplexStructure V}
    {S : ℝ → ℝ → V →L[ℝ] V} {S' : V →L[ℝ] V} {ζ : ℝ → V} {μ t : ℝ}
    (hd : HasDerivAt (fun ν ↦ S ν t) S' μ) :
    HasDerivAt (fun ν ↦ asymptoticOperator J (S ν) ζ t) (-J t (S' (ζ t))) μ := by
  have h : HasDerivAt (fun ν ↦ deriv ζ t - S ν t (ζ t)) (-S' (ζ t)) μ := by
    simpa using (hd.clm_apply (hasDerivAt_const μ (ζ t))).const_sub (deriv ζ t)
  have hJ := (LinearMap.toContinuousLinearMap (J t).toLinearMap).hasFDerivAt.comp_hasDerivAt μ h
  rw [funext fun ν ↦ asymptoticOperator_def J (S ν) ζ t]
  simpa only [comp_def, LinearMap.coe_toContinuousLinearMap', map_neg] using hJ

/-- *The crossing forms of the asymptotic operators and of their return maps agree.* Under the
hypotheses of {name}`TauCeti.Floer.apply_deriv_dysonSeriesLeft_apply_eq_integral_symplecticForm`,
for every family {lean}`J` of almost complex structures, the crossing form
$`\omega(v, \partial_{\mu} \Psi_{\mu}(t) v)` of the return maps at a fixed vector {lean}`v` of
$`\Psi_{\mu}(t)` equals the integral $`\int_0^t g_r(\zeta, \partial_{\mu} A_{\mu} \zeta) \, dr`
along $`\zeta = \Psi_{\mu}(\cdot) v`, where $`A_{\mu}` are the asymptotic operators and
$`g_r = \omega(\cdot, J_r \cdot)`. For compatible {lean}`J`, one-periodic {lean}`S μ` and $`t = 1`,
this integral is the crossing form of the self-adjoint operators $`A_{\mu}` at the kernel loop
$`\zeta`. -/
theorem apply_deriv_dysonSeriesLeft_apply_eq_integral_associatedBilinForm
    (J : ℝ → AlmostComplexStructure V) {S S' : ℝ → ℝ → V →L[ℝ] V}
    (hS : Continuous (uncurry S)) (hS' : Continuous (uncurry S'))
    (hd : ∀ μ r, HasDerivAt (fun μ ↦ S μ r) (S' μ r) μ) {μ t : ℝ}
    (hskew : ∀ r u w, ω (S μ r u) w + ω u (S μ r w) = 0) {v : V}
    (hv : dysonSeriesLeft (S μ) t v = v) :
    ω v (deriv (fun ν ↦ dysonSeriesLeft (S ν) t) μ v) =
      ∫ r in 0..t, ω.associatedBilinForm (J r) (dysonSeriesLeft (S μ) r v)
        (deriv (fun ν ↦ asymptoticOperator J (S ν) (fun r ↦ dysonSeriesLeft (S μ) r v) r) μ) := by
  rw [apply_deriv_dysonSeriesLeft_apply_eq_integral_symplecticForm hS hS' hd hskew hv]
  refine integral_congr fun r _ ↦ ?_
  rw [(hasDerivAt_asymptoticOperator_parameter (hd μ r)).deriv,
    SymplecticForm.associatedBilinForm_apply, map_neg, AlmostComplexStructure.apply_apply, neg_neg]

section Weight

variable {J : ℝ → AlmostComplexStructure V} {S : ℝ → V →L[ℝ] V}

/-- *The crossing form of the weighted return maps.* For continuous families {lean}`S` and
{lean}`J`, with $`S(r)` infinitesimally symplectic and $`J(r)` preserving {lean}`ω`, let
$`\Psi_{\delta}` be the propagator of $`\zeta' = (S r - \delta J_r) \zeta`, the field of the
weighted asymptotic operator $`A - \delta`. If {lean}`v` is a fixed vector of $`\Psi_{\delta}(t)`,
then
$`\omega(v, \partial_{\delta} \Psi_{\delta}(t) v) = -\int_0^t \omega(\zeta r, J_r \zeta r) \, dr`
with $`\zeta r = \Psi_{\delta}(r) v`. -/
theorem apply_deriv_dysonSeriesLeft_sub_smul_apply_eq_neg_integral (hSc : Continuous S)
    (hJc : Continuous J) (hJ : ∀ r, ω.Invariant (J r))
    (hskew : ∀ r u w, ω (S r u) w + ω u (S r w) = 0) {δ t : ℝ} {v : V}
    (hv : dysonSeriesLeft (fun r ↦ S r - δ • LinearMap.toContinuousLinearMap (J r).toLinearMap)
      t v = v) :
    ω v (deriv (fun ε ↦ dysonSeriesLeft
        (fun r ↦ S r - ε • LinearMap.toContinuousLinearMap (J r).toLinearMap) t) δ v) =
      -∫ r in 0..t, ω (dysonSeriesLeft
          (fun r ↦ S r - δ • LinearMap.toContinuousLinearMap (J r).toLinearMap) r v)
        (J r (dysonSeriesLeft
          (fun r ↦ S r - δ • LinearMap.toContinuousLinearMap (J r).toLinearMap) r v)) := by
  set Jc : ℝ → V →L[ℝ] V := fun r ↦ LinearMap.toContinuousLinearMap (J r).toLinearMap
  have hJc' : Continuous Jc := AlmostComplexStructure.continuous_iff.1 hJc
  have hd (ε r : ℝ) : HasDerivAt (fun ε ↦ S r - ε • Jc r) (-Jc r) ε := by
    simpa using ((hasDerivAt_id ε).smul_const (Jc r)).const_sub (S r)
  rw [apply_deriv_dysonSeriesLeft_apply_eq_integral_symplecticForm (S' := fun _ r ↦ -Jc r)
    ((hSc.comp continuous_snd).sub (continuous_fst.smul (hJc'.comp continuous_snd)))
    (hJc'.comp continuous_snd).neg hd
    (fun r ↦ sub_smul_apply_add_apply_eq_zero (hJ r) (hskew r) δ) hv, ← integral_neg]
  simp [Jc]

/-- *Weight crossings of the return maps are negative definite.* For continuous families {lean}`S`
and {lean}`J`, with $`S(r)` infinitesimally symplectic and $`J(r)` compatible with {lean}`ω`, and
for $`t > 0`, the crossing form of the weighted return maps $`\delta \mapsto \Psi_{\delta}(t)` is
negative at every nonzero fixed vector {lean}`v` of $`\Psi_{\delta}(t)`:
$`\omega(v, \partial_{\delta} \Psi_{\delta}(t) v) < 0`.
-/
theorem apply_deriv_dysonSeriesLeft_sub_smul_apply_neg (hSc : Continuous S)
    (hJc : Continuous J) (hJ : ∀ r, ω.Compatible (J r))
    (hskew : ∀ r u w, ω (S r u) w + ω u (S r w) = 0) {δ t : ℝ} (ht : 0 < t) {v : V}
    (hv₀ : v ≠ 0)
    (hv : dysonSeriesLeft (fun r ↦ S r - δ • LinearMap.toContinuousLinearMap (J r).toLinearMap)
      t v = v) :
    ω v (deriv (fun ε ↦ dysonSeriesLeft
        (fun r ↦ S r - ε • LinearMap.toContinuousLinearMap (J r).toLinearMap) t) δ v) < 0 := by
  set M : ℝ → V →L[ℝ] V := fun r ↦ S r - δ • LinearMap.toContinuousLinearMap (J r).toLinearMap
  have hJc' := AlmostComplexStructure.continuous_iff.1 hJc
  have hM : Continuous M := hSc.sub (hJc'.const_smul δ)
  have hζ : Continuous fun r ↦ dysonSeriesLeft M r v :=
    (continuous_dysonSeriesLeft hM).clm_apply continuous_const
  rw [apply_deriv_dysonSeriesLeft_sub_smul_apply_eq_neg_integral hSc hJc (fun r ↦ (hJ r).invariant)
    hskew hv, neg_lt_zero]
  refine intervalIntegral_pos_of_pos_on ?_ (fun r _ ↦ (hJ r).associated_pos fun h ↦ hv₀ ?_) ht
  · have hc := (ω.toBilinForm.toContinuousBilinearMap.continuous.comp hζ).clm_apply
      (hJc'.clm_apply hζ)
    simpa only [comp_apply, LinearMap.toContinuousBilinearMap_apply,
      LinearMap.coe_toContinuousLinearMap'] using hc.intervalIntegrable 0 t
  · -- The propagator is invertible, so it does not send `v ≠ 0` to `0`.
    rw [← one_apply_eq_self (F := V →L[ℝ] V) v, ← dysonSeries_neg_mul_dysonSeriesLeft hM r,
      mul_apply_eq_comp, h, map_zero]

end Weight

end Floer

end TauCeti
