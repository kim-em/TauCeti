/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Operator.Resolvent.Analytic
import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.RestrictScalars
import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Shift
public import TauCeti.Analysis.Semigroups.PhaseShift
public import TauCeti.Analysis.Semigroups.Resolvent.Identity
import TauCeti.Analysis.Semigroups.Resolvent.PowerBounds
import scripts.DocRoles

set_option doc.verso true

/-!
# The complex resolvent of a strongly continuous semigroup

A C₀-semigroup acting by complex-linear operators on a complex Banach space $`X` has a complex
generator $`A` ({name}`TauCeti.Semigroups.StronglyContinuousSemigroup.complexGenerator`), an
unbounded operator over $`\mathbb{C}`. This file locates the *open half-plane*
$`\{\lambda \mid \omega < \operatorname{re} \lambda\}` of a growth bound $`(\omega, M)` inside the
complex resolvent set of $`A`, identifies the resolvent there with the Laplace transform

$`R(\lambda, A) x = \int_0^\infty \exp(-\lambda t) S(t) x \, dt`,

bounds it by $`M / (\operatorname{re} \lambda - \omega)`, and concludes that
$`\lambda \mapsto R(\lambda, A)` is *holomorphic* on that half-plane.

The Laplace-transform resolvent of {module}`TauCeti.Analysis.Semigroups.Resolvent.Basic` is a
real-variable construction: the semigroup is indexed by nonnegative reals and acts by real bounded
operators, so it only produces _real_ points of the resolvent set. Two bridges cross to the complex
picture. Moving parallel to the imaginary axis is the phase shift $`t \mapsto \exp(-i b t) S(t)`,
whose generator is $`A - i b`
({name}`TauCeti.Semigroups.StronglyContinuousSemigroup.complexGenerator_phaseShift`) and whose
growth bound is that of $`S`; moving from a real to a complex scalar field is
{name}`LinearPMap.mem_continuousResolventSet_restrictScalars_iff`, which upgrades a bounded
real-linear inverse of $`mu \cdot I - A` to the complex resolvent. Holomorphy is then the abstract
{name}`LinearPMap.analyticOnNhd_resolvent` restricted to the half-plane.

## Main results

* {forward}`TauCeti.Semigroups.StronglyContinuousSemigroup.mem_continuousResolventSet_complexGenerator`
  and
  {forward (full := TauCeti.Semigroups.StronglyContinuousSemigroup.setOf_lt_re_subset_continuousResolventSet_complexGenerator)}`StronglyContinuousSemigroup.setOf_lt_re_subset_continuousResolventSet_complexGenerator`:
  the half-plane $`\omega < \operatorname{re} \lambda` lies in the complex resolvent set.
* {forward}`TauCeti.Semigroups.StronglyContinuousSemigroup.resolvent_complexGenerator_apply`: the
  complex resolvent is the Laplace transform of the semigroup.
* {forward}`TauCeti.Semigroups.StronglyContinuousSemigroup.norm_resolvent_complexGenerator_le` and
  {forward}`TauCeti.Semigroups.StronglyContinuousSemigroup.norm_resolvent_complexGenerator_pow_le`:
  the Hille--Yosida bounds $`\|R(\lambda, A)^n\| \le M / (\operatorname{re} \lambda - \omega)^n`.
* {forward}`TauCeti.Semigroups.StronglyContinuousSemigroup.analyticOnNhd_resolvent_complexGenerator`:
  the complex resolvent is holomorphic on the half-plane.

## References

* K.-J. Engel and R. Nagel, _One-Parameter Semigroups for Linear Evolution Equations_,
  Theorem II.1.10 and Section IV.1.
* A. Pazy, _Semigroups of Linear Operators and Applications to Partial Differential Equations_,
  Theorem 1.5.3.
-/

public section

noncomputable section

open MeasureTheory

namespace TauCeti.Semigroups.StronglyContinuousSemigroup

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  {omega M : ℝ} {lambda : ℂ}

/-- *The complex resolvent set of the generator contains the half-plane of the growth bound.* Every
{lean}`lambda` with $`\omega < \operatorname{re} \lambda` is a resolvent point of the complex
generator. -/
theorem mem_continuousResolventSet_complexGenerator (S : StronglyContinuousSemigroup X)
    (hS : S.IsComplexLinear) (hb : S.HasGrowthBound omega M)
    (hlambda : omega < lambda.re) :
    lambda ∈ LinearPMap.continuousResolventSet (S.complexGenerator hS) := by
  have hT : (S.phaseShift hS lambda.im).IsComplexLinear := hS.phaseShift lambda.im
  have hreal : lambda.re ∈
      LinearPMap.continuousResolventSet
        (((S.phaseShift hS lambda.im).complexGenerator hT).restrictScalars ℝ) := by
    rw [(S.phaseShift hS lambda.im).complexGenerator_restrictScalars hT]
    exact (S.phaseShift hS lambda.im).mem_continuousResolventSet_generator
      (hb.phaseShift hS lambda.im) hlambda
  have hc := LinearPMap.mem_continuousResolventSet_restrictScalars_iff.mp hreal
  rw [Complex.coe_algebraMap, complexGenerator_phaseShift] at hc
  have hshift := (TauCeti.LinearPMap.mem_continuousResolventSet_subScalar_iff
    (A := S.complexGenerator hS) (omega := (lambda.im : ℂ) * Complex.I)
    (lambda := (lambda.re : ℂ))).mp hc
  rwa [Complex.re_add_im] at hshift

/-- The resolvent of the complex generator at a point of the open half-plane
$`\omega < \operatorname{re} \lambda`, read over the reals, is the Laplace-transform resolvent of
the phase-shifted semigroup $`t \mapsto \exp(-i (\operatorname{im} \lambda) t) S(t)` at the real
point {lean}`lambda.re`. -/
theorem restrictScalars_resolvent_complexGenerator (S : StronglyContinuousSemigroup X)
    (hS : S.IsComplexLinear) (hb : S.HasGrowthBound omega M)
    (hlambda : omega < lambda.re) :
    (LinearPMap.resolvent (S.complexGenerator hS) lambda).restrictScalars ℝ
      = (S.phaseShift hS lambda.im).resolvent (hb.phaseShift hS lambda.im) lambda.re hlambda := by
  have hT : (S.phaseShift hS lambda.im).IsComplexLinear := hS.phaseShift lambda.im
  have hreal : lambda.re ∈
      LinearPMap.continuousResolventSet (S.phaseShift hS lambda.im).generator :=
    (S.phaseShift hS lambda.im).mem_continuousResolventSet_generator (hb.phaseShift hS lambda.im)
      hlambda
  have hrestrict :
      ((S.phaseShift hS lambda.im).complexGenerator hT).restrictScalars ℝ =
        (S.phaseShift hS lambda.im).generator :=
    (S.phaseShift hS lambda.im).complexGenerator_restrictScalars hT
  have hmem : (lambda.re : ℂ) + (lambda.im : ℂ) * Complex.I ∈
      LinearPMap.continuousResolventSet (S.complexGenerator hS) := by
    rw [Complex.re_add_im]
    exact S.mem_continuousResolventSet_complexGenerator hS hb hlambda
  have hshift : LinearPMap.resolvent
      ((S.phaseShift hS lambda.im).complexGenerator hT) (lambda.re : ℂ)
      = LinearPMap.resolvent (S.complexGenerator hS) lambda := by
    rw [complexGenerator_phaseShift]
    rw [TauCeti.LinearPMap.resolvent_subScalar (A := S.complexGenerator hS)
      (omega := (lambda.im : ℂ) * Complex.I) (lambda := (lambda.re : ℂ)) hmem, Complex.re_add_im]
  have hbridge := LinearPMap.restrictScalars_resolvent
    (A := (S.phaseShift hS lambda.im).complexGenerator hT) (mu := lambda.re)
    (by rwa [hrestrict])
  rw [Complex.coe_algebraMap, hshift, hrestrict] at hbridge
  rw [hbridge, (S.phaseShift hS lambda.im).generator_resolvent_eq
    (hb.phaseShift hS lambda.im) hlambda]

/-- The open half-plane $`\omega < \operatorname{re} \lambda` of a growth bound {lean}`(omega, M)`
lies in the complex resolvent set of the generator. -/
theorem setOf_lt_re_subset_continuousResolventSet_complexGenerator
    (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear) (hb : S.HasGrowthBound omega M) :
    {z : ℂ | omega < z.re} ⊆ LinearPMap.continuousResolventSet (S.complexGenerator hS) :=
  fun _ hz => S.mem_continuousResolventSet_complexGenerator hS hb hz

/-- *The complex Laplace-transform bridge.* On the half-plane $`\omega < \operatorname{re} \lambda`
the resolvent of the complex generator is the pointwise Bochner integral
$`R(\lambda, A) x = \int_0^\infty \exp(-\lambda t) S(t) x \, dt`. -/
theorem resolvent_complexGenerator_apply (S : StronglyContinuousSemigroup X)
    (hS : S.IsComplexLinear) (hb : S.HasGrowthBound omega M)
    (hlambda : omega < lambda.re) (x : X) :
    LinearPMap.resolvent (S.complexGenerator hS) lambda x
      = ∫ t in Set.Ioi (0 : ℝ), Complex.exp (-(lambda * t)) • S.realOperator t x := by
  have hrestrict := congrArg (fun R : X →L[ℝ] X => R x)
    (S.restrictScalars_resolvent_complexGenerator hS hb hlambda)
  simp only [ContinuousLinearMap.coe_restrictScalars'] at hrestrict
  rw [hrestrict, (S.phaseShift hS lambda.im).resolvent_apply]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  rw [S.phaseShift_realOperator_apply_of_nonneg hS lambda.im t (le_of_lt ht),
    ← algebraMap_smul ℂ (Real.exp (-(lambda.re * t))), Complex.coe_algebraMap, smul_smul,
    Complex.ofReal_exp, ← Complex.exp_add]
  congr 2
  conv_rhs => rw [← Complex.re_add_im lambda]
  push_cast
  ring

/-- *The Hille--Yosida bound at a complex spectral parameter*: on the half-plane of a growth
bound {lean}`(omega, M)`, $`\|R(\lambda, A)\| \le M / (\operatorname{re} \lambda - \omega)`. -/
theorem norm_resolvent_complexGenerator_le (S : StronglyContinuousSemigroup X)
    (hS : S.IsComplexLinear) (hb : S.HasGrowthBound omega M)
    (hlambda : omega < lambda.re) :
    ‖LinearPMap.resolvent (S.complexGenerator hS) lambda‖ ≤ M / (lambda.re - omega) := by
  rw [← ContinuousLinearMap.norm_restrictScalars (𝕜' := ℝ),
    S.restrictScalars_resolvent_complexGenerator hS hb hlambda]
  exact (S.phaseShift hS lambda.im).resolvent_norm_le (hb.phaseShift hS lambda.im) lambda.re
    hlambda

/-- *The Hille--Yosida power bounds at a complex spectral parameter*: on the half-plane of a growth
bound {lean}`(omega, M)`, $`\|R(\lambda, A)^n\| \le M / (\operatorname{re} \lambda - \omega)^n` for
every {lean}`n`. -/
theorem norm_resolvent_complexGenerator_pow_le (S : StronglyContinuousSemigroup X)
    (hS : S.IsComplexLinear) (hb : S.HasGrowthBound omega M)
    (hlambda : omega < lambda.re) (n : ℕ) :
    ‖LinearPMap.resolvent (S.complexGenerator hS) lambda ^ n‖ ≤
      M / (lambda.re - omega) ^ n := by
  have hpow : (LinearPMap.resolvent (S.complexGenerator hS) lambda ^ n).restrictScalars ℝ
      = (LinearPMap.resolvent (S.complexGenerator hS) lambda).restrictScalars ℝ ^ n :=
    ContinuousLinearMap.ext fun x => by
      simp only [ContinuousLinearMap.coe_restrictScalars', FunLike.coe_pow_eq_iterate]
  rw [← ContinuousLinearMap.norm_restrictScalars (𝕜' := ℝ), hpow,
    S.restrictScalars_resolvent_complexGenerator hS hb hlambda]
  exact (S.phaseShift hS lambda.im).resolvent_pow_norm_le (hb.phaseShift hS lambda.im) n hlambda

/-- *The resolvent of a C₀-semigroup is holomorphic.* On the half-plane
$`\omega < \operatorname{re} \lambda` of a growth bound {lean}`(omega, M)`, the resolvent of the
complex generator is analytic in operator norm. -/
theorem analyticOnNhd_resolvent_complexGenerator (S : StronglyContinuousSemigroup X)
    (hS : S.IsComplexLinear) (hb : S.HasGrowthBound omega M) :
    AnalyticOnNhd ℂ (LinearPMap.resolvent (S.complexGenerator hS))
      {z : ℂ | omega < z.re} :=
  (LinearPMap.analyticOnNhd_resolvent (S.complexGenerator hS)).mono
    (S.setOf_lt_re_subset_continuousResolventSet_complexGenerator hS hb)

end TauCeti.Semigroups.StronglyContinuousSemigroup

end
