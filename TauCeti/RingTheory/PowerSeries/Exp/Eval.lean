/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.PowerSeries.EvalAt
public import TauCeti.RingTheory.PowerSeries.Exp.HasseDeriv
import TauCeti.RingTheory.PowerSeries.Rescale
import Mathlib.Tactic.Module
public import Mathlib.Analysis.Normed.Algebra.Exponential

set_option doc.verso true

/-!
# Evaluation of the formal exponential

Evaluating the formal exponential at a point gives the same {name}`tsum` as {name}`NormedSpace.exp`,
even when the evaluation terms are not summable and both sides are the junk value $`0`.

For an exponential polynomial $`\sum_i a_i \exp(x_i X)` whose exponential series converge at $`y`,
the Hasse derivative $`D^{(k)}` evaluates at $`y` to the weighted exponential sum
$`\sum_i a_i \frac{x_i^k}{k!} \exp(y x_i)`; it vanishes exactly when $`\sum_i a_i x_i^k \exp(y x_i)`
does.
-/

public section

open Finset
open scoped Nat

namespace PowerSeries

/-- The formal exponential evaluates to {name}`NormedSpace.exp`: both are the sum $`\sum b^n / n!`.
Neither side assumes convergence, so the identity also holds for the junk value of a divergent sum.
-/
@[simp]
theorem evalAt_exp {R A : Type*} [CommRing R] [Algebra ℚ R] [Ring A] [Algebra R A]
    [TopologicalSpace A] [IsTopologicalRing A] (b : A) :
    (exp R).evalAt b = NormedSpace.exp b := by
  let : Algebra ℚ A := Algebra.compHom A (algebraMap ℚ R)
  let : IsScalarTower ℚ R A := IsScalarTower.of_algebraMap_eq' (Algebra.compHom_algebraMap_eq _ _)
  rw [evalAt_def, NormedSpace.exp_eq_tsum_rat]
  refine tsum_congr fun n ↦ ?_
  rw [coeff_exp, algebraMap_smul, one_div]

variable {R : Type*} [CommRing R] [Algebra ℚ R] [TopologicalSpace R] [IsTopologicalRing R]
  [T2Space R] {ι : Type*} {s : Finset ι} {a x : ι → R} {y : R}

/-- If each rescaled exponential series $`\exp(x_iX)` converges at {lean}`y`, the {lean}`k`th Hasse
derivative of the exponential polynomial $`\sum_i a_i \exp(x_i X)` evaluates at {lean}`y` to the
weighted exponential sum $`\sum_i a_i \frac{x_i^k}{k!} \exp(y x_i)`. -/
theorem evalAt_hasseDeriv_sum_smul_rescale_exp_of_summable
    (hs : ∀ i ∈ s, Summable fun n ↦ coeff n (rescale (x i) (exp R)) • y ^ n) (k : ℕ) :
    (hasseDeriv k (∑ i ∈ s, a i • rescale (x i) (exp R))).evalAt y =
      ∑ i ∈ s, a i * ((k ! : ℚ)⁻¹ • x i ^ k) * NormedSpace.exp (y * x i) := by
  -- the chain rule `D⁽ᵏ⁾ exp(xX) = (xᵏ / k!) exp(xX)`
  have hD : hasseDeriv k (∑ i ∈ s, a i • rescale (x i) (exp R)) =
      ∑ i ∈ s, (a i * ((k ! : ℚ)⁻¹ • x i ^ k)) • rescale (x i) (exp R) := by
    simp only [map_sum, map_smul, hasseDeriv_rescale, hasseDeriv_exp, rescale_smul]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [← smul_eq_C_mul]
    match_scalars
    rw [Algebra.smul_def]
    ring
  rw [hD, evalAt_sum_of_summable s fun i hi ↦
    (hasSum_evalAt_smul_of_summable (hs i hi) _).summable]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [evalAt_smul_of_summable (hs i hi), evalAt_rescale, evalAt_exp, smul_eq_mul,
    smul_eq_mul, mul_comm (x i)]

/-- If each rescaled exponential series $`\exp(x_iX)` converges at {lean}`y`, the {lean}`k`th Hasse
derivative of $`\sum_i a_i \exp(x_i X)` vanishes at {lean}`y` exactly when
$`\sum_i a_i x_i^k \exp(y x_i)` does. -/
theorem evalAt_hasseDeriv_sum_smul_rescale_exp_eq_zero_iff_of_summable
    (hs : ∀ i ∈ s, Summable fun n ↦ coeff n (rescale (x i) (exp R)) • y ^ n) (k : ℕ) :
    (hasseDeriv k (∑ i ∈ s, a i • rescale (x i) (exp R))).evalAt y = 0 ↔
      ∑ i ∈ s, a i * x i ^ k * NormedSpace.exp (y * x i) = 0 := by
  have h : ∑ i ∈ s, a i * ((k ! : ℚ)⁻¹ • x i ^ k) * NormedSpace.exp (y * x i) =
      (k ! : ℚ)⁻¹ • ∑ i ∈ s, a i * x i ^ k * NormedSpace.exp (y * x i) := by
    simp only [smul_sum, mul_smul_comm, smul_mul_assoc]
  rw [evalAt_hasseDeriv_sum_smul_rescale_exp_of_summable hs, h,
    (Ne.isUnit (by positivity : (k ! : ℚ)⁻¹ ≠ 0)).smul_eq_zero]

end PowerSeries
