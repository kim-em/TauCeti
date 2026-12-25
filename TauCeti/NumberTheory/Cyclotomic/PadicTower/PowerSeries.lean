/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Cyclotomic.PadicTower.Norm
public import Mathlib.RingTheory.PowerSeries.Evaluation
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.RingTheory.PowerSeries.Inverse
import scripts.DocRoles

set_option doc.verso true

/-!
# Power series evaluation in the local cyclotomic tower

Let $`O(n)` be the integral closure of $`\mathbb{Z}_p` in the level $`\mathbb{Q}_p(\rho n)` of the
local cyclotomic tower, with the norm inherited from a normed field $`\Omega`, and let
$`\varpi n = \zeta n - 1` be its uniformizer. Since $`O(n)` is compact, its topology is linear and
$`\|\varpi n\| < 1`, the powers of $`\varpi n` tend to zero and every power series
$`F \in \mathbb{Z}_p[[T]]` can be evaluated at $`\varpi n`:
$`F(\varpi n) = \sum_k \operatorname{coeff}(k, F) \cdot (\varpi n)^k`. This evaluation
$`\operatorname{powerSeriesEval}(p, \Omega, n) : \mathbb{Z}_p[[T]] \to O(n)` is a continuous
$`\mathbb{Z}_p`-algebra homomorphism for the coefficientwise topology on $`\mathbb{Z}_p[[T]]`,
extends the evaluation of polynomials at $`\varpi n`, and is the only continuous ring homomorphism
doing so. It is the evaluation of power series at the points $`\zeta n - 1` of Coleman's
interpolation theorem.

Every unit of $`O(n)` has a polynomial representative of degree less than $`p^n \cdot (p - 1)` whose
image in $`\mathbb{Z}_p[[T]]` is a unit, so every unit of $`O(n)` is the value at $`\varpi n` of a
unit power series. This is the finite-level interpolation of J. Rodrigues Jacinto and C. Williams,
_An introduction to p-adic L-functions_, Essential Number Theory 4 (2025), Lemma 10.1, with a degree
bound from the cyclotomic power basis. It does not produce one series interpolating a whole
norm-compatible system of units.

## Main definitions

* {forward}`TauCeti.padicCyclotomicField.powerSeriesEval`, at $`p`, $`\Omega` and $`n`: the
  evaluation $`F \mapsto F(\zeta n - 1)` as a $`\mathbb{Z}_p`-algebra homomorphism from
  $`\mathbb{Z}_p[[T]]` to $`O(n)`.

## Main results

* {forward}`TauCeti.padicCyclotomicField.isTopologicallyNilpotent_integralRoot_sub_one`: the powers
  of $`\zeta n - 1` tend to zero.
* {forward}`TauCeti.padicCyclotomicField.powerSeriesEval_coe`: on polynomials,
  {forward (full := TauCeti.padicCyclotomicField.powerSeriesEval)}`powerSeriesEval` is polynomial
  evaluation at $`\zeta n - 1`.
* {forward}`TauCeti.padicCyclotomicField.continuous_powerSeriesEval`,
  {forward}`TauCeti.padicCyclotomicField.hasSum_powerSeriesEval`: the evaluation is continuous and
  is the sum of the series $`\sum_k \operatorname{coeff}(k, F) \cdot (\zeta n - 1)^k`.
* {forward}`TauCeti.padicCyclotomicField.powerSeriesEval_unique`: a continuous ring homomorphism
  $`\mathbb{Z}_p[[T]] \to O(n)` extending polynomial evaluation at $`\zeta n - 1` is
  {forward (full := TauCeti.padicCyclotomicField.powerSeriesEval)}`powerSeriesEval`.
* {forward}`TauCeti.padicCyclotomicField.exists_polynomial_lift_powerSeriesEval`: every unit of
  $`O(n)` is the value of a unit power series that is a polynomial of degree less than
  $`p^n \cdot (p - 1)`.
-/

public section

open Polynomial PowerSeries.WithPiTopology

namespace TauCeti.padicCyclotomicField

variable (p : ℕ) [Fact p.Prime]

section Evaluation

variable (Ω : Type*) [NormedField Ω] [NormedAlgebra ℚ_[p] Ω] [IsAlgClosed Ω] [Algebra ℤ_[p] Ω]
  [IsScalarTower ℤ_[p] ℚ_[p] Ω] (n : ℕ)

/-- The powers of the uniformizer $`\zeta n - 1` of the integers of a cyclotomic level tend to zero.
-/
theorem isTopologicallyNilpotent_integralRoot_sub_one :
    IsTopologicallyNilpotent (integralRoot p Ω n - 1) :=
  tendsto_pow_atTop_nhds_zero_of_norm_lt_one (norm_integralRoot_sub_one_lt_one p Ω n)

/-- Convergent evaluation $`F \mapsto F(\zeta n - 1)` of power series over $`\mathbb{Z}_p` in the
integers of the cyclotomic level $`\mathbb{Q}_p(\rho n)`, as a $`\mathbb{Z}_p`-algebra homomorphism.
-/
noncomputable def powerSeriesEval :
    PowerSeries ℤ_[p] →ₐ[ℤ_[p]] integralClosure ℤ_[p] (padicCyclotomicField p Ω n) :=
  PowerSeries.aeval (isTopologicallyNilpotent_integralRoot_sub_one p Ω n)

/-- {name}`powerSeriesEval` is Mathlib's power series evaluation {name}`PowerSeries.eval₂` at
$`\zeta n - 1`. -/
theorem coe_powerSeriesEval :
    ⇑(powerSeriesEval p Ω n) =
      PowerSeries.eval₂ (algebraMap ℤ_[p] _) (integralRoot p Ω n - 1) :=
  PowerSeries.coe_aeval _

/-- On polynomials, {name}`powerSeriesEval` is polynomial evaluation at $`\zeta n - 1`. -/
@[simp]
theorem powerSeriesEval_coe (f : ℤ_[p][X]) :
    powerSeriesEval p Ω n f = aeval (integralRoot p Ω n - 1) f :=
  PowerSeries.aeval_coe _ f

/-- {name}`powerSeriesEval` sends a constant series to the image of its constant. -/
@[simp]
theorem powerSeriesEval_C (a : ℤ_[p]) :
    powerSeriesEval p Ω n (PowerSeries.C a) = algebraMap ℤ_[p] _ a := by
  rw [← Polynomial.coe_C, powerSeriesEval_coe, aeval_C]

/-- {name}`powerSeriesEval` sends the variable $`T` to $`\zeta n - 1`. -/
@[simp]
theorem powerSeriesEval_X : powerSeriesEval p Ω n PowerSeries.X = integralRoot p Ω n - 1 := by
  rw [← Polynomial.coe_X, powerSeriesEval_coe, aeval_X]

/-- {name}`powerSeriesEval` is continuous for the coefficientwise topology on $`\mathbb{Z}_p[[T]]`.
-/
theorem continuous_powerSeriesEval : Continuous (powerSeriesEval p Ω n) :=
  PowerSeries.continuous_aeval _

/-- The value $`F(\zeta n - 1)` is the sum of the series
$`\sum_k \operatorname{coeff}(k, F) \cdot (\zeta n - 1)^k`. -/
theorem hasSum_powerSeriesEval (f : PowerSeries ℤ_[p]) :
    HasSum (fun k ↦ PowerSeries.coeff k f • (integralRoot p Ω n - 1) ^ k)
      (powerSeriesEval p Ω n f) :=
  PowerSeries.hasSum_aeval _ f

/-- A continuous ring homomorphism $`\mathbb{Z}_p[[T]] \to O(n)` that agrees with polynomial
evaluation at $`\zeta n - 1` on polynomials is {name}`powerSeriesEval`. -/
theorem powerSeriesEval_unique
    {ε : PowerSeries ℤ_[p] →+* integralClosure ℤ_[p] (padicCyclotomicField p Ω n)}
    (hε : Continuous ε) (h : ∀ f : ℤ_[p][X], ε f = aeval (integralRoot p Ω n - 1) f) :
    ε = (powerSeriesEval p Ω n : PowerSeries ℤ_[p] →+* _) := by
  refine DFunLike.coe_injective ?_
  rw [AlgHom.coe_toRingHom, coe_powerSeriesEval]
  exact PowerSeries.eval₂_unique (continuous_algebraMap ℤ_[p] _)
    (isTopologicallyNilpotent_integralRoot_sub_one p Ω n) hε fun f ↦ by rw [h, aeval_def]

/-- Every unit of the integers of a cyclotomic level is the value at $`\zeta n - 1` of a unit power
series that is a polynomial of degree less than $`p^n \cdot (p - 1)`. -/
theorem exists_polynomial_lift_powerSeriesEval
    (u : (integralClosure ℤ_[p] (padicCyclotomicField p Ω n))ˣ) :
    ∃ f : ℤ_[p][X], f.natDegree < p ^ n * (p - 1) ∧ IsUnit (f : PowerSeries ℤ_[p]) ∧
      powerSeriesEval p Ω n f = u := by
  obtain ⟨f, hdeg, hf, hunit⟩ := exists_polynomial_lift_isUnit_coeff_zero p Ω n u
  refine ⟨f, hdeg, ?_, by rw [powerSeriesEval_coe, hf]⟩
  rwa [PowerSeries.isUnit_iff_constantCoeff, Polynomial.constantCoeff_coe]

end Evaluation

end TauCeti.padicCyclotomicField
