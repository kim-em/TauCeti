/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.BesselPotential.NormEquivalence.Basic
public import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Iterated
import TauCeti.Analysis.Distribution.TemperateGrowth
import TauCeti.Analysis.Distribution.TemperedDistribution.FourierMultiplier
import scripts.DocRoles

set_option doc.verso true

/-!
# Polynomial Fourier multipliers and the identification $`W^{k,p} = H^{k,p}`

For $`1 < p < \infty`, Calderón's theorem identifies the weak-derivative Sobolev space $`W^{k,p}(E)`
on a finite-dimensional real inner product space $`E` with the real part of the Bessel-potential
space $`H^{k,p}(E, \mathbb{C})`, through {name}`TauCeti.Wkp.toBesselPotentialSpace`. This file shows
that the identification intertwines constant-coefficient differential operators on the Sobolev side
with Fourier multipliers of polynomial symbols on the distribution side.

On the Sobolev side, the iterated weak directional derivative along
{forward_lean (ns := TauCeti.Wkp)}`(m : Fin j → E)` is the bounded operator
{name}`TauCeti.Wkp.iteratedLineDerivL` applied to $`k`, $`j`, $`m`, a map
$`W^{k+j,p}(E) \to W^{k,p}(E)`. On the distribution side it is the iterated derivative
$`\partial^{m}` of tempered distributions, which is the Fourier multiplier with the monomial symbol
$`(2\pi i)^j \prod_l \langle \xi, m(l) \rangle`
({name}`TemperedDistribution.fourierMultiplierCLM_two_pi_I_pow_mul_prod_inner`). The identification
carries one to the other ({forward}`TauCeti.Wkp.toDistr_toBesselPotentialSpace_iteratedLineDerivL`).

A constant-coefficient differential operator $`P = \sum_i c_i \partial^{m_i}` with complex
coefficients and terms of orders $`j_i \le J` has the polynomial symbol
$`\sum_i c_i (2\pi i)^{j_i} \prod_l \langle \xi, m_i(l) \rangle`, and every polynomial function of
$`\xi` is such a symbol, by expanding it in the coordinates $`\langle \xi, b_l \rangle` of a basis.
For $`u \in W^{k+J,p}(E)` the Fourier multiplier with this symbol sends the tempered distribution of
$`u` to $`\sum_i c_i` times the tempered distributions of the weak derivatives
$`\partial^{m_i} u \in W^{k,p}(E)`, an element of $`H^{k,p}(E, \mathbb{C})`
({forward}`TauCeti.Wkp.fourierMultiplierCLM_toDistr_toBesselPotentialSpace`). So a polynomial
multiplier of degree $`J` maps the image of $`W^{k+J,p}(E)` into $`H^{k,p}(E, \mathbb{C})`, and on
that image it is computed by weak derivatives.

## Main declarations

* {forward}`TauCeti.Wkp.toDistr_toBesselPotentialSpace_iteratedLineDerivL`: the identification
  commutes with iterated directional derivatives.
* {forward}`TauCeti.Wkp.fourierMultiplierCLM_toDistr_toBesselPotentialSpace`: the identification
  commutes with Fourier multipliers of polynomial symbols.

## References

* E. M. Stein, _Singular Integrals and Differentiability Properties of Functions_, Chapter V, §3.
* L. Hörmander, _The Analysis of Linear Partial Differential Operators I_, Section 7.1 (the
  Fourier transform of derivatives of tempered distributions).
-/

public section

noncomputable section

open MeasureTheory TemperedDistribution
open scoped ENNReal LineDeriv BesselPotentialSpace

namespace TauCeti.Wkp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {p : ℝ≥0∞} [Fact (1 ≤ p)]

variable (hp : 1 < p) (hp_top : p ≠ ∞)
include hp hp_top

/-- *The identification commutes with iterated derivatives.* For $`u \in W^{k+j,p}(E)` and
directions {lean}`m : Fin j → E`, the tempered distribution of the iterated weak derivative
{lean}`TauCeti.Wkp.iteratedLineDerivL k j m u` $`\in W^{k,p}(E)` is the iterated derivative
$`\partial^{m}` of the tempered distribution of {lean}`u`. -/
theorem toDistr_toBesselPotentialSpace_iteratedLineDerivL (k j : ℕ) (m : Fin j → E)
    (u : Wkp (volume : Measure E) ⊤ p (k + j)) :
    (toBesselPotentialSpace hp hp_top k (iteratedLineDerivL k j m u)).toDistr =
      ∂^{m} (toBesselPotentialSpace hp hp_top (k + j) u).toDistr := by
  induction j with
  | zero =>
    rw [iteratedLineDerivL_zero, LineDeriv.iteratedLineDerivOp_fin_zero]
    -- `k + 0` reduces definitionally to `k`, so both sides apply `toBesselPotentialSpace` at
    -- order `k` to `u`. (`ContinuousLinearMap.id_apply` does not rewrite this goal, whose argument
    -- `u` is indexed by `k + 0` rather than `k`.)
    rfl
  | succ j ih =>
    -- `iteratedLineDerivL` differentiates along `m 0` first, while `∂^{m}` applies `∂_{m 0}` last;
    -- the two orders agree because `∂_{m 0}` is a Fourier multiplier.
    rw [iteratedLineDerivL_succ, ContinuousLinearMap.comp_apply, ih,
      ← lineDerivOp_toDistr_toBesselPotentialSpace_of_hasWeakLineDerivOn hp hp_top hp hp_top
        (hasWeakLineDerivOn_lineDerivL (m 0) (k + j) u),
      ← fourierMultiplierCLM_two_pi_I_smul_inner, iteratedLineDerivOp_fourierMultiplierCLM
        (by fun_prop), fourierMultiplierCLM_two_pi_I_smul_inner,
      LineDeriv.iteratedLineDerivOp_succ_left]
    -- `k + j + 1` and `k + (j + 1)` are the same order, by the defining equation of `Nat.add`.
    rfl

open Real Complex in
/-- *The identification commutes with Fourier multipliers of polynomial symbols.* Let
$`P = \sum_i c_i \partial^{m_i}` be a constant-coefficient differential operator with complex
coefficients $`c_i` and terms of orders $`j_i \le J`, with polynomial symbol
$`\sum_i c_i (2\pi i)^{j_i} \prod_l \langle \xi, m_i(l) \rangle`. For $`u \in W^{k+J,p}(E)`, the
Fourier multiplier with this symbol maps the tempered distribution of {lean}`u` to $`\sum_i c_i`
times the tempered distributions of the iterated weak derivatives $`\partial^{m_i} u \in W^{k,p}(E)`
of the truncations of {lean}`u` to $`W^{k+j_i,p}(E)`. -/
theorem fourierMultiplierCLM_toDistr_toBesselPotentialSpace {ι : Type*} (s : Finset ι) (c : ι → ℂ)
    {j : ι → ℕ} (m : ∀ i, Fin (j i) → E) {k J : ℕ} (hj : ∀ i, j i ≤ J)
    (u : Wkp (volume : Measure E) ⊤ p (k + J)) :
    fourierMultiplierCLM ℂ
        (fun ξ ↦ ∑ i ∈ s, c i * ((2 * π * I) ^ j i * ∏ l, (inner ℝ ξ (m i l) : ℂ)))
        (toBesselPotentialSpace hp hp_top (k + J) u).toDistr =
      ∑ i ∈ s, c i • (toBesselPotentialSpace hp hp_top k (iteratedLineDerivL k (j i) (m i)
        (toOrderL (Nat.add_le_add_left (hj i) k) u))).toDistr := by
  have hsymb (i : ι) := hasTemperateGrowth_two_pi_I_pow_mul_prod_inner (m i)
  rw [fourierMultiplierCLM_sum ℂ fun i _ ↦ (Function.HasTemperateGrowth.const _).fun_mul (hsymb i),
    sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [toDistr_toBesselPotentialSpace_iteratedLineDerivL,
    ← inclusion_toBesselPotentialSpace_toOrderL, BesselPotentialSpace.toDistr_inclusion,
    ← fourierMultiplierCLM_two_pi_I_pow_mul_prod_inner, ← smul_apply,
    ← fourierMultiplierCLM_smul (hsymb i)]
  simp only [Pi.smul_def, smul_eq_mul]

end TauCeti.Wkp
