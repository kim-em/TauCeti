/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import TauCeti.LinearAlgebra.Matrix.Metzler

import TauCeti.Analysis.Normed.Algebra.Exponential
import scripts.DocRoles

set_option doc.verso true

/-!
# Uniformization of a matrix exponential

Let $`Q` be a real square matrix, $`r \ne 0` a real rate and
$`K = \operatorname{uniformized}(Q, r)`, the matrix $`1 + r^{-1} \cdot Q`. For every real time $`t`,

$`\exp (t \cdot Q) = \sum_k e^{-r t} \frac{(r t)^k}{k!} \cdot K^k`

({forward}`Matrix.hasSum_uniformized_pow`, and entrywise
{forward}`Matrix.hasSum_uniformized_pow_apply`). When $`Q` is a Q-matrix and $`r > 0` is at least
every total jump rate $`-Q(i, i)`, the matrix $`K` is stochastic
({name}`Matrix.uniformized_mem_rowStochastic_iff`) and the weights $`e^{-r t} (r t)^k / k!` are the
Poisson probabilities of mean $`r t`: the transition matrix $`\exp (t \cdot Q)` of the
continuous-time chain at a time $`t \ge 0` is the average of the $`k`-step transition matrices of
the discrete chain $`K` over a Poisson number $`k` of steps. This reduces questions about
$`\exp (t \cdot Q)`, such as its stationary vectors and the positivity of its entries, to questions
about the powers of $`K`.

The identity is algebraic: $`t \cdot Q = (r t) \cdot K - (r t) \cdot 1`, the two terms commute, and
$`\exp (-(r t) \cdot 1) = e^{-r t} \cdot 1`, so
$`\exp (t \cdot Q) = e^{-r t} \cdot \exp ((r t) \cdot K)`
({forward}`Matrix.exp_smul_eq_smul_exp_smul_uniformized`); expanding the last exponential into its
series gives the sum. It holds for every $`r \ne 0` and every real $`t`, with no sign condition on
$`Q`, $`r` or $`t`. For $`r = 0` the uniformized matrix is $`1` (Lean's $`0^{-1} = 0`), the series
then sums to $`1`, and the identity fails in general.

## Main results

* {forward}`Matrix.exp_smul_eq_smul_exp_smul_uniformized`:
  $`\exp (t \cdot Q) = e^{-r t} \cdot \exp ((r t) \cdot K)`.
* {forward}`Matrix.hasSum_uniformized_pow`: the series
  $`\sum_k e^{-r t} \frac{(r t)^k}{k!} \cdot K^k` converges to $`\exp (t \cdot Q)`.
* {forward}`Matrix.hasSum_uniformized_pow_apply`: the same identity at each entry.

## References

* D. A. Levin and Y. Peres, _Markov Chains and Mixing Times_, second edition, American
  Mathematical Society, 2017, Section 20.1, equations (20.5) and (20.6), p. 281.
-/

public section

open NormedSpace
open scoped Matrix.Norms.Operator

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- *Uniformization, product form.* For a nonzero rate {lean}`r` and every real time {lean}`t`, the
exponential {lean}`exp (t • Q)` is $`e^{-r t}` times the exponential of $`(r t) \cdot K`, where
$`K = 1 + r^{-1} \cdot Q` is the uniformized matrix. -/
theorem exp_smul_eq_smul_exp_smul_uniformized (Q : Matrix n n ℝ) {r : ℝ} (hr : r ≠ 0) (t : ℝ) :
    exp (t • Q) = Real.exp (-(r * t)) • exp ((r * t) • Q.uniformized r) := by
  have hdecomp : t • Q = (r * t) • Q.uniformized r + (-(r * t)) • (1 : Matrix n n ℝ) := by
    rw [uniformized_def]
    match_scalars
    · field_simp
    · ring
  rw [hdecomp]
  exact exp_add_real_smul_one (A := Matrix n n ℝ) _ _

/-- *Uniformization.* For a real square matrix {lean}`Q`, a nonzero rate {lean}`r` and a real time
{lean}`t`, the exponential {lean}`exp (t • Q)` is the sum of the series
$`\sum_k e^{-r t} \frac{(r t)^k}{k!} \cdot K^k` of powers of the uniformized matrix
$`K = 1 + r^{-1} \cdot Q`. For a Q-matrix, a rate $`r > 0` at least every total jump rate and a time
$`t \ge 0`, $`K` is stochastic and the coefficients are the Poisson probabilities of mean $`r t`. -/
theorem hasSum_uniformized_pow (Q : Matrix n n ℝ) {r : ℝ} (hr : r ≠ 0) (t : ℝ) :
    HasSum (fun k : ℕ ↦ (Real.exp (-(r * t)) * (r * t) ^ k / k.factorial) • Q.uniformized r ^ k)
      (exp (t • Q)) := by
  have hterm : (fun k : ℕ ↦
      (Real.exp (-(r * t)) * (r * t) ^ k / k.factorial) • Q.uniformized r ^ k) =
      fun k : ℕ ↦
        Real.exp (-(r * t)) • ((k.factorial⁻¹ : ℝ) • ((r * t) • Q.uniformized r) ^ k) := by
    funext k
    rw [smul_pow, smul_smul, smul_smul]
    congr 1
    ring
  rw [hterm, exp_smul_eq_smul_exp_smul_uniformized Q hr t]
  exact (exp_series_hasSum_exp' (𝕂 := ℝ) ((r * t) • Q.uniformized r)).const_smul _

/-- *Uniformization, entrywise.* For a real square matrix {lean}`Q`, a nonzero rate {lean}`r`, a
real time {lean}`t` and states $`i, j`, the entry {lean}`exp (t • Q) i j` is the sum of the series
$`\sum_k e^{-r t} \frac{(r t)^k}{k!} \cdot (K^k)(i, j)`, where $`K = 1 + r^{-1} \cdot Q` is the
uniformized matrix. -/
theorem hasSum_uniformized_pow_apply (Q : Matrix n n ℝ) {r : ℝ} (hr : r ≠ 0) (t : ℝ) (i j : n) :
    HasSum (fun k : ℕ ↦ Real.exp (-(r * t)) * (r * t) ^ k / k.factorial * (Q.uniformized r ^ k) i j)
      (exp (t • Q) i j) :=
  Pi.hasSum.mp (Pi.hasSum.mp (hasSum_uniformized_pow Q hr t) i) j

end Matrix
