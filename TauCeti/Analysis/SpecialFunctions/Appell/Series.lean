/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Appell.Basic
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Gauss
import TauCeti.Topology.Algebra.InfiniteSum.Constructions
import scripts.DocRoles

set_option doc.verso true

/-!
# The Appell series

This file defines the sums of the four regularized Appell double series
$`\sum_{m,n} c_{m,n} x^m y^n` (DLMF 16.13.1–16.13.4, divided by the Gamma factors of the bottom
parameters), with the coefficients of {module}`TauCeti.Analysis.SpecialFunctions.Appell.Basic`, and
proves their symmetries, their behaviour under complex conjugation and their values on the two axes.
We also define the classical series by multiplying back the Gamma factors of the bottom parameters
and prove the same symmetries, conjugation laws and axis formulas for them. At a pole of any bottom
Gamma factor the classical series has value $`0` by convention.

The identities hold for all complex parameters and variables, even where a series diverges
and its sum is $`0` by convention, with one restriction. The classical axis formulas for
$`F_2` and $`F_4` require the unused bottom parameter to stay off the poles of $`\Gamma`.
Convergence and analyticity are not treated here.

The series $`\mathbf{F}_1`, $`\mathbf{F}_2` and $`\mathbf{F}_3` converge on proper subdomains of the
domains of the Appell functions, so their sums carry the suffix {lit}`Series`; the series of
$`\mathbf{F}_4` converges on the whole domain of that function, and its sum is the function.

## Main definitions

* {forward}`Complex.regularizedAppellF1Series`, {forward}`Complex.regularizedAppellF2Series`,
  {forward}`Complex.regularizedAppellF3Series`: the sums of the regularized series $`\mathbf{F}_1`,
  $`\mathbf{F}_2`, $`\mathbf{F}_3`.
* {forward}`Complex.appellF1Series`, {forward}`Complex.appellF2Series`,
  {forward}`Complex.appellF3Series`: the classical series, with value $`0` at poles of a bottom
  Gamma factor.
* {forward}`Complex.regularizedAppellF4`: the regularized function $`\mathbf{F}_4`.
* {forward}`Complex.appellF4`: the function $`F_4 = \Gamma(\gamma) \Gamma(\gamma') \mathbf{F}_4`.

## Main results

* {forward}`Complex.appellF1Series_neg_natCast_lower` and its analogues for $`F_2` and $`F_3`:
  vanishing at a nonpositive integral bottom parameter, including either bottom parameter of $`F_2`.
  The rules cover zero, negated natural casts and negative numerals.
* {forward}`Complex.regularizedAppellF1Series_swap`, {forward}`Complex.appellF1Series_swap` and
  their analogues exchange the two variables together with the parameters attached to them.
* {forward}`Complex.appellF3Series_comm_left` and {forward}`Complex.appellF3Series_comm_right`
  exchange $`\alpha \leftrightarrow \beta` and $`\alpha' \leftrightarrow \beta'` independently in
  the classical series $`F_3`.
* {forward}`Complex.regularizedAppellF3Series_comm_left`,
  {forward}`Complex.regularizedAppellF3Series_comm_right`,
  {forward}`Complex.regularizedAppellF4_comm`: the symmetries of $`\mathbf{F}_3` in
  $`\alpha \leftrightarrow \beta` and in $`\alpha' \leftrightarrow \beta'`, and of $`\mathbf{F}_4`
  in $`\alpha \leftrightarrow \beta`.
* {forward}`Complex.regularizedAppellF1Series_conj`, {forward}`Complex.appellF1Series_conj` and
  their analogues conjugate all parameters and variables.
* {forward}`Complex.regularizedAppellF1Series_zero`,
  {forward}`Complex.regularizedAppellF1Series_zero_left` and their analogues reduce the regularized
  series on an axis to a regularized Gauss series, {name}`Complex.regularizedGaussHGFun`, times the
  reciprocal Gamma factor of the unused bottom parameter for $`\mathbf{F}_2` and $`\mathbf{F}_4`.
* {forward}`Complex.appellF1Series_zero`, {forward}`Complex.appellF1Series_zero_left` and their
  analogues reduce the classical series on an axis to {name}`Complex.regularizedGaussHGFun` times
  the Gamma factor of the active bottom parameter, subject to the restriction above for $`F_2` and
  $`F_4`.
* {forward}`Complex.regularizedAppellF1Series_param_zero`,
  {forward}`Complex.regularizedAppellF3Series_param_zero`,
  {forward}`Complex.appellF1Series_param_zero` and {forward}`Complex.appellF3Series_param_zero` give
  the same reductions as on the axis $`y = 0` for every $`y` when $`\beta' = 0`.

## References

* NIST _Digital Library of Mathematical Functions_, 16.13.1–16.13.4,
  {url}`https://dlmf.nist.gov/16.13`.
* K. Matsumoto, _Appell and Lauricella hypergeometric functions_, Chapter 3 of T. H. Koornwinder
  and J. V. Stokman (eds.), _Encyclopedia of Special Functions: The Askey–Bateman Project_,
  Vol. II, Cambridge University Press, 2020, p. 81.
-/

public section

noncomputable section

open ComplexConjugate

namespace Complex

/-- The sum of the regularized Appell series
$`\mathbf{F}_1(\alpha; \beta, \beta'; \gamma; x, y) = \sum c_{m,n} x^m y^n` with the coefficients
{name}`Complex.appellF1Coeff`. Where the double series is not summable the value is $`0`. -/
def regularizedAppellF1Series (a b b' c x y : ℂ) : ℂ :=
  ∑' p : ℕ × ℕ, appellF1Coeff a b b' c p.1 p.2 * x ^ p.1 * y ^ p.2

/-- The regularized series $`\mathbf{F}_1` is the sum of its double series. -/
theorem regularizedAppellF1Series_def (a b b' c x y : ℂ) :
    regularizedAppellF1Series a b b' c x y =
      ∑' p : ℕ × ℕ, appellF1Coeff a b b' c p.1 p.2 * x ^ p.1 * y ^ p.2 := (rfl)

/-- The sum of the regularized Appell series
$`\mathbf{F}_2(\alpha; \beta, \beta'; \gamma, \gamma'; x, y) = \sum c_{m,n} x^m y^n` with the
coefficients {name}`Complex.appellF2Coeff`. Where the double series is not summable the value is
$`0`. -/
def regularizedAppellF2Series (a b b' c c' x y : ℂ) : ℂ :=
  ∑' p : ℕ × ℕ, appellF2Coeff a b b' c c' p.1 p.2 * x ^ p.1 * y ^ p.2

/-- The regularized series $`\mathbf{F}_2` is the sum of its double series. -/
theorem regularizedAppellF2Series_def (a b b' c c' x y : ℂ) :
    regularizedAppellF2Series a b b' c c' x y =
      ∑' p : ℕ × ℕ, appellF2Coeff a b b' c c' p.1 p.2 * x ^ p.1 * y ^ p.2 := (rfl)

/-- The sum of the regularized Appell series
$`\mathbf{F}_3(\alpha, \alpha'; \beta, \beta'; \gamma; x, y) = \sum c_{m,n} x^m y^n` with the
coefficients {name}`Complex.appellF3Coeff`. Where the double series is not summable the value is
$`0`. -/
def regularizedAppellF3Series (a a' b b' c x y : ℂ) : ℂ :=
  ∑' p : ℕ × ℕ, appellF3Coeff a a' b b' c p.1 p.2 * x ^ p.1 * y ^ p.2

/-- The regularized series $`\mathbf{F}_3` is the sum of its double series. -/
theorem regularizedAppellF3Series_def (a a' b b' c x y : ℂ) :
    regularizedAppellF3Series a a' b b' c x y =
      ∑' p : ℕ × ℕ, appellF3Coeff a a' b b' c p.1 p.2 * x ^ p.1 * y ^ p.2 := (rfl)

/-- The regularized Appell function
$`\mathbf{F}_4(\alpha, \beta; \gamma, \gamma'; x, y) = \sum c_{m,n} x^m y^n` with the coefficients
{name}`Complex.appellF4Coeff`. Where the double series is not summable the value is $`0`. -/
def regularizedAppellF4 (a b c c' x y : ℂ) : ℂ :=
  ∑' p : ℕ × ℕ, appellF4Coeff a b c c' p.1 p.2 * x ^ p.1 * y ^ p.2

/-- The regularized function $`\mathbf{F}_4` is the sum of its double series. -/
theorem regularizedAppellF4_def (a b c c' x y : ℂ) :
    regularizedAppellF4 a b c c' x y =
      ∑' p : ℕ × ℕ, appellF4Coeff a b c c' p.1 p.2 * x ^ p.1 * y ^ p.2 := (rfl)

/-- The classical series $`F_1 = \Gamma(\gamma) \mathbf{F}_1`, with value $`0` at poles of
$`\Gamma(\gamma)`. -/
def appellF1Series (a b b' c x y : ℂ) : ℂ :=
  Gamma c * regularizedAppellF1Series a b b' c x y

/-- The normalization of the classical series $`F_1`. -/
theorem appellF1Series_def (a b b' c x y : ℂ) :
    appellF1Series a b b' c x y = Gamma c * regularizedAppellF1Series a b b' c x y := (rfl)

/-- The classical series $`F_2 = \Gamma(\gamma) \Gamma(\gamma') \mathbf{F}_2`, with value $`0` at
poles of either Gamma factor. -/
def appellF2Series (a b b' c c' x y : ℂ) : ℂ :=
  Gamma c * Gamma c' * regularizedAppellF2Series a b b' c c' x y

/-- The normalization of the classical series $`F_2`. -/
theorem appellF2Series_def (a b b' c c' x y : ℂ) :
    appellF2Series a b b' c c' x y =
      Gamma c * Gamma c' * regularizedAppellF2Series a b b' c c' x y := (rfl)

/-- The classical series $`F_3 = \Gamma(\gamma) \mathbf{F}_3`, with value $`0` at poles of
$`\Gamma(\gamma)`. -/
def appellF3Series (a a' b b' c x y : ℂ) : ℂ :=
  Gamma c * regularizedAppellF3Series a a' b b' c x y

/-- The normalization of the classical series $`F_3`. -/
theorem appellF3Series_def (a a' b b' c x y : ℂ) :
    appellF3Series a a' b b' c x y = Gamma c * regularizedAppellF3Series a a' b b' c x y := (rfl)

/-- The Appell function
$`F_4(\alpha, \beta; \gamma, \gamma'; x, y) = \Gamma(\gamma) \Gamma(\gamma') \mathbf{F}_4(\alpha, \beta; \gamma, \gamma'; x, y)`.
At a pole of $`\Gamma(\gamma)` or of $`\Gamma(\gamma')` the value is $`0`, since
{name}`Complex.Gamma` vanishes there. -/
def appellF4 (a b c c' x y : ℂ) : ℂ := Gamma c * Gamma c' * regularizedAppellF4 a b c c' x y

/-- The function $`F_4` is $`\Gamma(\gamma) \Gamma(\gamma')` times the regularized function
$`\mathbf{F}_4`. -/
theorem appellF4_def (a b c c' x y : ℂ) :
    appellF4 a b c c' x y = Gamma c * Gamma c' * regularizedAppellF4 a b c c' x y := (rfl)

/-! ### Exchanging the variables and the parameters -/

/-- The series $`\mathbf{F}_1` is unchanged under the exchange
$`(\beta, x) \leftrightarrow (\beta', y)`. -/
theorem regularizedAppellF1Series_swap (a b b' c x y : ℂ) :
    regularizedAppellF1Series a b b' c x y = regularizedAppellF1Series a b' b c y x := by
  rw [regularizedAppellF1Series_def, regularizedAppellF1Series_def,
    ← (Equiv.prodComm ℕ ℕ).tsum_eq]
  exact tsum_congr fun p ↦ by
    rw [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, appellF1Coeff_swap, mul_right_comm]

/-- The series $`\mathbf{F}_2` is unchanged under the exchange
$`(\beta, \gamma, x) \leftrightarrow (\beta', \gamma', y)`. -/
theorem regularizedAppellF2Series_swap (a b b' c c' x y : ℂ) :
    regularizedAppellF2Series a b b' c c' x y = regularizedAppellF2Series a b' b c' c y x := by
  rw [regularizedAppellF2Series_def, regularizedAppellF2Series_def,
    ← (Equiv.prodComm ℕ ℕ).tsum_eq]
  exact tsum_congr fun p ↦ by
    rw [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, appellF2Coeff_swap, mul_right_comm]

/-- The series $`\mathbf{F}_3` is unchanged under the exchange
$`(\alpha, \beta, x) \leftrightarrow (\alpha', \beta', y)`. -/
theorem regularizedAppellF3Series_swap (a a' b b' c x y : ℂ) :
    regularizedAppellF3Series a a' b b' c x y = regularizedAppellF3Series a' a b' b c y x := by
  rw [regularizedAppellF3Series_def, regularizedAppellF3Series_def,
    ← (Equiv.prodComm ℕ ℕ).tsum_eq]
  exact tsum_congr fun p ↦ by
    rw [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, appellF3Coeff_swap, mul_right_comm]

/-- The function $`\mathbf{F}_4` is unchanged under the exchange
$`(\gamma, x) \leftrightarrow (\gamma', y)`. -/
theorem regularizedAppellF4_swap (a b c c' x y : ℂ) :
    regularizedAppellF4 a b c c' x y = regularizedAppellF4 a b c' c y x := by
  rw [regularizedAppellF4_def, regularizedAppellF4_def, ← (Equiv.prodComm ℕ ℕ).tsum_eq]
  exact tsum_congr fun p ↦ by
    rw [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, appellF4Coeff_swap, mul_right_comm]

/-- The series $`\mathbf{F}_3` is symmetric in $`\alpha` and $`\beta`. -/
theorem regularizedAppellF3Series_comm_left (a a' b b' c x y : ℂ) :
    regularizedAppellF3Series a a' b b' c x y = regularizedAppellF3Series b a' a b' c x y := by
  simp only [regularizedAppellF3Series_def, appellF3Coeff_comm_left a a' b b' c]

/-- The series $`\mathbf{F}_3` is symmetric in $`\alpha'` and $`\beta'`. -/
theorem regularizedAppellF3Series_comm_right (a a' b b' c x y : ℂ) :
    regularizedAppellF3Series a a' b b' c x y = regularizedAppellF3Series a b' b a' c x y := by
  simp only [regularizedAppellF3Series_def, appellF3Coeff_comm_right a a' b b' c]

/-- The function $`\mathbf{F}_4` is symmetric in $`\alpha` and $`\beta`. -/
theorem regularizedAppellF4_comm (a b c c' x y : ℂ) :
    regularizedAppellF4 a b c c' x y = regularizedAppellF4 b a c c' x y := by
  simp only [regularizedAppellF4_def, appellF4Coeff_comm a b c c']

/-- The classical series $`F_1` is unchanged under the exchange
$`(\beta, x) \leftrightarrow (\beta', y)`. -/
theorem appellF1Series_swap (a b b' c x y : ℂ) :
    appellF1Series a b b' c x y = appellF1Series a b' b c y x := by
  rw [appellF1Series_def, appellF1Series_def, regularizedAppellF1Series_swap]

/-- The classical series $`F_2` is unchanged under the exchange
$`(\beta, \gamma, x) \leftrightarrow (\beta', \gamma', y)`. -/
theorem appellF2Series_swap (a b b' c c' x y : ℂ) :
    appellF2Series a b b' c c' x y = appellF2Series a b' b c' c y x := by
  rw [appellF2Series_def, appellF2Series_def, regularizedAppellF2Series_swap, mul_comm (Gamma c)]

/-- The classical series $`F_3` is unchanged under the exchange
$`(\alpha, \beta, x) \leftrightarrow (\alpha', \beta', y)`. -/
theorem appellF3Series_swap (a a' b b' c x y : ℂ) :
    appellF3Series a a' b b' c x y = appellF3Series a' a b' b c y x := by
  rw [appellF3Series_def, appellF3Series_def, regularizedAppellF3Series_swap]

/-- The classical series $`F_3` is symmetric in $`\alpha` and $`\beta`. -/
theorem appellF3Series_comm_left (a a' b b' c x y : ℂ) :
    appellF3Series a a' b b' c x y = appellF3Series b a' a b' c x y := by
  rw [appellF3Series_def, appellF3Series_def, regularizedAppellF3Series_comm_left]

/-- The classical series $`F_3` is symmetric in $`\alpha'` and $`\beta'`. -/
theorem appellF3Series_comm_right (a a' b b' c x y : ℂ) :
    appellF3Series a a' b b' c x y = appellF3Series a b' b a' c x y := by
  rw [appellF3Series_def, appellF3Series_def, regularizedAppellF3Series_comm_right]

/-- The function $`F_4` is unchanged under the exchange $`(\gamma, x) \leftrightarrow (\gamma', y)`.
-/
theorem appellF4_swap (a b c c' x y : ℂ) : appellF4 a b c c' x y = appellF4 a b c' c y x := by
  rw [appellF4_def, appellF4_def, regularizedAppellF4_swap, mul_comm (Gamma c)]

/-- The function $`F_4` is symmetric in $`\alpha` and $`\beta`. -/
theorem appellF4_comm (a b c c' x y : ℂ) : appellF4 a b c c' x y = appellF4 b a c c' x y := by
  rw [appellF4_def, appellF4_def, regularizedAppellF4_comm]

/-! ### Classical series at poles of the bottom Gamma factors -/

/-- The classical series $`F_1` vanishes at $`\gamma = -n` by convention. -/
@[simp] theorem appellF1Series_neg_natCast_lower (a b b' : ℂ) (n : ℕ) (x y : ℂ) :
    appellF1Series a b b' (-n) x y = 0 := by
  simp [appellF1Series_def, Gamma_neg_nat_eq_zero]

/-- The classical series $`F_1` vanishes at $`\gamma = 0` by convention. -/
@[simp] theorem appellF1Series_zero_lower (a b b' x y : ℂ) : appellF1Series a b b' 0 x y = 0 := by
  simpa using appellF1Series_neg_natCast_lower a b b' 0 x y

/-- The classical series $`F_1` vanishes at $`\gamma = -1` by convention. -/
@[simp] theorem appellF1Series_neg_one_lower (a b b' x y : ℂ) :
    appellF1Series a b b' (-1) x y = 0 := by
  simpa using appellF1Series_neg_natCast_lower a b b' 1 x y

/-- The classical series $`F_1` vanishes at each numeral $`\gamma \le -2` by convention. -/
@[simp] theorem appellF1Series_neg_ofNat_lower (a b b' x y : ℂ) (n : ℕ) [n.AtLeastTwo] :
    appellF1Series a b b' (-ofNat(n)) x y = 0 := by
  rw [← Nat.cast_ofNat, appellF1Series_neg_natCast_lower]

/-- The classical series $`F_2` vanishes at $`\gamma = -n` by convention. -/
@[simp] theorem appellF2Series_neg_natCast_lower_left (a b b' : ℂ) (n : ℕ) (c' x y : ℂ) :
    appellF2Series a b b' (-n) c' x y = 0 := by
  simp [appellF2Series_def, Gamma_neg_nat_eq_zero]

/-- The classical series $`F_2` vanishes at $`\gamma = 0` by convention. -/
@[simp] theorem appellF2Series_zero_lower_left (a b b' c' x y : ℂ) :
    appellF2Series a b b' 0 c' x y = 0 := by
  simpa using appellF2Series_neg_natCast_lower_left a b b' 0 c' x y

/-- The classical series $`F_2` vanishes at $`\gamma = -1` by convention. -/
@[simp] theorem appellF2Series_neg_one_lower_left (a b b' c' x y : ℂ) :
    appellF2Series a b b' (-1) c' x y = 0 := by
  simpa using appellF2Series_neg_natCast_lower_left a b b' 1 c' x y

/-- The classical series $`F_2` vanishes at each numeral $`\gamma \le -2` by convention. -/
@[simp] theorem appellF2Series_neg_ofNat_lower_left (a b b' c' x y : ℂ) (n : ℕ) [n.AtLeastTwo] :
    appellF2Series a b b' (-ofNat(n)) c' x y = 0 := by
  rw [← Nat.cast_ofNat, appellF2Series_neg_natCast_lower_left]

/-- The classical series $`F_2` vanishes at $`\gamma' = -n` by convention. -/
@[simp] theorem appellF2Series_neg_natCast_lower_right (a b b' c : ℂ) (n : ℕ) (x y : ℂ) :
    appellF2Series a b b' c (-n) x y = 0 := by
  rw [appellF2Series_swap, appellF2Series_neg_natCast_lower_left]

/-- The classical series $`F_2` vanishes at $`\gamma' = 0` by convention. -/
@[simp] theorem appellF2Series_zero_lower_right (a b b' c x y : ℂ) :
    appellF2Series a b b' c 0 x y = 0 := by
  rw [appellF2Series_swap, appellF2Series_zero_lower_left]

/-- The classical series $`F_2` vanishes at $`\gamma' = -1` by convention. -/
@[simp] theorem appellF2Series_neg_one_lower_right (a b b' c x y : ℂ) :
    appellF2Series a b b' c (-1) x y = 0 := by
  simpa using appellF2Series_neg_natCast_lower_right a b b' c 1 x y

/-- The classical series $`F_2` vanishes at each numeral $`\gamma' \le -2` by convention. -/
@[simp] theorem appellF2Series_neg_ofNat_lower_right (a b b' c x y : ℂ) (n : ℕ) [n.AtLeastTwo] :
    appellF2Series a b b' c (-ofNat(n)) x y = 0 := by
  rw [← Nat.cast_ofNat, appellF2Series_neg_natCast_lower_right]

/-- The classical series $`F_3` vanishes at $`\gamma = -n` by convention. -/
@[simp] theorem appellF3Series_neg_natCast_lower (a a' b b' : ℂ) (n : ℕ) (x y : ℂ) :
    appellF3Series a a' b b' (-n) x y = 0 := by
  simp [appellF3Series_def, Gamma_neg_nat_eq_zero]

/-- The classical series $`F_3` vanishes at $`\gamma = 0` by convention. -/
@[simp] theorem appellF3Series_zero_lower (a a' b b' x y : ℂ) :
    appellF3Series a a' b b' 0 x y = 0 := by
  simpa using appellF3Series_neg_natCast_lower a a' b b' 0 x y

/-- The classical series $`F_3` vanishes at $`\gamma = -1` by convention. -/
@[simp] theorem appellF3Series_neg_one_lower (a a' b b' x y : ℂ) :
    appellF3Series a a' b b' (-1) x y = 0 := by
  simpa using appellF3Series_neg_natCast_lower a a' b b' 1 x y

/-- The classical series $`F_3` vanishes at each numeral $`\gamma \le -2` by convention. -/
@[simp] theorem appellF3Series_neg_ofNat_lower (a a' b b' x y : ℂ) (n : ℕ) [n.AtLeastTwo] :
    appellF3Series a a' b b' (-ofNat(n)) x y = 0 := by
  rw [← Nat.cast_ofNat, appellF3Series_neg_natCast_lower]

/-! ### Conjugation -/

/-- The series $`\mathbf{F}_1` at conjugate parameters and variables is the conjugate. -/
theorem regularizedAppellF1Series_conj (a b b' c x y : ℂ) :
    regularizedAppellF1Series (conj a) (conj b) (conj b') (conj c) (conj x) (conj y) =
      conj (regularizedAppellF1Series a b b' c x y) := by
  simp only [regularizedAppellF1Series_def, conj_tsum, map_mul, map_pow, appellF1Coeff_conj]

/-- The series $`\mathbf{F}_2` at conjugate parameters and variables is the conjugate. -/
theorem regularizedAppellF2Series_conj (a b b' c c' x y : ℂ) :
    regularizedAppellF2Series (conj a) (conj b) (conj b') (conj c) (conj c') (conj x) (conj y) =
      conj (regularizedAppellF2Series a b b' c c' x y) := by
  simp only [regularizedAppellF2Series_def, conj_tsum, map_mul, map_pow, appellF2Coeff_conj]

/-- The series $`\mathbf{F}_3` at conjugate parameters and variables is the conjugate. -/
theorem regularizedAppellF3Series_conj (a a' b b' c x y : ℂ) :
    regularizedAppellF3Series (conj a) (conj a') (conj b) (conj b') (conj c) (conj x) (conj y) =
      conj (regularizedAppellF3Series a a' b b' c x y) := by
  simp only [regularizedAppellF3Series_def, conj_tsum, map_mul, map_pow, appellF3Coeff_conj]

/-- The function $`\mathbf{F}_4` at conjugate parameters and variables is the conjugate. -/
theorem regularizedAppellF4_conj (a b c c' x y : ℂ) :
    regularizedAppellF4 (conj a) (conj b) (conj c) (conj c') (conj x) (conj y) =
      conj (regularizedAppellF4 a b c c' x y) := by
  simp only [regularizedAppellF4_def, conj_tsum, map_mul, map_pow, appellF4Coeff_conj]

/-- The classical series $`F_1` at conjugate parameters and variables is the conjugate. -/
theorem appellF1Series_conj (a b b' c x y : ℂ) :
    appellF1Series (conj a) (conj b) (conj b') (conj c) (conj x) (conj y) =
      conj (appellF1Series a b b' c x y) := by
  simp only [appellF1Series_def, map_mul, regularizedAppellF1Series_conj, Gamma_conj]

/-- The classical series $`F_2` at conjugate parameters and variables is the conjugate. -/
theorem appellF2Series_conj (a b b' c c' x y : ℂ) :
    appellF2Series (conj a) (conj b) (conj b') (conj c) (conj c') (conj x) (conj y) =
      conj (appellF2Series a b b' c c' x y) := by
  simp only [appellF2Series_def, map_mul, regularizedAppellF2Series_conj, Gamma_conj]

/-- The classical series $`F_3` at conjugate parameters and variables is the conjugate. -/
theorem appellF3Series_conj (a a' b b' c x y : ℂ) :
    appellF3Series (conj a) (conj a') (conj b) (conj b') (conj c) (conj x) (conj y) =
      conj (appellF3Series a a' b b' c x y) := by
  simp only [appellF3Series_def, map_mul, regularizedAppellF3Series_conj, Gamma_conj]

/-- The function $`F_4` at conjugate parameters and variables is the conjugate. -/
theorem appellF4_conj (a b c c' x y : ℂ) :
    appellF4 (conj a) (conj b) (conj c) (conj c') (conj x) (conj y) =
      conj (appellF4 a b c c' x y) := by
  simp only [appellF4_def, map_mul, regularizedAppellF4_conj, Gamma_conj]

/-! ### Values on the axes -/

/-- On the axis $`y = 0`,
$`\mathbf{F}_1(\alpha; \beta, \beta'; \gamma; x, 0) = \mathbf{F}(\alpha, \beta; \gamma; x)`, the
regularized Gauss series. The identity holds for every {lean}`x`; both sides are $`0` where the
Gauss series is not summable. -/
@[simp low]
theorem regularizedAppellF1Series_zero (a b b' c x : ℂ) :
    regularizedAppellF1Series a b b' c x 0 = regularizedGaussHGFun a b c x := by
  rw [regularizedAppellF1Series_def, regularizedGaussHGFun_eq_tsum_regularizedHGFunCoeff,
    TauCeti.tsum_prod_eq_tsum_of_forall_snd_ne 0 fun m n hn ↦ by rw [zero_pow hn, mul_zero]]
  simp only [appellF1Coeff_zero_right, pow_zero, mul_one]

/-- On the axis $`x = 0`,
$`\mathbf{F}_1(\alpha; \beta, \beta'; \gamma; 0, y) = \mathbf{F}(\alpha, \beta'; \gamma; y)`. -/
@[simp low]
theorem regularizedAppellF1Series_zero_left (a b b' c y : ℂ) :
    regularizedAppellF1Series a b b' c 0 y = regularizedGaussHGFun a b' c y := by
  rw [regularizedAppellF1Series_swap, regularizedAppellF1Series_zero]

/-- On the axis $`y = 0`,
$`\mathbf{F}_2(\alpha; \beta, \beta'; \gamma, \gamma'; x, 0) = \Gamma(\gamma')^{-1} \mathbf{F}(\alpha, \beta; \gamma; x)`.
-/
@[simp low]
theorem regularizedAppellF2Series_zero (a b b' c c' x : ℂ) :
    regularizedAppellF2Series a b b' c c' x 0 = (Gamma c')⁻¹ * regularizedGaussHGFun a b c x := by
  rw [regularizedAppellF2Series_def, regularizedGaussHGFun_eq_tsum_regularizedHGFunCoeff,
    ← tsum_mul_left,
    TauCeti.tsum_prod_eq_tsum_of_forall_snd_ne 0 fun m n hn ↦ by rw [zero_pow hn, mul_zero]]
  refine tsum_congr fun m ↦ ?_
  rw [appellF2Coeff_zero_right, pow_zero, mul_one]
  ring

/-- On the axis $`x = 0`,
$`\mathbf{F}_2(\alpha; \beta, \beta'; \gamma, \gamma'; 0, y) = \Gamma(\gamma)^{-1} \mathbf{F}(\alpha, \beta'; \gamma'; y)`.
-/
@[simp low]
theorem regularizedAppellF2Series_zero_left (a b b' c c' y : ℂ) :
    regularizedAppellF2Series a b b' c c' 0 y = (Gamma c)⁻¹ * regularizedGaussHGFun a b' c' y := by
  rw [regularizedAppellF2Series_swap, regularizedAppellF2Series_zero]

/-- On the axis $`y = 0`,
$`\mathbf{F}_3(\alpha, \alpha'; \beta, \beta'; \gamma; x, 0) = \mathbf{F}(\alpha, \beta; \gamma; x)`.
-/
@[simp low]
theorem regularizedAppellF3Series_zero (a a' b b' c x : ℂ) :
    regularizedAppellF3Series a a' b b' c x 0 = regularizedGaussHGFun a b c x := by
  rw [regularizedAppellF3Series_def, regularizedGaussHGFun_eq_tsum_regularizedHGFunCoeff,
    TauCeti.tsum_prod_eq_tsum_of_forall_snd_ne 0 fun m n hn ↦ by rw [zero_pow hn, mul_zero]]
  simp only [appellF3Coeff_zero_right, pow_zero, mul_one]

/-- On the axis $`x = 0`,
$`\mathbf{F}_3(\alpha, \alpha'; \beta, \beta'; \gamma; 0, y) = \mathbf{F}(\alpha', \beta'; \gamma; y)`.
-/
@[simp low]
theorem regularizedAppellF3Series_zero_left (a a' b b' c y : ℂ) :
    regularizedAppellF3Series a a' b b' c 0 y = regularizedGaussHGFun a' b' c y := by
  rw [regularizedAppellF3Series_swap, regularizedAppellF3Series_zero]

/-- On the axis $`y = 0`,
$`\mathbf{F}_4(\alpha, \beta; \gamma, \gamma'; x, 0) = \Gamma(\gamma')^{-1} \mathbf{F}(\alpha, \beta; \gamma; x)`.
-/
@[simp low]
theorem regularizedAppellF4_zero (a b c c' x : ℂ) :
    regularizedAppellF4 a b c c' x 0 = (Gamma c')⁻¹ * regularizedGaussHGFun a b c x := by
  rw [regularizedAppellF4_def, regularizedGaussHGFun_eq_tsum_regularizedHGFunCoeff, ← tsum_mul_left,
    TauCeti.tsum_prod_eq_tsum_of_forall_snd_ne 0 fun m n hn ↦ by rw [zero_pow hn, mul_zero]]
  refine tsum_congr fun m ↦ ?_
  rw [appellF4Coeff_zero_right, pow_zero, mul_one]
  ring

/-- On the axis $`x = 0`,
$`\mathbf{F}_4(\alpha, \beta; \gamma, \gamma'; 0, y) = \Gamma(\gamma)^{-1} \mathbf{F}(\alpha, \beta; \gamma'; y)`.
-/
@[simp low]
theorem regularizedAppellF4_zero_left (a b c c' y : ℂ) :
    regularizedAppellF4 a b c c' 0 y = (Gamma c)⁻¹ * regularizedGaussHGFun a b c' y := by
  rw [regularizedAppellF4_swap, regularizedAppellF4_zero]

/-- On the axis $`y = 0`, the classical series $`F_1` reduces to the Gauss series in {lean}`x`. -/
@[simp low]
theorem appellF1Series_zero (a b b' c x : ℂ) :
    appellF1Series a b b' c x 0 = Gamma c * regularizedGaussHGFun a b c x := by
  rw [appellF1Series_def, regularizedAppellF1Series_zero]

/-- On the axis $`x = 0`, the classical series $`F_1` reduces to the Gauss series in {lean}`y`. -/
@[simp low]
theorem appellF1Series_zero_left (a b b' c y : ℂ) :
    appellF1Series a b b' c 0 y = Gamma c * regularizedGaussHGFun a b' c y := by
  rw [appellF1Series_swap, appellF1Series_zero]

/-- On $`y = 0`, the classical series $`F_2` reduces to the Gauss series in {lean}`x` if
$`\Gamma(\gamma') \ne 0`. -/
@[simp low]
theorem appellF2Series_zero (a b b' : ℂ) {c' : ℂ} (hc' : ∀ k : ℕ, c' ≠ -k) (c x : ℂ) :
    appellF2Series a b b' c c' x 0 = Gamma c * regularizedGaussHGFun a b c x := by
  rw [appellF2Series_def, regularizedAppellF2Series_zero, mul_assoc,
    mul_inv_cancel_left₀ (Gamma_ne_zero hc')]

/-- On $`x = 0`, the classical series $`F_2` reduces to the Gauss series in {lean}`y` if
$`\Gamma(\gamma) \ne 0`. -/
@[simp low]
theorem appellF2Series_zero_left (a b b' : ℂ) {c : ℂ} (hc : ∀ k : ℕ, c ≠ -k) (c' y : ℂ) :
    appellF2Series a b b' c c' 0 y = Gamma c' * regularizedGaussHGFun a b' c' y := by
  rw [appellF2Series_swap, appellF2Series_zero a b' b hc]

/-- On the axis $`y = 0`, the classical series $`F_3` reduces to the Gauss series in {lean}`x`. -/
@[simp low]
theorem appellF3Series_zero (a a' b b' c x : ℂ) :
    appellF3Series a a' b b' c x 0 = Gamma c * regularizedGaussHGFun a b c x := by
  rw [appellF3Series_def, regularizedAppellF3Series_zero]

/-- On the axis $`x = 0`, the classical series $`F_3` reduces to the Gauss series in {lean}`y`. -/
@[simp low]
theorem appellF3Series_zero_left (a a' b b' c y : ℂ) :
    appellF3Series a a' b b' c 0 y = Gamma c * regularizedGaussHGFun a' b' c y := by
  rw [appellF3Series_swap, appellF3Series_zero]

/-- On the axis $`y = 0`, when $`\gamma'` is not a pole of $`\Gamma`,
$`F_4(\alpha, \beta; \gamma, \gamma'; x, 0) = \Gamma(\gamma) \mathbf{F}(\alpha, \beta; \gamma; x)`.
-/
@[simp]
theorem appellF4_zero (a b : ℂ) {c' : ℂ} (hc' : ∀ k : ℕ, c' ≠ -k) (c x : ℂ) :
    appellF4 a b c c' x 0 = Gamma c * regularizedGaussHGFun a b c x := by
  rw [appellF4_def, regularizedAppellF4_zero, mul_assoc, mul_inv_cancel_left₀ (Gamma_ne_zero hc')]

/-- On the axis $`x = 0`, when $`\gamma` is not a pole of $`\Gamma`,
$`F_4(\alpha, \beta; \gamma, \gamma'; 0, y) = \Gamma(\gamma') \mathbf{F}(\alpha, \beta; \gamma'; y)`.
-/
@[simp]
theorem appellF4_zero_left (a b : ℂ) {c : ℂ} (hc : ∀ k : ℕ, c ≠ -k) (c' y : ℂ) :
    appellF4 a b c c' 0 y = Gamma c' * regularizedGaussHGFun a b c' y := by
  rw [appellF4_swap, appellF4_zero a b hc]

/-- For $`\beta' = 0` every term with $`n \ge 1` vanishes:
$`\mathbf{F}_1(\alpha; \beta, 0; \gamma; x, y) = \mathbf{F}(\alpha, \beta; \gamma; x)`.
-/
@[simp]
theorem regularizedAppellF1Series_param_zero (a b c x y : ℂ) :
    regularizedAppellF1Series a b 0 c x y = regularizedGaussHGFun a b c x := by
  rw [regularizedAppellF1Series_def, regularizedGaussHGFun_eq_tsum_regularizedHGFunCoeff,
    TauCeti.tsum_prod_eq_tsum_of_forall_snd_ne 0 fun m n hn ↦ by
      rw [appellF1Coeff_param_zero_of_ne_zero a b c m hn, zero_mul, zero_mul]]
  simp only [appellF1Coeff_zero_right, pow_zero, mul_one]

/-- For $`\beta' = 0` every term with $`n \ge 1` vanishes:
$`\mathbf{F}_3(\alpha, \alpha'; \beta, 0; \gamma; x, y) = \mathbf{F}(\alpha, \beta; \gamma; x)`. -/
@[simp]
theorem regularizedAppellF3Series_param_zero (a a' b c x y : ℂ) :
    regularizedAppellF3Series a a' b 0 c x y = regularizedGaussHGFun a b c x := by
  rw [regularizedAppellF3Series_def, regularizedGaussHGFun_eq_tsum_regularizedHGFunCoeff,
    TauCeti.tsum_prod_eq_tsum_of_forall_snd_ne 0 fun m n hn ↦ by
      rw [appellF3Coeff_param_zero_of_ne_zero a a' b c m hn, zero_mul, zero_mul]]
  simp only [appellF3Coeff_zero_right, pow_zero, mul_one]

/-- For $`\beta' = 0`, the classical series $`F_1` reduces to the Gauss series in {lean}`x` for
every {lean}`y`. -/
@[simp]
theorem appellF1Series_param_zero (a b c x y : ℂ) :
    appellF1Series a b 0 c x y = Gamma c * regularizedGaussHGFun a b c x := by
  rw [appellF1Series_def, regularizedAppellF1Series_param_zero]

/-- For $`\beta' = 0`, the classical series $`F_3` reduces to the Gauss series in {lean}`x` for
every {lean}`y`. -/
@[simp]
theorem appellF3Series_param_zero (a a' b c x y : ℂ) :
    appellF3Series a a' b 0 c x y = Gamma c * regularizedGaussHGFun a b c x := by
  rw [appellF3Series_def, regularizedAppellF3Series_param_zero]

end Complex
