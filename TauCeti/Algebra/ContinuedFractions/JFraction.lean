/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.ContinuedFractions.Basic
public import TauCeti.RingTheory.Polynomial.ThreeTermRecurrence
import Mathlib.Algebra.ContinuedFractions.ContinuantsRecurrence
import scripts.DocRoles

set_option doc.verso true

/-!
# The J-fraction of a three-term recurrence

Given sequences $`\alpha \beta : \mathbb{N} \to K`, the _J-fraction_ (Jacobi continued fraction) is

  $`1 / (z - \alpha_0 - \beta_1 / (z - \alpha_1 - \beta_2 / (z - \alpha_2 - \cdots)))`,

the generalized continued fraction with head $`0`, first partial pair $`(1, z - \alpha_0)` and
$`k`-th partial pair $`(-\beta_k, z - \alpha_k)` for $`k \ge 1`. Its continuant recurrence is the
three-term recurrence of {name}`Polynomial.monicThreeTerm` with coefficients $`\alpha`, $`\beta`, so
over a field its continuants are the values at $`z` of the corecursive polynomials $`p_n^{(0)}`
(numerators) and of the recurrence polynomials $`p_n` (denominators), and its $`n`-th continuant
quotient {name}`GenContFract.convs` is $`p_n^{(0)}(z) / p_n(z)`.

The continuant quotient {name (full := GenContFract.convs)}`convs` is not in general the nested
approximant $`F_n = 1 / (z - \alpha_0 - \beta_1 / (\cdots - \beta_{n-1} / (z - \alpha_{n-1})))` of
DLMF 18.2.35, obtained by truncating the fraction, which is {name}`GenContFract.convs'`. The two
agree when the intermediate denominators do not vanish (Mathlib's
{name (scope := "Mathlib.Algebra.ContinuedFractions.ConvergentsEquiv")}`GenContFract.convs_eq_convs'`
gives this for fractions with positive partial pairs over a linearly ordered field). With a
vanishing intermediate denominator they can differ even when $`p_n(z) \ne 0`, because $`x / 0 = 0`
in the nested form: for $`n = 2` and $`z = \alpha_1`,
$`\operatorname{convs}'(2) = 1 / (z - \alpha_0)` while
$`\operatorname{convs}(2) = 0 / (-\beta_1) = 0`.

## Main definitions

* {forward}`TauCeti.jFraction`: the J-fraction of the recurrence coefficients
  $`\alpha`, $`\beta` at $`z`.

## Main results

* {forward}`TauCeti.conts_jFraction`: the $`n`-th continuants of the
  J-fraction {forward}`TauCeti.jFraction` of $`\alpha`, $`\beta` at $`z` are
  $`(p_n^{(0)}(z), p_n(z))`.
* {forward}`TauCeti.convs_jFraction`: the $`n`-th continuant quotient
  {name (full := GenContFract.convs)}`convs` of the J-fraction {forward}`TauCeti.jFraction` of
  $`\alpha`, $`\beta` at $`z` is $`p_n^{(0)}(z) / p_n(z)`.

## References

* T. S. Chihara, _An Introduction to Orthogonal Polynomials_, Gordon and Breach, 1978, Ch. III,
  (4.2)–(4.3), pp. 85–86.
* W. Gautschi, _Orthogonal Polynomials: Computation and Approximation_, Oxford University Press,
  2004, Theorem 1.34, p. 16.
* _NIST Digital Library of Mathematical Functions_, equations 18.2.34–18.2.35.
-/

public section

open Polynomial

namespace TauCeti

section Ring

variable {K : Type*} [Ring K]

/-- The J-fraction
$`1 / (z - \alpha_0 - \beta_1 / (z - \alpha_1 - \beta_2 / (z - \alpha_2 - \cdots)))` of the
recurrence coefficients $`\alpha \beta : \mathbb{N} \to K` at {lean}`z` (DLMF 18.2.34): the
generalized continued fraction with head $`0`, first partial pair $`(1, z - \alpha_0)` and $`k`-th
partial pair $`(-\beta_k, z - \alpha_k)` for $`k \ge 1`. The coefficient $`\beta_0` is never used.
-/
def jFraction (α β : ℕ → K) (z : K) : GenContFract K :=
  ⟨0, Stream'.Seq.ofStream fun k => if k = 0 then ⟨1, z - α 0⟩ else ⟨-β k, z - α k⟩⟩

variable (α β : ℕ → K) (z : K)

/-- Unfolding {name}`jFraction` to its head and its stream of partial pairs. -/
theorem jFraction_def :
    jFraction α β z =
      ⟨0, Stream'.Seq.ofStream fun k => if k = 0 then ⟨1, z - α 0⟩ else ⟨-β k, z - α k⟩⟩ :=
  (rfl)

/-- The head term of the J-fraction is $`0`. -/
@[simp]
theorem jFraction_h : (jFraction α β z).h = 0 := (rfl)

/-- The first partial pair of the J-fraction is $`(1, z - \alpha_0)`. -/
@[simp]
theorem jFraction_s_get?_zero : (jFraction α β z).s.get? 0 = some ⟨1, z - α 0⟩ := (rfl)

/-- The $`(n + 1)`-st partial pair of the J-fraction is $`(-\beta_{n+1}, z - \alpha_{n+1})`. -/
@[simp]
theorem jFraction_s_get?_succ (n : ℕ) :
    (jFraction α β z).s.get? (n + 1) = some ⟨-β (n + 1), z - α (n + 1)⟩ := (rfl)

end Ring

section Field

variable {K : Type*} [Field K] (α β : ℕ → K) (z : K)

/-- The continuants of the J-fraction are the values at {lean}`z` of the corecursive and of the
recurrence polynomials: $`\operatorname{conts}(n) = (p_n^{(0)}(z), p_n(z))` (Chihara, Ch. III,
(4.2)–(4.3); Gautschi, Theorem 1.34). -/
theorem conts_jFraction (n : ℕ) :
    (jFraction α β z).conts n = ⟨(corecursive α β n).eval z, (monicThreeTerm α β n).eval z⟩ := by
  induction n using Nat.twoStepInduction with
  | zero => simp [GenContFract.zeroth_cont_eq_h_one]
  | one => simp [GenContFract.first_cont_eq (jFraction_s_get?_zero α β z)]
  | more n ih₀ ih₁ =>
    rw [GenContFract.conts_recurrence (jFraction_s_get?_succ α β z n) ih₀ ih₁]
    simp only [corecursive_add_two, monicThreeTerm_add_two, eval_sub, eval_mul, eval_X, eval_C]
    congr 1 <;> ring

/-- The {lean}`n`-th continuant quotient $`\operatorname{convs}(n) = A_n / B_n` of the J-fraction is
the quotient $`p_n^{(0)}(z) / p_n(z)` of the values at {lean}`z` of the corecursive and of the
recurrence polynomials. When $`p_n(z) = 0` both sides are $`0`, by the convention $`x / 0 = 0`. DLMF
18.2.35 states this quotient for the nested approximant $`F_n`, which is
{name}`GenContFract.convs'`; identifying {name (full := GenContFract.convs)}`convs` with
{name (full := GenContFract.convs')}`convs'` requires the intermediate denominators to be nonzero.
-/
theorem convs_jFraction (n : ℕ) :
    (jFraction α β z).convs n = (corecursive α β n).eval z / (monicThreeTerm α β n).eval z := by
  rw [GenContFract.conv_eq_num_div_den, GenContFract.num_eq_conts_a,
    GenContFract.den_eq_conts_b, conts_jFraction]

end Field

end TauCeti
