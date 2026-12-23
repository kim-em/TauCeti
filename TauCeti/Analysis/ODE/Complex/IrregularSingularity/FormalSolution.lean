/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.Asymptotics.TruncatedPowerSeries
import TauCeti.Analysis.SpecialFunctions.Complex.Exp.Limits
import TauCeti.RingTheory.PowerSeries.Basic
import TauCeti.RingTheory.PowerSeries.Derivative
import TauCeti.RingTheory.PowerSeries.Trunc
import scripts.DocRoles

set_option doc.verso true

/-!
# Formal solutions at an irregular singularity of rank one

Consider $`w'' + f(z) w' + g(z) w = 0` near $`z = \infty`, where $`f(z) = \sum f_s z^{-s}` and
$`g(z) = \sum g_s z^{-s}` converge for $`|z| > a` (the setting of DLMF §2.7(ii)). When $`f_0`,
$`g_0` and $`g_1` are not all zero, infinity is then an irregular singularity of rank one, and the
equation has formal solutions (DLMF 2.7.8)

$`\exp(\kappa z) z^{\mu} \sum a_s z^{-s}`,

where $`\kappa` is a root of the characteristic equation $`\kappa^2 + f_0 \kappa + g_0 = 0` (2.7.9),
$`\mu = -(\kappa f_1 + g_1) / (f_0 + 2\kappa)` (2.7.10), and the coefficients are determined by
$`a_0 = 1` and the recursion (2.7.11)

$`(f_0 + 2\kappa) s a_s = (s - \mu) (s - 1 - \mu) a_{s-1} + \sum_{k=1}^s (\kappa f_{k+1} + g_{k+1} - (s - k - \mu) f_k) a_{s-k}`.

This requires the two characteristic roots to be distinct, $`f_0 + 2\kappa \ne 0`. The actual
solutions with these asymptotic expansions are obtained, for convergent $`f` and $`g`, from the
truncations by solving a Volterra integral equation for the error, with the residual of the
truncation as the forcing term (Olver, Chapter 7, §2).

This file proves the formal part and the residual estimate. The formal part uses only the
coefficient sequences, recorded as formal power series $`F` and $`G` in the variable $`X = z^{-1}`,
and holds over any commutative ring, respectively any field of characteristic zero for the
normalized coefficients. The residual estimate needs only the finite asymptotic expansions
$`f(z) = \sum_{k \le N} f_k z^{-k} + O(z^{-N-1})` and likewise for $`g`, and only along the region
where the residual is wanted.

Solutions are written in the logarithmic coordinate $`z = \exp \zeta`. There
$`z^{\mu} = \exp(\mu \zeta)` needs no choice of branch, the truncations are entire functions of
$`\zeta`, and $`w(e^{\zeta}) = W(\zeta)` turns the equation into
$`W'' + (e^{\zeta} f(e^{\zeta}) - 1) W' + e^{2\zeta} g(e^{\zeta}) W = 0`. The residual estimates
hold along any filter $`l \le \operatorname{comap}(\operatorname{re}, \operatorname{atTop})`, that
is as $`\operatorname{Re} \zeta \to +\infty` in a region chosen by $`l`, provided the expansions of
$`f` and $`g` hold along $`l` after the substitution $`z = e^{\zeta}`. For
$`l = \operatorname{comap}(\operatorname{re}, \operatorname{atTop})` this asks for expansions as
$`z \to \infty` in all directions and gives estimates uniform in $`\operatorname{Im} \zeta`; for a
log strip $`\operatorname{Re} \zeta \to +\infty` with $`\operatorname{Im} \zeta` bounded, which is
$`z \to \infty` in a sector, expansions in that sector suffice. Expansions as $`z \to \infty` in all
directions give the hypotheses along every such $`l` by composition with
{name}`Complex.tendsto_exp_comap_re_atTop`.

## Main definitions

* {forward_lean}`TauCeti.rankOneOperator F G κ μ`: the linear operator
  $`A \mapsto X^2 (\theta - \mu) (\theta - \mu + 1) A - X (2\kappa + F) (\theta - \mu) A + (\kappa^2 + \kappa F + G) A`,
  with $`\theta = X \frac{d}{dX}`, obtained by substituting $`\exp(\kappa z) z^{\mu} A(z^{-1})` into
  the equation.
* {forward_lean}`TauCeti.rankOneCoeff F G κ μ`: the candidate coefficient sequence of DLMF 2.7.11,
  normalized by $`a_0 = 1`.
* {forward_lean}`TauCeti.rankOneFormalSolutionTrunc κ μ a N`: the truncation
  $`\exp(\kappa e^{\zeta} + \mu \zeta) \sum_{s<N} a_s e^{-s\zeta}`.

## Main results

* {forward}`TauCeti.coeff_zero_rankOneOperator`, {forward}`TauCeti.coeff_one_rankOneOperator`,
  {forward}`TauCeti.coeff_add_two_rankOneOperator`: the coefficients of the formal operator, which
  give 2.7.9, 2.7.10 and 2.7.11.
* {forward}`TauCeti.mul_rankOneCoeff`: the recursion 2.7.11, and
  {forward}`TauCeti.eq_rankOneCoeff_of_forall_mul_eq`: for $`f_0 + 2\kappa \ne 0` it determines the
  sequence from $`a_0 = 1`.
* {forward}`TauCeti.rankOneOperator_mk_rankOneCoeff`: under 2.7.9 and 2.7.10 with distinct roots,
  the series with the coefficients of 2.7.11 is a formal solution.
* {forward}`TauCeti.eq_rankOneCoeff_of_rankOneOperator_eq_zero`: for fixed $`\kappa` and $`\mu` with
  $`f_0 + 2\kappa \ne 0`, that is a simple root $`\kappa`, it is the only formal solution with
  $`a_0 = 1`.
* {forward}`TauCeti.hasDerivAt_rankOneFormalSolutionTrunc`,
  {forward}`TauCeti.hasDerivAt_deriv_rankOneFormalSolutionTrunc`: the first two derivatives of the
  truncation.
* {forward}`TauCeti.isBigO_rankOneFormalSolutionTrunc_residual_sub`: for arbitrary coefficients, the
  residual of the truncation after $`N` terms is, up to
  $`O(\exp(\kappa e^{\zeta} + (\mu + 1 - N) \zeta))`, given by the first $`N + 1` coefficients of
  the formal operator applied to the $`N`-term truncation of the series.
* {forward}`TauCeti.isBigO_rankOneFormalSolutionTrunc_residual`,
  {forward}`TauCeti.isBigO_rankOneFormalSolutionTrunc_rankOneCoeff_residual`: for a formal solution
  the residual of the truncation after $`N` terms is
  $`O(\exp(\kappa e^{\zeta} + (\mu + 1 - N) \zeta))` as $`\operatorname{Re} \zeta \to +\infty`, that
  is $`O(e^{\kappa z} z^{\mu - N - 1})` in the original variable.

## Implementation notes

The truncation is $`\exp(\kappa e^{\zeta} + \mu \zeta) p(e^{-\zeta})` for the polynomial $`p` of the
first $`N` coefficients, and $`\frac{d}{d\zeta}` acts on $`p(e^{-\zeta})` as $`-\theta`. Multiplied
by $`e^{-2\zeta}`, the residual is therefore $`\exp(\kappa e^{\zeta} + \mu \zeta)` times the formal
operator, applied to $`p` and evaluated at $`e^{-\zeta}`, up to the errors in the expansions of $`f`
and $`g`.

## References

* NIST Digital Library of Mathematical Functions, §2.7(ii), equations (2.7.7)–(2.7.11),
  {url}`https://dlmf.nist.gov/2.7.ii`.
* F. W. J. Olver, _Asymptotics and Special Functions_, Academic Press, 1974; reprinted
  A K Peters, 1997. Chapter 7, §§1–2.
-/

public section

open Bornology Filter Finset Asymptotics PowerSeries
open scoped Topology Complex

namespace TauCeti

/-! ### The formal operator -/

section Formal

variable {R : Type*} [CommRing R]

/-- The operator obtained by substituting a formal solution
$`\exp(\kappa z) z^{\mu} \sum a_s z^{-s}` into $`w'' + f(z) w' + g(z) w = 0`, where
$`f(z) = \sum f_s z^{-s}` and $`g(z) = \sum g_s z^{-s}` are the formal series {lean}`F` and
{lean}`G` in the variable $`X = z^{-1}`. With $`\theta = X \frac{d}{dX}`, it is

$`A \mapsto X^2 (\theta - \mu) (\theta - \mu + 1) A - X (2\kappa + F) (\theta - \mu) A + (\kappa^2 + \kappa F + G) A`,

which is $`z^{-\mu} \exp(-\kappa z)` times the left-hand side of the equation evaluated at
$`\exp(\kappa z) z^{\mu} A(z^{-1})`. The formal series is a formal solution when this operator
vanishes. The operator is linear in $`A`, so linear combinations of formal solutions are formal
solutions. -/
noncomputable def rankOneOperator (F G : R⟦X⟧) (κ μ : R) : R⟦X⟧ →ₗ[R] R⟦X⟧ where
  toFun A := X ^ 2 * (X * d⁄dX (X * d⁄dX A - C μ * A) - C (μ - 1) * (X * d⁄dX A - C μ * A)) -
    X * (C (2 * κ) + F) * (X * d⁄dX A - C μ * A) + (C (κ ^ 2) + C κ * F + G) * A
  map_add' A B := by
    simp only [map_add, map_sub, Derivation.leibniz, smul_eq_mul]
    ring
  map_smul' c A := by
    simp only [Derivation.map_smul, mul_smul_comm, ← smul_sub, ← smul_add, RingHom.id_apply]

theorem rankOneOperator_apply (F G : R⟦X⟧) (κ μ : R) (A : R⟦X⟧) :
    rankOneOperator F G κ μ A =
      X ^ 2 * (X * d⁄dX (X * d⁄dX A - C μ * A) - C (μ - 1) * (X * d⁄dX A - C μ * A)) -
        X * (C (2 * κ) + F) * (X * d⁄dX A - C μ * A) + (C (κ ^ 2) + C κ * F + G) * A := by
  rw [rankOneOperator, LinearMap.coe_mk, AddHom.coe_mk]

/-- If $`X^n \mid A`, the operator applied to {lean}`A` agrees with $`(\kappa^2 + \kappa F + G) A`
modulo $`X^{n+1}`: the coefficient of $`X^m` in the operator depends on $`a_m` only through
$`(\kappa^2 + \kappa f_0 + g_0) a_m`. -/
private lemma X_pow_succ_dvd_rankOneOperator_sub (F G : R⟦X⟧) (κ μ : R) {n : ℕ} {A : R⟦X⟧}
    (hA : X ^ n ∣ A) :
    X ^ (n + 1) ∣ rankOneOperator F G κ μ A - (C (κ ^ 2) + C κ * F + G) * A := by
  have h₁ := X_pow_dvd_X_mul_derivative_sub_C_mul hA μ
  have h₂ := X_pow_dvd_X_mul_derivative_sub_C_mul h₁ (μ - 1)
  rw [rankOneOperator_apply, add_sub_cancel_right]
  refine dvd_sub ?_ ?_
  · have h : (X : R⟦X⟧) ^ (n + 1) ∣ X ^ 2 * X ^ n := by
      rw [← pow_add]; exact pow_dvd_pow X (by omega)
    exact h.trans (mul_dvd_mul_left _ h₂)
  · rw [pow_succ', mul_assoc]
    exact mul_dvd_mul_left X (dvd_mul_of_dvd_right h₁ _)

/-- The constant coefficient of the operator is $`(\kappa^2 + \kappa f_0 + g_0) a_0`. Over a field,
for $`a_0 \ne 0` it vanishes exactly when {lean}`κ` is a root of the characteristic equation
$`\kappa^2 + f_0 \kappa + g_0 = 0` (DLMF 2.7.9). -/
theorem coeff_zero_rankOneOperator (F G : R⟦X⟧) (κ μ : R) (A : R⟦X⟧) :
    coeff 0 (rankOneOperator F G κ μ A) =
      (κ ^ 2 + κ * coeff 0 F + coeff 0 G) * coeff 0 A := by
  simp [rankOneOperator_apply, coeff_zero_eq_constantCoeff]

/-- The coefficient of {name}`X` in the operator. When $`\kappa^2 + \kappa f_0 + g_0 = 0` it is
$`(\mu (f_0 + 2\kappa) + \kappa f_1 + g_1) a_0`, so over a field, for $`a_0 \ne 0` and a simple root
{lean}`κ`, $`f_0 + 2\kappa \ne 0`, it vanishes exactly when {lean}`μ` is given by DLMF 2.7.10. -/
theorem coeff_one_rankOneOperator (F G : R⟦X⟧) (κ μ : R) (A : R⟦X⟧) :
    coeff 1 (rankOneOperator F G κ μ A) =
      (μ * (coeff 0 F + 2 * κ) + κ * coeff 1 F + coeff 1 G) * coeff 0 A +
        (κ ^ 2 + κ * coeff 0 F + coeff 0 G) * coeff 1 A := by
  simp [rankOneOperator_apply, pow_two, mul_assoc, coeff_succ_X_mul, coeff_one_mul,
    coeff_zero_eq_constantCoeff_apply]
  ring

/-- The coefficient of $`X^{s+2}` in the operator. The terms in $`a_{s+2}` and $`a_{s+1}` are
displayed separately; when $`\kappa^2 + \kappa f_0 + g_0 = 0` and
$`\mu (f_0 + 2\kappa) + \kappa f_1 + g_1 = 0` they combine to $`-(s + 1) (f_0 + 2\kappa) a_{s+1}`,
which gives the recursion of DLMF 2.7.11. -/
theorem coeff_add_two_rankOneOperator (F G : R⟦X⟧) (κ μ : R) (A : R⟦X⟧) (s : ℕ) :
    coeff (s + 2) (rankOneOperator F G κ μ A) =
      (κ ^ 2 + κ * coeff 0 F + coeff 0 G) * coeff (s + 2) A +
        ((κ * coeff 1 F + coeff 1 G) - (coeff 0 F + 2 * κ) * (s + 1 - μ)) * coeff (s + 1) A +
        (s + 1 - μ) * (s - μ) * coeff s A +
        ∑ j ∈ range (s + 1), (κ * coeff (s + 2 - j) F + coeff (s + 2 - j) G -
          (j - μ) * coeff (s + 1 - j) F) * coeff j A := by
  set B := X * d⁄dX A - C μ * A
  have hB (n : ℕ) : coeff n B = (n - μ) * coeff n A := coeff_X_mul_derivative_sub_C_mul μ A n
  -- the coefficients of the three summands of the operator
  have h₁ : coeff (s + 2) (X ^ 2 * (X * d⁄dX B - C (μ - 1) * B)) =
      (s + 1 - μ) * (s - μ) * coeff s A := by
    rw [coeff_X_pow_mul, coeff_X_mul_derivative_sub_C_mul, hB]
    ring
  have h₂ : coeff (s + 2) (X * (C (2 * κ) + F) * B) =
      (coeff 0 F + 2 * κ) * (s + 1 - μ) * coeff (s + 1) A +
        ∑ j ∈ range (s + 1), coeff (s + 1 - j) F * ((j - μ) * coeff j A) := by
    rw [mul_assoc, coeff_succ_X_mul, add_mul, map_add, coeff_C_mul, coeff_succ_mul_eq_add_sum]
    simp only [hB]
    push_cast
    ring
  have h₃ : coeff (s + 2) ((C (κ ^ 2) + C κ * F + G) * A) =
      (κ ^ 2 + κ * coeff 0 F + coeff 0 G) * coeff (s + 2) A +
        (κ * coeff 1 F + coeff 1 G) * coeff (s + 1) A +
        κ * ∑ j ∈ range (s + 1), coeff (s + 2 - j) F * coeff j A +
        ∑ j ∈ range (s + 1), coeff (s + 2 - j) G * coeff j A := by
    -- expose the index as a successor `(s + 1) + 1`, the form `coeff_succ_mul_eq_add_sum` matches
    rw [show s + 2 = s + 1 + 1 from rfl]
    simp only [add_mul, mul_assoc, map_add, coeff_C_mul]
    rw [coeff_succ_mul_eq_add_sum, coeff_succ_mul_eq_add_sum, sum_range_succ _ (s + 1),
      sum_range_succ _ (s + 1), Nat.add_sub_cancel_left]
    ring
  have hsum : κ * ∑ j ∈ range (s + 1), coeff (s + 2 - j) F * coeff j A +
      ∑ j ∈ range (s + 1), coeff (s + 2 - j) G * coeff j A -
      ∑ j ∈ range (s + 1), coeff (s + 1 - j) F * ((j - μ) * coeff j A) =
      ∑ j ∈ range (s + 1), (κ * coeff (s + 2 - j) F + coeff (s + 2 - j) G -
        (j - μ) * coeff (s + 1 - j) F) * coeff j A := by
    rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun j _ ↦ by ring
  rw [rankOneOperator_apply, map_add, map_sub, h₁, h₂, h₃]
  linear_combination hsum

end Formal

/-! ### The coefficients of the formal solutions -/

section Coefficients

variable {K : Type*} [Field K]

/-- The candidate coefficients $`a_s` of a formal solution $`\exp(\kappa z) z^{\mu} \sum a_s z^{-s}`
of $`w'' + f(z) w' + g(z) w = 0`, where $`f(z) = \sum f_s z^{-s}` and $`g(z) = \sum g_s z^{-s}` are
the formal series {lean}`F` and {lean}`G`, normalized by $`a_0 = 1` and defined by solving the
recursion of DLMF 2.7.11,

$`(f_0 + 2\kappa) s a_s = (s - \mu) (s - 1 - \mu) a_{s-1} + \sum_{k=1}^s (\kappa f_{k+1} + g_{k+1} - (s - k - \mu) f_k) a_{s-k}`,

for $`a_s`. The sequence is defined for all parameters. When {lean}`K` has characteristic zero and
$`f_0 + 2\kappa \ne 0` it satisfies this recursion ({forward}`TauCeti.mul_rankOneCoeff`); for a root
{lean}`κ` of the characteristic equation $`\kappa^2 + f_0 \kappa + g_0 = 0` this says that {lean}`κ`
differs from the other root $`-f_0 - \kappa`. In characteristic zero it gives a formal solution when
moreover {lean}`κ` is a root of the characteristic equation and {lean}`μ` is given by DLMF 2.7.10
({forward}`TauCeti.rankOneOperator_mk_rankOneCoeff`). -/
noncomputable def rankOneCoeff (F G : K⟦X⟧) (κ μ : K) : ℕ → K
  | 0 => 1
  | s + 1 => ((coeff 0 F + 2 * κ) * (s + 1))⁻¹ *
      ((s + 1 - μ) * (s - μ) * rankOneCoeff F G κ μ s +
        ∑ j : Fin (s + 1), (κ * coeff (s + 2 - j) F + coeff (s + 2 - j) G -
          (j - μ) * coeff (s + 1 - j) F) * rankOneCoeff F G κ μ j)

@[simp]
theorem rankOneCoeff_zero (F G : K⟦X⟧) (κ μ : K) : rankOneCoeff F G κ μ 0 = 1 := by
  rw [rankOneCoeff]

theorem rankOneCoeff_succ (F G : K⟦X⟧) (κ μ : K) (s : ℕ) :
    rankOneCoeff F G κ μ (s + 1) = ((coeff 0 F + 2 * κ) * (s + 1))⁻¹ *
      ((s + 1 - μ) * (s - μ) * rankOneCoeff F G κ μ s +
        ∑ j ∈ range (s + 1), (κ * coeff (s + 2 - j) F + coeff (s + 2 - j) G -
          (j - μ) * coeff (s + 1 - j) F) * rankOneCoeff F G κ μ j) := by
  rw [rankOneCoeff, Fin.sum_univ_eq_sum_range (fun j ↦ (κ * coeff (s + 2 - j) F +
    coeff (s + 2 - j) G - (j - μ) * coeff (s + 1 - j) F) * rankOneCoeff F G κ μ j)]

/-- The sum of the recursion of DLMF 2.7.11, indexed by the earlier coefficient. -/
private lemma sum_Icc_eq_sum_range (F G : K⟦X⟧) (κ μ : K) (a : ℕ → K) (s : ℕ) :
    ∑ k ∈ Icc 1 (s + 1), (κ * coeff (k + 1) F + coeff (k + 1) G -
        (s + 1 - k - μ) * coeff k F) * a (s + 1 - k) =
      ∑ j ∈ range (s + 1), (κ * coeff (s + 2 - j) F + coeff (s + 2 - j) G -
        (j - μ) * coeff (s + 1 - j) F) * a j := by
  rw [← Finset.Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range, ← sum_range_reflect]
  refine sum_congr (by simp) fun k hk ↦ ?_
  have hk := mem_range.1 hk
  have e₁ : 1 + (s + 1 + 1 - 1 - 1 - k) = s + 1 - k := by omega
  have e₂ : s + 2 - k = s + 1 - k + 1 := by omega
  have e₃ : s + 1 - (s + 1 - k) = k := by omega
  rw [e₁, e₂, e₃, Nat.cast_sub (by omega : k ≤ s + 1)]
  push_cast
  ring

variable [CharZero K]

/-- The recursion of {name}`TauCeti.rankOneCoeff` with the sum indexed by the earlier coefficient.
-/
private lemma mul_rankOneCoeff_succ {F G : K⟦X⟧} {κ : K} (hne : coeff 0 F + 2 * κ ≠ 0) (μ : K)
    (s : ℕ) : (coeff 0 F + 2 * κ) * (s + 1) * rankOneCoeff F G κ μ (s + 1) =
      (s + 1 - μ) * (s - μ) * rankOneCoeff F G κ μ s +
        ∑ j ∈ range (s + 1), (κ * coeff (s + 2 - j) F + coeff (s + 2 - j) G -
          (j - μ) * coeff (s + 1 - j) F) * rankOneCoeff F G κ μ j := by
  rw [rankOneCoeff_succ, ← mul_assoc,
    mul_inv_cancel₀ (mul_ne_zero hne (Nat.cast_add_one_ne_zero s)), one_mul]

/-- When $`f_0 + 2\kappa \ne 0`, the coefficients {name}`TauCeti.rankOneCoeff` satisfy the recursion
DLMF 2.7.11,
$`(f_0 + 2\kappa) s a_s = (s - \mu) (s - 1 - \mu) a_{s-1} + \sum_{k=1}^s (\kappa f_{k+1} + g_{k+1} - (s - k - \mu) f_k) a_{s-k}`,
here at $`s + 1` for $`s \ge 0`. -/
theorem mul_rankOneCoeff {F G : K⟦X⟧} {κ : K} (hne : coeff 0 F + 2 * κ ≠ 0) (μ : K) (s : ℕ) :
    (coeff 0 F + 2 * κ) * (s + 1) * rankOneCoeff F G κ μ (s + 1) =
      (s + 1 - μ) * (s - μ) * rankOneCoeff F G κ μ s +
        ∑ k ∈ Icc 1 (s + 1), (κ * coeff (k + 1) F + coeff (k + 1) G -
          (s + 1 - k - μ) * coeff k F) * rankOneCoeff F G κ μ (s + 1 - k) := by
  rw [mul_rankOneCoeff_succ hne, sum_Icc_eq_sum_range]

/-- When $`f_0 + 2\kappa \ne 0`, the recursion of DLMF 2.7.11 and $`a_0 = 1` determine the sequence:
any solution {lean}`a` is {name}`TauCeti.rankOneCoeff`. -/
theorem eq_rankOneCoeff_of_forall_mul_eq {F G : K⟦X⟧} {κ μ : K} {a : ℕ → K} (ha₀ : a 0 = 1)
    (hne : coeff 0 F + 2 * κ ≠ 0)
    (ha : ∀ s : ℕ, (coeff 0 F + 2 * κ) * (s + 1) * a (s + 1) =
      (s + 1 - μ) * (s - μ) * a s + ∑ k ∈ Icc 1 (s + 1), (κ * coeff (k + 1) F + coeff (k + 1) G -
        (s + 1 - k - μ) * coeff k F) * a (s + 1 - k)) :
    a = rankOneCoeff F G κ μ := by
  funext s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    rcases s with _ | s
    · rw [ha₀, rankOneCoeff_zero]
    have h := ha s
    rw [sum_Icc_eq_sum_range,
      sum_congr rfl fun j hj ↦ by rw [ih j (by have := mem_range.1 hj; omega)], ih s (by omega),
      ← mul_rankOneCoeff_succ hne] at h
    exact mul_left_cancel₀ (mul_ne_zero hne (Nat.cast_add_one_ne_zero s)) h

/-- *Formal solutions at an irregular singularity of rank one* (DLMF 2.7.8–2.7.11). If {lean}`κ` is
a root of the characteristic equation $`\kappa^2 + f_0 \kappa + g_0 = 0` (2.7.9) different from the
other root, that is $`f_0 + 2\kappa \ne 0`, and $`\mu (f_0 + 2\kappa) = -(\kappa f_1 + g_1)`
(2.7.10), then the series $`\exp(\kappa z) z^{\mu} \sum a_s z^{-s}` with the coefficients
{name}`TauCeti.rankOneCoeff` of 2.7.11 is a formal solution of $`w'' + f(z) w' + g(z) w = 0`. -/
theorem rankOneOperator_mk_rankOneCoeff {F G : K⟦X⟧} {κ μ : K}
    (hκ : κ ^ 2 + κ * coeff 0 F + coeff 0 G = 0) (hne : coeff 0 F + 2 * κ ≠ 0)
    (hμ : μ * (coeff 0 F + 2 * κ) + κ * coeff 1 F + coeff 1 G = 0) :
    rankOneOperator F G κ μ (mk (rankOneCoeff F G κ μ)) = 0 := by
  ext n
  rw [map_zero]
  rcases n with _ | _ | s
  · rw [coeff_zero_rankOneOperator, hκ, zero_mul]
  · rw [coeff_one_rankOneOperator, hκ, hμ, zero_mul, zero_mul, add_zero]
  · rw [coeff_add_two_rankOneOperator, hκ, zero_mul, zero_add]
    simp only [coeff_mk]
    linear_combination rankOneCoeff F G κ μ (s + 1) * hμ - mul_rankOneCoeff_succ (G := G) hne μ s

/-- The normalized formal solution is unique: for fixed {lean}`κ` and {lean}`μ` with
$`f_0 + 2\kappa \ne 0`, if $`\exp(\kappa z) z^{\mu} \sum b_s z^{-s}` is a formal solution with
$`b_0 = 1`, then $`b_s` are the coefficients {name}`TauCeti.rankOneCoeff` of DLMF 2.7.11. The
conditions 2.7.9 and 2.7.10 on {lean}`κ` and {lean}`μ` are then the constant and linear coefficients
of the equation {lean}`rankOneOperator F G κ μ (mk b) = 0`. -/
theorem eq_rankOneCoeff_of_rankOneOperator_eq_zero {F G : K⟦X⟧} {κ μ : K} {b : ℕ → K}
    (hb : rankOneOperator F G κ μ (mk b) = 0) (hb₀ : b 0 = 1) (hne : coeff 0 F + 2 * κ ≠ 0) :
    b = rankOneCoeff F G κ μ := by
  have h₀ := coeff_zero_rankOneOperator F G κ μ (mk b)
  have h₁ := coeff_one_rankOneOperator F G κ μ (mk b)
  rw [hb, map_zero, coeff_mk, hb₀, mul_one] at h₀
  rw [hb, map_zero, coeff_mk, coeff_mk, hb₀, mul_one, ← h₀, zero_mul, add_zero] at h₁
  refine eq_rankOneCoeff_of_forall_mul_eq hb₀ hne fun s ↦ ?_
  have h := coeff_add_two_rankOneOperator F G κ μ (mk b) s
  rw [hb, map_zero, ← h₀, zero_mul, zero_add] at h
  simp only [coeff_mk] at h
  rw [sum_Icc_eq_sum_range]
  linear_combination h - b (s + 1) * h₁

end Coefficients

/-! ### Truncated formal solutions in logarithmic coordinates -/

/-- The truncation after {lean}`N` terms of the formal solution
$`\exp(\kappa z) z^{\mu} \sum a_s z^{-s}` of $`w'' + f(z) w' + g(z) w = 0` at an irregular
singularity of rank one at infinity, written in the logarithmic coordinate $`z = \exp \zeta`:
$`\exp(\kappa e^{\zeta} + \mu \zeta) \sum_{s<N} a_s e^{-s\zeta}`. In this coordinate the power
$`z^{\mu} = \exp(\mu \zeta)` needs no choice of branch, and the function is entire. The coefficients
{lean}`a` are arbitrary. Taking {forward_lean}`a = TauCeti.rankOneCoeff F G κ μ` gives the
coefficients of a formal solution under the hypotheses of
{name}`TauCeti.rankOneOperator_mk_rankOneCoeff`: {lean}`κ` is a simple root of the characteristic
equation $`\kappa^2 + f_0 \kappa + g_0 = 0` (that is, $`f_0 + 2\kappa \ne 0`) and
{lean}`μ` is given by DLMF 2.7.10. -/
noncomputable def rankOneFormalSolutionTrunc (κ μ : ℂ) (a : ℕ → ℂ) (N : ℕ) (ζ : ℂ) : ℂ :=
  cexp (κ * cexp ζ + μ * ζ) * ∑ s ∈ range N, a s * cexp (-(s * ζ))

theorem rankOneFormalSolutionTrunc_def (κ μ : ℂ) (a : ℕ → ℂ) (N : ℕ) (ζ : ℂ) :
    rankOneFormalSolutionTrunc κ μ a N ζ =
      cexp (κ * cexp ζ + μ * ζ) * ∑ s ∈ range N, a s * cexp (-(s * ζ)) := by
  rw [rankOneFormalSolutionTrunc]

@[simp]
theorem rankOneFormalSolutionTrunc_zero (κ μ : ℂ) (a : ℕ → ℂ) :
    rankOneFormalSolutionTrunc κ μ a 0 = 0 := by
  ext ζ
  simp [rankOneFormalSolutionTrunc]

/-- The truncation after $`N + 1` terms adds the term
$`a_N \exp(\kappa e^{\zeta} + (\mu - N) \zeta)`. -/
theorem rankOneFormalSolutionTrunc_succ (κ μ : ℂ) (a : ℕ → ℂ) (N : ℕ) (ζ : ℂ) :
    rankOneFormalSolutionTrunc κ μ a (N + 1) ζ =
      rankOneFormalSolutionTrunc κ μ a N ζ + a N * cexp (κ * cexp ζ + (μ - N) * ζ) := by
  rw [rankOneFormalSolutionTrunc, rankOneFormalSolutionTrunc, sum_range_succ, mul_add,
    mul_left_comm, ← Complex.exp_add]
  ring_nf

section Analytic

/-- The function $`\exp(\kappa e^{\zeta} + \mu \zeta) p(e^{-\zeta})` for a polynomial {lean}`p`. -/
private noncomputable def expEval (κ μ : ℂ) (p : Polynomial ℂ) (ζ : ℂ) : ℂ :=
  cexp (κ * cexp ζ + μ * ζ) * p.eval (cexp (-ζ))

private lemma rankOneFormalSolutionTrunc_eq_expEval (κ μ : ℂ) (a : ℕ → ℂ) (N : ℕ) :
    rankOneFormalSolutionTrunc κ μ a N = expEval κ μ (trunc N (mk a)) := by
  ext ζ
  rw [rankOneFormalSolutionTrunc, expEval, eval_trunc]
  congr 1
  refine sum_congr rfl fun s _ ↦ ?_
  rw [coeff_mk, ← Complex.exp_natCast_mul, mul_neg]

/-- Raising {lean}`μ` by one multiplies $`\exp(\kappa e^{\zeta} + \mu \zeta)` by $`e^{\zeta}`. -/
private lemma cexp_add_one_mul (κ μ ζ : ℂ) :
    cexp (κ * cexp ζ + (μ + 1) * ζ) = cexp (κ * cexp ζ + μ * ζ) * cexp ζ := by
  rw [← Complex.exp_add]
  ring_nf

/-- The first derivative of $`\exp(\kappa e^{\zeta} + \mu \zeta) p(e^{-\zeta})`: $`\frac{d}{d\zeta}`
acts on $`p(e^{-\zeta})` as $`-\theta`, with $`\theta = X \frac{d}{dX}`. -/
private lemma hasDerivAt_expEval (κ μ : ℂ) (p : Polynomial ℂ) (ζ : ℂ) :
    HasDerivAt (expEval κ μ p) (cexp (κ * cexp ζ + μ * ζ) *
      ((κ * cexp ζ + μ) * p.eval (cexp (-ζ)) -
        (Polynomial.X * Polynomial.derivative p).eval (cexp (-ζ)))) ζ := by
  have hE := (((Complex.hasDerivAt_exp ζ).const_mul κ).add ((hasDerivAt_id ζ).const_mul μ)).cexp
  have hp := (p.hasDerivAt (cexp (-ζ))).comp ζ (hasDerivAt_neg ζ).cexp
  refine (hE.mul hp).congr_deriv ?_
  simp only [Pi.add_apply, id, Function.comp_apply, Polynomial.eval_mul, Polynomial.eval_X]
  ring

/-- The derivative of $`\exp(\kappa e^{\zeta} + \mu \zeta) p(e^{-\zeta})` is a combination of
functions of the same form. -/
private lemma deriv_expEval (κ μ : ℂ) (p : Polynomial ℂ) :
    deriv (expEval κ μ p) = fun ζ ↦ κ * expEval κ (μ + 1) p ζ + μ * expEval κ μ p ζ -
      expEval κ μ (Polynomial.X * Polynomial.derivative p) ζ := by
  funext ζ
  rw [(hasDerivAt_expEval κ μ p ζ).deriv, expEval, expEval, expEval, cexp_add_one_mul]
  ring

/-- The second derivative of $`\exp(\kappa e^{\zeta} + \mu \zeta) p(e^{-\zeta})`. -/
private lemma hasDerivAt_deriv_expEval (κ μ : ℂ) (p : Polynomial ℂ) (ζ : ℂ) :
    HasDerivAt (deriv (expEval κ μ p)) (cexp (κ * cexp ζ + μ * ζ) *
      (((κ * cexp ζ + μ) ^ 2 + κ * cexp ζ) * p.eval (cexp (-ζ)) -
        2 * (κ * cexp ζ + μ) * (Polynomial.X * Polynomial.derivative p).eval (cexp (-ζ)) +
        (Polynomial.X * Polynomial.derivative (Polynomial.X * Polynomial.derivative p)).eval
          (cexp (-ζ)))) ζ := by
  rw [deriv_expEval]
  refine ((((hasDerivAt_expEval κ (μ + 1) p ζ).const_mul κ).add
    ((hasDerivAt_expEval κ μ p ζ).const_mul μ)).sub
      (hasDerivAt_expEval κ μ _ ζ)).congr_deriv ?_
  rw [cexp_add_one_mul]
  ring

/-- The derivative of the truncated formal solution: $`\frac{d}{d\zeta}` multiplies the term
$`a_s \exp(\kappa e^{\zeta} + (\mu - s) \zeta)` by $`\kappa e^{\zeta} + \mu - s`. -/
theorem hasDerivAt_rankOneFormalSolutionTrunc (κ μ : ℂ) (a : ℕ → ℂ) (N : ℕ) (ζ : ℂ) :
    HasDerivAt (rankOneFormalSolutionTrunc κ μ a N) (cexp (κ * cexp ζ + μ * ζ) *
      ∑ s ∈ range N, (κ * cexp ζ + μ - s) * a s * cexp (-(s * ζ))) ζ := by
  rw [rankOneFormalSolutionTrunc_eq_expEval]
  refine (hasDerivAt_expEval κ μ _ ζ).congr_deriv ?_
  simp only [X_mul_derivative_trunc, eval_trunc, coeff_X_mul_derivative, coeff_mk]
  rw [mul_sum, ← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun s _ ↦ ?_
  rw [← Complex.exp_natCast_mul, mul_neg]
  ring

/-- The second derivative of the truncated formal solution: it multiplies the term
$`a_s \exp(\kappa e^{\zeta} + (\mu - s) \zeta)` by
$`(\kappa e^{\zeta} + \mu - s)^2 + \kappa e^{\zeta}`. -/
theorem hasDerivAt_deriv_rankOneFormalSolutionTrunc (κ μ : ℂ) (a : ℕ → ℂ) (N : ℕ) (ζ : ℂ) :
    HasDerivAt (deriv (rankOneFormalSolutionTrunc κ μ a N)) (cexp (κ * cexp ζ + μ * ζ) *
      ∑ s ∈ range N, ((κ * cexp ζ + μ - s) ^ 2 + κ * cexp ζ) * a s * cexp (-(s * ζ))) ζ := by
  rw [rankOneFormalSolutionTrunc_eq_expEval]
  refine (hasDerivAt_deriv_expEval κ μ _ ζ).congr_deriv ?_
  simp only [X_mul_derivative_trunc, eval_trunc, coeff_X_mul_derivative, coeff_mk]
  rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun s _ ↦ ?_
  rw [← Complex.exp_natCast_mul, mul_neg]
  ring

/-- The truncated formal solution is entire. -/
theorem differentiable_rankOneFormalSolutionTrunc (κ μ : ℂ) (a : ℕ → ℂ) (N : ℕ) :
    Differentiable ℂ (rankOneFormalSolutionTrunc κ μ a N) :=
  fun ζ ↦ (hasDerivAt_rankOneFormalSolutionTrunc κ μ a N ζ).differentiableAt

/-- The operator {name}`TauCeti.rankOneOperator` on polynomials {lean}`F`, {lean}`G`, {lean}`p`. -/
private noncomputable def residualPoly (κ μ : ℂ) (F G p : Polynomial ℂ) : Polynomial ℂ :=
  Polynomial.X ^ 2 *
      (Polynomial.X * Polynomial.derivative (Polynomial.X * Polynomial.derivative p) -
        Polynomial.C μ * (Polynomial.X * Polynomial.derivative p) -
        Polynomial.C (μ - 1) * (Polynomial.X * Polynomial.derivative p - Polynomial.C μ * p)) -
    Polynomial.X * (Polynomial.C (2 * κ) + F) *
      (Polynomial.X * Polynomial.derivative p - Polynomial.C μ * p) +
    (Polynomial.C (κ ^ 2) + Polynomial.C κ * F + G) * p

private lemma coe_residualPoly (κ μ : ℂ) (F G p : Polynomial ℂ) :
    ((residualPoly κ μ F G p : Polynomial ℂ) : ℂ⟦X⟧) =
      rankOneOperator (F : ℂ⟦X⟧) (G : ℂ⟦X⟧) κ μ (p : ℂ⟦X⟧) := by
  simp only [residualPoly, rankOneOperator_apply, Polynomial.coe_add, Polynomial.coe_sub,
    Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X, Polynomial.coe_C, ← derivative_coe,
    map_sub, ← smul_eq_C_mul, Derivation.map_smul]
  simp only [smul_eq_C_mul]
  ring

/-- The residual of $`\exp(\kappa e^{\zeta} + \mu \zeta) p(e^{-\zeta})` in
$`W'' + (e^{\zeta} f(e^{\zeta}) - 1) W' + e^{2\zeta} g(e^{\zeta}) W = 0` is
$`\exp(\kappa e^{\zeta} + (\mu + 2) \zeta)` times the polynomial operator, with {lean}`f`, {lean}`g`
replaced by polynomials {lean}`Fp`, {lean}`Gp`, evaluated at $`e^{-\zeta}`, plus the errors from
replacing {lean}`f` and {lean}`g`. -/
private lemma residual_expEval_eq (f g : ℂ → ℂ) (κ μ : ℂ) (p Fp Gp : Polynomial ℂ) (ζ : ℂ) :
    deriv (deriv (expEval κ μ p)) ζ + (cexp ζ * f (cexp ζ) - 1) * deriv (expEval κ μ p) ζ +
        cexp (2 * ζ) * g (cexp ζ) * expEval κ μ p ζ =
      cexp (κ * cexp ζ + (μ + 2) * ζ) * ((residualPoly κ μ Fp Gp p).eval (cexp (-ζ)) -
        (Polynomial.X.eval (cexp (-ζ)) * (f (cexp ζ) - Fp.eval (cexp (-ζ)))) *
          (Polynomial.X * Polynomial.derivative p - Polynomial.C μ * p).eval (cexp (-ζ)) +
        (κ * (f (cexp ζ) - Fp.eval (cexp (-ζ))) + (g (cexp ζ) - Gp.eval (cexp (-ζ)))) *
          p.eval (cexp (-ζ))) := by
  have hE : cexp (κ * cexp ζ + (μ + 2) * ζ) = cexp (κ * cexp ζ + μ * ζ) * cexp ζ ^ 2 := by
    rw [← Complex.exp_natCast_mul, ← Complex.exp_add]; push_cast; ring_nf
  have h2 : cexp (2 * ζ) = cexp ζ ^ 2 := by rw [← Complex.exp_natCast_mul]; norm_num
  rw [(hasDerivAt_deriv_expEval κ μ p ζ).deriv, (hasDerivAt_expEval κ μ p ζ).deriv, expEval, hE,
    h2]
  simp only [residualPoly, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
  generalize p.eval (cexp (-ζ)) = P
  generalize (Polynomial.derivative p).eval (cexp (-ζ)) = DP
  generalize (Polynomial.derivative (Polynomial.X * Polynomial.derivative p)).eval (cexp (-ζ)) = DDP
  rw [Complex.exp_neg]
  field_simp
  ring

/-- Replacing {lean}`F` and {lean}`G` by series congruent to them modulo $`X^n` changes the operator
only modulo $`X^n`. -/
private lemma X_pow_dvd_rankOneOperator_sub_rankOneOperator {n : ℕ} {F G F' G' : ℂ⟦X⟧}
    (hF : X ^ n ∣ F - F') (hG : X ^ n ∣ G - G') (κ μ : ℂ) (A : ℂ⟦X⟧) :
    X ^ n ∣ rankOneOperator F G κ μ A - rankOneOperator F' G' κ μ A := by
  have h : rankOneOperator F G κ μ A - rankOneOperator F' G' κ μ A =
      (F - F') * (-(X * (X * d⁄dX A - C μ * A)) + C κ * A) + (G - G') * A := by
    simp only [rankOneOperator_apply]; ring
  rw [h]
  exact dvd_add (dvd_mul_of_dvd_left hF _) (dvd_mul_of_dvd_left hG _)

/-- The polynomial operator with {lean}`F`, {lean}`G` truncated below degree $`N + 1` agrees with
the operator applied to {lean}`p` below degree $`N + 1`. -/
private lemma X_pow_dvd_residualPoly_sub_trunc (F G : ℂ⟦X⟧) (κ μ : ℂ) (p : Polynomial ℂ)
    (N : ℕ) : Polynomial.X ^ (N + 1) ∣ residualPoly κ μ (trunc (N + 1) F) (trunc (N + 1) G) p -
      trunc (N + 1) (rankOneOperator F G κ μ p) := by
  refine Polynomial.X_pow_dvd_iff.2 fun d hd ↦ ?_
  have h := X_pow_dvd_iff.1 (X_pow_dvd_rankOneOperator_sub_rankOneOperator
    (X_pow_dvd_sub_trunc (N + 1) F) (X_pow_dvd_sub_trunc (N + 1) G) κ μ p) d hd
  rw [map_sub, ← coe_residualPoly, Polynomial.coeff_coe, sub_eq_zero] at h
  rw [Polynomial.coeff_sub, coeff_trunc, ite_eq_left_of_eq_true _ _ (eq_true hd), h, sub_self]

/-- *The residual of a truncated formal solution.* Let {lean}`l ≤ comap Complex.re atTop`, so that
$`\operatorname{Re} \zeta \to +\infty` along {lean}`l`, and let
$`f(e^{\zeta}) = \sum_{k \le N} f_k e^{-k\zeta} + O(e^{-(N+1)\zeta})` and likewise for {lean}`g`
along {lean}`l`, with $`f_k`, $`g_k` the coefficients of {lean}`F` and {lean}`G`. For
{lean}`l = comap Complex.re atTop` this is the expansion
$`f(z) = \sum_{k \le N} f_k z^{-k} + O(z^{-N-1})` as $`z \to \infty` in all directions; for a log
strip it is the expansion in a sector. In the logarithmic coordinate $`z = e^{\zeta}` the equation
$`w'' + f(z) w' + g(z) w = 0` reads
$`W'' + (e^{\zeta} f(e^{\zeta}) - 1) W' + e^{2\zeta} g(e^{\zeta}) W = 0`. For arbitrary coefficients
$`a_s`, the residual of the truncation
$`\exp(\kappa e^{\zeta} + \mu \zeta) \sum_{s<N} a_s e^{-s\zeta}` in this equation is
$`\exp(\kappa e^{\zeta} + (\mu + 2) \zeta) \sum_{m \le N} c_m e^{-m\zeta}` up to an error
$`O(\exp(\kappa e^{\zeta} + (\mu + 1 - N) \zeta))` along {lean}`l`, where $`c_m` are the first
$`N + 1` coefficients of the formal operator {name}`TauCeti.rankOneOperator` applied to the
{lean}`N`-term truncation of $`\sum a_s X^s`. -/
theorem isBigO_rankOneFormalSolutionTrunc_residual_sub {f g : ℂ → ℂ} {F G : ℂ⟦X⟧} (κ μ : ℂ)
    (a : ℕ → ℂ) {N : ℕ} {l : Filter ℂ} (hl : l ≤ comap Complex.re atTop)
    (hf : (fun ζ ↦ f (cexp ζ) - ∑ k ∈ range (N + 1), coeff k F * (cexp ζ)⁻¹ ^ k) =O[l]
      fun ζ ↦ (cexp ζ)⁻¹ ^ (N + 1))
    (hg : (fun ζ ↦ g (cexp ζ) - ∑ k ∈ range (N + 1), coeff k G * (cexp ζ)⁻¹ ^ k) =O[l]
      fun ζ ↦ (cexp ζ)⁻¹ ^ (N + 1)) :
    (fun ζ ↦ deriv (deriv (rankOneFormalSolutionTrunc κ μ a N)) ζ +
        (cexp ζ * f (cexp ζ) - 1) * deriv (rankOneFormalSolutionTrunc κ μ a N) ζ +
        cexp (2 * ζ) * g (cexp ζ) * rankOneFormalSolutionTrunc κ μ a N ζ -
        cexp (κ * cexp ζ + (μ + 2) * ζ) * ∑ m ∈ range (N + 1),
          coeff m (rankOneOperator F G κ μ (trunc N (mk a))) * cexp (-(m * ζ)))
      =O[l] fun ζ ↦ cexp (κ * cexp ζ + (μ + 1 - N) * ζ) := by
  set p := trunc N (mk a)
  have hw := Complex.tendsto_exp_neg_comap_re_atTop.mono_left hl
  have hO (q : Polynomial ℂ) : (fun ζ ↦ q.eval (cexp (-ζ))) =O[l] fun _ ↦ (1 : ℂ) :=
    ((q.continuous.tendsto 0).comp hw).isBigO_one ℂ
  have hR (ζ : ℂ) : (trunc (N + 1) (rankOneOperator F G κ μ (p : ℂ⟦X⟧))).eval (cexp (-ζ)) =
      ∑ m ∈ range (N + 1), coeff m (rankOneOperator F G κ μ p) * cexp (-(m * ζ)) := by
    rw [eval_trunc]
    exact sum_congr rfl fun m _ ↦ by rw [← Complex.exp_natCast_mul, mul_neg]
  -- each term of the remainder is `O(e^{-(N + 1) ζ})`
  have hTR : (fun ζ ↦ (residualPoly κ μ (trunc (N + 1) F) (trunc (N + 1) G) p -
      trunc (N + 1) (rankOneOperator F G κ μ p)).eval (cexp (-ζ))) =O[l]
        fun ζ ↦ cexp (-ζ) ^ (N + 1) :=
    Polynomial.isBigO_eval_of_X_pow_dvd hw (X_pow_dvd_residualPoly_sub_trunc F G κ μ p N)
  have hf' : (fun ζ ↦ f (cexp ζ) - (trunc (N + 1) F).eval (cexp (-ζ))) =O[l]
      fun ζ ↦ cexp (-ζ) ^ (N + 1) := by simpa only [eval_trunc, Complex.exp_neg] using hf
  have hg' : (fun ζ ↦ g (cexp ζ) - (trunc (N + 1) G).eval (cexp (-ζ))) =O[l]
      fun ζ ↦ cexp (-ζ) ^ (N + 1) := by simpa only [eval_trunc, Complex.exp_neg] using hg
  have hbound := (hTR.sub
    ((((hO Polynomial.X).mul hf').mul
      (hO (Polynomial.X * Polynomial.derivative p - Polynomial.C μ * p))).congr_right
        fun ζ ↦ by ring)).add
    (((hf'.const_mul_left κ).add hg').mul (hO p) |>.congr_right fun ζ ↦ by ring)
  rw [rankOneFormalSolutionTrunc_eq_expEval]
  refine (((isBigO_refl (fun ζ ↦ cexp (κ * cexp ζ + (μ + 2) * ζ)) _).mul hbound).congr
    (fun ζ ↦ ?_) fun ζ ↦ ?_)
  · rw [residual_expEval_eq f g κ μ p (trunc (N + 1) F) (trunc (N + 1) G), ← hR,
      Polynomial.eval_sub]
    ring
  rw [← Complex.exp_natCast_mul, ← Complex.exp_add]
  push_cast
  ring_nf

/-- If $`\kappa^2 + \kappa f_0 + g_0 \ne 0`, the first $`N + 1` coefficients of the operator can
only vanish when $`a_0 = \cdots = a_N = 0`. -/
private lemma X_pow_dvd_of_coeff_rankOneOperator_eq_zero {F G : ℂ⟦X⟧} {κ μ : ℂ} {A : ℂ⟦X⟧}
    {N : ℕ} (hψ : κ ^ 2 + κ * coeff 0 F + coeff 0 G ≠ 0)
    (hres : ∀ m ≤ N, coeff m (rankOneOperator F G κ μ A) = 0) : X ^ (N + 1) ∣ A := by
  suffices h : ∀ m ≤ N + 1, X ^ m ∣ A from h _ le_rfl
  intro m hm
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨R, hR⟩ := ih (by omega)
    have h := X_pow_dvd_iff.1 (X_pow_succ_dvd_rankOneOperator_sub F G κ μ ⟨R, hR⟩) m (by omega)
    have hX : ∀ Q : ℂ⟦X⟧, coeff m (X ^ m * Q) = constantCoeff Q := fun Q ↦ by
      simpa using coeff_X_pow_mul Q m 0
    rw [map_sub, hres m (by omega), zero_sub, neg_eq_zero, hR, mul_left_comm, hX,
      map_mul] at h
    have hR₀ : constantCoeff R = 0 := by
      refine (mul_eq_zero.1 h).resolve_left fun h' ↦ hψ ?_
      simpa [coeff_zero_eq_constantCoeff_apply] using h'
    rw [hR, pow_succ]
    exact mul_dvd_mul_left _ (X_dvd_iff.2 hR₀)

/-- If the first $`N + 1` coefficients of the operator applied to {lean}`A` vanish, so do those of
the operator applied to the truncation of {lean}`A` below degree {lean}`N`. -/
private lemma coeff_rankOneOperator_trunc_eq_zero {F G : ℂ⟦X⟧} {κ μ : ℂ} {A : ℂ⟦X⟧} {N : ℕ}
    (hres : ∀ m ≤ N, coeff m (rankOneOperator F G κ μ A) = 0) {m : ℕ} (hm : m ≤ N) :
    coeff m (rankOneOperator F G κ μ (trunc N A)) = 0 := by
  by_cases hψ : κ ^ 2 + κ * coeff 0 F + coeff 0 G = 0
  · -- the operator is linear, and `A - trunc N A` is divisible by `X ^ N`
    have hdiv := X_pow_dvd_sub_trunc N A
    have hΨ : X ∣ C (κ ^ 2) + C κ * F + G :=
      X_dvd_iff.2 (by simpa [coeff_zero_eq_constantCoeff_apply] using hψ)
    have hsub := dvd_add (X_pow_succ_dvd_rankOneOperator_sub F G κ μ hdiv)
      (pow_succ' (X : ℂ⟦X⟧) N ▸ mul_dvd_mul hΨ hdiv)
    rw [sub_add_cancel, map_sub] at hsub
    have h := X_pow_dvd_iff.1 hsub m (by omega)
    rwa [map_sub, hres m hm, zero_sub, neg_eq_zero] at h
  · -- otherwise the truncation vanishes
    have hA := X_pow_dvd_of_coeff_rankOneOperator_eq_zero hψ hres
    have h : trunc N A = 0 := trunc_eq_zero_iff_le_order.2 <| nat_le_order_iff.2 fun d hd ↦
      X_pow_dvd_iff.1 hA d (by omega)
    rw [h, Polynomial.coe_zero, map_zero, map_zero]

/-- *The residual of a truncated formal solution*, sharp form. Let
{lean}`l ≤ comap Complex.re atTop` and let
$`f(e^{\zeta}) = \sum_{k \le N} f_k e^{-k\zeta} + O(e^{-(N+1)\zeta})` and likewise for {lean}`g`
along {lean}`l`, as in {name}`TauCeti.isBigO_rankOneFormalSolutionTrunc_residual_sub`. If the
coefficients $`a_s` make the first $`N + 1` coefficients of the formal operator vanish, as those of
a formal solution do, then the truncation
$`\exp(\kappa e^{\zeta} + \mu \zeta) \sum_{s<N} a_s e^{-s\zeta}` solves
$`W'' + (e^{\zeta} f(e^{\zeta}) - 1) W' + e^{2\zeta} g(e^{\zeta}) W = 0` up to
$`O(\exp(\kappa e^{\zeta} + (\mu + 1 - N) \zeta))` along {lean}`l`. In the variable $`z = e^{\zeta}`
this is a residual $`O(e^{\kappa z} z^{\mu - N - 1})` of the original equation. -/
theorem isBigO_rankOneFormalSolutionTrunc_residual {f g : ℂ → ℂ} {F G : ℂ⟦X⟧} {κ μ : ℂ}
    {a : ℕ → ℂ} {N : ℕ} {l : Filter ℂ} (hl : l ≤ comap Complex.re atTop)
    (hres : ∀ m ≤ N, coeff m (rankOneOperator F G κ μ (mk a)) = 0)
    (hf : (fun ζ ↦ f (cexp ζ) - ∑ k ∈ range (N + 1), coeff k F * (cexp ζ)⁻¹ ^ k) =O[l]
      fun ζ ↦ (cexp ζ)⁻¹ ^ (N + 1))
    (hg : (fun ζ ↦ g (cexp ζ) - ∑ k ∈ range (N + 1), coeff k G * (cexp ζ)⁻¹ ^ k) =O[l]
      fun ζ ↦ (cexp ζ)⁻¹ ^ (N + 1)) :
    (fun ζ ↦ deriv (deriv (rankOneFormalSolutionTrunc κ μ a N)) ζ +
        (cexp ζ * f (cexp ζ) - 1) * deriv (rankOneFormalSolutionTrunc κ μ a N) ζ +
        cexp (2 * ζ) * g (cexp ζ) * rankOneFormalSolutionTrunc κ μ a N ζ)
      =O[l] fun ζ ↦ cexp (κ * cexp ζ + (μ + 1 - N) * ζ) := by
  have h := isBigO_rankOneFormalSolutionTrunc_residual_sub κ μ a hl hf hg
  have hsum : ∀ ζ : ℂ, ∑ m ∈ range (N + 1),
      coeff m (rankOneOperator F G κ μ (trunc N (mk a))) * cexp (-(m * ζ)) = 0 := fun ζ ↦
    sum_eq_zero fun m hm ↦ by
      rw [coeff_rankOneOperator_trunc_eq_zero hres (Nat.lt_succ_iff.1 (mem_range.1 hm)), zero_mul]
  simpa only [hsum, mul_zero, sub_zero] using h

/-- The truncations of the normalized formal solution of DLMF 2.7.8, with the coefficients
{name}`TauCeti.rankOneCoeff` of 2.7.11, solve the equation in logarithmic coordinates
$`W'' + (e^{\zeta} f(e^{\zeta}) - 1) W' + e^{2\zeta} g(e^{\zeta}) W = 0` up to
$`O(\exp(\kappa e^{\zeta} + (\mu + 1 - N) \zeta))` along any {lean}`l ≤ comap Complex.re atTop`,
whenever $`f(e^{\zeta})` and $`g(e^{\zeta})` have the expansions $`\sum f_k e^{-k\zeta}` and
$`\sum g_k e^{-k\zeta}` to order {lean}`N` along {lean}`l`, {lean}`κ` is a simple root of
$`\kappa^2 + f_0 \kappa + g_0 = 0` and $`\mu (f_0 + 2\kappa) = -(\kappa f_1 + g_1)`. -/
theorem isBigO_rankOneFormalSolutionTrunc_rankOneCoeff_residual {f g : ℂ → ℂ} {F G : ℂ⟦X⟧}
    {κ μ : ℂ} {N : ℕ} {l : Filter ℂ} (hl : l ≤ comap Complex.re atTop)
    (hκ : κ ^ 2 + κ * coeff 0 F + coeff 0 G = 0)
    (hne : coeff 0 F + 2 * κ ≠ 0) (hμ : μ * (coeff 0 F + 2 * κ) + κ * coeff 1 F + coeff 1 G = 0)
    (hf : (fun ζ ↦ f (cexp ζ) - ∑ k ∈ range (N + 1), coeff k F * (cexp ζ)⁻¹ ^ k) =O[l]
      fun ζ ↦ (cexp ζ)⁻¹ ^ (N + 1))
    (hg : (fun ζ ↦ g (cexp ζ) - ∑ k ∈ range (N + 1), coeff k G * (cexp ζ)⁻¹ ^ k) =O[l]
      fun ζ ↦ (cexp ζ)⁻¹ ^ (N + 1)) :
    (fun ζ ↦ deriv (deriv (rankOneFormalSolutionTrunc κ μ (rankOneCoeff F G κ μ) N)) ζ +
        (cexp ζ * f (cexp ζ) - 1) *
          deriv (rankOneFormalSolutionTrunc κ μ (rankOneCoeff F G κ μ) N) ζ +
        cexp (2 * ζ) * g (cexp ζ) * rankOneFormalSolutionTrunc κ μ (rankOneCoeff F G κ μ) N ζ)
      =O[l] fun ζ ↦ cexp (κ * cexp ζ + (μ + 1 - N) * ζ) :=
  isBigO_rankOneFormalSolutionTrunc_residual hl
    (fun m _ ↦ by rw [rankOneOperator_mk_rankOneCoeff hκ hne hμ, map_zero]) hf hg

end Analytic

/-! ### Checks -/

-- Expansions as `z → ∞` in all directions give the hypotheses along `comap re atTop` by
-- composition with `exp`, so the residual estimates hold uniformly in `Im ζ`.
example {f g : ℂ → ℂ} {F G : ℂ⟦X⟧} {κ μ : ℂ} {N : ℕ}
    (hκ : κ ^ 2 + κ * coeff 0 F + coeff 0 G = 0) (hne : coeff 0 F + 2 * κ ≠ 0)
    (hμ : μ * (coeff 0 F + 2 * κ) + κ * coeff 1 F + coeff 1 G = 0)
    (hf : (fun z ↦ f z - ∑ k ∈ range (N + 1), coeff k F * z⁻¹ ^ k) =O[cobounded ℂ]
      fun z ↦ z⁻¹ ^ (N + 1))
    (hg : (fun z ↦ g z - ∑ k ∈ range (N + 1), coeff k G * z⁻¹ ^ k) =O[cobounded ℂ]
      fun z ↦ z⁻¹ ^ (N + 1)) :
    (fun ζ ↦ deriv (deriv (rankOneFormalSolutionTrunc κ μ (rankOneCoeff F G κ μ) N)) ζ +
        (cexp ζ * f (cexp ζ) - 1) *
          deriv (rankOneFormalSolutionTrunc κ μ (rankOneCoeff F G κ μ) N) ζ +
        cexp (2 * ζ) * g (cexp ζ) * rankOneFormalSolutionTrunc κ μ (rankOneCoeff F G κ μ) N ζ)
      =O[comap Complex.re atTop] fun ζ ↦ cexp (κ * cexp ζ + (μ + 1 - N) * ζ) :=
  isBigO_rankOneFormalSolutionTrunc_rankOneCoeff_residual le_rfl hκ hne hμ
    (hf.comp_tendsto Complex.tendsto_exp_comap_re_atTop)
    (hg.comp_tendsto Complex.tendsto_exp_comap_re_atTop)

-- For `f(z) = -1 + 2z⁻²` and `g(z) = -z⁻² - 2z⁻³ + z⁻⁴` the characteristic roots are `0` and `1`,
-- both with `μ = 0`, and the solutions are `exp(1/z)` and `exp(z + 1/z)`; both normalized formal
-- series are the convergent nonterminating series `∑ z⁻ˢ/s!`.
example {κ : ℂ} (hκ : κ = 0 ∨ κ = 1) :
    rankOneCoeff (-1 + 2 * X ^ 2) (-X ^ 2 - 2 * X ^ 3 + X ^ 4) κ 0 =
      fun s ↦ ((s.factorial : ℂ))⁻¹ := by
  have hexp : (mk fun s ↦ ((s.factorial : ℂ))⁻¹) = PowerSeries.exp ℂ := by
    ext n
    simp [coeff_exp]
  have hE : d⁄dX (mk fun s ↦ ((s.factorial : ℂ))⁻¹) = mk fun s ↦ ((s.factorial : ℂ))⁻¹ := by
    rw [hexp, derivative_exp]
  have hne : coeff 0 (-1 + 2 * X ^ 2 : ℂ⟦X⟧) + 2 * κ ≠ 0 := by
    rcases hκ with rfl | rfl <;> norm_num [coeff_X_pow]
  refine (eq_rankOneCoeff_of_rankOneOperator_eq_zero ?_ (by simp) hne).symm
  simp only [rankOneOperator_apply, map_sub, map_mul, Derivation.leibniz, derivative_X,
    smul_eq_mul, hE]
  rcases hκ with rfl | rfl <;> simp [map_ofNat] <;> ring

end TauCeti
