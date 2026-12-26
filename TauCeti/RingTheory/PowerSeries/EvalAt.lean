/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Normed.Group.Ultra
public import Mathlib.RingTheory.PowerSeries.GaussNorm
public import Mathlib.RingTheory.PowerSeries.Restricted
public import Mathlib.RingTheory.PowerSeries.Substitution
public import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
public import TauCeti.Analysis.Normed.Algebra.Basic
public import TauCeti.RingTheory.PowerSeries.HasseDeriv.Basic
public import TauCeti.RingTheory.PowerSeries.Restricted
import Mathlib.Topology.Algebra.InfiniteSum.Module
import TauCeti.Algebra.Polynomial.Taylor
import TauCeti.RingTheory.PowerSeries.GaussNorm
import scripts.DocRoles

set_option doc.verso true

/-!
# Evaluation of power series as infinite sums

For a power series $`f = \sum a_n X^n` over a commutative ring $`R` and an element $`b` of an
$`R`-algebra $`A` with a topology, {forward}`PowerSeries.evalAt` applied to $`f` and $`b` is the
infinite sum $`\sum_n a_n \cdot b^n`, with the junk value $`0` when the sum does not converge. The
algebra $`A` need not be commutative: the scalars $`a_n` act centrally, so the values of $`f` at
$`b` commute with $`b`.

Unlike Mathlib's {name}`PowerSeries.aeval`, which evaluates every power series at a topologically
nilpotent point of a complete linearly topologized algebra,
{forward (full := PowerSeries.evalAt)}`evalAt` makes sense at every point; it is meaningful for
series whose coefficients decay fast enough, such as entire series over a normed ring
({module -checked}`TauCeti.RingTheory.PowerSeries.Entire.Eval`). This file first records the values
of {forward (full := PowerSeries.evalAt)}`evalAt` that need no convergence hypothesis. In an
ultrametric normed algebra, $`\|f(b)\|` is bounded by the Gauss norm of $`f` at every radius
$`r \ge \|b\|` at which that Gauss norm is defined. In any normed algebra, it is bounded by
$`(\|1\| + 1) \cdot (1 - q)^{-1}` times that Gauss norm once $`\|b\| \le q \cdot r` with
$`0 \le q < 1`. In a complete normed algebra, evaluation is additive and multiplicative on series
whose terms at the point are absolutely summable, such as entire series or series on an open disc
containing the point. If moreover the scalar action is bounded, it is compatible with formal
substitution: if $`g` can be substituted (its constant coefficient is nilpotent) and its terms at
$`b` are absolutely summable with $`\sum_n \|[X^n]\, g \cdot b^n\| = s`, then
$`(f \circ g)(b) = f(g(b))` for every $`f = \sum a_k X^k` with $`\sum_k \|a_k\| s^k < \infty`. The
coefficients of $`g` may lie in an algebra over those of $`f`.

In a complete ultrametric normed algebra, a series restricted at a radius $`c` can be evaluated at
every $`b` with $`\|b\| \le c`: the terms $`a_n \cdot b^n` tend to zero, so they are summable, and
the Cauchy product formula makes evaluation at $`b` a ring homomorphism on the restricted series.
The algebra need not be commutative, so this evaluates restricted series at bounded operators as
well as at points of complete normed field extensions. Only a bound
$`\|\operatorname{algebraMap}(R, A, a)\| \le C \cdot \|a\|` on the structure map is needed, not a
bounded scalar action or $`\|1\| = 1`.

A power series $`F = \sum F_n X^n` whose coefficients lie in a ring $`A` acted on by $`R`, such as a
series of operators, is instead evaluated at a scalar $`a : R`: {forward}`PowerSeries.evalScalar`
applied to $`F` and $`a` is the infinite sum $`\sum_n a^n \cdot F_n`.

Over a field $`\mathbb{k}`, the same sum is Mathlib's {name}`FormalMultilinearSeries.ofScalarsSum`
({forward}`PowerSeries.evalAt_eq_ofScalarsSum`); that construction needs a field of scalars, while
the coefficient rings here may have nilpotents.

## Main definitions

* {forward}`PowerSeries.evalAt`: the value $`\sum_n a_n \cdot b^n` of a power series at $`b`.
* {forward}`PowerSeries.evalScalar`: the value $`\sum_n a^n \cdot F_n` of a power series at a scalar
  $`a`.

## Main results

* {forward}`PowerSeries.evalAt_coe`: on polynomials, {forward (full := PowerSeries.evalAt)}`evalAt`
  is {name}`Polynomial.aeval`; in particular {forward}`PowerSeries.evalAt_X_sub_C`: the value of
  $`X - a` at $`b` is $`b - a`, and {forward}`PowerSeries.evalAt_one_sub_C_mul_X`: the value of
  $`1 - c X` at $`b` is $`1 - c \cdot b`.
* {forward}`PowerSeries.evalAt_hasseDeriv_coe`: the value at $`a` of a Hasse derivative of a
  polynomial is a coefficient of its Taylor expansion at $`a`.
* {forward}`PowerSeries.evalAt_hasseDeriv_X_sub_C_pow`: the Hasse derivatives of $`(X - a)^m` at
  $`a`.
* {forward}`PowerSeries.evalAt_iterate_derivative` and
  {forward}`PowerSeries.evalAt_iterate_derivative_eq_zero_iff`: over a semifield,
  $`\left(\tfrac{d}{dX}^{[k]} f\right)(b) = k! \cdot (D^{(k)} f)(b)`, so in characteristic zero the
  two vanish together.
* {forward}`PowerSeries.evalAt_map_algebraMap`: evaluation is compatible with extension of scalars.
* {forward}`TauCeti.PowerSeries.IsRestricted.evalAt_aeval` shows that evaluation on the closed disc
  commutes with polynomial substitution in restricted power series.
* {forward}`PowerSeries.evalAt_rescale`: rescaling the variable rescales the point of evaluation.
* {forward}`PowerSeries.commute_evalAt`: the values of a series at $`b` commute with $`b`.
* {forward}`PowerSeries.evalAt_add_of_summable` and {forward}`PowerSeries.evalAt_sum_of_summable`:
  evaluation commutes with binary and finite sums of series whose terms at the point are summable.
* {forward}`PowerSeries.evalAt_smul_of_summable`: evaluation commutes with scalar multiplication
  when the evaluation terms are summable.
* {forward}`PowerSeries.norm_evalAt_le_gaussNorm` and
  {forward}`PowerSeries.IsRestricted.norm_evalAt_le_gaussNorm`: the Gauss-norm bound in an
  ultrametric algebra, in particular for restricted series.
* {forward}`PowerSeries.norm_evalAt_le_mul_gaussNorm_of_norm_algebraMap_le`: a coefficient map
  bounded by $`C` gives an evaluation bound by $`C`, even without norm-one identity in the target;
  {forward}`PowerSeries.norm_evalAt_le_gaussNorm_of_norm_algebraMap_le` is the contractive case.
* {forward}`PowerSeries.norm_evalAt_le_mul_gaussNorm`: a Gauss-norm bound in any normed algebra.
* {forward}`PowerSeries.evalAt_add_of_summable_norm`,
  {forward}`PowerSeries.evalAt_sum_of_summable_norm` and
  {forward}`PowerSeries.evalAt_mul_of_summable_norm`: in a complete normed algebra, evaluation
  preserves addition, finite sums and multiplication on series whose terms at the point are
  absolutely summable.
* {forward}`PowerSeries.summable_norm_coeff_coe_smul_pow`,
  {forward}`PowerSeries.summable_norm_coeff_pow_smul_pow` and
  {forward}`PowerSeries.evalAt_pow_of_summable_norm`: the terms of a polynomial at any point, and of
  the powers of a series whose terms at the point are absolutely summable, are absolutely summable,
  with $`g^k(b) = g(b)^k`.
* {forward}`PowerSeries.tsum_norm_coeff_mul_smul_pow_le`,
  {forward}`PowerSeries.tsum_norm_coeff_pow_smul_pow_le'` and
  {forward}`PowerSeries.tsum_norm_coeff_pow_smul_pow_le`: the bounds
  $`\sum_n \|[X^n](f g) \cdot b^n\| \le \left(\sum_n \|[X^n]\, f \cdot b^n\|\right) \left(\sum_n \|[X^n]\, g \cdot b^n\|\right)`
  and $`\sum_n \|[X^n]\, g^k \cdot b^n\| \le \left(\sum_n \|[X^n]\, g \cdot b^n\|\right)^k`, the
  latter for $`0 < k`, or for every $`k` when $`\|1\| = 1`.
* {forward}`PowerSeries.hasSum_coeff_subst_smul_pow` and {forward}`PowerSeries.evalAt_subst`:
  evaluation of a formal substitution, $`(f \circ g)(b) = f(g(b))`, under absolute convergence.
* {forward}`PowerSeries.coeff_mul_smul_pow` and
  {forward}`PowerSeries.summable_norm_coeff_mul_smul_pow`: the terms of $`f \cdot g` at a point are
  the Cauchy products of the terms of $`f` and $`g`, so they are absolutely summable when those of
  $`f` and $`g` are.
* {forward}`PowerSeries.IsRestricted.summable_smul_pow`,
  {forward}`PowerSeries.IsRestricted.hasSum_evalAt`, {forward}`PowerSeries.IsRestricted.evalAt_add`
  and {forward}`PowerSeries.IsRestricted.evalAt_mul`: a series restricted at $`c` converges at every
  $`b` with $`\|b\| \le c` in a complete ultrametric algebra, additively and multiplicatively in the
  series; {forward}`PowerSeries.IsRestricted.evalAt_smul` and
  {forward}`PowerSeries.IsRestricted.evalAt_sum` record the compatibility with scalars and finite
  sums.
* {forward}`PowerSeries.IsRestricted.hasSum_evalAt_of_norm_algebraMap_le`,
  {forward}`PowerSeries.IsRestricted.evalAt_add_of_norm_algebraMap_le` and
  {forward}`PowerSeries.IsRestricted.evalAt_mul_of_norm_algebraMap_le`: the same holds when only the
  structure map is bounded, $`\|\operatorname{algebraMap}(R, A, a)\| \le C \cdot \|a\|`, without a
  bounded scalar action.
* {forward}`PowerSeries.IsRestricted.evalAtHomOfBound`: evaluation at such $`b` along a structure
  map bounded by $`C` as a ring homomorphism on the restricted series; its special case
  {forward}`PowerSeries.IsRestricted.evalAtHom` for a bounded scalar action, where $`C = \|1\|`
  ({forward}`PowerSeries.IsRestricted.evalAtHom_eq_evalAtHomOfBound`), and
  {forward}`PowerSeries.IsRestricted.evalAt_pow`, which evaluates powers.
* {forward}`PowerSeries.evalAt_eq_zero_iff_of_isUnit_X_pow_mul_finprod_eq`: zeros in the closed disc
  of a series factored as $`u \cdot (X^a \cdot \prod^{\mathrm{f}}_{m} g(m))` with $`u` a restricted
  unit.
* {forward}`PowerSeries.evalScalar_monomial`, {forward}`PowerSeries.evalScalar_at_zero`,
  {forward}`PowerSeries.evalScalar_add`: evaluation at a scalar of monomials, at the scalar $`0`,
  and of sums.
* {forward}`PowerSeries.commute_evalScalar`: an element commuting with the coefficients of a series
  commutes with its value at a scalar.
* {forward}`PowerSeries.norm_evalScalar_le`: in an ultrametric ring, a uniform bound $`c` on
  $`\|a\|^n \cdot \|F_n\|` bounds $`\|F(a)\|`.
-/

public section

namespace PowerSeries

section Semiring

variable {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A] [TopologicalSpace A]

/-- The value $`f(b) = \sum_n a_n \cdot b^n` of the power series $`f = \sum a_n X^n` at an element
{lean}`b` of a topological {lean}`R`-algebra, defined as an infinite sum. It takes the junk value
$`0` when the sum does not converge; for entire {lean}`f` over a normed ring it converges in every
complete normed algebra
({name (scope := "TauCeti.RingTheory.PowerSeries.Entire.Eval")}`PowerSeries.IsEntire.hasSum_evalAt`).
-/
noncomputable def evalAt (f : R⟦X⟧) (b : A) : A :=
  ∑' n, coeff n f • b ^ n

/-- The value $`f(b)` is the infinite sum $`\sum_n a_n \cdot b^n`. -/
theorem evalAt_def (f : R⟦X⟧) (b : A) : f.evalAt b = ∑' n, coeff n f • b ^ n :=
  (rfl)

/-- On polynomials, evaluation is {name}`Polynomial.aeval`. -/
@[simp]
theorem evalAt_coe (p : Polynomial R) (b : A) : (p : R⟦X⟧).evalAt b = Polynomial.aeval b p := by
  rw [evalAt_def, tsum_eq_sum (s := Finset.range (p.natDegree + 1)),
    Polynomial.aeval_eq_sum_range]
  · simp
  · intro n hn
    rw [Finset.mem_range, not_lt] at hn
    simp [Polynomial.coeff_eq_zero_of_natDegree_lt hn]

/-- The value at {lean}`a` of a Hasse derivative of a polynomial is a coefficient of its Taylor
expansion at {lean}`a`. -/
theorem evalAt_hasseDeriv_coe [TopologicalSpace R] {a : R} (p : Polynomial R) (j : ℕ) :
    (hasseDeriv j (p : R⟦X⟧)).evalAt a = (Polynomial.taylor a p).coeff j := by
  rw [hasseDeriv_coe, evalAt_coe, Polynomial.coe_aeval_eq_eval, Polynomial.taylor_coeff]

/-- The zero series evaluates to zero. -/
@[simp]
theorem evalAt_zero (b : A) : (0 : R⟦X⟧).evalAt b = 0 := by
  simpa using evalAt_coe (0 : Polynomial R) b

/-- A constant series evaluates to its constant, mapped into the algebra. -/
@[simp]
theorem evalAt_C (a : R) (b : A) : (C a).evalAt b = algebraMap R A a := by
  simpa using evalAt_coe (Polynomial.C a) b

/-- The series $`1` evaluates to $`1`. -/
@[simp]
theorem evalAt_one (b : A) : (1 : R⟦X⟧).evalAt b = 1 := by
  simpa using evalAt_coe (1 : Polynomial R) b

/-- The variable {name}`X` evaluates to the point of evaluation. -/
@[simp]
theorem evalAt_X (b : A) : (X : R⟦X⟧).evalAt b = b := by
  simpa using evalAt_coe (Polynomial.X : Polynomial R) b

/-- The monomial $`a X^n` evaluates to $`a \cdot b^n`. -/
@[simp]
theorem evalAt_monomial (n : ℕ) (a : R) (b : A) : (monomial n a).evalAt b = a • b ^ n := by
  simpa [Algebra.smul_def] using evalAt_coe (Polynomial.monomial n a) b

/-- At the point $`0`, a power series evaluates to its constant coefficient. -/
@[simp]
theorem evalAt_at_zero (f : R⟦X⟧) : f.evalAt (0 : A) = algebraMap R A (constantCoeff f) := by
  rw [evalAt_def, tsum_eq_single 0 fun n hn ↦ by simp [zero_pow hn]]
  simp [Algebra.smul_def]

/-- Evaluation is compatible with extension of scalars: mapping the coefficients along
$`R \to S` does not change the value at a point of an {lean}`S`-algebra. -/
@[simp]
theorem evalAt_map_algebraMap {S : Type*} [CommSemiring S] [Algebra R S] [Algebra S A]
    [IsScalarTower R S A] (f : R⟦X⟧) (b : A) : (map (algebraMap R S) f).evalAt b = f.evalAt b := by
  simp [evalAt_def]

/-- Rescaling the variable by {lean}`a` evaluates at the rescaled point: $`f(a X)` at {lean}`b` is
$`f(a \cdot b)`. -/
@[simp]
theorem evalAt_rescale (f : R⟦X⟧) (a : R) (b : A) :
    (rescale a f).evalAt b = f.evalAt (a • b) := by
  simp only [evalAt_def, coeff_rescale, smul_pow, mul_comm (a ^ _), mul_smul]

/-- Over a field, {name}`evalAt` is the sum {name}`FormalMultilinearSeries.ofScalarsSum` of the
scalar series with the same coefficients. -/
theorem evalAt_eq_ofScalarsSum {𝕜 E : Type*} [Field 𝕜] [Ring E] [Algebra 𝕜 E]
    [TopologicalSpace E] [IsTopologicalRing E] (f : 𝕜⟦X⟧) (x : E) :
    f.evalAt x = FormalMultilinearSeries.ofScalarsSum (E := E) (fun n ↦ coeff n f) x :=
  (FormalMultilinearSeries.ofScalars_sum_eq _ x).symm

/-- The values of a series at {lean}`b` commute with {lean}`b`. -/
theorem commute_evalAt [IsTopologicalSemiring A] [T2Space A] (f : R⟦X⟧) (b : A) :
    Commute b (f.evalAt b) :=
  Commute.tsum_right _ fun n ↦ ((Commute.refl b).pow_right n).smul_right _

/-- Multiplying a series with summable evaluation terms by a scalar gives a series summing to
that scalar times its value. -/
theorem hasSum_evalAt_smul_of_summable [ContinuousConstSMul R A] {f : R⟦X⟧} {b : A}
    (hf : Summable fun n ↦ coeff n f • b ^ n) (a : R) :
    HasSum (fun n ↦ coeff n (a • f) • b ^ n) (a • f.evalAt b) := by
  simpa only [evalAt_def, coeff_smul, smul_eq_mul, mul_smul] using hf.hasSum.const_smul a

/-- Evaluation commutes with scalar multiplication when the evaluation terms are summable. -/
theorem evalAt_smul_of_summable [ContinuousConstSMul R A] [T2Space A] {f : R⟦X⟧} {b : A}
    (hf : Summable fun n ↦ coeff n f • b ^ n) (a : R) :
    (a • f).evalAt b = a • f.evalAt b :=
  (hasSum_evalAt_smul_of_summable hf a).tsum_eq

/-- Evaluation is additive on series whose terms at {lean}`b` are summable. -/
theorem evalAt_add_of_summable [ContinuousAdd A] [T2Space A] {f g : R⟦X⟧} {b : A}
    (hf : Summable fun n ↦ coeff n f • b ^ n) (hg : Summable fun n ↦ coeff n g • b ^ n) :
    (f + g).evalAt b = f.evalAt b + g.evalAt b := by
  simp only [evalAt_def, map_add, add_smul]
  exact hf.tsum_add hg

/-- Evaluation commutes with finite sums of series whose terms at {lean}`b` are summable. -/
theorem evalAt_sum_of_summable [ContinuousAdd A] [T2Space A] {ι : Type*} (s : Finset ι)
    {f : ι → R⟦X⟧} {b : A} (hf : ∀ i ∈ s, Summable fun n ↦ coeff n (f i) • b ^ n) :
    (∑ i ∈ s, f i).evalAt b = ∑ i ∈ s, (f i).evalAt b := by
  simp only [evalAt_def, map_sum, Finset.sum_smul]
  exact Summable.tsum_finsetSum hf

end Semiring

section Ring

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A] [TopologicalSpace A]
  [IsTopologicalAddGroup A] [T2Space A]

/-- Evaluation commutes with negation. -/
@[simp]
theorem evalAt_neg (f : R⟦X⟧) (b : A) : (-f).evalAt b = -f.evalAt b := by
  simp [evalAt_def, neg_smul, tsum_neg]

omit [IsTopologicalAddGroup A] [T2Space A] in
/-- The value of $`X - a` at {lean}`b` is $`b - a`. -/
@[simp]
theorem evalAt_X_sub_C (a : R) (b : A) : (X - C a : R⟦X⟧).evalAt b = b - algebraMap R A a := by
  rw [← Polynomial.coe_X, ← Polynomial.coe_C, ← Polynomial.coe_sub, evalAt_coe]
  simp

omit [IsTopologicalAddGroup A] [T2Space A] in
/-- The value of $`1 - c X` at {lean}`b` is $`1 - c \cdot b`. -/
@[simp]
theorem evalAt_one_sub_C_mul_X (c : R) (b : A) :
    (1 - C c * X : R⟦X⟧).evalAt b = 1 - c • b := by
  rw [← (by simp : ((1 - Polynomial.C c * Polynomial.X : Polynomial R) : R⟦X⟧) = 1 - C c * X),
    evalAt_coe]
  simp [Algebra.smul_def]

/-- The Hasse derivative of order {lean}`i` of $`(X - a)^m` is $`1` at {lean}`a` if $`i = m`, and
$`0` otherwise. -/
@[simp]
theorem evalAt_hasseDeriv_X_sub_C_pow [TopologicalSpace R] (a : R) (i m : ℕ) :
    (hasseDeriv i ((X - C a) ^ m : R⟦X⟧)).evalAt a = if i = m then 1 else 0 := by
  have hP : ((X - C a) ^ m : R⟦X⟧) = ((Polynomial.X - Polynomial.C a) ^ m : Polynomial R) := by
    simp
  rw [hP, evalAt_hasseDeriv_coe, Polynomial.taylor_coeff, Polynomial.eval_hasseDeriv_X_sub_C_pow]

end Ring

section Semifield

variable {K A : Type*} [Semifield K] [Semiring A] [Algebra K A] [TopologicalSpace A]
  [ContinuousConstSMul K A] [T2Space A]

/-- Over a semifield {lean}`K`, the {lean}`k`-th iterated formal derivative of a power series
{lean}`f` evaluates at any point {lean}`b` of a Hausdorff topological {lean}`K`-algebra with
continuous scalar multiplication to $`k!` times the value of the {lean}`k`-th Hasse derivative
$`(D^{(k)} f)(b)`. No convergence hypothesis is needed: when $`(k! : K) \ne 0`, {lean}`d⁄dX^[k] f`
and $`D^{(k)} f` converge or diverge at {lean}`b` together (both taking the junk value $`0` if they
diverge), while when $`(k! : K) = 0` both sides are $`0`. -/
theorem evalAt_iterate_derivative (f : K⟦X⟧) (k : ℕ) (b : A) :
    (d⁄dX^[k] f).evalAt b = k.factorial • (hasseDeriv k f).evalAt b := by
  rw [← factorial_smul_hasseDeriv, ← Nat.cast_smul_eq_nsmul K, evalAt_def, evalAt_def,
    ← Nat.cast_smul_eq_nsmul K]
  simp_rw [coeff_smul, smul_assoc]
  exact tsum_const_smul'' (k.factorial : K)

/-- Over a semifield {lean}`K` of characteristic zero, the {lean}`k`-th iterated formal derivative
of a power series vanishes at a point {lean}`b` of a Hausdorff topological {lean}`K`-algebra with
continuous scalar multiplication if and only if the {lean}`k`-th Hasse derivative vanishes at
{lean}`b`. -/
theorem evalAt_iterate_derivative_eq_zero_iff [CharZero K] (f : K⟦X⟧) (k : ℕ) (b : A) :
    (d⁄dX^[k] f).evalAt b = 0 ↔ (hasseDeriv k f).evalAt b = 0 := by
  rw [evalAt_iterate_derivative, ← Nat.cast_smul_eq_nsmul K,
    ((Nat.cast_ne_zero.mpr k.factorial_ne_zero).isUnit).smul_eq_zero]

end Semifield

section Scalar

variable {R A : Type*} [Monoid R] [Semiring A] [SMul R A] [TopologicalSpace A]

/-- The value $`F(a) = \sum_n a^n \cdot F_n` at a scalar $`a : R` of a power series
$`F = \sum F_n X^n` whose coefficients lie in a topological semiring {lean}`A` acted on by
{lean}`R`, defined as an infinite sum. Unlike {name}`PowerSeries.evalAt`, the coefficients need not
be scalars, so this evaluates series of operators at scalars. It takes the junk value $`0` when the
sum does not converge; for entire {lean}`F` over a complete normed ring it converges at every
{lean}`a`
({name (scope := "TauCeti.RingTheory.PowerSeries.Entire.Eval")}`PowerSeries.IsEntire.hasSum_evalScalar`).
-/
noncomputable def evalScalar (F : A⟦X⟧) (a : R) : A :=
  ∑' n, a ^ n • coeff n F

/-- The value $`F(a)` at a scalar is the infinite sum $`\sum_n a^n \cdot F_n`. -/
theorem evalScalar_def (F : A⟦X⟧) (a : R) : F.evalScalar a = ∑' n, a ^ n • coeff n F :=
  (rfl)

/-- An element commuting with every coefficient of a series commutes with its value at a
scalar. -/
theorem commute_evalScalar [IsTopologicalSemiring A] [T2Space A] [SMulCommClass R A A]
    [IsScalarTower R A A] {b : A} {F : A⟦X⟧} (h : ∀ n, Commute b (coeff n F)) (a : R) :
    Commute b (F.evalScalar a) :=
  Commute.tsum_right _ fun n ↦ (h n).smul_right _

end Scalar

section ScalarAction

variable {R A : Type*} [Monoid R] [Semiring A] [DistribMulAction R A] [TopologicalSpace A]

/-- The zero series evaluates to zero at every scalar. -/
@[simp]
theorem evalScalar_zero (a : R) : (0 : A⟦X⟧).evalScalar a = 0 := by
  simp [evalScalar_def]

/-- The monomial $`c X^n` evaluates to $`a^n \cdot c` at the scalar {lean}`a`. -/
@[simp]
theorem evalScalar_monomial (n : ℕ) (c : A) (a : R) :
    (monomial n c).evalScalar a = a ^ n • c := by
  rw [evalScalar_def, tsum_eq_single n fun m hm ↦ by simp [coeff_monomial, hm]]
  simp

/-- A constant series evaluates to its constant at every scalar. -/
@[simp]
theorem evalScalar_C (c : A) (a : R) : (C c).evalScalar a = c := by
  simpa using evalScalar_monomial 0 c a

/-- The variable {name}`X` evaluates to $`a \cdot 1` at the scalar {lean}`a`. -/
@[simp]
theorem evalScalar_X (a : R) : (X : A⟦X⟧).evalScalar a = a • 1 := by
  rw [X_eq, evalScalar_monomial, pow_one]

/-- The series $`1` evaluates to $`1` at every scalar. -/
@[simp]
theorem evalScalar_one (a : R) : (1 : A⟦X⟧).evalScalar a = 1 := by
  simpa using evalScalar_C (1 : A) a

/-- Evaluation at a scalar is additive on series whose defining sums converge there. -/
theorem evalScalar_add [ContinuousAdd A] [T2Space A] {F G : A⟦X⟧} {a : R}
    (hF : Summable fun n ↦ a ^ n • coeff n F) (hG : Summable fun n ↦ a ^ n • coeff n G) :
    (F + G).evalScalar a = F.evalScalar a + G.evalScalar a := by
  simp only [evalScalar_def, map_add, smul_add]
  exact hF.tsum_add hG

end ScalarAction

section ScalarZero

variable {R A : Type*} [MonoidWithZero R] [Semiring A] [MulActionWithZero R A]
  [TopologicalSpace A]

/-- At the scalar $`0`, a power series evaluates to its constant coefficient. -/
@[simp]
theorem evalScalar_at_zero (F : A⟦X⟧) : F.evalScalar (0 : R) = constantCoeff F := by
  rw [evalScalar_def, tsum_eq_single 0 fun n hn ↦ by simp [zero_pow hn]]
  simp

end ScalarZero

section ScalarRing

variable {R A : Type*} [Monoid R] [Ring A] [DistribMulAction R A] [TopologicalSpace A]
  [IsTopologicalAddGroup A] [T2Space A]

/-- Evaluation at a scalar commutes with negation. -/
@[simp]
theorem evalScalar_neg (F : A⟦X⟧) (a : R) : (-F).evalScalar a = -F.evalScalar a := by
  simp [evalScalar_def, tsum_neg]

end ScalarRing

section Normed

section SeminormedTarget

variable {R A : Type*} [NormedCommRing R] [SeminormedRing A] [Algebra R A] {f : R⟦X⟧}

/-- A coefficient map bounded by {name}`C` gives the same bound for evaluation in an
ultrametric seminormed algebra, at every radius where the Gauss norm is defined and bounds the
argument. Neither a norm-one identity nor completeness nor a bounded scalar action is required.
For negative {name}`C` the coefficient bound forces the series to be zero. -/
theorem norm_evalAt_le_mul_gaussNorm_of_norm_algebraMap_le [IsUltrametricDist A] {r C : ℝ}
    (hf : f.HasGaussNorm norm r) (hφ : ∀ a, ‖algebraMap R A a‖ ≤ C * ‖a‖)
    {b : A} (hb : ‖b‖ ≤ r) : ‖f.evalAt b‖ ≤ C * gaussNorm norm r f := by
  by_cases hf0 : f = 0
  · simp [hf0, gaussNorm_zero (R := R) norm r norm_zero]
  have hC : 0 ≤ C := by
    by_contra hC
    apply hf0
    ext n
    have h := (norm_nonneg (algebraMap R A (coeff n f))).trans (hφ (coeff n f))
    have hn : ‖coeff n f‖ = 0 := by nlinarith [norm_nonneg (coeff n f), lt_of_not_ge hC]
    simpa using norm_eq_zero.mp hn
  apply IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg
    (mul_nonneg hC (gaussNorm_nonneg _ _ _ norm_nonneg))
  intro n
  rw [Algebra.smul_def]
  cases n with
  | zero =>
    simpa using (hφ (coeff 0 f)).trans
      (mul_le_mul_of_nonneg_left (by simpa using le_gaussNorm norm r f hf 0) hC)
  | succ n =>
    calc
      ‖algebraMap R A (coeff (n + 1) f) * b ^ (n + 1)‖ ≤
          ‖algebraMap R A (coeff (n + 1) f)‖ * ‖b ^ (n + 1)‖ := norm_mul_le _ _
      _ ≤ C * ‖coeff (n + 1) f‖ * ‖b‖ ^ (n + 1) := by
        gcongr
        exacts [hφ _, norm_pow_le' b n.succ_pos]
      _ ≤ C * (‖coeff (n + 1) f‖ * r ^ (n + 1)) := by
        rw [mul_assoc]
        gcongr
      _ ≤ C * gaussNorm norm r f := mul_le_mul_of_nonneg_left (le_gaussNorm norm r f hf _) hC

/-- Contractive coefficient maps give a contractive evaluation estimate in any ultrametric
seminormed algebra without requiring a norm-one identity. The target may be noncommutative. -/
theorem norm_evalAt_le_gaussNorm_of_norm_algebraMap_le [IsUltrametricDist A] {r : ℝ}
    (hf : f.HasGaussNorm norm r) (hφ : ∀ a, ‖algebraMap R A a‖ ≤ ‖a‖)
    {b : A} (hb : ‖b‖ ≤ r) : ‖f.evalAt b‖ ≤ gaussNorm norm r f := by
  simpa only [one_mul] using
    norm_evalAt_le_mul_gaussNorm_of_norm_algebraMap_le hf (C := 1) (by simpa using hφ) hb

end SeminormedTarget

variable {R A : Type*} [NormedCommRing R] [NormedRing A] [Algebra R A] [IsBoundedSMul R A]
  {f : R⟦X⟧}

/-- In an ultrametric normed algebra with $`\|1\| = 1`, the value of a series at a point {lean}`b`
with $`\|b\| \le r` is bounded by the Gauss norm of the series at the radius {lean}`r`, whenever the
latter is defined. This needs no convergence: the junk value $`0` satisfies the bound too. -/
theorem norm_evalAt_le_gaussNorm [IsUltrametricDist A] [NormOneClass A] {r : ℝ}
    (hf : f.HasGaussNorm norm r) {b : A} (hb : ‖b‖ ≤ r) :
    ‖f.evalAt b‖ ≤ gaussNorm norm r f :=
  norm_evalAt_le_gaussNorm_of_norm_algebraMap_le hf
    (TauCeti.norm_algebraMap_le_of_norm_one_le_one norm_one.le) hb

/-- In any normed algebra, the value of a series at a point {lean}`b` with $`\|b\| \le q \cdot r`,
where $`0 \le q < 1`, is bounded by $`(\|1\| + 1) \cdot (1 - q)^{-1}` times the Gauss norm of the
series at the radius {lean}`r`, whenever the latter is defined: the terms of the sum are dominated
by a geometric series of ratio {lean}`q`. This needs neither an ultrametric norm nor convergence:
the junk value $`0` satisfies the bound too. -/
theorem norm_evalAt_le_mul_gaussNorm {r q : ℝ} (hf : f.HasGaussNorm norm r) (hq₀ : 0 ≤ q)
    (hq₁ : q < 1) {b : A} (hb : ‖b‖ ≤ q * r) :
    ‖f.evalAt b‖ ≤ (‖(1 : A)‖ + 1) * gaussNorm norm r f * (1 - q)⁻¹ := by
  set N := gaussNorm norm r f
  have hN : 0 ≤ N := gaussNorm_nonneg _ _ _ norm_nonneg
  have hc (n : ℕ) : ‖coeff n f‖ * r ^ n ≤ N := le_gaussNorm _ _ _ hf n
  rw [evalAt_def]
  refine tsum_of_norm_bounded ((hasSum_geometric_of_lt_one hq₀ hq₁).mul_left
    ((‖(1 : A)‖ + 1) * N)) fun n ↦ ?_
  cases n with
  | zero =>
    have h0 := hc 0
    simp only [pow_zero, mul_one] at h0 ⊢
    calc ‖coeff 0 f • (1 : A)‖ ≤ ‖coeff 0 f‖ * ‖(1 : A)‖ := norm_smul_le _ _
      _ ≤ N * ‖(1 : A)‖ := by gcongr
      _ ≤ (‖(1 : A)‖ + 1) * N := by nlinarith
  | succ n =>
    -- `‖b‖ ≤ q * r`, so each weighted coefficient bound gains a factor `qⁿ⁺¹`
    calc ‖coeff (n + 1) f • b ^ (n + 1)‖
        ≤ ‖coeff (n + 1) f‖ * ‖b‖ ^ (n + 1) :=
          (norm_smul_le _ _).trans (by gcongr; exact norm_pow_le' b n.succ_pos)
      _ ≤ ‖coeff (n + 1) f‖ * (q * r) ^ (n + 1) := by gcongr
      _ = ‖coeff (n + 1) f‖ * r ^ (n + 1) * q ^ (n + 1) := by ring
      _ ≤ N * q ^ (n + 1) := by gcongr; exact hc _
      _ ≤ (‖(1 : A)‖ + 1) * N * q ^ (n + 1) := by
        gcongr
        nlinarith [norm_nonneg (1 : A)]

/-- In an ultrametric normed ring, if {lean}`c` bounds $`\|a\|^n \cdot \|F_n\|` for every $`n`, then
it bounds the value at the scalar {lean}`a` of the series $`F = \sum F_n X^n`. This needs no
convergence: the junk value $`0` satisfies the bound too. -/
theorem norm_evalScalar_le {R A : Type*} [SeminormedRing R] [NormedRing A] [Module R A]
    [IsBoundedSMul R A] [IsUltrametricDist A] {F : A⟦X⟧} {a : R} {c : ℝ}
    (h : ∀ n, ‖a‖ ^ n * ‖coeff n F‖ ≤ c) : ‖F.evalScalar a‖ ≤ c := by
  refine IsUltrametricDist.norm_tsum_le_of_forall_le fun n ↦ ?_
  -- `‖aⁿ‖ ≤ ‖a‖ⁿ` only holds for `n ≥ 1`, so the term of index `0` is treated separately
  cases n with
  | zero => simpa using h 0
  | succ n => exact (norm_smul_le _ _).trans <|
      (mul_le_mul_of_nonneg_right (norm_pow_le' a n.succ_pos) (norm_nonneg _)).trans (h _)

end Normed

section Summable

/-- If the weighted coefficient norms $`\|a_n\| \|b\|^n` of a series $`f = \sum a_n X^n` are
summable and the scalar action satisfies $`\|a \cdot x\| \le \|a\| \cdot \|x\|`, then the term norms
$`\|a_n \cdot b^n\|` at {lean}`b` are summable. -/
theorem summable_norm_smul_pow_of_norm_smul_le {R A : Type*} [SeminormedRing R] [SeminormedRing A]
    [SMul R A] (hsmul : ∀ (a : R) (x : A), ‖a • x‖ ≤ ‖a‖ * ‖x‖) {f : R⟦X⟧} {b : A}
    (h : Summable fun n ↦ ‖coeff n f‖ * ‖b‖ ^ n) : Summable fun n ↦ ‖coeff n f • b ^ n‖ := by
  -- `‖bⁿ‖ ≤ ‖b‖ⁿ` only holds for `n ≥ 1`, so the term of index `0` is set aside
  rw [← summable_nat_add_iff 1]
  refine ((summable_nat_add_iff 1).mpr h).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  exact (hsmul _ _).trans
    (mul_le_mul_of_nonneg_left (norm_pow_le' b n.succ_pos) (norm_nonneg _))

/-- If the weighted coefficient norms $`\|a_n\| \|b\|^n` of a series $`f = \sum a_n X^n` are
summable, then so are the norms of its terms $`a_n \cdot b^n` at {lean}`b`, in any seminormed ring
with a bounded scalar action. -/
theorem summable_norm_smul_pow_of_summable_norm_mul_pow {R A : Type*} [SeminormedRing R]
    [SeminormedRing A] [SMulZeroClass R A] [IsBoundedSMul R A] {f : R⟦X⟧} {b : A}
    (h : Summable fun n ↦ ‖coeff n f‖ * ‖b‖ ^ n) : Summable fun n ↦ ‖coeff n f • b ^ n‖ :=
  summable_norm_smul_pow_of_norm_smul_le norm_smul_le h

/-- In a complete seminormed algebra, if the terms $`a_n \cdot b^n` of a series $`f = \sum a_n X^n`
are absolutely summable, then they sum to $`f(b)`. -/
theorem hasSum_evalAt_of_summable_norm {R A : Type*} [CommSemiring R] [SeminormedRing A]
    [Algebra R A] [CompleteSpace A] {f : R⟦X⟧} {b : A}
    (hf : Summable fun n ↦ ‖coeff n f • b ^ n‖) :
    HasSum (fun n ↦ coeff n f • b ^ n) (f.evalAt b) := by
  rw [evalAt_def]
  exact hf.of_norm.hasSum

/-- The term of index {lean}`n` of $`f \cdot g` at {lean}`b` is the Cauchy product term
$`\sum_{i + j = n} (a_i \cdot b^i) \cdot (c_j \cdot b^j)` of the terms of $`f = \sum a_n X^n` and
$`g = \sum c_n X^n` at {lean}`b`. -/
theorem coeff_mul_smul_pow {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (f g : R⟦X⟧) (b : A) (n : ℕ) :
    coeff n (f * g) • b ^ n =
      ∑ p ∈ Finset.antidiagonal n, (coeff p.1 f • b ^ p.1) * (coeff p.2 g • b ^ p.2) := by
  rw [coeff_mul, Finset.sum_smul]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [← Finset.mem_antidiagonal.mp hp, pow_add, smul_mul_smul_comm]

/-- If the terms of {lean}`f` and {lean}`g` at {lean}`b` are absolutely summable, then so are the
terms of $`f \cdot g` at {lean}`b`. -/
theorem summable_norm_coeff_mul_smul_pow {R A : Type*} [CommSemiring R] [NormedRing A]
    [Algebra R A] {f g : R⟦X⟧} {b : A} (hf : Summable fun n ↦ ‖coeff n f • b ^ n‖)
    (hg : Summable fun n ↦ ‖coeff n g • b ^ n‖) :
    Summable fun n ↦ ‖coeff n (f * g) • b ^ n‖ := by
  simpa only [coeff_mul_smul_pow] using summable_norm_sum_mul_antidiagonal_of_summable_norm hf hg

/-- The terms of a polynomial at any {lean}`b` are absolutely summable: only finitely many of them
are nonzero. -/
theorem summable_norm_coeff_coe_smul_pow {R A : Type*} [Semiring R] [SeminormedRing A]
    [SMulWithZero R A] (p : Polynomial R) (b : A) :
    Summable fun n ↦ ‖coeff n (p : R⟦X⟧) • b ^ n‖ :=
  summable_of_ne_finset_zero (s := Finset.range (p.natDegree + 1)) fun n hn ↦ by
    rw [Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt
      (by simpa [Nat.lt_succ_iff] using hn), zero_smul, norm_zero]

variable {R A : Type*} [CommSemiring R] [NormedRing A] [Algebra R A] [CompleteSpace A]
  {f g : R⟦X⟧} {b : A}

/-- Evaluation at {lean}`b` is additive on series whose terms at {lean}`b` are absolutely summable.
-/
theorem evalAt_add_of_summable_norm (hf : Summable fun n ↦ ‖coeff n f • b ^ n‖)
    (hg : Summable fun n ↦ ‖coeff n g • b ^ n‖) :
    (f + g).evalAt b = f.evalAt b + g.evalAt b :=
  evalAt_add_of_summable hf.of_norm hg.of_norm

/-- Evaluation commutes with finite sums of series whose terms at {lean}`b` are absolutely summable.
-/
theorem evalAt_sum_of_summable_norm {ι : Type*} (s : Finset ι) {f : ι → R⟦X⟧}
    (hf : ∀ i ∈ s, Summable fun n ↦ ‖coeff n (f i) • b ^ n‖) :
    (∑ i ∈ s, f i).evalAt b = ∑ i ∈ s, (f i).evalAt b :=
  evalAt_sum_of_summable s fun i hi ↦ (hf i hi).of_norm

/-- Evaluation at {lean}`b` is multiplicative on series whose terms at {lean}`b` are absolutely
summable: this is the Cauchy product formula for absolutely convergent series. -/
theorem evalAt_mul_of_summable_norm (hf : Summable fun n ↦ ‖coeff n f • b ^ n‖)
    (hg : Summable fun n ↦ ‖coeff n g • b ^ n‖) :
    (f * g).evalAt b = f.evalAt b * g.evalAt b := by
  rw [evalAt_def, evalAt_def, evalAt_def,
    tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf hg]
  exact tsum_congr (coeff_mul_smul_pow f g b)

end Summable

section Subst

variable {R A : Type*} [NormedRing A]

section CommSemiring

variable [CommSemiring R] [Algebra R A] {f g : R⟦X⟧} {b : A}

/-- If the terms of {lean}`f` and {lean}`g` at {lean}`b` are absolutely summable, then the norms of
the terms of $`f \cdot g` at {lean}`b` sum to at most
$`\left(\sum_n \|a_n \cdot b^n\|\right) \left(\sum_n \|c_n \cdot b^n\|\right)`, for
$`f = \sum a_n X^n` and $`g = \sum c_n X^n`. -/
theorem tsum_norm_coeff_mul_smul_pow_le (hf : Summable fun n ↦ ‖coeff n f • b ^ n‖)
    (hg : Summable fun n ↦ ‖coeff n g • b ^ n‖) :
    ∑' n, ‖coeff n (f * g) • b ^ n‖ ≤
      (∑' n, ‖coeff n f • b ^ n‖) * ∑' n, ‖coeff n g • b ^ n‖ := by
  set u : ℕ → ℝ := fun i ↦ ‖coeff i f • b ^ i‖
  set v : ℕ → ℝ := fun j ↦ ‖coeff j g • b ^ j‖
  have hu : Summable fun n ↦ ‖u n‖ := by simpa only [u, norm_norm] using hf
  have hv : Summable fun n ↦ ‖v n‖ := by simpa only [v, norm_norm] using hg
  calc ∑' n, ‖coeff n (f * g) • b ^ n‖
      ≤ ∑' n, ∑ p ∈ Finset.antidiagonal n, u p.1 * v p.2 := by
        refine (summable_norm_coeff_mul_smul_pow hf hg).tsum_le_tsum (fun n ↦ ?_)
          (summable_sum_mul_antidiagonal_of_summable_mul
            (hf.mul_of_nonneg hg (fun _ ↦ norm_nonneg _) fun _ ↦ norm_nonneg _))
        rw [coeff_mul_smul_pow]
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ ↦ norm_mul_le _ _)
    _ = (∑' n, u n) * ∑' n, v n :=
        (tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hu hv).symm

/-- If the terms of {lean}`g` at {lean}`b` are absolutely summable, then so are the terms of every
power of {lean}`g` at {lean}`b`. -/
theorem summable_norm_coeff_pow_smul_pow (hg : Summable fun n ↦ ‖coeff n g • b ^ n‖) (k : ℕ) :
    Summable fun n ↦ ‖coeff n (g ^ k) • b ^ n‖ := by
  induction k with
  | zero =>
    refine summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_
    simp [coeff_one, Finset.mem_singleton.not.mp hn]
  | succ k ih => simpa only [pow_succ] using summable_norm_coeff_mul_smul_pow ih hg

/-- If the terms of {lean}`g` at {lean}`b` are absolutely summable, then for $`0 < k` the norms of
the terms of $`g^k` at {lean}`b` sum to at most $`\left(\sum_n \|c_n \cdot b^n\|\right)^k`, for
$`g = \sum c_n X^n`. -/
theorem tsum_norm_coeff_pow_smul_pow_le' (hg : Summable fun n ↦ ‖coeff n g • b ^ n‖) {k : ℕ}
    (hk : 0 < k) : ∑' n, ‖coeff n (g ^ k) • b ^ n‖ ≤ (∑' n, ‖coeff n g • b ^ n‖) ^ k := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hk.ne'
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ _ (k + 1), pow_succ _ (k + 1)]
    exact (tsum_norm_coeff_mul_smul_pow_le (summable_norm_coeff_pow_smul_pow hg _) hg).trans
      (mul_le_mul_of_nonneg_right (ih k.succ_pos) (tsum_nonneg fun _ ↦ norm_nonneg _))

/-- In a normed ring with $`\|1\| = 1`, if the terms of {lean}`g` at {lean}`b` are absolutely
summable, then the norms of the terms of $`g^k` at {lean}`b` sum to at most
$`\left(\sum_n \|c_n \cdot b^n\|\right)^k`, for $`g = \sum c_n X^n`. -/
theorem tsum_norm_coeff_pow_smul_pow_le [NormOneClass A]
    (hg : Summable fun n ↦ ‖coeff n g • b ^ n‖) (k : ℕ) :
    ∑' n, ‖coeff n (g ^ k) • b ^ n‖ ≤ (∑' n, ‖coeff n g • b ^ n‖) ^ k := by
  rcases k.eq_zero_or_pos with rfl | hk
  · rw [tsum_eq_single 0 fun n hn ↦ by simp [coeff_one, hn]]
    simp
  · exact tsum_norm_coeff_pow_smul_pow_le' hg hk

/-- Evaluation at {lean}`b` commutes with powers of a series whose terms at {lean}`b` are absolutely
summable: $`g^k(b) = g(b)^k`. -/
theorem evalAt_pow_of_summable_norm [CompleteSpace A]
    (hg : Summable fun n ↦ ‖coeff n g • b ^ n‖) (k : ℕ) :
    (g ^ k).evalAt b = g.evalAt b ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, evalAt_one]
  | succ k ih =>
    rw [pow_succ, evalAt_mul_of_summable_norm (summable_norm_coeff_pow_smul_pow hg k) hg, ih,
      pow_succ]

end CommSemiring

variable [CompleteSpace A] [SeminormedCommRing R] [Algebra R A] [IsBoundedSMul R A]
  {S : Type*} [CommRing S] [Algebra R S] [Algebra S A] [IsScalarTower R S A]
  {f : R⟦X⟧} {g : S⟦X⟧} {b : A}

/-- *Evaluation of a substitution.* In a complete normed {lean}`R`-algebra {lean}`A` with a bounded
scalar action, which is also an algebra over an {lean}`R`-algebra {lean}`S` compatibly with
{lean}`R`, let {lean}`g` be a series over {lean}`S` that can be substituted
({name}`PowerSeries.HasSubst`: its constant coefficient is nilpotent) whose terms at {lean}`b` are
absolutely summable, with $`\sum_n \|[X^n]\, g \cdot b^n\| = s`, and let $`f = \sum a_k X^k` over
{lean}`R` satisfy $`\sum_k \|a_k\| s^k < \infty`. Then the terms $`[X^n](f \circ g) \cdot b^n` of
the formal substitution $`f \circ g` at {lean}`b` sum to $`f(g(b))`. -/
theorem hasSum_coeff_subst_smul_pow (hg0 : HasSubst g)
    (hg : Summable fun n ↦ ‖coeff n g • b ^ n‖)
    (hf : Summable fun k ↦ ‖coeff k f‖ * (∑' n, ‖coeff n g • b ^ n‖) ^ k) :
    HasSum (fun n ↦ coeff n (f.subst g : S⟦X⟧) • b ^ n) (f.evalAt (g.evalAt b)) := by
  -- The double family `aₖ [Xⁿ] gᵏ • bⁿ`, indexed by `(k, n)`, is absolutely summable.
  have hFn : Summable fun p : ℕ × ℕ ↦ ‖coeff p.1 f‖ * ‖coeff p.2 (g ^ p.1) • b ^ p.2‖ := by
    refine (summable_prod_of_nonneg fun p ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)).2
      ⟨fun k ↦ by dsimp only; exact (summable_norm_coeff_pow_smul_pow hg k).mul_left _, ?_⟩
    -- The term of index `k = 0` is set aside, since `‖1‖` may exceed `1`.
    rw [← summable_nat_add_iff 1]
    refine ((summable_nat_add_iff 1).2 hf).of_nonneg_of_le (fun k ↦ tsum_nonneg fun _ ↦
      mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun k ↦ ?_
    dsimp only
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left (tsum_norm_coeff_pow_smul_pow_le' hg k.succ_pos)
      (norm_nonneg _)
  have hFs : Summable fun p : ℕ × ℕ ↦ coeff p.1 f • (coeff p.2 (g ^ p.1) • b ^ p.2) :=
    hFn.of_norm_bounded fun p ↦ norm_smul_le _ _
  -- Summing over the degree `n` first evaluates `gᵏ` at `b`.
  have h1 : HasSum (fun k ↦ coeff k f • g.evalAt b ^ k)
      (∑' p : ℕ × ℕ, coeff p.1 f • (coeff p.2 (g ^ p.1) • b ^ p.2)) := by
    refine hFs.hasSum.prod_fiberwise fun k ↦ ?_
    dsimp only
    rw [← evalAt_pow_of_summable_norm hg k]
    exact (hasSum_evalAt_of_summable_norm (summable_norm_coeff_pow_smul_pow hg k)).const_smul _
  -- Summing over the exponent `k` first gives the coefficients of the substitution.
  have h2 : HasSum (fun n ↦ coeff n (f.subst g : S⟦X⟧) • b ^ n)
      (∑' p : ℕ × ℕ, coeff p.1 f • (coeff p.2 (g ^ p.1) • b ^ p.2)) := by
    refine ((Equiv.prodComm ℕ ℕ).hasSum_iff.2 hFs.hasSum).prod_fiberwise fun n ↦ ?_
    have hfin := coeff_subst_finite' hg0 f n
    rw [coeff_subst' hg0, finsum_eq_sum _ hfin, Finset.sum_smul]
    refine (hasSum_sum_of_ne_finset_zero fun k hk ↦ ?_).congr_fun fun k ↦ ?_
    · rw [hfin.mem_toFinset, Function.notMem_support] at hk
      rw [hk, zero_smul]
    · simp only [Function.comp_apply, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap,
        smul_assoc]
  rw [evalAt_def, h1.tsum_eq]
  exact h2

/-- *Evaluation of a substitution.* Under the hypotheses of
{name}`PowerSeries.hasSum_coeff_subst_smul_pow`, $`(f \circ g)(b) = f(g(b))`. -/
theorem evalAt_subst (hg0 : HasSubst g) (hg : Summable fun n ↦ ‖coeff n g • b ^ n‖)
    (hf : Summable fun k ↦ ‖coeff k f‖ * (∑' n, ‖coeff n g • b ^ n‖) ^ k) :
    PowerSeries.evalAt (f.subst g : S⟦X⟧) b = f.evalAt (g.evalAt b) := by
  rw [evalAt_def]
  exact (hasSum_coeff_subst_smul_pow hg0 hg hf).tsum_eq

end Subst

section Restricted

open Filter
open scoped Topology

/-- At a point {lean}`b` with $`\|b\| \le c`, the terms $`a_n \cdot b^n` of a series restricted at
the radius {lean}`c` tend to zero. -/
theorem IsRestricted.tendsto_smul_pow {R A : Type*} [NormedRing R] [SeminormedRing A]
    [SMulZeroClass R A] [IsBoundedSMul R A] {c : ℝ} {f : R⟦X⟧} {b : A}
    (hf : f.IsRestricted c) (hb : ‖b‖ ≤ c) :
    Tendsto (fun n ↦ coeff n f • b ^ n) cofinite (𝓝 0) := by
  refine squeeze_zero_norm' ?_ ((isRestricted_iff c f).mp hf)
  -- `‖bⁿ‖ ≤ ‖b‖ⁿ` only holds for `n ≥ 1`, so the term of index `0` is set aside
  filter_upwards [(Set.finite_singleton 0).compl_mem_cofinite] with n hn
  exact (norm_smul_le _ _).trans <| mul_le_mul_of_nonneg_left
    ((norm_pow_le' b (Nat.pos_of_ne_zero (Set.mem_compl_singleton_iff.mp hn))).trans
      (pow_le_pow_left₀ (norm_nonneg b) hb n)) (norm_nonneg _)

/-- In a complete ultrametric seminormed ring with bounded scalar action, a series restricted at
{lean}`c` is summable at every point {lean}`b` with $`\|b\| \le c`. -/
theorem IsRestricted.summable_smul_pow {R A : Type*} [NormedRing R] [SeminormedRing A]
    [SMulZeroClass R A] [IsBoundedSMul R A] [IsUltrametricDist A] [CompleteSpace A]
    {c : ℝ} {f : R⟦X⟧} (hf : f.IsRestricted c) {b : A} (hb : ‖b‖ ≤ c) :
    Summable fun n ↦ coeff n f • b ^ n :=
  NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero (hf.tendsto_smul_pow hb)

section BoundedAlgebraMap

variable {R A : Type*} [NormedCommRing R] {c C : ℝ} {f g : R⟦X⟧} {b : A}

section Seminormed

variable [SeminormedRing A] [Algebra R A]

/-- If the structure map is bounded by {name}`C`, then at a point {lean}`b` with $`\|b\| \le c` the
terms $`a_n \cdot b^n` of a series restricted at {lean}`c` tend to zero. Neither a bounded scalar
action nor a norm-one identity is required. -/
theorem IsRestricted.tendsto_smul_pow_of_norm_algebraMap_le (hf : f.IsRestricted c)
    (hφ : ∀ a, ‖algebraMap R A a‖ ≤ C * ‖a‖) (hb : ‖b‖ ≤ c) :
    Tendsto (fun n ↦ coeff n f • b ^ n) cofinite (𝓝 0) := by
  refine squeeze_zero_norm' ?_
    (by simpa only [mul_zero] using ((isRestricted_iff c f).mp hf).const_mul C)
  -- `‖bⁿ‖ ≤ ‖b‖ⁿ` only holds for `n ≥ 1`, so the term of index `0` is set aside
  filter_upwards [(Set.finite_singleton 0).compl_mem_cofinite] with n hn
  have hpow : ‖b ^ n‖ ≤ c ^ n :=
    (norm_pow_le' b (Nat.pos_of_ne_zero (Set.mem_compl_singleton_iff.mp hn))).trans
      (pow_le_pow_left₀ (norm_nonneg b) hb n)
  rw [Algebra.smul_def, ← mul_assoc]
  exact (norm_mul_le _ _).trans
    (mul_le_mul (hφ _) hpow (norm_nonneg _) ((norm_nonneg _).trans (hφ _)))

/-- *Evaluation along a bounded structure map.* In a complete ultrametric seminormed algebra, which
may be noncommutative, whose structure map is bounded by {name}`C`, a series $`f = \sum a_n X^n`
restricted at {lean}`c` converges at every point {lean}`b` with $`\|b\| \le c`: the series
$`\sum a_n \cdot b^n` sums to $`f(b)`. -/
theorem IsRestricted.hasSum_evalAt_of_norm_algebraMap_le [IsUltrametricDist A] [CompleteSpace A]
    (hf : f.IsRestricted c) (hφ : ∀ a, ‖algebraMap R A a‖ ≤ C * ‖a‖) (hb : ‖b‖ ≤ c) :
    HasSum (fun n ↦ coeff n f • b ^ n) (f.evalAt b) := by
  rw [evalAt_def]
  exact (NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
    (hf.tendsto_smul_pow_of_norm_algebraMap_le hφ hb)).hasSum

/-- *Evaluation of restricted series.* In a complete ultrametric seminormed algebra, for a series
$`f = \sum a_n X^n` restricted at the radius {lean}`c` and a point {lean}`b` with $`\|b\| \le c`,
the series $`\sum a_n \cdot b^n` converges to $`f(b)`. -/
theorem IsRestricted.hasSum_evalAt [IsBoundedSMul R A] [IsUltrametricDist A] [CompleteSpace A]
    (hf : f.IsRestricted c) (hb : ‖b‖ ≤ c) :
    HasSum (fun n ↦ coeff n f • b ^ n) (f.evalAt b) :=
  hf.hasSum_evalAt_of_norm_algebraMap_le TauCeti.norm_algebraMap_le_norm_one_mul hb

end Seminormed

variable [NormedRing A] [Algebra R A] [IsUltrametricDist A] [CompleteSpace A]

/-- Evaluation along a structure map bounded by {name}`C`, at a point of norm at most {lean}`c`, is
additive on series restricted at {lean}`c`. -/
theorem IsRestricted.evalAt_add_of_norm_algebraMap_le (hf : f.IsRestricted c)
    (hg : g.IsRestricted c) (hφ : ∀ a, ‖algebraMap R A a‖ ≤ C * ‖a‖) (hb : ‖b‖ ≤ c) :
    (f + g).evalAt b = f.evalAt b + g.evalAt b :=
  evalAt_add_of_summable (hf.hasSum_evalAt_of_norm_algebraMap_le hφ hb).summable
    (hg.hasSum_evalAt_of_norm_algebraMap_le hφ hb).summable

/-- Evaluation along a structure map bounded by {name}`C`, at a point of norm at most {lean}`c`, is
multiplicative on series restricted at {lean}`c`: this is the Cauchy product formula, which holds in
a complete ultrametric ring as soon as the terms of both series tend to zero. -/
theorem IsRestricted.evalAt_mul_of_norm_algebraMap_le (hf : f.IsRestricted c)
    (hg : g.IsRestricted c) (hφ : ∀ a, ‖algebraMap R A a‖ ≤ C * ‖a‖) (hb : ‖b‖ ≤ c) :
    (f * g).evalAt b = f.evalAt b * g.evalAt b := by
  have hf₀ := hf.tendsto_smul_pow_of_norm_algebraMap_le hφ hb
  have hg₀ := hg.tendsto_smul_pow_of_norm_algebraMap_le hφ hb
  rw [evalAt_def, evalAt_def, evalAt_def,
    (hf.hasSum_evalAt_of_norm_algebraMap_le hφ hb).summable.tsum_mul_tsum_eq_tsum_sum_antidiagonal
      (hg.hasSum_evalAt_of_norm_algebraMap_le hφ hb).summable
      (NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
        (tendsto_mul_cofinite_nhds_zero hf₀ hg₀))]
  exact tsum_congr (coeff_mul_smul_pow f g b)

variable [IsUltrametricDist R]

/-- *Evaluation of restricted series along a bounded structure map* as a ring homomorphism from the
series restricted at {lean}`c` to a complete ultrametric normed algebra, which may be
noncommutative, whose structure map is bounded by {name}`C`, at a point {lean}`b` with
$`\|b\| \le c`. -/
noncomputable def IsRestricted.evalAtHomOfBound (hφ : ∀ a : R, ‖algebraMap R A a‖ ≤ C * ‖a‖)
    (hb : ‖b‖ ≤ c) : IsRestricted.subring (R := R) c →+* A where
  toFun f := (f : R⟦X⟧).evalAt b
  map_one' := evalAt_one b
  map_mul' f g := IsRestricted.evalAt_mul_of_norm_algebraMap_le f.property g.property hφ hb
  map_zero' := evalAt_zero b
  map_add' f g := IsRestricted.evalAt_add_of_norm_algebraMap_le f.property g.property hφ hb

/-- The evaluation homomorphism along a bounded structure map sends a restricted series {lean}`f` to
$`f(b)`. -/
@[simp]
theorem IsRestricted.evalAtHomOfBound_apply (hφ : ∀ a : R, ‖algebraMap R A a‖ ≤ C * ‖a‖)
    (hb : ‖b‖ ≤ c) (f : IsRestricted.subring (R := R) c) :
    IsRestricted.evalAtHomOfBound hφ hb f = (f : R⟦X⟧).evalAt b :=
  (rfl)

end BoundedAlgebraMap

variable {R A : Type*} [NormedCommRing R] [NormedRing A] [Algebra R A] [IsBoundedSMul R A]
  {c : ℝ} {f g : R⟦X⟧} {b : A}

/-- In an ultrametric normed algebra with $`\|1\| = 1`, a series restricted at {lean}`c` satisfies
the Gauss-norm bound $`\|f(b)\| \le \operatorname{gaussNorm}(\operatorname{norm}, c, f)` on the
closed disc $`\|b\| \le c`. -/
theorem IsRestricted.norm_evalAt_le_gaussNorm [IsUltrametricDist A] [NormOneClass A]
    (hf : f.IsRestricted c) (hb : ‖b‖ ≤ c) :
    ‖f.evalAt b‖ ≤ gaussNorm norm c f :=
  PowerSeries.norm_evalAt_le_gaussNorm (TauCeti.PowerSeries.hasGaussNorm_of_isRestricted hf) hb

variable [IsUltrametricDist A] [CompleteSpace A]

/-- Evaluation at a point of norm at most {lean}`c` is additive on series restricted at {lean}`c`.
-/
theorem IsRestricted.evalAt_add (hf : f.IsRestricted c) (hg : g.IsRestricted c) (hb : ‖b‖ ≤ c) :
    (f + g).evalAt b = f.evalAt b + g.evalAt b :=
  hf.evalAt_add_of_norm_algebraMap_le hg TauCeti.norm_algebraMap_le_norm_one_mul hb

/-- Evaluation at a point of norm at most {lean}`c` commutes with scalar multiplication of a series
restricted at {lean}`c`. -/
theorem IsRestricted.evalAt_smul (hf : f.IsRestricted c) (a : R) (hb : ‖b‖ ≤ c) :
    (a • f).evalAt b = a • f.evalAt b :=
  evalAt_smul_of_summable (R := R) (A := A) (hf.summable_smul_pow hb) a

/-- Evaluation at a point of norm at most {lean}`c` commutes with finite sums of series restricted
at {lean}`c`. -/
theorem IsRestricted.evalAt_sum {ι : Type*} (s : Finset ι) {f : ι → R⟦X⟧}
    (hf : ∀ i ∈ s, (f i).IsRestricted c) (hb : ‖b‖ ≤ c) :
    (∑ i ∈ s, f i).evalAt b = ∑ i ∈ s, (f i).evalAt b :=
  evalAt_sum_of_summable s fun i hi ↦ (hf i hi).summable_smul_pow hb

/-- Evaluation at a point of norm at most {lean}`c` is multiplicative on series restricted at
{lean}`c`: this is the Cauchy product formula, which holds in a complete ultrametric ring as soon as
the terms of both series tend to zero. -/
theorem IsRestricted.evalAt_mul (hf : f.IsRestricted c) (hg : g.IsRestricted c) (hb : ‖b‖ ≤ c) :
    (f * g).evalAt b = f.evalAt b * g.evalAt b :=
  hf.evalAt_mul_of_norm_algebraMap_le hg TauCeti.norm_algebraMap_le_norm_one_mul hb

variable [IsUltrametricDist R]

variable (R) in
/-- *Evaluation of restricted series at {lean}`b`* as a ring homomorphism from the series restricted
at {lean}`c` to a complete ultrametric normed algebra, for a point {lean}`b` with $`\|b\| \le c`. A
bounded scalar action bounds the structure map by $`\|1\|`, so this is
{name}`PowerSeries.IsRestricted.evalAtHomOfBound` with $`C = \|1\|`. -/
noncomputable def IsRestricted.evalAtHom (hb : ‖b‖ ≤ c) :
    IsRestricted.subring (R := R) c →+* A :=
  IsRestricted.evalAtHomOfBound TauCeti.norm_algebraMap_le_norm_one_mul hb

/-- The evaluation homomorphism of a bounded scalar action is evaluation along the structure map,
bounded by $`\|1\|`. -/
theorem IsRestricted.evalAtHom_eq_evalAtHomOfBound (hb : ‖b‖ ≤ c) :
    IsRestricted.evalAtHom R hb =
      IsRestricted.evalAtHomOfBound TauCeti.norm_algebraMap_le_norm_one_mul hb :=
  (rfl)

/-- The evaluation homomorphism at {lean}`b` sends a restricted series {lean}`f` to $`f(b)`. -/
@[simp]
theorem IsRestricted.evalAtHom_apply (hb : ‖b‖ ≤ c) (f : IsRestricted.subring (R := R) c) :
    IsRestricted.evalAtHom R hb f = (f : R⟦X⟧).evalAt b :=
  (rfl)

/-- Evaluation at a point of norm at most {lean}`c` commutes with powers of a series restricted at
{lean}`c`. -/
theorem IsRestricted.evalAt_pow (hf : f.IsRestricted c) (n : ℕ) (hb : ‖b‖ ≤ c) :
    (f ^ n).evalAt b = f.evalAt b ^ n := by
  simpa only [IsRestricted.evalAtHom_apply, SubmonoidClass.coe_pow] using
    map_pow (IsRestricted.evalAtHom R hb) ⟨f, hf⟩ n

end Restricted

/-- Suppose $`f = u \cdot (X^a \cdot \prod^{\mathrm{f}}_{m} g(m))` on the closed disc of radius
{lean}`r`, where {lean}`u` is a unit of the ring of series restricted at {lean}`r` and {lean}`g` is
a finitely supported family of polynomials. Then in any complete ultrametric normed domain {lean}`A`
over {lean}`R`, for every $`x : A` with $`\|x\| \le r`, {lean}`f.evalAt x = 0` iff
$`(x = 0 \land 0 < a)` or {lean}`x` is a root of some factor $`g(m)` ($`m \in`
{name}`Function.mulSupport` $`g`). -/
theorem evalAt_eq_zero_iff_of_isUnit_X_pow_mul_finprod_eq {R A ι : Type*} [NormedCommRing R]
    [IsUltrametricDist R] [NormedCommRing A] [IsDomain A] [Algebra R A] [IsBoundedSMul R A]
    [IsUltrametricDist A] [CompleteSpace A] {f : R⟦X⟧} {r : ℝ}
    {u : IsRestricted.subring (R := R) r} (hu : IsUnit u) {a : ℕ} {g : ι → Polynomial R}
    (hfin : (Function.mulSupport g).Finite)
    (hmul : (u : R⟦X⟧) * (((Polynomial.X ^ a * ∏ᶠ m, g m : Polynomial R) : R⟦X⟧)) = f)
    {x : A} (hx : ‖x‖ ≤ r) :
    f.evalAt x = 0 ↔
      (x = 0 ∧ 0 < a) ∨ ∃ m ∈ Function.mulSupport g, Polynomial.aeval x (g m) = 0 := by
  have hu_eval : IsUnit ((u : R⟦X⟧).evalAt x) := by
    simpa using hu.map (IsRestricted.evalAtHom R hx)
  rw [← hmul, finprod_eq_prod g hfin,
    IsRestricted.evalAt_mul u.property (TauCeti.PowerSeries.isRestricted_polynomial _) hx,
    evalAt_coe, hu_eval.mul_right_eq_zero, map_mul, map_pow, Polynomial.aeval_X,
    map_prod (Polynomial.aeval (R := R) x), mul_eq_zero, pow_eq_zero_iff', Finset.prod_eq_zero_iff]
  refine or_congr ⟨fun ⟨hx0, ha0⟩ => ⟨hx0, Nat.pos_of_ne_zero ha0⟩,
    fun ⟨hx0, ha0⟩ => ⟨hx0, ha0.ne'⟩⟩ ?_
  simp only [Set.Finite.mem_toFinset]

end PowerSeries

section

open PowerSeries PowerSeries.IsRestricted

variable {ι : Type*} {c : ℝ} {R A : Type*} [NormedCommRing R] [NormedCommRing A] [Algebra R A]
  [IsBoundedSMul R A] [IsUltrametricDist R] [IsUltrametricDist A] [CompleteSpace A]

/-- Evaluation on the closed disc commutes with polynomial substitution
in restricted series, including evaluation in a complete extension. -/
theorem TauCeti.PowerSeries.IsRestricted.evalAt_aeval {x : A} (hx : ‖x‖ ≤ c)
    (F : ι → IsRestricted.subring (R := R) c) (p : MvPolynomial ι R) :
    (MvPolynomial.aeval F p : PowerSeries R).evalAt x =
      MvPolynomial.aeval (fun i ↦ (F i : PowerSeries R).evalAt x) p := by
  have he : (evalAtHom R hx).comp (algebraMap R (IsRestricted.subring (R := R) c)) =
      algebraMap R A := by
    ext a
    simp [evalAtHom_apply, evalAt_C]
  rw [← evalAtHom_apply hx, MvPolynomial.map_aeval, he, MvPolynomial.aeval_eq_eval₂Hom]
  simp only [evalAtHom_apply]

end
