/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.PowerSeries.Derivative
public import TauCeti.RingTheory.LambdaRing.Binomial
public import TauCeti.RingTheory.LambdaRing.MonoidAlgebra
public import TauCeti.RingTheory.LambdaRing.UniversalPolynomial
import TauCeti.RingTheory.PowerSeries.Binomial.Basic
import TauCeti.RingTheory.PowerSeries.Rescale
import scripts.DocRoles

set_option doc.verso true

/-!
# Adams operations of a pre-λ structure

The Adams operations $`\psi^n`, $`n \ge 1`, of a pre-λ structure are the coefficients of $`-t` times
the logarithmic derivative of the total operation at $`-t`:

```
∑_{n ≥ 1} ψⁿ x tⁿ = -t λ_{-t}'(x) / λ_{-t}(x).
```

Since $`\lambda_t` turns sums into products, its logarithmic derivative turns them into sums, so
every $`\psi^n` is additive, although $`\lambda^n` for $`n \ge 2` in general is not. Comparing
coefficients gives Newton's recurrence

```
ψⁿ x = ∑_{i = 1}^{n - 1} (-1)^(i - 1) λⁱ x ψⁿ⁻ⁱ x + (-1)^(n - 1) n λⁿ x,
```

so $`\psi^n` is an integral polynomial in $`\lambda^1, \ldots, \lambda^n` and no denominator is
inverted: $`\psi^1 x = x`, $`\psi^2 x = x^2 - 2 \lambda^2 x` and
$`\psi^3 x = x^3 - 3 x \lambda^2 x + 3 \lambda^3 x`. Morphisms of pre-λ structures commute with
Adams operations, a line element $`l` has $`\psi^n l = l^n`, and the Adams operations of the
binomial structure are all the identity. In particular Adams operations are not power maps: in
binomial $`\mathbb{Z}`, $`\psi^2 (-1) = -1`, while in the line-monomial structure of
$`\mathbb{Z}[M]` (more generally, of $`A[M]` when $`1` is a line element of $`A`)
$`\psi^2 [m] = [m]^2`.

The series has no constant term, so $`\psi^0` is the zero map here. An Adams operation $`\psi^0` in
the sense of an augmented λ-ring, the augmentation followed by a section, needs that extra data and
is not this zero map.

Newton's recurrence makes $`\psi^n x` the value at $`\lambda^1 x, \lambda^2 x, \ldots` of the
universal Adams polynomial {forward_lean}`TauCeti.lambdaAdamsPoly n`, which expresses the power sum
$`p_n` through the elementary symmetric functions. Since that polynomial is congruent to $`a_1^p`
modulo a prime $`p`, every pre-λ ring satisfies $`\psi^p x \equiv x^p` modulo $`p`. Multiplicativity
and $`\psi^n \circ \psi^m = \psi^{nm}` hold for special λ-rings
({name (scope := "TauCeti.RingTheory.LambdaRing.Special")}`TauCeti.PreLambdaStructure.IsSpecial.adams_mul`,
{name (scope := "TauCeti.RingTheory.LambdaRing.Special")}`TauCeti.PreLambdaStructure.IsSpecial.adams_adams`).

## Main definitions

* {forward}`TauCeti.PreLambdaStructure.adamsSeries`: the generating series
  $`\psi_t x = \sum_n \psi^n x \, t^n`.
* {forward}`TauCeti.PreLambdaStructure.adams`: the $`n`th Adams operation $`\psi^n`, as an additive
  map.

## Main results

* {forward}`TauCeti.PreLambdaStructure.rescale_totalSeries_mul_adamsSeries`: the generating-series
  identity $`\lambda_{-t}(x) \psi_t(x) = -t \lambda_{-t}'(x)`, which characterizes $`\psi_t`
  ({forward}`TauCeti.PreLambdaStructure.eq_adamsSeries_iff`).
* {forward}`TauCeti.PreLambdaStructure.adamsSeries_add`: the Adams series is additive.
* {forward}`TauCeti.PreLambdaStructure.sum_antidiagonal_lambda_mul_adams`: Newton's identity
  $`\sum_{i + j = n} (-1)^i \lambda^i x \, \psi^j x = (-1)^{n + 1} n \lambda^n x`.
* {forward}`TauCeti.PreLambdaStructure.adams_eq_sum`: Newton's recurrence for $`\psi^n`.
* {forward}`TauCeti.PreLambdaStructure.adams_one`, {forward}`TauCeti.PreLambdaStructure.adams_two`,
  {forward}`TauCeti.PreLambdaStructure.adams_three`: the first three Adams operations.
* {forward}`TauCeti.PreLambdaStructure.adams_eq_aeval_lambdaAdamsPoly`:
  $`\psi^n x = N_n(\lambda^1 x, \lambda^2 x, \ldots)`.
* {forward}`TauCeti.PreLambdaStructure.natCast_dvd_adams_sub_pow`: $`\psi^p x \equiv x^p` modulo a
  prime $`p`.
* {forward}`TauCeti.PreLambdaHom.map_adams`: morphisms of pre-λ structures commute with Adams
  operations.
* {forward}`TauCeti.PreLambdaStructure.IsLine.adams_eq_pow`: $`\psi^n l = l^n` for a line element
  $`l` and $`n \ge 1`.
* {forward}`TauCeti.PreLambdaStructure.binomial_adamsSeries`,
  {forward}`TauCeti.PreLambdaStructure.binomial_adams_apply`: the binomial Adams series is
  $`\sum_{n \ge 1} x t^n`, so the binomial Adams operations are the identity.
* {forward}`TauCeti.PreLambdaStructure.lineMonomial_adams_single`: in the line-monomial structure on
  $`A[M]`, $`\psi^n (a [m]) = \psi^n(a) [m^n]`.
* {forward}`TauCeti.PreLambdaStructure.lineMonomial_adams`: in the line-monomial structure on
  $`\mathbb{Z}[M]`, $`\psi^n (\sum c_m [m]) = \sum c_m [m]^n` for $`n \ge 1`.

## References

* C. A. Weibel, _The K-book_, §II.4, pp. 93–94, and Exercises II.4.6–4.7.
-/

public noncomputable section

open PowerSeries Finset

namespace TauCeti

namespace PreLambdaStructure

variable {R : Type*} [CommRing R]
variable (Λ : PreLambdaStructure R)

/-! ### The Adams series -/

/-- The coefficients of the total operation at $`-t` are $`(-1)^n \lambda^n x`. -/
theorem coeff_rescale_totalSeries (n : ℕ) (x : R) :
    coeff n (rescale (-1) (Λ.totalSeries x)) = (-1) ^ n * Λ.lambda n x := by
  rw [coeff_rescale, coeff_totalSeries]

/-- The total operation at $`-t` is a unit of {lean}`R⟦X⟧`. -/
theorem isUnit_rescale_totalSeries (x : R) : IsUnit (rescale (-1) (Λ.totalSeries x)) :=
  (Λ.isUnit_totalSeries x).map _

/-- The coefficients of $`-t \lambda_{-t}'(x)`: the coefficient of $`t^n` is
$`(-1)^{n + 1} n \lambda^n x`. -/
theorem coeff_neg_X_mul_derivative_rescale_totalSeries (n : ℕ) (x : R) :
    coeff n (-(X * d⁄dX (rescale (-1) (Λ.totalSeries x)))) = (-1) ^ (n + 1) * n * Λ.lambda n x := by
  rw [map_neg, coeff_X_mul_derivative, coeff_rescale_totalSeries]
  ring

/-- The *Adams series* $`\psi_t x = -t \lambda_{-t}'(x) / \lambda_{-t}(x)`, the generating series of
the Adams operations: minus {name}`PowerSeries.xLogDeriv` of the unit $`\lambda_{-t}(x)`. -/
def adamsSeries (x : R) : R⟦X⟧ :=
  -(xLogDeriv (Λ.isUnit_rescale_totalSeries x).unit).toAdd

/-- The *generating-series identity* of the Adams operations:
$`\lambda_{-t}(x) \psi_t(x) = -t \lambda_{-t}'(x)`. -/
theorem rescale_totalSeries_mul_adamsSeries (x : R) :
    rescale (-1) (Λ.totalSeries x) * Λ.adamsSeries x =
      -(X * d⁄dX (rescale (-1) (Λ.totalSeries x))) := by
  rw [adamsSeries, toAdd_xLogDeriv, IsUnit.unit_spec, mul_neg, mul_comm, mul_assoc,
    IsUnit.val_inv_mul, mul_one]

/-- The generating-series identity characterizes the Adams series, since $`\lambda_{-t}(x)` is a
unit. -/
theorem eq_adamsSeries_iff {x : R} {φ : R⟦X⟧} :
    φ = Λ.adamsSeries x ↔
      rescale (-1) (Λ.totalSeries x) * φ = -(X * d⁄dX (rescale (-1) (Λ.totalSeries x))) := by
  refine ⟨fun h => h ▸ Λ.rescale_totalSeries_mul_adamsSeries x, fun h => ?_⟩
  exact (Λ.isUnit_rescale_totalSeries x).mul_left_cancel
    (h.trans (Λ.rescale_totalSeries_mul_adamsSeries x).symm)

/-- The Adams series is additive. -/
theorem adamsSeries_add (x y : R) :
    Λ.adamsSeries (x + y) = Λ.adamsSeries x + Λ.adamsSeries y := by
  have h : (Λ.isUnit_rescale_totalSeries (x + y)).unit =
      (Λ.isUnit_rescale_totalSeries x).unit * (Λ.isUnit_rescale_totalSeries y).unit :=
    Units.ext (by simp only [IsUnit.unit_spec, Units.val_mul, totalSeries_add, map_mul])
  rw [adamsSeries, adamsSeries, adamsSeries, h, map_mul, toAdd_mul, neg_add]

@[simp]
theorem adamsSeries_zero : Λ.adamsSeries 0 = 0 := by
  simpa using Λ.adamsSeries_add 0 0

/-- The Adams series has no constant term. -/
@[simp]
theorem constantCoeff_adamsSeries (x : R) : constantCoeff (Λ.adamsSeries x) = 0 := by
  simp [adamsSeries]

/-! ### Adams operations -/

/-- The {lean}`n`th *Adams operation* $`\psi^n`, the {lean}`n`th coefficient of the Adams series. It
is additive. For $`n = 0` it is the zero map, since the Adams series has no constant term. -/
def adams (n : ℕ) : R →+ R where
  toFun x := coeff n (Λ.adamsSeries x)
  map_zero' := by simp
  map_add' x y := by simp [adamsSeries_add]

theorem adams_apply (n : ℕ) (x : R) : Λ.adams n x = coeff n (Λ.adamsSeries x) :=
  (rfl)

@[simp]
theorem coeff_adamsSeries (n : ℕ) (x : R) : coeff n (Λ.adamsSeries x) = Λ.adams n x :=
  (rfl)

theorem adamsSeries_eq_mk (x : R) : Λ.adamsSeries x = PowerSeries.mk fun n => Λ.adams n x := by
  ext n
  simp

@[simp]
theorem adams_zero : Λ.adams 0 = 0 := by
  ext x
  rw [adams_apply, coeff_zero_eq_constantCoeff_apply, constantCoeff_adamsSeries,
    AddMonoidHom.zero_apply]

/-- *Newton's identity* for the Adams operations:
$`\sum_{i + j = n} (-1)^i \lambda^i x \, \psi^j x = (-1)^{n + 1} n \lambda^n x`. It is the
coefficient of $`t^n` in the generating-series identity. -/
theorem sum_antidiagonal_lambda_mul_adams (n : ℕ) (x : R) :
    ∑ p ∈ antidiagonal n, (-1) ^ p.1 * Λ.lambda p.1 x * Λ.adams p.2 x =
      (-1) ^ (n + 1) * n * Λ.lambda n x := by
  have h := congrArg (coeff n) (Λ.rescale_totalSeries_mul_adamsSeries x)
  simpa only [coeff_mul, coeff_neg_X_mul_derivative_rescale_totalSeries, coeff_rescale_totalSeries,
    coeff_adamsSeries] using h

/-- *Newton's recurrence* for the Adams operations:
$`\psi^n x = \sum_{0 < i < n} (-1)^{i + 1} \lambda^i x \, \psi^{n - i} x + (-1)^{n + 1} n \lambda^n x`.
In particular $`\psi^n` is an integral polynomial in $`\lambda^1 x, \ldots, \lambda^n x`. -/
theorem adams_eq_sum (n : ℕ) (x : R) :
    Λ.adams n x = ∑ i ∈ Ico 1 n, (-1) ^ (i + 1) * Λ.lambda i x * Λ.adams (n - i) x +
      (-1) ^ (n + 1) * n * Λ.lambda n x := by
  rcases n with _ | n
  · simp
  have h := Λ.sum_antidiagonal_lambda_mul_adams (n + 1) x
  rw [Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => (-1) ^ i * Λ.lambda i x * Λ.adams j x), sum_range_succ, sum_range_succ'] at h
  rw [sum_Ico_eq_sum_range, ← h]
  simp [add_comm 1, pow_succ]

@[simp]
theorem adams_one : Λ.adams 1 = AddMonoidHom.id R := by
  ext x
  rw [adams_eq_sum]
  simp

/-- $`\psi^2 x = x^2 - 2 \lambda^2 x`. -/
theorem adams_two (x : R) : Λ.adams 2 x = x ^ 2 - 2 * Λ.lambda 2 x := by
  rw [adams_eq_sum, Nat.Ico_succ_singleton]
  simp only [sum_singleton, lambda_one, Nat.reduceSub, adams_one, AddMonoidHom.id_apply]
  ring

/-- $`\psi^3 x = x^3 - 3 x \lambda^2 x + 3 \lambda^3 x`. -/
theorem adams_three (x : R) :
    Λ.adams 3 x = x ^ 3 - 3 * x * Λ.lambda 2 x + 3 * Λ.lambda 3 x := by
  rw [adams_eq_sum, show Ico 1 3 = {1, 2} by decide, sum_pair (by decide)]
  simp only [lambda_one, Nat.reduceSub, adams_one, AddMonoidHom.id_apply, adams_two]
  ring

/-! ### The universal Adams polynomials -/

/-- *The Adams operations are the universal Adams polynomials in the λ-operations*:
$`\psi^n x = N_n(\lambda^1 x, \lambda^2 x, \ldots)` for {lean}`TauCeti.lambdaAdamsPoly n`. -/
theorem adams_eq_aeval_lambdaAdamsPoly (n : ℕ) (x : R) :
    Λ.adams n x = MvPolynomial.aeval (fun r => Λ.lambda (r + 1) x) (lambdaAdamsPoly n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    rw [adams_eq_sum, lambdaAdamsPoly_eq_sum, map_add, map_sum]
    simp only [map_mul, map_pow, map_neg, map_one, map_natCast, MvPolynomial.aeval_X,
      Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hn)]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    obtain ⟨hi1, hin⟩ := mem_Ico.mp hi
    rw [ih (n - i) (Nat.sub_lt_self hi1 hin.le), Nat.sub_add_cancel hi1]

/-- *The Adams operation at a prime lifts the Frobenius*: $`\psi^p x \equiv x^p` modulo {lean}`p`.
This holds in every pre-λ ring, since $`\psi^p x - x^p` is an integer polynomial in
$`\lambda^1 x, \ldots, \lambda^p x` whose coefficients are divisible by {lean}`p`
({name}`TauCeti.natCast_dvd_lambdaAdamsPoly_sub_X_pow`). -/
theorem natCast_dvd_adams_sub_pow {p : ℕ} (hp : p.Prime) (x : R) :
    (p : R) ∣ Λ.adams p x - x ^ p := by
  have h := map_dvd (MvPolynomial.aeval fun r => Λ.lambda (r + 1) x)
    (natCast_dvd_lambdaAdamsPoly_sub_X_pow hp)
  rwa [map_natCast, map_sub, map_pow, MvPolynomial.aeval_X, lambda_one,
    ← adams_eq_aeval_lambdaAdamsPoly] at h

/-! ### Line elements -/

/-- A line element {lean}`l` has Adams operations $`\psi^n l = l^n` for $`n \ge 1`. -/
theorem IsLine.adams_eq_pow {Λ : PreLambdaStructure R} {l : R} (h : Λ.IsLine l) {n : ℕ}
    (hn : n ≠ 0) :
    Λ.adams n l = l ^ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | _ | n
    · exact absurd rfl hn
    · simp
    rw [adams_eq_sum, h.lambda_eq_zero (by omega), mul_zero, add_zero,
      sum_eq_single_of_mem 1 (by simp)]
    · rw [Nat.add_sub_cancel, ih (n + 1) (by omega) (by omega), lambda_one]
      ring
    · intro i hi hi1
      rw [h.lambda_eq_zero (by simp at hi; omega), mul_zero, zero_mul]

end PreLambdaStructure

/-! ### Naturality -/

namespace PreLambdaHom

variable {R S : Type*} [CommRing R] [CommRing S]
variable {Λ : PreLambdaStructure R} {Λ' : PreLambdaStructure S}

/-- A morphism of pre-λ structures carries the Adams series of {lean}`x` to that of its image. -/
theorem map_adamsSeries (f : PreLambdaHom Λ Λ') (x : R) :
    PowerSeries.map (f : R →+* S) (Λ.adamsSeries x) = Λ'.adamsSeries (f x) := by
  have hrescale : PowerSeries.map (f : R →+* S) (rescale (-1) (Λ.totalSeries x)) =
      rescale (-1) (Λ'.totalSeries (f x)) := by
    rw [← map_totalSeries, ← rescale_map, map_neg, map_one]
  rw [Λ'.eq_adamsSeries_iff, ← hrescale, ← map_mul, Λ.rescale_totalSeries_mul_adamsSeries,
    map_neg, map_mul, map_X, ← derivative_map]

/-- *Morphisms of pre-λ structures commute with Adams operations.* -/
@[simp]
theorem map_adams (f : PreLambdaHom Λ Λ') (n : ℕ) (x : R) :
    f (Λ.adams n x) = Λ'.adams n (f x) := by
  simpa using congrArg (coeff n) (f.map_adamsSeries x)

end PreLambdaHom

/-! ### The binomial and line-monomial structures -/

namespace PreLambdaStructure

section Binomial

variable {R : Type*} [CommRing R] [BinomialRing R]

/-- The binomial Adams series is $`\sum_{n \ge 1} x t^n`. -/
theorem binomial_adamsSeries (x : R) :
    (binomial R).adamsSeries x = PowerSeries.mk fun k => if k = 0 then 0 else x := by
  -- Rescale the differential equation `(1 + X) (1 + X)^x' = x (1 + X)^x` of `λ_t(x)` to `-t`,
  -- and cancel the unit `1 - X`.
  have h := congrArg (fun φ => rescale (-1 : R) (X * φ))
    (one_add_X_mul_derivative_binomialSeries (A := R) x)
  rw [mul_left_comm, map_mul, rescale_X_mul_derivative] at h
  simp only [map_add, map_one, rescale_X, smul_eq_C_mul, map_mul, rescale_C, map_neg,
    neg_one_mul] at h
  have hφ : (1 - X) * (PowerSeries.mk fun k => if k = 0 then (0 : R) else x) = C x * X := by
    ext k
    rcases k with _ | _ | k <;> simp [sub_mul, coeff_succ_X_mul, coeff_X]
  rw [eq_comm, eq_adamsSeries_iff, totalSeries_binomial]
  refine (isUnit_iff_constantCoeff.mpr (by simp) : IsUnit (1 - X : R⟦X⟧)).mul_left_cancel ?_
  rw [mul_left_comm, hφ]
  linear_combination h

/-- *The binomial Adams operations are the identity*: $`\psi^n x = x` for $`n \ge 1`. -/
@[simp]
theorem binomial_adams_apply {n : ℕ} (hn : n ≠ 0) (x : R) : (binomial R).adams n x = x := by
  rw [adams_apply, binomial_adamsSeries, coeff_mk]
  simp [hn]

end Binomial

/-- The Adams series, in the line-monomial structure, of a coefficient {lean}`a` placed at a
monomial $`[m]` is the Adams series of {lean}`a` with $`t` rescaled by $`[m]`. -/
theorem adamsSeries_lineMonomial_single {A M : Type*} [CommRing A] [CommMonoid M]
    {Λ : PreLambdaStructure A} (m : M) (a : A) :
    (lineMonomial Λ M).adamsSeries (MonoidAlgebra.single m a) =
      rescale (MonoidAlgebra.of A M m)
        (PowerSeries.map MonoidAlgebra.singleOneRingHom (Λ.adamsSeries a)) := by
  -- Rescaling `t` by `[m]` commutes with `t ↦ -t` and with the derivation `t d/dt`.
  have h : rescale (-1) ((lineMonomial Λ M).totalSeries (MonoidAlgebra.single m a)) =
      rescale (MonoidAlgebra.of A M m)
        (PowerSeries.map MonoidAlgebra.singleOneRingHom (rescale (-1) (Λ.totalSeries a))) := by
    rw [totalSeries_lineMonomial_single, rescale_rescale, mul_comm, ← rescale_rescale,
      ← rescale_map, map_neg, map_one]
  rw [eq_comm, eq_adamsSeries_iff, h, ← map_mul, ← map_mul, rescale_totalSeries_mul_adamsSeries]
  simp only [map_neg, map_mul (PowerSeries.map _), map_X, ← derivative_map,
    rescale_X_mul_derivative]

/-- In the line-monomial structure on $`A[M]`, $`\psi^n (a [m]) = \psi^n(a) [m^n]`. -/
@[simp]
theorem lineMonomial_adams_single {A M : Type*} [CommRing A] [CommMonoid M]
    {Λ : PreLambdaStructure A} (n : ℕ) (m : M) (a : A) :
    (lineMonomial Λ M).adams n (MonoidAlgebra.single m a) =
      MonoidAlgebra.single (m ^ n) (Λ.adams n a) := by
  rw [adams_apply, adamsSeries_lineMonomial_single, coeff_rescale]
  simp [MonoidAlgebra.of_apply, MonoidAlgebra.single_pow]

/-- In the line-monomial structure on $`\mathbb{Z}[M]`, $`\psi^n (\sum c_m [m]) = \sum c_m [m]^n`
for $`n \ge 1`.
-/
theorem lineMonomial_adams {M : Type*} [CommMonoid M] {n : ℕ} (hn : n ≠ 0)
    (x : MonoidAlgebra ℤ M) :
    (lineMonomial (binomial ℤ) M).adams n x =
      ∑ m ∈ x.coeff.support, x.coeff m • MonoidAlgebra.of ℤ M m ^ n := by
  conv_lhs => rw [← MonoidAlgebra.sum_coeff_single x, Finsupp.sum]
  refine (map_sum _ _ _).trans (sum_congr rfl fun m _ => ?_)
  rw [lineMonomial_adams_single, binomial_adams_apply hn]
  simp [MonoidAlgebra.of_apply, MonoidAlgebra.single_pow]

/-- In the line-monomial structure on a monoid algebra over a ring in which $`1` is a line element,
$`\psi^n [m] = [m^n]` for $`n \ge 1`. -/
theorem lineMonomial_adams_of {A M : Type*} [CommRing A] [CommMonoid M] {Λ : PreLambdaStructure A}
    (h : Λ.IsLine 1) {n : ℕ} (hn : n ≠ 0) (m : M) :
    (lineMonomial Λ M).adams n (MonoidAlgebra.of A M m) = MonoidAlgebra.of A M (m ^ n) := by
  rw [MonoidAlgebra.of_apply, lineMonomial_adams_single, h.adams_eq_pow hn, one_pow,
    MonoidAlgebra.of_apply]

end PreLambdaStructure

end TauCeti
