/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.Algebra.Ring.Regular
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.Tactic.LinearCombination
import scripts.DocRoles

set_option doc.verso true

/-!
# Complements on power series

Mathlib's {name}`PowerSeries.constantCoeff` is the constant coefficient $`S[\![X]\!] \to S` as a
ring homomorphism. This file records it as a homomorphism of $`A`-algebras for any commutative
semiring $`A` over which $`S` is an algebra: evaluation at $`X = 0`. It also records how a change of
coefficients {name}`PowerSeries.map` of $`f` acts on the constant coefficient.

## Main definitions

* {forward}`PowerSeries.coeffZ` applied to $`f` and $`k`: the coefficient of $`f` at an integer
  index, zero at negative indices.
* {forward}`PowerSeries.lowerConvolution`: the strictly lower part of a Cauchy product coefficient.
* {forward}`PowerSeries.constantCoeffAlgHom` over $`A`: the constant coefficient
  $`S[\![X]\!] \to S`, as an $`A`-algebra homomorphism.

## Main results

* {forward}`Polynomial.coe_mul_sub_mul_coe_mul`: a common polynomial factor scales the residual
  $`a - f \cdot b` by that factor.
* {forward}`PowerSeries.coeff_mul_coe_eq_sum_coeffZ`: the coefficients of $`f \cdot q` for a
  polynomial $`q` of degree at most $`n` in terms of {forward (full := PowerSeries.coeffZ)}`coeffZ`.
* {forward}`TauCeti.surjective_sum_mul_map_of_surjective_constantCoeff` lifts solvability of
  a finite sum of coefficient maps from the constant coefficient to the full power series.
* {forward}`TauCeti.eq_of_eq_add_C_mul_X_pow_mul`: for $`d > 0`, the equation $`D = B + a X^d D` has
  at most one solution $`D`.
* {forward}`PowerSeries.constantCoeffAlgHom_comp_toAlgHom`: evaluation at $`X = 0` is a retraction
  of the inclusion of constants.
* {forward}`PowerSeries.constantCoeff_map`: a change of coefficients {name}`PowerSeries.map` of $`f`
  acts on the constant coefficient by $`f`, as {name}`MvPowerSeries.constantCoeff_map` does for
  multivariate power series.
* {forward}`PowerSeries.mk_mul_one_sub_X_eq`: if $`b(d) + a(d + 1) = a(d) + c(d + 1)` for all
  integers $`d` and $`a`, $`b` vanish at $`d_0 - 1`, then the series of $`a`, $`b`, $`c` from degree
  $`d_0` satisfy $`(1 - X) H_a = H_c - X H_b`.
* {forward}`PowerSeries.instCharZero`: power series over a semiring of characteristic zero have
  characteristic zero.
* {forward}`PowerSeries.coeff_mul_of_ne_zero`: for $`k \ne 0`, the $`X^k`-coefficient of
  $`f \cdot g` is $`f_0 \cdot g_k + f_k \cdot g_0 + \Sigma_{0 < i < k}(f_i) \cdot g_{k - i}`.
* {forward}`PowerSeries.coeff_succ_mul_eq_add_sum`: the $`X^{n+1}`-coefficient of $`f \cdot g` is
  $`f_0 \cdot g_{n+1} + \Sigma_{j \le n}(f_{n+1-j}) \cdot g_j`.
* {forward}`PowerSeries.coeff_mul_eq_coeff_zero_mul_add_lowerConvolution`: every product coefficient
  is its constant first-factor term plus the strictly lower convolution, over any semiring.
* {forward}`PowerSeries.coeff_mul_mk_of_apply_zero`: the coefficients of
  $`f \cdot \operatorname{mk}(g)` when $`g(0) = 0`.
* {forward}`PowerSeries.mk_add`, {forward}`PowerSeries.C_mul_mk`: {name}`PowerSeries.mk` is additive
  and commutes with multiplication by constants.
* {forward}`PowerSeries.exists_degree_lt_coe_eq`: a power series whose coefficients vanish from
  $`d_0` on is a polynomial of degree less than $`d_0`.
* {forward}`PowerSeries.coeff_neg_X_pow_mul`: the $`X^k`-coefficient of $`(-X)^n \cdot f` is
  {forward_lean (ns := PowerSeries)}`(-1) ^ n * coeff (k - n) f` for $`n \le k` and $`0` otherwise.
* {forward}`PowerSeries.not_finite`: over a nontrivial commutative ring $`R`, $`R[\![X]\!]` is not a
  finite $`R`-module.
* {forward}`PowerSeries.algebraMap_polynomial_powerSeries`: {name}`algebraMap` from $`R[X]` to
  $`R[\![X]\!]` is the canonical polynomial-to-power-series coercion.
* {forward}`Polynomial.coeff_coe_eq_zero_of_degree_lt`: a polynomial of degree less than $`s`,
  viewed as a power series, has zero coefficients from $`s` on.
* {forward}`Polynomial.coe_sum`, {forward}`Polynomial.smul_eq_coe_mul`: viewing polynomials as power
  series commutes with finite sums, and a polynomial acts on power series by multiplication.
* {forward}`Polynomial.isRegular_coe_of_ne_zero`: over a ring without zero divisors, a nonzero
  polynomial is a nonzerodivisor in the power series ring.
-/

public section

open scoped PowerSeries

namespace PowerSeries

section CoeffZ

variable {R : Type*} [Semiring R]

/-- The coefficient $`c_k` of the power series {lean}`f` at an integer index, $`0` for $`k < 0`. -/
noncomputable def coeffZ (f : PowerSeries R) (k : ℤ) : R :=
  if k < 0 then 0 else PowerSeries.coeff k.toNat f

/-- The defining formula of {name}`coeffZ`. -/
theorem coeffZ_def (f : PowerSeries R) (k : ℤ) :
    coeffZ f k = if k < 0 then 0 else PowerSeries.coeff k.toNat f := (rfl)

/-- At a natural index {name}`coeffZ` is the coefficient. -/
@[simp high]
theorem coeffZ_natCast (f : PowerSeries R) (k : ℕ) : coeffZ f k = PowerSeries.coeff k f := by
  simp [coeffZ_def]

/-- At a negative index {name}`coeffZ` vanishes. -/
@[simp]
theorem coeffZ_of_neg (f : PowerSeries R) {k : ℤ} (hk : k < 0) : coeffZ f k = 0 := by
  simp [coeffZ_def, hk]

/-- At a nonnegative index {name}`coeffZ` is the coefficient. -/
@[simp]
theorem coeffZ_of_nonneg (f : PowerSeries R) {k : ℤ} (hk : 0 ≤ k) :
    coeffZ f k = PowerSeries.coeff k.toNat f := by
  simp [coeffZ_def, hk]

end CoeffZ

end PowerSeries

namespace TauCeti

open Finset Function

/-- A finite sum of coefficientwise ring endomorphisms with power-series multipliers is
surjective if its reduction on constant coefficients is surjective. -/
theorem surjective_sum_mul_map_of_surjective_constantCoeff {R ι : Type*} [Ring R]
    (s : Finset ι) (a : ι → R⟦X⟧) (τ : ι → R →+* R)
    (hlead : Surjective (fun x => ∑ i ∈ s, PowerSeries.constantCoeff (a i) * τ i x)) :
    Surjective (fun x => ∑ i ∈ s, a i * PowerSeries.map (τ i) x) := by
  classical
  intro b
  let lower (n : ℕ) (c : ℕ → R) : R :=
    ∑ i ∈ s, ∑ j ∈ range n, PowerSeries.coeff (n - j) (a i) * τ i (c j)
  let solve (n : ℕ) (c : ℕ → R) := surjInv hlead (PowerSeries.coeff n b - lower n c)
  let step (n : ℕ) (prev : ∀ j < n, R) : R :=
    solve n (fun j => if h : j < n then prev j h else 0)
  let c : ℕ → R := fun n => Nat.strongRecOn n step
  have hc_step (n : ℕ) : c n = solve n (fun j => if j < n then c j else 0) := by
    simpa only [c, step, dite_eq_ite] using Nat.strongRecOn_eq step n
  have hc (n : ℕ) : ∑ i ∈ s, PowerSeries.constantCoeff (a i) * τ i (c n) =
      PowerSeries.coeff n b - lower n c := by
    rw [hc_step]
    have h : lower n (fun j => if j < n then c j else 0) = lower n c := by
      refine sum_congr rfl fun i _ => sum_congr rfl fun j hj => ?_
      simp [mem_range.mp hj]
    simpa only [solve, h] using
      rightInverse_surjInv hlead (PowerSeries.coeff n b - lower n c)
  refine ⟨PowerSeries.mk c, PowerSeries.ext fun n => ?_⟩
  have hmul (i : ι) :
      PowerSeries.coeff n (a i * PowerSeries.map (τ i) (PowerSeries.mk c)) =
        (∑ j ∈ range n, PowerSeries.coeff (n - j) (a i) * τ i (c j)) +
          PowerSeries.constantCoeff (a i) * τ i (c n) := by
    rw [PowerSeries.coeff_mul, ← Nat.sum_antidiagonal_swap,
      Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ]
    simp [PowerSeries.coeff_zero_eq_constantCoeff]
  simp only [map_sum, hmul, sum_add_distrib, hc, lower]
  abel

/-- For $`d > 0`, a power series $`D` with $`D = B + a X^d D` is determined by {lean}`B`, since the
coefficient of $`X^n` in $`a X^d D` uses only the coefficients of $`D` below $`n`. -/
theorem eq_of_eq_add_C_mul_X_pow_mul {R : Type*} [Semiring R] {B D₁ D₂ : R⟦X⟧} {a : R} {d : ℕ}
    (hd : 0 < d) (h₁ : D₁ = B + PowerSeries.C a * PowerSeries.X ^ d * D₁)
    (h₂ : D₂ = B + PowerSeries.C a * PowerSeries.X ^ d * D₂) : D₁ = D₂ := by
  ext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [h₁, h₂]
    simp only [map_add, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
    split_ifs with hdn
    · rw [ih (n - d) (by omega)]
    · rfl

end TauCeti

namespace PowerSeries

section ConstantCoeff

variable (A : Type*) {S : Type*} [CommSemiring A] [Semiring S] [Algebra A S]

/-- The constant coefficient {lean}`S⟦X⟧ → S`, that is, evaluation at $`X = 0`, as a homomorphism of
{lean}`A`-algebras. -/
noncomputable def constantCoeffAlgHom : S⟦X⟧ →ₐ[A] S where
  toRingHom := constantCoeff
  commutes' a := by rw [RingHom.toFun_eq_coe, algebraMap_apply, constantCoeff_C]

variable {A}

@[simp]
theorem constantCoeffAlgHom_apply (f : S⟦X⟧) : constantCoeffAlgHom A f = constantCoeff f := (rfl)

/-- As a ring homomorphism, {name}`PowerSeries.constantCoeffAlgHom` is
{name}`PowerSeries.constantCoeff`. -/
@[simp]
theorem constantCoeffAlgHom_toRingHom :
    (constantCoeffAlgHom A (S := S) : S⟦X⟧ →+* S) = constantCoeff :=
  (rfl)

/-- Evaluation at $`X = 0` is a retraction of the inclusion of constants. -/
@[simp]
theorem constantCoeffAlgHom_comp_toAlgHom {S : Type*} [CommSemiring S] [Algebra A S] :
    (constantCoeffAlgHom A).comp (IsScalarTower.toAlgHom A S S⟦X⟧) = AlgHom.id A S :=
  AlgHom.ext fun s ↦ by simp

end ConstantCoeff

section Map

variable {R S : Type*} [Semiring R] [Semiring S]

/-- On a single variable, the univariate and multivariate coefficient maps agree. -/
theorem map_eq_mvPowerSeries_map (f : R →+* S) :
    PowerSeries.map f = MvPowerSeries.map (σ := Unit) f := by
  refine RingHom.ext fun φ ↦ PowerSeries.ext fun n ↦ ?_
  exact (PowerSeries.coeff_map f n φ).trans
    (MvPowerSeries.coeff_map f (Finsupp.single () n) φ).symm

/-- A change of coefficients {lean}`map f` acts on the constant coefficient by {lean}`f`. -/
@[simp]
theorem constantCoeff_map (f : R →+* S) (φ : R⟦X⟧) :
    constantCoeff (map f φ) = f (constantCoeff φ) := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply]

/-- Changing coefficients sends multiplication by a scalar to multiplication by its image. -/
@[simp]
theorem map_smul_eq_smul_map (f : R →+* S) (r : R) (φ : R⟦X⟧) :
    map f (r • φ) = f r • map f φ := by
  simp only [smul_eq_C_mul, map_mul, map_C]

end Map

section OneSubX

variable {R : Type*} [CommRing R]

/-- If $`b(d) + a(d + 1) = a(d) + c(d + 1)` for every integer $`d`, and {lean}`a` and {lean}`b`
vanish at $`d_0 - 1`, then the series of {lean}`a`, {lean}`b` and {lean}`c` starting in degree
{lean}`d₀` satisfy $`(1 - X) H_a = H_c - X H_b`. This is the identity of Hilbert series obtained
from exact sequences $`0 \to K_d \to M_d \to M_{d+1} \to C_{d+1} \to 0`. -/
theorem mk_mul_one_sub_X_eq {a b c : ℤ → R} {d₀ : ℤ}
    (h : ∀ d, b d + a (d + 1) = a d + c (d + 1)) (ha : a (d₀ - 1) = 0) (hb : b (d₀ - 1) = 0) :
    mk (fun n : ℕ ↦ a (d₀ + n)) * (1 - X) =
      mk (fun n : ℕ ↦ c (d₀ + n)) - X * mk (fun n : ℕ ↦ b (d₀ + n)) := by
  ext n
  rw [mul_sub, mul_one, map_sub, map_sub]
  rcases n with _ | n
  · have h₀ := h (d₀ - 1)
    rw [sub_add_cancel, ha, hb] at h₀
    simp only [coeff_zero_mul_X, coeff_zero_X_mul, coeff_mk, Nat.cast_zero, add_zero]
    linear_combination h₀
  · have hn := h (d₀ + n)
    simp only [coeff_succ_mul_X, coeff_succ_X_mul, coeff_mk, Nat.cast_succ, ← add_assoc]
    linear_combination hn

end OneSubX

section Coeff

variable {R : Type*} [Semiring R]

/-- Power series over a semiring of characteristic zero have characteristic zero, since the
constant embedding {name}`C` is injective. -/
instance [CharZero R] : CharZero R⟦X⟧ :=
  charZero_of_injective_ringHom C_injective

/-- For $`k \ne 0`, the $`X^k`-coefficient of $`f \cdot g` splits into the two end terms
$`f_0 \cdot g_k` and $`f_k \cdot g_0` and the terms $`f_i \cdot g_{k - i}` with $`0 < i < k`. -/
theorem coeff_mul_of_ne_zero (f g : R⟦X⟧) {k : ℕ} (hk : k ≠ 0) :
    coeff k (f * g) = constantCoeff f * coeff k g + coeff k f * constantCoeff g +
      ∑ i ∈ Finset.Ioo 0 k, coeff i f * coeff (k - i) g := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
    Finset.sum_range_eq_add_Ico _ (Nat.pos_of_ne_zero hk), ← Finset.Ico_add_one_left_eq_Ioo]
  simp [add_right_comm]

/-- The $`X^{n+1}`-coefficient of $`f \cdot g`, with the term $`f_0 \cdot g_{n+1}` of the constant
coefficient of {lean}`f` split off: it is
$`f_0 \cdot g_{n+1} + \Sigma_{j \le n}(f_{n+1-j}) \cdot g_j`. -/
theorem coeff_succ_mul_eq_add_sum (f g : R⟦X⟧) (n : ℕ) :
    coeff (n + 1) (f * g) = coeff 0 f * coeff (n + 1) g +
      ∑ j ∈ Finset.range (n + 1), coeff (n + 1 - j) f * coeff j g := by
  rw [coeff_mul, ← Finset.Nat.sum_antidiagonal_swap]
  simp only [Prod.fst_swap, Prod.snd_swap]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ coeff j f * coeff i g),
    Finset.sum_range_succ, Nat.sub_self, add_comm]

noncomputable section LowerConvolution

/-- The finite part of a Cauchy product whose second coefficient has index strictly below {lean}`n`.
-/
def lowerConvolution (a : R⟦X⟧) (c : ℕ → R) (n : ℕ) : R :=
  ∑ m ∈ Finset.range n, coeff (n - m) a * c m

/-- The range-sum formula defining the strictly lower convolution. -/
theorem lowerConvolution_eq_sum (a : R⟦X⟧) (c : ℕ → R) (n : ℕ) :
    lowerConvolution a c n = ∑ m ∈ Finset.range n, coeff (n - m) a * c m := by
  rfl

/-- The lower convolution depends only on entries of the coefficient sequence below {lean}`n`. -/
theorem lowerConvolution_congr {a : R⟦X⟧} {c d : ℕ → R} {n : ℕ}
    (h : ∀ m < n, c m = d m) : lowerConvolution a c n = lowerConvolution a d n := by
  apply Finset.sum_congr rfl
  intro m hm
  rw [h m (Finset.mem_range.mp hm)]

/-- The lower convolution at index zero is empty. -/
@[simp]
theorem lowerConvolution_zero (a : R⟦X⟧) (c : ℕ → R) : lowerConvolution a c 0 = 0 := by
  simp [lowerConvolution]

/-- At index one the lower convolution has its single possible term. -/
@[simp]
theorem lowerConvolution_one (a : R⟦X⟧) (c : ℕ → R) :
    lowerConvolution a c 1 = coeff 1 a * c 0 := by
  simp [lowerConvolution]

/-- Split a product coefficient into its constant first-factor term and strictly lower terms. -/
theorem coeff_mul_eq_coeff_zero_mul_add_lowerConvolution (a f : R⟦X⟧) (n : ℕ) :
    coeff n (a * f) = coeff 0 a * coeff n f + lowerConvolution a (fun m ↦ coeff m f) n := by
  cases n with
  | zero => simp [lowerConvolution_eq_sum]
  | succ n => simpa only [lowerConvolution_eq_sum] using coeff_succ_mul_eq_add_sum a f n

end LowerConvolution

/-- The coefficients of a product {lean}`f * mk g` with {lean}`g 0 = 0`, indexed by the exponent
$`j` of the factor {lean}`mk g`: the term $`j = 0` of the convolution vanishes. -/
theorem coeff_mul_mk_of_apply_zero {g : ℕ → R} (hg : g 0 = 0) (f : R⟦X⟧) (n : ℕ) :
    coeff n (f * PowerSeries.mk g) = ∑ j ∈ Finset.Icc 1 n, coeff (n - j) f * g j := by
  rw [coeff_mul, ← Finset.Nat.sum_antidiagonal_swap,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.range_eq_Ico,
    Finset.sum_eq_sum_Ico_succ_bot n.succ_pos]
  simp only [Nat.succ_eq_add_one, Finset.Ico_add_one_right_eq_Icc, Prod.swap_prod_mk, coeff_mk,
    hg, mul_zero, zero_add]

/-- A power series whose coefficients vanish from {lean}`d₀` on is a polynomial of degree less than
{lean}`d₀` (the zero polynomial if $`d_0 = 0`). -/
theorem exists_degree_lt_coe_eq (f : R⟦X⟧) {d₀ : ℕ} (h : ∀ d ≥ d₀, coeff d f = 0) :
    ∃ p : Polynomial R, p.degree < d₀ ∧ (p : R⟦X⟧) = f := by
  refine ⟨trunc d₀ f, degree_trunc_lt _ _, ?_⟩
  ext d
  rw [Polynomial.coeff_coe, coeff_trunc]
  split_ifs with hd
  · rfl
  · exact (h d (not_lt.1 hd)).symm

/-- {name}`PowerSeries.mk` is additive in the coefficient sequence. -/
@[simp]
theorem mk_add (f g : ℕ → R) : (mk fun n ↦ f n + g n) = mk f + mk g := by
  ext n
  simp

/-- Multiplying {lean}`mk f` by a constant {lean}`c` multiplies each coefficient on the left by
{lean}`c`. -/
theorem C_mul_mk (c : R) (f : ℕ → R) : C c * mk f = mk fun n ↦ c * f n := by
  ext n
  simp

end Coeff

section CoeffRing

variable {R : Type*} [Ring R]

/-- Coefficient of $`(-X)^n \cdot f` at degree {lean}`k`. -/
theorem coeff_neg_X_pow_mul (k n : ℕ) (f : R⟦X⟧) :
    coeff k ((-X : R⟦X⟧) ^ n * f) = (-1) ^ n * if n ≤ k then coeff (k - n) f else 0 := by
  rw [neg_eq_neg_one_mul, (Commute.one_left (X : R⟦X⟧)).neg_left.mul_pow, mul_assoc,
    ← map_one C, ← map_neg, ← map_pow, coeff_C_mul, coeff_X_pow_mul']

end CoeffRing

/-- Rewriting {name}`algebraMap` from $`R[X]` to $`R[\![X]\!]` as the canonical
polynomial-to-power-series coercion. -/
@[simp]
theorem algebraMap_polynomial_powerSeries {R : Type*} [CommSemiring R] (p : Polynomial R) :
    algebraMap (Polynomial R) R⟦X⟧ p = (p : R⟦X⟧) := by
  simp [PowerSeries.algebraMap_apply']

/-- Over a nontrivial commutative ring {lean}`R`, the power series {lean}`R⟦X⟧` are not finite as an
{lean}`R`-module: the monomials $`X^n` are linearly independent. This is the power-series analogue
of {name}`Polynomial.not_finite`. -/
theorem not_finite {R : Type*} [CommRing R] [Nontrivial R] : ¬ Module.Finite R R⟦X⟧ := fun _ ↦
  Module.Finite.not_linearIndependent_of_infinite _
    ((Polynomial.basisMonomials R).linearIndependent.map'
      (Polynomial.coeToPowerSeries.algHom R).toLinearMap
      (LinearMap.ker_eq_bot.mpr (Polynomial.coe_injective R)))

end PowerSeries

namespace Polynomial

variable {R : Type*} [Semiring R]

/-- A polynomial of degree less than {lean}`s`, viewed as a power series, has zero coefficients from
{lean}`s` on. -/
theorem coeff_coe_eq_zero_of_degree_lt {s : ℕ} {p : Polynomial R} {m : ℕ} (hp : p.degree < s)
    (hm : s ≤ m) : (p : PowerSeries R).coeff m = 0 := by
  rw [coeff_coe]
  exact coeff_eq_zero_of_degree_lt (hp.trans_le (by exact_mod_cast hm))

/-- A finite sum of polynomials, viewed as a power series, is the sum of the polynomials viewed as
power series. -/
@[simp, norm_cast]
theorem coe_sum {ι : Type*} (s : Finset ι) (f : ι → R[X]) :
    ((∑ i ∈ s, f i : R[X]) : R⟦X⟧) = ∑ i ∈ s, (f i : R⟦X⟧) :=
  map_sum coeToPowerSeries.ringHom f s

/-- A polynomial acts on a power series by multiplication with the polynomial viewed as a power
series. -/
@[simp]
theorem smul_eq_coe_mul {R : Type*} [CommSemiring R] (p : R[X]) (φ : R⟦X⟧) :
    p • φ = (p : R⟦X⟧) * φ := by
  rw [Algebra.smul_def, PowerSeries.algebraMap_apply', Algebra.algebraMap_self, PowerSeries.map_id,
    id_eq]

/-- Over a ring without zero divisors, a nonzero polynomial is a nonzerodivisor in the power series
ring. -/
theorem isRegular_coe_of_ne_zero {R : Type*} [Ring R] [NoZeroDivisors R] {p : R[X]} (hp : p ≠ 0) :
    IsRegular (p : R⟦X⟧) :=
  IsRegular.of_ne_zero' (by rwa [Ne, coe_eq_zero_iff])

/-- Multiplying both polynomials by {lean}`c` multiplies the residual $`a - f \cdot b` by {lean}`c`.
-/
theorem coe_mul_sub_mul_coe_mul {S : Type*} [CommRing S] (c a b : S[X]) (f : S⟦X⟧) :
    ((c * a : S[X]) : S⟦X⟧) - f * ((c * b : S[X]) : S⟦X⟧) = c * ((a : S⟦X⟧) - f * b) := by
  rw [coe_mul, coe_mul, mul_left_comm f, mul_sub]

end Polynomial

namespace PowerSeries

variable {R : Type*} [Semiring R]

/-- The coefficient of $`X^k` in $`f \cdot q`, for a polynomial {lean}`q` of degree at most
{lean}`n`, is $`\sum_{l \le n} c_{k-l} q_l`, with $`c_j = 0` for $`j < 0`. -/
theorem coeff_mul_coe_eq_sum_coeffZ {n : ℕ} {q : Polynomial R} (f : PowerSeries R)
    (hq : q.natDegree ≤ n) (k : ℕ) :
    coeff k (f * (q : PowerSeries R)) =
      ∑ l ∈ Finset.range (n + 1), coeffZ f ((k : ℤ) - l) * q.coeff l := by
  conv_lhs => rw [q.as_sum_range' (n + 1) (by omega)]
  rw [Polynomial.coe_sum, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [← Polynomial.C_mul_X_pow_eq_monomial]
  push_cast
  rw [← mul_assoc, coeff_mul_X_pow', coeff_mul_C]
  split_ifs with hl
  · rw [← coeffZ_natCast, Nat.cast_sub hl]
  · rw [coeffZ_of_neg f (by omega), zero_mul]

end PowerSeries
