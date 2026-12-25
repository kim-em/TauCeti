/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.AddChar
public import Mathlib.NumberTheory.Padics.MahlerBasis
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Topology.ContinuousMap.Polynomial
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Discrete
import Mathlib.RingTheory.PowerSeries.Binomial
import TauCeti.Data.Nat.Choose.Sum
import TauCeti.RingTheory.PowerSeries.Order
import scripts.DocRoles

set_option doc.verso true

/-!
# The Mahler basis on the p-adic integers

This file records identities for Mathlib's Mahler basis functions on $`\mathbb{Z}_p` and for
Mathlib's Mahler isometry {name}`PadicInt.mahlerEquiv`, the $`\mathbb{Z}_p`-linear isometric
equivalence $`C(\mathbb{Z}_p, E) \simeq C_0(\mathbb{N}, E)` (for each $`E`), which sends a
continuous function to its sequence of Mahler coefficients $`\Delta^n f (0)`.

Mathlib states Mahler's theorem as a $`\mathbb{Z}_p`-linear isometry. Since the forward differences
commute with every scalar action on the coefficient module, the isometry is linear over any
additional scalars $`S` acting on $`E`; this scalar-linear refinement is
{forward}`PadicInt.mahlerLinearIsometryEquiv` applied to $`S` and $`E`. It is what turns Mahler's
theorem into a statement about $`S`-linear functionals, for instance measures with values in a
$`\mathbb{Z}_p`-algebra $`S = E`.

## Main results

* {forward}`TauCeti.id_mul_mahler`: multiplication by the coordinate function satisfies
  $`x \cdot \operatorname{mahler}(n) = (n + 1) \cdot \operatorname{mahler}(n + 1) + n \cdot \operatorname{mahler}(n)`.
* {forward}`TauCeti.factorial_smul_mahler`: $`n! \cdot \operatorname{mahler}(n)` is the descending
  Pochhammer polynomial $`x (x - 1) \cdots (x - n + 1)`.
* {forward}`PadicInt.mahlerEquiv_smul`: the Mahler coefficients commute with scalar actions.
* {forward}`PadicInt.mahlerLinearIsometryEquiv`: Mahler's isometry as an $`S`-linear isometric
  equivalence.
* {forward}`PadicInt.mahlerEquiv_symm_single`: the Mahler series of a coordinate vector
  $`\operatorname{single}(n, a)` is the Mahler term $`x \mapsto \binom{x}{n} \cdot a`.
* {forward}`PadicInt.mahlerTerm_eq_smul`: over a normed ring with a $`\mathbb{Z}_p`-action commuting
  with left multiplication, the Mahler term with coefficient $`a` is $`a` times
  $`\operatorname{mahler}(n) \cdot 1`.
* {forward}`PadicInt.mahler_natCast_mul`: for $`m : \mathbb{N}`, the Mahler function
  $`\binom{m x}{n}` is the integral combination of the $`\binom{x}{k}`, $`k \le n`, with
  coefficients those of $`((1 + T)^m - 1)^k` at $`T^n`.
* {forward}`PadicInt.mahlerEquiv_eq_pow_of_coe_eq_addChar`: the Mahler coefficients of the
  character $`\chi_t(x) = (1 + t)^x` are the powers $`t^n`.
* {forward}`PadicInt.mahlerEquiv_eq_choose_smul_of_coe_eq_mahler_smul`: the Mahler coefficients of
  $`x \mapsto \binom{x}{n} \cdot (1 + t)^x` are $`\binom{m}{n} \cdot (1 + t)^n t^{m - n}`.
-/

public section

variable {p : ℕ} [Fact p.Prime]

namespace TauCeti

/-- The Mahler recurrence
$`x \cdot \binom{x}{n} = (n + 1) \cdot \binom{x}{n + 1} + n \cdot \binom{x}{n}`. -/
theorem id_mul_mahler (n : ℕ) :
    ContinuousMap.id ℤ_[p] * mahler n = (n + 1) • mahler (n + 1) + n • mahler n := by
  refine ContinuousMap.ext fun x => ?_
  simp only [mul_apply, add_apply, smul_apply,
    ContinuousMap.id_apply, mahler_apply]
  have hrec := _root_.Ring.choose_smul_choose x (n := n + 1) (k := n) (Nat.le_succ n)
  simp only [Nat.choose_succ_self_right, _root_.Ring.choose_one_right,
    Nat.add_sub_cancel_left] at hrec
  rw [hrec, nsmul_eq_mul]
  ring

/-- {lean}`n.factorial` times the Mahler function $`\binom{x}{n}` is the descending Pochhammer
polynomial $`x (x - 1) \cdots (x - n + 1)`. -/
theorem factorial_smul_mahler (n : ℕ) :
    n.factorial • mahler n = (descPochhammer ℤ_[p] n).toContinuousMap := by
  refine ContinuousMap.ext fun x => ?_
  rw [smul_apply, mahler_apply, ← Ring.descPochhammer_eq_factorial_smul_choose]
  simp [← Polynomial.aeval_eq_smeval, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map,
    descPochhammer_map]

end TauCeti

namespace PadicInt

open ZeroAtInftyContinuousMap
open scoped ZeroAtInfty

section Module

variable {E : Type*} [NormedAddCommGroup E] [Module ℤ_[p] E] [IsBoundedSMul ℤ_[p] E]
  [IsUltrametricDist E] [CompleteSpace E]

/-- The Mahler coefficients of $`c \cdot f` are {lean}`c` times those of {lean}`f`, for every scalar
action on the coefficient module, since the forward differences commute with it. -/
theorem mahlerEquiv_smul {S : Type*} [Monoid S] [DistribMulAction S E] [ContinuousConstSMul S E]
    (c : S) (f : C(ℤ_[p], E)) : mahlerEquiv E (c • f) = c • mahlerEquiv E f := by
  ext n
  simp [mahlerEquiv_apply]

end Module

/-- *Mahler's theorem, scalar-linear form.* Mathlib's Mahler isometry
{lean}`mahlerEquiv E : C(ℤ_[p], E) ≃ₗᵢ[ℤ_[p]] C₀(ℕ, E)` is linear over any semiring {lean}`S` acting
on the coefficient module {lean}`E`. -/
noncomputable def mahlerLinearIsometryEquiv (S E : Type*) [Semiring S] [NormedAddCommGroup E]
    [Module ℤ_[p] E] [IsBoundedSMul ℤ_[p] E] [IsUltrametricDist E] [CompleteSpace E] [Module S E]
    [ContinuousConstSMul S E] : C(ℤ_[p], E) ≃ₗᵢ[S] C₀(ℕ, E) where
  toFun := mahlerEquiv E
  invFun := (mahlerEquiv E).symm
  map_add' := map_add (mahlerEquiv E)
  map_smul' := mahlerEquiv_smul
  left_inv := (mahlerEquiv E).symm_apply_apply
  right_inv := (mahlerEquiv E).apply_symm_apply
  norm_map' := (mahlerEquiv E).norm_map

section Module

variable {E : Type*} [NormedAddCommGroup E] [Module ℤ_[p] E] [IsBoundedSMul ℤ_[p] E]
  [IsUltrametricDist E] [CompleteSpace E]
  (S : Type*) [Semiring S] [Module S E] [ContinuousConstSMul S E]

@[simp]
theorem coe_mahlerLinearIsometryEquiv :
    ⇑(mahlerLinearIsometryEquiv S E) = mahlerEquiv (p := p) E :=
  (rfl)

@[simp]
theorem coe_mahlerLinearIsometryEquiv_symm :
    ⇑(mahlerLinearIsometryEquiv S E).symm = (mahlerEquiv (p := p) E).symm :=
  (rfl)

end Module

section Module

variable {E : Type*} [NormedAddCommGroup E] [Module ℤ_[p] E] [IsBoundedSMul ℤ_[p] E]
  [IsUltrametricDist E] [CompleteSpace E]

/-- The Mahler series of the coordinate vector {lean}`single n a` is the single Mahler term
$`x \mapsto \binom{x}{n} \cdot a`. -/
@[simp]
theorem mahlerEquiv_symm_single (n : ℕ) (a : E) :
    (mahlerEquiv (p := p) E).symm (single n a) = mahlerTerm a n := by
  rw [mahlerEquiv_symm_apply, mahlerSeries, tsum_eq_single n fun k hk ↦ by
    simp [single_apply, hk, mahlerTerm]]
  simp

/-- The Mahler coordinates of a single Mahler term form the coordinate vector {lean}`single n a`. -/
@[simp]
theorem mahlerEquiv_mahlerTerm (n : ℕ) (a : E) :
    mahlerEquiv (p := p) E (mahlerTerm a n) = single n a := by
  rw [← mahlerEquiv_symm_single, LinearIsometryEquiv.apply_symm_apply]

end Module

section AddChar

open Filter Topology

variable {R : Type*} [NormedRing R] [Algebra ℤ_[p] R] [IsBoundedSMul ℤ_[p] R]
  [IsUltrametricDist R] [CompleteSpace R]

/-- *The Mahler coefficients of $`\chi_t` are the powers $`t^n`.* If a continuous function {lean}`f`
on $`\mathbb{Z}_p` evaluates to the character $`\chi_t(x) = (1 + t)^x`, its {lean}`n`-th Mahler
coefficient is $`t^n`. -/
theorem mahlerEquiv_eq_pow_of_coe_eq_addChar {t : R} (hr : Tendsto (t ^ ·) atTop (𝓝 0))
    {f : C(ℤ_[p], R)} (hf : ⇑f = addChar_of_value_at_one t hr) (n : ℕ) :
    mahlerEquiv R f n = t ^ n := by
  rw [mahlerEquiv_apply, hf, coe_addChar_of_value_at_one]
  exact fwdDiff_mahlerSeries hr n

/-- *The Mahler coefficients of $`x \mapsto \binom{x}{n} \cdot \chi_t(x)`.* If a continuous function
{lean}`f` on $`\mathbb{Z}_p` is $`x \mapsto \binom{x}{n} \cdot (1 + t)^x`, its {lean}`m`-th Mahler
coefficient is $`\binom{m}{n} \cdot (1 + t)^n t^{m - n}`, the coefficient of $`T^n` in
$`(t + (1 + t) T)^m`. -/
theorem mahlerEquiv_eq_choose_smul_of_coe_eq_mahler_smul {t : R}
    (hr : Tendsto (t ^ ·) atTop (𝓝 0)) (n : ℕ) {f : C(ℤ_[p], R)}
    (hf : ∀ x, f x = mahler n x • addChar_of_value_at_one t hr x) (m : ℕ) :
    mahlerEquiv R f m = m.choose n • ((1 + t) ^ n * t ^ (m - n)) := by
  have ha : Tendsto (fun m ↦ m.choose n • ((1 + t) ^ n * t ^ (m - n))) atTop (𝓝 0) := by
    have h0 : Tendsto (fun m ↦ (1 + t) ^ n * t ^ (m - n)) atTop (𝓝 0) := by
      simpa using (hr.comp (tendsto_sub_atTop_nat n)).const_mul ((1 + t) ^ n)
    exact squeeze_zero_norm (fun m ↦ IsUltrametricDist.norm_nsmul_le _ _)
      (tendsto_zero_iff_norm_tendsto_zero.mp h0)
  -- At a natural number `k`, the Mahler series is a finite sum, equal to `(k choose n) (1 + t) ^ k`
  -- by the binomial expansion of `(1 + t) ^ (k - n)` around `1`.
  have hsum (k : ℕ) : ∑ i ∈ Finset.range (k + 1),
      k.choose i • (i.choose n • ((1 + t) ^ n * t ^ (i - n))) = k.choose n • (1 + t) ^ k := by
    simp_rw [smul_smul, ← mul_smul_comm, ← Finset.mul_sum,
      Finset.sum_range_choose_mul_choose_nsmul_pow]
    rcases lt_or_ge k n with hkn | hnk
    · simp [Nat.choose_eq_zero_of_lt hkn]
    · rw [mul_smul_comm, ← pow_add, Nat.add_sub_cancel' hnk]
  -- Both functions are continuous, so they agree once they agree at the natural numbers.
  have hfa : ⇑f = mahlerSeries (fun m ↦ m.choose n • ((1 + t) ^ n * t ^ (m - n))) := by
    refine denseRange_natCast.equalizer f.continuous (mahlerSeries _).continuous
      (funext fun k ↦ ?_)
    simp only [Function.comp_apply, hf, mahler_natCast_eq, mahlerSeries_apply_nat ha le_rfl,
      hsum, Nat.cast_smul_eq_nsmul]
    rw [← nsmul_one, AddChar.map_nsmul_eq_pow, addChar_of_value_at_one_def]
  rw [mahlerEquiv_apply, hfa]
  exact fwdDiff_mahlerSeries ha m

end AddChar

/-- For a normed ring {lean}`R` with a $`\mathbb{Z}_p`-action commuting with left multiplication,
the Mahler term with coefficient {lean}`a` is {lean}`a` times the Mahler basis function
$`\operatorname{mahler}(n) \cdot 1`. -/
theorem mahlerTerm_eq_smul {R : Type*} [NormedRing R] [Module ℤ_[p] R] [IsBoundedSMul ℤ_[p] R]
    [SMulCommClass ℤ_[p] R R] (a : R) (n : ℕ) :
    mahlerTerm a n = a • ((mahler n : C(ℤ_[p], ℤ_[p])) • (1 : C(ℤ_[p], R))) := by
  ext x
  simp [mahlerTerm_apply, mul_smul_comm]

section Dilation

open PowerSeries

/-- *Mahler functions of a dilation.* For $`m : \mathbb{N}`, the function
$`x \mapsto \binom{m x}{n}` is the integral combination $`\sum_{k \le n} c_{n,k} \binom{x}{k}`,
where $`c_{n,k}` is the coefficient of $`T^n` in $`((1 + T)^m - 1)^k`. This is the coefficientwise
form of $`(1 + T)^{m x} = ((1 + T)^m)^x = \sum_k \binom{x}{k} ((1 + T)^m - 1)^k`. -/
theorem mahler_natCast_mul (m n : ℕ) (x : ℤ_[p]) :
    mahler n ((m : ℤ_[p]) * x) = ∑ k ∈ Finset.range (n + 1),
      ((coeff n (((1 + X) ^ m - 1) ^ k : ℤ⟦X⟧) : ℤ) : ℤ_[p]) * mahler k x := by
  set G : ℤ⟦X⟧ := (1 + X) ^ m - 1
  have hG : constantCoeff G = 0 := by simp [G]
  -- Both sides are continuous in `x`, so it suffices to compare them on `ℕ`.
  have hcont : Continuous fun x : ℤ_[p] ↦ mahler n ((m : ℤ_[p]) * x) :=
    (mahler n).continuous.comp (continuous_const.mul continuous_id)
  refine congrFun (denseRange_natCast.equalizer hcont
    (continuous_finsetSum _ fun k _ ↦ continuous_const.mul (mahler k).continuous)
    (funext fun l ↦ ?_)) x
  simp only [Function.comp_apply, ← Nat.cast_mul, Pi.mul_apply, mahler_natCast_eq]
  -- For natural `l`, expand `(1 + T) ^ (m l) = (G + 1) ^ l` by the binomial theorem.
  have hnat :
      ((m * l).choose n : ℤ) = ∑ k ∈ Finset.range (l + 1), coeff n (G ^ k) * l.choose k := by
    have hpow : ((1 + X : ℤ⟦X⟧) ^ (m * l)) = (G + 1) ^ l := by
      rw [pow_mul, sub_add_cancel]
    have hcoeff := congrArg (coeff n) hpow
    rw [← binomialSeries_nat (R := ℤ), binomialSeries_coeff, Ring.choose_natCast, add_pow,
      map_sum] at hcoeff
    simpa using hcoeff
  -- Both finite sums agree with the sum over `k ≤ n + l`.
  have hsub₁ : ∑ k ∈ Finset.range (l + 1), coeff n (G ^ k) * (l.choose k : ℤ) =
      ∑ k ∈ Finset.range (n + l + 1), coeff n (G ^ k) * (l.choose k : ℤ) :=
    Finset.sum_subset (Finset.range_subset_range.mpr (by lia)) fun k _ hk ↦ by
      rw [Nat.choose_eq_zero_of_lt (by simpa using hk), Nat.cast_zero, mul_zero]
  have hsub₂ : ∑ k ∈ Finset.range (n + 1), coeff n (G ^ k) * (l.choose k : ℤ) =
      ∑ k ∈ Finset.range (n + l + 1), coeff n (G ^ k) * (l.choose k : ℤ) :=
    Finset.sum_subset (Finset.range_subset_range.mpr (by lia)) fun k _ hk ↦ by
      rw [coeff_pow_eq_zero_of_lt hG (by simpa using hk), zero_mul]
  have hint : ((m * l).choose n : ℤ) =
      ∑ k ∈ Finset.range (n + 1), coeff n (G ^ k) * (l.choose k : ℤ) := by
    rw [hnat, hsub₁, hsub₂]
  exact_mod_cast congrArg (Int.cast : ℤ → ℤ_[p]) hint

end Dilation

end PadicInt
