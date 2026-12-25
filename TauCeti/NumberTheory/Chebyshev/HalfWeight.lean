/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Order.LeftRightLim
public import TauCeti.NumberTheory.PrimeCounting.RiemannPrimeCount

import TauCeti.Analysis.SpecialFunctions.Log.Basic
import TauCeti.NumberTheory.AbelSummation
import TauCeti.NumberTheory.ArithmeticFunction.VonMangoldt
import TauCeti.NumberTheory.Chebyshev.Basic
import TauCeti.NumberTheory.PrimeCounting
import scripts.DocRoles

set_option doc.verso true

/-!
# Half-weight prime-counting functions

The explicit formula for $`\psi` and the explicit bounds proved from it (Schoenfeld, Büthe) concern
the _half-weight_ versions of the prime-counting step functions, which give weight $`1 / 2` to a
jump at the endpoint. For $`f : \mathbb{N} \to \mathbb{R}` and real $`x` put $`w_x(n) = 1 / 2` if
$`n = x` and $`w_x(n) = 1` if $`n < x`, and define
$`\operatorname{halfWeightSum}(f, x) = \sum_{0 < n \le x} w_x(n) f(n)`. Its four instances are
$`\psi_0(x) = \sum w_x(n) \Lambda(n)`, $`\theta_0(x) = \sum_p w_x(p) \log p`,
$`\pi_0(x) = \sum_p w_x(p)` and $`\pi^*_0(x) = \sum w_x(n) \Lambda(n) / \log n`.

Each half-weight function is the average of the step function and its left limit,
$`F_0(x) = (F(x) + F(x^-))/2` for every real $`x`. Hence $`F_0` agrees with $`F` away from the
integers, $`F - F_0` is half the jump of $`F` at $`x`, and a bound $`|F(y) - G(y)| \le B(y)` on a
range $`(a, x]`, with $`G` and $`B` continuous from the left at $`x`, also holds for $`F_0(x)`:
every bound on an open range for $`\psi`, $`\theta`, $`\pi` or $`\pi^*` holds for its half-weight
version. Abel summation for $`\pi^*` gives
$`\pi^*_0(x) = \psi_0(x) / \log x + \int_2^x \psi(t) / (t \log^2 t)\, dt` for every real $`x`.

## Main definitions

* {forward}`TauCeti.halfWeightSum`: the summatory function of $`f : \mathbb{N} \to \mathbb{R}` with
  the endpoint term halved.
* {forward}`TauCeti.psiHalf`, {forward}`TauCeti.thetaHalf`, {forward}`TauCeti.primeCountingHalf`,
  {forward}`TauCeti.riemannPrimeCountHalf`: the half-weight versions of $`\psi`, $`\theta`, $`\pi`
  and $`\pi^*`.

## Main results

* {forward}`TauCeti.halfWeightSum_eq_add_leftLim_div_two`: $`F_0(x) = (F(x) + F(x^-))/2`, and its
  instances {forward}`TauCeti.psiHalf_eq_add_leftLim_div_two` and so on.
* {forward}`TauCeti.abs_halfWeightSum_sub_le`: a bound on $`(a, x]` for the step function passes to
  the half-weight sum at $`x`, and its instances {forward}`TauCeti.abs_psiHalf_sub_le` and so on.
* {forward}`TauCeti.psi_sub_psiHalf_le`, {forward}`TauCeti.primeCounting_sub_primeCountingHalf_le`:
  the bounds $`0 \le \psi(x) - \psi_0(x) \le (\log x)/2` for $`x \ge 1` and
  $`0 \le \pi(x) - \pi_0(x) \le 1/2`.
* {forward}`TauCeti.riemannPrimeCountHalf_eq_psiHalf_div_log_add_integral`: Abel summation for
  $`\pi^*_0`.

## References

* J. Büthe, _Estimating π(x) and related functions under partial RH assumptions_, Math. Comp. 85
  (2016), Theorem 2, for the normalisation by half weights.
-/

public section

open Finset Filter Real Topology
open scoped Chebyshev ArithmeticFunction.vonMangoldt

namespace TauCeti

/-! ### The half-weight sum -/

/-- The *half-weight sum* $`\sum_{0 < n \le x} w_x(n) f(n)`, where $`w_x(n) = 1 / 2` if $`n = x` and
$`w_x(n) = 1` if $`n < x`: the summatory function of {lean}`f` with the term at an integer endpoint
halved. -/
noncomputable def halfWeightSum (f : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ n ∈ Ioc 0 ⌊x⌋₊, (if ((n : ℕ) : ℝ) = x then 1 / 2 else 1) * f n

theorem halfWeightSum_def (f : ℕ → ℝ) (x : ℝ) :
    halfWeightSum f x = ∑ n ∈ Ioc 0 ⌊x⌋₊, (if ((n : ℕ) : ℝ) = x then 1 / 2 else 1) * f n := (rfl)

variable (f : ℕ → ℝ)

/-- The half-weight sum is the summatory function less half the term at the endpoint. -/
theorem halfWeightSum_eq_sum_sub (x : ℝ) :
    halfWeightSum f x =
      ∑ n ∈ Ioc 0 ⌊x⌋₊, f n - (∑ n ∈ Ioc 0 ⌊x⌋₊ with ((n : ℕ) : ℝ) = x, f n) / 2 := by
  rw [halfWeightSum_def, sum_filter, sum_div, ← sum_sub_distrib]
  refine sum_congr rfl fun n _ ↦ ?_
  split_ifs <;> ring

/-- At a positive integer {lean}`n` the half-weight sum is $`\sum_{0 < k \le n} f(k) - f(n) / 2`. -/
theorem halfWeightSum_natCast {n : ℕ} (hn : n ≠ 0) :
    halfWeightSum f n = ∑ k ∈ Ioc 0 n, f k - f n / 2 := by
  have hJ : {k ∈ Ioc 0 n | ((k : ℕ) : ℝ) = n} = {n} := by
    ext k
    simp only [mem_filter, mem_Ioc, Nat.cast_inj, mem_singleton]
    constructor
    · exact fun h ↦ h.2
    · rintro rfl
      exact ⟨⟨Nat.pos_of_ne_zero hn, le_rfl⟩, rfl⟩
  rw [halfWeightSum_eq_sum_sub, Nat.floor_natCast, hJ, sum_singleton]

/-- Away from the nonnegative integers the half-weight sum is the summatory function. -/
theorem halfWeightSum_of_natCast_floor_ne {x : ℝ} (hx : (⌊x⌋₊ : ℝ) ≠ x) :
    halfWeightSum f x = ∑ n ∈ Ioc 0 ⌊x⌋₊, f n := by
  rw [halfWeightSum_eq_sum_sub,
    filter_false_of_mem fun n _ h ↦ hx (by rw [← h, Nat.floor_natCast]), sum_empty, zero_div,
    sub_zero]

/-- *The half-weight sum is the average of the step function and its left limit*:
$`F_0(x) = (F(x) + F(x^-))/2` for $`F(y) = \sum_{0 < n \le y} f(n)` and every real {lean}`x`. -/
theorem halfWeightSum_eq_add_leftLim_div_two (x : ℝ) :
    halfWeightSum f x = (∑ n ∈ Ioc 0 ⌊x⌋₊, f n +
      Function.leftLim (fun y : ℝ ↦ ∑ n ∈ Ioc 0 ⌊y⌋₊, f n) x) / 2 := by
  have hsplit := sum_filter_add_sum_filter_not (Ioc 0 ⌊x⌋₊) (fun n : ℕ ↦ ((n : ℕ) : ℝ) = x) f
  have hlt : {n ∈ Ioc 0 ⌊x⌋₊ | ¬((n : ℕ) : ℝ) = x} = {n ∈ Ioc 0 ⌊x⌋₊ | ((n : ℕ) : ℝ) < x} := by
    refine filter_congr fun n hn ↦ ⟨fun h ↦ lt_of_le_of_ne ?_ h, ne_of_lt⟩
    obtain ⟨h0, hle⟩ := mem_Ioc.mp hn
    exact (Nat.le_floor_iff' h0.ne').mp hle
  rw [halfWeightSum_eq_sum_sub, leftLim_sum_Ioc_floor, ← hlt]
  linarith

/-- *Bounds pass to the half-weight sum*: if $`|F(y) - G(y)| \le B(y)` for every $`y \in (a, x]`,
where $`F(y) = \sum_{0 < n \le y} f(n)` and {lean}`G`, {lean}`B` are continuous from the left at
{lean}`x`, then $`|F_0(x) - G(x)| \le B(x)`. In particular a bound on an open interval for $`F`
holds there for $`F_0`. -/
theorem abs_halfWeightSum_sub_le {G B : ℝ → ℝ} {a x : ℝ} (ha : a < x)
    (h : ∀ y ∈ Set.Ioc a x, |∑ n ∈ Ioc 0 ⌊y⌋₊, f n - G y| ≤ B y)
    (hG : ContinuousWithinAt G (Set.Iio x) x) (hB : ContinuousWithinAt B (Set.Iio x) x) :
    |halfWeightSum f x - G x| ≤ B x := by
  set S : ℝ → ℝ := fun y ↦ ∑ n ∈ Ioc 0 ⌊y⌋₊, f n
  have hS : Tendsto S (𝓝[<] x) (𝓝 (Function.leftLim S x)) := by
    rw [leftLim_sum_Ioc_floor]
    exact tendsto_sum_Ioc_floor_nhdsLT f x
  -- The bound at the points just left of `x` passes to the left limit.
  have hL : |Function.leftLim S x - G x| - B x ≤ 0 :=
    le_of_tendsto (((hS.sub hG).abs).sub hB) <| by
      filter_upwards [Ioo_mem_nhdsLT ha] with y hy
      exact sub_nonpos.mpr (h y (Set.Ioo_subset_Ioc_self hy))
  have hx := h x ⟨ha, le_rfl⟩
  rw [halfWeightSum_eq_add_leftLim_div_two]
  rw [sub_nonpos, abs_le] at hL
  rw [abs_le] at hx ⊢
  constructor <;> linarith [hL.1, hL.2, hx.1, hx.2]

variable {f}

/-- The half-weight sum of a function nonnegative at $`\lfloor x\rfloor_+` is at most the summatory
function. -/
theorem halfWeightSum_le_sum {x : ℝ} (hf : 0 ≤ f ⌊x⌋₊) :
    halfWeightSum f x ≤ ∑ n ∈ Ioc 0 ⌊x⌋₊, f n := by
  rw [halfWeightSum_eq_sum_sub, sub_le_self_iff]
  refine div_nonneg (sum_nonneg fun n hn ↦ ?_) zero_le_two
  rwa [← (mem_filter.mp hn).2, Nat.floor_natCast] at hf

/-- The summatory function exceeds the half-weight sum by at most half the term at
$`\lfloor x\rfloor_+`. -/
theorem sum_sub_halfWeightSum_le {x : ℝ} (hf : 0 ≤ f ⌊x⌋₊) :
    ∑ n ∈ Ioc 0 ⌊x⌋₊, f n - halfWeightSum f x ≤ f ⌊x⌋₊ / 2 := by
  rw [halfWeightSum_eq_sum_sub, sub_sub_cancel]
  gcongr
  rcases subset_singleton_iff.mp (show {n ∈ Ioc 0 ⌊x⌋₊ | ((n : ℕ) : ℝ) = x} ⊆ {⌊x⌋₊} from
    fun n hn ↦ by rw [mem_singleton, ← (mem_filter.mp hn).2, Nat.floor_natCast]) with h | h
  · rw [h, sum_empty]
    exact hf
  · rw [h, sum_singleton]

/-! ### The half-weight Chebyshev functions -/

/-- The *half-weight Chebyshev function* $`\psi_0(x) = \sum_{0 < n \le x} w_x(n) \Lambda(n)`, which
gives weight $`1 / 2` to a prime power at $`n = x`. -/
noncomputable def psiHalf (x : ℝ) : ℝ :=
  halfWeightSum (fun n ↦ Λ n) x

theorem psiHalf_def (x : ℝ) : psiHalf x = halfWeightSum (fun n ↦ Λ n) x := (rfl)

private theorem psi_eq_fun_sum : ψ = fun y ↦ ∑ n ∈ Ioc 0 ⌊y⌋₊, Λ n :=
  funext fun y ↦ by rw [Chebyshev.psi]

/-- $`\psi_0(x) = (\psi(x) + \psi(x^-))/2` for every real {lean}`x`. -/
theorem psiHalf_eq_add_leftLim_div_two (x : ℝ) :
    psiHalf x = (ψ x + Function.leftLim ψ x) / 2 := by
  rw [psi_eq_fun_sum, psiHalf_def, halfWeightSum_eq_add_leftLim_div_two]

/-- $`\psi_0(n) = \psi(n) - \Lambda(n) / 2` at every natural number {lean}`n`. -/
theorem psiHalf_natCast (n : ℕ) : psiHalf n = ψ n - Λ n / 2 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [psiHalf_def, halfWeightSum_def]
  · rw [psiHalf_def, halfWeightSum_natCast _ hn, Chebyshev.psi, Nat.floor_natCast]

theorem psiHalf_of_natCast_floor_ne {x : ℝ} (hx : (⌊x⌋₊ : ℝ) ≠ x) : psiHalf x = ψ x := by
  rw [psiHalf_def, halfWeightSum_of_natCast_floor_ne _ hx, Chebyshev.psi]

theorem psiHalf_le_psi (x : ℝ) : psiHalf x ≤ ψ x := by
  rw [psiHalf_def, Chebyshev.psi]
  exact halfWeightSum_le_sum ArithmeticFunction.vonMangoldt_nonneg

/-- $`\psi(x) - \psi_0(x) \le (\log x)/2` for $`x \ge 1`: the jump of $`\psi` at {lean}`x` is
$`\Lambda(x) \le \log x`. -/
theorem psi_sub_psiHalf_le {x : ℝ} (hx : 1 ≤ x) : ψ x - psiHalf x ≤ log x / 2 := by
  rw [psiHalf_def, Chebyshev.psi]
  refine (sum_sub_halfWeightSum_le ArithmeticFunction.vonMangoldt_nonneg).trans ?_
  gcongr
  exact ArithmeticFunction.vonMangoldt_le_log.trans (log_natCast_floor_le_log hx)

/-- A bound $`|\psi(y) - G(y)| \le B(y)` on $`(a, x]`, with {lean}`G` and {lean}`B` continuous from
the left at {lean}`x`, holds for $`\psi_0(x)`. -/
theorem abs_psiHalf_sub_le {G B : ℝ → ℝ} {a x : ℝ} (ha : a < x)
    (h : ∀ y ∈ Set.Ioc a x, |ψ y - G y| ≤ B y)
    (hG : ContinuousWithinAt G (Set.Iio x) x) (hB : ContinuousWithinAt B (Set.Iio x) x) :
    |psiHalf x - G x| ≤ B x := by
  rw [psi_eq_fun_sum] at h
  exact abs_halfWeightSum_sub_le _ ha h hG hB

/-- The *half-weight Chebyshev function* $`\theta_0(x) = \sum_{p \le x} w_x(p) \log p`, which gives
weight $`1 / 2` to a prime at $`p = x`. -/
noncomputable def thetaHalf (x : ℝ) : ℝ :=
  halfWeightSum (fun n ↦ if n.Prime then log n else 0) x

theorem thetaHalf_def (x : ℝ) :
    thetaHalf x = halfWeightSum (fun n ↦ if n.Prime then log n else 0) x := (rfl)

private theorem theta_eq_fun_sum :
    θ = fun y ↦ ∑ n ∈ Ioc 0 ⌊y⌋₊, if n.Prime then log n else 0 :=
  funext Chebyshev.theta_eq_sum_Ioc_ite

/-- $`\theta_0(x) = (\theta(x) + \theta(x^-))/2` for every real {lean}`x`. -/
theorem thetaHalf_eq_add_leftLim_div_two (x : ℝ) :
    thetaHalf x = (θ x + Function.leftLim θ x) / 2 := by
  rw [theta_eq_fun_sum, thetaHalf_def, halfWeightSum_eq_add_leftLim_div_two]

/-- $`\theta_0(n) = \theta(n) - (\log n) / 2` if {lean}`n` is prime, and $`\theta_0(n) = \theta(n)`
otherwise. -/
theorem thetaHalf_natCast (n : ℕ) :
    thetaHalf n = θ n - (if n.Prime then log n else 0) / 2 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [thetaHalf_def, halfWeightSum_def]
  · rw [thetaHalf_def, halfWeightSum_natCast _ hn, Chebyshev.theta_eq_sum_Ioc_ite,
    Nat.floor_natCast]

theorem thetaHalf_of_natCast_floor_ne {x : ℝ} (hx : (⌊x⌋₊ : ℝ) ≠ x) : thetaHalf x = θ x := by
  rw [thetaHalf_def, halfWeightSum_of_natCast_floor_ne _ hx, theta_eq_fun_sum]

private theorem ite_prime_log_nonneg (n : ℕ) : 0 ≤ if n.Prime then log n else 0 := by
  split_ifs
  exacts [log_natCast_nonneg n, le_rfl]

theorem thetaHalf_le_theta (x : ℝ) : thetaHalf x ≤ θ x := by
  rw [thetaHalf_def, theta_eq_fun_sum]
  exact halfWeightSum_le_sum (ite_prime_log_nonneg _)

/-- $`\theta(x) - \theta_0(x) \le (\log x)/2` for $`x \ge 1`. -/
theorem theta_sub_thetaHalf_le {x : ℝ} (hx : 1 ≤ x) : θ x - thetaHalf x ≤ log x / 2 := by
  rw [thetaHalf_def, theta_eq_fun_sum]
  refine (sum_sub_halfWeightSum_le (ite_prime_log_nonneg _)).trans ?_
  gcongr
  refine le_trans ?_ (log_natCast_floor_le_log hx)
  split_ifs
  exacts [le_rfl, log_natCast_nonneg _]

/-- A bound $`|\theta(y) - G(y)| \le B(y)` on $`(a, x]`, with {lean}`G` and {lean}`B` continuous
from the left at {lean}`x`, holds for $`\theta_0(x)`. -/
theorem abs_thetaHalf_sub_le {G B : ℝ → ℝ} {a x : ℝ} (ha : a < x)
    (h : ∀ y ∈ Set.Ioc a x, |θ y - G y| ≤ B y)
    (hG : ContinuousWithinAt G (Set.Iio x) x) (hB : ContinuousWithinAt B (Set.Iio x) x) :
    |thetaHalf x - G x| ≤ B x := by
  rw [theta_eq_fun_sum] at h
  exact abs_halfWeightSum_sub_le _ ha h hG hB

/-! ### The half-weight prime counts -/

/-- The *half-weight prime-counting function* $`\pi_0(x) = \sum_{p \le x} w_x(p)`, which counts a
prime at $`p = x` with weight $`1 / 2`. -/
noncomputable def primeCountingHalf (x : ℝ) : ℝ :=
  halfWeightSum (fun n ↦ if n.Prime then 1 else 0) x

theorem primeCountingHalf_def (x : ℝ) :
    primeCountingHalf x = halfWeightSum (fun n ↦ if n.Prime then 1 else 0) x := (rfl)

private theorem primeCounting_eq_fun_sum :
    (fun y : ℝ ↦ (Nat.primeCounting ⌊y⌋₊ : ℝ)) =
      fun y ↦ ∑ n ∈ Ioc 0 ⌊y⌋₊, if n.Prime then 1 else 0 :=
  funext fun _ ↦ Nat.cast_primeCounting_eq_sum_Ioc_ite _

/-- $`\pi_0(x) = (\pi(x) + \pi(x^-))/2` for every real {lean}`x`, where
$`\pi(x) = \pi(\lfloor x\rfloor_+)`. -/
theorem primeCountingHalf_eq_add_leftLim_div_two (x : ℝ) :
    primeCountingHalf x = (Nat.primeCounting ⌊x⌋₊ +
      Function.leftLim (fun y : ℝ ↦ (Nat.primeCounting ⌊y⌋₊ : ℝ)) x) / 2 := by
  rw [primeCounting_eq_fun_sum, Nat.cast_primeCounting_eq_sum_Ioc_ite, primeCountingHalf_def,
    halfWeightSum_eq_add_leftLim_div_two]

/-- $`\pi_0(n) = \pi(n) - 1 / 2` if {lean}`n` is prime, and $`\pi_0(n) = \pi(n)` otherwise. -/
theorem primeCountingHalf_natCast (n : ℕ) :
    primeCountingHalf n = Nat.primeCounting n - (if n.Prime then 1 else 0) / 2 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [primeCountingHalf_def, halfWeightSum_def, Nat.not_prime_zero]
  · rw [primeCountingHalf_def, halfWeightSum_natCast _ hn, Nat.cast_primeCounting_eq_sum_Ioc_ite]

theorem primeCountingHalf_of_natCast_floor_ne {x : ℝ} (hx : (⌊x⌋₊ : ℝ) ≠ x) :
    primeCountingHalf x = Nat.primeCounting ⌊x⌋₊ := by
  rw [primeCountingHalf_def, halfWeightSum_of_natCast_floor_ne _ hx,
    Nat.cast_primeCounting_eq_sum_Ioc_ite]

private theorem ite_prime_one_nonneg (n : ℕ) : (0 : ℝ) ≤ if n.Prime then 1 else 0 := by
  split_ifs
  exacts [zero_le_one, le_rfl]

theorem primeCountingHalf_le_primeCounting (x : ℝ) :
    primeCountingHalf x ≤ Nat.primeCounting ⌊x⌋₊ := by
  rw [primeCountingHalf_def, Nat.cast_primeCounting_eq_sum_Ioc_ite]
  exact halfWeightSum_le_sum (ite_prime_one_nonneg _)

/-- $`\pi(x) - \pi_0(x) \le 1/2` for every real {lean}`x`. -/
theorem primeCounting_sub_primeCountingHalf_le (x : ℝ) :
    Nat.primeCounting ⌊x⌋₊ - primeCountingHalf x ≤ 1 / 2 := by
  rw [primeCountingHalf_def, Nat.cast_primeCounting_eq_sum_Ioc_ite]
  refine (sum_sub_halfWeightSum_le (ite_prime_one_nonneg _)).trans ?_
  gcongr
  split_ifs
  exacts [le_rfl, zero_le_one]

/-- A bound $`|\pi(y) - G(y)| \le B(y)` on $`(a, x]`, with {lean}`G` and {lean}`B` continuous from
the left at {lean}`x`, holds for $`\pi_0(x)`. -/
theorem abs_primeCountingHalf_sub_le {G B : ℝ → ℝ} {a x : ℝ} (ha : a < x)
    (h : ∀ y ∈ Set.Ioc a x, |(Nat.primeCounting ⌊y⌋₊ : ℝ) - G y| ≤ B y)
    (hG : ContinuousWithinAt G (Set.Iio x) x) (hB : ContinuousWithinAt B (Set.Iio x) x) :
    |primeCountingHalf x - G x| ≤ B x := by
  simp only [Nat.cast_primeCounting_eq_sum_Ioc_ite] at h
  exact abs_halfWeightSum_sub_le _ ha h hG hB

/-- The *half-weight Riemann prime count*
$`\pi^*_0(x) = \sum_{0 < n \le x} w_x(n) \Lambda(n) / \log n`, which counts a prime power $`p^k = x`
with weight $`1 / (2k)`. -/
noncomputable def riemannPrimeCountHalf (x : ℝ) : ℝ :=
  halfWeightSum (fun n ↦ Λ n / log n) x

theorem riemannPrimeCountHalf_def (x : ℝ) :
    riemannPrimeCountHalf x = halfWeightSum (fun n ↦ Λ n / log n) x := (rfl)

private theorem riemannPrimeCount_eq_fun_sum :
    riemannPrimeCount = fun y ↦ ∑ n ∈ Ioc 0 ⌊y⌋₊, Λ n / log n :=
  funext riemannPrimeCount_def

/-- $`\pi^*_0(x) = (\pi^*(x) + \pi^*(x^-))/2` for every real {lean}`x`. -/
theorem riemannPrimeCountHalf_eq_add_leftLim_div_two (x : ℝ) :
    riemannPrimeCountHalf x = (riemannPrimeCount x + Function.leftLim riemannPrimeCount x) / 2 := by
  rw [riemannPrimeCount_eq_fun_sum, riemannPrimeCountHalf_def,
    halfWeightSum_eq_add_leftLim_div_two]

/-- $`\pi^*_0(n) = \pi^*(n) - \Lambda(n) / (2 \log n)`: at $`n = p^k` the jump $`1 / k` is halved.
-/
theorem riemannPrimeCountHalf_natCast (n : ℕ) :
    riemannPrimeCountHalf n = riemannPrimeCount n - Λ n / log n / 2 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [riemannPrimeCountHalf_def, halfWeightSum_def, riemannPrimeCount_def]
  · rw [riemannPrimeCountHalf_def, halfWeightSum_natCast _ hn, riemannPrimeCount_def,
      Nat.floor_natCast]

theorem riemannPrimeCountHalf_of_natCast_floor_ne {x : ℝ} (hx : (⌊x⌋₊ : ℝ) ≠ x) :
    riemannPrimeCountHalf x = riemannPrimeCount x := by
  rw [riemannPrimeCountHalf_def, halfWeightSum_of_natCast_floor_ne _ hx, riemannPrimeCount_def]

theorem riemannPrimeCountHalf_le_riemannPrimeCount (x : ℝ) :
    riemannPrimeCountHalf x ≤ riemannPrimeCount x := by
  rw [riemannPrimeCountHalf_def, riemannPrimeCount_def]
  exact halfWeightSum_le_sum (ArithmeticFunction.vonMangoldt.div_log_nonneg _)

/-- $`\pi^*(x) - \pi^*_0(x) \le 1/2` for every real {lean}`x`. -/
theorem riemannPrimeCount_sub_riemannPrimeCountHalf_le (x : ℝ) :
    riemannPrimeCount x - riemannPrimeCountHalf x ≤ 1 / 2 := by
  rw [riemannPrimeCountHalf_def, riemannPrimeCount_def]
  refine (sum_sub_halfWeightSum_le (ArithmeticFunction.vonMangoldt.div_log_nonneg _)).trans ?_
  gcongr
  exact ArithmeticFunction.vonMangoldt.div_log_le_one _

/-- A bound $`|\pi\cdot(y) - G(y)| \le B(y)` on $`(a, x]`, with {lean}`G` and {lean}`B` continuous
from the left at {lean}`x`, holds for $`\pi^*_0(x)`. -/
theorem abs_riemannPrimeCountHalf_sub_le {G B : ℝ → ℝ} {a x : ℝ} (ha : a < x)
    (h : ∀ y ∈ Set.Ioc a x, |riemannPrimeCount y - G y| ≤ B y)
    (hG : ContinuousWithinAt G (Set.Iio x) x) (hB : ContinuousWithinAt B (Set.Iio x) x) :
    |riemannPrimeCountHalf x - G x| ≤ B x := by
  rw [riemannPrimeCount_eq_fun_sum] at h
  exact abs_halfWeightSum_sub_le _ ha h hG hB

/-- *Abel summation for the half-weight Riemann prime count*: for every real {lean}`x`,
$`\pi^*_0(x) = \psi_0(x) / \log x + \int_2^x \psi(t) / (t \log^2 t)\, dt`. At $`x = p^k` both
$`\pi^*` and $`\psi / \log` jump by $`1 / k`, so halving the jumps preserves the identity for
$`\pi^*` and $`\psi`. -/
theorem riemannPrimeCountHalf_eq_psiHalf_div_log_add_integral (x : ℝ) :
    riemannPrimeCountHalf x = psiHalf x / log x + ∫ t in 2..x, ψ t / (t * log t ^ 2) := by
  have hJ : ∑ n ∈ Ioc 0 ⌊x⌋₊ with ((n : ℕ) : ℝ) = x, Λ n / log n =
      (∑ n ∈ Ioc 0 ⌊x⌋₊ with ((n : ℕ) : ℝ) = x, Λ n) / log x := by
    rw [sum_div]
    exact sum_congr rfl fun n hn ↦ by rw [(mem_filter.mp hn).2]
  rw [riemannPrimeCountHalf_def, psiHalf_def, halfWeightSum_eq_sum_sub, halfWeightSum_eq_sum_sub,
    ← riemannPrimeCount_def, riemannPrimeCount_eq_psi_div_log_add_integral x, ← Chebyshev.psi, hJ]
  ring

end TauCeti
