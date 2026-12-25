/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Normed.Algebra.Logarithm
public import Mathlib.NumberTheory.Padics.AddChar
public import Mathlib.Topology.MetricSpace.Isometry
public import TauCeti.NumberTheory.Padics.Distribution.Amice.Norm
import Mathlib.Analysis.Normed.Algebra.Ultra
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Analysis.Normed.Algebra.Logarithm.Basic
import TauCeti.Analysis.Normed.Group.Ultra
import TauCeti.Analysis.Normed.Ring.Ultra
import TauCeti.Analysis.Polynomial.Ultra
import TauCeti.RingTheory.PowerSeries.Log.Basic
import TauCeti.RingTheory.PowerSeries.Substitution
import TauCeti.RingTheory.PowerSeries.UltrametricSubst
import scripts.DocRoles

set_option doc.verso true

/-!
# The exponential and the logarithm on the $`p`-adic disc

Let $`A` be a complete ultrametric normed algebra over $`\mathbb{Q}_p`: its norm is
submultiplicative but need not be multiplicative, and $`A` need not be a field or even commutative.
Examples are $`\mathbb{C}_p` and the finite extensions of $`\mathbb{Q}_p`, but also Banach algebras
such as affinoid algebras and algebras of continuous functions on a compact space with the supremum
norm. Mathlib's exponential series converges on the open disc $`\|x\| < r_0` of radius
$`r_0 = p^{-1 / (p - 1)}`, which is {forward_lean}`TauCeti.amiceRadius p 0`, and Mathlib's logarithm
series converges on the open unit disc $`\|y - 1\| < 1` about $`1`. On the disc of radius $`r_0` the
exponential preserves norms, $`\|\exp x - 1\| = \|x\|`, the logarithm preserves norms,
$`\|\log y\| = \|y - 1\|`, and the two are inverse to each other. The pairwise distance formula
{forward}`TauCeti.norm_exp_sub_exp_of_norm_lt` holds even when the points do not commute. The two
maps give the isometric equivalence {forward}`TauCeti.expDiscIsometryEquiv` between the discs of
radius $`r_0` about $`0` and $`1`.

On these discs, the exponential turns sums of commuting elements into products and the logarithm
turns products of commuting elements into sums. For $`\|t\| < r_0`, the continuous additive
character $`x \mapsto (1 + t)^x` of $`\mathbb{Z}_p` (Mathlib's
{name}`PadicInt.addChar_of_value_at_one`) is then $`x \mapsto \exp (x \log (1 + t))`: both sides are
continuous in $`x` and equal $`(1 + t)^n` at natural numbers $`n`, which are dense in
$`\mathbb{Z}_p`. In particular $`\|(1 + t)^x - 1\| = \|x\| \|t\|` in every such $`A`.

The key estimate is the sharp factorial bound $`r_0^{n - 1} \le \|n!\|` for $`n \ge 1`
({name}`TauCeti.amiceRadius_zero_pow_sub_one_le_norm_factorial`): by Legendre's formula
$`(p - 1) v_p(n!) = n - s_p(n)`, where the digit sum $`s_p(n)` is at least one. With the
submultiplicativity of the norm, the term $`x^n / n!` has norm at most
$`\|x\| (\|x\| / r_0)^{n - 1}`, which is strictly smaller than $`\|x\|` for $`n \ge 2` and
$`x \ne 0`. The ultrametric inequality then gives the norm identities without any multiplicativity
of the norm. The bound is attained at every power of $`p`, so the exponent $`n - 1` cannot be
lowered; it is sharper than the bound $`r_0^n \le \|n!\|` of
{name}`TauCeti.amiceRadius_pow_le_norm_factorial`. Since $`\|n\| \ge \|n!\|`, the terms $`z^n / n`
of the logarithm series obey the same bound. The convergence of the logarithm series on $`\|z\| < 1`
({name}`NormedSpace.hasSum_log_of_norm_sub_one_lt_one`) and $`\exp (n \cdot x) = \exp x^n` need no
ultrametric hypothesis on $`A`. The two inverse identities evaluate the formal identities
$`\log(\exp X) = X` and $`\exp (\log (1 + X)) = 1 + X` through
{name}`PowerSeries.eq_of_hasSum_of_subst_eq_X`.

The disc is open. At $`p = 2` the point $`2` has norm $`r_0 = 1 / 2`, and the series diverges there.
Odd primes $`p` lie strictly inside their disc ({name}`TauCeti.inv_lt_amiceRadius_zero_iff`). The
radius of the inverse identity $`\exp(\log y) = y` cannot be enlarged to the disc of convergence of
the logarithm: at $`p = 2`, $`y = -1` has $`\|y - 1\| = r_0` and $`\log (-1) = 0`.

Over $`\mathbb{Q}_p` itself, where nonzero norms are integral powers of $`p`, the open disc is the
closed disc $`\|x\| \le p^{-i}` of the least depth $`i` with $`1 < (p - 1) i`
({name}`TauCeti.zpow_neg_lt_amiceRadius_zero`).

## Main results

* {forward}`TauCeti.norm_inv_factorial_smul_pow_le`: $`\|x^n / n!\| \le \|x\| (\|x\| / r_0)^{n - 1}`
  for $`n \ne 0`.
* {forward}`TauCeti.ofReal_amiceRadius_zero_le_radius_expSeries`: the exponential series converges
  on the disc of radius $`r_0`.
* {forward}`TauCeti.expSeries_hasSum_exp_of_norm_lt`: on that disc, $`\exp x = \sum x^n / n!`.
* {forward}`TauCeti.exp_add_of_commute_of_norm_lt`,
  {forward}`TauCeti.exp_sum_of_commute_of_norm_lt`: the functional equation for commuting elements,
  with the commutative forms {forward}`TauCeti.exp_add_of_norm_lt`,
  {forward}`TauCeti.exp_sum_of_norm_lt`.
* {forward}`TauCeti.exp_nsmul_of_norm_lt`, {forward}`TauCeti.exp_zsmul_of_norm_lt`:
  $`\exp (n \cdot x) = \exp x^n`.
* {forward}`TauCeti.norm_exp_sub_exp_of_norm_lt`: $`\|\exp x - \exp y\| = \|x - y\|` on the disc,
  without assuming that $`x` and $`y` commute.
* {forward}`TauCeti.norm_exp_sub_one_of_norm_lt`: $`\|\exp x - 1\| = \|x\|`.
* {forward}`TauCeti.norm_exp_of_norm_lt`: $`\|\exp x\| = 1`.
* {forward}`TauCeti.norm_neg_one_pow_div_natCast_smul_pow_le`: the corresponding bound for the
  logarithm series.
* {forward}`TauCeti.norm_log_of_norm_sub_one_lt`: $`\|\log y\| = \|y - 1\|`.
* {forward}`TauCeti.log_exp_of_norm_lt`, {forward}`TauCeti.exp_log_of_norm_sub_one_lt`: the
  exponential and the logarithm are inverse.
* {forward}`TauCeti.expDiscIsometryEquiv`: the exponential and logarithm give an isometric
  equivalence $`\operatorname{ball}(0, r_0) \simeq_{i} \operatorname{ball}(1, r_0)`.
* {forward}`TauCeti.expBallEquivOneBall`: the exponential and logarithm give an equivalence of the
  two discs.
* {forward}`TauCeti.injOn_exp_ball`: the exponential is injective on the disc.
* {forward}`TauCeti.log_mul_of_commute_of_norm_sub_one_lt`,
  {forward}`TauCeti.log_mul_of_norm_sub_one_lt`: $`\log (y \cdot w) = \log y + \log w` for commuting
  $`y` and $`w`.
* {forward}`TauCeti.addChar_of_value_at_one_eq_exp_smul_log`: $`(1 + t)^x = \exp (x \log (1 + t))`.
* {forward}`TauCeti.norm_addChar_of_value_at_one_sub_one`: $`\|(1 + t)^x - 1\| = \|x\| \|t\|`.
* {forward}`TauCeti.norm_sum_intCast_mul_log_lt`, {forward}`Finset.exp_sum_intCast_mul_log`: for
  units $`\alpha_j` in the disc about $`1` and integers $`n_j`, $`\sum_j n_j \log \alpha_j` lies in
  the disc and $`\exp\left(\sum_j n_j \log \alpha_j\right) = \prod_j \alpha_j^{n_j}`.

## References

* N. Koblitz, _p-adic Numbers, p-adic Analysis, and Zeta-Functions_, 2nd ed., Chapter IV, §1.
* K. Buzzard, _Eigenvarieties_, in _L-functions and Galois representations_, LMS Lecture Note
  Series 320 (2007), §8.
* P. Colmez, _Fonctions d'une variable p-adique_, Astérisque 330 (2010), §I.6.
-/

public section

open NormedSpace Filter Topology
open scoped Nat

namespace TauCeti

variable {p : ℕ} [hp : Fact p.Prime]

/-- *The exponential series converges on the disc of radius $`r_0 = p^{-1 / (p - 1)}`* in
every normed algebra over $`\mathbb{Q}_p`. -/
theorem ofReal_amiceRadius_zero_le_radius_expSeries {L : Type*} [NormedRing L]
    [NormedAlgebra ℚ_[p] L] :
    ENNReal.ofReal (amiceRadius p 0) ≤ (expSeries ℚ_[p] L).radius := by
  have hr := amiceRadius_pos (p := p) 0
  rw [ENNReal.ofReal_eq_coe_nnreal hr.le]
  refine FormalMultilinearSeries.le_radius_of_bound _
    (max ‖expSeries ℚ_[p] L 0‖ (amiceRadius p 0)) fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  refine le_max_of_le_right ?_
  rw [expSeries_eq_ofScalars, NNReal.coe_mk]
  refine (mul_le_mul_of_nonneg_right (FormalMultilinearSeries.ofScalars_norm_le _ _ _
    (Nat.pos_of_ne_zero hn)) (by positivity)).trans ?_
  -- `‖n!⁻¹‖ r₀ⁿ ≤ r₀ⁿ / r₀ ^ (n - 1) = r₀`
  have hf := amiceRadius_zero_pow_sub_one_le_norm_factorial (p := p) (L := ℚ_[p]) hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hf
  rw [norm_inv, inv_mul_le_iff₀ ((pow_pos hr m).trans_le hf), _root_.pow_succ]
  exact mul_le_mul_of_nonneg_right hf hr.le

/-- The coefficients of the formal series $`\exp - 1` over $`\mathbb{Q}_p` satisfy
$`\|c_n\| r_0^{n - 1} \le 1`. -/
private theorem norm_coeff_exp_sub_one_mul_le (n : ℕ) :
    ‖PowerSeries.coeff n (PowerSeries.exp ℚ_[p] - 1)‖ * amiceRadius p 0 ^ (n - 1) ≤ 1 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hf := amiceRadius_zero_pow_sub_one_le_norm_factorial (p := p) (L := ℚ_[p]) hn
  rw [PowerSeries.coeff_exp_sub_one_of_ne_zero hn, norm_inv, ← div_eq_inv_mul]
  exact div_le_one_of_le₀ hf (norm_nonneg _)

/-- The coefficients of the formal logarithm series over $`\mathbb{Q}_p` satisfy
$`\|c_n\| r_0^{n - 1} \le 1`. -/
private theorem norm_coeff_log_mul_le (n : ℕ) :
    ‖PowerSeries.coeff n (PowerSeries.log ℚ_[p])‖ * amiceRadius p 0 ^ (n - 1) ≤ 1 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hf := amiceRadius_zero_pow_sub_one_le_norm_natCast (p := p) (L := ℚ_[p]) hn
  rw [PowerSeries.coeff_log_eq_neg_one_pow_div]
  simpa [div_eq_inv_mul] using div_le_one_of_le₀ hf (norm_nonneg _)

section NormedRing

variable {A : Type*} [NormedRing A] [NormedAlgebra ℚ_[p] A]

/-- If $`\|c\| r_0^{n - 1} \le 1`, then $`\|c \cdot x^n\| \le \|x\| (\|x\| / r_0)^{n - 1}` for
$`n \ne 0`. -/
private theorem norm_smul_pow_le_of_norm_mul_le (x : A) {c : ℚ_[p]} {n : ℕ} (hn : n ≠ 0)
    (hc : ‖c‖ * amiceRadius p 0 ^ (n - 1) ≤ 1) :
    ‖c • x ^ n‖ ≤ ‖x‖ * (‖x‖ / amiceRadius p 0) ^ (n - 1) := by
  have hr := amiceRadius_pos (p := p) 0
  refine (norm_smul_pow_le_mul_div_pow hr hn
    (norm_mul_pow_le_of_norm_mul_pow_sub_one_le hr.le (absurd · hn) hc) x).trans_eq ?_
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel, _root_.pow_succ]
  field_simp

/-- *The terms of the exponential series on its disc.* For $`n \ne 0`,
$`\|x^n / n!\| \le \|x\| (\|x\| / r_0)^{n - 1}`. When $`\|x\| < r_0` the terms decay geometrically,
and every term of degree at least two is strictly smaller than a nonzero {lean}`x`. -/
theorem norm_inv_factorial_smul_pow_le (x : A) {n : ℕ} (hn : n ≠ 0) :
    ‖(n ! : ℚ_[p])⁻¹ • x ^ n‖ ≤ ‖x‖ * (‖x‖ / amiceRadius p 0) ^ (n - 1) := by
  have hc := norm_coeff_exp_sub_one_mul_le (p := p) n
  rw [PowerSeries.coeff_exp_sub_one_of_ne_zero hn] at hc
  exact norm_smul_pow_le_of_norm_mul_le x hn hc

/-- *The terms of the logarithm series on the disc of radius $`r_0`.* For $`n \ne 0`,
$`\|(-1)^{n + 1} z^n / n\| \le \|z\| (\|z\| / r_0)^{n - 1}`. -/
theorem norm_neg_one_pow_div_natCast_smul_pow_le (z : A) {n : ℕ} (hn : n ≠ 0) :
    ‖((-1) ^ (n + 1) / n : ℚ_[p]) • z ^ n‖ ≤ ‖z‖ * (‖z‖ / amiceRadius p 0) ^ (n - 1) := by
  have hc := norm_coeff_log_mul_le (p := p) n
  rw [PowerSeries.coeff_log_eq_neg_one_pow_div] at hc
  exact norm_smul_pow_le_of_norm_mul_le z hn hc

/-- A point of the disc $`\|x\| < r_0` lies in the ball of convergence of the exponential series. -/
private theorem mem_eball_radius_expSeries {x : A} (hx : ‖x‖ < amiceRadius p 0) :
    x ∈ Metric.eball (0 : A) (expSeries ℚ_[p] A).radius := by
  refine lt_of_lt_of_le ?_ ofReal_amiceRadius_zero_le_radius_expSeries
  rw [edist_zero_right, ← ofReal_norm]
  exact (ENNReal.ofReal_lt_ofReal_iff (amiceRadius_pos 0)).mpr hx

/-- For $`\|x\| < r_0` and every natural number {lean}`n`, $`\|n \cdot x\| < r_0`. -/
private theorem norm_nsmul_lt_amiceRadius {x : A} (hx : ‖x‖ < amiceRadius p 0) (n : ℕ) :
    ‖n • x‖ < amiceRadius p 0 := by
  rw [← Nat.cast_smul_eq_nsmul ℚ_[p]]
  exact (norm_smul_le _ _).trans_lt <| (mul_le_of_le_one_left (norm_nonneg _)
    (IsUltrametricDist.norm_natCast_le_one ℚ_[p] n)).trans_lt hx

variable [CompleteSpace A]

/-- *The exponential as a series on its disc.* For $`\|x\| < r_0`, $`\exp x = \sum x^n / n!`. -/
theorem expSeries_hasSum_exp_of_norm_lt {x : A} (hx : ‖x‖ < amiceRadius p 0) :
    HasSum (fun n ↦ (n ! : ℚ_[p])⁻¹ • x ^ n) (exp x) :=
  expSeries_hasSum_exp_of_mem_ball' x (mem_eball_radius_expSeries hx)

/-- *The functional equation of the {lean}`p`-adic exponential for commuting elements.* If {lean}`x`
and {lean}`y` commute and $`\|x\|, \|y\| < r_0`, then {lean}`exp (x + y) = exp x * exp y`. -/
theorem exp_add_of_commute_of_norm_lt {x y : A} (hxy : Commute x y)
    (hx : ‖x‖ < amiceRadius p 0) (hy : ‖y‖ < amiceRadius p 0) : exp (x + y) = exp x * exp y :=
  exp_add_of_commute_of_mem_ball (𝕂 := ℚ_[p]) hxy (mem_eball_radius_expSeries hx)
    (mem_eball_radius_expSeries hy)

/-- The series of {lean}`exp x - 1` on the disc, with the coefficients of the formal series
$`\exp - 1`. -/
private theorem hasSum_exp_sub_one {x : A} (hx : ‖x‖ < amiceRadius p 0) :
    HasSum (fun n ↦ PowerSeries.coeff n (PowerSeries.exp ℚ_[p] - 1) • x ^ n) (exp x - 1) := by
  convert (expSeries_hasSum_exp_of_norm_lt hx).sub (hasSum_ite_eq 0 (1 : A)) using 1
  funext n
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp [hn, PowerSeries.coeff_exp_sub_one_of_ne_zero hn]

/-- For $`\|x\| < r_0` and every natural number {lean}`n`, {lean}`exp (n • x) = exp x ^ n`. -/
theorem exp_nsmul_of_norm_lt (n : ℕ) {x : A} (hx : ‖x‖ < amiceRadius p 0) :
    exp (n • x) = exp x ^ n := by
  induction n with
  | zero => rw [zero_smul, pow_zero, exp_zero]
  | succ n ih =>
    rw [succ_nsmul, pow_succ, exp_add_of_commute_of_norm_lt ((Commute.refl x).smul_left n)
      (norm_nsmul_lt_amiceRadius hx n) hx, ih]

variable [IsUltrametricDist A]

/-- On the open disc of radius {lean}`amiceRadius p 0`, the exponential preserves the distance
between any two points, even when they do not commute. -/
theorem norm_exp_sub_exp_of_norm_lt {x y : A} (hx : ‖x‖ < amiceRadius p 0)
    (hy : ‖y‖ < amiceRadius p 0) : ‖exp x - exp y‖ = ‖x - y‖ := by
  let ρ := amiceRadius p 0
  have hρ : 0 < ρ := amiceRadius_pos 0
  obtain ⟨r, hrmax, hrρ⟩ := exists_between (max_lt hx hy)
  have hr : 0 < r := (norm_nonneg x).trans_lt ((le_max_left _ _).trans_lt hrmax)
  have hs : HasSum (fun n ↦ (n ! : ℚ_[p])⁻¹ • (x ^ n - y ^ n)) (exp x - exp y) := by
    simpa only [smul_sub] using
      (expSeries_hasSum_exp_of_norm_lt hx).sub (expSeries_hasSum_exp_of_norm_lt hy)
  refine hs.norm_eq_of_geometric_tail (by simp) (by simp) ((div_lt_one hρ).2 hrρ) fun n ↦ ?_
  have hpow : ‖x ^ (n + 2) - y ^ (n + 2)‖ ≤ ‖x - y‖ / r * r ^ (n + 2) :=
    norm_pow_sub_pow_le_mul_pow (by positivity) ((le_max_left _ _).trans hrmax.le)
      ((le_max_right _ _).trans hrmax.le) (div_mul_cancel₀ _ hr.ne').symm.le (n + 2)
  have hn : n + 2 ≠ 0 := by omega
  have hindex : n + 2 - 1 = n + 1 := by omega
  have hc : ‖(((n + 2) ! : ℚ_[p])⁻¹)‖ * ρ ^ (n + 1) ≤ 1 := by
    simpa only [PowerSeries.coeff_exp_sub_one_of_ne_zero hn, hindex] using
      norm_coeff_exp_sub_one_mul_le (p := p) (n + 2)
  calc
    ‖(((n + 2) ! : ℚ_[p])⁻¹) • (x ^ (n + 2) - y ^ (n + 2))‖
        ≤ ‖(((n + 2) ! : ℚ_[p])⁻¹)‖ * (‖x - y‖ / r * r ^ (n + 2)) :=
      (norm_smul_le _ _).trans (mul_le_mul_of_nonneg_left hpow (norm_nonneg _))
    _ = (‖(((n + 2) ! : ℚ_[p])⁻¹)‖ * ρ ^ (n + 1)) * (‖x - y‖ * (r / ρ) ^ (n + 1)) := by
      rw [pow_succ r (n + 1), div_pow r ρ]
      field_simp [hr.ne', hρ.ne']
    _ ≤ ‖x - y‖ * (r / ρ) ^ (n + 1) := mul_le_of_le_one_left (by positivity) hc

/-- For $`\|x\| < r_0`, the distance from {lean}`exp x` to $`1` is $`\|x\|`. -/
theorem norm_exp_sub_one_of_norm_lt {x : A} (hx : ‖x‖ < amiceRadius p 0) :
    ‖exp x - 1‖ = ‖x‖ := by
  have hzero : ‖(0 : A)‖ < amiceRadius p 0 := by simpa only [norm_zero] using amiceRadius_pos 0
  simpa only [exp_zero, sub_zero] using norm_exp_sub_exp_of_norm_lt hx hzero

/-- For $`\|x\| < r_0`, the exponential {lean}`exp x` has norm one. -/
theorem norm_exp_of_norm_lt [NormOneClass A] {x : A} (hx : ‖x‖ < amiceRadius p 0) :
    ‖exp x‖ = 1 := by
  refine norm_eq_one_of_norm_one_sub_lt_one ?_
  rw [norm_sub_rev, norm_exp_sub_one_of_norm_lt hx]
  exact hx.trans (amiceRadius_lt_one 0)

/-- The series of {lean}`log y` on the open unit disc about $`1`, with the coefficients of the
formal logarithm. -/
private theorem hasSum_coeff_log_smul_pow {y : A} (hy : ‖y - 1‖ < 1) :
    HasSum (fun n ↦ PowerSeries.coeff n (PowerSeries.log ℚ_[p]) • (y - 1) ^ n) (log y) := by
  simpa only [PowerSeries.coeff_log_eq_neg_one_pow_div] using
    hasSum_log_of_norm_sub_one_lt_one ℚ_[p] hy

/-- *The {lean}`p`-adic logarithm preserves norms on the disc of radius $`r_0` about $`1`.* For
$`\|y - 1\| < r_0`, {lean}`‖log y‖ = ‖y - 1‖`. -/
theorem norm_log_of_norm_sub_one_lt {y : A} (hy : ‖y - 1‖ < amiceRadius p 0) :
    ‖log y‖ = ‖y - 1‖ :=
  (hasSum_log_of_norm_sub_one_lt_one ℚ_[p]
    (hy.trans (amiceRadius_lt_one 0))).norm_eq_of_geometric_tail
    (by simp) (by simp) ((div_lt_one (amiceRadius_pos 0)).2 hy) fun n ↦ by
      simpa using norm_neg_one_pow_div_natCast_smul_pow_le (p := p) (y - 1) (n := n + 2) (by omega)

/-- *The logarithm inverts the exponential on its disc.* For $`\|x\| < r_0`,
{lean}`log (exp x) = x`. -/
theorem log_exp_of_norm_lt {x : A} (hx : ‖x‖ < amiceRadius p 0) : log (exp x) = x := by
  have hy : ‖exp x - 1‖ < 1 := by
    rw [norm_exp_sub_one_of_norm_lt hx]
    exact hx.trans (amiceRadius_lt_one 0)
  exact PowerSeries.eq_of_hasSum_of_subst_eq_X (by simp)
    (PowerSeries.subst_log_exp_sub_one ℚ_[p])
    norm_coeff_log_mul_le norm_coeff_exp_sub_one_mul_le hx (hasSum_exp_sub_one hx)
    (hasSum_coeff_log_smul_pow (p := p) hy)

/-- *The exponential inverts the logarithm on the disc of radius $`r_0` about $`1`.* For
$`\|y - 1\| < r_0`, {lean}`exp (log y) = y`. -/
theorem exp_log_of_norm_sub_one_lt {y : A} (hy : ‖y - 1‖ < amiceRadius p 0) :
    exp (log y) = y := by
  have hl : ‖log y‖ < amiceRadius p 0 := by rwa [norm_log_of_norm_sub_one_lt hy]
  have hfg : (PowerSeries.exp ℚ_[p] - 1).subst (PowerSeries.log ℚ_[p]) = PowerSeries.X := by
    rw [PowerSeries.subst_sub PowerSeries.HasSubst.log, PowerSeries.subst_exp_log,
      PowerSeries.subst_one, add_sub_cancel_left]
  exact sub_left_injective <| PowerSeries.eq_of_hasSum_of_subst_eq_X (by simp) hfg
    norm_coeff_exp_sub_one_mul_le norm_coeff_log_mul_le hy
    (hasSum_coeff_log_smul_pow (p := p) (hy.trans (amiceRadius_lt_one 0))) (hasSum_exp_sub_one hl)


/-- The exponential is an isometry from the open disc of radius {lean}`amiceRadius p 0` about
$`0` onto the disc of the same radius about $`1`. Its inverse is the logarithm. -/
noncomputable def expDiscIsometryEquiv (p : ℕ) [Fact p.Prime] (A : Type*)
    [NormedRing A] [NormedAlgebra ℚ_[p] A] [CompleteSpace A] [IsUltrametricDist A] :
    Metric.ball (0 : A) (amiceRadius p 0) ≃ᵢ Metric.ball (1 : A) (amiceRadius p 0) where
  toFun x :=
    have hx : ‖(x : A)‖ < amiceRadius p 0 := mem_ball_zero_iff.mp x.property
    ⟨exp (x : A), mem_ball_iff_norm.mpr ((norm_exp_sub_one_of_norm_lt hx).symm ▸ hx)⟩
  invFun y :=
    have hy : ‖(y : A) - 1‖ < amiceRadius p 0 := mem_ball_iff_norm.mp y.property
    ⟨log (y : A), mem_ball_zero_iff.mpr ((norm_log_of_norm_sub_one_lt hy).symm ▸ hy)⟩
  left_inv x := Subtype.ext (log_exp_of_norm_lt (mem_ball_zero_iff.mp x.property))
  right_inv y := Subtype.ext (exp_log_of_norm_sub_one_lt (mem_ball_iff_norm.mp y.property))
  isometry_toFun := Isometry.of_dist_eq fun x y ↦
    calc
      dist (exp (x : A)) (exp (y : A)) = ‖exp (x : A) - exp (y : A)‖ := dist_eq_norm _ _
      _ = ‖(x : A) - (y : A)‖ := norm_exp_sub_exp_of_norm_lt
        (mem_ball_zero_iff.mp x.property) (mem_ball_zero_iff.mp y.property)
      _ = dist (x : A) (y : A) := (dist_eq_norm _ _).symm

/-- The forward map of {name}`expDiscIsometryEquiv` is the exponential. -/
@[simp] theorem expDiscIsometryEquiv_apply_coe
    (x : Metric.ball (0 : A) (amiceRadius p 0)) :
    (expDiscIsometryEquiv p A x : A) = exp (x : A) := (rfl)

/-- The inverse map of {name}`expDiscIsometryEquiv` is the logarithm. -/
@[simp] theorem expDiscIsometryEquiv_symm_apply_coe
    (y : Metric.ball (1 : A) (amiceRadius p 0)) :
    ((expDiscIsometryEquiv p A).symm y : A) = log (y : A) := (rfl)

variable (p A) in
/-- On a complete ultrametric normed $`\mathbb{Q}_p`-algebra, {name}`exp` and {name}`log` are
inverse maps between the open discs of radius {lean}`amiceRadius p 0` about $`0` and $`1`,
respectively (Koblitz, Chapter IV, §1). -/
noncomputable def expBallEquivOneBall :
    {x : A // ‖x‖ < amiceRadius p 0} ≃ {y : A // ‖y - 1‖ < amiceRadius p 0} where
  toFun x := ⟨exp (x : A),
    (norm_exp_sub_one_of_norm_lt x.property).trans_lt x.property⟩
  invFun y := ⟨log (y : A),
    (norm_log_of_norm_sub_one_lt y.property).trans_lt y.property⟩
  left_inv x := Subtype.ext (log_exp_of_norm_lt x.property)
  right_inv y := Subtype.ext (exp_log_of_norm_sub_one_lt y.property)

/-- The forward map of {name}`expBallEquivOneBall` is {name}`exp` on the disc about $`0`. -/
@[simp] theorem coe_expBallEquivOneBall_apply (x : {x : A // ‖x‖ < amiceRadius p 0}) :
    ↑(expBallEquivOneBall p A x) = exp (x : A) := by
  rw [expBallEquivOneBall, Equiv.coe_fn_mk]

/-- The inverse map of {name}`expBallEquivOneBall` is {name}`log` on the disc about $`1`. -/
@[simp] theorem coe_expBallEquivOneBall_symm_apply
    (y : {y : A // ‖y - 1‖ < amiceRadius p 0}) :
    ↑((expBallEquivOneBall p A).symm y) = log (y : A) := by
  rw [expBallEquivOneBall, Equiv.symm_mk, Equiv.coe_fn_mk]

/-- *Integer combinations of logarithms stay in the disc.* If $`0 < r \le r_0` and
$`\|\alpha_j - 1\| < r` for every $`j \in s`, then $`\left\|\sum_j n_j \log \alpha_j\right\| < r`
for all integers $`n_j`. -/
theorem norm_sum_intCast_mul_log_lt {ι : Type*} {s : Finset ι} {α : ι → A} {r : ℝ}
    (hr : 0 < r) (hr₀ : r ≤ amiceRadius p 0) (hα : ∀ j ∈ s, ‖α j - 1‖ < r) (n : ι → ℤ) :
    ‖∑ j ∈ s, (n j : A) * log (α j)‖ < r := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simpa using hr
  obtain ⟨j, hj, hle⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty hne
    fun j ↦ (n j : A) * log (α j)
  rw [← zsmul_eq_mul] at hle
  refine (hle.trans (IsUltrametricDist.norm_zsmul_le _ _)).trans_lt ?_
  rw [norm_log_of_norm_sub_one_lt ((hα j hj).trans_le hr₀)]
  exact hα j hj

/-- *The {lean}`p`-adic exponential is injective on its disc* $`\|x\| < r_0`: the logarithm is a
left inverse there. -/
theorem injOn_exp_ball : Set.InjOn (exp : A → A) (Metric.ball 0 (amiceRadius p 0)) :=
  fun x hx y hy hxy ↦ by
    rw [mem_ball_zero_iff] at hx hy
    rw [← log_exp_of_norm_lt hx, hxy, log_exp_of_norm_lt hy]

open scoped Function in
/-- The functional equation for finite sums of pairwise commuting elements: if the $`f(i)` commute
pairwise and $`\|f i\| < r_0` for every $`i \in s`, then {lean}`exp (∑ i ∈ s, f i)` is the product
of the $`\exp(f(i))`. -/
theorem exp_sum_of_commute_of_norm_lt {ι : Type*} (s : Finset ι) {f : ι → A}
    (h : (s : Set ι).Pairwise (Commute on f)) (hf : ∀ i ∈ s, ‖f i‖ < amiceRadius p 0) :
    exp (∑ i ∈ s, f i) =
      s.noncommProd (fun i ↦ exp (f i)) (h.mono' fun _ _ hij ↦ Commute.exp hij) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [exp_zero]
  | insert a s ha ih =>
    have hs : ∀ i ∈ s, ‖f i‖ < amiceRadius p 0 := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum : ‖∑ i ∈ s, f i‖ < amiceRadius p 0 := by
      rcases s.eq_empty_or_nonempty with rfl | hne
      · simpa using amiceRadius_pos (p := p) 0
      obtain ⟨i, hi, hle⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty hne f
      exact hle.trans_lt (hs i hi)
    have hcomm : Commute (f a) (∑ i ∈ s, f i) := Commute.sum_right _ _ _ fun i hi ↦
      h.forall₂ (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hi)
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha, Finset.sum_insert ha,
      exp_add_of_commute_of_norm_lt hcomm (hf a (Finset.mem_insert_self a s)) hsum,
      ih (h.mono <| Finset.subset_insert _ _) hs]

/-- *The logarithm turns products of commuting elements into sums on the disc of radius $`r_0`
about $`1`.* If {lean}`y` and {lean}`w` commute, $`\|y - 1\| < r_0` and $`\|w - 1\| < r_0`, then
{lean}`log (y * w) = log y + log w`. -/
theorem log_mul_of_commute_of_norm_sub_one_lt {y w : A} (hyw : Commute y w)
    (hy : ‖y - 1‖ < amiceRadius p 0) (hw : ‖w - 1‖ < amiceRadius p 0) :
    log (y * w) = log y + log w := by
  have hy' : ‖log y‖ < amiceRadius p 0 := by rwa [norm_log_of_norm_sub_one_lt hy]
  have hw' : ‖log w‖ < amiceRadius p 0 := by rwa [norm_log_of_norm_sub_one_lt hw]
  rw [← exp_log_of_norm_sub_one_lt hy, ← exp_log_of_norm_sub_one_lt hw,
    ← exp_add_of_commute_of_norm_lt hyw.log hy' hw', log_exp_of_norm_lt
      ((IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hy' hw')),
    log_exp_of_norm_lt hy', log_exp_of_norm_lt hw']

/-- For $`\|t\| < r_0`, the logarithm preserves the norm: {lean}`‖log (1 + t)‖ = ‖t‖`. -/
private theorem norm_log_one_add_of_norm_lt {t : A} (ht : ‖t‖ < amiceRadius p 0) :
    ‖log (1 + t)‖ = ‖t‖ := by
  rw [norm_log_of_norm_sub_one_lt (by simpa using ht), add_sub_cancel_left]

/-- For $`\|t\| < r_0` and $`x \in \mathbb{Z}_p`, $`x \cdot \log (1 + t)` lies in the disc of radius
$`r_0`. -/
private theorem norm_coe_smul_log_one_add_lt {t : A} (ht : ‖t‖ < amiceRadius p 0) (x : ℤ_[p]) :
    ‖(x : ℚ_[p]) • log (1 + t)‖ < amiceRadius p 0 :=
  (norm_smul_le _ _).trans_lt <| (mul_le_of_le_one_left (norm_nonneg _) x.norm_le_one).trans_lt <|
    (norm_log_one_add_of_norm_lt ht).trans_lt ht

/-- *The binomial power as an exponential.* In a complete ultrametric normed algebra over
$`\mathbb{Q}_p`, for $`\|t\| < r_0` and $`x \in \mathbb{Z}_p`, the continuous additive character
$`x \mapsto (1 + t)^x` ({name}`PadicInt.addChar_of_value_at_one`) is
$`x \mapsto \exp (x \log (1 + t))`. -/
theorem addChar_of_value_at_one_eq_exp_smul_log [Algebra ℤ_[p] A] [IsBoundedSMul ℤ_[p] A] {t : A}
    (ht : ‖t‖ < amiceRadius p 0) (x : ℤ_[p]) :
    PadicInt.addChar_of_value_at_one t
      (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (ht.trans (amiceRadius_lt_one 0))) x =
      exp ((x : ℚ_[p]) • log (1 + t)) := by
  have hL : ‖log (1 + t)‖ < amiceRadius p 0 := (norm_log_one_add_of_norm_lt ht).trans_lt ht
  -- Both sides are continuous in `x` and agree with `(1 + t) ^ n` at natural numbers `n`.
  have hcont : Continuous fun x : ℤ_[p] ↦ exp ((x : ℚ_[p]) • log (1 + t)) :=
    (continuousOn_exp (𝕂 := ℚ_[p])).comp_continuous
      (continuous_subtypeVal.smul continuous_const) fun x ↦
      mem_eball_radius_expSeries (norm_coe_smul_log_one_add_lt ht x)
  refine congrFun (PadicInt.denseRange_natCast.equalizer
    (PadicInt.continuous_addChar_of_value_at_one _) hcont (funext fun n ↦ ?_)) x
  simp only [Function.comp_apply, PadicInt.coe_natCast, Nat.cast_smul_eq_nsmul]
  rw [← nsmul_one, AddChar.map_nsmul_eq_pow, PadicInt.addChar_of_value_at_one_def,
    exp_nsmul_of_norm_lt n hL, exp_log_of_norm_sub_one_lt (by simpa using ht), add_comm]

/-- In every complete ultrametric normed algebra over $`\mathbb{Q}_p`, the binomial power satisfies
$`\|(1 + t)^x - 1\| = \|x\| \|t\|` for $`\|t\| < r_0` and $`x \in \mathbb{Z}_p`. -/
theorem norm_addChar_of_value_at_one_sub_one [Algebra ℤ_[p] A] [IsBoundedSMul ℤ_[p] A] {t : A}
    (ht : ‖t‖ < amiceRadius p 0) (x : ℤ_[p]) :
    ‖PadicInt.addChar_of_value_at_one t
      (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (ht.trans (amiceRadius_lt_one 0))) x - 1‖ =
      ‖x‖ * ‖t‖ := by
  rw [addChar_of_value_at_one_eq_exp_smul_log ht x,
    norm_exp_sub_one_of_norm_lt (norm_coe_smul_log_one_add_lt ht x), norm_smul,
    norm_log_one_add_of_norm_lt ht, PadicInt.norm_def]

end NormedRing

section NormedCommRing

variable {A : Type*} [NormedCommRing A] [NormedAlgebra ℚ_[p] A] [CompleteSpace A]

/-- *The functional equation of the {lean}`p`-adic exponential.* For $`\|x\|, \|y\| < r_0`,
{lean}`exp (x + y) = exp x * exp y`. -/
theorem exp_add_of_norm_lt {x y : A} (hx : ‖x‖ < amiceRadius p 0)
    (hy : ‖y‖ < amiceRadius p 0) : exp (x + y) = exp x * exp y :=
  exp_add_of_commute_of_norm_lt (Commute.all x y) hx hy

variable [IsUltrametricDist A]

/-- The functional equation for finite sums: if $`\|f i\| < r_0` for every $`i \in s`, then
{lean}`exp (∑ i ∈ s, f i) = ∏ i ∈ s, exp (f i)`. -/
theorem exp_sum_of_norm_lt {ι : Type*} (s : Finset ι) {f : ι → A}
    (hf : ∀ i ∈ s, ‖f i‖ < amiceRadius p 0) : exp (∑ i ∈ s, f i) = ∏ i ∈ s, exp (f i) := by
  rw [exp_sum_of_commute_of_norm_lt s (fun _ _ _ _ _ ↦ Commute.all _ _) hf,
    Finset.noncommProd_eq_prod]

/-- *The logarithm turns products into sums on the disc of radius $`r_0` about $`1`.* For
$`\|y - 1\| < r_0` and $`\|w - 1\| < r_0`, {lean}`log (y * w) = log y + log w`. -/
theorem log_mul_of_norm_sub_one_lt {y w : A} (hy : ‖y - 1‖ < amiceRadius p 0)
    (hw : ‖w - 1‖ < amiceRadius p 0) : log (y * w) = log y + log w :=
  log_mul_of_commute_of_norm_sub_one_lt (Commute.all y w) hy hw

end NormedCommRing

/-- For $`\|x\| < r_0` and every integer {lean}`n`, {lean}`exp (n • x) = exp x ^ n`, in every
complete normed division ring over $`\mathbb{Q}_p`. -/
theorem exp_zsmul_of_norm_lt {L : Type*} [NormedDivisionRing L] [NormedAlgebra ℚ_[p] L]
    [CompleteSpace L] (n : ℤ) {x : L} (hx : ‖x‖ < amiceRadius p 0) : exp (n • x) = exp x ^ n := by
  obtain ⟨n, rfl | rfl⟩ := n.eq_nat_or_neg
  · simpa using exp_nsmul_of_norm_lt n hx
  · rw [neg_smul, natCast_zsmul, exp_neg_of_mem_ball ℚ_[p]
      (mem_eball_radius_expSeries (norm_nsmul_lt_amiceRadius hx n)),
      exp_nsmul_of_norm_lt n hx, zpow_neg, zpow_natCast]

/-- *Integer combinations of logarithms of units near $`1`.* If $`\|\alpha_j - 1\| < r_0` for every
$`j \in s`, then $`\exp\left(\sum_j n_j \log \alpha_j\right) = \prod_j \alpha_j^{n_j}` for all
integers $`n_j`. -/
theorem _root_.Finset.exp_sum_intCast_mul_log {L : Type*} [NormedField L] [NormedAlgebra ℚ_[p] L]
    [CompleteSpace L] {ι : Type*} (s : Finset ι) {α : ι → L}
    (hα : ∀ j ∈ s, ‖α j - 1‖ < amiceRadius p 0) (n : ι → ℤ) :
    exp (∑ j ∈ s, (n j : L) * log (α j)) = ∏ j ∈ s, α j ^ n j := by
  have := IsUltrametricDist.of_normedAlgebra ℚ_[p] (L := L)
  have hlog (j : ι) (hj : j ∈ s) : ‖log (α j)‖ < amiceRadius p 0 :=
    (norm_log_of_norm_sub_one_lt (hα j hj)).trans_lt (hα j hj)
  simp_rw [← zsmul_eq_mul]
  rw [exp_sum_of_norm_lt (p := p) s fun j hj ↦
    (IsUltrametricDist.norm_zsmul_le _ _).trans_lt (hlog j hj)]
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  rw [exp_zsmul_of_norm_lt _ (hlog j hj), exp_log_of_norm_sub_one_lt (hα j hj)]

end TauCeti
