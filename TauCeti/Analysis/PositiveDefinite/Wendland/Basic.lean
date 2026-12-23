/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Algebra.Polynomial.Derivative
import scripts.DocRoles

set_option doc.verso true

/-!
# Wendland's functions as piecewise polynomials

The truncated power $`(1 - r)_+^{\mathcal{l}}` ({forward}`TauCeti.wendlandTruncatedPower`),
Wendland's operator $`(I \varphi)(r) = \int_r^{\infty} t \varphi(t) dt`
({forward}`TauCeti.radialIntegral`) and Wendland's functions
$`\varphi_{d,k} = I^k (1 - r)_+^{\lfloor d/2\rfloor + k + 1}` ({forward}`TauCeti.wendland`), with
the computation that shows that $`\varphi_{d,k}` is a polynomial of degree exactly
$`\lfloor d/2\rfloor + 3k + 1` on $`[0, 1]` and vanishes on $`[1, \infty)`. So the radial kernels
$`x \mapsto \varphi_{d,k}(\|x\|)`, which only involve radii $`r \ge 0`, are supported in the closed
unit ball. As functions on all of $`\mathbb{R}` the $`\varphi_{d,k}` are not compactly supported in
general: $`\varphi_{d,0}(r) = (1 - r)^{\lfloor d/2\rfloor + 1}` for every $`r \le 1`.

The integral {forward_lean (ns := TauCeti)}`radialIntegral φ r` is a Bochner integral over
$`(r, \infty)`, so it is the junk value $`0` when $`t \mapsto t \varphi(t)` is not integrable there.
The truncated powers of exponent $`\mathcal{l} \ge 1` and their iterates under $`I` vanish beyond
$`1`; the truncated power of exponent $`0` is the constant $`1`.

## Main definitions

* {forward_lean}`TauCeti.wendlandTruncatedPower ℓ r = max (1 - r) 0 ^ ℓ`.
* {forward_lean (ns := TauCeti)}`TauCeti.radialIntegral φ r = ∫ t in Set.Ioi r, t * φ t`.
* {forward_lean (ns := TauCeti)}`TauCeti.wendland d k = radialIntegral^[k] (wendlandTruncatedPower (d / 2 + k + 1))`.

## Main results

* {forward}`TauCeti.radialIntegral_eq_sub_of_hasDerivAt`: for $`r \le 1` and a profile vanishing on
  $`(1, \infty)` such that $`t \mapsto t \varphi(t)` is interval integrable on $`[r, 1]`,
  {forward_lean (ns := TauCeti)}`radialIntegral φ r = F 1 - F r` for every antiderivative $`F`
  of $`t \varphi(t)` on $`[r, 1]`.
* {forward}`TauCeti.exists_eqOn_radialIntegral`: if $`\varphi` vanishes on $`(1, \infty)` and agrees
  with a nonzero polynomial $`p` on $`[a, 1]`, then {forward_lean (ns := TauCeti)}`radialIntegral φ`
  vanishes on $`[1, \infty)` and agrees on $`[a, 1]` with a polynomial of degree $`\deg p + 2`.
* {forward}`TauCeti.radialIntegral_wendlandTruncatedPower`: for $`\mathcal{l} \ge 1`,
  $`I (1 - r)_+^{\mathcal{l}} = (1 - r)_+^{\mathcal{l}+1} ((\mathcal{l} + 1) r + 1) / ((\mathcal{l} + 1)(\mathcal{l} + 2))`
  for every real $`r`.
* {forward}`TauCeti.wendland_eq_polynomial`: on $`[0, 1]` the function $`\varphi_{d,k}` agrees with
  a polynomial of degree $`\lfloor d/2\rfloor + 3k + 1`, and it vanishes on $`[1, \infty)`
  (Wendland, Theorems 9.12-9.13).
* {forward}`TauCeti.wendland_one`: closed form of $`\varphi_{d,1}` for every real $`r` (Wendland,
  Corollary 9.14).

## References

* H. Wendland, _Scattered Data Approximation_, Cambridge University Press, 2005, Definition 9.4,
  p. 121, Definition 9.11, Theorems 9.12-9.13, p. 128, and Corollary 9.14, p. 129.
-/

public section

open MeasureTheory Set Polynomial

namespace TauCeti

/-! ### Truncated powers -/

/-- The truncated power $`(1 - r)_+^{\mathcal{l}} = \max (1 - r) 0^{\mathcal{l}}`. For
$`\mathcal{l} = 0` it is the constant $`1`. -/
noncomputable def wendlandTruncatedPower (ℓ : ℕ) (r : ℝ) : ℝ :=
  max (1 - r) 0 ^ ℓ

/-- The defining formula of {name}`wendlandTruncatedPower`. -/
theorem wendlandTruncatedPower_def (ℓ : ℕ) (r : ℝ) :
    wendlandTruncatedPower ℓ r = max (1 - r) 0 ^ ℓ := by
  rw [wendlandTruncatedPower]

/-- The truncated power of exponent $`0` is the constant $`1`. -/
@[simp]
theorem wendlandTruncatedPower_zero (r : ℝ) : wendlandTruncatedPower 0 r = 1 := by
  rw [wendlandTruncatedPower_def, pow_zero]

/-- On $`(-\infty, 1]` the truncated power is the power $`(1 - r)^{\mathcal{l}}`. -/
theorem wendlandTruncatedPower_of_le_one (ℓ : ℕ) {r : ℝ} (hr : r ≤ 1) :
    wendlandTruncatedPower ℓ r = (1 - r) ^ ℓ := by
  rw [wendlandTruncatedPower_def, max_eq_left (sub_nonneg.2 hr)]

/-- For $`\mathcal{l} \ne 0` the truncated power vanishes on $`[1, \infty)`. -/
theorem wendlandTruncatedPower_of_one_le {ℓ : ℕ} (hℓ : ℓ ≠ 0) {r : ℝ} (hr : 1 ≤ r) :
    wendlandTruncatedPower ℓ r = 0 := by
  rw [wendlandTruncatedPower_def, max_eq_right (sub_nonpos.2 hr), zero_pow hℓ]

/-- The truncated power is nonnegative. -/
@[bound]
theorem wendlandTruncatedPower_nonneg (ℓ : ℕ) (r : ℝ) : 0 ≤ wendlandTruncatedPower ℓ r := by
  rw [wendlandTruncatedPower_def]
  exact pow_nonneg (le_max_right _ _) ℓ

/-- The truncated power is continuous. -/
@[fun_prop]
theorem continuous_wendlandTruncatedPower (ℓ : ℕ) : Continuous (wendlandTruncatedPower ℓ) := by
  simp_rw [funext (wendlandTruncatedPower_def ℓ)]
  fun_prop

/-! ### Wendland's operator -/

/-- Wendland's operator $`(I \varphi)(r) = \int_r^{\infty} t \varphi(t) dt`, a Bochner integral over
$`(r, \infty)`: it is the junk value $`0` where $`t \mapsto t \varphi(t)` is not integrable on
$`(r, \infty)`. -/
noncomputable def radialIntegral (φ : ℝ → ℝ) (r : ℝ) : ℝ :=
  ∫ t in Ioi r, t * φ t

/-- The defining formula of {name}`radialIntegral`. -/
theorem radialIntegral_def (φ : ℝ → ℝ) (r : ℝ) :
    radialIntegral φ r = ∫ t in Ioi r, t * φ t := by
  rw [radialIntegral]

/-- If {lean}`φ` vanishes on $`(r, \infty)`, then {lean}`radialIntegral φ r = 0`. -/
theorem radialIntegral_eq_zero {φ : ℝ → ℝ} {r : ℝ} (h : ∀ t, r < t → φ t = 0) :
    radialIntegral φ r = 0 := by
  rw [radialIntegral_def]
  exact setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ by rw [h t ht, mul_zero]

/-- *Wendland's operator by an antiderivative.* Let {lean}`φ` vanish on $`(1, \infty)`, let
$`r \le 1`, and let {lean}`F` be an antiderivative of $`t \mapsto t \varphi(t)` on $`[r, 1]`, with
$`t \varphi(t)` interval integrable on $`[r, 1]`. Then {lean}`radialIntegral φ r = F 1 - F r`. -/
theorem radialIntegral_eq_sub_of_hasDerivAt {φ F : ℝ → ℝ} {r : ℝ} (hr : r ≤ 1)
    (hφ : ∀ t, 1 < t → φ t = 0) (hF : ∀ t ∈ Icc r 1, HasDerivAt F (t * φ t) t)
    (hint : IntervalIntegrable (fun t ↦ t * φ t) volume r 1) :
    radialIntegral φ r = F 1 - F r := by
  rw [radialIntegral_def, ← intervalIntegral.integral_eq_sub_of_hasDerivAt
    (by rwa [uIcc_of_le hr]) hint, intervalIntegral.integral_of_le hr]
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self
    fun t ht ↦ ?_
  rw [hφ t (not_le.1 fun h ↦ ht.2 ⟨ht.1, h⟩), mul_zero]

/-- *Wendland's operator on piecewise polynomials.* If {lean}`φ` vanishes on $`(1, \infty)` and
agrees on $`[r, 1]` with a polynomial {lean}`p`, $`r \le 1`, and {lean}`derivative Q = X * p`, then
{lean}`radialIntegral φ r` $`= Q(1) - Q(r)`. -/
theorem radialIntegral_eq_eval_sub {φ : ℝ → ℝ} {p Q : ℝ[X]} (hQ : derivative Q = X * p)
    {r : ℝ} (hr : r ≤ 1) (hφ : ∀ t, 1 < t → φ t = 0) (hp : EqOn φ p.eval (Icc r 1)) :
    radialIntegral φ r = Q.eval 1 - Q.eval r := by
  refine radialIntegral_eq_sub_of_hasDerivAt (F := fun t ↦ Q.eval t) hr hφ (fun t ht ↦ ?_) ?_
  · simpa [hQ, hp ht] using Q.hasDerivAt t
  · refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hr]
    exact (Polynomial.continuous (X * p)).continuousOn.congr fun t ht ↦ by simp [hp ht]

/-- *Wendland's operator raises the degree by two.* If {lean}`φ` vanishes on $`(1, \infty)` and
agrees on $`[a, 1]` with a nonzero polynomial {lean}`p`, then {lean}`radialIntegral φ` vanishes on
$`[1, \infty)` and agrees on $`[a, 1]` with a polynomial of degree $`\deg p + 2`. -/
theorem exists_eqOn_radialIntegral {φ : ℝ → ℝ} {p : ℝ[X]} (hp₀ : p ≠ 0) {a : ℝ}
    (hφ : ∀ t, 1 < t → φ t = 0) (hp : EqOn φ p.eval (Icc a 1)) :
    (∃ q : ℝ[X], q.natDegree = p.natDegree + 2 ∧ EqOn (radialIntegral φ) q.eval (Icc a 1)) ∧
      ∀ r, 1 ≤ r → radialIntegral φ r = 0 := by
  refine ⟨?_, fun r hr ↦ radialIntegral_eq_zero fun t ht ↦ hφ t (hr.trans_lt ht)⟩
  obtain ⟨Q, hQ⟩ := derivative_surjective (X * p)
  have hXp : (X * p).natDegree = p.natDegree + 1 := by
    rw [natDegree_X_mul hp₀]
  have hQdeg : Q.natDegree = p.natDegree + 2 := by
    have := natDegree_derivative Q
    rw [hQ, hXp] at this
    omega
  refine ⟨C (Q.eval 1) - Q, ?_, fun r hr ↦ ?_⟩
  · rw [natDegree_sub, natDegree_sub_C, hQdeg]
  · rw [radialIntegral_eq_eval_sub hQ hr.2 hφ (hp.mono (Icc_subset_Icc_left hr.1))]
    simp

/-- On $`[a, 1]` the iterates $`I^k` of Wendland's operator on the truncated power
$`(1 - r)_+^{\mathcal{l}}`, $`\mathcal{l} \ge 1`, agree with a polynomial of degree
$`\mathcal{l} + 2k`, and they vanish on $`[1, \infty)`. -/
theorem exists_eqOn_iterate_radialIntegral_wendlandTruncatedPower {ℓ : ℕ} (hℓ : ℓ ≠ 0) (a : ℝ)
    (k : ℕ) :
    (∃ q : ℝ[X], q.natDegree = ℓ + 2 * k ∧
      EqOn (radialIntegral^[k] (wendlandTruncatedPower ℓ)) q.eval (Icc a 1)) ∧
      ∀ r, 1 ≤ r → radialIntegral^[k] (wendlandTruncatedPower ℓ) r = 0 := by
  induction k with
  | zero =>
    refine ⟨⟨(1 - X) ^ ℓ, ?_, fun r hr ↦ ?_⟩, fun r hr ↦ wendlandTruncatedPower_of_one_le hℓ hr⟩
    · have h : (1 : ℝ[X]).natDegree < (X : ℝ[X]).natDegree := by simp
      simp [natDegree_pow, natDegree_sub_eq_right_of_natDegree_lt h]
    · simp [wendlandTruncatedPower_of_le_one ℓ hr.2]
  | succ k ih =>
    obtain ⟨⟨q, hq, hqφ⟩, h1⟩ := ih
    have hq₀ : q ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by omega)
    obtain ⟨⟨q', hq', hq'φ⟩, h1'⟩ :=
      exists_eqOn_radialIntegral hq₀ (fun t ht ↦ h1 t ht.le) hqφ
    rw [Function.iterate_succ_apply']
    exact ⟨⟨q', by omega, hq'φ⟩, h1'⟩

/-- *Wendland's operator on a truncated power.* For $`\mathcal{l} \ge 1` and every real {lean}`r`,
$`I (1 - r)_+^{\mathcal{l}} = (1 - r)_+^{\mathcal{l}+1} ((\mathcal{l} + 1) r + 1) / ((\mathcal{l} + 1)(\mathcal{l} + 2))`.
For $`\mathcal{l} = 0` the profile is the constant $`1` and {name}`radialIntegral` is the junk value
$`0`. -/
theorem radialIntegral_wendlandTruncatedPower {ℓ : ℕ} (hℓ : ℓ ≠ 0) (r : ℝ) :
    radialIntegral (wendlandTruncatedPower ℓ) r =
      wendlandTruncatedPower (ℓ + 1) r * ((ℓ + 1) * r + 1) / ((ℓ + 1) * (ℓ + 2)) := by
  rcases le_total 1 r with hr | hr
  · rw [radialIntegral_eq_zero fun t ht ↦ wendlandTruncatedPower_of_one_le hℓ (hr.trans ht.le),
      wendlandTruncatedPower_of_one_le (Nat.succ_ne_zero ℓ) hr, zero_mul, zero_div]
  have hℓ₁ : (ℓ : ℝ) + 1 ≠ 0 := by positivity
  have hℓ₂ : (ℓ : ℝ) + 2 ≠ 0 := by positivity
  let F : ℝ → ℝ := fun t ↦ -((1 - t) ^ (ℓ + 1) * ((ℓ + 1) * t + 1) / ((ℓ + 1) * (ℓ + 2)))
  have hF : ∀ t ∈ Icc r 1, HasDerivAt F (t * wendlandTruncatedPower ℓ t) t := by
    intro t ht
    have h := (HasDerivAt.mul (((hasDerivAt_id t).const_sub 1).pow (ℓ + 1))
      (((hasDerivAt_id t).const_mul ((ℓ : ℝ) + 1)).add_const 1)).div_const
      (((ℓ : ℝ) + 1) * (ℓ + 2)) |>.neg
    convert h using 1
    · funext x
      simp [F]
    · simp only [wendlandTruncatedPower_of_le_one ℓ ht.2, id, Pi.pow_apply, Nat.add_sub_cancel,
        pow_succ]
      field_simp
      push_cast
      ring
  rw [radialIntegral_eq_sub_of_hasDerivAt hr
    (fun t ht ↦ wendlandTruncatedPower_of_one_le hℓ ht.le) hF
    (by apply Continuous.intervalIntegrable; fun_prop), wendlandTruncatedPower_of_le_one _ hr]
  simp [F]

/-! ### Wendland's functions -/

/-- Wendland's function $`\varphi_{d,k} = I^k (1 - r)_+^{\lfloor d/2\rfloor + k + 1}`, iterating
{name}`radialIntegral` on {name}`wendlandTruncatedPower`. -/
noncomputable def wendland (d k : ℕ) : ℝ → ℝ :=
  radialIntegral^[k] (wendlandTruncatedPower (d / 2 + k + 1))

/-- The defining formula of {name}`wendland`. -/
theorem wendland_def (d k : ℕ) :
    wendland d k = radialIntegral^[k] (wendlandTruncatedPower (d / 2 + k + 1)) := by
  rw [wendland]

/-- $`\varphi_{d,0}` is the truncated power $`(1 - r)_+^{\lfloor d/2\rfloor + 1}`. -/
@[simp]
theorem wendland_zero (d : ℕ) : wendland d 0 = wendlandTruncatedPower (d / 2 + 1) := by
  rw [wendland_def, Function.iterate_zero, id, Nat.add_zero]

/-- *Wendland's functions are piecewise polynomials* (Wendland, Theorems 9.12-9.13). On $`[0, 1]`
the function $`\varphi_{d,k}` agrees with a polynomial of degree exactly
$`\lfloor d/2\rfloor + 3k + 1`, and it vanishes on $`[1, \infty)`. -/
theorem wendland_eq_polynomial (d k : ℕ) :
    (∃ p : ℝ[X], p.natDegree = d / 2 + 3 * k + 1 ∧ EqOn (wendland d k) p.eval (Icc 0 1)) ∧
      ∀ r, 1 ≤ r → wendland d k r = 0 := by
  have h := exists_eqOn_iterate_radialIntegral_wendlandTruncatedPower (ℓ := d / 2 + k + 1)
    (Nat.succ_ne_zero _) 0 k
  rw [← wendland_def] at h
  obtain ⟨⟨p, hp, hpφ⟩, h1⟩ := h
  exact ⟨⟨p, by omega, hpφ⟩, h1⟩

/-- *The closed form of $`\varphi_{d,1}`* (Wendland, Corollary 9.14). With
$`\mathcal{l} = \lfloor d/2\rfloor + 2`,
$`\varphi_{d,1}(r) = (1 - r)_+^{\mathcal{l}+1} ((\mathcal{l} + 1) r + 1) / ((\mathcal{l} + 1)(\mathcal{l} + 2))`
for every real {lean}`r`. -/
theorem wendland_one (d : ℕ) (r : ℝ) :
    wendland d 1 r = max (1 - r) 0 ^ (d / 2 + 3) * ((d / 2 + 3 : ℕ) * r + 1) /
      (((d / 2 + 3 : ℕ) : ℝ) * ((d / 2 + 4 : ℕ) : ℝ)) := by
  rw [wendland_def, Function.iterate_one,
    radialIntegral_wendlandTruncatedPower (ℓ := d / 2 + 1 + 1) (by omega),
    wendlandTruncatedPower_def]
  push_cast
  ring

end TauCeti
