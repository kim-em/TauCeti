/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Transcendental.Baker.Delta
public import TauCeti.NumberTheory.Transcendental.Baker.Padic.Delta
public import TauCeti.RingTheory.PowerSeries.Exp.Padic.Polynomial
public import TauCeti.RingTheory.PowerSeries.Weierstrass.Schwarz
import Mathlib.Analysis.Normed.Algebra.Ultra
import TauCeti.RingTheory.PowerSeries.GaussNorm.FiniteSum
import TauCeti.RingTheory.PowerSeries.HasseDeriv.GaussNorm
import TauCeti.NumberTheory.Padics.IntegerGrid
import TauCeti.NumberTheory.Padics.PadicInt.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Extrapolation of Yu's auxiliary functions

In the main inductive argument of Yu's $`p`-adic method for linear forms in logarithms, the
auxiliary function is split, according to the Kummer classes of its exponents, into functions of
the shape

$`f(z; \tau_0, \tau) = \sum_l a_l (D^{(\tau_0)} P_l)(z) \prod_i \Delta(w_{l i}; \tau(i)) \exp(z x_l)`,
$`x_l = \sum_i w_{l i} \ell(i)`,

where $`\Delta(X; k) = (X + 1) \cdots (X + k) / k!` is Baker's binomial polynomial, $`D^(\tau_0^)`
is the $`\tau_0`-th Hasse derivative and the $`w_{l i}` are $`p`-adic integers. Up to the unit
factor $`q^{J \tau_0}`, Yu's function $`f_{J,t}(z, \tau)` of (2.72) is of this shape: $`l` runs over
the exponent vectors $`\lambda` of the class $`t`, $`a_l = p^{(J)}(\lambda)`,
$`P_l = \Delta(q^{-J} X + \lambda_{-1}; L_{-1} + 1)^{\lambda_0 + 1}`,
$`w_{l i} = b_n \lambda_i - b_i \lambda_n` and
$`\mathcal{l} i = \log (\alpha_i^{p^{\kappa}} \zeta^{r i}) / b_n`, so that
$`x_l = \sum_i \gamma_i \log(\alpha_i^{p^{\kappa}} \zeta^{r(i)})` with Yu's
$`\gamma_i = \lambda_i - (b_i / b_n) \lambda_n`. Each step of Yu's Lemma 2.3 assumes that these
functions vanish on a grid of integers for all orders $`\tau_0 + \sum_i \tau(i) \le T` and bounds
them at every other $`p`-adic integer, for the smaller orders, by the Schwarz lemma; these upper
bounds are then compared with Liouville-type lower bounds for nonzero algebraic values. This file
proves the upper bounds.

* *Transfer to the derivatives.* By the Leibniz rule, the $`t`-th Hasse derivative of
  $`z \mapsto f(z; \tau_0, \tau)` at $`b` is a combination of the sums
  $`\sum_l a_l (D^{(u + \tau_0)} P_l)(b) \prod_i \Delta(w_{l i}; \tau(i)) x_l^v \exp(b x_l)` with
  $`u + v = t`. The power $`x_l^v` is a polynomial of degree $`v` in $`w_l`, and the products
  $`\prod_i \Delta(X(i); k(i))` with $`\sum_i k(i) \le N` span the polynomials of total degree at
  most $`N` ({name}`Polynomial.Sequence.span_prod_aeval_X_eq_restrictTotalDegree` for
  {name}`TauCeti.bakerDeltaSequence`). So the vanishing of $`f(b; \tau_0', \tau')` for
  $`\tau_0' + \sum_i \tau'(i) \le T` makes these derivatives vanish whenever
  $`t + \tau_0 + \sum_i \tau(i) \le T`
  ({name}`TauCeti.sum_algebraMap_prod_aeval_multichoose_mul_pow_mul_eq_zero`).
* *Schwarz lemma.* If $`\|x_l\| c < p^{-1 / (p - 1)}`, then $`z \mapsto f(z; \tau_0, \tau)` is the
  value of a power series restricted at $`c` whose Gauss norm is at most $`c^-\tau_0 A`, for any
  bound $`\|a_l\| \|[X^j] P_l\| c^j \le A`, because $`\|\Delta(w; k)\| \le 1` at $`p`-adic integers
  $`w`. The Schwarz lemma
  {name}`PowerSeries.IsRestricted.norm_evalAt_le_gaussNorm_mul_prod_pow_of_norm_le_imp` then gives
  $`\|f(z; \tau_0, \tau)\| \le c^{-\tau_0} A \prod_{b \in g} (\|z - b\| / c)^{T + 1 - \tau_0 - \sum_i \tau(i)}`
  on the closed disc of radius $`c`. In Yu's normalization the radius $`c` is $`p^{\theta}`, where
  the rescaled function $`F_{J,t}(z, \tau)` of (2.81) is normal.

On Yu's grid of the integers $`0 \le j < N` not divisible by an auxiliary integer $`q` prime to
$`p`, the interpolation denominator is at most $`\|\lfloor N / q\rfloor!\|^{q - 1}`
({name}`PadicInt.norm_prod_filter_not_dvd_sub_le`), and
{name}`PowerSeries.IsRestricted.norm_evalAt_le_gaussNorm_mul_norm_factorial_pow` gives the bound in
the form of Yu's Lemma 1.2.

## Main results

* {forward}`TauCeti.Yu.norm_sum_mul_eval_hasseDeriv_mul_prod_aeval_multichoose_mul_exp_le`: the
  extrapolation bound on a closed disc, for an arbitrary finite set of vanishing points.
* {forward (full := TauCeti.Yu.norm_sum_mul_eval_hasseDeriv_mul_prod_aeval_multichoose_mul_exp_le_mul_norm_factorial_pow)}`Yu.norm_sum_mul_eval_hasseDeriv_mul_prod_aeval_multichoose_mul_exp_le_mul_norm_factorial_pow`
  (in namespace TauCeti): its explicit form on Yu's grid, at $`p`-adic integers.

## References

* K. Yu, _Linear forms in p-adic logarithms. II_, Compositio Math. 74 (1990), 15–113, §2.4,
  (2.72), Lemma 2.3 and (2.80)–(2.85) in its proof, and Lemma 1.2.
-/

public section

open Finset NormedSpace Polynomial
open scoped Nat

namespace TauCeti

namespace Yu

/-- The weighted coefficients at radius {lean}`c` of $`r b D^(\tau_0^) P`, with $`\|r\| \le 1`, are
at most $`c^-\tau_0` times any common bound for those of {lean}`C b * P`. -/
private theorem norm_coeff_C_mul_hasseDeriv_mul_pow_le {K : Type*} [NormedField K]
    [IsUltrametricDist K] {c : ℝ} (hc : 0 < c) {r b : K} (hr : ‖r‖ ≤ 1) {P : K[X]} {A : ℝ}
    (hA : ∀ j, ‖b‖ * ‖P.coeff j‖ * c ^ j ≤ A) (τ₀ j : ℕ) :
    ‖(C (b * r) * hasseDeriv τ₀ P).coeff j‖ * c ^ j ≤ c⁻¹ ^ τ₀ * A := by
  have hD := PowerSeries.norm_coeff_hasseDeriv_mul_pow_le (P : PowerSeries K) hc τ₀ j
  rw [PowerSeries.hasseDeriv_coe, Polynomial.coeff_coe, Polynomial.coeff_coe] at hD
  rw [coeff_C_mul, norm_mul, norm_mul, mul_assoc]
  calc ‖b‖ * ‖r‖ * (‖(hasseDeriv τ₀ P).coeff j‖ * c ^ j)
      ≤ ‖b‖ * 1 * (c⁻¹ ^ τ₀ * (‖P.coeff (j + τ₀)‖ * c ^ (j + τ₀))) := by gcongr
    _ = c⁻¹ ^ τ₀ * (‖b‖ * ‖P.coeff (j + τ₀)‖ * c ^ (j + τ₀)) := by ring
    _ ≤ c⁻¹ ^ τ₀ * A := by gcongr; exact hA _

variable {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K] [Algebra ℚ K] [NormedAlgebra ℚ_[p] K]
  [CompleteSpace K] {ι κ : Type*} [Fintype ι]

omit [Algebra ℚ K] [CompleteSpace K] in
/-- If Yu's auxiliary functions $`f(b; \tau_0, \tau)` vanish at a point {lean}`b` for
{lean}`τ₀ + ∑ i, τ i ≤ T`, then the Leibniz expansion at {lean}`b` of the {lean}`t`-th Hasse
derivative of $`z \mapsto f(z; \tau_0, \tau)` vanishes as soon as {lean}`t + τ₀ + ∑ i, τ i ≤ T`. -/
private theorem sum_sum_eval_hasseDeriv_mul_div_mul_exp_eq_zero {s : Finset κ}
    {w : κ → ι → ℤ_[p]} {ℓ : ι → K} {a : κ → K} {P : κ → K[X]} {T : ℕ} {b : K}
    (hzero : ∀ (τ₀ : ℕ) (τ : ι → ℕ), τ₀ + ∑ i, τ i ≤ T →
      ∑ l ∈ s, a l * (hasseDeriv τ₀ (P l)).eval b *
        algebraMap ℚ_[p] K (∏ i, aeval (w l i : ℚ_[p]) (Ring.multichoose (X + 1 : ℚ[X]) (τ i))) *
        exp (b * ∑ i, algebraMap ℚ_[p] K (w l i) * ℓ i) = 0)
    {τ₀ : ℕ} {τ : ι → ℕ} {t : ℕ} (ht : t + (τ₀ + ∑ i, τ i) ≤ T) :
    ∑ l ∈ s, ∑ uv ∈ antidiagonal t, (hasseDeriv uv.1 (C (a l * algebraMap ℚ_[p] K
        (∏ i, aeval (w l i : ℚ_[p]) (Ring.multichoose (X + 1 : ℚ[X]) (τ i)))) *
          hasseDeriv τ₀ (P l))).eval b *
        ((∑ i, algebraMap ℚ_[p] K (w l i) * ℓ i) ^ uv.2 / uv.2 !) *
        exp ((∑ i, algebraMap ℚ_[p] K (w l i) * ℓ i) * b) = 0 := by
  rw [sum_comm]
  refine sum_eq_zero fun uv huv ↦ ?_
  rw [mem_antidiagonal] at huv
  -- the coefficients `d_l` of the order-`(uv.1 + τ₀)` system at `b`
  set d : κ → K := fun l ↦ a l * (hasseDeriv (uv.1 + τ₀) (P l)).eval b *
    exp (b * ∑ i, algebraMap ℚ_[p] K (w l i) * ℓ i) with hd_def
  have hd := sum_algebraMap_prod_aeval_multichoose_mul_pow_mul_eq_zero
    (fun l i ↦ (w l i : ℚ_[p])) ℓ d (N := T - (uv.1 + τ₀)) (fun τ' hτ' ↦ by
      rw [← hzero (uv.1 + τ₀) τ' (by omega)]
      refine sum_congr rfl fun l _ ↦ ?_
      rw [hd_def]
      ring) τ uv.2 (by omega)
  refine Eq.trans ?_ (mul_eq_zero_of_right ((uv.1 + τ₀).choose uv.1 * (uv.2 ! : K)⁻¹) hd)
  rw [mul_sum]
  refine sum_congr rfl fun l _ ↦ ?_
  -- `D⁽ᵘ⁾ D⁽τ₀⁾ = (u + τ₀).choose u • D⁽ᵘ⁺τ₀⁾`
  have h := LinearMap.congr_fun (hasseDeriv_comp uv.1 τ₀) (P l)
  simp only [LinearMap.comp_apply, LinearMap.smul_apply] at h
  rw [mul_comm (∑ i, algebraMap ℚ_[p] K (w l i) * ℓ i) b]
  simp only [← smul_eq_C_mul, map_smul, h, eval_smul, smul_eq_mul, nsmul_eq_mul, eval_mul,
    eval_natCast, hd_def]
  ring

/-- On the closed disc of radius {lean}`c`, the function $`z \mapsto f(z; \tau_0, \tau)` is the
value of a power series $`F` restricted at {lean}`c`, with Gauss norm at most $`c^-\tau_0 A`, whose
Hasse derivatives of order $`t < T + 1 - \tau_0 - \sum_i \tau(i)` vanish at every point $`b` of the
disc at which $`f(b; \tau_0', \tau')` vanishes for all orders $`\tau_0' + \sum_i \tau'(i) \le T`. -/
private theorem exists_isRestricted_gaussNorm_le_and_evalAt_eq {s : Finset κ} {c : ℝ} (hc : 0 < c)
    {w : κ → ι → ℤ_[p]} {ℓ : ι → K}
    (hx : ∀ l ∈ s, ‖∑ i, algebraMap ℚ_[p] K (w l i) * ℓ i‖ * c <
      (p : ℝ) ^ (-(p - 1 : ℝ)⁻¹))
    {a : κ → K} {P : κ → K[X]} {A : ℝ} (hA₀ : 0 ≤ A)
    (hA : ∀ l ∈ s, ∀ j, ‖a l‖ * ‖(P l).coeff j‖ * c ^ j ≤ A) (T τ₀ : ℕ) (τ : ι → ℕ) :
    ∃ F : PowerSeries K, F.IsRestricted c ∧ F.gaussNorm norm c ≤ c⁻¹ ^ τ₀ * A ∧
      (∀ y : K, ‖y‖ ≤ c → F.evalAt y = ∑ l ∈ s, a l * (hasseDeriv τ₀ (P l)).eval y *
        algebraMap ℚ_[p] K (∏ i, aeval (w l i : ℚ_[p]) (Ring.multichoose (X + 1 : ℚ[X]) (τ i))) *
        exp (y * ∑ i, algebraMap ℚ_[p] K (w l i) * ℓ i)) ∧
      ∀ b : K, ‖b‖ ≤ c → (∀ (τ₀' : ℕ) (τ' : ι → ℕ), τ₀' + ∑ i, τ' i ≤ T →
        ∑ l ∈ s, a l * (hasseDeriv τ₀' (P l)).eval b *
          algebraMap ℚ_[p] K (∏ i, aeval (w l i : ℚ_[p]) (Ring.multichoose (X + 1 : ℚ[X]) (τ' i))) *
          exp (b * ∑ i, algebraMap ℚ_[p] K (w l i) * ℓ i) = 0) →
        ∀ t < T + 1 - (τ₀ + ∑ i, τ i), (PowerSeries.hasseDeriv t F).evalAt b = 0 := by
  classical
  have : IsUltrametricDist K := .of_normedAlgebra ℚ_[p]
  set x : κ → K := fun l ↦ ∑ i, algebraMap ℚ_[p] K (w l i) * ℓ i
  set δ : κ → K := fun l ↦
    algebraMap ℚ_[p] K (∏ i, aeval (w l i : ℚ_[p]) (Ring.multichoose (X + 1 : ℚ[X]) (τ i)))
    with hδ_def
  set Q : κ → K[X] := fun l ↦ C (a l * δ l) * hasseDeriv τ₀ (P l) with hQ_def
  have hterm (l : κ) (hl : l ∈ s) :
      (((Q l : K[X]) : PowerSeries K) * PowerSeries.rescale (x l) (PowerSeries.exp K)).IsRestricted
        c :=
    (PowerSeries.isRestricted_polynomial _).mul
      (PowerSeries.isRestricted_rescale_exp hc.le (hx l hl))
  set F : PowerSeries K :=
    ∑ l ∈ s, ((Q l : K[X]) : PowerSeries K) * PowerSeries.rescale (x l) (PowerSeries.exp K)
    with hF_def
  -- the values of the Hasse derivatives of `F`, by the Leibniz rule
  have heval (t : ℕ) {y : K} (hy : ‖y‖ ≤ c) : (PowerSeries.hasseDeriv t F).evalAt y =
      ∑ l ∈ s, ∑ uv ∈ antidiagonal t, (hasseDeriv uv.1 (Q l)).eval y *
        (x l ^ uv.2 / uv.2 !) * exp (x l * y) := by
    rw [hF_def, map_sum,
      PowerSeries.IsRestricted.evalAt_sum _ (fun l hl ↦ (hterm l hl).hasseDeriv t) hy]
    exact sum_congr rfl fun l hl ↦ PowerSeries.evalAt_hasseDeriv_coe_mul_rescale_exp (p := p) _
      ((norm_mul_le _ _).trans_lt ((mul_le_mul_of_nonneg_left hy (norm_nonneg _)).trans_lt
        (hx l hl))) t
  -- the Gauss norm is at most `c⁻τ₀ A`, since `‖Δ(w; k)‖ ≤ 1` for `p`-adic integers `w`
  have hδ (l : κ) : ‖δ l‖ ≤ 1 := by
    rw [hδ_def, norm_algebraMap', norm_prod]
    exact prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ by
      simpa using (w l i).norm_aeval_hasseDeriv_multichoose_X_add_one_pow_le (τ i) 1 0
  refine ⟨F, MvPowerSeries.IsRestricted.sum hterm, ?_, fun y hy ↦ ?_, fun b hb hzero t ht ↦ ?_⟩
  · rw [PowerSeries.gaussNorm_eq]
    exact ciSup_le fun n ↦ PowerSeries.norm_coeff_sum_mul_pow_le s _ n (by positivity)
      fun l hl ↦ PowerSeries.norm_coeff_coe_mul_rescale_exp_mul_pow_le hc.le
        (norm_coeff_C_mul_hasseDeriv_mul_pow_le hc (hδ l) (hA l hl) τ₀) (hx l hl).le n
  · rw [← LinearMap.id_apply (R := K) F, ← PowerSeries.hasseDeriv_zero, heval 0 hy]
    refine sum_congr rfl fun l _ ↦ ?_
    simp only [Nat.antidiagonal_zero, sum_singleton, hasseDeriv_zero', hQ_def, eval_mul, eval_C,
      pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one, mul_comm (x l) y]
    ring
  · -- the vanishing of the derivatives at `b` comes from that of `f(b; ·)` for higher orders
    exact (heval t hb).trans (sum_sum_eval_hasseDeriv_mul_div_mul_exp_eq_zero hzero (by omega))

/-- *The extrapolation bound for Yu's auxiliary functions.* Consider, for $`\tau_0 \in \mathbb{N}`
and $`\tau \in \mathbb{N}^{\iota}`, the functions

$`f(z; \tau_0, \tau) = \sum_l a_l (D^{(\tau_0)} P_l)(z) \prod_i \Delta(w_{l i}; \tau(i)) \exp(z x_l)`,
$`x_l = \sum_i w_{l i} \ell(i)`,

where the $`w_{l i}` are {lean}`p`-adic integers, $`\Delta(X; k) = (X + 1) \cdots (X + k) / k!` is
Baker's binomial polynomial, $`D^(\tau_0^)` is the {lean}`τ₀`-th Hasse derivative and the
polynomials $`P_l` satisfy $`\|a_l\| \|[X^j] P_l\| c^j \le A`. Suppose that
$`\|x_l\| c < p^{-1 / (p - 1)}`, so that the exponentials converge on the closed disc of radius
{lean}`c`, and that $`f(b; \tau_0, \tau) = 0` for every point $`b` of a finite set {lean}`g` and
every $`(\tau_0, \tau)` with {lean}`τ₀ + ∑ i, τ i ≤ T`. Then at every point {lean}`z` of the disc,

$`\|f(z; \tau_0, \tau)\| \le c^{-\tau_0} A \prod_{b \in g} (\|z - b\| / c)^{T + 1 - \tau_0 - \sum_i \tau(i)}`.

The exponent is a truncated subtraction. Points of {lean}`g` outside the disc contribute factors at
least $`1`, so only the vanishing at the points of the disc matters. -/
theorem norm_sum_mul_eval_hasseDeriv_mul_prod_aeval_multichoose_mul_exp_le {s : Finset κ}
    {c : ℝ} (hc : 0 < c) {w : κ → ι → ℤ_[p]} {ℓ : ι → K}
    (hx : ∀ l ∈ s, ‖∑ i, algebraMap ℚ_[p] K (w l i) * ℓ i‖ * c <
      (p : ℝ) ^ (-(p - 1 : ℝ)⁻¹))
    {a : κ → K} {P : κ → K[X]} {A : ℝ} (hA₀ : 0 ≤ A)
    (hA : ∀ l ∈ s, ∀ j, ‖a l‖ * ‖(P l).coeff j‖ * c ^ j ≤ A)
    {g : Finset K} {T : ℕ}
    (hzero : ∀ b ∈ g, ∀ (τ₀ : ℕ) (τ : ι → ℕ), τ₀ + ∑ i, τ i ≤ T →
      ∑ l ∈ s, a l * (hasseDeriv τ₀ (P l)).eval b *
        algebraMap ℚ_[p] K (∏ i, aeval (w l i : ℚ_[p]) (Ring.multichoose (X + 1 : ℚ[X]) (τ i))) *
        exp (b * ∑ i, algebraMap ℚ_[p] K (w l i) * ℓ i) = 0)
    (τ₀ : ℕ) (τ : ι → ℕ) {z : K} (hz : ‖z‖ ≤ c) :
    ‖∑ l ∈ s, a l * (hasseDeriv τ₀ (P l)).eval z *
        algebraMap ℚ_[p] K (∏ i, aeval (w l i : ℚ_[p]) (Ring.multichoose (X + 1 : ℚ[X]) (τ i))) *
        exp (z * ∑ i, algebraMap ℚ_[p] K (w l i) * ℓ i)‖ ≤
      c⁻¹ ^ τ₀ * A * ∏ b ∈ g, (‖z - b‖ / c) ^ (T + 1 - (τ₀ + ∑ i, τ i)) := by
  have : IsUltrametricDist K := .of_normedAlgebra ℚ_[p]
  obtain ⟨F, hF, hgauss, hFeval, hFzero⟩ :=
    exists_isRestricted_gaussNorm_le_and_evalAt_eq hc hx hA₀ hA T τ₀ τ
  -- the Schwarz lemma, with multiplicity `T + 1 - τ₀ - ∑ i, τ i` at the points of `g` in the disc
  have h := hF.norm_evalAt_le_gaussNorm_mul_prod_pow_of_norm_le_imp (L := K) hc (s := g)
    (T := fun _ ↦ T + 1 - (τ₀ + ∑ i, τ i)) (fun b hb hbc ↦ hFzero b hbc (hzero b hb)) hz
  simp only [Algebra.algebraMap_self, RingHom.id_apply, hFeval z hz] at h
  exact h.trans (by gcongr)

/-- *The extrapolation bound for Yu's auxiliary functions on Yu's grid.* In the setting of
{name}`TauCeti.Yu.norm_sum_mul_eval_hasseDeriv_mul_prod_aeval_multichoose_mul_exp_le`, let
$`c \ge 1` and let {lean}`q` be a positive integer prime to {lean}`p`. If $`f(j; \tau_0, \tau) = 0`
at every integer $`0 \le j < N` not divisible by {lean}`q`, a grid of $`S` points, and for every
$`(\tau_0, \tau)` with {lean}`τ₀ + ∑ i, τ i ≤ T`, then at every {lean}`p`-adic integer {lean}`z`

$`\|f(z; \tau_0, \tau)\| \le c^{-\tau_0} A \left(\|\lfloor N / q \rfloor !\|^{q - 1} / c^S\right)^{T + 1 - \tau_0 - \sum_i \tau(i)}`.

The exponents are truncated subtractions. For Yu's grid of the integers in $`[1, R]` prime to a
prime $`q \ne p` take $`N = R + 1`. -/
theorem norm_sum_mul_eval_hasseDeriv_mul_prod_aeval_multichoose_mul_exp_le_mul_norm_factorial_pow
    {s : Finset κ} {c : ℝ} (hc : 1 ≤ c) {w : κ → ι → ℤ_[p]} {ℓ : ι → K}
    (hx : ∀ l ∈ s, ‖∑ i, algebraMap ℚ_[p] K (w l i) * ℓ i‖ * c <
      (p : ℝ) ^ (-(p - 1 : ℝ)⁻¹))
    {a : κ → K} {P : κ → K[X]} {A : ℝ} (hA₀ : 0 ≤ A)
    (hA : ∀ l ∈ s, ∀ j, ‖a l‖ * ‖(P l).coeff j‖ * c ^ j ≤ A) {q : ℕ} (hq : p.Coprime q)
    {N T : ℕ}
    (hzero : ∀ j < N, ¬q ∣ j → ∀ (τ₀ : ℕ) (τ : ι → ℕ), τ₀ + ∑ i, τ i ≤ T →
      ∑ l ∈ s, a l * (hasseDeriv τ₀ (P l)).eval (j : K) *
        algebraMap ℚ_[p] K (∏ i, aeval (w l i : ℚ_[p]) (Ring.multichoose (X + 1 : ℚ[X]) (τ i))) *
        exp ((j : K) * ∑ i, algebraMap ℚ_[p] K (w l i) * ℓ i) = 0)
    (τ₀ : ℕ) (τ : ι → ℕ) (z : ℤ_[p]) :
    ‖∑ l ∈ s, a l * (hasseDeriv τ₀ (P l)).eval (algebraMap ℚ_[p] K z) *
        algebraMap ℚ_[p] K (∏ i, aeval (w l i : ℚ_[p]) (Ring.multichoose (X + 1 : ℚ[X]) (τ i))) *
        exp (algebraMap ℚ_[p] K z * ∑ i, algebraMap ℚ_[p] K (w l i) * ℓ i)‖ ≤
      c⁻¹ ^ τ₀ * A * (‖((N / q)! : ℤ_[p])‖ ^ (q - 1) /
        c ^ ((range N).filter (¬q ∣ ·)).card) ^ (T + 1 - (τ₀ + ∑ i, τ i)) := by
  have : IsUltrametricDist K := .of_normedAlgebra ℚ_[p]
  obtain ⟨F, hF, hgauss, hFeval, hFzero⟩ :=
    exists_isRestricted_gaussNorm_le_and_evalAt_eq (zero_lt_one.trans_le hc) hx hA₀ hA T τ₀ τ
  have h := hF.norm_evalAt_le_gaussNorm_mul_norm_factorial_pow hc hq
    (T := T + 1 - (τ₀ + ∑ i, τ i)) (fun j hj hqj ↦ hFzero j
      ((IsUltrametricDist.norm_natCast_le_one K j).trans hc) (hzero j hj hqj)) z
  rw [hFeval _ ((PadicInt.norm_algebraMap_le_one z).trans hc)] at h
  exact h.trans (by gcongr)

end Yu

end TauCeti
