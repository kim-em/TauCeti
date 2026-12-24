/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
public import TauCeti.RingTheory.Polynomial.Jacobi.Basic
import Mathlib.Analysis.Normed.Group.Tannery
import TauCeti.Analysis.Normed.Ring.InfiniteProd.Basic
import TauCeti.Analysis.SpecialFunctions.MehlerHeineCoeff
import TauCeti.Analysis.SpecialFunctions.Pochhammer
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Basic
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Limits
import scripts.DocRoles

set_option doc.verso true

/-!
# The Mehler–Heine limit of the Jacobi polynomials

For real $`\alpha` and $`\beta`, the Jacobi polynomials $`P_n^{(\alpha,\beta)}` near the endpoint
$`1` satisfy

$`n^{-\alpha} P_n^{(\alpha,\beta)}(\cos(z / n)) \to {}_0\mathbf{F}_1(; \alpha + 1; -z^2 / 4)`

locally uniformly on $`\mathbb{C}`, where $`{}_0\mathbf{F}_1` is Mathlib's regularized
hypergeometric function {forward_lean}`Complex.regularizedHGFun 0 {α + 1}`. Where $`J_{\alpha}` is
defined, this limit is the classical $`(z / 2)^{-\alpha} J_{\alpha}(z)`; that identification is not
part of this file. The regularized function needs no case split at the negative integers $`\alpha`,
where $`1 / \Gamma(\alpha + k + 1)` vanishes for $`k < -\alpha`.

The proof follows Andrews–Askey–Roy and Ismail. With $`s = \sin (z / 2n)`, the expansion of
$`P_n^{(\alpha,\beta)}` about $`1` ({name}`Polynomial.eval_one_add_two_mul_jacobi`) writes
$`n^{-\alpha} P_n^{(\alpha,\beta)}(\cos (z / n))` as a finite sum over $`i \le n` of

$`\left((\beta + n - i + 1)_i / n^i\right) \cdot \left(n^{-\alpha} (\alpha + i + 1)_{n-i} / ((n - i)!\, n^i)\right) \cdot (-(n s)^2)^i / i! \cdot (1 - s^2)^{n-i}`.

As $`n \to \infty` and $`z \to z_0`, the four factors tend to $`1`, $`1 / \Gamma(\alpha + i + 1)`
(Euler's limit formula), $`(-(z_0 / 2)^2)^i / i!` and $`1`. The second factor is bounded uniformly
in $`i \le n`, since it decreases in $`i` once $`\alpha + i + 1 \ge 1`, so all terms are dominated
by $`C D^i / i!`, and Tannery's theorem gives the limit jointly in $`n` and $`z`, which is locally
uniform convergence.

The bound and the limit of the first factor come from
{name}`TauCeti.norm_ascPochhammer_eval_add_natCast_div_pow_le` and
{name}`TauCeti.tendsto_ascPochhammer_eval_add_natCast_sub_div_pow`, those of the second from the
{name}`TauCeti.mehlerHeineCoeff` API, and the bound of the last from
{name}`TauCeti.norm_one_add_pow_sub_one_le_of_mul_norm_le`.

## Main results

* {forward}`TauCeti.tendstoLocallyUniformly_jacobi_mehlerHeine`: the Mehler–Heine limit for real
  $`\alpha, \beta`.

## References

* G. E. Andrews, R. Askey and R. Roy, _Special Functions_, Cambridge University Press, 1999,
  Theorem 4.11.6, p. 220.
* M. E. H. Ismail, _Classical and Quantum Orthogonal Polynomials in One Variable_, Cambridge
  University Press, 2005, Theorem 4.8.3, (4.8.7), pp. 116–117.
* DLMF, _NIST Digital Library of Mathematical Functions_, 18.11.5.
* B. Braams, [lean-DLMF](https://github.com/bjbraams/lean-DLMF),
  [DLMF/OrthogonalPolynomials/PolynomialContinuation.lean][PolynomialContinuation],
  declaration on the uniform Mehler–Heine limit of its extended Jacobi polynomial at cosine
  arguments, proves the statement for lean-DLMF's Jacobi polynomial through its Gauss series; the
  proof here uses the expansion of {name}`Polynomial.jacobi` about $`1` instead.

[PolynomialContinuation]: https://github.com/bjbraams/lean-DLMF/blob/1585f72ef686b908561923261945614cd174d852/DLMF/OrthogonalPolynomials/PolynomialContinuation.lean
-/

public section

open Filter Finset Polynomial Topology
open scoped Nat

namespace TauCeti

/-! ### Bounds and limits for the factors of the Mehler–Heine terms -/

/-- If $`\|n s\| \le S`, then $`(1 - s^2)^m` is within $`S^2 \exp(S^2) / n` of $`1` for every
$`m \le n`. -/
private theorem norm_one_sub_sq_pow_sub_one_le {𝕜 : Type*} [RCLike 𝕜] {n m : ℕ} (hm : m ≤ n)
    {s : 𝕜} {S : ℝ} (hS : ‖(n : 𝕜) * s‖ ≤ S) :
    ‖(1 - s ^ 2) ^ m - 1‖ ≤ S ^ 2 / n * Real.exp (S ^ 2) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Nat.le_zero.1 hm]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : ‖s‖ ≤ S / n := by
    rw [norm_mul, RCLike.norm_natCast] at hS
    rw [le_div_iff₀ hn', mul_comm]
    exact hS
  have hms : (m : ℝ) * ‖-s ^ 2‖ ≤ S ^ 2 / n := by
    have hm' : (m : ℝ) ≤ n := by exact_mod_cast hm
    rw [norm_neg, norm_pow]
    calc (m : ℝ) * ‖s‖ ^ 2 ≤ n * (S / n) ^ 2 := by gcongr
      _ = S ^ 2 / n := by field_simp
  have hSn : S ^ 2 / n ≤ S ^ 2 := div_le_self (by positivity) (by exact_mod_cast hn')
  have h := norm_one_add_pow_sub_one_le_of_mul_norm_le hms
  rw [← sub_eq_add_neg] at h
  exact h.trans (by gcongr)

/-- If $`\|n s\| \le S`, then $`\|(1 - s^2)^m\| \le 1 + S^2 \exp(S^2)` for every $`m \le n`. -/
private theorem norm_one_sub_sq_pow_le {𝕜 : Type*} [RCLike 𝕜] {n m : ℕ} (hm : m ≤ n)
    {s : 𝕜} {S : ℝ} (hS : ‖(n : 𝕜) * s‖ ≤ S) :
    ‖(1 - s ^ 2) ^ m‖ ≤ 1 + S ^ 2 * Real.exp (S ^ 2) := by
  have hSn : S ^ 2 / n ≤ S ^ 2 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simpa using sq_nonneg S
    · exact div_le_self (sq_nonneg S) (by exact_mod_cast hn)
  calc ‖(1 - s ^ 2) ^ m‖ ≤ ‖(1 - s ^ 2) ^ m - 1‖ + ‖(1 : 𝕜)‖ := norm_le_norm_sub_add _ _
    _ ≤ S ^ 2 / n * Real.exp (S ^ 2) + 1 := by
      rw [norm_one]
      exact add_le_add_left (norm_one_sub_sq_pow_sub_one_le hm hS) 1
    _ ≤ 1 + S ^ 2 * Real.exp (S ^ 2) := by
      rw [add_comm]
      gcongr

/-- $`n \sin(z / 2 / n)` is eventually bounded by $`\|z_0\| / 2 + 1` as $`n \to \infty` and
$`z \to z_0`. -/
private theorem eventually_norm_natCast_mul_sin_half_le (z₀ : ℂ) :
    ∀ᶠ p : ℕ × ℂ in atTop ×ˢ 𝓝 z₀, ‖(p.1 : ℂ) * Complex.sin (p.2 / 2 / p.1)‖ ≤ ‖z₀‖ / 2 + 1 :=
  ((Complex.tendsto_natCast_mul_sin_div_natCast (z₀ / 2)).comp
    (tendsto_fst.prodMk (tendsto_snd.div_const 2))).norm.eventually
    (eventually_le_nhds (by rw [norm_div, Complex.norm_ofNat]; exact lt_add_one _))

/-! ### The Mehler–Heine sum -/

/-- The {lean}`i`th term of the Mehler–Heine sum for
$`n^{-\alpha} P_n^{(\alpha,\beta)}(\cos (z / n))`, zero for $`i > n`. -/
private noncomputable def mhTerm (α β : ℝ) (n : ℕ) (z : ℂ) (i : ℕ) : ℂ :=
  if i ≤ n then
    (ascPochhammer ℂ i).eval ((β : ℂ) + 1 + (n - i : ℕ)) / (n : ℂ) ^ i *
      mehlerHeineCoeff (α : ℂ) n i * ((-((n : ℂ) * Complex.sin (z / 2 / n)) ^ 2) ^ i / i !) *
      (1 - Complex.sin (z / 2 / n) ^ 2) ^ (n - i)
  else 0

/-- The expansion of $`n^{-\alpha} P_n^{(\alpha,\beta)}(\cos (z / n))` as the finite Mehler–Heine
sum. -/
private theorem natCast_cpow_mul_eval_jacobi_cos_eq_sum (α β : ℝ) (n : ℕ) (z : ℂ) :
    (n : ℂ) ^ (-(α : ℂ)) * (jacobi (α : ℂ) (β : ℂ) n).eval (Complex.cos (z / n)) =
      ∑ i ∈ range (n + 1), mhTerm α β n z i := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [mhTerm, mehlerHeineCoeff_def]
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have hc : Complex.cos (z / n) = 1 + 2 * -Complex.sin (z / 2 / n) ^ 2 := by
    have h2 : z / n = 2 * (z / 2 / n) := by field_simp
    rw [h2, Complex.cos_two_mul, Complex.cos_sq']
    ring
  rw [hc, eval_one_add_two_mul_jacobi, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hi' : i ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hi)
  simp only [mhTerm, hi', ↓reduceIte]
  rw [jacobiCoeff_def, mehlerHeineCoeff_def, ← eval_eq_smeval, ← eval_eq_smeval, Rat.smul_def,
    add_right_comm (β : ℂ) ((n - i : ℕ) : ℂ) 1]
  push_cast
  field_simp
  ring

/-- Each Mehler–Heine term tends to the corresponding term of
$`{}_0\mathbf{F}_1(; \alpha + 1; -z_0^2 / 4)` as $`n \to \infty` and $`z \to z_0`. -/
private theorem tendsto_mhTerm (α β : ℝ) (z₀ : ℂ) (i : ℕ) :
    Tendsto (fun p : ℕ × ℂ => mhTerm α β p.1 p.2 i) (atTop ×ˢ 𝓝 z₀)
      (𝓝 (Complex.regularizedHGFunCoeff 0 {(α : ℂ) + 1} i * (-(z₀ / 2) ^ 2) ^ i)) := by
  have hv := (Complex.tendsto_natCast_mul_sin_div_natCast (z₀ / 2)).comp
    (tendsto_fst.prodMk (tendsto_snd.div_const 2))
  set S := ‖z₀‖ / 2 + 1
  have hvS := eventually_norm_natCast_mul_sin_half_le z₀
  have hfst : ∀ᶠ p : ℕ × ℂ in atTop ×ˢ 𝓝 z₀, i + 1 ≤ p.1 :=
    tendsto_fst.eventually (eventually_ge_atTop (i + 1))
  have hA := (tendsto_ascPochhammer_eval_add_natCast_sub_div_pow ((β : ℂ) + 1) i i).comp
    (tendsto_fst (f := atTop (α := ℕ)) (g := 𝓝 z₀))
  have hW : Tendsto (fun p : ℕ × ℂ => (1 - Complex.sin (p.2 / 2 / p.1) ^ 2) ^ (p.1 - i))
      (atTop ×ˢ 𝓝 z₀) (𝓝 1) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h0 := ((tendsto_const_div_atTop_nhds_zero_nat (S ^ 2)).comp
      (tendsto_fst (f := atTop (α := ℕ)) (g := 𝓝 z₀))).mul_const
      (Real.exp (S ^ 2))
    rw [zero_mul] at h0
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h0
    filter_upwards [hvS] with p hp
    exact norm_one_sub_sq_pow_sub_one_le (Nat.sub_le _ _) hp
  have h := ((hA.mul ((tendsto_mehlerHeineCoeff (α : ℂ) i).comp tendsto_fst)).mul
    (((hv.pow 2).neg.pow i).div_const (i ! : ℂ))).mul hW
  have hΓ : (α : ℂ) + i + 1 = (α : ℂ) + 1 + i := by ring
  have hlim : 1 * (Complex.Gamma ((α : ℂ) + i + 1))⁻¹ * ((-(z₀ / 2) ^ 2) ^ i / (i ! : ℂ)) * 1 =
      Complex.regularizedHGFunCoeff 0 {(α : ℂ) + 1} i * (-(z₀ / 2) ^ 2) ^ i := by
    rw [Complex.regularizedHGFunCoeff_zero_singleton, hΓ, mul_inv]
    ring
  rw [hlim] at h
  refine h.congr' ?_
  filter_upwards [hfst] with p hp
  simp only [mhTerm, (by omega : i ≤ p.1), ↓reduceIte, Function.comp_apply]

/-- The Mehler–Heine terms are dominated by $`K D^i / i!` for large $`n` and $`z` near {lean}`z₀`.
-/
private theorem exists_eventually_norm_mhTerm_le (α β : ℝ) (z₀ : ℂ) :
    ∃ K D : ℝ, ∀ᶠ p : ℕ × ℂ in atTop ×ˢ 𝓝 z₀, ∀ i,
      ‖mhTerm α β p.1 p.2 i‖ ≤ K * (D ^ i / i !) := by
  obtain ⟨B, hB⟩ := exists_eventually_norm_mehlerHeineCoeff_le (α : ℂ)
  set S := ‖z₀‖ / 2 + 1
  set E := 1 + S ^ 2 * Real.exp (S ^ 2)
  refine ⟨max B 0 * E, (‖(β : ℂ) + 1‖ + 1) * S ^ 2, ?_⟩
  have hvS := eventually_norm_natCast_mul_sin_half_le z₀
  filter_upwards [hvS, tendsto_fst.eventually hB] with p hp hBp i
  by_cases hi : i ≤ p.1
  · simp only [mhTerm, hi, ↓reduceIte]
    rw [norm_mul, norm_mul, norm_mul]
    have hW : ‖(1 - Complex.sin (p.2 / 2 / p.1) ^ 2) ^ (p.1 - i)‖ ≤ E :=
      norm_one_sub_sq_pow_le (Nat.sub_le p.1 i) hp
    have hV : ‖(-((p.1 : ℂ) * Complex.sin (p.2 / 2 / p.1)) ^ 2) ^ i / (i ! : ℂ)‖ ≤
        (S ^ 2) ^ i / i ! := by
      rw [norm_div, norm_pow, norm_neg, norm_pow, Complex.norm_natCast]
      gcongr
    calc _ ≤ (‖(β : ℂ) + 1‖ + 1) ^ i * max B 0 * ((S ^ 2) ^ i / i !) * E := by
          gcongr
          · exact norm_ascPochhammer_eval_add_natCast_div_pow_le _ (by omega)
          · exact (hBp i hi).trans (le_max_left _ _)
      _ = max B 0 * E * (((‖(β : ℂ) + 1‖ + 1) * S ^ 2) ^ i / i !) := by rw [mul_pow]; ring
  · simp only [mhTerm, hi, ↓reduceIte, norm_zero]
    positivity

/-- The Mehler–Heine limit jointly in the degree and the argument. -/
private theorem tendsto_natCast_cpow_mul_eval_jacobi_cos (α β : ℝ) (z₀ : ℂ) :
    Tendsto (fun p : ℕ × ℂ => (p.1 : ℂ) ^ (-(α : ℂ)) *
        (jacobi (α : ℂ) (β : ℂ) p.1).eval (Complex.cos (p.2 / p.1))) (atTop ×ˢ 𝓝 z₀)
      (𝓝 (Complex.regularizedHGFun 0 {(α : ℂ) + 1} (-(z₀ / 2) ^ 2))) := by
  obtain ⟨K, D, hb⟩ := exists_eventually_norm_mhTerm_le α β z₀
  have h := tendsto_tsum_of_dominated_convergence
    ((Real.summable_pow_div_factorial D).mul_left K) (tendsto_mhTerm α β z₀) hb
  rw [← Complex.regularizedHGFun_eq_tsum] at h
  refine h.congr fun p => ?_
  rw [natCast_cpow_mul_eval_jacobi_cos_eq_sum α β p.1]
  exact tsum_eq_sum fun i hi => by
    simp only [mhTerm, (by simpa [Nat.lt_succ_iff] using hi : ¬i ≤ p.1), ↓reduceIte]

/-- *The Mehler–Heine limit for Jacobi polynomials.* For real {lean}`α` and {lean}`β`,
$`n^{-\alpha} P_n^{(\alpha,\beta)}(\cos(z / n)) \to {}_0\mathbf{F}_1(; \alpha + 1; -z^2 / 4)`
locally uniformly on $`\mathbb{C}`, with the regularized hypergeometric function
{forward_lean}`Complex.regularizedHGFun 0 {α + 1}`. -/
theorem tendstoLocallyUniformly_jacobi_mehlerHeine (α β : ℝ) :
    TendstoLocallyUniformly
      (fun (n : ℕ) (z : ℂ) =>
        (n : ℂ) ^ (-(α : ℂ)) * (jacobi (α : ℂ) (β : ℂ) n).eval (Complex.cos (z / n)))
      (fun z => Complex.regularizedHGFun 0 {(α : ℂ) + 1} (-(z / 2) ^ 2)) atTop := by
  rw [tendstoLocallyUniformly_iff_forall_tendsto]
  intro z₀
  have hf : Continuous fun z : ℂ => Complex.regularizedHGFun 0 {(α : ℂ) + 1} (-(z / 2) ^ 2) :=
    Complex.analyticOnNhd_regularizedHGFun_zero.continuousOn.comp_continuous (by fun_prop)
      fun _ => trivial
  exact ((hf.tendsto z₀).comp tendsto_snd |>.prodMk_nhds
    (tendsto_natCast_cpow_mul_eval_jacobi_cos α β z₀)).mono_right (nhds_le_uniformity _)

end TauCeti
