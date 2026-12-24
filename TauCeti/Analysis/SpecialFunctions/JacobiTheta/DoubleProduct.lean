/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.JacobiTheta.DerivativeFormula
import TauCeti.Algebra.BigOperators.Intervals
import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Product
import TauCeti.Analysis.SpecialFunctions.Trigonometric.SymmetricSineProd
import scripts.DocRoles

set_option doc.verso true

/-!
# Double products for the Jacobi theta functions

For $`0 < \operatorname{Im}(\tau)` the four Jacobi theta functions are double products over a
lattice of linear factors, taken as iterated limits (DLMF 20.5.14–20.5.17). With
$`w_1 = (m + n \tau) \pi`, $`w_2 = (m - 1 / 2 + n \tau) \pi`,
$`w_3 = (m - 1 / 2 + (n - 1 / 2) \tau) \pi` and $`w_4 = (m + (n - 1 / 2) \tau) \pi`, the inner limit
$`L_j n` of the products of $`1 + z / w_j` over $`m` exists for every integer $`n`, and
$`c_j \prod_n L_j n` tends to $`\theta_j(z | \tau)`, where $`c_1 = z \theta_1'(0 | \tau)` and
$`c_j = \theta_j(0 | \tau)` for $`j = 2, 3, 4`. The index $`m` runs over $`-M \le m \le M` for
$`j = 1, 4` and over $`1 - M \le m \le M` for $`j = 2, 3`; the index $`n` runs over
$`-N \le n \le N` for $`j = 1, 2` and over $`1 - N \le n \le N` for $`j = 3, 4`; the factor
$`(m, n) = (0, 0)` is omitted for $`j = 1`. The pairing of the factors matters, because the double
products do not converge absolutely.

The inner limits are quotients of sines or cosines, by Euler's sine product over a symmetric range
({name}`Complex.tendsto_prod_Icc_one_add_div_intCast_add_mul_pi`), and the outer limits are the
trigonometric forms of the Jacobi triple product
({name}`TauCeti.hasProd_jacobiThetaFour_div_jacobiThetaFour_zero` and its companions).

## Main results

* {forward}`Complex.tendsto_jacobiThetaOne_doubleProd`,
  {forward}`Complex.tendsto_jacobiThetaTwo_doubleProd`,
  {forward}`Complex.tendsto_jacobiThetaThree_doubleProd`,
  {forward}`Complex.tendsto_jacobiThetaFour_doubleProd`: the four double products.
* {forward}`Complex.tendsto_deriv_jacobiThetaOne_zero_mul_sin_mul_prod_ite_sin_div_sin`,
  {forward}`Complex.tendsto_jacobiThetaTwo_zero_mul_prod_cos_div_cos`,
  {forward}`Complex.tendsto_jacobiThetaThree_zero_mul_prod_cos_div_cos`,
  {forward}`Complex.tendsto_jacobiThetaFour_zero_mul_prod_sin_div_sin`: the outer limits, with the
  inner limits in closed form.
* {forward}`TauCeti.not_summable_div_intCast_add_intCast_mul_mul_pi`: for $`z \ne 0` the family
  $`(m, n) \mapsto z / ((m + n \tau) \pi)` is not summable.

## References

* NIST _Digital Library of Mathematical Functions_, 20.5.14–20.5.17.
* B. Braams, lean-DLMF, {url}`https://github.com/bjbraams/lean-DLMF`,
  [DLMF/Theta/Products/LogDerivativesAndDoubleProducts.lean](https://github.com/bjbraams/lean-DLMF/blob/HEAD/DLMF/Theta/Products/LogDerivativesAndDoubleProducts.lean),
  from which the route is adapted.
-/

public section

open Complex Finset Filter Topology
open scoped Real

namespace Complex

open TauCeti

/-- The half-period points $`\pi (n - 1 / 2) \tau` are not real. -/
private theorem im_pi_mul_intCast_sub_half_mul_ne_zero {τ : ℂ} (hτ : 0 < τ.im) (n : ℤ) :
    ((π : ℂ) * ((n - 1 / 2) * τ)).im ≠ 0 := by
  have e : ((π : ℂ) * ((n - 1 / 2) * τ)).im = π * (((n : ℝ) - 1 / 2) * τ.im) := by simp
  rw [e]
  refine mul_ne_zero Real.pi_ne_zero (mul_ne_zero (fun h ↦ ?_) hτ.ne')
  have h2 : ((2 * n : ℤ) : ℝ) = 1 := by push_cast; linarith
  have h3 : 2 * n = 1 := by exact_mod_cast h2
  omega

/-- The period points $`\pi n \tau` with $`n \ne 0` are not real. -/
private theorem im_pi_mul_intCast_mul_ne_zero {τ : ℂ} (hτ : 0 < τ.im) {n : ℤ} (hn : n ≠ 0) :
    ((π : ℂ) * (n * τ)).im ≠ 0 := by
  have e : ((π : ℂ) * (n * τ)).im = π * ((n : ℝ) * τ.im) := by simp
  rw [e]
  exact mul_ne_zero Real.pi_ne_zero (mul_ne_zero (Int.cast_ne_zero.2 hn) hτ.ne')

/-- The argument $`\pi (n - 1 / 2) \tau` at $`n = -k`. -/
private theorem pi_mul_neg_natCast_sub_half_mul (τ : ℂ) (k : ℕ) :
    (π : ℂ) * ((((-(k : ℤ) : ℤ) : ℂ) - 1 / 2) * τ) = -((k + 1 / 2) * π * τ) := by
  push_cast
  ring

/-- The argument $`\pi (n - 1 / 2) \tau` at $`n = k + 1`. -/
private theorem pi_mul_natCast_add_one_sub_half_mul (τ : ℂ) (k : ℕ) :
    (π : ℂ) * (((((k : ℤ) + 1 : ℤ) : ℂ) - 1 / 2) * τ) = (k + 1 / 2) * π * τ := by
  push_cast
  ring

/-- The argument $`\pi n \tau` at $`n = -(k + 1)`. -/
private theorem pi_mul_neg_natCast_add_one_mul (τ : ℂ) (k : ℕ) :
    (π : ℂ) * (((-((k : ℤ) + 1) : ℤ) : ℂ) * τ) = -((k + 1) * π * τ) := by
  push_cast
  ring

/-- The argument $`\pi n \tau` at $`n = k + 1`. -/
private theorem pi_mul_natCast_add_one_mul (τ : ℂ) (k : ℕ) :
    (π : ℂ) * ((((k : ℤ) + 1 : ℤ) : ℂ) * τ) = (k + 1) * π * τ := by
  push_cast
  ring

/-! ### $`\theta_4` -/

/-- The outer limit for $`\theta_4`: $`\theta_4(0 | \tau)` times the product of
$`\sin (\pi (n - 1 / 2) \tau + z) / \sin (\pi (n - 1 / 2) \tau)` over $`1 - N \le n \le N` tends to
$`\theta_4(z | \tau)`. -/
theorem tendsto_jacobiThetaFour_zero_mul_prod_sin_div_sin (z τ : ℂ) :
    Tendsto (fun N : ℕ ↦ jacobiThetaFour 0 τ * ∏ n ∈ Icc (1 - (N : ℤ)) N,
        sin (π * ((n - 1 / 2) * τ) + z) / sin (π * ((n - 1 / 2) * τ))) atTop
      (𝓝 (jacobiThetaFour z τ)) := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp only [jacobiThetaFour_undef _ hτ, zero_mul]
    exact tendsto_const_nhds
  have h := ((hasProd_jacobiThetaFour_div_jacobiThetaFour_zero z hτ).tendsto_prod_nat).const_mul
    (jacobiThetaFour 0 τ)
  rw [mul_div_cancel₀ _ (jacobiThetaFour_zero_ne_zero hτ)] at h
  refine h.congr fun N ↦ ?_
  rw [prod_Icc_one_sub_natCast_eq_prod_range]
  refine congrArg _ (prod_congr rfl fun k _ ↦ ?_)
  rw [pi_mul_neg_natCast_sub_half_mul, pi_mul_natCast_add_one_sub_half_mul,
    sin_neg_add_div_mul_sin_add_div]

/-- *The double product for $`\theta_4`* (DLMF 20.5.17): the inner limits over $`-M \le m \le M` of
the products of $`1 + z / ((m + (n - 1 / 2) \tau) \pi)` exist, and $`\theta_4(0 | \tau)` times their
product over $`1 - N \le n \le N` tends to $`\theta_4(z | \tau)`. -/
theorem tendsto_jacobiThetaFour_doubleProd (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    ∃ L : ℤ → ℂ,
      (∀ n : ℤ, Tendsto (fun M : ℕ ↦ ∏ m ∈ Icc (-(M : ℤ)) M,
          (1 + z / ((m + (n - 1 / 2) * τ) * π))) atTop (𝓝 (L n))) ∧
      Tendsto (fun N : ℕ ↦ jacobiThetaFour 0 τ * ∏ n ∈ Icc (1 - (N : ℤ)) N, L n) atTop
        (𝓝 (jacobiThetaFour z τ)) :=
  ⟨_, fun n ↦ tendsto_prod_Icc_one_add_div_intCast_add_mul_pi
    (sin_ne_zero_of_im_ne_zero (im_pi_mul_intCast_sub_half_mul_ne_zero hτ n)) z,
    tendsto_jacobiThetaFour_zero_mul_prod_sin_div_sin z τ⟩

/-! ### $`\theta_3` -/

/-- The outer limit for $`\theta_3`: $`\theta_3(0 | \tau)` times the product of
$`\cos (\pi (n - 1 / 2) \tau + z) / \cos (\pi (n - 1 / 2) \tau)` over $`1 - N \le n \le N` tends to
$`\theta_3(z | \tau)`. -/
theorem tendsto_jacobiThetaThree_zero_mul_prod_cos_div_cos (z τ : ℂ) :
    Tendsto (fun N : ℕ ↦ jacobiThetaThree 0 τ * ∏ n ∈ Icc (1 - (N : ℤ)) N,
        cos (π * ((n - 1 / 2) * τ) + z) / cos (π * ((n - 1 / 2) * τ))) atTop
      (𝓝 (jacobiThetaThree z τ)) := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp only [jacobiThetaThree_undef _ hτ, zero_mul]
    exact tendsto_const_nhds
  have h := ((hasProd_jacobiThetaThree_div_jacobiThetaThree_zero z hτ).tendsto_prod_nat).const_mul
    (jacobiThetaThree 0 τ)
  rw [mul_div_cancel₀ _ (jacobiThetaThree_zero_ne_zero hτ)] at h
  refine h.congr fun N ↦ ?_
  rw [prod_Icc_one_sub_natCast_eq_prod_range]
  refine congrArg _ (prod_congr rfl fun k _ ↦ ?_)
  rw [pi_mul_neg_natCast_sub_half_mul, pi_mul_natCast_add_one_sub_half_mul,
    cos_neg_add_div_mul_cos_add_div]

/-- *The double product for $`\theta_3`* (DLMF 20.5.16): the inner limits over $`1 - M \le m \le M`
of the products of $`1 + z / ((m - 1 / 2 + (n - 1 / 2) \tau) \pi)` exist, and $`\theta_3(0 | \tau)`
times their product over $`1 - N \le n \le N` tends to $`\theta_3(z | \tau)`. -/
theorem tendsto_jacobiThetaThree_doubleProd (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    ∃ L : ℤ → ℂ,
      (∀ n : ℤ, Tendsto (fun M : ℕ ↦ ∏ m ∈ Icc (1 - (M : ℤ)) M,
          (1 + z / ((m - 1 / 2 + (n - 1 / 2) * τ) * π))) atTop (𝓝 (L n))) ∧
      Tendsto (fun N : ℕ ↦ jacobiThetaThree 0 τ * ∏ n ∈ Icc (1 - (N : ℤ)) N, L n) atTop
        (𝓝 (jacobiThetaThree z τ)) :=
  ⟨_, fun n ↦ tendsto_prod_Icc_one_sub_one_add_div_intCast_sub_half_add_mul_pi
    (cos_ne_zero_of_im_ne_zero (im_pi_mul_intCast_sub_half_mul_ne_zero hτ n)) z,
    tendsto_jacobiThetaThree_zero_mul_prod_cos_div_cos z τ⟩

/-! ### $`\theta_2` -/

/-- The cosine does not vanish at the period points $`\pi n \tau`. -/
private theorem cos_pi_mul_intCast_mul_ne_zero {τ : ℂ} (hτ : 0 < τ.im) (n : ℤ) :
    cos (π * (n * τ)) ≠ 0 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · exact cos_ne_zero_of_im_ne_zero (im_pi_mul_intCast_mul_ne_zero hτ hn)

/-- The outer limit for $`\theta_2`: $`\theta_2(0 | \tau)` times the product of
$`\cos(\pi(n, \tau) + z) / \cos(\pi(n, \tau))` over $`-N \le n \le N` tends to
$`\theta_2(z | \tau)`. -/
theorem tendsto_jacobiThetaTwo_zero_mul_prod_cos_div_cos (z τ : ℂ) :
    Tendsto (fun N : ℕ ↦ jacobiThetaTwo 0 τ * ∏ n ∈ Icc (-(N : ℤ)) N,
        cos (π * (n * τ) + z) / cos (π * (n * τ))) atTop (𝓝 (jacobiThetaTwo z τ)) := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp only [jacobiThetaTwo_undef _ hτ, zero_mul]
    exact tendsto_const_nhds
  have h := ((multipliable_cos_add_mul_cos_sub_div_cos_sq z hτ).hasProd.tendsto_prod_nat).const_mul
    (jacobiThetaTwo 0 τ * cos z)
  rw [← jacobiThetaTwo_eq_mul_cos_mul_tprod z hτ] at h
  refine h.congr fun N ↦ ?_
  rw [prod_Icc_neg_natCast_eq_mul_prod_range]
  simp only [Int.cast_zero, zero_mul, mul_zero, zero_add, cos_zero, div_one]
  rw [mul_assoc]
  refine congrArg _ (congrArg _ (prod_congr rfl fun k _ ↦ ?_))
  rw [pi_mul_neg_natCast_add_one_mul, pi_mul_natCast_add_one_mul,
    cos_neg_add_div_mul_cos_add_div]

/-- *The double product for $`\theta_2`* (DLMF 20.5.15): the inner limits over $`1 - M \le m \le M`
of the products of $`1 + z / ((m - 1 / 2 + n \tau) \pi)` exist, and $`\theta_2(0 | \tau)` times
their product over $`-N \le n \le N` tends to $`\theta_2(z | \tau)`. -/
theorem tendsto_jacobiThetaTwo_doubleProd (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    ∃ L : ℤ → ℂ,
      (∀ n : ℤ, Tendsto (fun M : ℕ ↦ ∏ m ∈ Icc (1 - (M : ℤ)) M,
          (1 + z / ((m - 1 / 2 + n * τ) * π))) atTop (𝓝 (L n))) ∧
      Tendsto (fun N : ℕ ↦ jacobiThetaTwo 0 τ * ∏ n ∈ Icc (-(N : ℤ)) N, L n) atTop
        (𝓝 (jacobiThetaTwo z τ)) :=
  ⟨_, fun n ↦ tendsto_prod_Icc_one_sub_one_add_div_intCast_sub_half_add_mul_pi
    (cos_pi_mul_intCast_mul_ne_zero hτ n) z,
    tendsto_jacobiThetaTwo_zero_mul_prod_cos_div_cos z τ⟩

/-! ### $`\theta_1` -/

/-- The outer limit for $`\theta_1`: $`\theta_1'(0 | \tau) \sin z` times the product of
$`\sin(\pi(n, \tau) + z) / \sin(\pi(n, \tau))` over the nonzero $`n` with $`-N \le n \le N` tends to
$`\theta_1(z | \tau)`. -/
theorem tendsto_deriv_jacobiThetaOne_zero_mul_sin_mul_prod_ite_sin_div_sin (z τ : ℂ) :
    Tendsto (fun N : ℕ ↦ deriv (jacobiThetaOne · τ) 0 * sin z *
        ∏ n ∈ Icc (-(N : ℤ)) N, (if n = 0 then 1 else sin (π * (n * τ) + z) / sin (π * (n * τ))))
      atTop (𝓝 (jacobiThetaOne z τ)) := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp only [jacobiThetaOne_undef _ hτ, deriv_const, zero_mul]
    exact tendsto_const_nhds
  have h := ((multipliable_sin_add_mul_sin_sub_div_sin_sq z hτ).hasProd.tendsto_prod_nat).const_mul
    (deriv (jacobiThetaOne · τ) 0 * sin z)
  rw [← jacobiThetaOne_eq_deriv_mul_sin_mul_tprod z hτ] at h
  refine h.congr fun N ↦ ?_
  rw [prod_Icc_neg_natCast_eq_mul_prod_range, ite_eq_left rfl, one_mul]
  refine congrArg _ (prod_congr rfl fun k _ ↦ ?_)
  rw [ite_eq_right (by omega), ite_eq_right (by omega), pi_mul_neg_natCast_add_one_mul,
    pi_mul_natCast_add_one_mul, sin_neg_add_div_mul_sin_add_div]

/-- *The double product for $`\theta_1`* (DLMF 20.5.14): the inner limits over $`-M \le m \le M` of
the products of $`1 + z / ((m + n \tau) \pi)`, with the factor $`(m, n) = (0, 0)` omitted, exist,
and $`z \theta_1'(0 | \tau)` times their product over $`-N \le n \le N` tends to
$`\theta_1(z | \tau)`. -/
theorem tendsto_jacobiThetaOne_doubleProd (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    ∃ L : ℤ → ℂ,
      (∀ n : ℤ, Tendsto (fun M : ℕ ↦ ∏ m ∈ Icc (-(M : ℤ)) M,
          (if m = 0 ∧ n = 0 then 1 else 1 + z / ((m + n * τ) * π))) atTop (𝓝 (L n))) ∧
      Tendsto (fun N : ℕ ↦ z * deriv (jacobiThetaOne · τ) 0 * ∏ n ∈ Icc (-(N : ℤ)) N, L n)
        atTop (𝓝 (jacobiThetaOne z τ)) := by
  refine ⟨fun n ↦ (if n = 0 then (if z = 0 then 1 else sin z / z) else 1) *
    (if n = 0 then 1 else sin (π * (n * τ) + z) / sin (π * (n * τ))), fun n ↦ ?_, ?_⟩
  · rcases eq_or_ne n 0 with rfl | hn
    · simp only [and_true, Int.cast_zero, zero_mul, add_zero, ite_true, mul_one]
      rcases eq_or_ne z 0 with rfl | hz
      · simp only [zero_div, add_zero, ite_self, prod_const_one, ite_true]
        exact tendsto_const_nhds
      · rw [ite_eq_right hz]
        exact tendsto_prod_Icc_ite_one_add_div_intCast_mul_pi hz
    · simp only [hn, and_false, ite_false, one_mul]
      exact tendsto_prod_Icc_one_add_div_intCast_add_mul_pi
        (sin_ne_zero_of_im_ne_zero (im_pi_mul_intCast_mul_ne_zero hτ hn)) z
  · refine (tendsto_deriv_jacobiThetaOne_zero_mul_sin_mul_prod_ite_sin_div_sin z τ).congr fun N ↦ ?_
    have h0 : (0 : ℤ) ∈ Icc (-(N : ℤ)) N := mem_Icc.2 ⟨by omega, by omega⟩
    have hz : z * (if z = 0 then 1 else sin z / z) = sin z := by
      rcases eq_or_ne z 0 with rfl | hz
      · rw [zero_mul, sin_zero]
      · rw [ite_eq_right hz, mul_div_cancel₀ _ hz]
    rw [prod_mul_distrib, prod_ite_eq' _ (0 : ℤ) fun _ ↦ (if z = 0 then 1 else sin z / z),
      ite_eq_left h0]
    conv_lhs => rw [← hz]
    ring

end Complex

namespace TauCeti

/-! ### Failure of absolute convergence -/

/-- For $`z \ne 0` the family $`(m, n) \mapsto z / ((m + n \tau) \pi)` of the terms of the double
products is not summable: already the terms with $`n = 0` and $`m \ge 1` form a multiple of the
harmonic series. -/
theorem not_summable_div_intCast_add_intCast_mul_mul_pi {z : ℂ} (hz : z ≠ 0) (τ : ℂ) :
    ¬ Summable fun p : ℤ × ℤ ↦ z / ((p.1 + p.2 * τ) * π) := by
  intro hs
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hinj : Function.Injective fun n : ℕ ↦ (((n : ℤ) + 1), (0 : ℤ)) := fun a b h ↦ by
    simpa using h
  have h1 := (hs.comp_injective hinj).mul_left (π / z)
  have h2 : Summable fun n : ℕ ↦ ((1 / ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) := by
    refine h1.congr fun n ↦ ?_
    have hn : ((n : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero n
    simp only [Function.comp_apply]
    push_cast
    field_simp
    ring
  exact Real.not_summable_one_div_natCast
    ((summable_nat_add_iff 1).1 (Complex.summable_ofReal.1 h2))

end TauCeti
