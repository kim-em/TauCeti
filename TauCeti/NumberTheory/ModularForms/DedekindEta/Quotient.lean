/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.OrderAtInfty
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Cusp.Width
public import TauCeti.NumberTheory.ModularForms.DedekindEta.Scaled.Transformation
public import TauCeti.NumberTheory.ModularForms.Order.AtCusp
import TauCeti.Algebra.BigOperators.ZPow
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.Analysis.Complex.UpperHalfPlane.QExpansion.Order
import TauCeti.Analysis.Complex.UpperHalfPlane.Sqrt
import TauCeti.NumberTheory.ModularForms.Cusps.Basic
import TauCeti.NumberTheory.ModularForms.DedekindEta.Basic
import TauCeti.NumberTheory.ModularForms.QExpansion.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Eta quotients: transformation under $`\Gamma_0(N)` and orders at the cusps

For a level $`N` and integer exponents $`r_{\delta}` indexed by the positive divisors
$`\delta \mid N`, the *eta quotient* is
$`f(\tau) = \prod_{\delta \mid N} \eta(\delta \tau)^r_{\delta}`. This file computes the expansion of
$`f` at every cusp in the local parameter of that cusp. For
$`\sigma = \begin{pmatrix} a & b \\ c & d \end{pmatrix} \in \operatorname{SL}(2, \mathbb{Z})`,
representing the cusp $`\sigma \infty = a / c` of width $`w = N / \gcd(N, c^2)` for $`\Gamma_0(N)`
({name}`TauCeti.cuspWidthGamma0`), with local parameter $`q_w = e(\tau / w)`,

  $`f(\sigma \tau) = C \cdot (\sqrt{c \tau + d})^{\sum_{\delta} r_{\delta}} \cdot e(L \tau) \cdot g(q_w)`,

with $`C \ne 0`, $`e(x) = \exp(2 \pi i x)`, the principal square root,
$`L = \sum_{\delta \mid N} \gcd(\delta, c)^2 r_{\delta} / (24 \delta)`, and $`g` holomorphic and
nonvanishing on the unit disc with $`g(0) = 1`. Since
$`e(L \tau) = \exp(w L \cdot 2 \pi i \tau / w)` is the power $`q_w^{w L}`, the order of $`f` at the
cusp $`\sigma \infty` in its local parameter is $`w L`. The exponents need not have even sum, so the
weight $`k = \frac{1}{2} \sum_{\delta} r_{\delta}` may be a half-integer, and $`w L` need not be an
integer. When $`k` is an integer, $`L` is the order at $`i \infty` of $`f \mid[k] \sigma`, in
Mathlib's normalization {name}`UpperHalfPlane.orderAtInfty`, and its sign decides whether
$`f \mid[k] \sigma` is bounded, or tends to zero, at $`i \infty`: these are the cusp conditions that
make an eta quotient a modular form or a cusp form. Moreover $`f \mid[k] \sigma` is multiplied by
$`e(w L)` under $`\tau \mapsto \tau + w`; when $`w L = n` is a natural number it has period $`w`,
and its $`q`-expansion in $`q_w` vanishes to order exactly $`n`.

For a cusp with denominator $`d \mid N` the file proves the arithmetic identity

  $`w L = (N / 24) \sum_{\delta \mid N} \gcd(d, \delta)^2 r_{\delta} / (\gcd(d, N / d) d \delta)`,

whose right side is Ligozat's formula for the order of $`f` at the cusp.

Each factor is treated separately. With $`A = \gcd(\delta, c)`, the first column $`(\delta a, c)` of
$`\operatorname{diag}(\delta, 1) \sigma` has gcd $`A`, so
$`\operatorname{diag}(\delta, 1) \sigma = \sigma' \begin{pmatrix} A & B \\ 0 & \delta / A \end{pmatrix}`
with $`\sigma' \in \operatorname{SL}(2, \mathbb{Z})`, and the transformation law of $`\eta` at
$`\sigma'` gives $`\eta(\delta \sigma \tau) = C \sqrt{c \tau + d} \eta(A (A \tau + B) / \delta)`. By
the product formula $`\eta(z) = e(z / 24) \prod_{n \ge 1} (1 - e(z)^n)`, and since
$`e(A^2 \tau / \delta) = q_w^m` for the positive integer $`m = w A^2 / \delta`
({name}`TauCeti.dvd_cuspWidthGamma0_mul_gcd_sq`), the factor $`\eta(\delta \sigma \tau)` is
$`C' \sqrt{c \tau + d} e(A^2 \tau / (24 \delta))` times the Euler product
$`\prod_{n \ge 1} (1 - (\zeta q_w^m)^n)` for a constant $`\zeta` of norm one.

The file also proves the transformation of $`f` under $`\Gamma_0(N)`. For
$`\gamma = \begin{pmatrix} a & b \\ c & d \end{pmatrix} \in \Gamma_0(N)` and $`\delta \mid N`, the
matrix
$`\gamma_{\delta} = \begin{pmatrix} a & \delta b \\ c / \delta & d \end{pmatrix} \in \operatorname{SL}(2, \mathbb{Z})`
is the conjugate of $`\gamma` by $`\operatorname{diag}(\delta, 1)`
({name}`TauCeti.conjScaleGamma0`). It sends $`\delta \tau` to $`\delta \cdot \gamma \tau` and has
the same automorphy factor $`c \tau + d` at $`\delta \tau` as $`\gamma` at $`\tau`. By the
transformation law of $`\eta`,
$`\eta(\delta \cdot \gamma \tau) = \varepsilon(\gamma_{\delta}) \sqrt{c \tau + d} \eta(\delta \tau)`
({name}`TauCeti.ModularForm.eta_natCast_mul_smul`), so
$`f(\gamma \tau) = \left(\prod_{\delta} \varepsilon(\gamma_{\delta})^{r_{\delta}}\right) \cdot \left(\sqrt{c \tau + d}\right)^{\sum_{\delta} r_{\delta}} \cdot f(\tau)`.
When $`\sum_{\delta} r_{\delta} = 2 k` is even this is the slash relation
$`f \mid[k] \gamma = \left(\prod_{\delta} \varepsilon(\gamma_{\delta})^{r_{\delta}}\right) \cdot f`,
and the multiplier $`\gamma \mapsto \prod_{\delta} \varepsilon(\gamma_{\delta})^{r_{\delta}}` is a
character of $`\Gamma_0(N)` with values in the 24th roots of unity. Evaluating it as a Kronecker
symbol in $`d` is the arithmetic half of the criterion of Newman, Gordon–Hughes and Ligozat, whose
cusp conditions are the orders above.

## Main definitions

* {forward_lean}`TauCeti.ModularForm.etaQuotient N r`: the eta quotient
  $`\prod_{\delta \mid N} \eta(\delta \tau)^r \delta`.
* {forward_lean}`TauCeti.ModularForm.etaQuotientOrder N r c`: the order $`L` at a cusp with
  denominator $`c`.
* {forward_lean}`TauCeti.ModularForm.etaQuotientMultiplier N r γ`: the multiplier
  $`\prod_{\delta \mid N} \varepsilon(\gamma_{\delta})^{r(\delta)}` at $`\gamma \in \Gamma_0(N)`.

## Main results

* {forward}`TauCeti.ModularForm.etaQuotient_ne_zero`,
  {forward}`TauCeti.ModularForm.mdifferentiable_etaQuotient`: an eta quotient is nonvanishing and
  holomorphic on the upper half-plane.
* {forward}`TauCeti.ModularForm.exists_eta_natCast_mul_smul_eq`:
  $`\eta(\delta \sigma \tau) = C \sqrt{c \tau + d} \eta(A (A \tau + B) / \delta)` with
  $`A = \gcd(\delta, c)`.
* {forward}`TauCeti.ModularForm.exists_etaQuotient_smul_eq_mul_comp_qParam`: the expansion of
  $`f(\sigma \tau)` in the local parameter $`q_w` of the cusp $`\sigma \infty`.
* {forward}`TauCeti.ModularForm.exists_tendsto_etaQuotient_smul_div`: the leading term of
  $`f(\sigma \tau)`.
* {forward}`TauCeti.ModularForm.orderAtInfty_etaQuotient_slash`:
  $`\operatorname{orderAtInfty}(f \mid[k] \sigma) = L`.
* {forward}`TauCeti.ModularForm.isBoundedAtImInfty_etaQuotient_slash_iff`,
  {forward}`TauCeti.ModularForm.isZeroAtImInfty_etaQuotient_slash_iff`: $`f \mid[k] \sigma` is
  bounded at $`i \infty` exactly when $`0 \le L`, and tends to zero exactly when $`0 < L`.
* {forward}`TauCeti.ModularForm.natCast_div_gcd_mul_etaQuotientOrder`: $`w L` equals Ligozat's
  expression.
* {forward}`TauCeti.ModularForm.etaQuotient_slash_apply_cuspWidthGamma0_vadd`: $`f \mid[k] \sigma`
  is multiplied by $`e(w L)` under $`\tau \mapsto \tau + w`.
* {forward}`TauCeti.ModularForm.etaQuotient_slash_qExpansion_order`: when $`m w L = n` is a natural
  number, the $`q`-expansion of $`f \mid[k] \sigma` at width $`m w` has order exactly $`n`.
* {forward}`TauCeti.ModularForm.orderAtCusp_etaQuotient_slash`: {name}`TauCeti.orderAtCusp` equals
  $`w L` when the leading exponent in the doubled-width parameter is a natural number.
* {forward}`TauCeti.ModularForm.orderAtCusp_etaQuotient_slash_of_dvd`: Ligozat’s divisor-sum formula
  for {name}`TauCeti.orderAtCusp` when the cusp denominator divides $`N`.
* {forward}`TauCeti.ModularForm.etaQuotientOrder_gcd`: $`L` depends on $`c` only through
  $`\gcd(N, c)`, so {forward}`TauCeti.ModularForm.forall_etaQuotientOrder_iff` reduces a condition
  at every cusp to the divisors of $`N`.
* {forward}`TauCeti.ModularForm.etaQuotient_add_intCast`: the translation law
  $`f(\tau + n) = e^{\pi i n (\sum_{\delta} \delta r_{\delta}) / 12} f(\tau)`.
* {forward}`TauCeti.ModularForm.etaQuotient_smul`: the transformation of $`f` under
  $`\gamma \in \Gamma_0(N)`.
* {forward}`TauCeti.ModularForm.etaQuotient_slash`:
  $`f \mid[k] \gamma = \left(\prod_{\delta} \varepsilon(\gamma_{\delta})^{r_{\delta}}\right) \cdot f`
  when $`\sum_{\delta} r_{\delta} = 2 k`.
* {forward}`TauCeti.ModularForm.etaQuotientMultiplier_pow_twentyFour`,
  {forward}`TauCeti.ModularForm.etaQuotientMultiplier_one`,
  {forward}`TauCeti.ModularForm.etaQuotientMultiplier_mul`: the multiplier is a 24th root of unity,
  and multiplicative when $`\sum_{\delta} r_{\delta}` is even.
* {forward}`TauCeti.ModularForm.etaQuotientMultiplier_negOne`,
  {forward}`TauCeti.ModularForm.etaQuotientMultiplier_T_zpow`: the multiplier at $`-1` is
  $`(-i)^{\sum_{\delta} r_{\delta}}`, and at $`T^n` it is the factor of the translation law.
* {forward}`TauCeti.ModularForm.etaQuotientMultiplier_eq_of_etaQuotient_smul_eq`: the multiplier is
  determined by the transformation law at a single point;
  {forward (full := TauCeti.ModularForm.etaQuotientMultiplier_ne_zero)}`etaQuotientMultiplier_ne_zero`
  and {forward (full := TauCeti.ModularForm.norm_etaQuotientMultiplier)}`norm_etaQuotientMultiplier`
  record that it is a unit of norm one.
* {forward}`TauCeti.ModularForm.etaQuotientMultiplier_cuspGeneratorGamma0`,
  {forward}`TauCeti.ModularForm.etaQuotientMultiplier_cuspGeneratorGamma0_eq_one_iff`: the
  multiplier at the generator of the stabilizer of the cusp $`\sigma \infty` is $`e(w L)`, so it is
  $`1` exactly when $`w L` is an integer.

## References

* K. Ono, _The Web of Modularity_, Theorems 1.64 and 1.65.
* G. Ligozat, _Courbes modulaires de genre 1_, Bull. Soc. Math. France Mém. *43* (1975).
* J. Rouse and J. J. Webb, _On spaces of modular forms spanned by eta-quotients_,
  Adv. Math. *272* (2015), §1.
* T. M. Apostol, _Modular Functions and Dirichlet Series in Number Theory_, 2nd ed., GTM 41,
  Theorem 3.4.
-/

public section

open Complex Filter Topology
open UpperHalfPlane (atImInfty IsBoundedAtImInfty IsZeroAtImInfty orderAtInfty sqrt_denom_ne_zero)
open scoped Real ModularForm MatrixGroups UpperHalfPlane Manifold

namespace TauCeti.ModularForm

/-! ### $`\eta(\delta \tau)` at an arbitrary cusp -/

/-- The integer data of the factorization
$`\operatorname{diag}(\delta, 1) \sigma = \sigma' \begin{pmatrix} A & B \\ 0 & D \end{pmatrix}`:
with $`A = \gcd(\delta, c)`, $`\delta = A D` with $`D > 0`, $`c = A c'`, and Bézout coefficients
$`A = \delta x + c y`. -/
private theorem exists_gcd_decomposition (δ : ℕ) [NeZero δ] (c : ℤ) :
    ∃ D c' x y : ℤ, 0 < D ∧ (δ : ℤ) = Nat.gcd δ c.natAbs * D ∧
      c = Nat.gcd δ c.natAbs * c' ∧ (Nat.gcd δ c.natAbs : ℤ) = δ * x + c * y := by
  have hAg : (Nat.gcd δ c.natAbs : ℤ) = Int.gcd δ c := by simp [Int.gcd]
  obtain ⟨D, hD⟩ : (Nat.gcd δ c.natAbs : ℤ) ∣ δ := by rw [hAg]; exact Int.gcd_dvd_left ..
  obtain ⟨c', hc'⟩ : (Nat.gcd δ c.natAbs : ℤ) ∣ c := by rw [hAg]; exact Int.gcd_dvd_right ..
  have hδ : (0 : ℤ) < δ := by exact_mod_cast NeZero.pos δ
  refine ⟨D, c', Int.gcdA δ c, Int.gcdB δ c,
    pos_of_mul_pos_right (hD ▸ hδ) (Int.natCast_nonneg _), hD, hc', ?_⟩
  rw [hAg]
  exact Int.gcd_eq_gcd_ab δ c

/-- The automorphy factor of
$`\sigma' = \begin{pmatrix} D a & x \delta b - y \\ c' & x d \end{pmatrix}` at
$`w = A (A \tau + y d) / \delta` is $`(c \tau + d) / D`. -/
private theorem denom_eq_of_gcd_decomposition {A D δ c c' d x y τ : ℂ} (hδ : δ = A * D)
    (hc : c = A * c') (hbez : A = δ * x + c * y) (hA : A ≠ 0) (hD : D ≠ 0) :
    c' * (A * (A * τ + y * d) / δ) + x * d = D⁻¹ * (c * τ + d) := by
  have hδ0 : δ ≠ 0 := hδ ▸ mul_ne_zero hA hD
  field_simp
  linear_combination (-(τ * c) - d) * hδ + (-(τ * A * D) - D * d * y) * hc - D * d * hbez

/-- $`\sigma' = \begin{pmatrix} D a & x \delta b - y \\ c' & x d \end{pmatrix}` maps
$`w = A (A \tau + y d) / \delta` to $`\delta \sigma \tau`. -/
private theorem smul_eq_of_gcd_decomposition {A D δ a b c d x y τ : ℂ} (hδ : δ = A * D)
    (hbez : A = δ * x + c * y) (hdet : a * d - b * c = 1) (hA : A ≠ 0)
    (hD : D ≠ 0) (hj : c * τ + d ≠ 0) :
    (D * a * (A * (A * τ + y * d) / δ) + (x * δ * b - y)) / (D⁻¹ * (c * τ + d)) =
      δ * ((a * τ + b) / (c * τ + d)) := by
  have hδ0 : δ ≠ 0 := hδ ▸ mul_ne_zero hA hD
  have hj' : τ * c + d ≠ 0 := by rwa [mul_comm]
  field_simp
  linear_combination (-(a * τ * (δ + A * D)) - δ * b - D * a * y * d) * hδ +
    (D * δ * y) * hdet - (D * δ * b) * hbez

/-- *$`\eta(\delta \tau)` at the cusp $`\sigma \infty`.* For $`\delta \ge 1` and
$`\sigma = \begin{pmatrix} a & b \\ c & d \end{pmatrix} \in \operatorname{SL}(2, \mathbb{Z})`, put
$`A = \gcd(\delta, c)`. Then
$`\eta(\delta \sigma \tau) = C \sqrt{c \tau + d} \eta(A (A \tau + B) / \delta)` on the upper
half-plane, for some nonzero constant $`C` and integer $`B`, with the principal square root. -/
theorem exists_eta_natCast_mul_smul_eq (δ : ℕ) [NeZero δ] (σ : SL(2, ℤ)) :
    ∃ (C : ℂ) (B : ℤ), C ≠ 0 ∧ ∀ τ : ℍ,
      η (δ * ((σ • τ : ℍ) : ℂ)) = C * Complex.sqrt ((σ 1 0 : ℂ) * τ + σ 1 1) *
        η (Nat.gcd δ (σ 1 0).natAbs * (Nat.gcd δ (σ 1 0).natAbs * (τ : ℂ) + B) / δ) := by
  set A := Nat.gcd δ (σ 1 0).natAbs
  obtain ⟨D, c', x, y, hD, hδ, hc, hbez⟩ := exists_gcd_decomposition δ (σ 1 0)
  have hA : (A : ℂ) ≠ 0 := by exact_mod_cast (Nat.gcd_pos_of_pos_left _ (NeZero.pos δ)).ne'
  have hD0 : (D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  have hdet : σ 0 0 * σ 1 1 - σ 0 1 * σ 1 0 = 1 := by
    have := σ.det_coe
    rwa [Matrix.det_fin_two] at this
  -- `diag(δ, 1) σ = σ' (A B; 0 D)` with `B = y d`.
  -- `Matrix.SpecialLinearGroup.mk` comes from mathlib4 #45242.
  let σ' : SL(2, ℤ) := .mk !![D * σ 0 0, x * δ * σ 0 1 - y; c', x * σ 1 1] (by
    rw [Matrix.det_fin_two_of]
    refine mul_left_cancel₀ (a := (A : ℤ)) (by exact_mod_cast hA) ?_
    linear_combination (-(σ 0 0 * x * σ 1 1)) * hδ + (x * δ * σ 0 1 - y) * hc +
      (δ * x) * hdet - hbez)
  refine ⟨etaMultiplier σ' * Complex.sqrt (D : ℂ)⁻¹, y * σ 1 1,
    mul_ne_zero (etaMultiplier_ne_zero σ') (Complex.sqrt_eq_zero_iff.not.2 (inv_ne_zero hD0)),
    fun τ ↦ ?_⟩
  let w : ℍ := ⟨A * (A * τ + (y * σ 1 1 : ℤ)) / δ, by
    have : 0 < (A : ℝ) := by exact_mod_cast Nat.gcd_pos_of_pos_left _ (NeZero.pos δ)
    have : 0 < (δ : ℝ) := by exact_mod_cast NeZero.pos δ
    simp only [Complex.div_natCast_im, Complex.mul_im, Complex.add_im, Complex.natCast_re,
      Complex.natCast_im, Complex.intCast_im, UpperHalfPlane.coe_im, zero_mul, add_zero]
    positivity⟩
  have hwC : (w : ℂ) = A * (A * τ + (y * σ 1 1 : ℤ)) / δ := rfl
  have hδC : (δ : ℂ) = A * D := by exact_mod_cast hδ
  have hcC : (σ 1 0 : ℂ) = A * c' := by exact_mod_cast hc
  have hbezC : (A : ℂ) = δ * x + σ 1 0 * y := by exact_mod_cast hbez
  have hden : (σ' 1 0 : ℂ) * w + σ' 1 1 = (D : ℂ)⁻¹ * ((σ 1 0 : ℂ) * τ + σ 1 1) := by
    simpa [σ', hwC] using denom_eq_of_gcd_decomposition (d := (σ 1 1 : ℂ)) (τ := τ) hδC hcC hbezC
      hA hD0
  have hsmul : ((σ' • w : ℍ) : ℂ) = δ * ((σ • τ : ℍ) : ℂ) := by
    have hτ : (σ 1 0 : ℂ) * τ + σ 1 1 ≠ 0 := UpperHalfPlane.denom_ne_zero σ τ
    rw [UpperHalfPlane.coe_specialLinearGroup_apply, UpperHalfPlane.coe_specialLinearGroup_apply]
    simp only [algebraMap_int_eq, eq_intCast, Complex.ofReal_intCast]
    rw [hden]
    simpa [σ', hwC] using smul_eq_of_gcd_decomposition (τ := τ) hδC hbezC
      (by exact_mod_cast hdet) hA hD0 hτ
  have hsqrt := Complex.sqrt_ofReal_mul (r := (D : ℝ)⁻¹) (by positivity)
    ((σ 1 0 : ℂ) * τ + σ 1 1)
  push_cast at hsqrt
  rw [← hsmul, eta_smul σ' w, hden, hsqrt, hwC]
  ring

/-- *$`\eta(\delta \tau)` in the local parameter of the cusp $`\sigma \infty`.* For $`\delta \mid N`
and $`\sigma = \begin{pmatrix} a & b \\ c & d \end{pmatrix} \in \operatorname{SL}(2, \mathbb{Z})`,
let {forward_lean}`w = cuspWidthGamma0 N σ` be the width of the cusp $`\sigma \infty` of
$`\Gamma_0(N)`, $`q_w = e(\tau / w)` its local parameter and $`A = \gcd(\delta, c)`. Then
$`\eta(\delta \sigma \tau) = C \sqrt{c \tau + d} e(A^2 \tau / (24 \delta)) \prod_{n \ge 1} (1 - (\zeta q_w^m)^n)`
for some $`C \ne 0`, some $`\zeta` of norm one and the positive integer $`m = w A^2 / \delta`. -/
private theorem exists_eta_natCast_mul_smul_eq_tprod {N δ : ℕ} (hδ : δ ∈ N.divisors)
    (σ : SL(2, ℤ)) :
    ∃ (C ζ : ℂ) (m : ℕ), C ≠ 0 ∧ ‖ζ‖ = 1 ∧ m ≠ 0 ∧ ∀ τ : ℍ,
      η (δ * ((σ • τ : ℍ) : ℂ)) = C * Complex.sqrt ((σ 1 0 : ℂ) * τ + σ 1 1) *
        cexp (2 * π * I * ((Nat.gcd δ (σ 1 0).natAbs ^ 2 / (24 * δ) : ℚ) : ℂ) * τ) *
          ∏' n : ℕ, (1 - (ζ * Function.Periodic.qParam (cuspWidthGamma0 N σ) τ ^ m) ^ (n + 1)) := by
  have hδ0 : 0 < δ := Nat.pos_of_mem_divisors hδ
  have : NeZero δ := ⟨hδ0.ne'⟩
  have : NeZero N := ⟨(Nat.mem_divisors.mp hδ).2⟩
  obtain ⟨C, B, hC, h⟩ := exists_eta_natCast_mul_smul_eq δ σ
  set A := Nat.gcd δ (σ 1 0).natAbs
  set w := cuspWidthGamma0 N σ
  obtain ⟨m, hm⟩ := dvd_cuspWidthGamma0_mul_gcd_sq (Nat.dvd_of_mem_divisors hδ) σ
  have hA : 0 < A := Nat.gcd_pos_of_pos_left _ hδ0
  have hw : 0 < w := cuspWidthGamma0_pos N σ
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact (Nat.mul_pos hw (pow_pos hA 2)).ne' (hm.trans (mul_zero δ))
  refine ⟨C * cexp (2 * π * I * (A * B / (24 * δ))), cexp (2 * π * I * (A * B / δ)), m,
    mul_ne_zero hC (exp_ne_zero _), ?_, hm0, fun τ ↦ ?_⟩
  · rw [norm_exp]
    simp
  -- `e(A (A τ + B) / δ) = ζ q_w ^ m`, since `m / w = A² / δ`.
  have hm' : (m : ℂ) = w * A ^ 2 / δ := by
    rw [eq_div_iff (by exact_mod_cast hδ0.ne')]
    exact_mod_cast (hm.trans (mul_comm δ m)).symm
  have hq : cexp (2 * π * I * (A * (A * τ + B) / δ)) =
      cexp (2 * π * I * (A * B / δ)) * Function.Periodic.qParam w τ ^ m := by
    rw [Function.Periodic.qParam, ← exp_natCast_mul, ← exp_add]
    congr 1
    have : (w : ℂ) ≠ 0 := by exact_mod_cast hw.ne'
    rw [hm']
    push_cast
    field_simp
    ring
  have h24 : cexp (2 * π * I * (A * (A * τ + B) / δ) / 24) =
      cexp (2 * π * I * (A * B / (24 * δ))) *
        cexp (2 * π * I * ((A ^ 2 / (24 * δ) : ℚ) : ℂ) * τ) := by
    rw [← exp_add]
    congr 1
    push_cast
    field_simp
    ring
  rw [h τ, eta_eq_exp_mul_tprod, h24, hq]
  ring

/-! ### Eta quotients -/

/-- The *eta quotient* $`\prod_{\delta \mid N} \eta(\delta \tau)^r \delta` of level {lean}`N` with
integer exponents $`r \delta`. -/
noncomputable def etaQuotient (N : ℕ) (r : ℕ → ℤ) (τ : ℂ) : ℂ :=
  ∏ δ ∈ N.divisors, η (δ * τ) ^ r δ

theorem etaQuotient_apply (N : ℕ) (r : ℕ → ℤ) (τ : ℂ) :
    etaQuotient N r τ = ∏ δ ∈ N.divisors, η (δ * τ) ^ r δ :=
  (rfl)

/-- An eta quotient does not vanish on the upper half-plane. -/
theorem etaQuotient_ne_zero (N : ℕ) (r : ℕ → ℤ) {τ : ℂ} (hτ : 0 < τ.im) :
    etaQuotient N r τ ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun δ hδ ↦ zpow_ne_zero _ <| _root_.ModularForm.eta_ne_zero <| by
    simpa using mul_pos (Nat.cast_pos.2 (Nat.pos_of_mem_divisors hδ)) hτ

/-- An eta quotient is complex differentiable at every point of the upper half-plane. -/
theorem differentiableAt_etaQuotient (N : ℕ) (r : ℕ → ℤ) {τ : ℂ} (hτ : 0 < τ.im) :
    DifferentiableAt ℂ (etaQuotient N r) τ := by
  refine DifferentiableAt.fun_finsetProd fun δ hδ ↦ ?_
  have hδτ : 0 < ((δ : ℂ) * τ).im := by
    simpa using mul_pos (Nat.cast_pos.2 (Nat.pos_of_mem_divisors hδ)) hτ
  exact ((_root_.ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet hδτ).comp τ
    (differentiableAt_id.const_mul _)).zpow
      (Or.inl (_root_.ModularForm.eta_ne_zero hδτ))

/-- An eta quotient is holomorphic on the upper half-plane. -/
theorem mdifferentiable_etaQuotient (N : ℕ) (r : ℕ → ℤ) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun τ : ℍ ↦ etaQuotient N r τ) := fun τ ↦
  (differentiableAt_etaQuotient N r τ.im_pos).mdifferentiableAt.comp τ τ.mdifferentiable_coe

/-- *The translation law of an eta quotient*:
$`f(\tau + n) = e^{\pi i n (\sum_{\delta \mid N} \delta r_{\delta}) / 12} f(\tau)` for every integer
{lean}`n`. -/
theorem etaQuotient_add_intCast (N : ℕ) (r : ℕ → ℤ) (τ : ℂ) (n : ℤ) :
    etaQuotient N r (τ + n) =
      cexp (π * I * n * (∑ δ ∈ N.divisors, (δ * r δ : ℤ)) / 12) * etaQuotient N r τ := by
  have h (δ : ℕ) : η (δ * (τ + n)) ^ r δ =
      cexp (π * I * n * (δ * r δ : ℤ) / 12) * η (δ * τ) ^ r δ := by
    have hδ : (δ : ℂ) * (τ + n) = δ * τ + ((δ * n : ℤ) : ℂ) := by
      push_cast
      ring
    rw [hδ, eta_add_intCast, mul_zpow, ← Complex.exp_intCast_mul]
    congr 2
    push_cast
    ring
  simp only [etaQuotient_apply, h, Finset.prod_mul_distrib, ← Complex.exp_sum, Int.cast_sum,
    Finset.mul_sum, Finset.sum_div]

/-- *The order of an eta quotient at a cusp*,
$`\sum_{\delta \mid N} \gcd(\delta, c)^2 r \delta / (24 \delta)`. For
$`\sigma \in \operatorname{SL}(2, \mathbb{Z})` with lower-left entry {lean}`c` it is the order at
$`i \infty`, in the parameter $`e(\tau)`, of {lean}`etaQuotient N r` transported by $`\sigma`
({forward}`orderAtInfty_etaQuotient_slash`); this is the order of {lean}`etaQuotient N r` at the
cusp $`\sigma \infty`. With $`w = N / \gcd(N, c^2)` the width of that cusp of $`\Gamma_0(N)`, $`w`
times this is the order in the local parameter $`e(\tau / w)`
({forward}`exists_etaQuotient_smul_eq_mul_comp_qParam`,
{forward}`etaQuotient_slash_qExpansion_order`), and for $`c \mid N` it equals Ligozat's expression
({forward}`natCast_div_gcd_mul_etaQuotientOrder`). -/
def etaQuotientOrder (N : ℕ) (r : ℕ → ℤ) (c : ℤ) : ℚ :=
  ∑ δ ∈ N.divisors, (Nat.gcd δ c.natAbs ^ 2 * r δ : ℚ) / (24 * δ)

theorem etaQuotientOrder_def (N : ℕ) (r : ℕ → ℤ) (c : ℤ) :
    etaQuotientOrder N r c = ∑ δ ∈ N.divisors, (Nat.gcd δ c.natAbs ^ 2 * r δ : ℚ) / (24 * δ) :=
  (rfl)

/-- At the cusp $`\infty = 1 / 0`, the order of $`\prod_{\delta \mid N} \eta(\delta \tau)^r \delta`
is $`\sum_{\delta \mid N} \delta r \delta / 24`. -/
@[simp]
theorem etaQuotientOrder_zero (N : ℕ) (r : ℕ → ℤ) :
    etaQuotientOrder N r 0 = ∑ δ ∈ N.divisors, (δ * r δ : ℚ) / 24 := by
  refine Finset.sum_congr rfl fun δ hδ ↦ ?_
  have : (δ : ℚ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors hδ).ne'
  rw [Int.natAbs_zero, Nat.gcd_zero_right]
  field_simp

/-- The order of an eta quotient at a cusp depends on its denominator {lean}`c` only through
$`\gcd(N, c)`, a divisor of {lean}`N` when $`N \ne 0`. -/
theorem etaQuotientOrder_gcd (N : ℕ) (r : ℕ → ℤ) (c : ℤ) :
    etaQuotientOrder N r (N.gcd c.natAbs) = etaQuotientOrder N r c := by
  simp only [etaQuotientOrder_def, Int.natAbs_natCast]
  refine Finset.sum_congr rfl fun δ hδ ↦ ?_
  rw [← Nat.gcd_assoc, Nat.gcd_eq_left (Nat.dvd_of_mem_divisors hδ)]

/-- A property of the order of an eta quotient holds at every cusp exactly when it holds at the
divisors of {lean}`N`, since the order at $`c` is the order at $`\gcd(N, c)`
({name}`etaQuotientOrder_gcd`). -/
theorem forall_etaQuotientOrder_iff (N : ℕ) [NeZero N] (r : ℕ → ℤ) {p : ℚ → Prop} :
    (∀ c : ℤ, p (etaQuotientOrder N r c)) ↔ ∀ d ∈ N.divisors, p (etaQuotientOrder N r d) := by
  refine ⟨fun h d _ ↦ h d, fun h c ↦ ?_⟩
  rw [← etaQuotientOrder_gcd]
  exact h _ (Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _, NeZero.ne N⟩)

/-- *Ligozat's formula*, as an identity in $`\mathbb{Q}`. For $`d \mid N` and
$`w = N / \gcd(N, d^2)`,
$`w \cdot \operatorname{etaQuotientOrder}(N, r, d) = (N / 24) \sum_{\delta \mid N} \gcd(d, \delta)^2 r(\delta) / (\gcd(d, N / d) d \delta)`.

Here $`w` is the width {name}`TauCeti.cuspWidthGamma0` of a cusp $`a / d` of $`\Gamma_0(N)`, and the
left side is the order of $`\prod_{\delta \mid N} \eta(\delta \tau)^r \delta` at that cusp in its
local parameter $`e(\tau / w)` ({forward}`exists_etaQuotient_smul_eq_mul_comp_qParam`,
{forward}`etaQuotient_slash_qExpansion_order`). -/
theorem natCast_div_gcd_mul_etaQuotientOrder (N : ℕ) (r : ℕ → ℤ) {d : ℕ} (hd : d ∣ N) :
    ((N / Nat.gcd N (d ^ 2) : ℕ) : ℚ) * etaQuotientOrder N r d = N / 24 *
      ∑ δ ∈ N.divisors, (Nat.gcd d δ ^ 2 * r δ : ℚ) / (Nat.gcd d (N / d) * d * δ) := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp [etaQuotientOrder]
  obtain ⟨m, rfl⟩ := hd
  have hd0 : 0 < d := Nat.pos_of_ne_zero (left_ne_zero_of_mul hN)
  have hg : Nat.gcd (d * m) (d ^ 2) = d * Nat.gcd d m := by
    rw [sq, Nat.gcd_mul_left, Nat.gcd_comm]
  have hg0 : (Nat.gcd d m : ℚ) ≠ 0 := by exact_mod_cast (Nat.gcd_pos_of_pos_left _ hd0).ne'
  rw [Nat.mul_div_cancel_left m hd0, hg, Nat.mul_div_mul_left _ _ hd0,
    Nat.cast_div (Nat.gcd_dvd_right d m) hg0, etaQuotientOrder, Int.natAbs_natCast,
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun δ hδ ↦ ?_
  have : (δ : ℚ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors hδ).ne'
  have : (d : ℚ) ≠ 0 := by exact_mod_cast hd0.ne'
  rw [Nat.gcd_comm δ d]
  push_cast
  field_simp

/-- *An eta quotient in the local parameter of a cusp.* For
$`\sigma = \begin{pmatrix} a & b \\ c & d \end{pmatrix} \in \operatorname{SL}(2, \mathbb{Z})`, let
{forward_lean}`w = cuspWidthGamma0 N σ` be the width of the cusp $`\sigma \infty` of $`\Gamma_0(N)`
and $`q_w = e(\tau / w)` its local parameter, where $`e(x) = \exp(2 \pi i x)`. Then

  $`f(\sigma \tau) = C (\sqrt{c \tau + d})^{\sum_{\delta} r \delta} e(L \tau) g(q_w)`

for {forward_lean}`f = etaQuotient N r`, {forward_lean}`L = etaQuotientOrder N r c`, some $`C \ne 0`
and some $`g` holomorphic and nonvanishing on the unit disc with $`g(0) = 1`. Since
$`e(L \tau) = \exp(w L \cdot 2 \pi i \tau / w)` is the power $`q_w^{w L}`, the order of $`f` at
$`\sigma \infty` in the local parameter $`q_w` is $`w L`, which for $`c \mid N` is Ligozat's
expression of {name}`natCast_div_gcd_mul_etaQuotientOrder`. No parity or congruence condition on the
exponents is needed, and $`w L` need not be an integer. -/
theorem exists_etaQuotient_smul_eq_mul_comp_qParam (N : ℕ) (r : ℕ → ℤ) (σ : SL(2, ℤ)) :
    ∃ (C : ℂ) (g : ℂ → ℂ), C ≠ 0 ∧ DifferentiableOn ℂ g (Metric.ball 0 1) ∧ g 0 = 1 ∧
      (∀ q ∈ Metric.ball (0 : ℂ) 1, g q ≠ 0) ∧ ∀ τ : ℍ,
        etaQuotient N r (σ • τ : ℍ) =
          C * Complex.sqrt ((σ 1 0 : ℂ) * τ + σ 1 1) ^ (∑ δ ∈ N.divisors, r δ) *
            cexp (2 * π * I * etaQuotientOrder N r (σ 1 0) * τ) *
              g (Function.Periodic.qParam (cuspWidthGamma0 N σ) τ) := by
  choose! C ζ m hC hζ hm hfac using fun δ (hδ : δ ∈ N.divisors) ↦
    exists_eta_natCast_mul_smul_eq_tprod hδ σ
  -- The Euler function `E(x) = ∏_{n ≥ 1} (1 - xⁿ)`, holomorphic and nonvanishing on the unit
  -- disc, evaluated at `ζ_δ q ^ m_δ`, which stays in the disc.
  set E : ℂ → ℂ := fun x ↦ ∏' n : ℕ, (1 - x ^ (n + 1))
  have hball (δ : ℕ) (hδ : δ ∈ N.divisors) {q : ℂ} (hq : q ∈ Metric.ball (0 : ℂ) 1) :
      ζ δ * q ^ m δ ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff] at hq ⊢
    rw [norm_mul, hζ δ hδ, one_mul, norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (hm δ hδ)
  have hE {x : ℂ} (hx : x ∈ Metric.ball (0 : ℂ) 1) : E x ≠ 0 :=
    tprod_one_sub_pow_ne_zero (mem_ball_zero_iff.mp hx)
  refine ⟨∏ δ ∈ N.divisors, C δ ^ r δ, fun q ↦ ∏ δ ∈ N.divisors, E (ζ δ * q ^ m δ) ^ r δ,
    Finset.prod_ne_zero_iff.2 fun δ hδ ↦ zpow_ne_zero _ (hC δ hδ), ?_, ?_, ?_, fun τ ↦ ?_⟩
  · refine DifferentiableOn.fun_finsetProd fun δ hδ ↦ DifferentiableOn.zpow ?_
      (Or.inl fun q hq ↦ hE (hball δ hδ hq))
    exact _root_.ModularForm.differentiableOn_tprod_one_sub_pow.comp (by fun_prop)
      fun q hq ↦ hball δ hδ hq
  · refine Finset.prod_eq_one fun δ hδ ↦ ?_
    simp [E, zero_pow (hm δ hδ)]
  · exact fun q hq ↦ Finset.prod_ne_zero_iff.2 fun δ hδ ↦ zpow_ne_zero _ (hE (hball δ hδ hq))
  set s := Complex.sqrt ((σ 1 0 : ℂ) * τ + σ 1 1)
  have hs : s ≠ 0 := sqrt_denom_ne_zero σ τ
  have hexp : cexp (2 * π * I * etaQuotientOrder N r (σ 1 0) * τ) = ∏ δ ∈ N.divisors,
      cexp (2 * π * I * ((Nat.gcd δ (σ 1 0).natAbs ^ 2 / (24 * δ) : ℚ) : ℂ) * τ) ^ r δ := by
    simp_rw [← exp_intCast_mul, ← exp_sum, etaQuotientOrder, Rat.cast_sum, Finset.mul_sum,
      Finset.sum_mul]
    refine congrArg cexp (Finset.sum_congr rfl fun δ _ ↦ ?_)
    push_cast
    ring
  rw [etaQuotient_apply, hexp, ← Finset.prod_zpow_eq_zpow_sum_of_isUnit N.divisors hs.isUnit r,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun δ hδ ↦ ?_
  rw [hfac δ hδ τ, mul_zpow, mul_zpow, mul_zpow]

/-- *The leading term of an eta quotient at a cusp.* For
$`\sigma = \begin{pmatrix} a & b \\ c & d \end{pmatrix} \in \operatorname{SL}(2, \mathbb{Z})`,
$`f(\sigma \tau) \sim C \left(\sqrt{c \tau + d}\right)^{\sum_{\delta} r(\delta)} e(L \tau)` as
$`\operatorname{Im} \tau \to \infty` for some $`C \ne 0`, where {forward_lean}`f = etaQuotient N r`,
$`e(x) = \exp(2 \pi i x)` and {forward_lean}`L = etaQuotientOrder N r c`. -/
theorem exists_tendsto_etaQuotient_smul_div (N : ℕ) (r : ℕ → ℤ) (σ : SL(2, ℤ)) :
    ∃ C : ℂ, C ≠ 0 ∧ Tendsto (fun τ : ℍ ↦ etaQuotient N r (σ • τ : ℍ) /
      (Complex.sqrt ((σ 1 0 : ℂ) * τ + σ 1 1) ^ (∑ δ ∈ N.divisors, r δ) *
        cexp (2 * π * I * etaQuotientOrder N r (σ 1 0) * τ))) atImInfty (𝓝 C) := by
  rcases eq_or_ne N 0 with rfl | hN
  · exact ⟨1, one_ne_zero, by simp [etaQuotient_apply, etaQuotientOrder]⟩
  have : NeZero N := ⟨hN⟩
  obtain ⟨C, g, hC, hg, hg0, -, h⟩ := exists_etaQuotient_smul_eq_mul_comp_qParam N r σ
  refine ⟨C, hC, ?_⟩
  -- `f(σ τ) / ((√(c τ + d)) ^ (∑_δ r δ) e(L τ)) = C g(q_w)`, and `q_w → 0` as `Im τ → ∞`.
  have hq : Tendsto (fun τ : ℍ ↦ Function.Periodic.qParam (cuspWidthGamma0 N σ) τ) atImInfty
      (𝓝 0) :=
    UpperHalfPlane.qParam_tendsto_atImInfty (by exact_mod_cast cuspWidthGamma0_pos N σ)
  have := ((hg.continuousOn.continuousAt (Metric.ball_mem_nhds 0 one_pos)).tendsto.comp hq)
    |>.const_mul C
  rw [hg0, mul_one] at this
  refine this.congr fun τ ↦ ?_
  have hs := zpow_ne_zero (∑ δ ∈ N.divisors, r δ) (sqrt_denom_ne_zero σ τ)
  rw [Function.comp_apply, h τ]
  field_simp

/-- $`\tau \mapsto f(\sigma \tau) / (\sqrt{c \tau + d})^{\sum_{\delta} r \delta}` is comparable to
$`e^{-2 \pi L \operatorname{Im} \tau}` at $`i \infty`, where {forward_lean}`f = etaQuotient N r` and
{forward_lean}`L = etaQuotientOrder N r c`. -/
private theorem isTheta_etaQuotient_smul_div (N : ℕ) (r : ℕ → ℤ) (σ : SL(2, ℤ)) :
    (fun τ : ℍ ↦ etaQuotient N r (σ • τ : ℍ) /
      Complex.sqrt ((σ 1 0 : ℂ) * τ + σ 1 1) ^ (∑ δ ∈ N.divisors, r δ)) =Θ[atImInfty]
      fun τ ↦ Real.exp (-(2 * π * τ.im * etaQuotientOrder N r (σ 1 0))) := by
  obtain ⟨C, hC, hT⟩ := exists_tendsto_etaQuotient_smul_div N r σ
  refine (Asymptotics.isTheta_of_div_tendsto_nhds_ne_zero (hT.congr fun τ ↦ by rw [div_div])
    hC).symm.trans (Asymptotics.IsTheta.of_norm_eventuallyEq (Eventually.of_forall fun τ ↦ ?_))
  simp only [norm_exp]
  congr 1
  simp only [mul_re, re_ofNat, ofReal_re, im_ofNat, ofReal_im, mul_zero, sub_zero, I_re, mul_im,
    zero_mul, add_zero, I_im, mul_one, sub_self, ratCast_re, ratCast_im, UpperHalfPlane.coe_re,
    zero_add, UpperHalfPlane.coe_im, zero_sub, neg_inj]
  ring

/-- For integral {lean}`k` with $`\sum_{\delta} r \delta = 2 k`,
$`\operatorname{etaQuotient}(N, r) \mid[k] \sigma` is
$`\tau \mapsto f(\sigma \tau) / (\sqrt{c \tau + d})^{\sum_{\delta} r \delta}`. -/
private theorem etaQuotient_slash_eq (N : ℕ) (r : ℕ → ℤ) {k : ℤ}
    (hk : ∑ δ ∈ N.divisors, r δ = 2 * k) (σ : SL(2, ℤ)) :
    (fun τ : ℍ ↦ etaQuotient N r τ) ∣[k] σ = fun τ : ℍ ↦ etaQuotient N r (σ • τ : ℍ) /
      Complex.sqrt ((σ 1 0 : ℂ) * τ + σ 1 1) ^ (∑ δ ∈ N.divisors, r δ) := by
  ext τ
  rw [ModularForm.SL_slash_apply, hk, zpow_mul, zpow_ofNat, Complex.sq_sqrt, zpow_neg,
    div_eq_mul_inv]
  simp [UpperHalfPlane.denom]

/-- *The order of an eta quotient at a cusp.* For integral {lean}`k` with
$`\sum_{\delta} r \delta = 2 k` and $`\sigma \in \operatorname{SL}(2, \mathbb{Z})` with lower-left
entry $`c`, the order at $`i \infty` of $`\operatorname{etaQuotient}(N, r) \mid[k] \sigma` is
$`\sum_{\delta \mid N} \gcd(\delta, c)^2 r \delta / (24 \delta)`. -/
theorem orderAtInfty_etaQuotient_slash (N : ℕ) (r : ℕ → ℤ) {k : ℤ}
    (hk : ∑ δ ∈ N.divisors, r δ = 2 * k) (σ : SL(2, ℤ)) :
    orderAtInfty ((fun τ : ℍ ↦ etaQuotient N r τ) ∣[k] σ) =
      ((etaQuotientOrder N r (σ 1 0) : ℝ) : EReal) := by
  rw [etaQuotient_slash_eq N r hk σ]
  exact UpperHalfPlane.orderAtInfty_eq_of_isTheta (isTheta_etaQuotient_smul_div N r σ)

/-- For integral {lean}`k` with $`\sum_{\delta} r \delta = 2 k`,
$`\operatorname{etaQuotient}(N, r) \mid[k] \sigma` is bounded at $`i \infty` exactly when the order
of the eta quotient at the cusp $`\sigma \infty` is nonnegative. -/
theorem isBoundedAtImInfty_etaQuotient_slash_iff (N : ℕ) (r : ℕ → ℤ) {k : ℤ}
    (hk : ∑ δ ∈ N.divisors, r δ = 2 * k) (σ : SL(2, ℤ)) :
    IsBoundedAtImInfty ((fun τ : ℍ ↦ etaQuotient N r τ) ∣[k] σ) ↔
      0 ≤ etaQuotientOrder N r (σ 1 0) := by
  refine ⟨fun h ↦ by exact_mod_cast orderAtInfty_etaQuotient_slash N r hk σ ▸
    h.orderAtInfty_nonneg, fun h ↦ ?_⟩
  rw [etaQuotient_slash_eq N r hk σ]
  refine (isTheta_etaQuotient_smul_div N r σ).isBigO.trans (Asymptotics.IsBigO.of_bound 1 ?_)
  filter_upwards with τ
  simp only [Real.norm_eq_abs, Real.abs_exp, Pi.one_apply, norm_one, one_mul,
    Real.exp_le_one_iff, Left.neg_nonpos_iff]
  have := τ.im_pos
  positivity

/-- For integral {lean}`k` with $`\sum_{\delta} r \delta = 2 k`,
$`\operatorname{etaQuotient}(N, r) \mid[k] \sigma` tends to zero at $`i \infty` exactly when the
order of the eta quotient at the cusp $`\sigma \infty` is positive. -/
theorem isZeroAtImInfty_etaQuotient_slash_iff (N : ℕ) (r : ℕ → ℤ) {k : ℤ}
    (hk : ∑ δ ∈ N.divisors, r δ = 2 * k) (σ : SL(2, ℤ)) :
    IsZeroAtImInfty ((fun τ : ℍ ↦ etaQuotient N r τ) ∣[k] σ) ↔
      0 < etaQuotientOrder N r (σ 1 0) := by
  have hΘ := isTheta_etaQuotient_smul_div N r σ
  rw [etaQuotient_slash_eq N r hk σ] at *
  refine ⟨fun h ↦ ?_, fun h ↦ hΘ.isBigO.trans_tendsto ?_⟩
  · refine lt_of_le_of_ne ((isBoundedAtImInfty_etaQuotient_slash_iff N r hk σ).1 ?_) fun h0 ↦ ?_
    · rw [etaQuotient_slash_eq N r hk σ]
      exact h.isBoundedAtImInfty
    have h1 := hΘ.isBigO_symm.trans_tendsto h
    simp only [← h0, Rat.cast_zero, mul_zero, neg_zero, Real.exp_zero] at h1
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h1)
  · have hlin : Tendsto (fun τ : ℍ ↦ -(2 * π * etaQuotientOrder N r (σ 1 0)) * τ.im) atImInfty
        atBot :=
      (tendsto_comap : Tendsto UpperHalfPlane.im atImInfty atTop).const_mul_atTop_of_neg
        (by simp [Real.pi_pos, h])
    exact (Real.tendsto_exp_atBot.comp hlin).congr fun τ ↦ by
      simp only [neg_mul, Function.comp_apply, Real.exp_eq_exp, neg_inj]
      ring

/-! ### The local parameter of a cusp -/

/-- *The translation law of an eta quotient at a cusp.* For integral {lean}`k` with
$`\sum_{\delta} r \delta = 2 k`, translating by the width $`w` of the cusp $`\sigma \infty` of
$`\Gamma_0(N)` multiplies $`\operatorname{etaQuotient}(N, r) \mid[k] \sigma` by $`e(w L)`, where
{forward_lean}`L = etaQuotientOrder N r c` and $`e(x) = \exp(2 \pi i x)`. In particular
$`\operatorname{etaQuotient}(N, r) \mid[k] \sigma` has period $`w` when the order $`w L` of the eta
quotient in the local parameter $`e(\tau / w)` is an integer. -/
theorem etaQuotient_slash_apply_cuspWidthGamma0_vadd (N : ℕ) (r : ℕ → ℤ) {k : ℤ}
    (hk : ∑ δ ∈ N.divisors, r δ = 2 * k) (σ : SL(2, ℤ)) (τ : ℍ) :
    ((fun τ : ℍ ↦ etaQuotient N r τ) ∣[k] σ) ((cuspWidthGamma0 N σ : ℝ) +ᵥ τ) =
      cexp (2 * π * I * (cuspWidthGamma0 N σ * etaQuotientOrder N r (σ 1 0))) *
        ((fun τ : ℍ ↦ etaQuotient N r τ) ∣[k] σ) τ := by
  obtain ⟨C, g, -, -, -, -, h⟩ := exists_etaQuotient_smul_eq_mul_comp_qParam N r σ
  set τ' : ℍ := (cuspWidthGamma0 N σ : ℝ) +ᵥ τ
  have hτ' : (τ' : ℂ) = cuspWidthGamma0 N σ + τ := by
    rw [UpperHalfPlane.coe_vadd, ofReal_natCast]
  have hq : Function.Periodic.qParam (cuspWidthGamma0 N σ) τ' =
      Function.Periodic.qParam (cuspWidthGamma0 N σ) τ := by
    rw [UpperHalfPlane.coe_vadd, add_comm]
    exact TauCeti.Periodic.periodic_qParam _ _
  have he : cexp (2 * π * I * etaQuotientOrder N r (σ 1 0) * τ') =
      cexp (2 * π * I * (cuspWidthGamma0 N σ * etaQuotientOrder N r (σ 1 0))) *
        cexp (2 * π * I * etaQuotientOrder N r (σ 1 0) * τ) := by
    rw [hτ', ← exp_add]
    ring_nf
  have hs := zpow_ne_zero (∑ δ ∈ N.divisors, r δ) (sqrt_denom_ne_zero σ τ)
  have hs' := zpow_ne_zero (∑ δ ∈ N.divisors, r δ) (sqrt_denom_ne_zero σ τ')
  simp only [etaQuotient_slash_eq N r hk σ]
  rw [h, h, hq, he]
  field_simp

/-- Translating by {lean}`j` cusp widths multiplies the slashed eta quotient by the corresponding
power of its one-width translation factor. -/
theorem etaQuotient_slash_apply_natCast_mul_cuspWidthGamma0_vadd (N : ℕ) (r : ℕ → ℤ)
    {k : ℤ} (hk : ∑ δ ∈ N.divisors, r δ = 2 * k) (σ : SL(2, ℤ)) (j : ℕ) (τ : ℍ) :
    ((fun τ : ℍ ↦ etaQuotient N r τ) ∣[k] σ) (((j : ℝ) * cuspWidthGamma0 N σ) +ᵥ τ) =
      cexp (j * (2 * π * I * (cuspWidthGamma0 N σ * etaQuotientOrder N r (σ 1 0)))) *
        ((fun τ : ℍ ↦ etaQuotient N r τ) ∣[k] σ) τ := by
  induction j with
  | zero => simp
  | succ j ih =>
    simp only [Nat.cast_succ, add_mul, one_mul, exp_add]
    rw [add_comm, add_vadd, etaQuotient_slash_apply_cuspWidthGamma0_vadd N r hk σ,
      ih, mul_left_comm]
    exact (mul_assoc _ _ _).symm

/-- *The order of an eta quotient in a local parameter at a cusp.* For integral {lean}`k` with
$`\sum_{\delta} r \delta = 2 k`, let $`w` be the width of the cusp $`\sigma \infty` of
$`\Gamma_0(N)`. If $`m w L = n` is a natural number, where
{forward_lean}`L = etaQuotientOrder N r c`, then the $`q`-expansion of
$`\operatorname{etaQuotient}(N, r) \mid[k] \sigma` at width $`m w` has order exactly {lean}`n`. For
$`m w > 0`, the local parameter is $`e(\tau / (m w))`.
-/
theorem etaQuotient_slash_qExpansion_order (N : ℕ) (r : ℕ → ℤ) {k : ℤ}
    (hk : ∑ δ ∈ N.divisors, r δ = 2 * k) (σ : SL(2, ℤ)) {m n : ℕ}
    (hn : (m : ℚ) * cuspWidthGamma0 N σ * etaQuotientOrder N r (σ 1 0) = n) :
    (UpperHalfPlane.qExpansion ((m : ℝ) * cuspWidthGamma0 N σ)
      ((fun τ : ℍ ↦ etaQuotient N r τ) ∣[k] σ)).order = n := by
  have hw₀ : (0 : ℝ) ≤ (m : ℝ) * cuspWidthGamma0 N σ := by positivity
  rcases hw₀.eq_or_lt with hw | hw
  · have hwQ : (m : ℚ) * cuspWidthGamma0 N σ = 0 := by exact_mod_cast hw.symm
    have hn₀ : n = 0 := by simpa only [hwQ, zero_mul, eq_comm, Nat.cast_eq_zero] using hn
    rw [hn₀, ← hw, Nat.cast_zero, TauCeti.UpperHalfPlane.qExpansion_of_nonpos le_rfl]
    apply UpperHalfPlane.qExpansion_order_eq_zero_of_cuspFunction_ne_zero
    rw [UpperHalfPlane.cuspFunction_const, etaQuotient_slash_eq N r hk σ]
    exact div_ne_zero (etaQuotient_ne_zero N r (σ • UpperHalfPlane.ofComplex 0).im_pos)
      (zpow_ne_zero (∑ δ ∈ N.divisors, r δ) (sqrt_denom_ne_zero σ (UpperHalfPlane.ofComplex 0)))
  have hper : Function.Periodic
      (((fun τ : ℍ ↦ etaQuotient N r τ) ∣[k] σ) ∘ UpperHalfPlane.ofComplex)
      (↑((m : ℝ) * cuspWidthGamma0 N σ) : ℂ) := by
    refine UpperHalfPlane.periodic_comp_ofComplex fun τ ↦ ?_
    have hphase : (m : ℂ) * cuspWidthGamma0 N σ * etaQuotientOrder N r (σ 1 0) = n := by
      exact_mod_cast hn
    have hz : (m : ℂ) * (2 * π * I * (cuspWidthGamma0 N σ * etaQuotientOrder N r (σ 1 0))) =
        n * (2 * π * I) := by
      linear_combination (2 * π * I) * hphase
    rw [etaQuotient_slash_apply_natCast_mul_cuspWidthGamma0_vadd N r hk σ, hz,
      exp_nat_mul_two_pi_mul_I, one_mul]
  have hL : (etaQuotientOrder N r (σ 1 0) : ℝ) = n / ((m : ℝ) * cuspWidthGamma0 N σ) :=
    (eq_div_iff hw.ne').mpr (by rw [mul_comm]; exact_mod_cast hn)
  refine TauCeti.qExpansion_order_eq_of_orderAtInfty_eq hw hper
    (by rw [ModularForm.SL_slash]; exact (mdifferentiable_etaQuotient N r).slash k _)
    ((isBoundedAtImInfty_etaQuotient_slash_iff N r hk σ).mpr ?_)
    (by rw [orderAtInfty_etaQuotient_slash N r hk σ, hL])
  exact_mod_cast hL ▸ div_nonneg n.cast_nonneg hw.le

/-- At any cusp $`\sigma \infty`, if the leading exponent of the weight-{lean}`k` slashed eta
quotient in the doubled-width parameter is natural, {name}`TauCeti.orderAtCusp` is the cusp width
times {name}`etaQuotientOrder`. -/
theorem orderAtCusp_etaQuotient_slash (N : ℕ) (r : ℕ → ℤ) {k : ℤ}
    (hk : ∑ δ ∈ N.divisors, r δ = 2 * k) (σ : SL(2, ℤ)) {n : ℕ}
    (hn : 2 * (cuspWidthGamma0 N σ : ℚ) * etaQuotientOrder N r (σ 1 0) = n) :
    TauCeti.orderAtCusp (cuspWidthGamma0 N σ) ((fun τ : ℍ ↦ etaQuotient N r τ) ∣[k] σ) =
      (cuspWidthGamma0 N σ : ℚ) * etaQuotientOrder N r (σ 1 0) := by
  have hq : (UpperHalfPlane.qExpansion (2 * cuspWidthGamma0 N σ)
      ((fun τ : ℍ ↦ etaQuotient N r τ) ∣[k] σ)).order = n := by
    simpa only [Nat.cast_ofNat] using etaQuotient_slash_qExpansion_order N r hk σ (m := 2) hn
  have hc : TauCeti.qExpansionOrderAtCusp (2 * cuspWidthGamma0 N σ)
      ((fun τ : ℍ ↦ etaQuotient N r τ) ∣[k] σ) = n := by
    rw [TauCeti.qExpansionOrderAtCusp_def, hq, ENat.toNat_natCast]
  rw [TauCeti.orderAtCusp_def, hc, Int.cast_natCast, ← hn]
  ring

/-- *Ligozat’s formula for {name}`TauCeti.orderAtCusp`.* If the cusp denominator divides {lean}`N`
and the weight-{lean}`k` slashed eta quotient has natural leading exponent in the doubled-width
parameter, the cusp order equals Ligozat’s divisor sum (Rouse–Webb, §1). -/
theorem orderAtCusp_etaQuotient_slash_of_dvd (N : ℕ) (r : ℕ → ℤ) {k : ℤ}
    (hk : ∑ δ ∈ N.divisors, r δ = 2 * k) (σ : SL(2, ℤ))
    (hd : (σ 1 0).natAbs ∣ N) {n : ℕ}
    (hn : 2 * (cuspWidthGamma0 N σ : ℚ) * etaQuotientOrder N r (σ 1 0) = n) :
    TauCeti.orderAtCusp (cuspWidthGamma0 N σ) ((fun τ : ℍ ↦ etaQuotient N r τ) ∣[k] σ) =
      N / 24 * ∑ δ ∈ N.divisors, (Nat.gcd (σ 1 0).natAbs δ ^ 2 * r δ : ℚ) /
        (Nat.gcd (σ 1 0).natAbs (N / (σ 1 0).natAbs) * (σ 1 0).natAbs * δ) := by
  have hL : etaQuotientOrder N r (↑(σ 1 0).natAbs : ℤ) = etaQuotientOrder N r (σ 1 0) := by
    simpa only [Nat.gcd_eq_right hd] using etaQuotientOrder_gcd N r (σ 1 0)
  rw [orderAtCusp_etaQuotient_slash N r hk σ hn, cuspWidthGamma0_def, ← hL]
  exact natCast_div_gcd_mul_etaQuotientOrder N r hd

/-! ### The transformation under $`\Gamma_0(N)` -/

open Finset CongruenceSubgroup

/-- *The multiplier of an eta quotient* at
$`\gamma = \begin{pmatrix} a & b \\ c & d \end{pmatrix} \in \Gamma_0(N)`: the product
$`\prod_{\delta \mid N} \varepsilon(\gamma_{\delta})^{r(\delta)}` of eta multipliers at the
conjugates $`\gamma_{\delta} = \begin{pmatrix} a & \delta b \\ c / \delta & d \end{pmatrix}` of
{lean}`γ` by $`\operatorname{diag}(\delta, 1)` ({name}`conjScaleGamma0`). The eta quotient
transforms under {lean}`γ` by this root of unity ({forward}`etaQuotient_smul`,
{forward}`etaQuotient_slash`). -/
noncomputable def etaQuotientMultiplier (N : ℕ) (r : ℕ → ℤ) (γ : Gamma0 N) : ℂ :=
  ∏ δ ∈ N.divisors.attach,
    etaMultiplier (conjScaleGamma0 (Nat.dvd_of_mem_divisors δ.property) γ) ^ r δ

/-- The defining product of the eta-quotient multiplier. -/
theorem etaQuotientMultiplier_def (N : ℕ) (r : ℕ → ℤ) (γ : Gamma0 N) :
    etaQuotientMultiplier N r γ =
      ∏ δ ∈ N.divisors.attach,
        etaMultiplier (conjScaleGamma0 (Nat.dvd_of_mem_divisors δ.property) γ) ^ r δ := (rfl)

/-- If $`F \delta` equals the conjugate eta multiplier {name}`etaMultiplier` of
{name}`conjScaleGamma0` applied to the divisibility proof {name}`Nat.dvd_of_mem_divisors` hδ and
{lean}`γ` for every $`\delta \in \operatorname{divisors}(N)`, then
{lean}`etaQuotientMultiplier N r γ = ∏ δ ∈ N.divisors, F δ ^ r δ`. -/
theorem etaQuotientMultiplier_eq_prod {N : ℕ} (r : ℕ → ℤ) (γ : Gamma0 N) {F : ℕ → ℂ}
    (hF : ∀ δ (hδ : δ ∈ N.divisors),
      etaMultiplier (conjScaleGamma0 (Nat.dvd_of_mem_divisors hδ) γ) = F δ) :
    etaQuotientMultiplier N r γ = ∏ δ ∈ N.divisors, F δ ^ r δ := by
  rw [etaQuotientMultiplier_def, ← Finset.prod_attach N.divisors (fun δ ↦ F δ ^ r δ)]
  exact Finset.prod_congr rfl fun δ _ ↦ by rw [hF δ δ.property]

/-- *The transformation of an eta quotient under $`\Gamma_0(N)`*: for
$`\gamma = \begin{pmatrix} a & b \\ c & d \end{pmatrix} \in \Gamma_0(N)`,
$`f(\gamma \tau) = \left(\prod_{\delta \mid N} \varepsilon(\gamma_{\delta})^{r(\delta)}\right) \cdot \left(\sqrt{c \tau + d}\right)^{\sum_{\delta \mid N} r(\delta)} \cdot f(\tau)`
on the upper half-plane, with the principal square root. -/
theorem etaQuotient_smul (N : ℕ) (r : ℕ → ℤ) (γ : Gamma0 N) (τ : ℍ) :
    etaQuotient N r ((γ : SL(2, ℤ)) • τ : ℍ) =
      etaQuotientMultiplier N r γ *
        Complex.sqrt (((γ : SL(2, ℤ)) 1 0 : ℂ) * τ + (γ : SL(2, ℤ)) 1 1) ^
          (∑ δ ∈ N.divisors, r δ) * etaQuotient N r τ := by
  set s := Complex.sqrt (((γ : SL(2, ℤ)) 1 0 : ℂ) * τ + (γ : SL(2, ℤ)) 1 1)
  -- The factor at each divisor `δ`, by the transformation of `η(δ τ)`.
  have hfac (δ : N.divisors) : η (δ * ((γ : SL(2, ℤ)) • τ : ℍ)) ^ r δ =
      etaMultiplier (conjScaleGamma0 (Nat.dvd_of_mem_divisors δ.property) γ) ^ r δ *
        (s ^ r δ * η (δ * τ) ^ r δ) := by
    rw [conjScaleGamma0_apply, eta_natCast_mul_smul (Nat.pos_of_mem_divisors δ.property),
      mul_zpow, mul_zpow, mul_assoc]
  calc etaQuotient N r ((γ : SL(2, ℤ)) • τ : ℍ)
      = ∏ δ ∈ N.divisors.attach, η (δ * ((γ : SL(2, ℤ)) • τ : ℍ)) ^ r δ := by
        rw [etaQuotient_apply,
          ← prod_attach N.divisors (fun δ ↦ η (δ * ((γ : SL(2, ℤ)) • τ : ℍ)) ^ r δ)]
    _ = etaQuotientMultiplier N r γ *
          ((∏ δ ∈ N.divisors.attach, s ^ r δ) * ∏ δ ∈ N.divisors.attach, η (δ * τ) ^ r δ) := by
        rw [prod_congr rfl fun δ _ ↦ hfac δ, prod_mul_distrib, prod_mul_distrib,
          etaQuotientMultiplier_def]
    _ = etaQuotientMultiplier N r γ * s ^ (∑ δ ∈ N.divisors, r δ) * etaQuotient N r τ := by
        rw [prod_zpow_eq_zpow_sum_of_isUnit _ (sqrt_denom_ne_zero (γ : SL(2, ℤ)) τ).isUnit,
          sum_attach, prod_attach N.divisors (fun δ ↦ η (δ * τ) ^ r δ), etaQuotient_apply,
          mul_assoc]

/-- *The slash relation of an eta quotient*: if $`\sum_{\delta \mid N} r \delta = 2 k`, then
$`f \mid[k] \gamma = \left(\prod_{\delta \mid N} \varepsilon(\gamma_{\delta})^{r(\delta)}\right) \cdot f`
for every $`\gamma \in \Gamma_0(N)`. -/
theorem etaQuotient_slash (N : ℕ) (r : ℕ → ℤ) {k : ℤ} (hk : ∑ δ ∈ N.divisors, r δ = 2 * k)
    (γ : Gamma0 N) :
    (fun τ : ℍ ↦ etaQuotient N r τ) ∣[k] (γ : SL(2, ℤ)) =
      etaQuotientMultiplier N r γ • fun τ : ℍ ↦ etaQuotient N r τ := by
  refine (etaQuotient_slash_eq N r hk _).trans (funext fun τ ↦ ?_)
  rw [etaQuotient_smul, mul_right_comm, Pi.smul_apply, smul_eq_mul,
    mul_div_cancel_right₀ _ (zpow_ne_zero _ (sqrt_denom_ne_zero _ τ))]

/-- The eta-quotient multiplier is a 24th root of unity. -/
theorem etaQuotientMultiplier_pow_twentyFour (N : ℕ) (r : ℕ → ℤ) (γ : Gamma0 N) :
    etaQuotientMultiplier N r γ ^ 24 = 1 := by
  -- The 24th power commutes with integer powers.
  have h24 (z : ℂ) (m : ℤ) : (z ^ m) ^ 24 = (z ^ 24) ^ m :=
    map_zpow₀ (powMonoidWithZeroHom (M₀ := ℂ) (n := 24) (by decide)) z m
  simp [etaQuotientMultiplier_def, ← prod_pow, h24, etaMultiplier_pow_twentyFour]

/-- The eta-quotient multiplier never vanishes. -/
@[simp]
theorem etaQuotientMultiplier_ne_zero (N : ℕ) (r : ℕ → ℤ) (γ : Gamma0 N) :
    etaQuotientMultiplier N r γ ≠ 0 := by
  intro h
  have h24 := etaQuotientMultiplier_pow_twentyFour N r γ
  simp [h] at h24

/-- The eta-quotient multiplier has unit norm, since its 24th power is $`1`. -/
@[simp]
theorem norm_etaQuotientMultiplier (N : ℕ) (r : ℕ → ℤ) (γ : Gamma0 N) :
    ‖etaQuotientMultiplier N r γ‖ = 1 :=
  norm_eq_one_of_pow_eq_one (etaQuotientMultiplier_pow_twentyFour N r γ) (by decide)

/-- The eta-quotient multiplier is determined by the transformation law {name}`etaQuotient_smul` at
a single point. -/
theorem etaQuotientMultiplier_eq_of_etaQuotient_smul_eq {N : ℕ} {r : ℕ → ℤ} {γ : Gamma0 N}
    {ε : ℂ} {τ : ℍ}
    (h : etaQuotient N r ((γ : SL(2, ℤ)) • τ : ℍ) =
      ε * Complex.sqrt (((γ : SL(2, ℤ)) 1 0 : ℂ) * τ + (γ : SL(2, ℤ)) 1 1) ^
        (∑ δ ∈ N.divisors, r δ) * etaQuotient N r τ) :
    etaQuotientMultiplier N r γ = ε := by
  rw [etaQuotient_smul] at h
  exact mul_right_cancel₀ (zpow_ne_zero _ (sqrt_denom_ne_zero _ τ))
    (mul_right_cancel₀ (etaQuotient_ne_zero N r τ.im_pos) h)

/-- The eta-quotient multiplier is $`1` at the identity. -/
@[simp]
theorem etaQuotientMultiplier_one (N : ℕ) (r : ℕ → ℤ) : etaQuotientMultiplier N r 1 = 1 := by
  simp [etaQuotientMultiplier_def]

/-- The eta-quotient multiplier at $`-1 \in \Gamma_0(N)` is
$`(-i)^{\sum_{\delta \mid N} r(\delta)}`: each conjugate $`\gamma_{\delta}` is $`-1`, with
$`\varepsilon(-1) = -i`. -/
@[simp]
theorem etaQuotientMultiplier_negOne (N : ℕ) (r : ℕ → ℤ) :
    etaQuotientMultiplier N r (Gamma0.negOne N) = (-I) ^ ∑ δ ∈ N.divisors, r δ := by
  rw [etaQuotientMultiplier_def, ← sum_attach N.divisors r,
    ← prod_zpow_eq_zpow_sum_of_isUnit _ (by simp : IsUnit (-I))]
  simp

/-- The eta-quotient multiplier at a translation $`T^n \in \Gamma_0(N)` is
$`e^{\pi i n (\sum_{\delta \mid N} \delta r(\delta)) / 12}`, the factor of the translation law
{name}`etaQuotient_add_intCast`. -/
@[simp]
theorem etaQuotientMultiplier_T_zpow (N : ℕ) (r : ℕ → ℤ) (n : ℤ)
    (h : ModularGroup.T ^ n ∈ Gamma0 N) :
    etaQuotientMultiplier N r ⟨ModularGroup.T ^ n, h⟩ =
      cexp (π * I * n * (∑ δ ∈ N.divisors, (δ * r δ : ℤ)) / 12) := by
  refine etaQuotientMultiplier_eq_of_etaQuotient_smul_eq (τ := UpperHalfPlane.I) ?_
  rw [Subgroup.coe_mk, ModularGroup.coe_T_zpow_smul_eq, etaQuotient_add_intCast]
  simp [ModularGroup.coe_T_zpow]

/-- *The eta-quotient multiplier is a character of $`\Gamma_0(N)`* when
$`\sum_{\delta \mid N} r \delta` is even: then the eta quotient has integral weight
$`k = \frac{1}{2} \sum_{\delta} r(\delta)`, and the slash relation {name}`etaQuotient_slash` is
compatible with the slash action. -/
theorem etaQuotientMultiplier_mul (N : ℕ) (r : ℕ → ℤ) (hr : Even (∑ δ ∈ N.divisors, r δ))
    (γ γ' : Gamma0 N) :
    etaQuotientMultiplier N r (γ * γ') =
      etaQuotientMultiplier N r γ * etaQuotientMultiplier N r γ' := by
  obtain ⟨k, hk⟩ := hr
  have hk' : ∑ δ ∈ N.divisors, r δ = 2 * k := by rw [hk, two_mul]
  set f : ℍ → ℂ := fun τ ↦ etaQuotient N r τ
  have h : etaQuotientMultiplier N r (γ * γ') • f =
      (etaQuotientMultiplier N r γ * etaQuotientMultiplier N r γ') • f := calc
    _ = (f ∣[k] (γ : SL(2, ℤ))) ∣[k] (γ' : SL(2, ℤ)) := by
      rw [← etaQuotient_slash N r hk', Subgroup.coe_mul, SlashAction.slash_mul]
    _ = etaQuotientMultiplier N r γ • (f ∣[k] (γ' : SL(2, ℤ))) := by
      rw [etaQuotient_slash N r hk', ModularForm.SL_smul_slash]
    _ = _ := by rw [etaQuotient_slash N r hk', smul_smul]
  have hI := congrFun h UpperHalfPlane.I
  simp only [Pi.smul_apply, smul_eq_mul, f] at hI
  exact mul_right_cancel₀ (etaQuotient_ne_zero N r (by simp)) hI

/-- *The multiplier of an eta quotient at the generator of a cusp stabilizer.* When
$`\sum_{\delta} r \delta` is even, the multiplier at the generator $`\sigma T^w \sigma^{-1}` of the
stabilizer of the cusp $`\sigma \infty` in $`\Gamma_0(N)` ({name}`cuspGeneratorGamma0`) is
$`e(w L)`, where $`w` is the width of the cusp, {forward_lean}`L = etaQuotientOrder N r c` and
$`e(x) = \exp(2 \pi i x)`. -/
theorem etaQuotientMultiplier_cuspGeneratorGamma0 (N : ℕ) (r : ℕ → ℤ)
    (hr : Even (∑ δ ∈ N.divisors, r δ)) (σ : SL(2, ℤ)) :
    etaQuotientMultiplier N r (cuspGeneratorGamma0 N σ) =
      cexp (2 * π * I * (cuspWidthGamma0 N σ * etaQuotientOrder N r (σ 1 0))) := by
  obtain ⟨k, hk⟩ := hr
  have hk' : ∑ δ ∈ N.divisors, r δ = 2 * k := by rw [hk, two_mul]
  set f : ℍ → ℂ := fun τ ↦ etaQuotient N r τ
  -- Slashing by `σ T^w = γ σ`, for the generator `γ = σ T^w σ⁻¹`, in both orders.
  have h : etaQuotientMultiplier N r (cuspGeneratorGamma0 N σ) • (f ∣[k] σ) =
      (f ∣[k] σ) ∣[k] (ModularGroup.T ^ (cuspWidthGamma0 N σ : ℤ)) := calc
    _ = (f ∣[k] (cuspGeneratorGamma0 N σ : SL(2, ℤ))) ∣[k] σ := by
      rw [etaQuotient_slash N r hk', ModularForm.SL_smul_slash]
    _ = _ := by
      rw [← SlashAction.slash_mul, ← SlashAction.slash_mul, coe_cuspGeneratorGamma0,
        inv_mul_cancel_right]
  have hI := congrFun h UpperHalfPlane.I
  rw [Pi.smul_apply, smul_eq_mul, slash_T_zpow_apply, Int.cast_natCast,
    etaQuotient_slash_apply_cuspWidthGamma0_vadd N r hk'] at hI
  refine mul_right_cancel₀ ?_ hI
  rw [etaQuotient_slash_eq N r hk' σ]
  exact div_ne_zero (etaQuotient_ne_zero N r (σ • UpperHalfPlane.I).im_pos)
    (zpow_ne_zero _ (sqrt_denom_ne_zero σ _))

/-- When $`\sum_{\delta} r \delta` is even, the multiplier of an eta quotient at the generator of
the stabilizer of the cusp $`\sigma \infty` in $`\Gamma_0(N)` is $`1`, so that
$`\operatorname{etaQuotient}(N, r) \mid[k] \sigma` has the period $`w` of the cusp, exactly when the
order $`w L` of the eta quotient in the local parameter $`e(\tau / w)` is an integer, where
{forward_lean}`L = etaQuotientOrder N r c`. -/
theorem etaQuotientMultiplier_cuspGeneratorGamma0_eq_one_iff (N : ℕ) (r : ℕ → ℤ)
    (hr : Even (∑ δ ∈ N.divisors, r δ)) (σ : SL(2, ℤ)) :
    etaQuotientMultiplier N r (cuspGeneratorGamma0 N σ) = 1 ↔
      ∃ n : ℤ, (cuspWidthGamma0 N σ : ℚ) * etaQuotientOrder N r (σ 1 0) = n := by
  rw [etaQuotientMultiplier_cuspGeneratorGamma0 N r hr σ, exp_eq_one_iff]
  refine exists_congr fun n ↦ ?_
  rw [mul_comm (n : ℂ), mul_right_inj' two_pi_I_ne_zero]
  exact_mod_cast Iff.rfl

end TauCeti.ModularForm
