/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.QExpansion.Laurent
public import TauCeti.NumberTheory.ModularForms.SiegelFunction.ModularUnit
import Mathlib.NumberTheory.ZetaValues
import TauCeti.Data.Int.MulPred
import TauCeti.Data.Nat.GCD
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.FunctionField.QExpansion
import TauCeti.NumberTheory.ModularForms.QExpansion.Product
import TauCeti.NumberTheory.ModularForms.SiegelFunction.Order
import scripts.DocRoles

set_option doc.verso true

/-!
# Siegel functions as modular functions with cyclotomic Fourier coefficients

For $`a \in \mathbb{Z}^2` and $`N \ge 1`, the power $`g_{a/N}^{12N / \gcd(6, N)}` of the Siegel
function is a modular function of level $`N` whose Fourier expansion at $`\infty`, in
$`x = \exp(2\pi i \tau / N)`, has its coefficients in the cyclotomic field $`\mathbb{Q}(\zeta_N)`
(Shin, Remark 2.2). For example $`g_{(0, 1/2)}^{12}` and the other twelfth powers of the level-two
Siegel functions lie in the field $`F_2` of modular functions of level $`2` with rational
coefficients ({name}`TauCeti.modularFunctionField`), and the twelfth powers of the level-three ones
lie in $`F_3`.

More generally, every Siegel modular unit $`\prod g_{a_i/N}^{m_i}` satisfying the Kubert–Lang
conditions of level $`N` ({name}`TauCeti.ModularForm.IsSiegelUnitData`) has its Fourier coefficients
in $`\mathbb{Q}(\zeta_{2N})`. Writing $`a_{i1} = \alpha_i + N s_i` with $`0 \le \alpha_i < N`, the
unit is the constant $`\exp(\pi i K / N^2)`, with
$`K = \sum m_i (N^2 (s_i + 1) + a_{i2} (a_{i1} - N - 2N s_i))`, times an integral power of $`x`, its
order at $`\infty` ({name}`TauCeti.ModularForm.order_siegelMeromorphicFunction_ofCusp`), times
products with coefficients in $`\mathbb{Z}[\zeta_N]`. Since
$`K \equiv \sum m_i a_{i1} a_{i2} \equiv 0 \bmod N`, the constant is a $`2N`-th root of unity. For
odd $`N` it therefore lies in $`\mathbb{Q}(\zeta_N)`, and so does the unit (Shin, Proposition 2.1).
For even $`N`, when $`2N` divides $`\sum m_i a_{i1} a_{i2}`, the constant is an $`N`-th root of
unity and the unit lies in $`F_N`. This includes the units all of whose exponents are divisible by
$`12N / \gcd(6, N)`. The extra condition cannot be dropped: $`g_0^2 g_1^2 g_2^2`, with
$`g_0 = g_{(0, 1/2)}`, $`g_1 = g_{(1/2, 0)}` and $`g_2 = g_{(1/2, 1/2)}`, satisfies the Kubert–Lang
conditions of level $`2` but is the constant $`(2 \zeta_8)^2 = 4i`, which is not in $`F_2`. Shin's
Proposition 2.1 concerns the normalized product $`\zeta \prod g_r^{m(r)}`, where
$`\zeta = \prod \exp(\pi i r_2 (1 - r_1) m(r))`; the sufficient conditions here concern the raw
product.

The diagonal cyclotomic action $`\zeta_N \mapsto \zeta_N^d` sends the Laurent expansion of
$`g_{(a_1,a_2)/N}^{12N/\gcd(6,N)}` to that of $`g_{(a_1,d a_2)/N}^{12N/\gcd(6,N)}`. This is a
coefficient action, not pointwise application of a possibly discontinuous automorphism of
$`\mathbb{C}` to values of the analytic function. Each coefficient of the two infinite products is
determined by a finite partial product, so coefficient conjugation follows without assuming
continuity.

Write $`x = \exp(2\pi i \tau / N)` and $`\zeta = \exp(2\pi i / N)`. Translating $`a` by
$`N \mathbb{Z}^2` does not change $`g_{a/N}^{12N / \gcd(6, N)}`
({name}`TauCeti.ModularForm.siegelFunction_add_intCast_pow_twelve_mul`), so we may take
$`0 \le a_1 < N`. Then $`q = x^N` and $`\exp(2\pi i (a_1\tau + a_2) / N) = \zeta^{a_2} x^{a_1}`, and
the product defining the Siegel function becomes

  $`g_{a/N} = -\exp(\pi i B_2(a_1/N) \tau) \exp(\pi i a_2 (a_1 - N) / N^2)`
  $`\cdot \prod_{n \ge 0} (1 - \zeta^{a_2} x^{N n + a_1}) \prod_{n \ge 0} (1 - \zeta^{-a_2} x^{N (n + 1) - a_1})`.

With $`g = \gcd(6, N)`, the power $`12N / g` turns the leading exponential into the integral power
$`x^{(6/g) a_1^2 - (6N/g) a_1 + N^2/g}` and the constant into the root of unity
$`\zeta^{(6/g) a_2 (a_1 - N)}`, while the two products have Taylor coefficients in
$`\mathbb{Z}[\zeta_N]`
({name}`TauCeti.UpperHalfPlane.qExpansion_tprod_one_sub_mul_qParam_pow_coeff_mem`).

## Main results

* {forward}`TauCeti.ModularForm.map_laurentQExpansion_siegelFunction_pow`: the diagonal cyclotomic
  action on the Fourier coefficients, with arbitrary integral numerators and the exact exponent
  $`12N/\gcd(6,N)`.
* {forward}`TauCeti.ModularForm.meromorphicAt_cuspFunction_siegelFunction_pow` and
  {forward}`TauCeti.ModularForm.laurentQExpansion_siegelFunction_pow_coeff_mem`: for every
  $`a \in \mathbb{Z}^2`, the function $`g_{a/N}^{12N / \gcd(6, N)}` is meromorphic at $`\infty`, and
  its Laurent expansion in $`x = \exp(2\pi i \tau / N)` has its coefficients in every subring of
  $`\mathbb{C}` containing the $`N`-th roots of unity, such as $`\mathbb{Q}(\zeta_N)` or the ring of
  algebraic integers.
* {forward}`TauCeti.ModularForm.siegelMeromorphicFunction_mem_coeffSubfield_of_pow_two_mul`: under
  the Kubert–Lang conditions, the Siegel modular unit $`\prod g_{a_i/N}^{m_i}` has its coefficients
  in every subfield of $`\mathbb{C}` containing the $`2N`-th roots of unity.
* {forward}`TauCeti.ModularForm.siegelMeromorphicFunction_mem_modularFunctionField_of_odd`,
  {forward}`TauCeti.ModularForm.siegelMeromorphicFunction_mem_modularFunctionField_of_two_mul_dvd`:
  the unit lies in $`F_N` when $`N` is odd, and when $`2N` divides $`\sum m_i a_{i1} a_{i2}`; the
  corresponding statements for every subfield containing the $`N`-th roots of unity are
  {forward}`TauCeti.ModularForm.siegelMeromorphicFunction_mem_coeffSubfield_of_odd` and
  {forward}`TauCeti.ModularForm.siegelMeromorphicFunction_mem_coeffSubfield_of_two_mul_dvd`.
* {forward}`TauCeti.ModularForm.siegelMeromorphicFunction_mem_coeffSubfield` and
  {forward}`TauCeti.ModularForm.siegelMeromorphicFunction_mem_modularFunctionField`: in particular
  the unit lies in $`F_N` when $`12N / \gcd(6, N)` divides every exponent $`m_i`.
* {forward}`TauCeti.ModularForm.siegelMeromorphicFunction_levelTwo_sq_notMem_modularFunctionField`:
  the unit $`g_0^2 g_1^2 g_2^2 = 4i` of level $`2` is not in $`F_2`, although it satisfies the
  Kubert–Lang conditions ({forward}`TauCeti.ModularForm.isSiegelUnitData_levelTwo_sq`).

## References

* D. H. Shin, _Generation of class fields by Siegel–Ramachandra invariants_, Proposition 2.1 and
  Remark 2.2.
* D. S. Kubert, S. Lang, _Modular Units_, Chapter 2, §1, and Chapter 3, §5.
-/

public noncomputable section

open Complex UpperHalfPlane Subgroup.CompactifiedQuotient
open scoped Real

namespace TauCeti.ModularForm

local notation "𝕢" => Function.Periodic.qParam

variable {N : ℕ}

/-! ### The product expansion in $`x = \exp(2\pi i \tau / N)` -/

/-- In terms of $`x`, $`q^n w = \zeta^{\beta} x^{N n + \alpha}` for $`q = \exp(2\pi i \tau)` and
$`w = \exp(2\pi i (\alpha\tau + \beta) / N)`. -/
private theorem exp_pow_mul_exp_eq [NeZero N] (α : ℕ) (β : ℤ) (n : ℕ) (τ : ℂ) :
    cexp (2 * π * I * τ) ^ n * cexp (2 * π * I * (((α / N : ℝ) : ℂ) * τ + ((β / N : ℝ) : ℂ))) =
      cexp (2 * π * I / N) ^ β * 𝕢 N τ ^ (N * n + α) := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [← zpow_natCast (𝕢 N τ), TauCeti.Periodic.qParam_zpow, ← Complex.exp_intCast_mul,
    ← Complex.exp_natCast_mul, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  field_simp
  ring

/-- In terms of $`x`, $`q^{n+1} w^{-1} = \zeta^{-\beta} x^{N (n + 1) - \alpha}` for
$`q = \exp(2\pi i \tau)`, $`w = \exp(2\pi i (\alpha\tau + \beta) / N)` and $`\alpha < N`. -/
private theorem exp_pow_mul_exp_neg_eq [NeZero N] {α : ℕ} (hα : α < N) (β : ℤ) (n : ℕ)
    (τ : ℂ) :
    cexp (2 * π * I * τ) ^ (n + 1) *
        cexp (-(2 * π * I * (((α / N : ℝ) : ℂ) * τ + ((β / N : ℝ) : ℂ)))) =
      cexp (2 * π * I / N) ^ (-β) * 𝕢 N τ ^ (N * (n + 1) - α) := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hαn : α ≤ N * (n + 1) := hα.le.trans (Nat.le_mul_of_pos_right N n.succ_pos)
  rw [← zpow_natCast (𝕢 N τ), TauCeti.Periodic.qParam_zpow, ← Complex.exp_intCast_mul,
    ← Complex.exp_natCast_mul, ← Complex.exp_add, ← Complex.exp_add, Nat.cast_sub hαn]
  congr 1
  push_cast
  field_simp
  ring

/-- *The product expansion of $`g_{(\alpha/N, \beta/N)}` in $`x = \exp(2\pi i \tau / N)`*, for
$`0 \le \alpha < N`: the factor $`1 - w` joins the first product as its term $`n = 0`. -/
private theorem siegelFunction_div_eq_mul_tprod_mul_tprod [NeZero N] {α : ℕ} (hα : α < N)
    (β : ℤ) (τ : ℍ) :
    siegelFunction ![(α / N : ℝ), (β / N : ℝ)] τ =
      -cexp (π * I * bernoulliFun 2 (α / N) * τ) *
        cexp (π * I * (β / N : ℝ) * ((α / N : ℝ) - 1)) *
        ((∏' n : ℕ, (1 - cexp (2 * π * I / N) ^ β * 𝕢 N τ ^ (N * n + α))) *
          ∏' n : ℕ, (1 - cexp (2 * π * I / N) ^ (-β) * 𝕢 N τ ^ (N * (n + 1) - α))) := by
  have hmul := multipliable_one_sub_pow_mul (norm_exp_two_pi_I_lt_one τ)
    (cexp (2 * π * I * (((α / N : ℝ) : ℂ) * τ + ((β / N : ℝ) : ℂ))))
  simp_rw [exp_pow_mul_exp_eq α β] at hmul
  rw [siegelFunction_eq_mul_tprod_mul_tprod _ τ.im_pos,
    tprod_eq_zero_mul' (f := fun n ↦ 1 - cexp (2 * π * I / N) ^ β * 𝕢 N τ ^ (N * n + α)) hmul]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  simp_rw [exp_pow_mul_exp_eq α β, exp_pow_mul_exp_neg_eq hα β,
    ← exp_pow_mul_exp_eq α β 0 τ, pow_zero, one_mul]
  ring

/-- The leading factor of $`g_{(\alpha/N, \beta/N)}`, raised to the power $`12k` with $`6k = tN`, is
the root of unity $`\zeta^{t \beta (\alpha - N)}` times the integral power
$`x^{t \alpha^2 - 6k\alpha + kN}`. -/
private theorem leadingFactor_pow_eq [NeZero N] (α : ℕ) (β : ℤ) {k t : ℕ}
    (hkt : 6 * k = t * N) (τ : ℂ) :
    (-cexp (π * I * bernoulliFun 2 (α / N) * τ) *
        cexp (π * I * (β / N : ℝ) * ((α / N : ℝ) - 1))) ^ (12 * k) =
      cexp (2 * π * I / N) ^ (t * β * (α - N)) *
        𝕢 N τ ^ (t * α ^ 2 - 6 * k * α + k * N : ℤ) := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hkt' : (6 * k : ℂ) = t * N := by exact_mod_cast hkt
  rw [neg_mul, Even.neg_pow ⟨6 * k, by ring⟩, Function.Periodic.qParam, ← Complex.exp_intCast_mul,
    ← Complex.exp_intCast_mul, ← Complex.exp_add, ← Complex.exp_add,
    ← Complex.exp_natCast_mul, bernoulliFun_two]
  congr 1
  push_cast
  field_simp
  linear_combination 12 * (τ * α ^ 2 + β * (α - N)) * hkt'

/-- *$`g_{(\alpha/N, \beta/N)}^{12k}` as a product in $`x = \exp(2\pi i \tau / N)`*, for
$`0 \le \alpha < N` and $`6k = tN`. -/
private theorem siegelFunction_div_pow_eq [NeZero N] {α : ℕ} (hα : α < N) (β : ℤ) {k t : ℕ}
    (hkt : 6 * k = t * N) (τ : ℍ) :
    siegelFunction ![(α / N : ℝ), (β / N : ℝ)] τ ^ (12 * k) =
      cexp (2 * π * I / N) ^ (t * β * (α - N)) *
        (𝕢 N τ ^ (t * α ^ 2 - 6 * k * α + k * N : ℤ) *
          ((∏' n : ℕ, (1 - cexp (2 * π * I / N) ^ β * 𝕢 N τ ^ (N * n + α))) *
            ∏' n : ℕ, (1 - cexp (2 * π * I / N) ^ (-β) * 𝕢 N τ ^ (N * (n + 1) - α))) ^
              (12 * k)) := by
  rw [siegelFunction_div_eq_mul_tprod_mul_tprod hα, mul_pow, leadingFactor_pow_eq α β hkt,
    mul_assoc]

/-! ### The Laurent expansion at $`\infty` -/

/-- Every integral power of $`\zeta_N = \exp(2\pi i / N)` is an {lean}`N`-th root of unity, so it
lies in every subring {lean}`S` of $`\mathbb{C}` containing the {lean}`N`-th roots of unity. -/
private theorem exp_zpow_mem [NeZero N] {S : Subring ℂ} (hS : ∀ ζ : ℂ, ζ ^ N = 1 → ζ ∈ S)
    (m : ℤ) : cexp (2 * π * I / N) ^ m ∈ S :=
  hS _ (by rw [← zpow_natCast, ← zpow_mul, mul_comm m, zpow_mul, zpow_natCast,
    (Complex.isPrimitiveRoot_exp N (NeZero.ne N)).pow_eq_one, one_zpow])

/-- A product $`\prod (1 - \zeta_N^m x^{e(n)})` with $`n \le e n` has an analytic cusp function, and
its expansion in $`x = \exp(2\pi i \tau / N)` has its coefficients in any subring {lean}`S`
containing the {lean}`N`-th roots of unity. -/
private theorem analyticAt_cuspFunction_tprod_and_mem [NeZero N] {S : Subring ℂ}
    (hS : ∀ ζ : ℂ, ζ ^ N = 1 → ζ ∈ S) (m : ℤ) {e : ℕ → ℕ} (he : ∀ n, n ≤ e n) :
    AnalyticAt ℂ (cuspFunction N fun τ : ℍ ↦
        ∏' n : ℕ, (1 - cexp (2 * π * I / N) ^ m * 𝕢 N τ ^ e n)) 0 ∧
      (qExpansion N (fun τ : ℍ ↦ ∏' n : ℕ, (1 - cexp (2 * π * I / N) ^ m * 𝕢 N τ ^ e n)) :
          LaurentSeries ℂ) ∈ TauCeti.LaurentSeries.coeffSubring S := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hc (_ : ℕ) : ‖cexp (2 * π * I / N) ^ m‖ ≤ 1 := by
    simp [norm_zpow, Complex.norm_exp]
  exact ⟨UpperHalfPlane.analyticAt_cuspFunction_tprod_one_sub_mul_qParam_pow hN hc he,
    TauCeti.LaurentSeries.coe_mem_coeffSubring.mpr <|
      UpperHalfPlane.qExpansion_tprod_one_sub_mul_qParam_pow_coeff_mem (K := S) hN
        (fun _ ↦ exp_zpow_mem hS m) hc he⟩

/-- The Laurent expansion of a reduced Siegel parameter is the product of its leading
monomial and the two analytic product expansions. -/
private theorem laurentQExpansion_siegelFunction_div_pow_eq [NeZero N]
    {α : ℕ} (hα : α < N) (β : ℤ) {k t : ℕ} (hkt : 6 * k = t * N) :
    MeromorphicAt (cuspFunction N fun τ : ℍ ↦
        siegelFunction ![(α / N : ℝ), (β / N : ℝ)] τ ^ (12 * k)) 0 ∧
      UpperHalfPlane.laurentQExpansion N
        (fun τ : ℍ ↦ siegelFunction ![(α / N : ℝ), (β / N : ℝ)] τ ^ (12 * k)) =
      HahnSeries.C (cexp (2 * π * I / N) ^ (t * β * (α - N))) *
        (((PowerSeries.X : PowerSeries ℂ) : LaurentSeries ℂ) ^ (t * α ^ 2 - 6 * k * α + k * N : ℤ) *
          ((qExpansion N (fun τ : ℍ ↦
            ∏' n : ℕ, (1 - cexp (2 * π * I / N) ^ β * 𝕢 N τ ^ (N * n + α))) : LaurentSeries ℂ) *
            (qExpansion N (fun τ : ℍ ↦ ∏' n : ℕ,
              (1 - cexp (2 * π * I / N) ^ (-β) * 𝕢 N τ ^ (N * (n + 1) - α))) :
                LaurentSeries ℂ)) ^
                (12 * k)) := by
  set ζ := cexp (2 * π * I / N)
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  -- Each infinite product has an analytic cusp function.
  have hP₁ := UpperHalfPlane.analyticAt_cuspFunction_tprod_one_sub_mul_qParam_pow
    (c := fun _ ↦ ζ ^ β) (B := 1) hN (fun _ ↦ by simp [ζ, norm_zpow, Complex.norm_exp])
    (e := fun n ↦ N * n + α) (fun n ↦ by nlinarith [NeZero.pos N])
  have hP₂ := UpperHalfPlane.analyticAt_cuspFunction_tprod_one_sub_mul_qParam_pow
    (c := fun _ ↦ ζ ^ (-β)) (B := 1) hN (fun _ ↦ by simp [ζ, norm_zpow, Complex.norm_exp])
    (e := fun n ↦ N * (n + 1) - α) (fun n ↦ Nat.le_sub_of_add_le (by nlinarith))
  set P₁ : ℍ → ℂ := fun τ ↦ ∏' n : ℕ, (1 - ζ ^ β * 𝕢 N τ ^ (N * n + α))
  set P₂ : ℍ → ℂ := fun τ ↦ ∏' n : ℕ, (1 - ζ ^ (-β) * 𝕢 N τ ^ (N * (n + 1) - α))
  have hφ := UpperHalfPlane.analyticAt_cuspFunction_qParam (N : ℝ)
  -- `g^{12k}` is a constant times a power of `x` times a power of `P₁ P₂`
  have hfun : (fun τ : ℍ ↦ siegelFunction ![(α / N : ℝ), (β / N : ℝ)] τ ^ (12 * k)) =
      (fun _ ↦ ζ ^ (t * β * (α - N))) *
        ((fun τ : ℍ ↦ 𝕢 N τ) ^ (t * α ^ 2 - 6 * k * α + k * N : ℤ) * (P₁ * P₂) ^ (12 * k)) := by
    funext τ
    simp only [Pi.mul_apply, Pi.pow_apply]
    exact siegelFunction_div_pow_eq hα β hkt τ
  have hP := UpperHalfPlane.meromorphicAt_cuspFunction_mul hP₁.meromorphicAt hP₂.meromorphicAt
  have hφκ := UpperHalfPlane.meromorphicAt_cuspFunction_zpow hφ.meromorphicAt
    (t * α ^ 2 - 6 * k * α + k * N : ℤ)
  have hPk := UpperHalfPlane.meromorphicAt_cuspFunction_pow hP (12 * k)
  have hmer := UpperHalfPlane.meromorphicAt_cuspFunction_mul hφκ hPk
  have hC := UpperHalfPlane.meromorphicAt_cuspFunction_const (h := N) (ζ ^ (t * β * (α - N)))
  rw [hfun]
  refine ⟨UpperHalfPlane.meromorphicAt_cuspFunction_mul hC hmer, ?_⟩
  rw [UpperHalfPlane.laurentQExpansion_mul hC hmer, UpperHalfPlane.laurentQExpansion_mul hφκ hPk,
    UpperHalfPlane.laurentQExpansion_zpow hφ.meromorphicAt,
    UpperHalfPlane.laurentQExpansion_pow hP,
    UpperHalfPlane.laurentQExpansion_mul hP₁.meromorphicAt hP₂.meromorphicAt,
    UpperHalfPlane.laurentQExpansion_const,
    UpperHalfPlane.laurentQExpansion_of_analyticAt hφ, UpperHalfPlane.qExpansion_qParam hN,
    UpperHalfPlane.laurentQExpansion_of_analyticAt hP₁,
    UpperHalfPlane.laurentQExpansion_of_analyticAt hP₂]

/-- Coefficient conjugation of the Laurent expansion with the first numerator reduced. -/
private theorem map_laurentQExpansion_siegelFunction_div_pow [NeZero N] {σ : ℂ →+* ℂ}
    {d : ℤ} (hσ : σ (cexp (2 * π * I / N)) = cexp (2 * π * I / N) ^ d)
    {α : ℕ} (hα : α < N) (β : ℤ) {k t : ℕ} (hkt : 6 * k = t * N) :
    HahnSeries.mapRingHom σ (UpperHalfPlane.laurentQExpansion N
        (fun τ : ℍ ↦ siegelFunction ![(α / N : ℝ), (β / N : ℝ)] τ ^ (12 * k))) =
      UpperHalfPlane.laurentQExpansion N
        (fun τ : ℍ ↦ siegelFunction ![(α / N : ℝ), (((d * β : ℤ) : ℝ) / N)] τ ^ (12 * k)) := by
  have hζ (j : ℤ) : ‖cexp (2 * π * I / N) ^ j‖ ≤ 1 := by
    simp [norm_zpow, Complex.norm_exp]
  have hmap (j : ℤ) : σ (cexp (2 * π * I / N) ^ j) =
      cexp (2 * π * I / N) ^ (d * j) := by rw [map_zpow₀, hσ, ← zpow_mul]
  have hprod (m : ℤ) {e : ℕ → ℕ} (he : ∀ n, n ≤ e n) :
    HahnSeries.mapRingHom σ
      (qExpansion N (fun τ : ℍ ↦ ∏' n : ℕ,
        (1 - cexp (2 * π * I / N) ^ m * 𝕢 N τ ^ e n)) : LaurentSeries ℂ) =
      (qExpansion N (fun τ : ℍ ↦ ∏' n : ℕ,
        (1 - cexp (2 * π * I / N) ^ (d * m) * 𝕢 N τ ^ e n)) : LaurentSeries ℂ) := by
    have h := UpperHalfPlane.map_qExpansion_tprod_one_sub_mul_qParam_pow
      (σ := σ) (Nat.cast_pos.mpr (NeZero.pos N)) (fun _ ↦ hζ m)
      (fun _ ↦ by simpa only [hmap] using hζ (d * m)) he
    simp only [hmap] at h
    simpa only [HahnSeries.mapRingHom_apply, HahnSeries.map_ofPowerSeries] using
      congrArg (fun P : PowerSeries ℂ ↦ (P : LaurentSeries ℂ)) h
  have he₁ (n : ℕ) : n ≤ N * n + α := by nlinarith [NeZero.pos N]
  have he₂ (n : ℕ) : n ≤ N * (n + 1) - α := Nat.le_sub_of_add_le (by nlinarith)
  have hX : HahnSeries.mapRingHom σ ((PowerSeries.X : PowerSeries ℂ) : LaurentSeries ℂ) =
      ((PowerSeries.X : PowerSeries ℂ) : LaurentSeries ℂ) := by
    rw [PowerSeries.coe_X, HahnSeries.mapRingHom_single, map_one]
  have hC (z : ℂ) : HahnSeries.mapRingHom σ (HahnSeries.C z : LaurentSeries ℂ) =
      HahnSeries.C (σ z) := by rw [HahnSeries.mapRingHom_apply, HahnSeries.map_C]
  rw [(laurentQExpansion_siegelFunction_div_pow_eq hα β hkt).2,
    (laurentQExpansion_siegelFunction_div_pow_eq hα (d * β) hkt).2]
  simp only [map_mul, map_pow, map_zpow₀, hC, hX,
    hprod β he₁, hprod (-β) he₂, hσ]
  simp only [mul_neg, ← zpow_mul, mul_left_comm, mul_assoc]

/-- For $`0 \le \alpha < N` and $`6k = tN`, the function $`g_{(\alpha/N, \beta/N)}^{12k}` is
meromorphic at $`\infty` and its Laurent expansion in $`x = \exp(2\pi i \tau / N)` has its
coefficients in any subring {lean}`S` containing the {lean}`N`-th roots of unity. -/
private theorem laurentQExpansion_siegelFunction_div_pow_mem [NeZero N] {S : Subring ℂ}
    (hS : ∀ ζ : ℂ, ζ ^ N = 1 → ζ ∈ S) {α : ℕ} (hα : α < N) (β : ℤ) {k t : ℕ}
    (hkt : 6 * k = t * N) :
    MeromorphicAt (cuspFunction N fun τ : ℍ ↦
        siegelFunction ![(α / N : ℝ), (β / N : ℝ)] τ ^ (12 * k)) 0 ∧
      UpperHalfPlane.laurentQExpansion N
          (fun τ : ℍ ↦ siegelFunction ![(α / N : ℝ), (β / N : ℝ)] τ ^ (12 * k)) ∈
        TauCeti.LaurentSeries.coeffSubring S := by
  obtain ⟨hmer, hL⟩ := laurentQExpansion_siegelFunction_div_pow_eq hα β hkt
  refine ⟨hmer, ?_⟩
  rw [hL]
  have hP₁ := (analyticAt_cuspFunction_tprod_and_mem (N := N) hS β
    (e := fun n ↦ N * n + α) (fun n ↦ by nlinarith [NeZero.pos N])).2
  have hP₂ := (analyticAt_cuspFunction_tprod_and_mem (N := N) hS (-β)
    (e := fun n ↦ N * (n + 1) - α) (fun n ↦ Nat.le_sub_of_add_le (by nlinarith))).2
  have hXS : ((PowerSeries.X : PowerSeries ℂ) : LaurentSeries ℂ) ^
      (t * α ^ 2 - 6 * k * α + k * N : ℤ) ∈ TauCeti.LaurentSeries.coeffSubring S := by
    rw [PowerSeries.coe_X, ← RatFunc.single_zpow,
      TauCeti.LaurentSeries.single_mem_coeffSubring]
    exact S.one_mem
  exact mul_mem (TauCeti.LaurentSeries.C_mem_coeffSubring.mpr (exp_zpow_mem hS _))
    (mul_mem hXS (pow_mem (mul_mem hP₁ hP₂) _))

/-- Reduce the first numerator to display the two analytic products at infinity. -/
private theorem siegelFunction_div_pow_eq_reduced [NeZero N] (a : Fin 2 → ℤ) :
    (fun τ : ℍ ↦ siegelFunction (fun j ↦ (a j : ℝ) / N) τ ^ (12 * N / Nat.gcd 6 N)) =
      (fun τ : ℍ ↦ siegelFunction
        ![(((a 0 % N).toNat : ℕ) / N : ℝ), (a 1 / N : ℝ)] τ ^ (12 * N / Nat.gcd 6 N)) := by
  have hb (i : Fin 2) : (a i : ZMod N) = ![((a 0 % N).toNat : ℤ), a 1] i := by
    fin_cases i
    · simp [Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.natCast_ne_zero.mpr (NeZero.ne N)))]
    · simp
  have hfun : (fun j ↦ ((![((a 0 % N).toNat : ℤ), a 1] j : ℤ) : ℝ) / N) =
      ![(((a 0 % N).toNat : ℕ) / N : ℝ), (a 1 / N : ℝ)] := by
    funext j
    fin_cases j
    · simp only [Fin.zero_eta, Matrix.cons_val_zero, Int.cast_natCast]
    · simp
  funext τ
  rw [siegelFunction_div_pow_eq_of_intCast_eq hb, hfun]

/-- For every $`a \in \mathbb{Z}^2`, $`g_{a/N}^{12N / \gcd(6, N)}` is meromorphic at $`\infty` and
its Laurent expansion in $`x = \exp(2\pi i \tau / N)` has its coefficients in any subring {lean}`S`
containing the {lean}`N`-th roots of unity. -/
private theorem laurentQExpansion_siegelFunction_pow_mem [NeZero N] {S : Subring ℂ}
    (hS : ∀ ζ : ℂ, ζ ^ N = 1 → ζ ∈ S) (a : Fin 2 → ℤ) :
    MeromorphicAt (cuspFunction N fun τ : ℍ ↦
        siegelFunction (fun j ↦ (a j : ℝ) / N) τ ^ (12 * N / Nat.gcd 6 N)) 0 ∧
      UpperHalfPlane.laurentQExpansion N
          (fun τ : ℍ ↦ siegelFunction (fun j ↦ (a j : ℝ) / N) τ ^ (12 * N / Nat.gcd 6 N)) ∈
        TauCeti.LaurentSeries.coeffSubring S := by
  rw [siegelFunction_div_pow_eq_reduced a, Nat.mul_div_assoc _ (Nat.gcd_dvd_right 6 N)]
  exact laurentQExpansion_siegelFunction_div_pow_mem hS (Int.natMod_lt (NeZero.ne N)) (a 1)
    (Nat.mul_div_gcd_eq_div_gcd_mul 6 N)

/-- *$`g_{a/N}^{12N / \gcd(6, N)}` is meromorphic at $`\infty`*: its cusp function in
$`x = \exp(2\pi i \tau / N)` is meromorphic at $`0`. -/
theorem meromorphicAt_cuspFunction_siegelFunction_pow [NeZero N] (a : Fin 2 → ℤ) :
    MeromorphicAt (cuspFunction N fun τ : ℍ ↦
      siegelFunction (fun j ↦ (a j : ℝ) / N) τ ^ (12 * N / Nat.gcd 6 N)) 0 :=
  (laurentQExpansion_siegelFunction_pow_mem (S := ⊤) (fun _ _ ↦ Subring.mem_top _) a).1

/-- *The Fourier coefficients of $`g_{a/N}^{12N / \gcd(6, N)}` lie in $`\mathbb{Z}[\zeta_N]`* (Shin,
Remark 2.2): for every $`a \in \mathbb{Z}^2`, the Laurent expansion at $`\infty` in
$`x = \exp(2\pi i \tau / N)` has its coefficients in every subring {lean}`S` of $`\mathbb{C}`
containing the {lean}`N`-th roots of unity, such as $`\mathbb{Q}(\zeta_N)` or the ring of algebraic
integers. -/
theorem laurentQExpansion_siegelFunction_pow_coeff_mem [NeZero N] {S : Subring ℂ}
    (hS : ∀ ζ : ℂ, ζ ^ N = 1 → ζ ∈ S) (a : Fin 2 → ℤ) (n : ℤ) :
    (UpperHalfPlane.laurentQExpansion N fun τ : ℍ ↦
        siegelFunction (fun j ↦ (a j : ℝ) / N) τ ^ (12 * N / Nat.gcd 6 N)).coeff n ∈ S :=
  TauCeti.LaurentSeries.mem_coeffSubring.mp (laurentQExpansion_siegelFunction_pow_mem hS a).2 n

/-- *The diagonal cyclotomic action on Siegel Fourier coefficients.* A complex field embedding
sending $`\zeta_N` to $`\zeta_N^d` sends the Laurent expansion of $`g_{a/N}^{12N/\gcd(6,N)}` to that
of $`g_{(a_1,d a_2)/N}^{12N/\gcd(6,N)}`. The first coordinate is unchanged, in accordance with the
right action of $`\operatorname{diag}(1,d)` on row vectors. -/
theorem map_laurentQExpansion_siegelFunction_pow {σ : ℂ →+* ℂ} {d : ℤ}
    (hσ : σ (cexp (2 * π * I / N)) = cexp (2 * π * I / N) ^ d) (a : Fin 2 → ℤ) :
    HahnSeries.mapRingHom σ (UpperHalfPlane.laurentQExpansion N
      (fun τ : ℍ ↦ siegelFunction (fun j ↦ (a j : ℝ) / N) τ ^ (12 * N / Nat.gcd 6 N))) =
      UpperHalfPlane.laurentQExpansion N (fun τ : ℍ ↦
        siegelFunction (fun j ↦ ((![a 0, d * a 1] j : ℤ) : ℝ) / N) τ ^
          (12 * N / Nat.gcd 6 N)) := by
  by_cases hN : N = 0
  · subst N
    simp [UpperHalfPlane.laurentQExpansion_const]
  let : NeZero N := ⟨hN⟩
  rw [siegelFunction_div_pow_eq_reduced a,
    siegelFunction_div_pow_eq_reduced ![a 0, d * a 1],
    Nat.mul_div_assoc _ (Nat.gcd_dvd_right 6 N)]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  exact map_laurentQExpansion_siegelFunction_div_pow hσ (Int.natMod_lt (NeZero.ne N))
    (a 1) (Nat.mul_div_gcd_eq_div_gcd_mul 6 N)

/-! ### Products of Siegel functions in $`x = \exp(2\pi i \tau / N)` -/

/-- The integral phase numerator of $`g_{a/N}` at $`\infty`: writing $`a_1 = \alpha + N s` with
$`0 \le \alpha < N`, the constant factor of $`g_{a/N}` in $`x = \exp(2\pi i \tau / N)` is
$`\exp(\pi i k / N^2)` with $`k = N^2(s + 1) + a_2(a_1 - N - 2 N s)`. -/
private def siegelPhase (N : ℕ) (a : Fin 2 → ℤ) : ℤ :=
  N ^ 2 * (a 0 / N + 1) + a 1 * (a 0 - N - 2 * N * (a 0 / N))

/-- The two infinite products of $`g_{a/N}` in $`x = \exp(2\pi i \tau / N)`, with the first
numerator reduced to $`\alpha = a_1 \bmod N`. -/
private def siegelTail (N : ℕ) (a : Fin 2 → ℤ) (τ : ℍ) : ℂ :=
  (∏' n : ℕ, (1 - cexp (2 * π * I / N) ^ a 1 * 𝕢 N τ ^ (N * n + (a 0 % N).toNat))) *
    ∏' n : ℕ, (1 - cexp (2 * π * I / N) ^ (-a 1) * 𝕢 N τ ^ (N * (n + 1) - (a 0 % N).toNat))

/-- *$`g_{a/N}` as a product in $`x = \exp(2\pi i \tau / N)`, for every $`a \in \mathbb{Z}^2`*: with
$`\alpha = a_1 \bmod N`, it is $`\exp(\pi i k / N^2) \exp(\pi i B_2(\alpha/N) \tau)` times the two
products. -/
private theorem siegelFunction_div_eq_exp_mul_exp_mul [NeZero N] (a : Fin 2 → ℤ) (τ : ℍ) :
    siegelFunction (fun j ↦ (a j : ℝ) / N) τ =
      cexp (π * I * (siegelPhase N a : ℂ) / N ^ 2) *
        cexp (π * I * bernoulliFun 2 (((a 0 % N).toNat : ℕ) / N : ℝ) * τ) * siegelTail N a τ := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hlt : (a 0 % N).toNat < N := Int.natMod_lt (NeZero.ne N)
  have hα : (((a 0 % N).toNat : ℕ) : ℤ) = a 0 % N :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.natCast_ne_zero.mpr (NeZero.ne N)))
  have ha : a 0 = ((a 0 % N).toNat : ℕ) + N * (a 0 / N) := by
    rw [hα, Int.emod_add_mul_ediv]
  have hr : (fun j ↦ (a j : ℝ) / N) =
      ![(((a 0 % N).toNat : ℕ) / N : ℝ), (a 1 / N : ℝ)] + fun j ↦ ((![a 0 / N, 0] j : ℤ) : ℝ) := by
    funext j
    fin_cases j
    · have ha' : (a 0 : ℝ) = ((a 0 % N).toNat : ℕ) + N * (a 0 / N : ℤ) := by exact_mod_cast ha
      simp only [Fin.zero_eta, Pi.add_apply, Matrix.cons_val_zero, ha']
      rw [add_div, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne N))]
    · simp
  rw [hr, siegelFunction_add_intCast _ _ τ.im_pos,
    siegelFunction_div_eq_mul_tprod_mul_tprod hlt (a 1) τ, siegelTail]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero,
    zero_add, add_zero, Int.cast_zero, zero_mul, sub_zero]
  -- The constants combine into `exp (πi k / N²)`, using `(-1)^(s + 1) = exp (πi (s + 1))`.
  have hαC : (((a 0 % N).toNat : ℕ) : ℂ) = a 0 - N * (a 0 / N : ℤ) := by
    rw [eq_sub_iff_add_eq]
    exact_mod_cast ha.symm
  have hphase : cexp (π * I * (siegelPhase N a : ℂ) / N ^ 2) =
      cexp (((a 0 / N + 1 : ℤ) : ℂ) * (π * I)) *
        cexp (-(π * I * ((a 0 / N : ℤ) * ((a 1 / N : ℝ) : ℂ)))) *
        cexp (π * I * ((a 1 / N : ℝ) : ℂ) * (((((a 0 % N).toNat : ℕ) / N : ℝ) : ℂ) - 1)) := by
    rw [← Complex.exp_add, ← Complex.exp_add, siegelPhase]
    congr 1
    push_cast
    rw [hαC]
    field_simp
    ring
  rw [hphase, Complex.exp_intCast_mul, Complex.exp_pi_mul_I, zpow_add_one₀ (by norm_num)]
  ring

variable {ι : Type*} {s : Finset ι} {a : ι → Fin 2 → ℤ} {m : ι → ℤ}

/-- *$`\prod g_{a_i/N}^{m_i}` as a product in $`x = \exp(2\pi i \tau / N)`.* Under the Kubert–Lang
conditions it is the phase $`\exp(\pi i K / N^2)`, with $`K = \sum m_i k_i`, times an integral power
of $`x` times the products. The exponent $`N \sum m_i B_2(\alpha_i/N)/2` of $`x` is integral because
it is the order of the unit at $`\infty`
({name}`TauCeti.ModularForm.order_siegelMeromorphicFunction_ofCusp`). -/
private theorem exists_prod_siegelFunction_div_zpow_eq [NeZero N] (h : IsSiegelUnitData N s a m) :
    ∃ E : ℤ, ∀ τ : ℍ, ∏ i ∈ s, siegelFunction (fun j ↦ (a i j : ℝ) / N) τ ^ m i =
      cexp (π * I * ((∑ i ∈ s, m i * siegelPhase N (a i) : ℤ) : ℂ) / N ^ 2) *
        (𝕢 N τ ^ E * ∏ i ∈ s, siegelTail N (a i) τ ^ m i) := by
  obtain ⟨E, hE⟩ : ∃ E : ℤ, (E : ℝ) = _ := ⟨_, order_siegelMeromorphicFunction_ofCusp h 1⟩
  simp only [Matrix.SpecialLinearGroup.coe_one, Matrix.map_one _ (map_zero _) (map_one _),
    Matrix.vecMul_one, Int.fract_div_intCast_eq_div_intCast_mod] at hE
  refine ⟨E, fun τ ↦ ?_⟩
  simp_rw [siegelFunction_div_eq_exp_mul_exp_mul, mul_zpow, Finset.prod_mul_distrib,
    ← Complex.exp_intCast_mul, ← Complex.exp_sum, TauCeti.Periodic.qParam_zpow, ← mul_assoc,
    ← Complex.exp_add]
  have hcast (i : ι) : (((a i 0 % N).toNat : ℕ) : ℝ) = ((a i 0 % N : ℤ) : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.natCast_ne_zero.mpr (NeZero.ne N)))
  simp_rw [← hcast] at hE
  have hEC : (E : ℂ) = N * ∑ i ∈ s, (m i : ℂ) *
      ((bernoulliFun 2 (((a i 0 % N).toNat : ℕ) / N : ℝ) : ℂ) / 2) := by
    exact_mod_cast hE
  congr 2
  rw [hEC]
  push_cast
  simp only [Finset.mul_sum, Finset.sum_mul, Finset.sum_div, ← Finset.sum_add_distrib]
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  field_simp


/-- With $`\sum m_i a_{i1} a_{i2} = N q`, the {lean}`N`-th power of the phase $`\exp(\pi i K / N^2)`
is $`\exp(\pi i L)` for an explicit integer $`L`. -/
private theorem exp_siegelPhase_pow [NeZero N] {q : ℤ}
    (hq : ∑ i ∈ s, m i * (a i 0 * a i 1) = N * q) :
    cexp (π * I * ((∑ i ∈ s, m i * siegelPhase N (a i) : ℤ) : ℂ) / N ^ 2) ^ N =
      cexp (π * I * ((∑ i ∈ s, m i * (N * (a i 0 / N + 1) - a i 1 * (1 + 2 * (a i 0 / N))) + q :
        ℤ) : ℂ)) := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hK : ∑ i ∈ s, m i * siegelPhase N (a i) = N * (∑ i ∈ s,
      m i * (N * (a i 0 / N + 1) - a i 1 * (1 + 2 * (a i 0 / N))) + q) := by
    rw [mul_add, ← hq, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [siegelPhase]; ring
  rw [← Complex.exp_natCast_mul, hK, Int.cast_mul, Int.cast_natCast]
  congr 1
  field_simp

/-- *The phase is a $`2N`-th root of unity* under the Kubert–Lang conditions. -/
private theorem exp_siegelPhase_pow_two_mul [NeZero N] (h : IsSiegelUnitData N s a m) :
    cexp (π * I * ((∑ i ∈ s, m i * siegelPhase N (a i) : ℤ) : ℂ) / N ^ 2) ^ (2 * N) = 1 := by
  obtain ⟨q, hq⟩ := h.dvd_sum_mul
  rw [pow_mul', exp_siegelPhase_pow hq, ← Complex.exp_natCast_mul,
    ← Complex.exp_int_mul_two_pi_mul_I
      (∑ i ∈ s, m i * (N * (a i 0 / N + 1) - a i 1 * (1 + 2 * (a i 0 / N))) + q)]
  congr 1
  push_cast
  ring

/-- *For even {lean}`N`, the phase is an {lean}`N`-th root of unity* when $`2N` divides
$`\sum m_i a_{i1} a_{i2}`. -/
private theorem exp_siegelPhase_pow_eq_one [NeZero N] (h : IsSiegelUnitData N s a m)
    (hN : Even N) (hd : (2 * N : ℤ) ∣ ∑ i ∈ s, m i * (a i 0 * a i 1)) :
    cexp (π * I * ((∑ i ∈ s, m i * siegelPhase N (a i) : ℤ) : ℂ) / N ^ 2) ^ N = 1 := by
  obtain ⟨q, hq⟩ := hd
  rw [exp_siegelPhase_pow (q := 2 * q) (by rw [hq]; ring)]
  -- `∑ mᵢ aᵢ₂` is even, since `2N` divides `∑ mᵢ aᵢ₂²`.
  have h₁ : Even (∑ i ∈ s, m i * a i 1) := by
    refine Int.even_sum_mul_of_even_sum_mul_sq (even_iff_two_dvd.mpr (dvd_trans ?_ h.dvd_sum_sq₁))
    exact_mod_cast Nat.dvd_mul_left_of_dvd (even_iff_two_dvd.mp hN) _
  -- The remaining terms of the exponent are even since `N` is.
  obtain ⟨n, hn⟩ := hN
  have hJ : Even (∑ i ∈ s, m i * (N * (a i 0 / N + 1) - a i 1 * (1 + 2 * (a i 0 / N)))) := by
    refine (Int.even_add.mp ?_).mpr h₁
    rw [← Finset.sum_add_distrib]
    refine Finset.even_sum _ fun i _ ↦ ⟨m i * (n * (a i 0 / N + 1) - a i 1 * (a i 0 / N)), ?_⟩
    rw [hn]
    push_cast
    ring
  obtain ⟨t, ht⟩ := hJ.add (even_two_mul q)
  rw [ht, ← Complex.exp_int_mul_two_pi_mul_I t]
  congr 1
  push_cast
  ring


/-- The two products of $`g_{a/N}` have an analytic cusp function, and their Laurent expansion has
its coefficients in every subfield {lean}`K` containing the {lean}`N`-th roots of unity. -/
private theorem meromorphicAt_and_laurentQExpansion_siegelTail_mem [NeZero N] {K : Subfield ℂ}
    (hK : ∀ ζ : ℂ, ζ ^ N = 1 → ζ ∈ K) (a : Fin 2 → ℤ) :
    MeromorphicAt (cuspFunction N (siegelTail N a)) 0 ∧
      UpperHalfPlane.laurentQExpansion N (siegelTail N a) ∈
        TauCeti.LaurentSeries.coeffSubfield K := by
  have hlt : (a 0 % N).toNat < N := Int.natMod_lt (NeZero.ne N)
  obtain ⟨hP₁, hL₁⟩ := analyticAt_cuspFunction_tprod_and_mem (S := K.toSubring) hK (a 1)
    (e := fun n ↦ N * n + (a 0 % N).toNat) (fun n ↦ by nlinarith [NeZero.pos N])
  obtain ⟨hP₂, hL₂⟩ := analyticAt_cuspFunction_tprod_and_mem (S := K.toSubring) hK (-a 1)
    (e := fun n ↦ N * (n + 1) - (a 0 % N).toNat) (fun n ↦ Nat.le_sub_of_add_le (by nlinarith))
  have hfun : siegelTail N a = (fun τ : ℍ ↦ ∏' n : ℕ,
      (1 - cexp (2 * π * I / N) ^ a 1 * 𝕢 N τ ^ (N * n + (a 0 % N).toNat))) *
        fun τ : ℍ ↦ ∏' n : ℕ,
          (1 - cexp (2 * π * I / N) ^ (-a 1) * 𝕢 N τ ^ (N * (n + 1) - (a 0 % N).toNat)) :=
    (rfl)
  rw [hfun, UpperHalfPlane.laurentQExpansion_mul hP₁.meromorphicAt hP₂.meromorphicAt,
    UpperHalfPlane.laurentQExpansion_of_analyticAt hP₁,
    UpperHalfPlane.laurentQExpansion_of_analyticAt hP₂]
  exact ⟨UpperHalfPlane.meromorphicAt_cuspFunction_mul hP₁.meromorphicAt hP₂.meromorphicAt,
    TauCeti.LaurentSeries.mem_coeffSubfield_iff_mem_coeffSubring.mpr (mul_mem hL₁ hL₂)⟩

/-- *A Siegel modular unit has its Fourier coefficients in {lean}`K` as soon as its phase lies in
{lean}`K`*, for every subfield {lean}`K` of $`\mathbb{C}` containing the {lean}`N`-th roots of
unity. -/
private theorem siegelMeromorphicFunction_mem_coeffSubfield_of_exp_mem [NeZero N]
    {K : Subfield ℂ} (hK : ∀ ζ : ℂ, ζ ^ N = 1 → ζ ∈ K) (h : IsSiegelUnitData N s a m)
    (hc : cexp (π * I * ((∑ i ∈ s, m i * siegelPhase N (a i) : ℤ) : ℂ) / N ^ 2) ∈ K) :
    siegelMeromorphicFunction N s a m ∈ coeffSubfield (cuspDatumInftyGamma N) K := by
  obtain ⟨E, hE⟩ := exists_prod_siegelFunction_div_zpow_eq h
  set c := cexp (π * I * ((∑ i ∈ s, m i * siegelPhase N (a i) : ℤ) : ℂ) / N ^ 2)
  have hT := meromorphicAt_and_laurentQExpansion_siegelTail_mem (N := N) hK
  have hφ := UpperHalfPlane.analyticAt_cuspFunction_qParam (N : ℝ)
  have hC := UpperHalfPlane.meromorphicAt_cuspFunction_const (h := N) c
  have hφE := UpperHalfPlane.meromorphicAt_cuspFunction_zpow hφ.meromorphicAt E
  have hTm (i : ι) := UpperHalfPlane.meromorphicAt_cuspFunction_zpow (hT (a i)).1 (m i)
  have hP := UpperHalfPlane.meromorphicAt_cuspFunction_prod (s := s) fun i _ ↦ hTm i
  have hrest := UpperHalfPlane.meromorphicAt_cuspFunction_mul hφE hP
  have hfun : (fun τ : ℍ ↦
      (siegelMeromorphicFunction N s a m).finitePart (ofQuotient (Quotient.mk _ τ))) =
        (fun _ ↦ c) * ((fun τ : ℍ ↦ 𝕢 N τ) ^ E * ∏ i ∈ s, siegelTail N (a i) ^ m i) := by
    funext τ
    rw [finitePart_siegelMeromorphicFunction_ofQuotient_mk h, hE τ]
    simp [Finset.prod_apply]
  refine (mem_coeffSubfield _).mpr fun n ↦ TauCeti.LaurentSeries.mem_coeffSubfield.mp ?_ n
  rw [laurentQExpansion_cuspDatumInftyGamma, hfun, UpperHalfPlane.laurentQExpansion_mul hC hrest,
    UpperHalfPlane.laurentQExpansion_mul hφE hP,
    UpperHalfPlane.laurentQExpansion_zpow hφ.meromorphicAt,
    UpperHalfPlane.laurentQExpansion_prod fun i _ ↦ hTm i, UpperHalfPlane.laurentQExpansion_const,
    UpperHalfPlane.laurentQExpansion_of_analyticAt hφ,
    UpperHalfPlane.qExpansion_qParam (Nat.cast_pos.mpr (NeZero.pos N))]
  refine mul_mem (TauCeti.LaurentSeries.C_mem_coeffSubfield.mpr hc) (mul_mem ?_ (prod_mem
    fun i _ ↦ ?_))
  · rw [PowerSeries.coe_X, ← RatFunc.single_zpow, TauCeti.LaurentSeries.single_mem_coeffSubfield]
    exact K.one_mem
  · rw [UpperHalfPlane.laurentQExpansion_zpow (hT (a i)).1]
    exact zpow_mem (hT (a i)).2 _

/-! ### Siegel modular units in $`F_N` -/

/-- *Siegel modular units have their Fourier coefficients in $`\mathbb{Q}(\zeta_{2N})`.* Under the
Kubert–Lang conditions of level {lean}`N`, the Laurent expansion at $`\infty` of
$`\prod g_{a_i/N}^{m_i}` in $`x = \exp(2\pi i \tau / N)` has its coefficients in every subfield
{lean}`K` of $`\mathbb{C}` containing the $`2N`-th roots of unity. When the conditions fail, the
unit is $`0` by definition. -/
theorem siegelMeromorphicFunction_mem_coeffSubfield_of_pow_two_mul [NeZero N] {K : Subfield ℂ}
    (hK : ∀ ζ : ℂ, ζ ^ (2 * N) = 1 → ζ ∈ K) :
    siegelMeromorphicFunction N s a m ∈ coeffSubfield (cuspDatumInftyGamma N) K := by
  by_cases h : IsSiegelUnitData N s a m
  · exact siegelMeromorphicFunction_mem_coeffSubfield_of_exp_mem
      (fun ζ hζ ↦ hK ζ (by rw [pow_mul', hζ, one_pow])) h (hK _ (exp_siegelPhase_pow_two_mul h))
  · rw [siegelMeromorphicFunction_of_not h]
    exact zero_mem _

/-- *For odd {lean}`N`, Siegel modular units have their Fourier coefficients in
$`\mathbb{Q}(\zeta_N)`* (Shin, Proposition 2.1, for odd {lean}`N`): the Laurent expansion at
$`\infty` of $`\prod g_{a_i/N}^{m_i}` has its coefficients in every subfield {lean}`K` of
$`\mathbb{C}` containing the {lean}`N`-th roots of unity, since for odd {lean}`N` such a field
contains the $`2N`-th roots of unity. -/
theorem siegelMeromorphicFunction_mem_coeffSubfield_of_odd [NeZero N] (hN : Odd N)
    {K : Subfield ℂ} (hK : ∀ ζ : ℂ, ζ ^ N = 1 → ζ ∈ K) :
    siegelMeromorphicFunction N s a m ∈ coeffSubfield (cuspDatumInftyGamma N) K := by
  refine siegelMeromorphicFunction_mem_coeffSubfield_of_pow_two_mul fun ζ hζ ↦ ?_
  rw [pow_mul', sq] at hζ
  rcases mul_self_eq_one_iff.mp hζ with h | h
  · exact hK ζ h
  · simpa using neg_mem (hK (-ζ) (by rw [hN.neg_pow, h, neg_neg]))

/-- *Siegel modular units have their Fourier coefficients in $`\mathbb{Q}(\zeta_N)` when $`2N`
divides $`\sum m_i a_{i1} a_{i2}`* (Shin, Proposition 2.1, with this additional condition for even
{lean}`N`): the Laurent expansion at $`\infty` of $`\prod g_{a_i/N}^{m_i}` has its coefficients in
every subfield {lean}`K` of $`\mathbb{C}` containing the {lean}`N`-th roots of unity. For even
{lean}`N` the Kubert–Lang conditions alone do not suffice
({forward}`TauCeti.ModularForm.siegelMeromorphicFunction_levelTwo_sq_notMem_modularFunctionField`).
-/
theorem siegelMeromorphicFunction_mem_coeffSubfield_of_two_mul_dvd [NeZero N]
    {K : Subfield ℂ} (hK : ∀ ζ : ℂ, ζ ^ N = 1 → ζ ∈ K)
    (hd : (2 * N : ℤ) ∣ ∑ i ∈ s, m i * (a i 0 * a i 1)) :
    siegelMeromorphicFunction N s a m ∈ coeffSubfield (cuspDatumInftyGamma N) K := by
  rcases Nat.even_or_odd N with hN | hN
  · by_cases h : IsSiegelUnitData N s a m
    · exact siegelMeromorphicFunction_mem_coeffSubfield_of_exp_mem hK h
        (hK _ (exp_siegelPhase_pow_eq_one h hN hd))
    · rw [siegelMeromorphicFunction_of_not h]
      exact zero_mem _
  · exact siegelMeromorphicFunction_mem_coeffSubfield_of_odd hN hK

/-- *Siegel modular units with exponents divisible by $`12N / \gcd(6, N)` have Fourier coefficients
in $`\mathbb{Q}(\zeta_N)`.* If $`12N / \gcd(6, N)` divides every exponent $`m_i`, then the Laurent
expansion at $`\infty` of $`\prod g_{a_i/N}^{m_i}` has its coefficients in every subfield {lean}`K`
of $`\mathbb{C}` containing the {lean}`N`-th roots of unity. When the Kubert–Lang conditions fail,
the unit is $`0` by definition. -/
theorem siegelMeromorphicFunction_mem_coeffSubfield [NeZero N] {K : Subfield ℂ}
    (hK : ∀ ζ : ℂ, ζ ^ N = 1 → ζ ∈ K)
    (hm : ∀ i ∈ s, ((12 * N / Nat.gcd 6 N : ℕ) : ℤ) ∣ m i) :
    siegelMeromorphicFunction N s a m ∈ coeffSubfield (cuspDatumInftyGamma N) K := by
  -- `2N` divides `12N / gcd(6, N) = 2N (6 / gcd(6, N))`.
  have h2N : (2 * N : ℤ) ∣ ((12 * N / Nat.gcd 6 N : ℕ) : ℤ) := by
    have hfactor : 12 * N = 2 * N * 6 := by ring
    rw [hfactor, Nat.mul_div_assoc _ (Nat.gcd_dvd_left 6 N)]
    exact_mod_cast Nat.dvd_mul_right _ _
  exact siegelMeromorphicFunction_mem_coeffSubfield_of_two_mul_dvd hK
    (Finset.dvd_sum fun i hi ↦ (h2N.trans (hm i hi)).mul_right _)

/-- *For odd {lean}`N`, Siegel modular units lie in $`F_N`* (Shin, Proposition 2.1, for odd
{lean}`N`): under the Kubert–Lang conditions, $`\prod g_{a_i/N}^{m_i}` is a modular function of
level {lean}`N` whose Fourier expansion at $`\infty` has its coefficients in $`\mathbb{Q}(\zeta_N)`.
When the conditions fail, the unit is $`0` by definition, which also lies in $`F_N`. -/
theorem siegelMeromorphicFunction_mem_modularFunctionField_of_odd [NeZero N] (hN : Odd N) :
    siegelMeromorphicFunction N s a m ∈ modularFunctionField N := by
  rw [modularFunctionField_def]
  exact siegelMeromorphicFunction_mem_coeffSubfield_of_odd hN
    fun _ hζ ↦ Subfield.subset_closure hζ

/-- *Siegel modular units lie in $`F_N` when $`2N` divides $`\sum m_i a_{i1} a_{i2}`* (Shin,
Proposition 2.1, with this additional condition for even {lean}`N`). For even {lean}`N` the
Kubert–Lang conditions alone do not suffice
({forward}`TauCeti.ModularForm.siegelMeromorphicFunction_levelTwo_sq_notMem_modularFunctionField`).
-/
theorem siegelMeromorphicFunction_mem_modularFunctionField_of_two_mul_dvd [NeZero N]
    (hd : (2 * N : ℤ) ∣ ∑ i ∈ s, m i * (a i 0 * a i 1)) :
    siegelMeromorphicFunction N s a m ∈ modularFunctionField N := by
  rw [modularFunctionField_def]
  exact siegelMeromorphicFunction_mem_coeffSubfield_of_two_mul_dvd
    (fun _ hζ ↦ Subfield.subset_closure hζ) hd

/-- *Siegel modular units with exponents divisible by $`12N / \gcd(6, N)` lie in $`F_N`.* If
$`12N / \gcd(6, N)` divides every exponent $`m_i`, then $`\prod g_{a_i/N}^{m_i}` is a modular
function of level {lean}`N` whose Fourier expansion at $`\infty` has its coefficients in
$`\mathbb{Q}(\zeta_N)`. In particular $`g_{a/N}^{12N / \gcd(6, N)}` lies in $`F_N` for every
$`a \notin N \mathbb{Z}^2` (Shin, Remark 2.2). When the Kubert–Lang conditions fail, the unit is
$`0` by definition, which also lies in $`F_N`. -/
theorem siegelMeromorphicFunction_mem_modularFunctionField [NeZero N]
    (hm : ∀ i ∈ s, ((12 * N / Nat.gcd 6 N : ℕ) : ℤ) ∣ m i) :
    siegelMeromorphicFunction N s a m ∈ modularFunctionField N := by
  rw [modularFunctionField_def]
  exact siegelMeromorphicFunction_mem_coeffSubfield (fun _ hζ ↦ Subfield.subset_closure hζ) hm

/-! ### Level two: the Kubert–Lang conditions alone do not give $`F_N` for even $`N` -/

/-- The level-two Siegel functions $`g_0 = g_{(0, 1/2)}`, $`g_1 = g_{(1/2, 0)}` and
$`g_2 = g_{(1/2, 1/2)}`, with numerators $`(0, 1)`, $`(1, 0)` and $`(1, 1)` and each with exponent
$`2`, satisfy the Kubert–Lang conditions of level $`2`. Here $`\sum m_i a_{i1} a_{i2} = 2` is not
divisible by $`4`. -/
theorem isSiegelUnitData_levelTwo_sq :
    IsSiegelUnitData 2 Finset.univ ![![0, 1], ![1, 0], ![1, 1]] fun _ : Fin 3 ↦ 2 := by
  refine ⟨by decide, ?_, ?_, ?_, ?_⟩ <;> simp [Fin.sum_univ_three]

/-- *$`g_0^2 g_1^2 g_2^2 = 4i`* as a modular unit of level $`2`, since $`g_0 g_1 g_2 = 2 \zeta_8`.
-/
theorem siegelMeromorphicFunction_levelTwo_sq :
    siegelMeromorphicFunction 2 Finset.univ ![![0, 1], ![1, 0], ![1, 1]] (fun _ : Fin 3 ↦ 2) =
      algebraMap ℂ _ (4 * I) := by
  refine meromorphicFunction_ext fun τ ↦ ?_
  rw [siegelMeromorphicFunction_ofQuotient_mk isSiegelUnitData_levelTwo_sq,
    RiemannSurface.MeromorphicFunction.coe_algebraMap]
  congr 1
  have hr (r : Fin 2 → ℤ) (b : Fin 2 → ℝ) (hb : ∀ j, (r j : ℝ) / 2 = b j) :
      (fun j ↦ (r j : ℝ) / ((2 : ℕ) : ℝ)) = b :=
    funext fun j ↦ by simpa using hb j
  rw [Fin.prod_univ_three, ← mul_zpow, ← mul_zpow]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  have hphase : ((2 : ℕ) : ℂ) * (2 * π * I / 8) = π / 2 * I := by
    push_cast
    ring
  rw [hr _ ![0, 1 / 2] (by simp [Fin.forall_fin_two]),
    hr _ ![1 / 2, 0] (by simp [Fin.forall_fin_two]),
    hr _ ![1 / 2, 1 / 2] (by simp [Fin.forall_fin_two]),
    siegelFunction_zero_half_mul_half_zero_mul_half_half τ.im_pos, zpow_two, ← sq, mul_pow,
    ← Complex.exp_natCast_mul, hphase, Complex.exp_pi_div_two_mul_I]
  norm_num

/-- *For even $`N`, the Kubert–Lang conditions do not imply membership in $`F_N`*: the modular unit
$`g_0^2 g_1^2 g_2^2` of level $`2` is the constant $`4i`, which does not lie in
$`\mathbb{Q}(\zeta_2) = \mathbb{Q}`. -/
theorem siegelMeromorphicFunction_levelTwo_sq_notMem_modularFunctionField :
    siegelMeromorphicFunction 2 Finset.univ ![![0, 1], ![1, 0], ![1, 1]] (fun _ : Fin 3 ↦ 2) ∉
      modularFunctionField 2 := by
  rw [siegelMeromorphicFunction_levelTwo_sq, algebraMap_mem_modularFunctionField]
  intro h
  have hle : Subfield.closure {z : ℂ | z ^ 2 = 1} ≤ Complex.ofRealHom.fieldRange := by
    refine Subfield.closure_le.mpr fun z hz ↦ ?_
    rw [Set.mem_ofPred_eq, sq] at hz
    rcases mul_self_eq_one_iff.mp hz with rfl | rfl
    exacts [⟨1, by simp⟩, ⟨-1, by simp⟩]
  obtain ⟨r, hr⟩ := hle h
  simpa using congrArg Complex.im hr

end TauCeti.ModularForm
