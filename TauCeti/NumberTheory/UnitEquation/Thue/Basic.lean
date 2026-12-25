/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Field.LinearFractional
public import TauCeti.Algebra.Polynomial.Homogenize.Basic
public import TauCeti.NumberTheory.NumberField.Units.Balanced
public import Mathlib.NumberTheory.Height.NumberField

import TauCeti.NumberTheory.Height.Basic
import TauCeti.NumberTheory.Height.House
import TauCeti.NumberTheory.Height.NumberField
import TauCeti.NumberTheory.Height.Rat
import TauCeti.NumberTheory.NumberField.Units.Height
import scripts.DocRoles

set_option doc.verso true

/-!
# Thue equations via unit equations

Let $`K` be a number field, let $`u` be a family of $`\operatorname{rank} K` units of maximal rank,
and let $`\theta_0, \theta_1, \theta_2, x, y, m \in \mathcal{O} K` with $`\theta_1 \ne \theta_0`,
$`m \ne 0` and each $`x - \theta_i y` dividing $`m`. By the balancing argument
({name}`TauCeti.NumberField.Units.exists_mem_boundedDivisors_of_dvd`), each factor is
$`x - \theta_i y = \varepsilon_i \mu_i` with $`\varepsilon_i` a unit and $`\mu_i` in the finite set
$`\operatorname{boundedDivisors}(u, m)`. Siegel's identity

  $`(\theta_1 - \theta_2) (x - \theta_0 y) + (\theta_2 - \theta_0) (x - \theta_1 y) + (\theta_0 - \theta_1) (x - \theta_2 y) = 0`

then shows that the pair of units $`(\varepsilon_0 / \varepsilon_2, \varepsilon_1 / \varepsilon_2)`
solves the unit equation $`a X + b Y = 1` with coefficients

  $`a = (\theta_1 - \theta_2) / (\theta_1 - \theta_0) \cdot \mu_0 / \mu_2`,
  $`b = (\theta_2 - \theta_0) / (\theta_1 - \theta_0) \cdot \mu_1 / \mu_2`.

As $`\mu` ranges over the finite set $`(\operatorname{boundedDivisors}(u, m))^3`, only finitely many
such unit equations occur. Conversely, if $`y \ne 0` and $`\theta_0 \ne \theta_2`, the quotient
$`t = (x - \theta_0 y) / (x - \theta_2 y) = (\mu_0 / \mu_2) (\varepsilon_0 / \varepsilon_2)`
determines $`x / y = (\theta_0 - t \theta_2) / (1 - t)`. The field identities behind both
directions, {name}`TauCeti.siegel_identity` and
{name}`TauCeti.div_eq_sub_mul_div_one_sub_of_mul_sub_mul_eq`, are in
{module}`TauCeti.Algebra.Field.LinearFractional`.

This applies to the Thue equation $`G(x, y) = m` with $`x, y, m \in \mathbb{Z}`, $`m \ne 0`, and
$`G` the homogenization of a polynomial $`g \in \mathbb{Z}[X]` with three distinct roots
$`\theta_0, \theta_1, \theta_2 \in \mathcal{O} K`: each $`x - \theta_i y` divides $`G(x, y)` in
$`\mathcal{O} K`. An exponent bound for the solutions of unit equations, such as
{name (scope := "TauCeti.NumberTheory.UnitEquation.ExponentBound")}`TauCeti.NumberField.Units.max_abs_le_of_mul_add_mul_eq_one`,
then bounds the units $`\varepsilon_0 / \varepsilon_2` and $`\varepsilon_1 / \varepsilon_2`, and
hence the ratio $`x / y`.

Explicitly, take $`u = \operatorname{fundSystem}(K)` and
$`c_1 = \operatorname{rank}(K) \cdot \sum_j \|\log(u(j))\|`, and suppose that the exponents of
$`\varepsilon_0 / \varepsilon_2 = \zeta \prod_j u(j)^{e(j)}` (with $`\zeta` a root of unity) satisfy
$`|e j| \le B` for every solution of each of these unit equations. The height of
$`\varepsilon_0 / \varepsilon_2` is then at most
$`[K : \mathbb{Q}] B \sum_j \log(\operatorname{house}(u(j)))`, each $`\mu_i` has house at most
$`\exp c_1 \cdot |m|` and so height at most $`[K : \mathbb{Q}] (c_1 + \log |m|)`, and the formula
for $`x / y` bounds its height over $`\mathbb{Q}`:

  $`h(x / y) \le 4 (c_1 + \log |m|) + 2 B \sum_j \log(\operatorname{house}(u(j))) + \log^+(\operatorname{house}(\theta_0)) + \log^+(\operatorname{house}(\theta_2)) + 2 \log 2`.

Since $`\gcd(x, y)^{\deg G}` divides $`m`, this bounds $`\max(|x|, |y|)` by
$`|m|^{1 / \deg G}` times the exponential of the right-hand side, so the solutions of the Thue
equation lie in an explicit finite box.

## Main results

* {forward}`TauCeti.NumberField.Units.exists_mem_boundedDivisors_mul_add_mul_eq_one`: if each
  $`x - \theta_i y` divides $`m \ne 0`, the factors are units times bounded divisors of $`m`, and
  the unit quotients solve one of finitely many unit equations.
* {forward}`TauCeti.NumberField.Units.exists_mem_boundedDivisors_mul_add_mul_eq_one_of_eval_homogenize_eq`:
  the same conclusion for an integer solution of a Thue equation $`G(x, y) = m`.
* {forward}`TauCeti.NumberField.Units.logHeight₁_div_le_of_eval_homogenize_eq`: the height bound for
  $`x / y` above, given the exponent bound $`B` for the unit equations.
* {forward}`TauCeti.NumberField.Units.max_abs_le_of_eval_homogenize_eq`: the resulting bound for
  $`\max(|x|, |y|)`.

## References

* \[J.-H. Evertse, _Diophantine Approximation_, lecture notes, Leiden/Mastermath, 2019\],
  Chapter 5, Theorem 5.13 and its proof, pp. 96–98.
-/

public section

open Module NumberField NumberField.Units
open scoped NumberField Polynomial

namespace TauCeti

namespace NumberField.Units

variable {K : Type*} [Field K] [NumberField K]

/-- *Reduction to unit equations* (Evertse, proof of Theorem 5.13). Let {lean}`u` be a family of
units of maximal rank, {lean}`θ : Fin 3 → 𝓞 K` with {lean}`θ 1 ≠ θ 0`, and
$`x, y, m \in \mathcal{O} K` with $`m \ne 0` such that each $`x - \theta(i) \cdot y` divides
{lean}`m`. Then $`x - \theta(i) \cdot y = \varepsilon(i) \cdot \mu(i)` with $`\mu i` in the finite
set {lean}`boundedDivisors u m` and $`\varepsilon i` units, and the units
$`\varepsilon 0 / \varepsilon 2` and $`\varepsilon 1 / \varepsilon 2` solve the unit equation
$`a X + b Y = 1` with $`a = (\theta 1 - \theta 2) / (\theta 1 - \theta 0) \cdot \mu 0 / \mu 2` and
$`b = (\theta 2 - \theta 0) / (\theta 1 - \theta 0) \cdot \mu 1 / \mu 2`. -/
theorem exists_mem_boundedDivisors_mul_add_mul_eq_one {u : Fin (rank K) → (𝓞 K)ˣ}
    (hu : IsMaxRank u) {θ : Fin 3 → 𝓞 K} (hθ : θ 1 ≠ θ 0) {x y m : 𝓞 K} (hm : m ≠ 0)
    (hdvd : ∀ i, x - θ i * y ∣ m) :
    ∃ μ : Fin 3 → 𝓞 K, (∀ i, μ i ∈ boundedDivisors u m) ∧ ∃ ε : Fin 3 → (𝓞 K)ˣ,
      (∀ i, x - θ i * y = ε i * μ i) ∧
      ((θ 1 : K) - θ 2) / ((θ 1 : K) - θ 0) * ((μ 0 : K) / μ 2) * ((ε 0 / ε 2 : (𝓞 K)ˣ) : K) +
        ((θ 2 : K) - θ 0) / ((θ 1 : K) - θ 0) * ((μ 1 : K) / μ 2) *
          ((ε 1 / ε 2 : (𝓞 K)ˣ) : K) = 1 := by
  choose μ hμ ε hε using fun i ↦ exists_mem_boundedDivisors_of_dvd hu hm (hdvd i)
  refine ⟨μ, hμ, ε, hε, ?_⟩
  -- `μ 2` divides `x - θ 2 * y`, a nonzero divisor of `m`.
  have hμ2 : (μ 2 : K) ≠ 0 := by
    rw [ne_eq, RingOfIntegers.coe_eq_zero_iff]
    rintro h0
    have := hdvd 2
    rw [hε 2, h0, mul_zero, zero_dvd_iff] at this
    exact hm this
  have hθ' : (θ 1 : K) ≠ θ 0 := fun h ↦ hθ (RingOfIntegers.coe_injective h)
  have hε' (i : Fin 3) : (x : K) - θ i * y = ε i * μ i := by
    simpa using congrArg (algebraMap (𝓞 K) K) (hε i)
  have hdiv (i : Fin 3) : ((ε i / ε 2 : (𝓞 K)ˣ) : K) = ε i / ε 2 := by
    rw [div_eq_mul_inv, coe_mul, map_units_inv (algebraMap (𝓞 K) K), div_eq_mul_inv]
  have h := siegel_identity (θ₂ := (θ 2 : K)) (x := (x : K)) (y := y) hθ'
    (by rw [hε' 2]; exact mul_ne_zero (coe_ne_zero (ε 2)) hμ2)
  rw [hε' 0, hε' 1, hε' 2] at h
  rw [hdiv, hdiv, ← h]
  ring

/-- *Thue equations reduce to unit equations* (Evertse, Theorem 5.13). Let $`g \in \mathbb{Z}[X]`
have roots $`\theta 0, \theta 1, \theta 2 \in \mathcal{O} K` with {lean}`θ 1 ≠ θ 0`, let
$`n \ge \operatorname{natDegree}(g)`, and let $`G` be the homogenization of {lean}`g` of degree
{lean}`n`. If $`x, y \in \mathbb{Z}` solve the Thue equation $`G(x, y) = m` with $`m \ne 0`, then
$`x - \theta(i) \cdot y = \varepsilon(i) \cdot \mu(i)` with $`\mu i` in the finite set
{lean}`boundedDivisors u m` and $`\varepsilon i` units, and $`\varepsilon 0 / \varepsilon 2`,
$`\varepsilon 1 / \varepsilon 2` solve the unit equation $`a X + b Y = 1` with
$`a = (\theta 1 - \theta 2) / (\theta 1 - \theta 0) \cdot \mu 0 / \mu 2` and
$`b = (\theta 2 - \theta 0) / (\theta 1 - \theta 0) \cdot \mu 1 / \mu 2`. -/
theorem exists_mem_boundedDivisors_mul_add_mul_eq_one_of_eval_homogenize_eq
    {u : Fin (rank K) → (𝓞 K)ˣ} (hu : IsMaxRank u) {g : ℤ[X]} {n : ℕ} (hn : g.natDegree ≤ n)
    {θ : Fin 3 → 𝓞 K} (hg : ∀ i, Polynomial.aeval (θ i) g = 0) (hθ : θ 1 ≠ θ 0) {m : ℤ}
    (hm : m ≠ 0) {x y : ℤ} (hxy : MvPolynomial.eval ![x, y] (g.homogenize n) = m) :
    ∃ μ : Fin 3 → 𝓞 K, (∀ i, μ i ∈ boundedDivisors u (m : 𝓞 K)) ∧ ∃ ε : Fin 3 → (𝓞 K)ˣ,
      (∀ i, (x : 𝓞 K) - θ i * y = ε i * μ i) ∧
      ((θ 1 : K) - θ 2) / ((θ 1 : K) - θ 0) * ((μ 0 : K) / μ 2) * ((ε 0 / ε 2 : (𝓞 K)ˣ) : K) +
        ((θ 2 : K) - θ 0) / ((θ 1 : K) - θ 0) * ((μ 1 : K) / μ 2) *
          ((ε 1 / ε 2 : (𝓞 K)ˣ) : K) = 1 := by
  refine exists_mem_boundedDivisors_mul_add_mul_eq_one hu hθ (Int.cast_ne_zero.2 hm) fun i ↦ ?_
  -- In `𝓞 K`, `m = G(x, y)` is the value of the homogenization of `g` mapped to `𝓞 K`.
  have hm' : ((m : ℤ) : 𝓞 K) = MvPolynomial.eval ![(x : 𝓞 K), y]
      ((g.map (algebraMap ℤ (𝓞 K))).homogenize n) := by
    have hv : algebraMap ℤ (𝓞 K) ∘ ![x, y] = ![(x : 𝓞 K), y] := by
      ext j
      fin_cases j <;> simp
    rw [← hxy, ← eq_intCast (algebraMap ℤ (𝓞 K)), MvPolynomial.map_eval, hv,
      Polynomial.homogenize_map]
  rw [hm']
  exact Polynomial.sub_mul_dvd_eval_homogenize
    (by rw [Polynomial.IsRoot, Polynomial.eval_map, ← Polynomial.aeval_def, hg i])
    (Polynomial.natDegree_map_le.trans hn) _

section Height

open Height
open scoped Real

open scoped Classical in
/-- *A height bound for the solutions of a Thue equation* (Evertse, Theorem 5.13). Let
$`g \in \mathbb{Z}[X]` have roots $`\theta 0, \theta 1, \theta 2 \in \mathcal{O} K` with
{lean}`θ 1 ≠ θ 0` and {lean}`θ 0 ≠ θ 2`, let $`n \ge \operatorname{natDegree}(g)`, let $`G` be the
homogenization of {lean}`g` of degree {lean}`n`, and let $`m \ne 0`. Write
$`u = \operatorname{fundSystem}(K)` and $`c_1 = \operatorname{rank}(K) \cdot \sum_j \|\log(u(j))\|`.
Suppose that every solution $`(X, Y)` of each of the finitely many unit equations $`a X + b Y = 1`
given by {name}`exists_mem_boundedDivisors_mul_add_mul_eq_one_of_eval_homogenize_eq`, with
$`\mu \in (\operatorname{boundedDivisors}(u, m))^3`, has $`X = \zeta \prod_j u(j)^{e(j)}` with all
$`|e j| \le B`. Then every integer solution of $`G(x, y) = m` satisfies

$`h(x / y) \le 4 (c_1 + \log |m|) + 2 B \sum_j \log(\operatorname{house}(u(j))) + \log^+(\operatorname{house}(\theta(0))) + \log^+(\operatorname{house}(\theta(2))) + 2 \log 2`,

where $`h` is the logarithmic height over $`\mathbb{Q}`. An exponent bound for the unit equations,
such as
{name (scope := "TauCeti.NumberTheory.UnitEquation.ExponentBound")}`TauCeti.NumberField.Units.max_abs_le_of_mul_add_mul_eq_one`
with a constant from Baker's theory, supplies {lean}`B`. -/
theorem logHeight₁_div_le_of_eval_homogenize_eq {g : ℤ[X]} {n : ℕ} (hn : g.natDegree ≤ n)
    {θ : Fin 3 → 𝓞 K} (hg : ∀ i, Polynomial.aeval (θ i) g = 0) (hθ₁₀ : θ 1 ≠ θ 0)
    (hθ₀₂ : θ 0 ≠ θ 2) {m : ℤ} (hm : m ≠ 0) {B : ℝ}
    (hB : ∀ μ : Fin 3 → 𝓞 K, (∀ i, μ i ∈ boundedDivisors (fundSystem K) (m : 𝓞 K)) →
      ∀ X Y : (𝓞 K)ˣ,
        ((θ 1 : K) - θ 2) / ((θ 1 : K) - θ 0) * ((μ 0 : K) / μ 2) * (X : K) +
          ((θ 2 : K) - θ 0) / ((θ 1 : K) - θ 0) * ((μ 1 : K) / μ 2) * (Y : K) = 1 →
        ∀ ζ ∈ torsion K, ∀ e : Fin (rank K) → ℤ, X = ζ * ∏ j, fundSystem K j ^ e j →
          ∀ j, |(e j : ℝ)| ≤ B)
    {x y : ℤ} (hxy : MvPolynomial.eval ![x, y] (g.homogenize n) = m) :
    logHeight₁ ((x : ℚ) / y) ≤
      4 * (rank K * ∑ j, ‖logEmbedding K (Additive.ofMul (fundSystem K j))‖ +
          Real.log |(m : ℝ)|) +
        2 * B * ∑ j, Real.log (NumberField.house (fundSystem K j : K)) +
        log⁺ (NumberField.house (θ 0 : K)) + log⁺ (NumberField.house (θ 2 : K)) +
        2 * Real.log 2 := by
  set c₁ := rank K * ∑ j, ‖logEmbedding K (Additive.ofMul (fundSystem K j))‖
  set L := ∑ j, Real.log (NumberField.house (fundSystem K j : K))
  set D : ℝ := (finrank ℚ K : ℝ)
  have hD : 0 < D := Nat.cast_pos.mpr finrank_pos
  obtain ⟨μ, hμ, ε, hε, hunit⟩ :=
    exists_mem_boundedDivisors_mul_add_mul_eq_one_of_eval_homogenize_eq (isMaxRank_fundSystem K)
      hn hg hθ₁₀ hm hxy
  -- The unit `ε 0 / ε 2` solves a unit equation, so its exponents are bounded by `B`.
  obtain ⟨⟨ζ, e⟩, hζe, -⟩ := exist_unique_eq_mul_prod K (ε 0 / ε 2)
  have hX : logHeight₁ ((ε 0 / ε 2 : (𝓞 K)ˣ) : K) ≤ D * (B * L) := by
    rw [hζe]
    exact logHeight₁_mul_prod_zpow_le ζ.property (hB μ hμ _ _ hunit ζ ζ.property e hζe)
  have hBL : 0 ≤ B * L := (mul_nonneg_iff_of_pos_left hD).mp ((zero_le_logHeight₁ _).trans hX)
  have hc₁ : 0 ≤ c₁ := by positivity
  have hlogm : 0 ≤ Real.log |(m : ℝ)| := Real.log_nonneg (by exact_mod_cast Int.one_le_abs hm)
  have hθ₀ := Real.posLog_nonneg (x := NumberField.house (θ 0 : K))
  have hθ₂ := Real.posLog_nonneg (x := NumberField.house (θ 2 : K))
  have hlog2 := Real.log_pos one_lt_two
  rcases eq_or_ne y 0 with rfl | _
  · rw [Int.cast_zero, div_zero, logHeight₁_zero]
    nlinarith
  -- With `t = (μ 0 / μ 2) (ε 0 / ε 2) = (x - θ 0 y) / (x - θ 2 y)`, `t` determines `x / y`.
  have hεK (i : Fin 3) : (x : K) - θ i * y = ε i * μ i := by
    simpa using congrArg (algebraMap (𝓞 K) K) (hε i)
  have hμ2 : (μ 2 : K) ≠ 0 := by
    rw [ne_eq, RingOfIntegers.coe_eq_zero_iff]
    rintro h0
    have := (mem_boundedDivisors.mp (hμ 2)).1
    rw [h0, zero_dvd_iff, Int.cast_eq_zero] at this
    exact hm this
  set t : K := (μ 0 : K) / μ 2 * ((ε 0 / ε 2 : (𝓞 K)ˣ) : K)
  have ht : t * ((x : K) - θ 2 * y) = x - θ 0 * y := by
    have hdiv : ((ε 0 / ε 2 : (𝓞 K)ˣ) : K) = ε 0 / ε 2 := by
      rw [div_eq_mul_inv, coe_mul, map_units_inv (algebraMap (𝓞 K) K), div_eq_mul_inv]
    have ht' : t = (μ 0 : K) / μ 2 * ((ε 0 : K) / ε 2) := by rw [← hdiv]
    rw [hεK 2, hεK 0, ht']
    field_simp [coe_ne_zero (ε 2)]
  have hK := logHeight₁_div_le_of_mul_sub_mul_eq
    (fun h ↦ hθ₀₂ (RingOfIntegers.coe_injective h)) ht
  rw [totalWeight_eq_finrank] at hK
  -- Bound the heights over `K` of `t`, `θ 0` and `θ 2`.
  have hth : logHeight₁ t ≤ 2 * (D * (c₁ + Real.log |(m : ℝ)|)) + D * (B * L) := by
    linarith [logHeight₁_mul_le ((μ 0 : K) / μ 2) ((ε 0 / ε 2 : (𝓞 K)ˣ) : K),
      logHeight₁_div_le (μ 0 : K) (μ 2), logHeight₁_le_of_mem_boundedDivisors hm (hμ 0),
      logHeight₁_le_of_mem_boundedDivisors hm (hμ 2)]
  have hθh (i : Fin 3) : logHeight₁ (θ i : K) ≤ D * log⁺ (NumberField.house (θ i : K)) :=
    logHeight₁_le_finrank_mul_posLog_house (θ i).isIntegral_coe
  -- Heights over `K` are `D` times heights over `ℚ`.
  have hQ : logHeight₁ ((x : K) / y) = D * logHeight₁ ((x : ℚ) / y) := by
    rw [← logHeight₁_algebraMap (L := K)]
    simp
  rw [hQ] at hK
  refine le_of_mul_le_mul_left (hK.trans ?_) hD
  linear_combination 2 * hth + hθh 0 + hθh 2

open scoped Classical in
/-- *A bound for the solutions of a Thue equation* (Evertse, Theorem 5.13). Under the hypotheses of
{name}`logHeight₁_div_le_of_eval_homogenize_eq`, every integer solution of $`G(x, y) = m` satisfies
$`\max(|x|, |y|) \le |m|^{1 / n} \cdot \exp h_T`, where $`h_T` is the height bound for $`x / y`
given there. Hence the solutions lie in an explicit finite box. -/
theorem max_abs_le_of_eval_homogenize_eq {g : ℤ[X]} {n : ℕ} (hn : g.natDegree ≤ n)
    {θ : Fin 3 → 𝓞 K} (hg : ∀ i, Polynomial.aeval (θ i) g = 0) (hθ₁₀ : θ 1 ≠ θ 0)
    (hθ₀₂ : θ 0 ≠ θ 2) {m : ℤ} (hm : m ≠ 0) {B : ℝ}
    (hB : ∀ μ : Fin 3 → 𝓞 K, (∀ i, μ i ∈ boundedDivisors (fundSystem K) (m : 𝓞 K)) →
      ∀ X Y : (𝓞 K)ˣ,
        ((θ 1 : K) - θ 2) / ((θ 1 : K) - θ 0) * ((μ 0 : K) / μ 2) * (X : K) +
          ((θ 2 : K) - θ 0) / ((θ 1 : K) - θ 0) * ((μ 1 : K) / μ 2) * (Y : K) = 1 →
        ∀ ζ ∈ torsion K, ∀ e : Fin (rank K) → ℤ, X = ζ * ∏ j, fundSystem K j ^ e j →
          ∀ j, |(e j : ℝ)| ≤ B)
    {x y : ℤ} (hxy : MvPolynomial.eval ![x, y] (g.homogenize n) = m) :
    max |(x : ℝ)| |(y : ℝ)| ≤ |(m : ℝ)| ^ (1 / (n : ℝ)) * Real.exp
      (4 * (rank K * ∑ j, ‖logEmbedding K (Additive.ofMul (fundSystem K j))‖ +
          Real.log |(m : ℝ)|) +
        2 * B * ∑ j, Real.log (NumberField.house (fundSystem K j : K)) +
        log⁺ (NumberField.house (θ 0 : K)) + log⁺ (NumberField.house (θ 2 : K)) +
        2 * Real.log 2) := by
  -- `n ≠ 0`: otherwise `g` is a constant with a root, hence `0`, and `G(x, y) = 0 ≠ m`.
  have hn0 : n ≠ 0 := by
    rintro rfl
    have hg0 : g = Polynomial.C (g.coeff 0) := Polynomial.eq_C_of_natDegree_le_zero hn
    have hc : g.coeff 0 = 0 := by
      have h := hg 0
      rwa [hg0, Polynomial.aeval_C, algebraMap_int_eq, eq_intCast, Int.cast_eq_zero] at h
    rw [hg0, hc, map_zero, Polynomial.homogenize_zero, map_zero] at hxy
    exact hm hxy.symm
  have h := (Polynomial.isHomogeneous_homogenize (n := n) g).max_abs_le_abs_eval_rpow_mul_mulHeight₁
    hn0 (hxy ▸ hm)
  rw [hxy] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [← Real.exp_log (mulHeight₁_pos _)]
  exact Real.exp_le_exp.mpr (logHeight₁_div_le_of_eval_homogenize_eq hn hg hθ₁₀ hθ₀₂ hm hB hxy)

end Height

end NumberField.Units

end TauCeti
