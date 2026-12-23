/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Order.Filter.AtTopBot.Archimedean
import scripts.DocRoles

set_option doc.verso true

/-!
# Polynomial rates for the constants of a quantitative Newton step

Consider a nonlinear equation $`e + D x + N(x) = 0` near an approximate solution, where $`D` has a
right inverse $`Q` of norm at most $`C`, the remainder satisfies $`N(0) = 0` and
$`\|N x - N y\| \le (L / 2) (\|x\| + \|y\|) \|x - y\|` on the ball of radius $`\delta`, and the
residual has norm $`\varepsilon = \|e\|`. If $`2 C^2 L \varepsilon < 1 / 4` and
$`2 C \varepsilon < \delta / 4`, the map $`x \mapsto -Q(e + N(x))` contracts the ball of radius
$`2 C \varepsilon` and has a fixed point $`x_0` there. Put
$`\gamma = \min (\delta / 2) (2 C L)^{-1}`. Then $`\|x_0\| \le 2 C \varepsilon < \gamma / 2`
({forward}`TauCeti.IsNewtonWitness.two_mul_mul_lt_min_div_two`), and since $`C L \gamma \le 1 / 2`,
two solutions in the range of $`Q` inside the ball of radius $`\gamma` coincide. A solution
recovered within $`R \varepsilon` of the approximate solution, where $`R` is the constant of a
recovery estimate, is therefore the fixed point $`x_0` as soon as $`R \varepsilon < \gamma`,
provided its correction also lies in the range of $`Q`.
{forward_lean}`TauCeti.IsNewtonWitness C L δ ε R` records the three inequalities
$`2 C^2 L \varepsilon < 1 / 4`, $`2 C \varepsilon < \delta / 4` and $`R \varepsilon < \gamma`.

In gluing constructions all five constants depend on a small scale $`h`, and the witness has to be
produced for every sufficiently small $`h`, uniformly over a family of data indexed by $`\iota`.

*Norm functions.* When $`C L` and $`\delta` are positive, the three inequalities hold as soon as the
four quantities

$`C^2 L \varepsilon`,  $`C \varepsilon / \delta`,  $`R \varepsilon / \delta`,  $`C L R \varepsilon`

are less than $`1 / 8` ({forward}`TauCeti.IsNewtonWitness.of_le`). So if they are bounded by a
common function $`u` of the scale with $`u \to 0`, the witness holds eventually, uniformly over the
family ({forward}`TauCeti.eventually_forall_isNewtonWitness_of_tendsto`). This needs no rates at
all: the constants may be the actual norms of the operators and residuals involved, along any
filter.

*Polynomial rates.* If $`C \le K h^{-q}`, $`L \le K h^{-p}`, $`\delta \ge k h^a`,
$`\varepsilon \le K h^e` and $`R \le K h^{-b}` as $`h \to 0^+`, the four quantities are bounded by
multiples of $`h` to the powers $`e - 2 q - p`, $`e - q - a`, $`e - a - b` and $`e - q - p - b`. The
three inequalities therefore hold for every sufficiently small $`h` as soon as

$`2 q + p < e`,  $`q + a < e`,  $`a + b < e`,  $`q + p + b < e`

({forward}`TauCeti.eventually_forall_isNewtonWitness`).

*The order of a profile.* When the approximate solution is a profile corrected to order $`N`, its
residual is $`\varepsilon_N \le K_N h^{N + 1 - \pi}`, where the loss $`\pi` and the exponents $`q`,
$`p`, $`a` do not depend on $`N`, while the constants $`K_N` of the residual and of the recovery
estimate may. The exponent of the recovery estimate may depend on $`N` as well,
$`R_N \le K'_N h^{-b_N}`, for instance when the residual has to be measured in a stronger norm at
higher orders. As long as the margin $`N - b_N` tends to infinity, every sufficiently large order
$`N` has a threshold $`h_N` below which the three inequalities hold for the same data, uniformly
over the family
({forward}`TauCeti.eventually_atTop_eventually_forall_isNewtonWitness_of_tendsto_sub`). This holds
in particular when $`b_N \le b_0 + \beta N` with $`\beta < 1`
({forward}`TauCeti.eventually_atTop_eventually_forall_isNewtonWitness_of_le_add_mul`), and when $`b`
does not depend on $`N` ({forward}`TauCeti.eventually_atTop_eventually_forall_isNewtonWitness`): the
order is chosen first, from the exponents alone, and the scale is shrunk afterwards. A loss $`b_N`
growing like $`N` itself would not do, since then the recovery distance $`R_N \varepsilon_N` need
not shrink.

## Main declarations

* {forward}`TauCeti.IsNewtonWitness`: the contraction and recovery inequalities of a Newton step.
* {forward}`TauCeti.IsNewtonWitness.two_mul_mul_lt_min_div_two`: the fixed point lies in half the
  uniqueness ball.
* {forward}`TauCeti.IsNewtonWitness.of_le`: the witness from four products less than $`1 / 8`.
* {forward}`TauCeti.eventually_forall_isNewtonWitness_of_tendsto`: the witness for all small scales
  from norm functions bounded by a common vanishing modulus.
* {forward}`TauCeti.eventually_forall_isNewtonWitness`: polynomial rates satisfying the four
  exponent inequalities give the witness for all small scales.
* {forward}`TauCeti.eventually_atTop_eventually_forall_isNewtonWitness_of_tendsto_sub`: the same for
  profiles of every large order, with order-dependent constants and recovery exponents.
* {forward}`TauCeti.eventually_atTop_eventually_forall_isNewtonWitness`: the same with a recovery
  exponent independent of the order.

## References

* C. H. Taubes, _Gr ⇒ SW: from pseudo-holomorphic curves to Seiberg–Witten solutions_,
  J. Differential Geom. 51 (1999), 203–334.
* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, 2nd ed., AMS
  Colloquium Publications 52 (2012), Proposition A.3.4.
-/

public section

open Filter Topology

namespace TauCeti

/-- The smallness conditions of a quantitative Newton step for an equation whose linearization has a
right inverse of norm at most {lean}`C`, whose quadratic remainder has constant {lean}`L` on the
ball of radius {lean}`δ`, and whose residual has norm {lean}`ε`, together with the condition that a
solution recovered within $`R \varepsilon` lies in the ball of radius
$`\min (\delta / 2) (2 C L)^{-1}`, inside which solutions whose corrections lie in the range of the
right inverse are unique. -/
structure IsNewtonWitness (C L δ ε R : ℝ) : Prop where
  /-- The contraction condition $`2 C^2 L \varepsilon < 1 / 4`. -/
  two_mul_sq_mul_mul_lt : 2 * C ^ 2 * L * ε < 1 / 4
  /-- The radius condition $`2 C \varepsilon < \delta / 4`. -/
  two_mul_mul_lt : 2 * C * ε < δ / 4
  /-- The recovery condition $`R \varepsilon < \min (\delta / 2) (2 C L)^{-1}`. -/
  mul_lt_min : R * ε < min (δ / 2) (2 * C * L)⁻¹

namespace IsNewtonWitness

variable {C L δ ε R : ℝ}

/-- The fixed point of the Newton step, of norm at most $`2 C \varepsilon`, lies in half the
uniqueness ball: $`2 C \varepsilon < \min (\delta / 2) (2 C L)^{-1} / 2`. -/
theorem two_mul_mul_lt_min_div_two (hw : IsNewtonWitness C L δ ε R) (hC : 0 < C) (hL : 0 < L) :
    2 * C * ε < min (δ / 2) (2 * C * L)⁻¹ / 2 := by
  have hCL : 0 < 2 * C * L := by positivity
  rw [lt_div_iff₀ two_pos, lt_min_iff, ← one_div, lt_div_iff₀ hCL]
  have h₁ := hw.two_mul_sq_mul_mul_lt
  have h₂ := hw.two_mul_mul_lt
  constructor <;> linarith

/-- *A Newton witness from four products.* If $`C L` and {lean}`δ` are positive and the products
$`C^2 L \varepsilon`, $`C \varepsilon / \delta`, $`R \varepsilon / \delta` and $`C L R \varepsilon`
are at most some $`u < 1 / 8`, then $`C, L, \delta, \varepsilon, R` form a Newton witness. -/
theorem of_le {u : ℝ} (hCL : 0 < C * L) (hδ : 0 < δ) (hu : u < 1 / 8)
    (h₁ : C ^ 2 * L * ε ≤ u) (h₂ : C * ε ≤ u * δ) (h₃ : R * ε ≤ u * δ)
    (h₄ : C * L * (R * ε) ≤ u) : IsNewtonWitness C L δ ε R := by
  have hCL : 0 < 2 * C * L := by rw [mul_assoc]; positivity
  have huδ : u * δ < 1 / 8 * δ := mul_lt_mul_of_pos_right hu hδ
  refine ⟨by linarith, by linarith, lt_min (by linarith) ?_⟩
  rw [← one_div, lt_div_iff₀ hCL]
  linarith

end IsNewtonWitness

section NormFunction

variable {α ι : Type*} {l : Filter α} {C L δ ε R : ι → α → ℝ}

/-- *Norm functions give a Newton witness.* Let {lean}`C`, {lean}`L`, {lean}`δ`, {lean}`ε` and
{lean}`R` be families of constants depending on a scale in a filter {lean}`l`, with $`C L` and
{lean}`δ` eventually positive. If the four products $`C^2 L \varepsilon`, $`C \varepsilon / \delta`,
$`R \varepsilon / \delta` and $`C L R \varepsilon` are eventually bounded, uniformly in $`i`, by a
common function {lean}`u` of the scale tending to zero along {lean}`l`, then eventually the data at
the scale form a Newton witness for every $`i`. -/
theorem eventually_forall_isNewtonWitness_of_tendsto {u : α → ℝ} (hu : Tendsto u l (𝓝 0))
    (hCL : ∀ᶠ h in l, ∀ i, 0 < C i h * L i h) (hδ : ∀ᶠ h in l, ∀ i, 0 < δ i h)
    (h₁ : ∀ᶠ h in l, ∀ i, C i h ^ 2 * L i h * ε i h ≤ u h)
    (h₂ : ∀ᶠ h in l, ∀ i, C i h * ε i h ≤ u h * δ i h)
    (h₃ : ∀ᶠ h in l, ∀ i, R i h * ε i h ≤ u h * δ i h)
    (h₄ : ∀ᶠ h in l, ∀ i, C i h * L i h * (R i h * ε i h) ≤ u h) :
    ∀ᶠ h in l, ∀ i, IsNewtonWitness (C i h) (L i h) (δ i h) (ε i h) (R i h) := by
  filter_upwards [hCL, hδ, h₁, h₂, h₃, h₄, hu.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) <
    1 / 8))] with h hCL hδ h₁ h₂ h₃ h₄ hu i
  exact .of_le (hCL i) (hδ i) hu (h₁ i) (h₂ i) (h₃ i) (h₄ i)

end NormFunction

section Rate

/-- At $`h > 0`, a quantity $`0 \le x \le c h^{\theta + a}` is at most $`(c / k) h^{\theta} \delta`
once $`h^a \le \delta / k`: this compares a product with {lean}`δ` after dividing by the constant
{lean}`k` of its rate. -/
private theorem le_div_mul_rpow_mul_of_le_mul_rpow {x c θ a h δ k : ℝ} (hh : 0 < h)
    (hx₀ : 0 ≤ x) (hx : x ≤ c * h ^ (θ + a)) (hha : h ^ a ≤ δ / k) :
    x ≤ c / k * h ^ θ * δ := by
  rw [Real.rpow_add hh, ← mul_assoc] at hx
  have hc : 0 ≤ c * h ^ θ :=
    nonneg_of_mul_nonneg_left (hx₀.trans hx) (Real.rpow_pos_of_pos hh a)
  calc x ≤ c * h ^ θ * h ^ a := hx
    _ ≤ c * h ^ θ * (δ / k) := by gcongr
    _ = c / k * h ^ θ * δ := by ring

/-- At a scale $`h > 0` where the constants obey their polynomial rates, each of the four products
of {name}`TauCeti.IsNewtonWitness.of_le` is bounded by a single power of {lean}`h`, those compared
with {lean}`δ` after dividing by the constant {lean}`k` of its rate. -/
private theorem products_le_of_le_mul_rpow {C L δ ε R h q p a b e Kc Kl Ke Kr k : ℝ}
    (hh : 0 < h) (hk : 0 < k) (hC₀ : 0 < C) (hC : C ≤ Kc * h ^ (-q)) (hL₀ : 0 < L)
    (hL : L ≤ Kl * h ^ (-p)) (hδ : k * h ^ a ≤ δ) (hε₀ : 0 ≤ ε) (hε : ε ≤ Ke * h ^ e)
    (hR₀ : 0 ≤ R) (hR : R ≤ Kr * h ^ (-b)) :
    C ^ 2 * L * ε ≤ Kc ^ 2 * Kl * Ke * h ^ (e - 2 * q - p) ∧
      C * ε ≤ Kc * Ke / k * h ^ (e - q - a) * δ ∧
      R * ε ≤ Ke * Kr / k * h ^ (e - a - b) * δ ∧
      C * L * (R * ε) ≤ Kc * Kl * Ke * Kr * h ^ (e - q - p - b) := by
  have hKc : 0 ≤ Kc * h ^ (-q) := hC₀.le.trans hC
  have hKl : 0 ≤ Kl * h ^ (-p) := hL₀.le.trans hL
  have hKr : 0 ≤ Kr * h ^ (-b) := hR₀.trans hR
  have hha : h ^ a ≤ δ / k := (le_div_iff₀' hk).2 hδ
  -- Each product of the constants is at most the corresponding product of the rates, which is a
  -- single power of `h`; those compared with `δ` then trade `h ^ a` for `δ / k`.
  refine ⟨?_, le_div_mul_rpow_mul_of_le_mul_rpow hh (mul_nonneg hC₀.le hε₀) ?_ hha,
    le_div_mul_rpow_mul_of_le_mul_rpow hh (mul_nonneg hR₀ hε₀) ?_ hha, ?_⟩
  · calc C ^ 2 * L * ε ≤ (Kc * h ^ (-q)) ^ 2 * (Kl * h ^ (-p)) * (Ke * h ^ e) := by gcongr
      _ = Kc ^ 2 * Kl * Ke * h ^ (e - 2 * q - p) := by
          rw [show e - 2 * q - p = -q + -q + -p + e by ring, Real.rpow_add hh, Real.rpow_add hh,
            Real.rpow_add hh]
          ring
  · calc C * ε ≤ Kc * h ^ (-q) * (Ke * h ^ e) := by gcongr
      _ = Kc * Ke * h ^ (e - q - a + a) := by
          rw [show e - q - a + a = -q + e by ring, Real.rpow_add hh]
          ring
  · calc R * ε ≤ Kr * h ^ (-b) * (Ke * h ^ e) := by gcongr
      _ = Ke * Kr * h ^ (e - a - b + a) := by
          rw [show e - a - b + a = -b + e by ring, Real.rpow_add hh]
          ring
  · calc C * L * (R * ε) ≤
          Kc * h ^ (-q) * (Kl * h ^ (-p)) * (Kr * h ^ (-b) * (Ke * h ^ e)) := by gcongr
      _ = Kc * Kl * Ke * Kr * h ^ (e - q - p - b) := by
          rw [show e - q - p - b = -q + -p + -b + e by ring, Real.rpow_add hh, Real.rpow_add hh,
            Real.rpow_add hh]
          ring

/-- A monomial $`|A| h^{\theta}` at $`h > 0` is nonnegative and bounds $`A h^{\theta}`. -/
private theorem abs_mul_rpow_nonneg_and_mul_rpow_le (A θ : ℝ) {h : ℝ} (hh : 0 < h) :
    0 ≤ |A| * h ^ θ ∧ A * h ^ θ ≤ |A| * h ^ θ :=
  have hθ := (Real.rpow_pos_of_pos hh θ).le
  ⟨mul_nonneg (abs_nonneg A) hθ, mul_le_mul_of_nonneg_right (le_abs_self A) hθ⟩

variable {ι : Type*} {C L δ : ι → ℝ → ℝ} {q p a Kc Kl k : ℝ}

/-- *Polynomial rates give a Newton witness.* Suppose that near $`h = 0^+`, uniformly in $`i`,
$`0 < C \le \operatorname{Kc} h^{-q}`, $`0 < L \le \operatorname{Kl} h^{-p}`, $`\delta \ge k h^a`
with $`k > 0`, $`0 \le \varepsilon \le \operatorname{Ke} h^e` and
$`0 \le R \le \operatorname{Kr} h^{-b}`. If $`2 q + p < e`, $`q + a < e`, $`a + b < e` and
$`q + p + b < e`, then for every sufficiently small $`h > 0` the data
$`C, L, \delta, \varepsilon, R` at $`h` form a Newton witness for every $`i`. -/
theorem eventually_forall_isNewtonWitness {ε R : ι → ℝ → ℝ} {b e Ke Kr : ℝ} (hk : 0 < k)
    (hC : ∀ᶠ h in 𝓝[>] 0, ∀ i, 0 < C i h ∧ C i h ≤ Kc * h ^ (-q))
    (hL : ∀ᶠ h in 𝓝[>] 0, ∀ i, 0 < L i h ∧ L i h ≤ Kl * h ^ (-p))
    (hδ : ∀ᶠ h in 𝓝[>] 0, ∀ i, k * h ^ a ≤ δ i h)
    (hε : ∀ᶠ h in 𝓝[>] 0, ∀ i, 0 ≤ ε i h ∧ ε i h ≤ Ke * h ^ e)
    (hR : ∀ᶠ h in 𝓝[>] 0, ∀ i, 0 ≤ R i h ∧ R i h ≤ Kr * h ^ (-b))
    (h₁ : 2 * q + p < e) (h₂ : q + a < e) (h₃ : a + b < e) (h₄ : q + p + b < e) :
    ∀ᶠ h in 𝓝[>] 0, ∀ i, IsNewtonWitness (C i h) (L i h) (δ i h) (ε i h) (R i h) := by
  -- The common modulus is the sum of the four rate monomials, which tends to zero at `0⁺`.
  set u : ℝ → ℝ := fun h ↦ |Kc ^ 2 * Kl * Ke| * h ^ (e - 2 * q - p) +
    |Kc * Ke / k| * h ^ (e - q - a) + |Ke * Kr / k| * h ^ (e - a - b) +
    |Kc * Kl * Ke * Kr| * h ^ (e - q - p - b)
  have hmono (A θ : ℝ) (hθ : 0 < θ) :
      Tendsto (fun h : ℝ ↦ |A| * h ^ θ) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_id.rpow_const_nhds_zero hθ).const_mul |A|).mono_left
      nhdsWithin_le_nhds
  have hu : Tendsto u (𝓝[>] 0) (𝓝 0) := by
    have h := (((hmono (Kc ^ 2 * Kl * Ke) (e - 2 * q - p) (by linarith)).add
      (hmono (Kc * Ke / k) (e - q - a) (by linarith))).add
      (hmono (Ke * Kr / k) (e - a - b) (by linarith))).add
      (hmono (Kc * Kl * Ke * Kr) (e - q - p - b) (by linarith))
    rwa [add_zero, add_zero, add_zero] at h
  have hpos : ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ i, 0 < δ i h := by
    filter_upwards [hδ, self_mem_nhdsWithin] with h hδ (hh : 0 < h) i
    exact (mul_pos hk (Real.rpow_pos_of_pos hh a)).trans_le (hδ i)
  -- Each product is at most its own monomial, and the four monomials are nonnegative.
  have hprod : ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ i,
      C i h ^ 2 * L i h * ε i h ≤ u h ∧ C i h * ε i h ≤ u h * δ i h ∧
        R i h * ε i h ≤ u h * δ i h ∧ C i h * L i h * (R i h * ε i h) ≤ u h := by
    filter_upwards [hC, hL, hδ, hε, hR, hpos, self_mem_nhdsWithin]
      with h hC hL hδ hε hR hpos (hh : 0 < h) i
    obtain ⟨e₁, e₂, e₃, e₄⟩ := products_le_of_le_mul_rpow hh hk (hC i).1 (hC i).2 (hL i).1
      (hL i).2 (hδ i) (hε i).1 (hε i).2 (hR i).1 (hR i).2
    obtain ⟨m₁, a₁⟩ := abs_mul_rpow_nonneg_and_mul_rpow_le (Kc ^ 2 * Kl * Ke) (e - 2 * q - p) hh
    obtain ⟨m₂, a₂⟩ := abs_mul_rpow_nonneg_and_mul_rpow_le (Kc * Ke / k) (e - q - a) hh
    obtain ⟨m₃, a₃⟩ := abs_mul_rpow_nonneg_and_mul_rpow_le (Ke * Kr / k) (e - a - b) hh
    obtain ⟨m₄, a₄⟩ := abs_mul_rpow_nonneg_and_mul_rpow_le (Kc * Kl * Ke * Kr) (e - q - p - b) hh
    refine ⟨by simp only [u]; linarith, ?_, ?_, by simp only [u]; linarith⟩
    · exact e₂.trans (mul_le_mul_of_nonneg_right (by simp only [u]; linarith) (hpos i).le)
    · exact e₃.trans (mul_le_mul_of_nonneg_right (by simp only [u]; linarith) (hpos i).le)
  have hCL : ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ i, 0 < C i h * L i h := by
    filter_upwards [hC, hL] with h hC hL i
    exact mul_pos (hC i).1 (hL i).1
  exact eventually_forall_isNewtonWitness_of_tendsto hu hCL hpos (hprod.mono fun _ h i ↦ (h i).1)
    (hprod.mono fun _ h i ↦ (h i).2.1) (hprod.mono fun _ h i ↦ (h i).2.2.1)
    (hprod.mono fun _ h i ↦ (h i).2.2.2)

/-- *The order is chosen before the scale.* Let $`\varepsilon N` be the residuals and $`R N` the
recovery constants of approximate solutions corrected to order $`N`, with
$`0 \le \varepsilon N \le K_N h^{N + 1 - \pi}` and $`0 \le R N \le K'_N h^{-b N}` near $`h = 0^+`,
uniformly in $`i`. The constants $`K_N` and $`K'_N` and the recovery exponent $`b N` may depend on
$`N`, the loss {lean}`π` does not, and the margin $`N - b N` tends to infinity. Suppose that
{lean}`C`, {lean}`L` and {lean}`δ` satisfy the hypotheses of
{name}`TauCeti.eventually_forall_isNewtonWitness`, independently of $`N`. Then for every
sufficiently large $`N`, every sufficiently small $`h > 0` gives a Newton witness for every $`i`. -/
theorem eventually_atTop_eventually_forall_isNewtonWitness_of_tendsto_sub
    {ε R : ℕ → ι → ℝ → ℝ} {π : ℝ} {b : ℕ → ℝ} (hk : 0 < k)
    (hC : ∀ᶠ h in 𝓝[>] 0, ∀ i, 0 < C i h ∧ C i h ≤ Kc * h ^ (-q))
    (hL : ∀ᶠ h in 𝓝[>] 0, ∀ i, 0 < L i h ∧ L i h ≤ Kl * h ^ (-p))
    (hδ : ∀ᶠ h in 𝓝[>] 0, ∀ i, k * h ^ a ≤ δ i h)
    (hε : ∀ N : ℕ, ∃ K, ∀ᶠ h in 𝓝[>] 0, ∀ i,
      0 ≤ ε N i h ∧ ε N i h ≤ K * h ^ ((N : ℝ) + 1 - π))
    (hR : ∀ N : ℕ, ∃ K, ∀ᶠ h in 𝓝[>] 0, ∀ i, 0 ≤ R N i h ∧ R N i h ≤ K * h ^ (-b N))
    (hb : Tendsto (fun N : ℕ ↦ (N : ℝ) - b N) atTop atTop) :
    ∀ᶠ N in atTop, ∀ᶠ h in 𝓝[>] 0, ∀ i,
      IsNewtonWitness (C i h) (L i h) (δ i h) (ε N i h) (R N i h) := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop (max (2 * q + p) (q + a) + π),
    hb.eventually_gt_atTop (max a (q + p) + π)] with N hN hbN
  obtain ⟨Ke, hε⟩ := hε N
  obtain ⟨Kr, hR⟩ := hR N
  have m₁ : 2 * q + p ≤ max (2 * q + p) (q + a) := le_max_left _ _
  have m₂ : q + a ≤ max (2 * q + p) (q + a) := le_max_right _ _
  have m₃ : a ≤ max a (q + p) := le_max_left _ _
  have m₄ : q + p ≤ max a (q + p) := le_max_right _ _
  exact eventually_forall_isNewtonWitness hk hC hL hδ hε hR (by linarith) (by linarith)
    (by linarith) (by linarith)

/-- *A recovery exponent of slope less than one.* The conclusion of
{name}`TauCeti.eventually_atTop_eventually_forall_isNewtonWitness_of_tendsto_sub` holds when the
recovery exponents grow at most linearly with slope less than one, $`b N \le b_0 + \beta N` with
$`\beta < 1`. -/
theorem eventually_atTop_eventually_forall_isNewtonWitness_of_le_add_mul
    {ε R : ℕ → ι → ℝ → ℝ} {π b₀ β : ℝ} {b : ℕ → ℝ} (hk : 0 < k)
    (hC : ∀ᶠ h in 𝓝[>] 0, ∀ i, 0 < C i h ∧ C i h ≤ Kc * h ^ (-q))
    (hL : ∀ᶠ h in 𝓝[>] 0, ∀ i, 0 < L i h ∧ L i h ≤ Kl * h ^ (-p))
    (hδ : ∀ᶠ h in 𝓝[>] 0, ∀ i, k * h ^ a ≤ δ i h)
    (hε : ∀ N : ℕ, ∃ K, ∀ᶠ h in 𝓝[>] 0, ∀ i,
      0 ≤ ε N i h ∧ ε N i h ≤ K * h ^ ((N : ℝ) + 1 - π))
    (hR : ∀ N : ℕ, ∃ K, ∀ᶠ h in 𝓝[>] 0, ∀ i, 0 ≤ R N i h ∧ R N i h ≤ K * h ^ (-b N))
    (hb : ∀ N, b N ≤ b₀ + β * N) (hβ : β < 1) :
    ∀ᶠ N in atTop, ∀ᶠ h in 𝓝[>] 0, ∀ i,
      IsNewtonWitness (C i h) (L i h) (δ i h) (ε N i h) (R N i h) := by
  -- The margin `N - b N` is at least `(1 - β) N - b₀`, which tends to infinity.
  refine eventually_atTop_eventually_forall_isNewtonWitness_of_tendsto_sub hk hC hL hδ hε hR
    (tendsto_atTop_mono (fun N ↦ ?_) (tendsto_atTop_add_const_right _ (-b₀)
      (tendsto_natCast_atTop_atTop.const_mul_atTop (sub_pos.2 hβ))))
  linarith [hb N]

/-- *The order is chosen before the scale*, for a recovery exponent {lean}`b` independent of the
order: the case of a constant exponent in
{name}`TauCeti.eventually_atTop_eventually_forall_isNewtonWitness_of_tendsto_sub`. -/
theorem eventually_atTop_eventually_forall_isNewtonWitness {ε R : ℕ → ι → ℝ → ℝ} {b π : ℝ}
    (hk : 0 < k)
    (hC : ∀ᶠ h in 𝓝[>] 0, ∀ i, 0 < C i h ∧ C i h ≤ Kc * h ^ (-q))
    (hL : ∀ᶠ h in 𝓝[>] 0, ∀ i, 0 < L i h ∧ L i h ≤ Kl * h ^ (-p))
    (hδ : ∀ᶠ h in 𝓝[>] 0, ∀ i, k * h ^ a ≤ δ i h)
    (hε : ∀ N : ℕ, ∃ K, ∀ᶠ h in 𝓝[>] 0, ∀ i,
      0 ≤ ε N i h ∧ ε N i h ≤ K * h ^ ((N : ℝ) + 1 - π))
    (hR : ∀ N : ℕ, ∃ K, ∀ᶠ h in 𝓝[>] 0, ∀ i, 0 ≤ R N i h ∧ R N i h ≤ K * h ^ (-b)) :
    ∀ᶠ N in atTop, ∀ᶠ h in 𝓝[>] 0, ∀ i,
      IsNewtonWitness (C i h) (L i h) (δ i h) (ε N i h) (R N i h) := by
  have hb := tendsto_atTop_add_const_right _ (-b) (tendsto_natCast_atTop_atTop (R := ℝ))
  simp only [← sub_eq_add_neg] at hb
  exact eventually_atTop_eventually_forall_isNewtonWitness_of_tendsto_sub (b := fun _ ↦ b) hk hC
    hL hδ hε hR hb

end Rate

end TauCeti
