/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import scripts.DocRoles

set_option doc.verso true

/-!
# The iteration lemma for decay estimates on concentric balls

Let $`\varphi` be nonnegative and nondecreasing on $`(0, R]`, and suppose that

$`\varphi \rho \le A ((\rho / r)^{\alpha} + \varepsilon) \varphi r + B r^{\beta}` whenever
$`0 < \rho \le r \le R`,

with $`A, B \ge 0` and $`\beta < \alpha`. Fix $`\gamma < \alpha`. If
$`\varepsilon \le \varepsilon_0`, then

$`\varphi \rho \le C ((\rho / r)^{\gamma} \varphi r + B \rho^{\beta})` whenever
$`0 < \rho \le r \le R`,

where $`\varepsilon_0 > 0` and $`C` depend only on $`A`, $`\alpha`, $`\beta` and $`\gamma`. Taking
$`\gamma = \beta` gives the usual form
$`\varphi \rho \le C ((\rho / r)^{\beta} \varphi r + B \rho^{\beta})`. So a small perturbation
$`\varepsilon` costs only an arbitrarily small part of the decay rate $`\alpha` of the unperturbed
inequality, and the inhomogeneous term keeps its rate $`\beta`.

This is the device that turns a comparison argument into a Morrey or Campanato estimate. In the
Campanato approach to the Schauder estimates, $`\varphi \rho` is an integral such as
$`\int_{B_\rho} \|\nabla u\|^2` or $`\int_{B_\rho} \|\nabla u - (\nabla u)_\rho\|^2` for a solution
$`u` of an equation with variable coefficients. Comparing $`u` on $`B_r` with the solution of the
equation with coefficients frozen at the centre gives the hypothesis: $`\alpha` is the decay
exponent of the frozen problem, $`\varepsilon` measures the oscillation of the coefficients on
$`B_r`, and $`B r^{\beta}` comes from the data. With $`\gamma = \beta` and $`r = R`, the conclusion
is a power bound $`\varphi \rho \le C' \rho^{\beta}`, the kind of growth condition that Morrey's
Dirichlet growth theorem and Campanato's characterization of Hölder continuity turn into Hölder
estimates.

## Main declarations

* {forward}`TauCeti.exists_le_mul_div_rpow_mul_add_mul_rpow_of_le_mul_add`: the iteration lemma.
* {forward}`TauCeti.exists_le_mul_rpow_of_essOsc_step`: the iteration lemma for an oscillation
  function with an additive inhomogeneity, turned into a bound
  $`\varphi s \le C (s / R)^{\beta} (Q + R^{\gamma} F)` for every $`\beta < \alpha_0` with
  $`\beta \le \gamma`.
* {forward}`TauCeti.one_sub_mul_pow_mul_add_le_pow_succ_mul`,
  {forward}`TauCeti.div_pow_rpow_le_rpow_mul_pow` and {forward}`TauCeti.pow_le_div_rpow_logb`: the
  bookkeeping of a geometric iteration along the radii $`R / b^j`, in which the bound shrinks by
  $`1 - \delta` and an additive datum term $`(R / b^j)^{\gamma}` by $`b^{-\gamma}` at each step, so
  that the bound decays like $`q^j` for every $`q > \max (1 - \delta) b^{-\gamma}`, and the passage
  from the radii $`R / b^j` to a power $`(\rho / R)^{\alpha}` of an arbitrary radius.
* {forward}`TauCeti.max_one_sub_inv_rpow_lt_inv_rpow`: every exponent $`\alpha` below
  $`\log_b (1 / (1 - \delta))` and $`\gamma` gives a ratio
  $`q = b^{-\alpha} > \max (1 - \delta) b^{-\gamma}`.

## References

* M. Giaquinta, *Multiple Integrals in the Calculus of Variations and Nonlinear Elliptic
  Systems*, Chapter III, Lemma 2.1.
* M. Giaquinta, L. Martinazzi, *An Introduction to the Regularity Theory for Elliptic Systems,
  Harmonic Maps and Minimal Graphs*, Lemma 5.13.
* Q. Han, F. Lin, _Elliptic Partial Differential Equations_, Lemma 3.4.
-/

public section

namespace TauCeti

open Set

/-- One step of the iteration, repeated {lean}`k` times. If
$`\varphi(\tau s) \le \tau^{\gamma} \varphi(s) + B s^{\beta}` for every $`s \in (0, R]`, with
$`0 < \tau < 1`, $`\beta < \gamma` and $`B \ge 0`, then for $`r \in (0, R]`

$`\varphi (\tau^k r) \le (\tau^k)^{\gamma} \varphi r + M B (\tau^k r)^{\beta}`, where
$`M = \tau^{-\beta} / (1 - \tau^{\gamma - \beta})`.

The constant $`M` is the one for which the inductive step closes exactly:
$`\tau^{\gamma} M + 1 = \tau^{\beta} M`. -/
private theorem le_rpow_mul_add_mul_rpow_of_forall_le {φ : ℝ → ℝ} {τ β γ R B r : ℝ}
    (hτ0 : 0 < τ) (hτ1 : τ < 1) (hβγ : β < γ) (hB : 0 ≤ B)
    (hstep : ∀ s ∈ Ioc 0 R, φ (τ * s) ≤ τ ^ γ * φ s + B * s ^ β) (hr : r ∈ Ioc 0 R)
    (k : ℕ) :
    φ (τ ^ k * r) ≤
      (τ ^ k) ^ γ * φ r + τ ^ (-β) / (1 - τ ^ (γ - β)) * B * (τ ^ k * r) ^ β := by
  have hq1 : τ ^ (γ - β) < 1 := Real.rpow_lt_one hτ0.le hτ1 (sub_pos.2 hβγ)
  have hM : 0 ≤ τ ^ (-β) / (1 - τ ^ (γ - β)) := div_nonneg (by positivity) (by linarith)
  induction k with
  | zero => simpa using mul_nonneg (mul_nonneg hM hB) (Real.rpow_nonneg hr.1.le _)
  | succ k ih =>
    have hs : τ ^ k * r ∈ Ioc 0 R :=
      ⟨mul_pos (pow_pos hτ0 k) hr.1,
        (mul_le_of_le_one_left hr.1.le (pow_le_one₀ hτ0.le hτ1.le)).trans hr.2⟩
    have hk : (0 : ℝ) ≤ τ ^ k := by positivity
    have hkr : 0 ≤ τ ^ k * r := hs.1.le
    -- The exponents of `τ` produced by the step: `τ^γ τ^{-β} = τ^{γ - β}` and
    -- `τ^{-β} τ^β = 1`.
    have hγβ : τ ^ γ * τ ^ (-β) = τ ^ (γ - β) := by
      rw [← Real.rpow_add hτ0, sub_eq_add_neg]
    have hββ : τ ^ (-β) * τ ^ β = 1 := by
      rw [← Real.rpow_add hτ0, neg_add_cancel, Real.rpow_zero]
    have hne : 1 - τ ^ (γ - β) ≠ 0 := by linarith
    calc φ (τ ^ (k + 1) * r) = φ (τ * (τ ^ k * r)) := by rw [pow_succ', mul_assoc]
      _ ≤ τ ^ γ * φ (τ ^ k * r) + B * (τ ^ k * r) ^ β := hstep _ hs
      _ ≤ τ ^ γ * ((τ ^ k) ^ γ * φ r +
            τ ^ (-β) / (1 - τ ^ (γ - β)) * B * (τ ^ k * r) ^ β) +
            B * (τ ^ k * r) ^ β := by gcongr
      _ = (τ ^ (k + 1)) ^ γ * φ r +
            τ ^ (-β) / (1 - τ ^ (γ - β)) * B * (τ ^ (k + 1) * r) ^ β := by
        rw [pow_succ', mul_assoc τ, Real.mul_rpow hτ0.le hk, Real.mul_rpow hτ0.le hkr]
        field_simp
        linear_combination (B * (τ ^ k * r) ^ β) * (hγβ - hββ)

/-- *The iteration lemma.* Let $`A \ge 0` and $`\beta < \alpha`, and let $`\gamma < \alpha`. There
are $`\varepsilon_0 > 0` and $`C > 0`, depending only on {lean}`A`, {lean}`α`, {lean}`β` and
{lean}`γ`, such that the following holds. Let $`\varphi` be nonnegative and nondecreasing on
$`(0, R]`, let $`B \ge 0` and $`\varepsilon \le \varepsilon_0`, and suppose that

$`\varphi \rho \le A ((\rho / r)^{\alpha} + \varepsilon) \varphi r + B r^{\beta}` whenever
$`0 < \rho \le r \le R`.

Then

$`\varphi \rho \le C ((\rho / r)^{\gamma} \varphi r + B \rho^{\beta})` whenever
$`0 < \rho \le r \le R`.

With $`\gamma = \beta` this is the form
$`\varphi \rho \le C ((\rho / r)^{\beta} \varphi r + B \rho^{\beta})` of the references. -/
theorem exists_le_mul_div_rpow_mul_add_mul_rpow_of_le_mul_add {A α β γ : ℝ} (hA : 0 ≤ A)
    (hβ : β < α) (hγ : γ < α) :
    ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 < C ∧ ∀ {φ : ℝ → ℝ} {R B ε : ℝ}, 0 ≤ B → ε ≤ ε₀ →
      MonotoneOn φ (Ioc 0 R) → (∀ r ∈ Ioc 0 R, 0 ≤ φ r) →
      (∀ ρ r, 0 < ρ → ρ ≤ r → r ≤ R → φ ρ ≤ A * ((ρ / r) ^ α + ε) * φ r + B * r ^ β) →
      ∀ ρ r, 0 < ρ → ρ ≤ r → r ≤ R → φ ρ ≤ C * ((ρ / r) ^ γ * φ r + B * ρ ^ β) := by
  -- Proof sketch: fix a ratio `τ ∈ (0, 1)` with `2 A τ^α ≤ τ^γ'` for an exponent `γ'` strictly
  -- between `max β γ` and `α`, and take `ε₀ = τ^α`. Then `φ (τ s) ≤ τ^γ' φ s + B s^β`, and
  -- iterating this along the radii `τᵏ r` bounds `φ (τᵏ r)` by `τ^{kγ'} φ r` plus a geometric
  -- series in `τ^{γ' - β} < 1`. An arbitrary `ρ` lies between two consecutive radii.
  -- The working exponent `γ'` lies strictly between `max β γ` and `α`.
  obtain ⟨γ', hγ', hγ'α⟩ := exists_between (max_lt hβ hγ)
  obtain ⟨hβγ', hγγ'⟩ := max_lt_iff.1 hγ'
  replace hγ'α : 0 < α - γ' := sub_pos.2 hγ'α
  -- The ratio `τ` satisfies `τ^{α - γ'} = (2A + 2)⁻¹`, so that `2 A τ^α ≤ τ^γ'`.
  set τ : ℝ := (2 * A + 2) ^ (-(α - γ')⁻¹)
  have hτ0 : 0 < τ := by positivity
  have hτ1 : τ < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (neg_lt_zero.2 (inv_pos.2 hγ'α))
  have hτA : 2 * A * τ ^ α ≤ τ ^ γ' := by
    have hτα : τ ^ (α - γ') = (2 * A + 2)⁻¹ := by
      rw [← Real.rpow_mul (by positivity), neg_mul, inv_mul_cancel₀ hγ'α.ne', Real.rpow_neg_one]
    rw [← sub_add_cancel α γ', Real.rpow_add hτ0, hτα, ← mul_assoc]
    exact mul_le_of_le_one_left (by positivity) (by field_simp; linarith)
  set M := τ ^ (-β) / (1 - τ ^ (γ' - β))
  have hM : 0 ≤ M := div_nonneg (by positivity)
    (by linarith [Real.rpow_lt_one hτ0.le hτ1 (sub_pos.2 hβγ')])
  set c₁ := max 1 (τ ^ (-γ'))
  set c₂ := max 1 (τ ^ (-β))
  refine ⟨τ ^ α, max c₁ (M * c₂), by positivity, lt_max_of_lt_left (lt_max_of_lt_left one_pos),
    ?_⟩
  intro φ R B ε hB hε hmono hφ0 hφ ρ r hρ hρr hrR
  have hr : 0 < r := hρ.trans_le hρr
  -- One step: `φ (τ s) ≤ τ^γ' φ s + B s^β`, since `A (τ^α + ε) ≤ 2 A τ^α ≤ τ^γ'`.
  have hstep : ∀ s ∈ Ioc 0 R, φ (τ * s) ≤ τ ^ γ' * φ s + B * s ^ β := by
    intro s hs
    have h := hφ (τ * s) s (by have := hs.1; positivity)
      (mul_le_of_le_one_left hs.1.le hτ1.le) hs.2
    rw [mul_div_cancel_right₀ τ hs.1.ne'] at h
    refine h.trans (add_le_add_left (mul_le_mul_of_nonneg_right ?_ (hφ0 s hs)) _)
    calc A * (τ ^ α + ε) ≤ A * (τ ^ α + τ ^ α) := by gcongr
      _ = 2 * A * τ ^ α := by ring
      _ ≤ τ ^ γ' := hτA
  -- Choose `k` with `τᵏ⁺¹ < ρ / r ≤ τᵏ`.
  obtain ⟨k, hk1, hk2⟩ := exists_nat_pow_near_of_lt_one (div_pos hρ hr)
    ((div_le_one hr).2 hρr) hτ0 hτ1
  have hρk : ρ ≤ τ ^ k * r := (div_le_iff₀ hr).1 hk2
  have hρk' : τ * (τ ^ k * r) ≤ ρ := by
    rw [← mul_assoc, ← pow_succ']
    exact ((lt_div_iff₀ hr).1 hk1).le
  -- Between two consecutive radii, a power changes by at most a factor `max 1 τ^{-s}`.
  have hcmp : ∀ {x y s : ℝ}, 0 < x → x ≤ y → τ * y ≤ x → y ^ s ≤ max 1 (τ ^ (-s)) * x ^ s := by
    intro x y s hx hxy hτy
    rcases le_total 0 s with hs | hs
    · calc y ^ s ≤ (τ⁻¹ * x) ^ s :=
            Real.rpow_le_rpow (hx.le.trans hxy) ((le_inv_mul_iff₀ hτ0).2 hτy) hs
        _ = τ ^ (-s) * x ^ s := by
            rw [Real.mul_rpow (by positivity) hx.le, Real.inv_rpow hτ0.le, Real.rpow_neg hτ0.le]
        _ ≤ _ := by gcongr; exact le_max_right _ _
    · calc y ^ s ≤ x ^ s := Real.rpow_le_rpow_of_nonpos hx hxy hs
        _ ≤ _ := le_mul_of_one_le_left (by positivity) (le_max_left _ _)
  have h1 : (τ ^ k) ^ γ' ≤ c₁ * (ρ / r) ^ γ := by
    refine (hcmp (div_pos hρ hr) hk2 (by rw [← pow_succ']; exact hk1.le)).trans ?_
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge (div_pos hρ hr) ((div_le_one hr).2 hρr) hγγ'.le)
      (by positivity)
  have h2 : (τ ^ k * r) ^ β ≤ c₂ * ρ ^ β := hcmp hρ hρk hρk'
  have hφr : 0 ≤ φ r := hφ0 r ⟨hr, hrR⟩
  calc φ ρ ≤ φ (τ ^ k * r) :=
        hmono ⟨hρ, hρr.trans hrR⟩ ⟨hρ.trans_le hρk, (mul_le_of_le_one_left hr.le
          (pow_le_one₀ hτ0.le hτ1.le)).trans hrR⟩ hρk
    _ ≤ (τ ^ k) ^ γ' * φ r + M * B * (τ ^ k * r) ^ β :=
        le_rpow_mul_add_mul_rpow_of_forall_le hτ0 hτ1 hβγ' hB hstep ⟨hr, hrR⟩ k
    _ ≤ c₁ * (ρ / r) ^ γ * φ r + M * B * (c₂ * ρ ^ β) := by gcongr
    _ = c₁ * ((ρ / r) ^ γ * φ r) + M * c₂ * (B * ρ ^ β) := by ring
    _ ≤ max c₁ (M * c₂) * ((ρ / r) ^ γ * φ r) + max c₁ (M * c₂) * (B * ρ ^ β) := by
        gcongr
        exacts [le_max_left _ _, le_max_right _ _]
    _ = _ := by ring

/-- The real-number bookkeeping at the end of the proof of the interior oscillation estimate: from
the iterated bound $`\varphi s \le C_1 ((s / R_1)^{\beta} \varphi R_1 + B s^{\beta})` and
$`\varphi R_1 \le 2 M_0`, with $`R_1 = R / 2`, $`M_0 = D (Q + R^{\gamma} F)` and
$`B = K F R_1^{\gamma - \beta}`, one gets
$`\varphi s \le C_1 2^{\beta} (2 D + K) (s / R)^{\beta} (Q + R^{\gamma} F)`. -/
private theorem oscillation_decay_bound_aux {C₁ K D β γ s R R₁ F Q M₀ B φs φR₁ : ℝ} (hs : 0 < s)
    (hR : 0 < R) (hR₁def : R₁ = R / 2) (hγ : 0 < γ) (hK : 0 ≤ K) (hD : 0 ≤ D) (hF : 0 ≤ F)
    (hQ : 0 ≤ Q) (hC₁ : 0 ≤ C₁) (hfin : φs ≤ C₁ * ((s / R₁) ^ β * φR₁ + B * s ^ β))
    (hφR₁ : φR₁ ≤ 2 * M₀) (hM₀def : M₀ = D * (Q + R ^ γ * F)) (hBdef : B = K * F * R₁ ^ (γ - β)) :
    φs ≤ C₁ * 2 ^ β * (2 * D + K) * (s / R) ^ β * (Q + R ^ γ * F) := by
  have hR₁ : 0 < R₁ := hR₁def ▸ half_pos hR
  have hsβ : B * s ^ β = K * F * R₁ ^ γ * (s / R₁) ^ β := by
    rw [hBdef, Real.div_rpow hs.le hR₁.le, Real.rpow_sub hR₁]
    field_simp
  have hR₁γ : R₁ ^ γ ≤ R ^ γ := Real.rpow_le_rpow hR₁.le (hR₁def ▸ half_le_self hR.le) hγ.le
  have hsR₁ : (s / R₁) ^ β = 2 ^ β * (s / R) ^ β := by
    rw [← Real.mul_rpow (by norm_num) (by positivity), hR₁def]
    congr 1
    field_simp
  have _ : 0 ≤ M₀ := by rw [hM₀def]; positivity
  calc φs ≤ C₁ * ((s / R₁) ^ β * φR₁ + B * s ^ β) := hfin
    _ ≤ C₁ * ((s / R₁) ^ β * (2 * M₀) + K * F * R ^ γ * (s / R₁) ^ β) := by
        rw [hsβ]
        gcongr
    _ = C₁ * 2 ^ β * (s / R) ^ β * (2 * D * (Q + R ^ γ * F) + K * (R ^ γ * F)) := by
        rw [hsR₁, hM₀def]
        ring
    _ ≤ C₁ * 2 ^ β * (s / R) ^ β * ((2 * D + K) * (Q + R ^ γ * F)) := by
        gcongr
        nlinarith only [mul_nonneg hK hQ]
    _ = _ := by ring

/-- The iteration step of the interior oscillation estimate, as a statement about the essential
oscillation $`\varphi` alone. Let $`0 < \beta < \alpha_0` with $`\beta \le \gamma`. If
$`\varphi s \le C_0 (s/\rho)^{\alpha}_0 \varphi \rho + K \rho^{\gamma} F` for
$`s \le \rho \le R / 2`, with $`\varphi` nonnegative and monotone on $`(0, R/2]` and
$`\varphi(R / 2) \le 2 D (Q + R^{\gamma} F)`, then
$`\varphi s \le C (s / R)^{\beta} (Q + R^{\gamma} F)` for $`s \le R / 2`, where $`C > 0` depends
only on {lean}`α₀`, {lean}`C₀`, {lean}`K`, {lean}`D`, {lean}`γ` and {lean}`β`. So the decay rate
{lean}`α₀` of the comparison step is lost only by an arbitrarily small amount, and not at all below
the datum exponent {lean}`γ`. -/
theorem exists_le_mul_rpow_of_essOsc_step {α₀ C₀ K D γ β : ℝ} (hC₀ : 0 ≤ C₀) (hK : 0 ≤ K)
    (hD : 0 ≤ D) (hβ : 0 < β) (hβα : β < α₀) (hβγ : β ≤ γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {φ : ℝ → ℝ} {R s Q F : ℝ}, 0 < s → s ≤ R / 2 →
      0 ≤ Q → 0 ≤ F → MonotoneOn φ (Ioc 0 (R / 2)) → (∀ ρ ∈ Ioc 0 (R / 2), 0 ≤ φ ρ) →
      φ (R / 2) ≤ 2 * (D * (Q + R ^ γ * F)) →
      (∀ s ρ, 0 < s → s ≤ ρ → ρ ≤ R / 2 → φ s ≤ C₀ * (s / ρ) ^ α₀ * φ ρ + K * ρ ^ γ * F) →
      φ s ≤ C * (s / R) ^ β * (Q + R ^ γ * F) := by
  have hγ : 0 < γ := hβ.trans_le hβγ
  obtain ⟨ε₀, C₁, hε₀, hC₁, hiter⟩ :=
    exists_le_mul_div_rpow_mul_add_mul_rpow_of_le_mul_add hC₀ hβα hβα
  refine ⟨max 1 (C₁ * 2 ^ β * (2 * D + K)), by positivity, ?_⟩
  intro φ R s Q F hs hsR hQ hF hmono hφ0 hφR₁ hstep
  have hR : 0 < R := by linarith only [hs, hsR]
  have hB : 0 ≤ K * F * (R / 2) ^ (γ - β) := by positivity
  have hfin := hiter hB hε₀.le hmono hφ0 (fun s ρ hs hsρ hρ => (hstep s ρ hs hsρ hρ).trans <| by
      have := hs.trans_le hsρ
      have := Real.rpow_le_rpow_sub_mul_rpow this (Real.rpow_le_rpow this.le hρ (sub_nonneg.2 hβγ))
      calc _ ≤ C₀ * (s / ρ) ^ α₀ * φ ρ + K * ((R / 2) ^ (γ - β) * ρ ^ β) * F := by gcongr
        _ = _ := by ring) s (R / 2) hs hsR le_rfl
  refine (oscillation_decay_bound_aux hs hR rfl hγ hK hD hF hQ hC₁.le hfin hφR₁ rfl rfl).trans ?_
  gcongr
  exact le_max_right _ _

/-- One step of a geometric iteration with an additive datum term multiplies the bound by any
$`q > q_1`: if $`1 - \delta \le q_1` with $`0 \le q_1 < q` and the datum term {lean}`A` is at most
$`q_1^j E`, then with $`X = M + E / (q - q_1)`, $`(1 - \delta) q^j X + A \le q^{j+1} X`. -/
theorem one_sub_mul_pow_mul_add_le_pow_succ_mul {δ q₁ q M E A : ℝ} (j : ℕ)
    (hq₁δ : 1 - δ ≤ q₁) (hq₁0 : 0 ≤ q₁) (hq₁q : q₁ < q) (hM : 0 ≤ M) (hE : 0 ≤ E)
    (hA : A ≤ q₁ ^ j * E) :
    (1 - δ) * (q ^ j * (M + E / (q - q₁))) + A ≤ q ^ (j + 1) * (M + E / (q - q₁)) := by
  have hqq : 0 < q - q₁ := sub_pos.2 hq₁q
  have hq : 0 ≤ q ^ j := pow_nonneg (hq₁0.trans hq₁q.le) j
  set X : ℝ := M + E / (q - q₁)
  have hX : 0 ≤ X := by positivity
  -- `q₁ X + E ≤ q X`, since `(q - q₁) X ≥ E`.
  have hkey : q₁ * X + E ≤ q * X := by
    have : E ≤ (q - q₁) * X := by
      rw [mul_add, mul_div_cancel₀ _ hqq.ne']
      nlinarith
    linarith
  have hq₁q : q₁ ^ j ≤ q ^ j := pow_le_pow_left₀ hq₁0 hq₁q.le j
  calc (1 - δ) * (q ^ j * X) + A ≤ q₁ * (q ^ j * X) + q ^ j * E :=
        add_le_add (mul_le_mul_of_nonneg_right hq₁δ (mul_nonneg hq hX))
          (hA.trans (mul_le_mul_of_nonneg_right hq₁q hE))
    _ = q ^ j * (q₁ * X + E) := by ring
    _ ≤ q ^ j * (q * X) := mul_le_mul_of_nonneg_left hkey hq
    _ = q ^ (j + 1) * X := by ring

/-- A datum term along the radii $`R / b^j` decays geometrically: if $`b^{-\gamma} \le q`, then
$`(R / b^j)^{\gamma} \le R^{\gamma} q^j`. -/
theorem div_pow_rpow_le_rpow_mul_pow {R b γ q : ℝ} (hR : 0 ≤ R) (hb : 0 < b) (hq : (b ^ γ)⁻¹ ≤ q)
    (j : ℕ) :
    (R / b ^ j) ^ γ ≤ R ^ γ * q ^ j := by
  calc (R / b ^ j) ^ γ = R ^ γ * ((b ^ γ)⁻¹) ^ j := by
        rw [Real.div_rpow hR (by positivity), ← Real.rpow_pow_comm hb.le, inv_pow,
          div_eq_mul_inv]
    _ ≤ R ^ γ * q ^ j := by gcongr

/-- Passing from the radii $`R / b^k` to arbitrary radii: if $`R / \rho \le b^k` with $`b > 1` and
$`0 < q \le 1`, then $`q^k \le (\rho / R)^{\alpha}` for $`\alpha = \log_b (1 / q) \ge 0`. -/
theorem pow_le_div_rpow_logb {b q ρ R : ℝ} {k : ℕ} (hb : 1 < b) (hq0 : 0 < q) (hq1 : q ≤ 1)
    (hρ : 0 < ρ) (hR : 0 < R) (hk : R / ρ ≤ b ^ k) :
    q ^ k ≤ (ρ / R) ^ Real.logb b q⁻¹ := by
  have hb0 : 0 < b := one_pos.trans hb
  set α : ℝ := Real.logb b q⁻¹
  have hbα : (b ^ k) ^ α = q⁻¹ ^ k := by
    rw [← Real.rpow_pow_comm hb0.le, Real.rpow_logb hb0 hb.ne' (inv_pos.2 hq0)]
  have hle : (b ^ k)⁻¹ ≤ ρ / R := by
    rw [inv_le_comm₀ (by positivity) (by positivity), inv_div]
    exact hk
  have hα : 0 ≤ α := Real.logb_nonneg hb ((one_le_inv₀ hq0).2 hq1)
  calc q ^ k = ((b ^ k) ^ α)⁻¹ := by rw [hbα, inv_pow, inv_inv]
    _ = ((b ^ k)⁻¹) ^ α := (Real.inv_rpow (by positivity) _).symm
    _ ≤ (ρ / R) ^ α := Real.rpow_le_rpow (by positivity) hle hα

/-- The ratio of a geometric decay with exponent {lean}`α`: if $`b > 1`, $`1 - \delta > 0`,
{lean}`α` lies below $`\log_b (1 / (1 - \delta))` and $`\alpha < \gamma`, then $`b^{-\alpha}` lies
strictly above both the factor $`1 - \delta` and $`b^{-\gamma}`. -/
theorem max_one_sub_inv_rpow_lt_inv_rpow {b δ α γ : ℝ} (hb : 1 < b) (hδ : 0 < 1 - δ)
    (hαδ : α < Real.logb b (1 - δ)⁻¹) (hαγ : α < γ) :
    max (1 - δ) (b ^ γ)⁻¹ < (b ^ α)⁻¹ :=
  max_lt ((lt_inv_comm₀ hδ (by positivity)).2
      ((Real.lt_logb_iff_rpow_lt hb (inv_pos.2 hδ)).1 hαδ))
    ((inv_lt_inv₀ (by positivity) (by positivity)).2 (Real.rpow_lt_rpow_of_exponent_lt hb hαγ))

end TauCeti
