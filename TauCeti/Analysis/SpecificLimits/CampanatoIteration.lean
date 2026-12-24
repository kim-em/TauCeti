/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.SpecialFunctions.Pow.Bounds
import TauCeti.Analysis.SpecialFunctions.Pow.Scaling
import TauCeti.Analysis.SpecificLimits.DecayIteration
import scripts.DocRoles

set_option doc.verso true

/-!
# The two decay steps of Campanato's perturbation argument

In the Campanato approach to the Schauder estimates for an equation with $`\alpha`-Hölder
coefficients, a solution is compared on each ball $`B_r` of radius $`r \le R` with the solution of
the problem whose coefficients are frozen at the centre. For a quantity $`\varphi r`, such as
$`\int_{B_r} \|\nabla u\|^2` or the square mean oscillation
$`\int_{B_r} \|\nabla u - (\nabla u)_{B_r}\|^2`, this gives an inequality

$`\varphi \rho \le A (\rho / r)^{\delta} \varphi r + A (r^{2\alpha} K^2 \Phi r + D r)` whenever
$`0 < \rho \le r`,

where $`\delta` is the decay exponent of the frozen problem, $`\Phi r = \int_{B_r} \|\nabla u\|^2`,
$`K` is the Hölder constant of the coefficients divided by the ellipticity constant, and $`D r`
collects the data. Two applications of the iteration lemma
{name}`TauCeti.exists_le_mul_div_rpow_mul_add_mul_rpow_of_le_mul_add` turn such inequalities into
decay estimates, provided that $`K R^{\alpha} \le M` and the data decay like
$`D r \le V (r / R)^{\kappa}`:

* *Morrey decay* ({forward}`TauCeti.exists_le_mul_mul_div_rpow_of_le_mul_div_rpow_mul_add`): for
  $`\varphi = \Phi` with $`\delta = d`, the bound $`\Phi R \le V` and $`\kappa = d - \gamma`,
  $`\gamma > 0`, there is $`\theta \in (0, 1]`, depending only on $`A`, $`\alpha`, $`\gamma`, $`d`
  and $`M`, with $`\Phi \rho \le C V (\rho / R)^{d-\gamma}` for $`\rho \le \theta R`. On balls of
  radius at most $`\theta R` the coefficient term is a small perturbation of the decay factor.
* *Campanato decay*
  ({forward}`TauCeti.exists_le_mul_mul_div_rpow_of_le_mul_div_rpow_mul_add_of_le_mul_mul_div_rpow`):
  for any $`\delta` (in the applications $`\delta = d + 2`) and a known Morrey bound
  $`\Phi t \le L V (t / R)^{\beta}` on $`(0, \theta R]`, the coefficient term is an inhomogeneity of
  order $`(r / R)^{2\alpha+\beta}`, and $`\varphi \rho \le C V (\rho / R)^{\tau}` for
  $`\rho \le \theta R` and every $`\tau < \delta` with $`\tau \le 2\alpha + \beta` and
  $`\tau \le \kappa`.

The Morrey step alone only reaches exponents $`d - \gamma` with $`\gamma > 0`. Combined with the
bounded-averages step
{name (scope := "TauCeti.MeasureTheory.Function.Campanato")}`TauCeti.MeasureTheory.exists_setIntegral_ball_inter_norm_sq_le_mul_div_pow`
(Campanato decay with exponent $`d + \gamma` keeps the averages bounded, hence gives Morrey decay
with the full exponent $`d`), the two steps raise the decay exponent of the mean oscillation to
$`d + 2\gamma` through the chain: Morrey $`d - \gamma`, Campanato $`d + \gamma`, Morrey $`d`,
Campanato $`d + 2\gamma`. This works for every $`\gamma \le \alpha` with $`\gamma < 1`, since the
Campanato step needs $`\tau < \delta = d + 2`; so for $`\alpha < 1` it reaches $`d + 2\alpha`.
Campanato's characterization turns this into the Hölder continuity of $`\nabla u` with exponent
$`\gamma`. The steps only use the inequalities above, so they serve the comparison on balls in the
interior as well as the comparison on half-balls centred on a flat boundary.

## References

* M. Giaquinta, L. Martinazzi, *An Introduction to the Regularity Theory for Elliptic Systems,
  Harmonic Maps and Minimal Graphs*, 2nd ed., Chapter 5 (Schauder estimates for equations with
  variable coefficients).
* Q. Han, F. Lin, _Elliptic Partial Differential Equations_, Chapter 3.
-/

public section

namespace TauCeti

open Set

/-- One step of the Morrey decay. For $`r \le \theta R`, the coefficient term
$`A r^{2\alpha} K^2 \Phi_r` of the comparison estimate is a perturbation
$`A \theta^{2\alpha} M^2 \Phi_r` of the decay factor, and the data term $`A D_r` is an inhomogeneity
$`A V R^{-\beta} r^{\beta}`, for every $`\beta \le \kappa`, when $`K R^{\alpha} \le M` and
$`D_r \le V (r / R)^{\kappa}`. -/
private theorem le_mul_add_mul_rpow_of_le_of_mul_rpow_le {A θ M K R V r q φρ Φr Dr α κ β : ℝ}
    (hA : 0 ≤ A) (hr : 0 < r) (hR : 0 < R) (hrθ : r ≤ θ * R) (hrR : r ≤ R) (hα : 0 ≤ α)
    (hK : 0 ≤ K) (hM : K * R ^ α ≤ M) (hD : Dr ≤ V * (r / R) ^ κ) (hV0 : 0 ≤ V) (hΦr : 0 ≤ Φr)
    (hβ : β ≤ κ) (h1 : φρ ≤ A * q * Φr + A * (r ^ (2 * α) * K ^ 2 * Φr + Dr)) :
    φρ ≤ A * (q + θ ^ (2 * α) * M ^ 2) * Φr + A * V * R ^ (-β) * r ^ β := by
  have hrθR : (r / R) ^ (2 * α) ≤ θ ^ (2 * α) :=
    Real.rpow_le_rpow (by positivity) ((div_le_iff₀ hR).2 hrθ) (by positivity)
  have k1 : r ^ (2 * α) * K ^ 2 * Φr ≤ θ ^ (2 * α) * M ^ 2 * Φr :=
    mul_le_mul_of_nonneg_right ((Real.rpow_mul_sq_le hr hR hK hM).trans
      (mul_le_mul_of_nonneg_right hrθR (sq_nonneg M))) hΦr
  have k2 : Dr ≤ V * R ^ (-β) * r ^ β := by
    refine hD.trans ?_
    rw [mul_assoc, ← Real.div_rpow_eq_rpow_neg_mul_rpow hr.le hR]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge (div_pos hr hR)
      ((div_le_one₀ hR).2 hrR) hβ) hV0
  calc φρ ≤ A * q * Φr + A * (r ^ (2 * α) * K ^ 2 * Φr + Dr) := h1
    _ ≤ A * q * Φr + A * (θ ^ (2 * α) * M ^ 2 * Φr + V * R ^ (-β) * r ^ β) := by gcongr
    _ = _ := by ring

/-- *Morrey decay from a perturbed comparison.* Let $`\alpha > 0`, $`\gamma > 0` and $`A \ge 0`.
There are $`\theta \in (0, 1]` and $`C \ge 0`, depending only on {lean}`A`, {lean}`α`, {lean}`γ`,
{lean}`d` and {lean}`M`, such that the following holds. Let $`\Phi` be nonnegative and nondecreasing
on $`(0, R]` with $`\Phi R \le V`, let $`K \ge 0` with $`K R^{\alpha} \le M`, and let
$`D r \le V (r / R)^{d-\gamma}` for $`0 < r \le R`. If

$`\Phi \rho \le A (\rho / r)^d \Phi r + A (r^{2\alpha} K^2 \Phi r + D r)` whenever
$`0 < \rho \le r \le R`,

then $`\Phi \rho \le C V (\rho / R)^{d-\gamma}` for $`0 < \rho \le \theta R`. -/
theorem exists_le_mul_mul_div_rpow_of_le_mul_div_rpow_mul_add {A α γ d M : ℝ} (hA : 0 ≤ A)
    (hα : 0 < α) (hγ : 0 < γ) :
    ∃ θ C : ℝ, 0 < θ ∧ θ ≤ 1 ∧ 0 ≤ C ∧ ∀ {Φ D : ℝ → ℝ} {K R V : ℝ}, 0 < R → 0 ≤ K →
      K * R ^ α ≤ M → MonotoneOn Φ (Ioc 0 R) → (∀ r ∈ Ioc 0 R, 0 ≤ Φ r) → Φ R ≤ V →
      (∀ r, 0 < r → r ≤ R → D r ≤ V * (r / R) ^ (d - γ)) →
      (∀ ρ r, 0 < ρ → ρ ≤ r → r ≤ R →
        Φ ρ ≤ A * (ρ / r) ^ d * Φ r + A * (r ^ (2 * α) * K ^ 2 * Φ r + D r)) →
      ∀ ρ, 0 < ρ → ρ ≤ θ * R → Φ ρ ≤ C * V * (ρ / R) ^ (d - γ) := by
  obtain ⟨ε₀, C₀, hε₀, hC₀, hit⟩ :=
    exists_le_mul_div_rpow_mul_add_mul_rpow_of_le_mul_add hA (sub_lt_self d hγ)
      (sub_lt_self d hγ)
  obtain ⟨θ, hθ, hθ1, hε⟩ := Real.exists_pos_le_one_mul_rpow_le (M ^ 2)
    (by positivity : (0 : ℝ) < 2 * α) hε₀
  refine ⟨θ, C₀ * (θ ^ (-(d - γ)) + A), hθ, hθ1, by positivity, ?_⟩
  intro Φ D K R V hR hK hM hmono hΦ0 hΦR hD hcomp ρ hρ hρθ
  have hθR : θ * R ≤ R := mul_le_of_le_one_left hR.le hθ1
  have hV0 : 0 ≤ V := (hΦ0 R ⟨hR, le_rfl⟩).trans hΦR
  -- One step of the decay: `Φ(ρ) ≤ A ((ρ / r)^d + θ^{2α} M²) Φ(r) + B r^{d-γ}` for
  -- `ρ ≤ r ≤ θ R`.
  have hstep : ∀ ρ r, 0 < ρ → ρ ≤ r → r ≤ θ * R →
      Φ ρ ≤ A * ((ρ / r) ^ d + θ ^ (2 * α) * M ^ 2) * Φ r + A * V * R ^ (-(d - γ)) * r ^ (d - γ) :=
    fun ρ r hρ hρr hrθ => le_mul_add_mul_rpow_of_le_of_mul_rpow_le hA (hρ.trans_le hρr) hR hrθ
      (hrθ.trans hθR) hα.le hK hM (hD r (hρ.trans_le hρr) (hrθ.trans hθR)) hV0
      (hΦ0 r ⟨hρ.trans_le hρr, hrθ.trans hθR⟩) le_rfl
      ((hcomp ρ r hρ hρr (hrθ.trans hθR)).trans_eq (by ring))
  have hit' := hit (φ := Φ) (R := θ * R) (B := A * V * R ^ (-(d - γ))) (by positivity)
    (by rwa [mul_comm]) (hmono.mono (Ioc_subset_Ioc_right hθR))
    (fun t ht => hΦ0 t ⟨ht.1, ht.2.trans hθR⟩) hstep ρ (θ * R) hρ hρθ le_rfl
  have hΦθR : Φ (θ * R) ≤ V :=
    (hmono ⟨by positivity, hθR⟩ ⟨hR, le_rfl⟩ hθR).trans hΦR
  refine hit'.trans ?_
  rw [Real.div_mul_rpow_eq hρ.le hθ hR]
  calc C₀ * (θ ^ (-(d - γ)) * (ρ / R) ^ (d - γ) * Φ (θ * R) +
        A * V * R ^ (-(d - γ)) * ρ ^ (d - γ))
      ≤ C₀ * (θ ^ (-(d - γ)) * (ρ / R) ^ (d - γ) * V + A * V * R ^ (-(d - γ)) * ρ ^ (d - γ)) := by
        gcongr
    _ = C₀ * (θ ^ (-(d - γ)) + A) * V * (ρ / R) ^ (d - γ) := by
        rw [Real.div_rpow_eq_rpow_neg_mul_rpow hρ.le hR]; ring

/-- One step of the Campanato decay. If $`\Phi_r \le L V (r / R)^{\beta}`, then the coefficient and
data terms $`A (r^{2\alpha} K^2 \Phi_r + D_r)` of the comparison estimate are at most
$`A (M^2 L + 1) V R^{-\tau} r^{\tau}` for every $`\tau \le 2\alpha + \beta` with $`\tau \le \kappa`,
when $`K R^{\alpha} \le M` and $`D_r \le V (r / R)^{\kappa}`. -/
private theorem le_mul_add_mul_rpow_of_le_of_le_mul_rpow
    {A M K R V r q φρ φr Φr Dr L α κ β τ : ℝ} (hA : 0 ≤ A) (hr : 0 < r) (hR : 0 < R)
    (hrR : r ≤ R) (hK : 0 ≤ K) (hM : K * R ^ α ≤ M) (hD : Dr ≤ V * (r / R) ^ κ) (hV0 : 0 ≤ V)
    (hΦr0 : 0 ≤ Φr) (hΦr : Φr ≤ L * V * (r / R) ^ β) (hτβ : τ ≤ 2 * α + β) (hτκ : τ ≤ κ)
    (h1 : φρ ≤ A * q * φr + A * (r ^ (2 * α) * K ^ 2 * Φr + Dr)) :
    φρ ≤ A * (q + 0) * φr + A * (M ^ 2 * L + 1) * V * R ^ (-τ) * r ^ τ := by
  have hq : (r / R) ^ τ = R ^ (-τ) * r ^ τ :=
    Real.div_rpow_eq_rpow_neg_mul_rpow hr.le hR
  have hrR1 : r / R ≤ 1 := (div_le_one₀ hR).2 hrR
  have hLV : 0 ≤ L * V :=
    (mul_nonneg_iff_of_pos_right (Real.rpow_pos_of_pos (div_pos hr hR) β)).1 (hΦr0.trans hΦr)
  have k1 : r ^ (2 * α) * K ^ 2 * Φr ≤ M ^ 2 * L * V * (R ^ (-τ) * r ^ τ) := by
    calc _ ≤ (r / R) ^ (2 * α) * M ^ 2 * (L * V * (r / R) ^ β) :=
          mul_le_mul (Real.rpow_mul_sq_le hr hR hK hM) hΦr hΦr0 (by positivity)
      _ = M ^ 2 * (L * V) * (r / R) ^ (2 * α + β) := by
          rw [Real.rpow_add (div_pos hr hR)]; ring
      _ ≤ M ^ 2 * (L * V) * (r / R) ^ τ :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_ge (div_pos hr hR) hrR1 hτβ) (by positivity)
      _ = _ := by rw [hq]; ring
  have k2 : Dr ≤ V * (R ^ (-τ) * r ^ τ) := by
    refine hD.trans ?_
    rw [← hq]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge (div_pos hr hR) hrR1 hτκ)
      hV0
  calc φρ ≤ A * q * φr + A * (r ^ (2 * α) * K ^ 2 * Φr + Dr) := h1
    _ ≤ A * q * φr + A * (M ^ 2 * L * V * (R ^ (-τ) * r ^ τ) + V * (R ^ (-τ) * r ^ τ)) := by
        gcongr
    _ = _ := by ring

/-- *Campanato decay from a perturbed comparison and a Morrey bound.* Let $`A \ge 0`,
$`\theta \in (0, 1]` and $`\tau < \delta` with $`\tau \le 2\alpha + \beta` and $`\tau \le \kappa`.
There is $`C \ge 0`, depending only on {lean}`A`, {lean}`θ`, {lean}`τ`, {lean}`δ`, {lean}`M` and
{lean}`L`, such that the following holds. Let $`\varphi` be nonnegative and nondecreasing on
$`(0, \theta R]` with $`\varphi(\theta R) \le V`, let $`\Phi` be nonnegative on $`(0, \theta R]`
with the Morrey bound $`\Phi t \le L V (t / R)^{\beta}` there, let $`K \ge 0` with
$`K R^{\alpha} \le M`, and let $`D r \le V (r / R)^{\kappa}` for $`0 < r \le \theta R`. If

$`\varphi \rho \le A (\rho / r)^{\delta} \varphi r + A (r^{2\alpha} K^2 \Phi r + D r)` whenever
$`0 < \rho \le r \le \theta R`,

then $`\varphi \rho \le C V (\rho / R)^{\tau}` for $`0 < \rho \le \theta R`. -/
theorem exists_le_mul_mul_div_rpow_of_le_mul_div_rpow_mul_add_of_le_mul_mul_div_rpow
    {A α β τ κ δ M θ L : ℝ} (hA : 0 ≤ A) (hτβ : τ ≤ 2 * α + β) (hτκ : τ ≤ κ) (hτ : τ < δ)
    (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hL : 0 ≤ L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {φ Φ D : ℝ → ℝ} {K R V : ℝ}, 0 < R → 0 ≤ K → K * R ^ α ≤ M →
      MonotoneOn φ (Ioc 0 (θ * R)) → (∀ r ∈ Ioc 0 (θ * R), 0 ≤ φ r) → φ (θ * R) ≤ V →
      (∀ r ∈ Ioc 0 (θ * R), 0 ≤ Φ r) →
      (∀ t, 0 < t → t ≤ θ * R → Φ t ≤ L * V * (t / R) ^ β) →
      (∀ r, 0 < r → r ≤ θ * R → D r ≤ V * (r / R) ^ κ) →
      (∀ ρ r, 0 < ρ → ρ ≤ r → r ≤ θ * R →
        φ ρ ≤ A * (ρ / r) ^ δ * φ r + A * (r ^ (2 * α) * K ^ 2 * Φ r + D r)) →
      ∀ ρ, 0 < ρ → ρ ≤ θ * R → φ ρ ≤ C * V * (ρ / R) ^ τ := by
  obtain ⟨ε₀, C₀, hε₀, hC₀, hit⟩ := exists_le_mul_div_rpow_mul_add_mul_rpow_of_le_mul_add hA hτ hτ
  refine ⟨C₀ * (θ ^ (-τ) + A * (M ^ 2 * L + 1)), by positivity, ?_⟩
  intro φ Φ D K R V hR hK hM hmono hφ0 hφV hΦ0 hΦ hD hcomp ρ hρ hρθ
  have hθR : θ * R ≤ R := mul_le_of_le_one_left hR.le hθ1
  have hV0 : 0 ≤ V := (hφ0 (θ * R) ⟨by positivity, le_rfl⟩).trans hφV
  -- One step of the decay: `φ(ρ) ≤ A (ρ / r)^δ φ(r) + B r^τ` for `ρ ≤ r ≤ θ R`.
  have hstep : ∀ ρ r, 0 < ρ → ρ ≤ r → r ≤ θ * R →
      φ ρ ≤ A * ((ρ / r) ^ δ + 0) * φ r + A * (M ^ 2 * L + 1) * V * R ^ (-τ) * r ^ τ :=
    fun ρ r hρ hρr hrθ => le_mul_add_mul_rpow_of_le_of_le_mul_rpow hA (hρ.trans_le hρr) hR
      (hrθ.trans hθR) hK hM (hD r (hρ.trans_le hρr) hrθ) hV0 (hΦ0 r ⟨hρ.trans_le hρr, hrθ⟩)
      (hΦ r (hρ.trans_le hρr) hrθ) hτβ hτκ ((hcomp ρ r hρ hρr hrθ).trans_eq (by ring))
  have hit' := hit (φ := φ) (R := θ * R) (B := A * (M ^ 2 * L + 1) * V * R ^ (-τ))
    (by positivity) hε₀.le hmono hφ0 hstep ρ (θ * R) hρ hρθ le_rfl
  refine hit'.trans ?_
  rw [Real.div_mul_rpow_eq hρ.le hθ hR]
  calc C₀ * (θ ^ (-τ) * (ρ / R) ^ τ * φ (θ * R) + A * (M ^ 2 * L + 1) * V * R ^ (-τ) * ρ ^ τ)
      ≤ C₀ * (θ ^ (-τ) * (ρ / R) ^ τ * V + A * (M ^ 2 * L + 1) * V * R ^ (-τ) * ρ ^ τ) := by
        gcongr
    _ = C₀ * (θ ^ (-τ) + A * (M ^ 2 * L + 1)) * V * (ρ / R) ^ τ := by
        rw [Real.div_rpow_eq_rpow_neg_mul_rpow hρ.le hR]; ring

end TauCeti
