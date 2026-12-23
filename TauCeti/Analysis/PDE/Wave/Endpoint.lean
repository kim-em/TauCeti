/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Strichartz.Admissible
public import TauCeti.Analysis.PDE.Wave.Strichartz
import TauCeti.Analysis.Fourier.LittlewoodPaley
import TauCeti.Analysis.PDE.Strichartz.Retarded
import TauCeti.Data.ENNReal.Inv
import TauCeti.MeasureTheory.Function.Lp.Dilation
import TauCeti.MeasureTheory.Function.Lp.MixedNorm.Bounded
import TauCeti.MeasureTheory.Function.Lp.Star
import TauCeti.MeasureTheory.Integral.Dilation
import scripts.DocRoles

set_option doc.verso true

/-!
# The endpoint Strichartz estimate for the frequency-localized wave equation

Let $`E` have dimension $`n \ge 4`, let $`\psi` be smooth, compactly supported and vanish near the
origin, and for $`j \in \mathbb{Z}` let $`P_j` be the $`L^2` Fourier multiplier with the dilated
symbol $`\psi (2^{-j} \cdot)`. The wave-admissible pairs $`(q, r)`,
$`2 / q + (n - 1) / r \le (n - 1) / 2`, include for $`n \ge 4` the endpoint $`q = 2`,
$`r = 2 (n - 1) / (n - 3)`, which lies on the boundary line: $`1 + (n - 1) / r = (n - 1) / 2`. This
file proves the *endpoint Strichartz estimate* for the frequency-localized half-wave propagators
$`W_+(t) P_j`, $`W_+(t) = \exp(itD)`, $`D = \sqrt{-\Delta}`,

$`\|W_+(t) P_j f\|_{L^2_t L^r_x} \le C 2^{j\gamma} \|f\|_2`,
$`\gamma = n / 2 - n / r - 1 / 2 = (n + 1) / (2 (n - 1))`,

with $`C` independent of $`j`, in its dual form
({forward}`TauCeti.exists_enorm_integral_fourierMultiplierCLM_halfWavePropagator_neg_le_of_endpoint`)
and in weak form tested against $`L^2_t L^{r'}_x`
({forward}`TauCeti.exists_enorm_integral_inner_halfWavePropagator_fourierMultiplierCLM_le_of_endpoint`),
and for the Littlewood–Paley blocks, where it also holds in mixed norm
({forward}`ContDiffBump.exists_eLpNorm_eLpNorm_halfWavePropagator_littlewoodPaley_le_of_endpoint`).
The endpoint exponent satisfies $`2 \le r < \infty`
({forward}`TauCeti.two_le_and_ne_top_of_waveEndpoint`), and it is at most every exponent $`r` beyond
the endpoint, $`1 + (n - 1) / r < (n - 1) / 2` ({forward}`TauCeti.exists_waveEndpoint_le`), hence at
most every $`r \ne 0` with $`1 + (n - 1) / r \le (n - 1) / 2`
({forward}`TauCeti.exists_waveEndpoint_le_of_le`). The power of $`2^j` is the one dictated by
scaling, as at the non-endpoint pairs of {module}`TauCeti.Analysis.PDE.Wave.Strichartz`.

In dimension $`3` the boundary pair with $`q = 2` is $`(2, \infty)`, which is excluded, and below
dimension $`3` there is no pair with $`q = 2`: a pair $`(2, r)` with $`r \ne 0` and $`r < \infty`
exists only in dimension $`n \ge 4` ({forward}`TauCeti.three_lt_of_le_endpoint_of_ne_top`). In
dimension $`3` the time decay $`|t|^{-1}` of the dispersive estimate is not integrable at infinity,
and the argument below needs a decay rate above $`1`.

The Duhamel pairings satisfy the bilinear endpoint estimate on every measurable region $`R` of pairs
of times $`(s, t)`:

$`\left|\iint_R \langle W_+(t - s) P_j P_j^* F(s), G(t)\rangle \, ds \, dt\right| \le C 2^{2j\gamma} \|F\|_{L^2_t L^{r'}_x} \|G\|_{L^2_t L^{r'}_x}`.

The general statement is
{forward}`TauCeti.exists_enorm_setIntegral_inner_halfWavePropagator_sub_fourierMultiplierCLM_le_of_endpoint`
and the one for the Littlewood–Paley blocks is
{forward}`ContDiffBump.exists_enorm_setIntegral_inner_halfWavePropagator_sub_littlewoodPaley_le_of_endpoint`.
The half plane $`s < t` gives the retarded endpoint estimate, the weak form of the inhomogeneous
estimate with the endpoint pair on both sides.

## The argument

This is the endpoint theorem of Keel and Tao, applied with the decay rate
$`\sigma = (n - 1) / 2 > 1` to the time-rescaled family $`V(t) = W_+(\mu t) P_j` with
$`\mu = 2^{2j\gamma}`: the endpoint bilinear estimate of a dispersive family,
{name}`TauCeti.exists_enorm_setIntegral_inner_adjoint_le_of_dispersive`, on the whole plane bounds
the pairings, and {name}`TauCeti.enorm_integral_le_sqrt_mul_of_enorm_integral_inner_le` turns that
into the dual estimate. The constant depends only on the constants of two bounds, and the rescaling
makes both independent of $`j`:

* $`\|V(t)\| \le \sup |\psi|`;
* the time pairings $`V(s) V(t)^* = W_+(\mu (s - t)) P_j P_j^*` are bounded from $`L^1` to
  $`L^{\infty}` by
  $`C 2^{jn} (1 + 2^j \mu |s - t|)^{-\sigma} \le C 2^{jn} (2^j \mu)^{-\sigma} |s - t|^{-\sigma} = C |s - t|^{-\sigma}`
  ({name}`TauCeti.exists_eLpNorm_halfWavePropagator_comp_fourierMultiplierCLM_apply_adjoint_le_top`),
  since $`\sigma (1 + 2\gamma) = n`.

Undoing the rescaling costs $`\mu^{1/2} = 2^{j\gamma}`: the substitution multiplies the dual
integral by $`\mu` and the $`L^2_t` norm by at most $`\mu^{-1/2}`
({name}`MeasureTheory.Measure.eLpNorm_comp_inv_smul`). For the pairings on a region $`R` the
substitution $`(s, t) = \mu (s', t')` of the plane replaces $`R` by $`\mu^{-1} R` and costs
$`\mu^2 \mu^{-1/2} \mu^{-1/2} = \mu = 2^{2j\gamma}`. The dual estimate holds for every forcing term,
not only integrable ones: it extends from integrable forcing terms
({name}`TauCeti.enorm_integral_adjoint_le_of_forall_integrable`).

## References

* M. Keel and T. Tao, _Endpoint Strichartz estimates_, Amer. J. Math. 120 (1998), 955–980,
  Theorem 1.2 and Corollary 1.3.
* T. Tao, _Nonlinear Dispersive Equations: Local and Global Analysis_, CBMS Regional Conference
  Series in Mathematics 106, AMS, 2006, Theorem 2.6.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal InnerProductSpace InnerProduct ContDiff

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {ψ : E → ℂ}

/-! ### The time-rescaled family -/

/-- The decay of the dispersive bound after the time rescaling $`\tau \mapsto c^{\kappa} \tau`,
$`\kappa = (n + 1) / (n - 1)`:

$`C c^n (1 + c c^{\kappa} \tau)^{-(n - 1)/2} \le C \tau^{-(n - 1)/2}`, since
$`(1 + \kappa) (n - 1) / 2 = n`. -/
private theorem mul_pow_mul_one_add_rpow_le {n : ℕ} (hn : 1 < n) {c C τ : ℝ} (hc : 0 < c)
    (hC : 0 ≤ C) (hτ : 0 < τ) :
    C * c ^ n * (1 + c * (c ^ (((n : ℝ) + 1) / ((n : ℝ) - 1)) * τ)) ^ (-(((n : ℝ) - 1) / 2)) ≤
      C * τ ^ (-(((n : ℝ) - 1) / 2)) := by
  have hn' : (0 : ℝ) < n - 1 := by
    have : (1 : ℝ) < n := by exact_mod_cast hn
    linarith
  have hx : 0 < c * c ^ (((n : ℝ) + 1) / ((n : ℝ) - 1)) := by positivity
  have hcn : c ^ n * (c * c ^ (((n : ℝ) + 1) / ((n : ℝ) - 1))) ^ (-(((n : ℝ) - 1) / 2)) = 1 := by
    rw [← Real.rpow_one_add' hc.le (by positivity), ← Real.rpow_mul hc.le, ← Real.rpow_natCast,
      ← Real.rpow_add hc, show (n : ℝ) + (1 + ((n : ℝ) + 1) / ((n : ℝ) - 1)) *
        -(((n : ℝ) - 1) / 2) = 0 by field_simp; ring, Real.rpow_zero]
  calc _ ≤ C * c ^ n * (c * c ^ (((n : ℝ) + 1) / ((n : ℝ) - 1)) * τ) ^ (-(((n : ℝ) - 1) / 2)) := by
        rw [← mul_assoc c]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)) (by positivity)
    _ = _ := by rw [Real.mul_rpow hx.le hτ.le, ← mul_assoc, mul_assoc C, hcn, mul_one]

/-- The time pairings of the rescaled family $`V(t) = W_+(2^{j\kappa} t) P_j`,
$`\kappa = (n + 1) / (n - 1)`, decay from $`L^1` to $`L^{\infty}` like $`A |s - t|^{-(n - 1)/2}`
with $`A` independent of $`j`. -/
private theorem exists_eLpNorm_halfWavePropagator_mul_comp_apply_adjoint_le_top
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) (hψ0 : (0 : E) ∉ tsupport ψ)
    (hn : 1 < Module.finrank ℝ E) :
    ∃ A : ℝ≥0, ∀ (j : ℤ) (m : Lp ℂ ∞ (volume : Measure E)),
      m =ᵐ[volume] (fun ξ ↦ ψ (((2 : ℝ) ^ j)⁻¹ • ξ)) → ∀ s t : ℝ, s ≠ t →
      ∀ g : Lp ℂ 2 (volume : Measure E),
        eLpNorm ((halfWavePropagator ℂ (((2 : ℝ) ^ j) ^ (((Module.finrank ℝ E : ℝ) + 1) /
            ((Module.finrank ℝ E : ℝ) - 1)) * s) ∘L Lp.fourierMultiplierCLM ℂ m)
          (((halfWavePropagator ℂ (((2 : ℝ) ^ j) ^ (((Module.finrank ℝ E : ℝ) + 1) /
            ((Module.finrank ℝ E : ℝ) - 1)) * t) ∘L Lp.fourierMultiplierCLM ℂ m)†) g)) ∞ volume ≤
        A * ‖s - t‖ₑ ^ (-(((Module.finrank ℝ E : ℝ) - 1) / 2)) * eLpNorm g 1 volume := by
  obtain ⟨C, hC0, hC⟩ :=
    exists_eLpNorm_halfWavePropagator_comp_fourierMultiplierCLM_apply_adjoint_le_top hψ hψc hψ0
  refine ⟨C.toNNReal, fun j m hm s t hst g ↦ (hC j m hm _ _ g).trans ?_⟩
  gcongr ?_ * _
  have hst' : 0 < |s - t| := abs_pos.2 (sub_ne_zero.2 hst)
  rw [← ofReal_norm, Real.norm_eq_abs, ENNReal.ofReal_rpow_of_pos hst', ← ENNReal.ofReal_coe_nnreal,
    Real.coe_toNNReal _ hC0.le, ← ENNReal.ofReal_mul hC0.le, ← mul_sub, abs_mul,
    abs_of_pos (by positivity), neg_div]
  exact ENNReal.ofReal_le_ofReal (mul_pow_mul_one_add_rpow_le hn (zpow_pos two_pos j) hC0.le hst')

/-- Undoing the time rescaling $`t = c^{\kappa} s` in an $`L^2_t` norm costs $`c^{\kappa/2}`:
$`\|c^{\kappa}\| C \|h(c^{\kappa} \cdot)\|_2 = C c^{\kappa/2} \|h\|_2`. -/
private theorem enorm_rpow_mul_eLpNorm_comp_mul_left {c κ : ℝ} (hc : 0 < c) (C : ℝ≥0∞)
    (h : ℝ → ℝ≥0∞) :
    ‖c ^ κ‖ₑ * (C * eLpNorm (fun t ↦ h (c ^ κ * t)) 2 volume) =
      C * ENNReal.ofReal (c ^ (κ / 2)) * eLpNorm h 2 volume := by
  have hμ : 0 < c ^ κ := Real.rpow_pos_of_pos hc κ
  have hsqrt : c ^ κ * ((c ^ κ)⁻¹) ^ (2⁻¹ : ℝ) = c ^ (κ / 2) := by
    rw [Real.inv_rpow hμ.le, ← Real.rpow_mul hc.le, ← Real.rpow_neg hc.le, ← Real.rpow_add hc]
    ring_nf
  have hdil := Measure.eLpNorm_comp_inv_smul volume h (inv_ne_zero hμ.ne') 2
  simp only [inv_inv, smul_eq_mul, Module.finrank_self, Nat.cast_one, ENNReal.toReal_ofNat,
    one_div, abs_inv, abs_of_pos hμ] at hdil
  rw [hdil, Real.eNorm_eq_ofReal hμ.le, ← hsqrt, ENNReal.ofReal_mul hμ.le]
  ring

variable {r r' : ℝ≥0∞} [r'.HolderConjugate r]

/-- The endpoint exponent: $`1 + (n - 1) / r = (n - 1) / 2` means $`1 / r = 1/2 - 1/(n - 1)`. -/
private theorem toReal_inv_eq_of_endpoint {n : ℝ} (hn : 1 < n)
    (hr : 1 + (n - 1) * (r⁻¹).toReal = (n - 1) / 2) : (r⁻¹).toReal = 2⁻¹ - (n - 1)⁻¹ := by
  have : n - 1 ≠ 0 := by linarith
  field_simp
  linarith

/-- The endpoint exponent $`r = 2 (n - 1) / (n - 3)` of the wave equation in dimension $`n > 3`,
given by $`1 + (n - 1) / r = (n - 1) / 2`, satisfies $`2 \le r < \infty`. -/
theorem two_le_and_ne_top_of_waveEndpoint {n : ℝ} (hn : 3 < n)
    (hr : 1 + (n - 1) * (r⁻¹).toReal = (n - 1) / 2) : 2 ≤ r ∧ r ≠ (∞ : ℝ≥0∞) := by
  refine ⟨ENNReal.two_le_of_toReal_inv_le (fun h ↦ ?_) ?_, fun h ↦ ?_⟩
  · rw [h, ENNReal.inv_zero, ENNReal.toReal_top, mul_zero, add_zero] at hr
    linarith
  · rw [toReal_inv_eq_of_endpoint (by linarith) hr]
    linarith [inv_pos.2 (show (0 : ℝ) < n - 1 by linarith)]
  · rw [h, ENNReal.inv_top, ENNReal.toReal_zero, mul_zero, add_zero] at hr
    linarith

/-- Beyond the endpoint, $`1 + (n - 1) / r < (n - 1) / 2` with $`r \ne 0`, the endpoint exponent
$`r_0`, $`1 + (n - 1) / r_0 = (n - 1) / 2`, satisfies $`r_0 \le r`. -/
theorem exists_waveEndpoint_le {n : ℝ} (hn : 3 < n) (hr0 : r ≠ 0)
    (hr : 1 + (n - 1) * (r⁻¹).toReal < (n - 1) / 2) :
    ∃ r₀ : ℝ≥0∞, 1 + (n - 1) * (r₀⁻¹).toReal = (n - 1) / 2 ∧ r₀ ≤ r := by
  have hn1 : 0 < n - 1 := by linarith
  set x : ℝ := (n - 3) / (2 * (n - 1))
  have hx : 0 ≤ x := div_nonneg (by linarith) (by linarith)
  have hxr : (r⁻¹).toReal ≤ x := by
    refine le_of_lt ((lt_div_iff₀ (by linarith)).2 ?_)
    nlinarith
  refine ⟨(ENNReal.ofReal x)⁻¹, ?_, ?_⟩
  · rw [inv_inv, ENNReal.toReal_ofReal hx]
    simp only [x]
    field_simp
    ring
  · rw [← ENNReal.inv_le_inv, inv_inv, ← ENNReal.ofReal_toReal (a := r⁻¹)
      (ENNReal.inv_ne_top.2 hr0)]
    exact ENNReal.ofReal_le_ofReal hxr

/-- On or beyond the endpoint, $`1 + (n - 1) / r \le (n - 1) / 2` with $`r \ne 0`, the endpoint
exponent $`r_0`, $`1 + (n - 1) / r_0 = (n - 1) / 2`, satisfies $`r_0 \le r`. -/
theorem exists_waveEndpoint_le_of_le {n : ℝ} (hn : 3 < n) (hr0 : r ≠ 0)
    (hr : 1 + (n - 1) * (r⁻¹).toReal ≤ (n - 1) / 2) :
    ∃ r₀ : ℝ≥0∞, 1 + (n - 1) * (r₀⁻¹).toReal = (n - 1) / 2 ∧ r₀ ≤ r :=
  hr.lt_or_eq.elim (exists_waveEndpoint_le hn hr0) fun h ↦ ⟨r, h, le_rfl⟩

/-- In dimension $`n \ge 1`, a pair $`(2, r)` with $`r \ne 0` and $`r < \infty` on or beyond the
endpoint line, $`1 + (n - 1) / r \le (n - 1) / 2`, exists only when $`n > 3`: for $`n = 3` the
inequality forces $`1 / r = 0`, and for $`n < 3` it has no solution. -/
theorem three_lt_of_le_endpoint_of_ne_top {n : ℝ} (hn : 1 ≤ n) (hr0 : r ≠ 0)
    (hr_top : r ≠ (∞ : ℝ≥0∞)) (hr : 1 + (n - 1) * (r⁻¹).toReal ≤ (n - 1) / 2) : 3 < n := by
  have hx : 0 < (r⁻¹).toReal :=
    ENNReal.toReal_pos (ENNReal.inv_ne_zero.2 hr_top) (ENNReal.inv_ne_top.2 hr0)
  have h3 : 3 ≤ n := by nlinarith
  rcases h3.lt_or_eq with h | rfl
  · exact h
  · linarith

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- In positive dimension $`n`, a wave-admissible pair $`2 / q + (n - 1) / r \le (n - 1) / 2` with
$`2 \le q < \infty` and $`r \ne 0` has $`n \ge 2` and $`r \ge 2`: the case $`2 < q` is
{name}`TauCeti.two_le_finrank_of_waveAdmissible`, and for $`q = 2` admissibility forces $`n \ge 3`,
so the case $`q = 2` is {name}`TauCeti.two_le_of_waveAdmissible`. -/
theorem two_le_finrank_of_waveAdmissible_of_two_le {q : ℝ≥0∞} (hq : 2 ≤ q) (hq_top : q ≠ (∞ : ℝ≥0∞))
    (hr0 : r ≠ 0)
    (hqr : 2 * (q⁻¹).toReal + ((Module.finrank ℝ E : ℝ) - 1) * (r⁻¹).toReal ≤
      ((Module.finrank ℝ E : ℝ) - 1) / 2)
    (hE : 0 < Module.finrank ℝ E) : 2 ≤ Module.finrank ℝ E ∧ 2 ≤ r := by
  rcases hq.eq_or_lt with rfl | hq
  · have hE' : (1 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hE
    have hn : (2 : ℝ) ≤ Module.finrank ℝ E := by
      have h2 : ((2 : ℝ≥0∞)⁻¹).toReal = 2⁻¹ := by simp
      nlinarith [ENNReal.toReal_nonneg (a := r⁻¹)]
    have hn : 2 ≤ Module.finrank ℝ E := by exact_mod_cast hn
    exact ⟨hn, two_le_of_waveAdmissible hr0 hqr hn⟩
  · obtain ⟨hqn, hqr'⟩ := waveAdmissible_toNNReal hq hq_top hqr
    obtain ⟨hn, -, hr2⟩ := two_le_finrank_of_waveAdmissible hqn hr0 hqr' hE
    exact ⟨hn, hr2⟩

/-- The endpoint bilinear estimate on every region of times for the rescaled family
$`V(t) = W_+(2^{j\kappa} t) P_j`, $`\kappa = (n + 1) / (n - 1)`, with a constant independent of
$`j`: the abstract endpoint theorem applies with constants that do not depend on $`j`. -/
private theorem exists_enorm_setIntegral_inner_adjoint_halfWavePropagator_mul_comp_le
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) (hψ0 : (0 : E) ∉ tsupport ψ)
    (hn : 3 < Module.finrank ℝ E)
    (hr : 1 + ((Module.finrank ℝ E : ℝ) - 1) * (r⁻¹).toReal = ((Module.finrank ℝ E : ℝ) - 1) / 2) :
    ∃ C : ℝ≥0, ∀ (j : ℤ) (m : Lp ℂ ∞ (volume : Measure E)),
      m =ᵐ[volume] (fun ξ ↦ ψ (((2 : ℝ) ^ j)⁻¹ • ξ)) →
      ∀ R : Set (ℝ × ℝ), MeasurableSet R → ∀ F G : ℝ → Lp ℂ 2 (volume : Measure E),
        Integrable F → Integrable G →
        ‖∫ z in R, ⟪((halfWavePropagator ℂ (((2 : ℝ) ^ j) ^ (((Module.finrank ℝ E : ℝ) + 1) /
            ((Module.finrank ℝ E : ℝ) - 1)) * z.1) ∘L Lp.fourierMultiplierCLM ℂ m)†) (F z.1),
          ((halfWavePropagator ℂ (((2 : ℝ) ^ j) ^ (((Module.finrank ℝ E : ℝ) + 1) /
            ((Module.finrank ℝ E : ℝ) - 1)) * z.2) ∘L Lp.fourierMultiplierCLM ℂ m)†) (G z.2)⟫_ℂ
            ∂(volume.prod volume)‖ₑ ≤
          C * eLpNorm (fun s ↦ eLpNorm (F s) r' volume) 2 volume *
            eLpNorm (fun t ↦ eLpNorm (G t) r' volume) 2 volume := by
  set n : ℝ := (Module.finrank ℝ E : ℝ)
  have hn' : 3 < n := by simp only [n]; exact_mod_cast hn
  obtain ⟨A, hA⟩ :=
    exists_eLpNorm_halfWavePropagator_mul_comp_apply_adjoint_le_top hψ hψc hψ0 (by omega)
  obtain ⟨B, hB⟩ := hψ.continuous.bounded_above_of_compact_support hψc
  -- The endpoint bilinear estimate of a dispersive family, with `σ = (n - 1) / 2`.
  obtain ⟨C, hC⟩ := exists_enorm_setIntegral_inner_adjoint_le_of_dispersive
    (H := Lp ℂ 2 (volume : Measure E)) (μ := (volume : Measure E)) (σ := (n - 1) / 2) (r' := r')
    (by linarith)
    (toReal_inv_holderConjugate_eq_of_endpoint (r := r) (by linear_combination hr / 2))
    A B.toNNReal
  refine ⟨C, fun j m hm R hR F G hF hG ↦ ?_⟩
  have hV (t : ℝ) (g : Lp ℂ 2 (volume : Measure E)) :
      ((halfWavePropagator ℂ (((2 : ℝ) ^ j) ^ ((n + 1) / (n - 1)) * t) ∘L
        Lp.fourierMultiplierCLM ℂ m)†) g = Lp.fourierMultiplierCLM ℂ (star m)
          (halfWavePropagator ℂ (-(((2 : ℝ) ^ j) ^ ((n + 1) / (n - 1)) * t)) g) :=
    adjoint_halfWavePropagator_comp_fourierMultiplierCLM_apply _ _ _
  exact hC (fun t ↦ halfWavePropagator ℂ (((2 : ℝ) ^ j) ^ ((n + 1) / (n - 1)) * t) ∘L
      Lp.fourierMultiplierCLM ℂ m)
    (fun t ↦ by
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal
        (norm_halfWavePropagator_comp_fourierMultiplierCLM_le (B := B)
          (hm.mono fun ξ h ↦ h ▸ hB _) _))
    (hA j m hm)
    (fun G hG ↦ by
      simp_rw [hV, halfWavePropagator_def]
      exact (Lp.fourierMultiplierCLM ℂ (star m)).continuous.comp_aestronglyMeasurable
        (aestronglyMeasurable_phasePropagator_apply _
          (continuous_const.mul continuous_id).neg.aestronglyMeasurable hG))
    R hR F G hF hG

/-- The endpoint dual estimate for the rescaled family $`V(t) = W_+(2^{j\kappa} t) P_j`,
$`\kappa = (n + 1) / (n - 1)`, with a constant independent of $`j`: the case of the whole plane of
{name}`exists_enorm_setIntegral_inner_adjoint_halfWavePropagator_mul_comp_le`, by $`TT^*`. -/
private theorem exists_enorm_integral_fourierMultiplierCLM_halfWavePropagator_neg_mul_le
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) (hψ0 : (0 : E) ∉ tsupport ψ)
    (hn : 3 < Module.finrank ℝ E)
    (hr : 1 + ((Module.finrank ℝ E : ℝ) - 1) * (r⁻¹).toReal = ((Module.finrank ℝ E : ℝ) - 1) / 2) :
    ∃ C : ℝ≥0, ∀ (j : ℤ) (m : Lp ℂ ∞ (volume : Measure E)),
      m =ᵐ[volume] (fun ξ ↦ ψ (((2 : ℝ) ^ j)⁻¹ • ξ)) →
      ∀ F : ℝ → Lp ℂ 2 (volume : Measure E), Integrable F →
        ‖∫ t, Lp.fourierMultiplierCLM ℂ (star m) (halfWavePropagator ℂ
          (-(((2 : ℝ) ^ j) ^ (((Module.finrank ℝ E : ℝ) + 1) / ((Module.finrank ℝ E : ℝ) - 1)) *
            t)) (F t))‖ₑ ≤ C * eLpNorm (fun t ↦ eLpNorm (F t) r' volume) 2 volume := by
  obtain ⟨C, hC⟩ := exists_enorm_setIntegral_inner_adjoint_halfWavePropagator_mul_comp_le
    (r' := r') hψ hψc hψ0 hn hr
  refine ⟨NNReal.sqrt C, fun j m hm F hF ↦ ?_⟩
  set n : ℝ := (Module.finrank ℝ E : ℝ)
  have hV (t : ℝ) (g : Lp ℂ 2 (volume : Measure E)) :
      ((halfWavePropagator ℂ (((2 : ℝ) ^ j) ^ ((n + 1) / (n - 1)) * t) ∘L
        Lp.fourierMultiplierCLM ℂ m)†) g = Lp.fourierMultiplierCLM ℂ (star m)
          (halfWavePropagator ℂ (-(((2 : ℝ) ^ j) ^ ((n + 1) / (n - 1)) * t)) g) :=
    adjoint_halfWavePropagator_comp_fourierMultiplierCLM_apply _ _ _
  have h := hC j m hm Set.univ MeasurableSet.univ F F hF hF
  simp only [hV, Measure.restrict_univ] at h
  -- `TT*` turns the bound on the pairings over the whole plane into the dual estimate.
  refine enorm_integral_le_sqrt_mul_of_enorm_integral_inner_le (𝕜 := ℂ)
    ((Lp.fourierMultiplierCLM ℂ (star m)).integrable_comp ?_) h
  simp_rw [halfWavePropagator_def]
  exact integrable_phasePropagator_apply _
    (continuous_const.mul continuous_id).neg.aestronglyMeasurable hF

/-! ### The endpoint estimates -/

/-- *The dual endpoint Strichartz estimate for the frequency-localized wave equation.* Let {lean}`E`
have dimension $`n \ge 4`, let {lean}`ψ` be smooth, compactly supported and vanish near the origin,
and let {lean}`r` be the endpoint exponent, $`1 + (n - 1) / r = (n - 1) / 2`, with Hölder conjugate
{lean}`r'`. Put $`\gamma = n / 2 - n / r - 1 / 2`. There is $`C` such that for every
$`j \in \mathbb{Z}`, every multiplier $`P_j` with symbol $`\psi (2^{-j} \cdot)` and every almost
everywhere strongly measurable $`F : \mathbb{R} \to L^2(E)`,

$`\left\|\int P_j^* W_+(-s) F(s) \, ds\right\|_2 \le C 2^{j\gamma} \|F\|_{L^2_t L^{r'}_x}`.

No integrability of $`s \mapsto P_j^* W_+(-s) F(s)` is assumed: without it the Bochner integral is
$`0`. -/
theorem exists_enorm_integral_fourierMultiplierCLM_halfWavePropagator_neg_le_of_endpoint
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) (hψ0 : (0 : E) ∉ tsupport ψ)
    (hn : 3 < Module.finrank ℝ E)
    (hr : 1 + ((Module.finrank ℝ E : ℝ) - 1) * (r⁻¹).toReal = ((Module.finrank ℝ E : ℝ) - 1) / 2) :
    ∃ C : ℝ≥0, ∀ (j : ℤ) (m : Lp ℂ ∞ (volume : Measure E)),
      m =ᵐ[volume] (fun ξ ↦ ψ (((2 : ℝ) ^ j)⁻¹ • ξ)) →
      ∀ F : ℝ → Lp ℂ 2 (volume : Measure E), AEStronglyMeasurable F →
        ‖∫ s, Lp.fourierMultiplierCLM ℂ (star m) (halfWavePropagator ℂ (-s) (F s))‖ₑ ≤
          C * ENNReal.ofReal (((2 : ℝ) ^ j) ^ ((Module.finrank ℝ E : ℝ) / 2 -
            Module.finrank ℝ E * (r⁻¹).toReal - 1 / 2)) *
            eLpNorm (fun s ↦ eLpNorm (F s) r' volume) 2 volume := by
  obtain ⟨C, hC⟩ := exists_enorm_integral_fourierMultiplierCLM_halfWavePropagator_neg_mul_le
    (r' := r') hψ hψc hψ0 hn hr
  refine ⟨C, fun j m hm F hF ↦ ?_⟩
  set n : ℝ := (Module.finrank ℝ E : ℝ)
  have hn1 : 0 < n - 1 := by
    have : (3 : ℝ) < n := by simp only [n]; exact_mod_cast hn
    linarith
  have hμ : 0 < ((2 : ℝ) ^ j) ^ ((n + 1) / (n - 1)) := by positivity
  have hγ : n / 2 - n * (r⁻¹).toReal - 1 / 2 = (n + 1) / (n - 1) / 2 := by
    rw [toReal_inv_eq_of_endpoint (by linarith) hr]
    field_simp
    ring
  have hadj (s : ℝ) (g : Lp ℂ 2 (volume : Measure E)) :
      ((halfWavePropagator ℂ s ∘L Lp.fourierMultiplierCLM ℂ m)†) g =
        Lp.fourierMultiplierCLM ℂ (star m) (halfWavePropagator ℂ (-s) g) :=
    adjoint_halfWavePropagator_comp_fourierMultiplierCLM_apply _ _ _
  -- For integrable forcing terms, substitute `s = 2^{jκ} t`.
  have hint (F : ℝ → Lp ℂ 2 (volume : Measure E)) (hF : Integrable F) :
      ‖∫ s, ((halfWavePropagator ℂ s ∘L Lp.fourierMultiplierCLM ℂ m)†) (F s)‖ₑ ≤
        C * ENNReal.ofReal (((2 : ℝ) ^ j) ^ (n / 2 - n * (r⁻¹).toReal - 1 / 2)) *
          eLpNorm (fun s ↦ eLpNorm (F s) r' volume) 2 volume := by
    rw [show (∫ s, ((halfWavePropagator ℂ s ∘L Lp.fourierMultiplierCLM ℂ m)†) (F s)) =
        ((2 : ℝ) ^ j) ^ ((n + 1) / (n - 1)) • ∫ t, Lp.fourierMultiplierCLM ℂ (star m)
          (halfWavePropagator ℂ (-(((2 : ℝ) ^ j) ^ ((n + 1) / (n - 1)) * t))
            (F (((2 : ℝ) ^ j) ^ ((n + 1) / (n - 1)) * t))) by
      simp_rw [hadj]
      rw [Measure.integral_comp_mul_left (fun s ↦ Lp.fourierMultiplierCLM ℂ (star m)
        (halfWavePropagator ℂ (-s) (F s))), smul_smul, abs_inv, abs_of_pos hμ,
        mul_inv_cancel₀ hμ.ne', one_smul], eNorm_smul, hγ]
    calc _ ≤ ‖((2 : ℝ) ^ j) ^ ((n + 1) / (n - 1))‖ₑ * (C * eLpNorm (fun t ↦ eLpNorm
          (F (((2 : ℝ) ^ j) ^ ((n + 1) / (n - 1)) * t)) r' volume) 2 volume) := by
          gcongr
          exact hC j m hm _ (hF.comp_mul_left' hμ.ne')
      _ = _ := enorm_rpow_mul_eLpNorm_comp_mul_left (zpow_pos two_pos j) C
          (fun s ↦ eLpNorm (F s) r' volume)
  -- The estimate extends to every `F`; without integrability the integral vanishes.
  by_cases hPF : Integrable fun s ↦ Lp.fourierMultiplierCLM ℂ (star m)
      (halfWavePropagator ℂ (-s) (F s))
  · simpa only [hadj] using enorm_integral_adjoint_le_of_forall_integrable
      (U := fun s ↦ halfWavePropagator ℂ s ∘L Lp.fourierMultiplierCLM ℂ m) hint hF
      (by simpa only [hadj] using hPF)
  · rw [integral_undef hPF, eNorm_zero]
    exact zero_le

/-- *The endpoint Strichartz estimate for the frequency-localized wave equation*, in weak form. Let
{lean}`E` have dimension $`n \ge 4`, let {lean}`ψ` be smooth, compactly supported and vanish near
the origin, and let {lean}`r` be the endpoint exponent, $`1 + (n - 1) / r = (n - 1) / 2`, with
Hölder conjugate {lean}`r'`. Put $`\gamma = n / 2 - n / r - 1 / 2`. There is $`C` such that for
every $`j \in \mathbb{Z}`, every multiplier $`P_j` with symbol $`\psi (2^{-j} \cdot)`, every
$`f \in L^2(E)` and every integrable $`G : \mathbb{R} \to L^2(E)`,

$`\left|\int \langle W_+(t) P_j f, G(t)\rangle \, dt\right| \le C 2^{j\gamma} \|f\|_2 \|G\|_{L^2_t L^{r'}_x}`.

This is $`\|W_+(t) P_j f\|_{L^2_t L^r_x} \le C 2^{j\gamma} \|f\|_2` tested against $`G`. -/
theorem exists_enorm_integral_inner_halfWavePropagator_fourierMultiplierCLM_le_of_endpoint
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) (hψ0 : (0 : E) ∉ tsupport ψ)
    (hn : 3 < Module.finrank ℝ E)
    (hr : 1 + ((Module.finrank ℝ E : ℝ) - 1) * (r⁻¹).toReal = ((Module.finrank ℝ E : ℝ) - 1) / 2) :
    ∃ C : ℝ≥0, ∀ (j : ℤ) (m : Lp ℂ ∞ (volume : Measure E)),
      m =ᵐ[volume] (fun ξ ↦ ψ (((2 : ℝ) ^ j)⁻¹ • ξ)) →
      ∀ (f : Lp ℂ 2 (volume : Measure E)) (G : ℝ → Lp ℂ 2 (volume : Measure E)), Integrable G →
        ‖∫ t, ⟪halfWavePropagator ℂ t (Lp.fourierMultiplierCLM ℂ m f), G t⟫_ℂ‖ₑ ≤
          C * ENNReal.ofReal (((2 : ℝ) ^ j) ^ ((Module.finrank ℝ E : ℝ) / 2 -
            Module.finrank ℝ E * (r⁻¹).toReal - 1 / 2)) * ‖f‖ₑ *
            eLpNorm (fun t ↦ eLpNorm (G t) r' volume) 2 volume := by
  obtain ⟨C, hC⟩ :=
    exists_enorm_integral_fourierMultiplierCLM_halfWavePropagator_neg_le_of_endpoint (r' := r') hψ
      hψc hψ0 hn hr
  refine ⟨C, fun j m hm f G hG ↦ ?_⟩
  have hPG : Integrable fun t ↦
      Lp.fourierMultiplierCLM ℂ (star m) (halfWavePropagator ℂ (-t) (G t)) :=
    (Lp.fourierMultiplierCLM ℂ (star m)).integrable_comp
      (integrable_phasePropagator_apply _ continuous_neg.aestronglyMeasurable hG)
  simp_rw [← ContinuousLinearMap.comp_apply (halfWavePropagator ℂ _),
    ← ContinuousLinearMap.adjoint_inner_right,
    adjoint_halfWavePropagator_comp_fourierMultiplierCLM_apply]
  rw [integral_inner hPG]
  calc _ ≤ ‖f‖ₑ * ‖∫ t, Lp.fourierMultiplierCLM ℂ (star m) (halfWavePropagator ℂ (-t) (G t))‖ₑ :=
        eNorm_inner_le_eNorm _ _
    _ ≤ ‖f‖ₑ * (C * ENNReal.ofReal (((2 : ℝ) ^ j) ^ ((Module.finrank ℝ E : ℝ) / 2 -
          Module.finrank ℝ E * (r⁻¹).toReal - 1 / 2)) *
          eLpNorm (fun t ↦ eLpNorm (G t) r' volume) 2 volume) := by
        gcongr
        exact hC j m hm G hG.aestronglyMeasurable
    _ = _ := by ring

open scoped Pointwise in
/-- *The endpoint bilinear estimate for the frequency-localized wave equation on every region of
times.* Let {lean}`E` have dimension $`n \ge 4`, let {lean}`ψ` be smooth, compactly supported and
vanish near the origin, and let {lean}`r` be the endpoint exponent,
$`1 + (n - 1) / r = (n - 1) / 2`, with Hölder conjugate {lean}`r'`. Put
$`\gamma = n / 2 - n / r - 1 / 2`. There is $`C` such that for every $`j \in \mathbb{Z}`, every
multiplier $`P_j` with symbol $`\psi (2^{-j} \cdot)`, every measurable set $`R` of pairs of times
$`(s, t)` and all integrable $`F, G : \mathbb{R} \to L^2(E)`,

$`\left|\iint_R \langle W_+(t - s) P_j P_j^* F(s), G(t)\rangle \, ds \, dt\right| \le C 2^{2j\gamma} \|F\|_{L^2_t L^{r'}_x} \|G\|_{L^2_t L^{r'}_x}`.

For the half plane $`s < t` this is the retarded endpoint estimate, the weak form of
$`\left\|\int_{s < t} W_+(t - s) P_j P_j^* F(s) \, ds\right\|_{L^2_t L^r_x} \le C 2^{2j\gamma} \|F\|_{L^2_t L^{r'}_x}`.
The constant $`C` is independent of the region $`R`. At the endpoint, unlike at the non-endpoint
pairs
({name}`TauCeti.exists_lintegral_lintegral_enorm_inner_halfWavePropagator_sub_fourierMultiplierCLM_le`),
the absolute values of the pairings are not controlled. -/
theorem exists_enorm_setIntegral_inner_halfWavePropagator_sub_fourierMultiplierCLM_le_of_endpoint
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) (hψ0 : (0 : E) ∉ tsupport ψ)
    (hn : 3 < Module.finrank ℝ E)
    (hr : 1 + ((Module.finrank ℝ E : ℝ) - 1) * (r⁻¹).toReal = ((Module.finrank ℝ E : ℝ) - 1) / 2) :
    ∃ C : ℝ≥0, ∀ (j : ℤ) (m : Lp ℂ ∞ (volume : Measure E)),
      m =ᵐ[volume] (fun ξ ↦ ψ (((2 : ℝ) ^ j)⁻¹ • ξ)) →
      ∀ R : Set (ℝ × ℝ), MeasurableSet R → ∀ F G : ℝ → Lp ℂ 2 (volume : Measure E),
        Integrable F → Integrable G →
        ‖∫ z in R, ⟪halfWavePropagator ℂ (z.2 - z.1) (Lp.fourierMultiplierCLM ℂ m
            (Lp.fourierMultiplierCLM ℂ (star m) (F z.1))), G z.2⟫_ℂ ∂(volume.prod volume)‖ₑ ≤
          C * ENNReal.ofReal (((2 : ℝ) ^ j) ^ (2 * ((Module.finrank ℝ E : ℝ) / 2 -
            Module.finrank ℝ E * (r⁻¹).toReal - 1 / 2))) *
            eLpNorm (fun s ↦ eLpNorm (F s) r' volume) 2 volume *
            eLpNorm (fun t ↦ eLpNorm (G t) r' volume) 2 volume := by
  obtain ⟨C, hC⟩ := exists_enorm_setIntegral_inner_adjoint_halfWavePropagator_mul_comp_le
    (r' := r') hψ hψc hψ0 hn hr
  refine ⟨C, fun j m hm R hR F G hF hG ↦ ?_⟩
  set n : ℝ := (Module.finrank ℝ E : ℝ)
  have hn1 : 0 < n - 1 := by
    have : (3 : ℝ) < n := by simp only [n]; exact_mod_cast hn
    linarith
  set μ := ((2 : ℝ) ^ j) ^ ((n + 1) / (n - 1))
  have hμ : 0 < μ := by positivity
  have hγ : 2 * (n / 2 - n * (r⁻¹).toReal - 1 / 2) =
      (n + 1) / (n - 1) / 2 + (n + 1) / (n - 1) / 2 := by
    rw [toReal_inv_eq_of_endpoint (by linarith) hr]
    field_simp
    ring
  -- The pairing is `⟪U(s)* F(s), U(t)* G(t)⟫` for `U(t) = W₊(t) Pⱼ`.
  set g : ℝ × ℝ → ℂ := fun z ↦
    ⟪((halfWavePropagator ℂ z.1 ∘L Lp.fourierMultiplierCLM ℂ m)†) (F z.1),
      ((halfWavePropagator ℂ z.2 ∘L Lp.fourierMultiplierCLM ℂ m)†) (G z.2)⟫_ℂ
  have hg (z : ℝ × ℝ) : ⟪halfWavePropagator ℂ (z.2 - z.1) (Lp.fourierMultiplierCLM ℂ m
      (Lp.fourierMultiplierCLM ℂ (star m) (F z.1))), G z.2⟫_ℂ = g z := by
    simp only [g]
    rw [ContinuousLinearMap.adjoint_inner_right,
      halfWavePropagator_comp_fourierMultiplierCLM_apply_adjoint]
  simp_rw [hg]
  -- Substitute `z = μ z'`: the region becomes `μ⁻¹ R` and `U(μ t) = V(t)`.
  rw [Measure.setIntegral_prod_eq_mul_smul_setIntegral_comp_smul _ _ g hμ.ne', eNorm_smul]
  have h := hC j m hm (μ⁻¹ • R) (hR.const_smul₀ μ⁻¹) (fun s ↦ F (μ * s)) (fun t ↦ G (μ * t))
    (hF.comp_mul_left' hμ.ne') (hG.comp_mul_left' hμ.ne')
  calc _ ≤ ‖μ * μ‖ₑ * (C * eLpNorm (fun s ↦ eLpNorm (F (μ * s)) r' volume) 2 volume *
        eLpNorm (fun t ↦ eLpNorm (G (μ * t)) r' volume) 2 volume) := by
        gcongr
        simpa only [g, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] using h
    _ = (‖μ‖ₑ * (C * eLpNorm (fun s ↦ eLpNorm (F (μ * s)) r' volume) 2 volume)) *
        (‖μ‖ₑ * (1 * eLpNorm (fun t ↦ eLpNorm (G (μ * t)) r' volume) 2 volume)) := by
        rw [eNorm_mul]
        ring
    _ = _ := by
        rw [enorm_rpow_mul_eLpNorm_comp_mul_left (zpow_pos two_pos j) C
          (fun s ↦ eLpNorm (F s) r' volume), enorm_rpow_mul_eLpNorm_comp_mul_left
          (zpow_pos two_pos j) 1 (fun t ↦ eLpNorm (G t) r' volume), hγ,
          Real.rpow_add (zpow_pos two_pos j), ENNReal.ofReal_mul (by positivity)]
        ring

end TauCeti

/-! ### The Littlewood–Paley blocks -/

namespace ContDiffBump

open TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (φ : ContDiffBump (0 : E)) {r r' : ℝ≥0∞}
  [r'.HolderConjugate r]

/-- *The dual endpoint Strichartz estimate for the frequency-localized wave equation*, for the
Littlewood–Paley blocks. Let {lean}`E` have dimension $`n \ge 4`, let $`P_j` be the $`L^2` Fourier
multiplier with the Littlewood–Paley symbol $`\psi_j` built from {lean}`φ`, and let {lean}`r` be the
endpoint exponent, $`1 + (n - 1) / r = (n - 1) / 2`, with Hölder conjugate {lean}`r'`. Put
$`\gamma = n / 2 - n / r - 1 / 2`. There is $`C` such that for every $`j \in \mathbb{Z}` and every
almost everywhere strongly measurable $`F : \mathbb{R} \to L^2(E)`,

$`\left\|\int W_+(-s) P_j F(s) \, ds\right\|_2 \le C 2^{j\gamma} \|F\|_{L^2_t L^{r'}_x}`.

This is the case $`\psi = \psi_0` of
{name}`TauCeti.exists_enorm_integral_fourierMultiplierCLM_halfWavePropagator_neg_le_of_endpoint`. -/
theorem exists_enorm_integral_halfWavePropagator_neg_littlewoodPaley_le_of_endpoint
    (hn : 3 < Module.finrank ℝ E)
    (hr : 1 + ((Module.finrank ℝ E : ℝ) - 1) * (r⁻¹).toReal = ((Module.finrank ℝ E : ℝ) - 1) / 2) :
    ∃ C : ℝ≥0, ∀ (j : ℤ) (m : Lp ℂ ∞ (volume : Measure E)),
      m =ᵐ[volume] (fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ)) →
      ∀ F : ℝ → Lp ℂ 2 (volume : Measure E), AEStronglyMeasurable F →
        ‖∫ s, halfWavePropagator ℂ (-s) (Lp.fourierMultiplierCLM ℂ m (F s))‖ₑ ≤
          C * ENNReal.ofReal (((2 : ℝ) ^ j) ^ ((Module.finrank ℝ E : ℝ) / 2 -
            Module.finrank ℝ E * (r⁻¹).toReal - 2⁻¹)) *
            eLpNorm (fun s ↦ eLpNorm (F s) r' volume) 2 volume := by
  obtain ⟨C, hC⟩ := exists_enorm_integral_fourierMultiplierCLM_halfWavePropagator_neg_le_of_endpoint
    (r' := r') (φ.contDiff_ofReal_littlewoodPaley 0) (φ.hasCompactSupport_ofReal_littlewoodPaley 0)
    (φ.zero_notMem_tsupport_ofReal_littlewoodPaley 0) hn hr
  refine ⟨C, fun j m hm F hF ↦ ?_⟩
  simpa only [Lp.star_eq_self_of_ae_eq_ofReal hm, fourierMultiplierCLM_halfWavePropagator_apply,
    one_div] using hC j m (ae_eq_littlewoodPaley_zero_comp_smul hm) F hF

/-- *The endpoint Strichartz estimate for the frequency-localized wave equation*, in weak form, for
the Littlewood–Paley blocks. Let {lean}`E` have dimension $`n \ge 4`, let $`P_j` be the $`L^2`
Fourier multiplier with the Littlewood–Paley symbol $`\psi_j` built from {lean}`φ`, and let
{lean}`r` be the endpoint exponent, $`1 + (n - 1) / r = (n - 1) / 2`, with Hölder conjugate
{lean}`r'`. Put $`\gamma = n / 2 - n / r - 1 / 2`. There is $`C` such that for every
$`j \in \mathbb{Z}`, every $`f \in L^2(E)` and every integrable $`G : \mathbb{R} \to L^2(E)`,

$`\left|\int \langle W_+(t) P_j f, G(t)\rangle \, dt\right| \le C 2^{j\gamma} \|f\|_2 \|G\|_{L^2_t L^{r'}_x}`.

This is the case $`\psi = \psi_0` of
{name}`TauCeti.exists_enorm_integral_inner_halfWavePropagator_fourierMultiplierCLM_le_of_endpoint`.
-/
theorem exists_enorm_integral_inner_halfWavePropagator_littlewoodPaley_le_of_endpoint
    (hn : 3 < Module.finrank ℝ E)
    (hr : 1 + ((Module.finrank ℝ E : ℝ) - 1) * (r⁻¹).toReal = ((Module.finrank ℝ E : ℝ) - 1) / 2) :
    ∃ C : ℝ≥0, ∀ (j : ℤ) (m : Lp ℂ ∞ (volume : Measure E)),
      m =ᵐ[volume] (fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ)) →
      ∀ (f : Lp ℂ 2 (volume : Measure E)) (G : ℝ → Lp ℂ 2 (volume : Measure E)), Integrable G →
        ‖∫ t, ⟪halfWavePropagator ℂ t (Lp.fourierMultiplierCLM ℂ m f), G t⟫_ℂ‖ₑ ≤
          C * ENNReal.ofReal (((2 : ℝ) ^ j) ^ ((Module.finrank ℝ E : ℝ) / 2 -
            Module.finrank ℝ E * (r⁻¹).toReal - 2⁻¹)) * ‖f‖ₑ *
            eLpNorm (fun t ↦ eLpNorm (G t) r' volume) 2 volume := by
  obtain ⟨C, hC⟩ :=
    exists_enorm_integral_inner_halfWavePropagator_fourierMultiplierCLM_le_of_endpoint (r' := r')
      (φ.contDiff_ofReal_littlewoodPaley 0) (φ.hasCompactSupport_ofReal_littlewoodPaley 0)
      (φ.zero_notMem_tsupport_ofReal_littlewoodPaley 0) hn hr
  refine ⟨C, fun j m hm f G hG ↦ ?_⟩
  simpa only [one_div] using hC j m (ae_eq_littlewoodPaley_zero_comp_smul hm) f G hG

/-- *The endpoint Strichartz estimate for the frequency-localized wave equation* in mixed norm, for
the Littlewood–Paley blocks. Let {lean}`E` have dimension $`n \ge 4`, let $`P_j` be the $`L^2`
Fourier multiplier with the Littlewood–Paley symbol $`\psi_j` built from {lean}`φ`, and let
{lean}`r` be the endpoint exponent, $`1 + (n - 1) / r = (n - 1) / 2`. Put
$`\gamma = n / 2 - n / r - 1 / 2`. There is $`C` such that for every $`j \in \mathbb{Z}` and every
$`f \in L^2(E)`,

$`\|W_+(t) P_j f\|_{L^2_t L^r_x} \le C 2^{j\gamma} \|f\|_2`. -/
theorem exists_eLpNorm_eLpNorm_halfWavePropagator_littlewoodPaley_le_of_endpoint
    (hn : 3 < Module.finrank ℝ E)
    (hr : 1 + ((Module.finrank ℝ E : ℝ) - 1) * (r⁻¹).toReal = ((Module.finrank ℝ E : ℝ) - 1) / 2) :
    ∃ C : ℝ≥0, ∀ (j : ℤ) (m : Lp ℂ ∞ (volume : Measure E)),
      m =ᵐ[volume] (fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ)) → ∀ f : Lp ℂ 2 (volume : Measure E),
        eLpNorm (fun t ↦ eLpNorm (halfWavePropagator ℂ t (Lp.fourierMultiplierCLM ℂ m f)) r
            volume) 2 volume ≤
          C * ENNReal.ofReal (((2 : ℝ) ^ j) ^ ((Module.finrank ℝ E : ℝ) / 2 -
            Module.finrank ℝ E * (r⁻¹).toReal - 2⁻¹)) * ‖f‖ₑ := by
  obtain ⟨hr2, -⟩ := two_le_and_ne_top_of_waveEndpoint (by exact_mod_cast hn) hr
  -- Test against `L^{r'}` with `r'` the Hölder conjugate of `r`.
  have := ENNReal.HolderConjugate.inv_one_sub_inv' (one_le_two.trans hr2)
  obtain ⟨C, hC⟩ := φ.exists_enorm_integral_inner_halfWavePropagator_littlewoodPaley_le_of_endpoint
    (r' := (1 - r⁻¹)⁻¹) hn hr
  exact ⟨C, fun j m hm f ↦ (continuous_phasePropagator_apply _ _).aestronglyMeasurable
    |>.eLpNorm_eLpNorm_le_of_forall_enorm_integral_inner_le (p' := 2) (q' := (1 - r⁻¹)⁻¹)
      fun G hG _ ↦ hC j m hm f G hG⟩

/-- *The endpoint bilinear estimate for the frequency-localized wave equation on every region of
times*, for the Littlewood–Paley blocks. Let {lean}`E` have dimension $`n \ge 4`, let $`P_j` be the
$`L^2` Fourier multiplier with the Littlewood–Paley symbol $`\psi_j` built from {lean}`φ`, and let
{lean}`r` be the endpoint exponent, $`1 + (n - 1) / r = (n - 1) / 2`, with Hölder conjugate
{lean}`r'`. Put $`\gamma = n / 2 - n / r - 1 / 2`. There is $`C` such that for every
$`j \in \mathbb{Z}`, every measurable set $`R` of pairs of times $`(s, t)` and all integrable
$`F, G : \mathbb{R} \to L^2(E)`,

$`\left|\iint_R \langle W_+(t - s) P_j P_j F(s), G(t)\rangle \, ds \, dt\right| \le C 2^{2j\gamma} \|F\|_{L^2_t L^{r'}_x} \|G\|_{L^2_t L^{r'}_x}`.

This is the case $`\psi = \psi_0` of
{name}`TauCeti.exists_enorm_setIntegral_inner_halfWavePropagator_sub_fourierMultiplierCLM_le_of_endpoint`.
-/
theorem exists_enorm_setIntegral_inner_halfWavePropagator_sub_littlewoodPaley_le_of_endpoint
    (hn : 3 < Module.finrank ℝ E)
    (hr : 1 + ((Module.finrank ℝ E : ℝ) - 1) * (r⁻¹).toReal = ((Module.finrank ℝ E : ℝ) - 1) / 2) :
    ∃ C : ℝ≥0, ∀ (j : ℤ) (m : Lp ℂ ∞ (volume : Measure E)),
      m =ᵐ[volume] (fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ)) →
      ∀ R : Set (ℝ × ℝ), MeasurableSet R → ∀ F G : ℝ → Lp ℂ 2 (volume : Measure E),
        Integrable F → Integrable G →
        ‖∫ z in R, ⟪halfWavePropagator ℂ (z.2 - z.1) (Lp.fourierMultiplierCLM ℂ m
            (Lp.fourierMultiplierCLM ℂ m (F z.1))), G z.2⟫_ℂ ∂(volume.prod volume)‖ₑ ≤
          C * ENNReal.ofReal (((2 : ℝ) ^ j) ^ (2 * ((Module.finrank ℝ E : ℝ) / 2 -
            Module.finrank ℝ E * (r⁻¹).toReal - 2⁻¹))) *
            eLpNorm (fun s ↦ eLpNorm (F s) r' volume) 2 volume *
            eLpNorm (fun t ↦ eLpNorm (G t) r' volume) 2 volume := by
  obtain ⟨C, hC⟩ :=
    exists_enorm_setIntegral_inner_halfWavePropagator_sub_fourierMultiplierCLM_le_of_endpoint
      (r' := r') (φ.contDiff_ofReal_littlewoodPaley 0)
      (φ.hasCompactSupport_ofReal_littlewoodPaley 0)
      (φ.zero_notMem_tsupport_ofReal_littlewoodPaley 0) hn hr
  refine ⟨C, fun j m hm R hR F G hF hG ↦ ?_⟩
  simpa only [Lp.star_eq_self_of_ae_eq_ofReal hm, one_div] using
    hC j m (ae_eq_littlewoodPaley_zero_comp_smul hm) R hR F G hF hG

end ContDiffBump
