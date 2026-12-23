/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Schrodinger.MixedNorm
import TauCeti.Analysis.PDE.Schrodinger.Gaussian
import TauCeti.MeasureTheory.Function.Lp.MixedNorm
import scripts.DocRoles

set_option doc.verso true

/-!
# Other normalizations of the Schrödinger equation

The Schrödinger propagator of Tau Ceti is $`S(t) = \exp(it\Delta)`
({name}`TauCeti.schrodingerPropagator`), which solves $`i \partial_t u + \Delta u = 0`. Other texts
normalize the equation differently: Tao's _Nonlinear Dispersive Equations_ uses
$`i \partial_t u + \Delta u / 2 = 0`, solved by $`\exp(it\Delta/2)`. For $`c \ne 0`, the equation
$`i \partial_t u + c \Delta u = 0` is solved by the propagator $`\exp(itc\Delta)`, which is the
phase propagator {name}`TauCeti.phasePropagator` with the rescaled phase $`c` times
{name}`TauCeti.laplacianSymbol`, of symbol $`\exp(-4\pi^2 i c t \|\xi\|^2)`. Rescaling the phase
rescales time,

$`\exp(itc\Delta) = S(ct)`

({name}`TauCeti.phasePropagator_smul`), and this file transfers the dispersive and Strichartz
estimates along this time rescaling.

* *The dispersive estimate.* $`\|\exp(itc\Delta) f\|_\infty \le (4\pi|ct|)^{-n/2} \|f\|_1` for
  $`ct \ne 0` ({forward}`TauCeti.eLpNorm_phasePropagator_smul_laplacianSymbol_le`). For Tao's
  $`c = 1/2` the constant is $`(2\pi|t|)^{-n/2}`
  ({forward}`TauCeti.eLpNorm_phasePropagator_half_laplacianSymbol_le`), and $`\exp(it\Delta/2)` is
  convolution with Tao's kernel $`(2\pi i t)^{-n/2} \exp(i\|x\|^2/(2t))`
  ({forward}`TauCeti.phasePropagator_half_laplacianSymbol_ae_eq_integral`). At each time the
  constant $`(4\pi|ct|)^{-n/2}` cannot be lowered
  ({forward}`TauCeti.ofReal_four_mul_pi_mul_abs_rpow_le_of_eLpNorm_phasePropagator_smul_laplacianSymbol_le`).
* *The normalization without $`4\pi^2`.* The phase $`(4\pi^2)^{-1} \Delta` has the symbol
  $`\exp(-it\|\xi\|^2)` ({forward}`TauCeti.phaseSymbol_inv_four_mul_pi_sq_smul_laplacianSymbol`),
  which is what the Schrödinger symbol becomes if the factor $`4\pi^2` of Mathlib's normalization of
  the Fourier transform is dropped. Its kernel is $`(it/\pi)^{-n/2} \exp(i\pi^2\|x\|^2/t)`, not
  $`(4\pi i t)^{-n/2} \exp(i\|x\|^2/(4t))`
  ({forward}`TauCeti.phasePropagator_inv_four_mul_pi_sq_smul_laplacianSymbol_ae_eq_integral`), and
  its dispersive constant is $`(\pi/|t|)^{n/2}`: in positive dimension the estimate with the
  constant $`(4\pi|t|)^{-n/2}` of $`S(t)` fails
  ({forward}`TauCeti.not_forall_eLpNorm_phasePropagator_inv_four_mul_pi_sq_smul_laplacianSymbol_le`).
* *The homogeneous Strichartz estimate.* The mixed norms of $`\exp(itc\Delta) f` are those of
  $`S(t) f` divided by $`|c|^{1/q}` ({name}`TauCeti.eLpNorm_eLpNorm_phasePropagator_smul`), so for
  every admissible pair $`(q, r)` there is $`C` with
  $`\|\exp(itc\Delta) f\|_{L^q_t L^r_x} \le C \|f\|_2`
  ({forward}`TauCeti.exists_eLpNorm_eLpNorm_phasePropagator_smul_laplacianSymbol_le`).
* *Duhamel's formula.* For $`c \ne 0` and every forcing $`G`, the Duhamel expression
  $`u(t) = \exp(itc\Delta) f - i \int_0^t \exp(i(t - s)c\Delta) G(s)\, ds` equals $`v(ct)` for the
  Duhamel expression $`v =` {name}`TauCeti.schrodingerDuhamel` applied to $`f` and $`G'` with the
  rescaled forcing $`G'(\sigma) = c^{-1} G(c^{-1} \sigma)`
  ({forward}`TauCeti.phasePropagator_smul_laplacianSymbol_sub_integral_eq_schrodingerDuhamel`). This
  is an identity of integral expressions and assumes no regularity of $`G`. When $`G` is locally
  integrable, $`u` and $`v` are the mild solutions of $`i \partial_t u + c \Delta u = G`,
  $`u(0) = f`, and of $`i \partial_t v + \Delta v = G'`, $`v(0) = f`.
* *The inhomogeneous Strichartz estimate.* For $`c > 0` and two admissible pairs $`(q, r)` and
  $`(q_1, r_1)` there is $`C` such that on every interval of times $`J \subseteq [0, \infty)`
  containing $`0`, $`\|u\|_{L^q(J; L^r)} \le C (\|f\|_2 + \|G\|_{L^{p_1}(J; L^{r_1'})})`, with $`C`
  independent of $`J`
  ({forward}`TauCeti.exists_eLpNorm_eLpNorm_phasePropagator_smul_laplacianSymbol_sub_integral_le`).
  The time rescaling multiplies the norm of $`u` by $`c^{-1/q}` and the norm of the rescaled forcing
  by $`c^{1/p_1 - 1}`, which converts the constant of the estimate for
  $`i \partial_t v + \Delta v = G'`, {name}`TauCeti.exists_eLpNorm_eLpNorm_schrodingerDuhamel_le`.

## References

* T. Tao, _Nonlinear Dispersive Equations: Local and Global Analysis_, CBMS Regional Conference
  Series in Mathematics 106, AMS, 2006, Section 2.2 (the kernel of $`\exp(it\Delta/2)`) and Theorem
  2.3.
-/

public section

noncomputable section

open MeasureTheory Set Complex Real
open scoped ENNReal NNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-! ### The dispersive estimate -/

/-- *The dispersive estimate for $`\exp(itc\Delta)`.* For $`ct \ne 0` and integrable $`f \in L^2`,
$`\|\exp(itc\Delta) f\|_\infty \le (4\pi|ct|)^{-n/2} \|f\|_1`. -/
theorem eLpNorm_phasePropagator_smul_laplacianSymbol_le {c t : ℝ} (hct : c * t ≠ 0)
    (f : Lp F 2 (volume : Measure E)) (hf : Integrable f) :
    eLpNorm (phasePropagator F (c • laplacianSymbol) t f) ∞ volume ≤
      ENNReal.ofReal ((4 * π * |c * t|) ^ (-(Module.finrank ℝ E : ℝ) / 2)) *
        eLpNorm f 1 volume := by
  rw [phasePropagator_smul]
  exact eLpNorm_schrodingerPropagator_le hct f hf

/-- *Tao's kernel of $`\exp(it\Delta/2)`.* For $`t \ne 0` and integrable $`f \in L^2`, the
propagator $`\exp(it\Delta/2)` of $`i \partial_t u + \Delta u / 2 = 0` is convolution with
$`(2\pi i t)^{-n/2} \exp(i\|x\|^2/(2t))`:

$`\exp(it\Delta/2) f (x) = \int (2\pi i t)^{-n/2} \exp(i\|x - y\|^2/(2t)) f(y)\, dy`

for almost every $`x`. This is $`S(t/2)`, convolution with
{lean}`TauCeti.schrodingerKernel (E := E) (t / 2)`. -/
theorem phasePropagator_half_laplacianSymbol_ae_eq_integral {t : ℝ} (ht : t ≠ 0)
    (f : Lp F 2 (volume : Measure E)) (hf : Integrable f) :
    phasePropagator F ((2⁻¹ : ℝ) • laplacianSymbol) t f =ᵐ[volume] fun x ↦
      ∫ y, (((2 * π * t * I) ^ ((Module.finrank ℝ E : ℂ) / 2))⁻¹ *
        cexp (((‖x - y‖ ^ 2 / (2 * t) : ℝ) : ℂ) * I)) • f y := by
  rw [phasePropagator_smul]
  have h₁ : (4 * π * (2⁻¹ * t) * I : ℂ) = 2 * π * t * I := by ring
  have h₂ (y : ℝ) : y / (4 * (2⁻¹ * t)) = y / (2 * t) := by ring_nf
  filter_upwards [schrodingerPropagator_ae_eq_integral
    (mul_ne_zero (by norm_num : (2⁻¹ : ℝ) ≠ 0) ht) f hf] with x hx
  rw [hx]
  simp only [schrodingerKernel_apply, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_ofNat,
    h₁, h₂]

/-- *Tao's dispersive estimate for $`\exp(it\Delta/2)`.* For $`t \ne 0` and integrable $`f \in L^2`,
$`\|\exp(it\Delta/2) f\|_\infty \le (2\pi|t|)^{-n/2} \|f\|_1`, the modulus of the kernel
$`(2\pi i t)^{-n/2} \exp(i\|x\|^2/(2t))`. -/
theorem eLpNorm_phasePropagator_half_laplacianSymbol_le {t : ℝ} (ht : t ≠ 0)
    (f : Lp F 2 (volume : Measure E)) (hf : Integrable f) :
    eLpNorm (phasePropagator F ((2⁻¹ : ℝ) • laplacianSymbol) t f) ∞ volume ≤
      ENNReal.ofReal ((2 * π * |t|) ^ (-(Module.finrank ℝ E : ℝ) / 2)) * eLpNorm f 1 volume := by
  have h : 4 * π * |2⁻¹ * t| = 2 * π * |t| := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]
    ring
  simpa only [h] using
    eLpNorm_phasePropagator_smul_laplacianSymbol_le (mul_ne_zero (by norm_num : (2⁻¹ : ℝ) ≠ 0) ht)
      f hf

/-- *The dispersive constant of $`\exp(itc\Delta)` is sharp at every time.* If
$`\|\exp(itc\Delta) f\|_\infty \le B \|f\|_1` for every integrable $`f \in L^2`, then
$`B \ge (4\pi|ct|)^{-n/2}`, the constant of
{name}`TauCeti.eLpNorm_phasePropagator_smul_laplacianSymbol_le` for $`ct \ne 0`. -/
theorem ofReal_four_mul_pi_mul_abs_rpow_le_of_eLpNorm_phasePropagator_smul_laplacianSymbol_le
    {c t : ℝ} {B : ℝ≥0∞}
    (h : ∀ f : Lp ℂ 2 (volume : Measure E), Integrable f volume →
      eLpNorm (phasePropagator ℂ (c • laplacianSymbol) t f) ∞ volume ≤ B * eLpNorm f 1 volume) :
    ENNReal.ofReal ((4 * π * |c * t|) ^ (-(Module.finrank ℝ E : ℝ) / 2)) ≤ B := by
  simp only [phasePropagator_smul] at h
  exact ofReal_four_mul_pi_mul_abs_rpow_le_of_eLpNorm_schrodingerPropagator_le h

/-! ### The normalization without $`4\pi^2` -/

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The phase $`(4\pi^2)^{-1} \Delta` has the symbol $`\exp(-it\|\xi\|^2)`: it is the Schrödinger
group written without the factor $`4\pi^2` that Mathlib's normalization of the Fourier transform
puts into the symbol of the Laplacian. -/
theorem phaseSymbol_inv_four_mul_pi_sq_smul_laplacianSymbol (t : ℝ) (ξ : E) :
    phaseSymbol ((4 * π ^ 2)⁻¹ • laplacianSymbol) t ξ = cexp (((-(t * ‖ξ‖ ^ 2) : ℝ) : ℂ) * I) := by
  rw [phaseSymbol_apply, smul_apply, laplacianSymbol_apply, smul_eq_mul]
  congr 3
  field_simp

/-- *The kernel of $`\exp(-it\|\xi\|^2)`.* For $`t \ne 0` and integrable $`f \in L^2`, the Fourier
multiplier with symbol $`\exp(-it\|\xi\|^2)`
({name}`TauCeti.phaseSymbol_inv_four_mul_pi_sq_smul_laplacianSymbol`) is convolution with
$`(it/\pi)^{-n/2} \exp(i\pi^2\|x\|^2/t)`:

$`\exp(it(4\pi^2)^{-1}\Delta) f (x) = \int (it/\pi)^{-n/2} \exp(i\pi^2\|x - y\|^2/t) f(y)\, dy`

for almost every $`x`. This is $`S(t/(4\pi^2))`, convolution with
{lean}`TauCeti.schrodingerKernel (E := E) (t / (4 * π ^ 2))`, of modulus $`(\pi/|t|)^{n/2}`
rather than the modulus $`(4\pi|t|)^{-n/2}` of the kernel of $`S(t)`. -/
theorem phasePropagator_inv_four_mul_pi_sq_smul_laplacianSymbol_ae_eq_integral {t : ℝ}
    (ht : t ≠ 0) (f : Lp F 2 (volume : Measure E)) (hf : Integrable f) :
    phasePropagator F ((4 * π ^ 2)⁻¹ • laplacianSymbol) t f =ᵐ[volume] fun x ↦
      ∫ y, (((t / π * I) ^ ((Module.finrank ℝ E : ℂ) / 2))⁻¹ *
        cexp (((π ^ 2 * ‖x - y‖ ^ 2 / t : ℝ) : ℂ) * I)) • f y := by
  rw [phasePropagator_smul]
  have h₁ : 4 * (π : ℂ) * ((4 * (π : ℂ) ^ 2)⁻¹ * t) * I = t / π * I := by
    field_simp
  have h₂ (y : ℝ) : y / (4 * ((4 * π ^ 2)⁻¹ * t)) = π ^ 2 * y / t := by
    field_simp
  have hct : (4 * π ^ 2)⁻¹ * t ≠ 0 := mul_ne_zero (inv_ne_zero (by positivity)) ht
  filter_upwards [schrodingerPropagator_ae_eq_integral hct f hf] with x hx
  rw [hx]
  simp only [schrodingerKernel_apply, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_pow,
    Complex.ofReal_ofNat, h₁, h₂]

/-- *The normalization without $`4\pi^2` fails the dispersive constant $`(4\pi|t|)^{-n/2}`.* In
positive dimension, the Fourier multiplier with symbol $`\exp(-it\|\xi\|^2)` does not satisfy
$`\|\exp(it(4\pi^2)^{-1}\Delta) f\|_\infty \le (4\pi|t|)^{-n/2} \|f\|_1` for every integrable
$`f \in L^2`. For $`t \ne 0` its sharp constant is $`(\pi/|t|)^{n/2}`
({name}`TauCeti.eLpNorm_phasePropagator_smul_laplacianSymbol_le` and
{name}`TauCeti.ofReal_four_mul_pi_mul_abs_rpow_le_of_eLpNorm_phasePropagator_smul_laplacianSymbol_le`),
which exceeds $`(4\pi|t|)^{-n/2}` because $`4\pi^2 > 1`. At $`t = 0` the propagator is the identity
and the constant $`0^{-n/2} = 0` fails too. -/
theorem not_forall_eLpNorm_phasePropagator_inv_four_mul_pi_sq_smul_laplacianSymbol_le
    [Nontrivial E] (t : ℝ) :
    ¬ ∀ f : Lp ℂ 2 (volume : Measure E), Integrable f volume →
      eLpNorm (phasePropagator ℂ ((4 * π ^ 2)⁻¹ • laplacianSymbol) t f) ∞ volume ≤
        ENNReal.ofReal ((4 * π * |t|) ^ (-(Module.finrank ℝ E : ℝ) / 2)) *
          eLpNorm f 1 volume := by
  intro h
  have hn : (0 : ℝ) < Module.finrank ℝ E := Nat.cast_pos.2 Module.finrank_pos
  rcases eq_or_ne t 0 with rfl | ht
  · -- At `t = 0` the bound reads `‖g‖_∞ ≤ 0` for the Gaussian `g(x) = exp(-‖x‖²)`.
    set g : SchwartzMap E ℂ := SchwartzMap.gaussian (b := 1) (by simp)
    have hg : Integrable (g.toLp 2 (μ := volume)) volume :=
      (g.integrable (μ := volume)).congr (g.coeFn_toLp two_ne_zero volume).symm
    have h0 := h _ hg
    rw [phasePropagator_zero, ContinuousLinearMap.id_apply, abs_zero, mul_zero,
      Real.zero_rpow (by linarith), ENNReal.ofReal_zero, zero_mul, nonpos_iff_eq_zero,
      eLpNorm_congr_ae (g.coeFn_toLp two_ne_zero volume), SchwartzMap.eLpNorm_gaussian_top] at h0
    exact one_ne_zero h0
  have hle :=
    ofReal_four_mul_pi_mul_abs_rpow_le_of_eLpNorm_phasePropagator_smul_laplacianSymbol_le h
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at hle
  refine hle.not_gt (Real.rpow_lt_rpow_of_neg (by positivity) ?_ ?_)
  · -- `4π |t / (4π²)| = |t| / π < 4π |t|`, since `1 < 4π²`.
    have hπ : 1 < 4 * π ^ 2 := by nlinarith [Real.two_le_pi]
    rw [abs_mul, abs_inv, abs_of_pos (by positivity : (0 : ℝ) < 4 * π ^ 2)]
    calc 4 * π * ((4 * π ^ 2)⁻¹ * |t|) = 4 * π * |t| / (4 * π ^ 2) := by ring
      _ < 4 * π * |t| := div_lt_self (by positivity) hπ
  · linarith

/-! ### Strichartz estimates -/

variable {q q₁ p₁ r r₁ r₁' : ℝ≥0∞}

/-- *The Strichartz estimate for $`\exp(itc\Delta)`* at every admissible pair, for $`c \ne 0`, in
every dimension $`n \ge 1`: $`2 \le q \le \infty` and $`2 / q + n / r = n / 2`, with $`n \ge 3` when
$`q = 2`. There is $`C` such that for every $`f \in L^2(E)`,

$`\|\exp(itc\Delta) f\|_{L^q_t L^r_x} \le C \|f\|_2`.

For $`c = 1/2` this is the homogeneous estimate of Tao's Theorem 2.3. -/
theorem exists_eLpNorm_eLpNorm_phasePropagator_smul_laplacianSymbol_le {c : ℝ} (hc : c ≠ 0)
    (hE : 0 < Module.finrank ℝ E) (hq : 2 ≤ q) (hn : q = 2 → 2 < Module.finrank ℝ E)
    (hqr : 2 * (q⁻¹).toReal + Module.finrank ℝ E * (r⁻¹).toReal = Module.finrank ℝ E / 2) :
    ∃ C : ℝ≥0, ∀ f : Lp ℂ 2 (volume : Measure E),
      eLpNorm (fun t ↦ eLpNorm (phasePropagator ℂ (c • laplacianSymbol) t f) r volume) q volume ≤
        C * ‖f‖ₑ := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_eLpNorm_schrodingerPropagator_le hE hq hn hqr
  refine ⟨(|c| ^ (1 / q.toReal))⁻¹.toNNReal * C, fun f ↦ ?_⟩
  refine (eLpNorm_eLpNorm_phasePropagator_smul hc f q r).trans_le ?_
  rw [ENNReal.coe_mul, mul_assoc]
  exact mul_le_mul_right (hC f) _

/-- *Duhamel's formula for $`i \partial_t u + c \Delta u = G`.* For $`c \ne 0` and every forcing
{lean}`G`, the Duhamel expression

$`u(t) = \exp(itc\Delta) f - i \int_0^t \exp(i(t - s)c\Delta) G(s)\, ds`

equals $`v(ct)` for the Duhamel expression $`v =` {name}`TauCeti.schrodingerDuhamel` applied to $`f`
and $`G'` with the rescaled forcing $`G'(\sigma) = c^{-1} G(c^{-1} \sigma)`. This is an identity of
integral expressions and assumes no regularity of {lean}`G`. When {lean}`G` is locally integrable,
$`u` is the mild solution of $`i \partial_t u + c \Delta u = G`, $`u(0) = f`, and $`v` that of
$`i \partial_t v + \Delta v = G'`, $`v(0) = f`. -/
theorem phasePropagator_smul_laplacianSymbol_sub_integral_eq_schrodingerDuhamel {c : ℝ}
    (hc : c ≠ 0) (f : Lp F 2 (volume : Measure E)) (G : ℝ → Lp F 2 (volume : Measure E))
    (t : ℝ) :
    phasePropagator F (c • laplacianSymbol) t f -
        I • ∫ s in (0 : ℝ)..t, phasePropagator F (c • laplacianSymbol) (t - s) (G s) =
      schrodingerDuhamel f (fun σ ↦ c⁻¹ • G (c⁻¹ * σ)) (c * t) := by
  simp only [phasePropagator_smul, schrodingerDuhamel_def, ← schrodingerPropagator_def]
  congr 2
  -- Substitute `σ = c s` in the Duhamel integral.
  set g : ℝ → Lp F 2 (volume : Measure E) := fun σ ↦
    schrodingerPropagator F (c * t - σ) (c⁻¹ • G (c⁻¹ * σ))
  have hg : (fun s ↦ g (c * s)) = fun s ↦ c⁻¹ • schrodingerPropagator F (c * (t - s)) (G s) := by
    funext s
    simp only [g, inv_mul_cancel_left₀ hc, mul_sub, ContinuousLinearMap.map_smul_of_tower]
  have h := intervalIntegral.integral_comp_mul_left (a := 0) (b := t) g hc
  rw [hg, intervalIntegral.integral_smul, mul_zero] at h
  exact smul_right_injective _ (inv_ne_zero hc) h

/-- *The Strichartz estimate for $`i \partial_t u + c \Delta u = G`* for any two admissible pairs,
for $`c > 0`, in every dimension $`n \ge 1`: $`2 \le q, q_1 \le \infty` with
$`2 / q + n / r = n / 2` and $`2 / q_1 + n / r_1 = n / 2`, and $`n \ge 3` when $`q = 2` or
$`q_1 = 2`, where {lean}`p₁` and {lean}`r₁'` are the Hölder conjugates of {lean}`q₁` and {lean}`r₁`.
There is $`C` such that for every interval of times $`J \subseteq [0, \infty)` containing $`0`, such
as $`[0, T]` or $`[0, \infty)`, every initial value $`f \in L^2(E)` and every forcing term
$`G : \mathbb{R} \to L^2(E)` integrable on $`J`, the mild solution

$`u(t) = \exp(itc\Delta) f - i \int_0^t \exp(i(t - s)c\Delta) G(s)\, ds`

of $`i \partial_t u + c \Delta u = G`, $`u(0) = f`, satisfies

$`\|u\|_{L^q(J; L^r)} \le C (\|f\|_2 + \|G\|_{L^{p_1}(J; L^{r_1'})})`.

The constant does not depend on $`J`. For $`c = 1/2` this is the forward-in-time case
($`J \subseteq [0, \infty)`, initial time $`0`) of Tao's Theorem 2.3. -/
theorem exists_eLpNorm_eLpNorm_phasePropagator_smul_laplacianSymbol_sub_integral_le {c : ℝ}
    (hc : 0 < c) [p₁.HolderConjugate q₁] [r₁'.HolderConjugate r₁] (hE : 0 < Module.finrank ℝ E)
    (hq : 2 ≤ q) (hn : q = 2 → 2 < Module.finrank ℝ E)
    (hqr : 2 * (q⁻¹).toReal + Module.finrank ℝ E * (r⁻¹).toReal = Module.finrank ℝ E / 2)
    (hq₁ : 2 ≤ q₁) (hn₁ : q₁ = 2 → 2 < Module.finrank ℝ E)
    (hqr₁ : 2 * (q₁⁻¹).toReal + Module.finrank ℝ E * (r₁⁻¹).toReal = Module.finrank ℝ E / 2) :
    ∃ C : ℝ≥0, ∀ (f : Lp ℂ 2 (volume : Measure E)) (G : ℝ → Lp ℂ 2 (volume : Measure E))
      (J : Set ℝ) [J.OrdConnected], 0 ∈ J → J ⊆ Ici 0 → IntegrableOn G J →
      eLpNorm (fun t ↦ eLpNorm ((phasePropagator ℂ (c • laplacianSymbol) t f -
          I • ∫ s in (0 : ℝ)..t, phasePropagator ℂ (c • laplacianSymbol) (t - s) (G s) :
            Lp ℂ 2 (volume : Measure E)) : E → ℂ) r volume) q (volume.restrict J) ≤
        C * (‖f‖ₑ + eLpNorm (fun s ↦ eLpNorm (G s) r₁' volume) p₁ (volume.restrict J)) := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_eLpNorm_schrodingerDuhamel_le (p₁ := p₁) (r₁' := r₁') hE hq
    hn hqr hq₁ hn₁ hqr₁
  -- The factors by which the time rescaling `t ↦ c t` changes the two mixed norms.
  set a : ℝ := (c ^ (1 / q.toReal))⁻¹
  set b : ℝ := c⁻¹ * (c⁻¹ ^ (1 / p₁.toReal))⁻¹
  refine ⟨a.toNNReal * C * (1 + b.toNNReal), fun f G J hJc hJ0 hJ hG ↦ ?_⟩
  -- The solution is `v(c t)` for the Duhamel solution `v` with data `f` and the rescaled forcing
  -- `G'(σ) = c⁻¹ G(c⁻¹ σ)`, on the rescaled interval `K = c J`.
  set K := (c⁻¹ * ·) ⁻¹' J
  have hKc : K.OrdConnected := hJc.preimage_mono (monotone_mul_left_of_nonneg (by positivity))
  have hK : K ⊆ Ici 0 := fun σ hσ ↦
    (mul_nonneg_iff_of_pos_left (inv_pos.2 hc)).1 (mem_Ici.1 (hJ hσ))
  have hJK : J = (c * ·) ⁻¹' K := by
    ext t
    simp [K, inv_mul_cancel_left₀ hc.ne']
  have hv := hC f (fun σ ↦ c⁻¹ • G (c⁻¹ * σ)) K (by simpa [K] using hJ0) hK
    ((hG.comp_smul_preimage (inv_ne_zero hc.ne')).smul c⁻¹)
  -- The rescaled forcing costs `c⁻¹` from the scalar and `c ^ (1/p₁)` from rescaling time.
  have hGdil := Measure.eLpNorm_comp_smul_restrict_preimage (volume : Measure ℝ)
    (fun σ ↦ eLpNorm (G σ) r₁' volume) (inv_ne_zero hc.ne') p₁ J
  simp only [smul_eq_mul, Module.finrank_self, Nat.cast_one, abs_inv, abs_of_pos hc] at hGdil
  rw [eLpNorm_eLpNorm_const_smul c⁻¹ (fun σ ↦ G (c⁻¹ * σ))
    (ENNReal.HolderConjugate.ne_zero p₁ q₁), hGdil, Real.eNorm_eq_ofReal (by positivity),
    ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)] at hv
  -- Rescaling time by `c` on the line costs `c ^ (-1/q)`.
  have hdil := Measure.eLpNorm_comp_smul_restrict_preimage (volume : Measure ℝ)
    (fun τ ↦ eLpNorm (schrodingerDuhamel f (fun σ ↦ c⁻¹ • G (c⁻¹ * σ)) τ) r volume) hc.ne' q K
  simp only [smul_eq_mul, Module.finrank_self, Nat.cast_one, abs_of_pos hc, ← hJK] at hdil
  simp_rw [phasePropagator_smul_laplacianSymbol_sub_integral_eq_schrodingerDuhamel hc.ne', hdil]
  set X := eLpNorm (fun s ↦ eLpNorm (G s) r₁' volume) p₁ (volume.restrict J)
  have hX : ‖f‖ₑ + ENNReal.ofReal b * X ≤ (1 + ENNReal.ofReal b) * (‖f‖ₑ + X) := by
    rw [add_mul, one_mul, mul_add]
    gcongr
    exacts [le_self_add, le_add_self]
  calc ENNReal.ofReal a * eLpNorm (fun τ ↦ eLpNorm (schrodingerDuhamel f
          (fun σ ↦ c⁻¹ • G (c⁻¹ * σ)) τ) r volume) q (volume.restrict K)
      ≤ ENNReal.ofReal a * (C * ((1 + ENNReal.ofReal b) * (‖f‖ₑ + X))) := by
        gcongr
        exact hv.trans (by gcongr)
    _ = _ := by
        rw [ENNReal.ofReal, ENNReal.ofReal]
        push_cast
        ring

end TauCeti
