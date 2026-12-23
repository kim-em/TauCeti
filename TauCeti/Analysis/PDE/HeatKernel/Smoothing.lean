/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.HeatKernel.OffDiagonal
public import TauCeti.Analysis.PDE.HeatKernel.HeatEquation
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import TauCeti.Analysis.Convolution.Young
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.PDE.HeatKernel.Derivatives
import scripts.DocRoles

set_option doc.verso true

/-!
# Smoothing by the heat semigroup

Convolution with the heat kernel sends $`L^p` data to bounded functions at every positive time.
In dimension $`n`, the estimate is

$`\|K_t \star f\|_\infty \le (4\pi t)^{-n/(2p)} \|f\|_p`.

The pointwise convolution estimate includes both endpoints $`p = 1` and $`p = \infty`, and allows
Banach-space-valued data. For $`p < \infty` it also bounds the essentially bounded representative of
the existing $`L^p` heat semigroup. These estimates quantify instantaneous improvement of
integrability, unlike the $`L^p` contraction estimate. Splitting the evolution into two positive
time steps then gives a smooth representative for every $`L^p` datum with $`p < \infty`.

The kernel estimate uses its mass one and its pointwise bound by $`(4\pi t)^{-n/2}`; it does not
assert the optimal constant for intermediate exponents.

The same splitting gives the *smoothing estimates* in every $`L^p`, $`1 \le p < \infty`: the smooth
representative $`u` of $`e^{t\Delta} f` satisfies

$`\|D^m u\|_q \le C t^{-m/2 - (n/2)(1/p - 1/q)} \|f\|_p` for $`p \le q \le \infty`,

with $`C` depending only on $`m` and the dimension. The derivatives of $`K_{t/2} \star g` are the
convolutions $`D^m K_{t/2} \star g`, so Young's inequality bounds them by
$`\|D^m K_{t/2}\|_{L^1} \|g\|_q`, the kernel bound $`\|D^m K_s\|_{L^1} \le C s^{-m/2}` supplies the
derivative power of $`t`, and the off-diagonal estimates of the semigroup control $`\|g\|_q` for
$`g = e^{(t/2)\Delta} f`. For $`m = 2` and $`q = p` this bounds $`\|\Delta u\|_p` by
$`C t^{-1} \|f\|_p`. For essentially bounded data the estimate holds directly, including
$`p = \infty`.

## Main declarations

* {forward}`TauCeti.heatKernel_convolution_heatKernel_convolution`: the semigroup law
  $`K_s \star (K_t \star f) = K_{s+t} \star f` at every point, for $`f \in L^p` and
  $`1 \le p \le \infty`.
* {forward}`TauCeti.enorm_heatKernel_convolution_le`,
  {forward}`TauCeti.eLpNorm_heatSemigroup_top_le`: ultracontractivity.
* {forward}`TauCeti.exists_contDiff_ae_eq_heatSemigroup`: the smooth representative.
* {forward}`TauCeti.eLpNorm_iteratedFDeriv_heatKernel_convolution_le`,
  {forward}`TauCeti.exists_eLpNorm_iteratedFDeriv_heatKernel_convolution_le`: the $`L^p` bounds on
  the derivatives of $`K_t \star g` for essentially bounded $`g`.
* {forward}`TauCeti.exists_eLpNorm_iteratedFDeriv_le_of_ae_eq_heatSemigroup_of_le`: the off-diagonal
  derivative estimates for the heat semigroup.
* {forward}`TauCeti.exists_eLpNorm_iteratedFDeriv_le_of_ae_eq_heatSemigroup`: their diagonal
  specialization.
* {forward}`TauCeti.exists_eLpNorm_laplacian_le_of_ae_eq_heatSemigroup`: the $`L^p` bound on the
  Laplacian.

## References

* L. C. Evans, _Partial Differential Equations_, 2nd ed., §2.3.1.
* E. B. Davies, _Heat Kernels and Spectral Theory_, Chapter 2 (ultracontractivity).
-/

public section

noncomputable section

namespace TauCeti

open InnerProductSpace Laplacian MeasureTheory Real
open scoped Convolution ENNReal NNReal

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- *Pointwise heat smoothing.* For $`1 \le p \le \infty`,
$`\|(K_t \star f)(x)\| \le (4\pi t)^{-n/(2p)} \|f\|_p`, including $`p = 1, \infty`.
The $`L^p` norm is written as an extended norm so the estimate also applies to measurable data
without an integrability assumption. -/
theorem enorm_heatKernel_convolution_le {t : ℝ} (ht : 0 < t) {p : ℝ≥0∞}
    (hp : 1 ≤ p) {f : E → F} (hf : AEStronglyMeasurable f volume) (x : E) :
    ‖(heatKernel t ⋆ f) x‖ₑ ≤
      ENNReal.ofReal ((4 * π * t) ^ (-(Module.finrank ℝ E : ℝ) / (2 * p.toReal))) *
        eLpNorm f p volume := by
  let q := ENNReal.conjExponent p
  have : q.HolderConjugate p := (ENNReal.HolderConjugate.conjExponent hp).symm
  have h := eNorm_convolution_le (p := q) (q := p) (.lsmul ℝ ℝ)
    ((contDiff_heatKernel (k := ⊤) t).continuous.aestronglyMeasurable) hf x
  have hi : 1 / q.toReal + 1 / p.toReal = 1 := by
    have hi := congrArg ENNReal.toReal (ENNReal.HolderConjugate.inv_add_inv_eq_one q p)
    rw [ENNReal.toReal_add
      (ENNReal.inv_ne_top.mpr (ENNReal.HolderConjugate.pos q p).ne')
      (ENNReal.inv_ne_top.mpr (ENNReal.HolderConjugate.pos p q).ne')] at hi
    simpa only [ENNReal.toReal_inv, ENNReal.toReal_one, one_div] using hi
  have he : -(Module.finrank ℝ E : ℝ) / 2 * (1 - 1 / q.toReal) =
      -(Module.finrank ℝ E : ℝ) / (2 * p.toReal) := by
    rw [show 1 - 1 / q.toReal = 1 / p.toReal by linarith]
    ring
  calc ‖(heatKernel t ⋆ f) x‖ₑ ≤
      eLpNorm (heatKernel t : E → ℝ) q volume * eLpNorm f p volume := by
        grw [ContinuousLinearMap.opENorm_lsmul_le, one_mul] at h
        exact h
    _ ≤ ENNReal.ofReal ((4 * π * t) ^
        (-(Module.finrank ℝ E : ℝ) / (2 * p.toReal))) * eLpNorm f p volume := by
          rw [← he]
          gcongr
          exact eLpNorm_heatKernel_le ht (ENNReal.HolderConjugate.one_le q p)

/-- *The semigroup law for the heat flow of $`L^p` data.* For $`f \in L^p`, $`1 \le p \le \infty`,
the identity $`K_s \star (K_t \star f) = K_{s+t} \star f` holds at every point, not just almost
everywhere. -/
theorem heatKernel_convolution_heatKernel_convolution [CompleteSpace F] {s t : ℝ} (hs : 0 < s)
    (ht : 0 < t) {p : ℝ≥0∞} (hp : 1 ≤ p) {f : E → F} (hf : MemLp f p volume) :
    heatKernel s ⋆ (heatKernel t ⋆ f) = heatKernel (s + t) ⋆ f := by
  have : (ENNReal.conjExponent p).HolderConjugate p :=
    (ENNReal.HolderConjugate.conjExponent hp).symm
  have htn : Integrable (fun x : E ↦ ‖heatKernel t x‖) := (integrable_heatKernel ht).norm
  rw [← heatKernel_convolution_heatKernel hs ht]
  ext x
  exact (convolution_assoc (.lsmul ℝ ℝ) (.lsmul ℝ ℝ) (.lsmul ℝ ℝ) (.lsmul ℝ ℝ)
    (fun a b c ↦ mul_smul a b c) (integrable_heatKernel hs).aestronglyMeasurable
    (integrable_heatKernel ht).aestronglyMeasurable hf.aestronglyMeasurable
    ((integrable_heatKernel hs).ae_convolution_exists _ (integrable_heatKernel ht))
    (htn.ae_convolution_exists_of_memLp _ hf.norm hp)
    (ConvolutionExists.of_memLp_memLp _ (memLp_heatKernel hs (q := ENNReal.conjExponent p)
      (by simp [ENNReal.conjExponent])).norm
      (htn.memLp_convolution _ hf.norm hp) x)).symm

/-- *Ultracontractivity of the heat semigroup.* At every positive time its $`L^p` output
is essentially bounded, with $`\|e^{t\Delta} f\|_\infty \le (4\pi t)^{-n/(2p)} \|f\|_p`. -/
theorem eLpNorm_heatSemigroup_top_le [CompleteSpace F] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) {t : ℝ≥0} (ht : t ≠ 0)
    (f : Lp F p (volume : Measure E)) :
    eLpNorm (heatSemigroup hp t f) ∞ volume ≤
      ENNReal.ofReal ((4 * π * (t : ℝ)) ^
        (-(Module.finrank ℝ E : ℝ) / (2 * p.toReal))) * eLpNorm f p volume := by
  rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable _)]
  apply eLpNormEssSup_le_of_ae_eNorm_bound
  filter_upwards [heatSemigroup_ae_eq_convolution_coeFn hp ht f] with x hx
  rw [hx]
  exact enorm_heatKernel_convolution_le (by positivity) Fact.out (Lp.aestronglyMeasurable f) x

/-- *$`L^p` bounds on the derivatives of a heat convolution.* If {lean}`g` is essentially bounded,
then for $`t > 0` and $`1 \le p \le \infty`,
$`\|D^m (K_t \star g)\|_p \le \|D^m K_t\|_{L^1} \|g\|_p`. The essential bound on {lean}`g` only
makes $`K_t \star g` smooth; it does not enter the estimate. -/
theorem eLpNorm_iteratedFDeriv_heatKernel_convolution_le {t M : ℝ} (ht : 0 < t) {g : E → F}
    (hg : AEStronglyMeasurable g volume) (hM : ∀ᵐ y, ‖g y‖ ≤ M) (m : ℕ) {p : ℝ≥0∞}
    (hp : 1 ≤ p) :
    eLpNorm (iteratedFDeriv ℝ m (heatKernel t ⋆ g)) p volume ≤
      ENNReal.ofReal (∫ z, ‖iteratedFDeriv ℝ m (heatKernel t : E → ℝ) z‖) *
        eLpNorm g p volume := by
  set L := ContinuousMultilinearMap.smulRightL ℝ (fun _ : Fin m => E) F
  -- `D^m (K_t ⋆ g)` is the convolution of `D^m K_t` with `g` along `L : (A, b) ↦ A ⊗ b`.
  have hconv : iteratedFDeriv ℝ m (heatKernel t ⋆ g) =
      iteratedFDeriv ℝ m (heatKernel t : E → ℝ) ⋆[L, volume] g := by
    ext1 x
    rw [iteratedFDeriv_heatKernel_convolution ht hg hM m x, convolution_def]
    simp only [L, ContinuousMultilinearMap.smulRightL_apply]
  have hK := integrable_iteratedFDeriv_heatKernel (E := E) ht m
  have hL : ‖L‖ₑ ≤ 1 := by
    rw [← ofReal_norm, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal ContinuousMultilinearMap.norm_smulRightL_le
  rw [hconv]
  calc eLpNorm (iteratedFDeriv ℝ m (heatKernel t : E → ℝ) ⋆[L, volume] g) p volume
      ≤ ‖L‖ₑ * eLpNorm (iteratedFDeriv ℝ m (heatKernel t : E → ℝ)) 1 volume *
          eLpNorm g p volume := eLpNorm_convolution_le L hK.aestronglyMeasurable hg hp
    _ ≤ 1 * eLpNorm (iteratedFDeriv ℝ m (heatKernel t : E → ℝ)) 1 volume *
          eLpNorm g p volume := by gcongr
    _ = ENNReal.ofReal (∫ z, ‖iteratedFDeriv ℝ m (heatKernel t : E → ℝ) z‖) *
          eLpNorm g p volume := by
        rw [one_mul, eLpNorm_one_eq_lintegral_eNorm hK.aestronglyMeasurable,
          ofReal_integral_norm_eq_lintegral_eNorm hK]

/-- *Heat smoothing of essentially bounded data, in every $`L^p`.* For each order {lean}`m` there is
a constant $`C`, depending only on {lean}`m` and the dimension, such that for every $`t > 0`, every
essentially bounded $`g` and every $`1 \le p \le \infty`,
$`\|D^m (K_t \star g)\|_p \le C t^{-m/2} \|g\|_p`. -/
theorem exists_eLpNorm_iteratedFDeriv_heatKernel_convolution_le (m : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ ⦃t M : ℝ⦄, 0 < t → ∀ ⦃g : E → F⦄, AEStronglyMeasurable g volume →
      (∀ᵐ y, ‖g y‖ ≤ M) → ∀ ⦃p : ℝ≥0∞⦄, 1 ≤ p →
        eLpNorm (iteratedFDeriv ℝ m (heatKernel t ⋆ g)) p volume ≤
          ENNReal.ofReal (C * t ^ (-(m : ℝ) / 2)) * eLpNorm g p volume := by
  obtain ⟨C, hC⟩ := exists_integral_norm_iteratedFDeriv_heatKernel_le (E := E) m
  have hC₀ : 0 ≤ C := by
    have h := hC 1 one_pos
    rw [one_rpow, mul_one] at h
    exact (integral_nonneg fun _ => norm_nonneg _).trans h
  refine ⟨C, hC₀, fun t M ht g hg hM p hp => ?_⟩
  grw [eLpNorm_iteratedFDeriv_heatKernel_convolution_le ht hg hM m hp, hC t ht]

variable [CompleteSpace F]

/-- The essential bound of the heat semigroup at a positive time, as a pointwise almost-everywhere
bound by a real number. -/
private theorem ae_norm_heatSemigroup_le {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) {t : ℝ≥0}
    (ht : t ≠ 0) (f : Lp F p (volume : Measure E)) :
    ∀ᵐ x ∂volume, ‖heatSemigroup hp t f x‖ ≤
      (eLpNorm (heatSemigroup hp t f : E → F) ∞ volume).toReal := by
  have hg : MemLp (heatSemigroup hp t f : E → F) ∞ volume :=
    (memLp_iff_eLpNorm_of_ne_zero ENNReal.top_ne_zero).2
      ((eLpNorm_heatSemigroup_top_le hp ht f).trans_lt (by finiteness))
  simpa only [toReal_eLpNorm] using ae_le_lpNorm_exponent_top hg

/-- *Instantaneous smoothness for $`L^p` data.* At every positive time the heat semigroup
has a smooth representative. No boundedness of the initial datum is required. -/
theorem exists_contDiff_ae_eq_heatSemigroup {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) {t : ℝ≥0} (ht : t ≠ 0)
    (f : Lp F p (volume : Measure E)) :
    ∃ u : E → F, ContDiff ℝ (⊤ : ℕ∞) u ∧
      (heatSemigroup hp t f : E → F) =ᵐ[volume] u :=
  -- The first half-step makes the datum essentially bounded, the second smooths it.
  ⟨_, contDiff_heatKernel_convolution (by positivity)
    (ae_norm_heatSemigroup_le hp (by positivity) f),
    heatSemigroup_ae_eq_convolution_heatSemigroup_half hp ht f⟩

/-- *Off-diagonal derivative estimates.* For each order {lean}`m`, a constant depending only on
{lean}`m` and the dimension bounds $`\|D^m e^{t\Delta} f\|_q` by
$`C t^{-m/2 - (d/2)(1/p - 1/q)} \|f\|_p`, simultaneously for $`1 \le p \le q \le \infty`,
$`p < \infty`. The estimate holds for every continuous representative of the heat evolution. -/
theorem exists_eLpNorm_iteratedFDeriv_le_of_ae_eq_heatSemigroup_of_le (m : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ ⦃p q : ℝ≥0∞⦄ [Fact (1 ≤ p)] (hp : p ≠ ∞), p ≤ q →
      ∀ ⦃t : ℝ≥0⦄, t ≠ 0 → ∀ (f : Lp F p (volume : Measure E)) ⦃u : E → F⦄,
        Continuous u → (heatSemigroup hp t f : E → F) =ᵐ[volume] u →
          eLpNorm (iteratedFDeriv ℝ m u) q volume ≤
            ENNReal.ofReal (C * (t : ℝ) ^ (-(m : ℝ) / 2 -
              (Module.finrank ℝ E : ℝ) / 2 * (1 / p.toReal - 1 / q.toReal))) *
                eLpNorm f p volume := by
  obtain ⟨C, hC₀, hC⟩ :=
    exists_eLpNorm_iteratedFDeriv_heatKernel_convolution_le (E := E) (F := F) m
  refine ⟨C * 2 ^ ((m : ℝ) / 2), by positivity, fun p q _ hp hpq t ht f u hu hfu => ?_⟩
  let s : ℝ≥0 := t / 2
  have hs : (0 : ℝ) < s := by positivity
  let g := heatSemigroup hp s f
  have hbound := ae_le_lpNorm_exponent_top
    (memLp_heatSemigroup hp le_top (NNReal.coe_ne_zero.1 hs.ne') f)
  have hug : u = heatKernel (s : ℝ) ⋆ (g : E → F) :=
    (Continuous.ae_eq_iff_eq volume hu (contDiff_heatKernel_convolution hs hbound).continuous).1
      (hfu.symm.trans (heatSemigroup_ae_eq_convolution_heatSemigroup_half hp ht f))
  let a : ℝ := (Module.finrank ℝ E : ℝ) / 2 * (1 / p.toReal - 1 / q.toReal)
  have ha : 0 ≤ a := by
    have hi := ENNReal.toReal_mono
      (ENNReal.inv_ne_top.2 (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne')
      (ENNReal.inv_le_inv.2 hpq)
    exact mul_nonneg (by positivity) (sub_nonneg.2
      (by simpa only [ENNReal.toReal_inv, one_div] using hi))
  have hsmall : (4 * π * (s : ℝ)) ^ (-a) ≤ (t : ℝ) ^ (-a) := by
    have he : 4 * π * (s : ℝ) = (2 * π) * (t : ℝ) := by simp [s]; ring
    rw [he, mul_rpow (by positivity) t.coe_nonneg]
    exact mul_le_of_le_one_left (by positivity)
      (rpow_le_one_of_one_le_of_nonpos (by linarith [two_le_pi]) (by linarith))
  have hscale : (s : ℝ) ^ (-(m : ℝ) / 2) =
      2 ^ ((m : ℝ) / 2) * (t : ℝ) ^ (-(m : ℝ) / 2) := by
    rw [NNReal.coe_div, NNReal.coe_ofNat, div_rpow t.coe_nonneg zero_le_two,
      div_eq_inv_mul, ← rpow_neg zero_le_two, neg_div, neg_neg]
  rw [hug]
  grw [hC hs (Lp.aestronglyMeasurable g) hbound (le_trans Fact.out hpq),
    eLpNorm_heatSemigroup_le hp hpq (NNReal.coe_ne_zero.1 hs.ne')]
  have he : -(Module.finrank ℝ E : ℝ) / 2 * (1 / p.toReal - 1 / q.toReal) = -a := by
    dsimp [a]; ring
  rw [he]
  grw [hsmall]
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), hscale]
  apply le_of_eq
  have he' : -(m : ℝ) / 2 - (Module.finrank ℝ E : ℝ) / 2 *
      (1 / p.toReal - 1 / q.toReal) = -(m : ℝ) / 2 + -a := by dsimp [a]; ring
  rw [he', rpow_add (by positivity : 0 < (t : ℝ))]
  congr 2
  ring

/-- *Smoothing estimates for the heat semigroup on $`L^p`.* For each order {lean}`m` there is a
constant $`C`, depending only on {lean}`m` and the dimension, such that for every
$`1 \le p < \infty`, every $`t > 0` and every $`f \in L^p`, the continuous representative $`u` of
$`e^{t\Delta} f` (which is smooth, by {name}`TauCeti.exists_contDiff_ae_eq_heatSemigroup`) satisfies
$`\|D^m u\|_p \le C t^{-m/2} \|f\|_p`. -/
theorem exists_eLpNorm_iteratedFDeriv_le_of_ae_eq_heatSemigroup (m : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ ⦃p : ℝ≥0∞⦄ [Fact (1 ≤ p)] (hp : p ≠ ∞) ⦃t : ℝ≥0⦄, t ≠ 0 →
      ∀ (f : Lp F p (volume : Measure E)) ⦃u : E → F⦄, Continuous u →
        (heatSemigroup hp t f : E → F) =ᵐ[volume] u →
          eLpNorm (iteratedFDeriv ℝ m u) p volume ≤
            ENNReal.ofReal (C * (t : ℝ) ^ (-(m : ℝ) / 2)) * eLpNorm f p volume := by
  obtain ⟨C, hC₀, hC⟩ :=
    exists_eLpNorm_iteratedFDeriv_le_of_ae_eq_heatSemigroup_of_le (E := E) (F := F) m
  refine ⟨C, hC₀, fun p _ hp t ht f u hu hfu => ?_⟩
  simpa using hC hp le_rfl ht f hu hfu

/-- *The $`L^p` bound on the Laplacian of the heat semigroup.* There is a constant $`C`, depending
only on the dimension, such that for every $`1 \le p < \infty`, every $`t > 0` and every
$`f \in L^p`, the continuous representative $`u` of $`e^{t\Delta} f` satisfies
$`\|\Delta u\|_p \le C t^{-1} \|f\|_p`. Formally $`\partial_t e^{t\Delta} f = \Delta e^{t\Delta} f`,
so this is the $`1 / t` bound characteristic of the analytic heat semigroup; the time derivative of
the semigroup in $`L^p` is not computed here. -/
theorem exists_eLpNorm_laplacian_le_of_ae_eq_heatSemigroup :
    ∃ C, 0 ≤ C ∧ ∀ ⦃p : ℝ≥0∞⦄ [Fact (1 ≤ p)] (hp : p ≠ ∞) ⦃t : ℝ≥0⦄, t ≠ 0 →
      ∀ (f : Lp F p (volume : Measure E)) ⦃u : E → F⦄, Continuous u →
        (heatSemigroup hp t f : E → F) =ᵐ[volume] u →
          eLpNorm (Δ u) p volume ≤ ENNReal.ofReal (C * (t : ℝ)⁻¹) * eLpNorm f p volume := by
  obtain ⟨C, hC₀, hC⟩ :=
    exists_eLpNorm_iteratedFDeriv_le_of_ae_eq_heatSemigroup (E := E) (F := F) 2
  refine ⟨Module.finrank ℝ E * C, by positivity, fun p _ hp t ht f u hu hfu => ?_⟩
  have hD := hC hp ht f hu hfu
  norm_num only [Nat.cast_ofNat, rpow_neg_one] at hD
  -- `u` is the smooth representative, so `Δ u` is continuous.
  obtain ⟨w, hw, hfw⟩ := exists_contDiff_ae_eq_heatSemigroup hp ht f
  have huw : u = w := (Continuous.ae_eq_iff_eq volume hu hw.continuous).1 (hfu.symm.trans hfw)
  have hΔ : AEStronglyMeasurable (Δ u) volume := by
    rw [huw]
    exact (hw.of_le (by norm_cast)).continuous_laplacian.aestronglyMeasurable
  -- Pointwise, `‖Δ u‖ ≤ dim E * ‖D² u‖`.
  have hpt : ∀ᵐ x ∂volume, ‖Δ u x‖ ≤ Module.finrank ℝ E * ‖iteratedFDeriv ℝ 2 u x‖ :=
    ae_of_all _ fun x => norm_laplacian_le_norm_iteratedFDeriv_two u x
  grw [eLpNorm_le_mul_eLpNorm_of_ae_le_mul hΔ hpt p, hD, ← mul_assoc, ← ENNReal.ofReal_mul
    (by positivity), mul_assoc]

end TauCeti
