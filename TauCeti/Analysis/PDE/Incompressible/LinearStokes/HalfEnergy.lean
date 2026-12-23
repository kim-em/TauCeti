/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.HeatKernel.Dyadic.Energy
public import TauCeti.Analysis.PDE.Incompressible.LinearStokes.Heat
import TauCeti.MeasureTheory.Function.Lp.Basic
import TauCeti.MeasureTheory.Integral.IntervalIntegral.RestrictIoo
import scripts.DocRoles

set_option doc.verso true

/-!
# An energy estimate in $`\dot H^{1/2}` for the linear Stokes system

Let $`E` be a finite-dimensional real inner product space with Lebesgue measure, $`\nu > 0`, and let
$`u` be a weak solution on $`(a, b)` of the linear Stokes system
$`\partial_t u - \nu \Delta u + \nabla p = \operatorname{div} F`, with continuous representative
$`w` in $`L^2_{\sigma}(E)`. Suppose that the force $`F` acts on the solenoidal fields $`y` with
$`|y|_{\dot H^{1/2}}` finite through a bound
$`|\langle \operatorname{div} F(r), y \rangle| \le G(r) (\|y\|_2 + |y|_{\dot H^{1/2}})` with
$`G \in L^2(a, b)`. Then for every $`t \in [a, b]`,

$`|w(t)|^2_{\dot H^{1/2}} + \nu \int_a^t |u|^2_{\dot H^{3/2}}`
$`\le C (|w(a)|^2_{\dot H^{1/2}} + \nu \int_a^t \|\nabla u\|_2^2 + (2 / \nu) \int_a^t G^2)`

with $`C = 8 / (1 - e^{-1})`
({forward}`TauCeti.IsLinearStokesSolution.eHomogeneousSobolevNorm_sq_add_le`). In the application to
the Navier–Stokes equations $`F = -u \otimes u`, and the bound holds with
$`G \approx \|u\|_6 \|\nabla u\|_2` by the embedding of $`H^{1/2}` into $`L^3`
({module -checked}`TauCeti.Analysis.PDE.Incompressible.MildSolution.HalfRegularity`).

## The argument

The weak formulation only gives energy equalities in $`L^2`. The heat flow $`e^{\tau \Delta} u` is
again a weak solution ({name}`TauCeti.IsLinearStokesSolution.heat`), so subtracting its energy
equality from that of $`u` gives an identity for $`\|w\|^2 - \|e^{\tau \Delta} w\|^2`, the part of
the energy at frequencies $`\|\xi\| \gtrsim \tau^{-1/2}`
({forward}`TauCeti.IsLinearStokesSolution.norm_sq_sub_norm_heatSemigroup_sq_add_integral_eq`).
Summing these identities over the dyadic times $`\tau_k` with the weights $`2^k`, $`|k| \le N`,
gives the identity

$`Q_N(w(t)) + 2\nu \int_a^t \langle\!\langle \nabla u, \nabla A_N u \rangle\!\rangle = Q_N(w(a)) + 2 \int_a^t \langle \operatorname{div} F, A_N u \rangle`

for the dyadic heat energy $`Q_N` and the dyadic heat difference $`A_N` of
{module}`TauCeti.Analysis.PDE.HeatKernel.Dyadic.Energy`
({forward}`TauCeti.IsLinearStokesSolution.dyadicHeatEnergy_add_integral_eq`). On the Fourier side
$`Q_N` and $`\langle\!\langle \nabla v, \nabla A_N v \rangle\!\rangle` are integrals against a
weight $`w_N(\|\xi\|)` comparable to $`\|\xi\|` for large $`N`, and $`A_N` is the multiplier
$`w_N(\|\xi\|)`. So the force term is controlled by $`G`, $`\|\nabla u\|_2` and the dissipation
term, which absorbs it. Every quantity in the identity for fixed $`N` is finite; the supremum over
$`N` is taken at the end, by monotone convergence.
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory Set Finset ContinuousLinearMap Real
open scoped ENNReal NNReal InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

namespace SolenoidalW1p

variable (E) in
/-- The *dyadic heat difference* $`A_N v = \sum_{|k| \le N} 2^k (v - e^{2\tau_k \Delta} v)` on
$`H^1_{\sigma}(E)`, the counterpart of {name}`TauCeti.dyadicHeatDiff`
({forward}`TauCeti.SolenoidalW1p.coe_toLpL_dyadicHeatDiff`). -/
def dyadicHeatDiff (N : ℕ) :
    SolenoidalW1p E 2 (volume : Measure E) →L[ℝ] SolenoidalW1p E 2 (volume : Measure E) :=
  ∑ k ∈ Icc (-(N : ℤ)) N,
    (2 : ℝ) ^ k • (ContinuousLinearMap.id ℝ _ - heat E (2 * dyadicHeatTime k))

theorem dyadicHeatDiff_apply (N : ℕ) (v : SolenoidalW1p E 2 (volume : Measure E)) :
    dyadicHeatDiff E N v =
      ∑ k ∈ Icc (-(N : ℤ)) N, (2 : ℝ) ^ k • (v - heat E (2 * dyadicHeatTime k) v) := by
  simp [dyadicHeatDiff]

/-- The class in $`L^2` of the dyadic heat difference on $`H^1_{\sigma}(E)` is the dyadic heat
difference of the class. -/
theorem coe_toLpL_dyadicHeatDiff (N : ℕ) (v : SolenoidalW1p E 2 (volume : Measure E)) :
    (toLpL E 2 volume (dyadicHeatDiff E N v) : Lp E 2 (volume : Measure E)) =
      TauCeti.dyadicHeatDiff N (toLpL E 2 volume v : Lp E 2 (volume : Measure E)) := by
  rw [dyadicHeatDiff_apply, TauCeti.dyadicHeatDiff_apply, map_sum, Submodule.coe_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, map_sub, Submodule.coe_smul, Submodule.coe_sub, coe_toLpL_heat]

theorem gradientForm_heat_two_mul {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (τ : ℝ≥0) (v : SolenoidalW1p E 2 (volume : Measure E)) :
    gradientForm volume v (heat E (2 * τ) v) = ∑ i, ‖heatSemigroup (p := 2) ENNReal.ofNat_ne_top τ
      ((apply ℝ E (b i)).compLp (weakFDerivL E 2 volume v))‖ ^ 2 := by
  rw [two_mul, heat_add, ← gradientForm_heat, gradientForm_self_eq_sum b, weakFDerivL_heat]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 2
  exact compLpL_heatSemigroup _ τ _ _

/-- *The gradient form against a dyadic heat difference* is the sum of the dyadic heat energies of
the partial derivatives:
$`\langle\!\langle \nabla v, \nabla A_N v \rangle\!\rangle = \sum_i Q_N(\partial_i v)`. -/
theorem gradientForm_dyadicHeatDiff {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (N : ℕ) (v : SolenoidalW1p E 2 (volume : Measure E)) :
    gradientForm volume v (dyadicHeatDiff E N v) =
      ∑ i, dyadicHeatEnergy N ((apply ℝ E (b i)).compLp (weakFDerivL E 2 volume v)) := by
  rw [dyadicHeatDiff_apply, map_sum]
  simp only [map_smul, map_sub, smul_eq_mul, gradientForm_heat_two_mul b,
    gradientForm_self_eq_sum b, dyadicHeatEnergy_def]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← sum_sub_distrib, mul_sum]

theorem gradientForm_dyadicHeatDiff_nonneg (N : ℕ) (v : SolenoidalW1p E 2 (volume : Measure E)) :
    0 ≤ gradientForm volume v (dyadicHeatDiff E N v) := by
  rw [gradientForm_dyadicHeatDiff (stdOrthonormalBasis ℝ E)]
  exact sum_nonneg fun i _ ↦ dyadicHeatEnergy_nonneg _ _

theorem gradientForm_dyadicHeatDiff_mono (v : SolenoidalW1p E 2 (volume : Measure E)) :
    Monotone fun N ↦ gradientForm volume v (dyadicHeatDiff E N v) := by
  intro M N hMN
  simp only [gradientForm_dyadicHeatDiff (stdOrthonormalBasis ℝ E)]
  exact sum_le_sum fun i _ ↦ dyadicHeatEnergy_mono _ hMN

end SolenoidalW1p

open SolenoidalW1p

variable {ν a b : ℝ} {F : ℝ → Lp (E →L[ℝ] E) 2 (volume : Measure E)}
  {u : ℝ → SolenoidalW1p E 2 (volume : Measure E)}
  {w : ℝ → (solenoidalLp E 2 (volume : Measure E)).toSubmodule}

/-- *The energy at high frequencies.* Let {lean}`u` be a weak solution of the linear Stokes system
on $`(a, b)` with no force $`f` and the matrix force $`F \in L^2`, and let {lean}`w` be its
continuous representative. For every $`\tau \ge 0` and $`s, t \in [a, b]`,
$`D_\tau(w(t)) + 2\nu \int_s^t \langle\!\langle \nabla u, \nabla(u - e^{2\tau\Delta} u) \rangle\!\rangle = D_\tau(w(s)) + 2 \int_s^t \langle \operatorname{div} F, u - e^{2\tau\Delta} u \rangle`,
where $`D_\tau(x) = \|x\|^2 - \|e^{\tau\Delta} x\|^2`. -/
theorem IsLinearStokesSolution.norm_sq_sub_norm_heatSemigroup_sq_add_integral_eq
    (h : IsLinearStokesSolution ν 0 F a b u) (hF : MemLp F 2 (volume.restrict (Ioo a b)))
    (hw : ContinuousOn w (Icc a b))
    (hae : (fun t ↦ toLpL E 2 volume (u t)) =ᵐ[volume.restrict (Ioo a b)] w) (τ : ℝ≥0)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    (‖(w t : Lp E 2 (volume : Measure E))‖ ^ 2 -
        ‖heatSemigroup (p := 2) ENNReal.ofNat_ne_top τ (w t : Lp E 2 (volume : Measure E))‖ ^ 2) +
      2 * ν * ∫ r in s..t, gradientForm volume (u r) (u r - SolenoidalW1p.heat E (2 * τ) (u r)) =
    (‖(w s : Lp E 2 (volume : Measure E))‖ ^ 2 -
        ‖heatSemigroup (p := 2) ENNReal.ofNat_ne_top τ (w s : Lp E 2 (volume : Measure E))‖ ^ 2) +
      2 * ∫ r in s..t, divergenceL volume (F r) (u r - SolenoidalW1p.heat E (2 * τ) (u r)) := by
  -- The heat flow on `L²_σ(E)` is the Stokes semigroup with unit viscosity.
  set W := stokesSemigroup E (p := 2) ENNReal.ofNat_ne_top 1 τ
  have hWx (x : (solenoidalLp E 2 (volume : Measure E)).toSubmodule) :
      (W x : Lp E 2 (volume : Measure E)) = heatSemigroup (p := 2) ENNReal.ofNat_ne_top τ x := by
    rw [coe_stokesSemigroup_apply, one_mul]
  have hw' : ContinuousOn (W ∘ w) (Icc a b) := W.continuous.comp_continuousOn hw
  have hae' : (fun r ↦ toLpL E 2 volume (SolenoidalW1p.heat E τ (u r))) =ᵐ[volume.restrict
      (Ioo a b)] W ∘ w := by
    filter_upwards [hae] with r hr
    exact Subtype.ext (by rw [coe_toLpL_heat, hr, Function.comp_apply, hWx])
  have e₁ := h.norm_sq_add_two_mul_integral_eq integrableOn_zero hF hw hae hs ht
  have e₂ := (h.heat τ).norm_sq_add_two_mul_integral_eq (by simp)
    ((heatSemigroup (p := 2) ENNReal.ofNat_ne_top τ).comp_memLp' hF) hw' hae' hs ht
  have hg (r : ℝ) : gradientForm volume (SolenoidalW1p.heat E τ (u r))
      (SolenoidalW1p.heat E τ (u r)) =
        gradientForm volume (u r) (SolenoidalW1p.heat E (2 * τ) (u r)) := by
    rw [gradientForm_heat, two_mul, heat_add]
  have hd (r : ℝ) : divergenceL volume (heatSemigroup ENNReal.ofNat_ne_top τ (F r))
      (SolenoidalW1p.heat E τ (u r)) =
        divergenceL volume (F r) (SolenoidalW1p.heat E (2 * τ) (u r)) := by
    rw [← divergenceL_heat, two_mul, heat_add]
  have hn (r : ℝ) : ‖(W ∘ w) r‖ = ‖heatSemigroup (p := 2) ENNReal.ofNat_ne_top τ
      (w r : Lp E 2 (volume : Measure E))‖ := by
    rw [← Submodule.norm_coe, Function.comp_apply, hWx]
  simp only [hg, hd, hn, Pi.zero_apply, map_zero, inner_zero_left, intervalIntegral.integral_zero,
    mul_zero, add_zero] at e₁ e₂
  have hu := h.memLp
  have hhu : MemLp (fun r ↦ SolenoidalW1p.heat E (2 * τ) (u r)) 2 (volume.restrict (Ioo a b)) :=
    (SolenoidalW1p.heat E (2 * τ)).comp_memLp' hu
  simp only [map_sub, Submodule.norm_coe]
  rw [intervalIntegral.integral_sub (intervalIntegrable_of_bilin _ hu hu hs ht)
      (intervalIntegrable_of_bilin _ hu hhu hs ht),
    intervalIntegral.integral_sub (intervalIntegrable_of_bilin _ hF hu hs ht)
      (intervalIntegrable_of_bilin _ hF hhu hs ht)]
  linarith

/-- *The dyadic energy identity.* Under the assumptions of
{name}`TauCeti.IsLinearStokesSolution.norm_sq_sub_norm_heatSemigroup_sq_add_integral_eq`, for every
$`N \in \mathbb{N}` and $`s, t \in [a, b]`,
$`Q_N(w(t)) + 2\nu \int_s^t \langle\!\langle \nabla u, \nabla A_N u \rangle\!\rangle = Q_N(w(s)) + 2 \int_s^t \langle \operatorname{div} F, A_N u \rangle`.
-/
theorem IsLinearStokesSolution.dyadicHeatEnergy_add_integral_eq
    (h : IsLinearStokesSolution ν 0 F a b u) (hF : MemLp F 2 (volume.restrict (Ioo a b)))
    (hw : ContinuousOn w (Icc a b))
    (hae : (fun t ↦ toLpL E 2 volume (u t)) =ᵐ[volume.restrict (Ioo a b)] w) (N : ℕ)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    dyadicHeatEnergy N (w t : Lp E 2 (volume : Measure E)) +
        2 * ν * ∫ r in s..t, gradientForm volume (u r) (SolenoidalW1p.dyadicHeatDiff E N (u r)) =
      dyadicHeatEnergy N (w s : Lp E 2 (volume : Measure E)) +
        2 * ∫ r in s..t, divergenceL volume (F r) (SolenoidalW1p.dyadicHeatDiff E N (u r)) := by
  have hu := h.memLp
  have hI (k : ℤ) : MemLp (fun r ↦ u r - SolenoidalW1p.heat E (2 * dyadicHeatTime k) (u r)) 2
      (volume.restrict (Ioo a b)) :=
    hu.sub ((SolenoidalW1p.heat E (2 * dyadicHeatTime k)).comp_memLp' hu)
  have hA : ∫ r in s..t, gradientForm volume (u r) (SolenoidalW1p.dyadicHeatDiff E N (u r)) =
      ∑ k ∈ Icc (-(N : ℤ)) N, (2 : ℝ) ^ k *
        ∫ r in s..t, gradientForm volume (u r)
          (u r - SolenoidalW1p.heat E (2 * dyadicHeatTime k) (u r)) := by
    simp only [SolenoidalW1p.dyadicHeatDiff_apply, map_sum, map_smul, smul_eq_mul]
    rw [intervalIntegral.integral_finsetSum fun k _ ↦
      (intervalIntegrable_of_bilin _ hu (hI k) hs ht).const_mul ((2 : ℝ) ^ k)]
    simp only [intervalIntegral.integral_const_mul]
  have hB : ∫ r in s..t, divergenceL volume (F r) (SolenoidalW1p.dyadicHeatDiff E N (u r)) =
      ∑ k ∈ Icc (-(N : ℤ)) N, (2 : ℝ) ^ k *
        ∫ r in s..t, divergenceL volume (F r)
          (u r - SolenoidalW1p.heat E (2 * dyadicHeatTime k) (u r)) := by
    simp only [SolenoidalW1p.dyadicHeatDiff_apply, map_sum, map_smul, smul_eq_mul]
    rw [intervalIntegral.integral_finsetSum fun k _ ↦
      (intervalIntegrable_of_bilin _ hF (hI k) hs ht).const_mul ((2 : ℝ) ^ k)]
    simp only [intervalIntegral.integral_const_mul]
  rw [hA, hB, dyadicHeatEnergy_def, dyadicHeatEnergy_def, mul_sum, mul_sum, ← sum_add_distrib,
    ← sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have e := h.norm_sq_sub_norm_heatSemigroup_sq_add_integral_eq hF hw hae (dyadicHeatTime k) hs ht
  linear_combination (2 : ℝ) ^ k * e

/-- The dyadic heat difference $`A_N v` of $`v \in H^1_{\sigma}(E)` has finite $`\dot H^{1/2}`
seminorm. -/
theorem SolenoidalW1p.eHomogeneousSobolevNorm_dyadicHeatDiff_ne_top (N : ℕ)
    (v : SolenoidalW1p E 2 (volume : Measure E)) :
    Lp.eHomogeneousSobolevNorm (complexificationOfRealLpₗᵢ E E (toLpL E 2 volume
      (SolenoidalW1p.dyadicHeatDiff E N v) : Lp E 2 (volume : Measure E))) (1 / 2) ≠ ∞ := by
  have h := eHomogeneousSobolevNorm_dyadicHeatDiff_sq_le (stdOrthonormalBasis ℝ E) N
    (hasWeakFDerivOn v)
  rw [← coe_toLpL_dyadicHeatDiff] at h
  intro htop
  rw [htop] at h
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, ENNReal.top_pow, top_le_iff] at h
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top h

/-- Young's inequality with the weight $`\pi \nu / 2`: if $`x^2 \le c`, then
$`2 |G| x \le (2 / \pi) (G^2 / \nu) + (\pi \nu / 2) c`. -/
private theorem two_mul_abs_mul_le_of_sq_le (hν : 0 < ν) {G x c : ℝ} (hx : x ^ 2 ≤ c) :
    2 * |G| * x ≤ 2 / π * (G ^ 2 / ν) + π * ν / 2 * c :=
  calc 2 * |G| * x ≤ (π * ν / 2)⁻¹ * |G| ^ 2 + (π * ν / 2)⁻¹⁻¹ * x ^ 2 :=
        two_mul_le_add_mul_sq (by positivity)
    _ ≤ (π * ν / 2)⁻¹ * |G| ^ 2 + (π * ν / 2)⁻¹⁻¹ * c := by gcongr
    _ = _ := by
        rw [sq_abs, inv_inv]
        field_simp

/-- The pointwise bound on the force term in the dyadic energy identity: if
$`|\langle \operatorname{div} F, y \rangle| \le G (\|y\|_2 + |y|_{\dot H^{1/2}})` for all $`y` with
$`|y|_{\dot H^{1/2}}` finite, then
$`2 \langle \operatorname{div} F, A_N v \rangle \le \nu \langle\!\langle \nabla v, \nabla A_N v \rangle\!\rangle + (2 / \pi) (\nu \|\nabla v\|_2^2 + (2 / \nu) G^2)`.
-/
private theorem two_mul_divergenceL_dyadicHeatDiff_le (hν : 0 < ν)
    {F₀ : Lp (E →L[ℝ] E) 2 (volume : Measure E)} {G : ℝ} (N : ℕ)
    (hFG : ∀ y : SolenoidalW1p E 2 (volume : Measure E), Lp.eHomogeneousSobolevNorm
      (complexificationOfRealLpₗᵢ E E
        (toLpL E 2 volume y : Lp E 2 (volume : Measure E))) (1 / 2) ≠ ∞ →
      |divergenceL volume F₀ y| ≤ G * (‖(toLpL E 2 volume y : Lp E 2 (volume : Measure E))‖ +
        (Lp.eHomogeneousSobolevNorm (complexificationOfRealLpₗᵢ E E
          (toLpL E 2 volume y : Lp E 2 (volume : Measure E))) (1 / 2)).toReal))
    (v : SolenoidalW1p E 2 (volume : Measure E)) :
    2 * divergenceL volume F₀ (SolenoidalW1p.dyadicHeatDiff E N v) ≤
      ν * gradientForm volume v (SolenoidalW1p.dyadicHeatDiff E N v) +
        2 / π * (ν * gradientForm volume v v + 2 / ν * G ^ 2) := by
  set bE := stdOrthonormalBasis ℝ E
  set y := SolenoidalW1p.dyadicHeatDiff E N v
  have hD0 := gradientForm_self_nonneg v
  have hR0 := gradientForm_dyadicHeatDiff_nonneg N v
  have hα : ‖(toLpL E 2 volume y : Lp E 2 (volume : Measure E))‖ ^ 2 ≤
      4 / π ^ 2 * gradientForm volume v v := by
    have h := enorm_dyadicHeatDiff_sq_le bE N (hasWeakFDerivOn v)
    rw [← gradientForm_self_eq_sum bE, ← coe_toLpL_dyadicHeatDiff, ← ofReal_norm,
      ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
    exact h
  have hβ : (Lp.eHomogeneousSobolevNorm (complexificationOfRealLpₗᵢ E E
      (toLpL E 2 volume y : Lp E 2 (volume : Measure E))) (1 / 2)).toReal ^ 2 ≤
        2 / π * gradientForm volume v y := by
    have h := eHomogeneousSobolevNorm_dyadicHeatDiff_sq_le bE N (hasWeakFDerivOn v)
    rw [← gradientForm_dyadicHeatDiff bE, ← coe_toLpL_dyadicHeatDiff,
      ← ENNReal.ofReal_mul (by positivity)] at h
    rw [← ENNReal.toReal_pow]
    exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg (by positivity) hR0) h
  set α := ‖(toLpL E 2 volume y : Lp E 2 (volume : Measure E))‖
  set β := (Lp.eHomogeneousSobolevNorm (complexificationOfRealLpₗᵢ E E
    (toLpL E 2 volume y : Lp E 2 (volume : Measure E))) (1 / 2)).toReal
  have h₁ := two_mul_abs_mul_le_of_sq_le (G := G) hν hα
  have h₂ := two_mul_abs_mul_le_of_sq_le (G := G) hν hβ
  have e₁ : π * ν / 2 * (4 / π ^ 2 * gradientForm volume v v) =
      2 / π * (ν * gradientForm volume v v) := by
    field_simp
    ring
  have e₂ : π * ν / 2 * (2 / π * gradientForm volume v y) = ν * gradientForm volume v y := by
    field_simp
  have h₃ : |divergenceL volume F₀ y| ≤ |G| * (α + β) :=
    (hFG y (SolenoidalW1p.eHomogeneousSobolevNorm_dyadicHeatDiff_ne_top N v)).trans
      (mul_le_mul_of_nonneg_right (le_abs_self G)
        (add_nonneg (norm_nonneg _) ENNReal.toReal_nonneg))
  have h₄ := le_abs_self (divergenceL volume F₀ y)
  have h₆ : 2 / π * (G ^ 2 / ν) + 2 / π * (ν * gradientForm volume v v) + 2 / π * (G ^ 2 / ν) =
      2 / π * (ν * gradientForm volume v v + 2 / ν * G ^ 2) := by ring
  linarith

/-- *The dyadic energy inequality.* Let $`\nu > 0` and let {lean}`u` be a weak solution of the
linear Stokes system on $`(a, b)` with no force $`f`, the matrix force $`F \in L^2`, and continuous
representative {lean}`w`. Suppose that
$`|\langle \operatorname{div} F(r), y \rangle| \le G(r) (\|y\|_2 + |y|_{\dot H^{1/2}})` for almost
every $`r` and every $`y \in H^1_{\sigma}(E)` with $`|y|_{\dot H^{1/2}}` finite, with
$`G \in L^2(a, b)`. Then for every $`N \in \mathbb{N}` and $`t \in [a, b]`,
$`Q_N(w(t)) + \nu \int_a^t \langle\!\langle \nabla u, \nabla A_N u \rangle\!\rangle \le Q_N(w(a)) + (2 / \pi) (\nu \int_a^t \|\nabla u\|_2^2 + (2 / \nu) \int_a^t G^2)`.
-/
theorem IsLinearStokesSolution.dyadicHeatEnergy_add_integral_le
    (h : IsLinearStokesSolution ν 0 F a b u) (hν : 0 < ν)
    (hF : MemLp F 2 (volume.restrict (Ioo a b))) (hw : ContinuousOn w (Icc a b))
    (hae : (fun t ↦ toLpL E 2 volume (u t)) =ᵐ[volume.restrict (Ioo a b)] w) {G : ℝ → ℝ}
    (hG : MemLp G 2 (volume.restrict (Ioo a b)))
    (hFG : ∀ᵐ r ∂volume.restrict (Ioo a b), ∀ y : SolenoidalW1p E 2 (volume : Measure E),
      Lp.eHomogeneousSobolevNorm (complexificationOfRealLpₗᵢ E E
        (toLpL E 2 volume y : Lp E 2 (volume : Measure E))) (1 / 2) ≠ ∞ →
      |divergenceL volume (F r) y| ≤ G r * (‖(toLpL E 2 volume y : Lp E 2 (volume : Measure E))‖ +
        (Lp.eHomogeneousSobolevNorm (complexificationOfRealLpₗᵢ E E
          (toLpL E 2 volume y : Lp E 2 (volume : Measure E))) (1 / 2)).toReal))
    (N : ℕ) {t : ℝ} (ht : t ∈ Icc a b) :
    dyadicHeatEnergy N (w t : Lp E 2 (volume : Measure E)) +
        ν * ∫ r in a..t, gradientForm volume (u r) (SolenoidalW1p.dyadicHeatDiff E N (u r)) ≤
      dyadicHeatEnergy N (w a : Lp E 2 (volume : Measure E)) +
        2 / π * ((ν * ∫ r in a..t, gradientForm volume (u r) (u r)) +
          2 / ν * ∫ r in a..t, G r ^ 2) := by
  have ha : a ∈ Icc a b := left_mem_Icc.2 (ht.1.trans ht.2)
  have e := h.dyadicHeatEnergy_add_integral_eq hF hw hae N ha ht
  have hu := h.memLp
  have hAu : MemLp (fun r ↦ SolenoidalW1p.dyadicHeatDiff E N (u r)) 2 (volume.restrict (Ioo a b)) :=
    (SolenoidalW1p.dyadicHeatDiff E N).comp_memLp' hu
  have hC := intervalIntegrable_of_bilin (divergenceL volume) hF hAu ha ht
  have hR := intervalIntegrable_of_bilin (gradientForm volume) hu hAu ha ht
  have hD := intervalIntegrable_of_bilin (gradientForm volume) hu hu ha ht
  have hG2 : IntervalIntegrable (fun r ↦ G r ^ 2) volume a t :=
    intervalIntegrable_of_integrable_restrict_Ioo hG.integrable_sq ha ht
  have hpt : (fun r ↦ 2 * divergenceL volume (F r) (SolenoidalW1p.dyadicHeatDiff E N (u r)))
      ≤ᵐ[volume.restrict (Icc a t)] fun r ↦
        ν * gradientForm volume (u r) (SolenoidalW1p.dyadicHeatDiff E N (u r)) +
        2 / π * (ν * gradientForm volume (u r) (u r) + 2 / ν * G r ^ 2) := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Icc] at hFG
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right ht.2) hFG]
      with r hr
    exact two_mul_divergenceL_dyadicHeatDiff_le hν N hr (u r)
  have hmono := intervalIntegral.integral_mono_ae_restrict ht.1 (hC.const_mul 2)
    ((hR.const_mul ν).add (((hD.const_mul ν).add (hG2.const_mul (2 / ν))).const_mul (2 / π))) hpt
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (hR.const_mul ν)
      (((hD.const_mul ν).add (hG2.const_mul (2 / ν))).const_mul (2 / π)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (hD.const_mul ν) (hG2.const_mul (2 / ν)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono
  set R := ∫ r in a..t, gradientForm volume (u r) (SolenoidalW1p.dyadicHeatDiff E N (u r))
  set C := ∫ r in a..t, divergenceL volume (F r) (SolenoidalW1p.dyadicHeatDiff E N (u r))
  set D := ∫ r in a..t, gradientForm volume (u r) (u r)
  set GG := ∫ r in a..t, G r ^ 2
  set Y := ν * D + 2 / ν * GG
  linarith

/-- The pairing $`\langle\!\langle \nabla u, \nabla A_N u \rangle\!\rangle` of a path
$`u \in L^2(a, b; H^1_{\sigma})` is integrable on $`(a, t)` for $`t \le b`. -/
private theorem integrableOn_gradientForm_dyadicHeatDiff
    (hu : MemLp u 2 (volume.restrict (Ioo a b))) (N : ℕ) {t : ℝ} (ht : t ≤ b) :
    IntegrableOn (fun r ↦ gradientForm volume (u r) (SolenoidalW1p.dyadicHeatDiff E N (u r)))
      (Ioo a t) :=
  IntegrableOn.mono_set (t := Ioo a b) (memLp_one_iff_integrable.1
    ((gradientForm volume).memLp_of_bilin 1 hu
      ((SolenoidalW1p.dyadicHeatDiff E N).comp_memLp' hu))) (Ioo_subset_Ioo_right ht)

/-- The dyadic energy inequality in extended reals, after the supremum over $`N`: under the
hypotheses of {name}`TauCeti.IsLinearStokesSolution.dyadicHeatEnergy_add_integral_le`, the suprema
over $`N` of $`Q_N(w(t))` and of
$`\nu \int_a^t \langle\!\langle \nabla u, \nabla A_N u \rangle\!\rangle` add up to at most
$`(2 / \pi) (|w(a)|^2_{\dot H^{1/2}} + \nu \int_a^t \|\nabla u\|_2^2 + (2 / \nu) \int_a^t G^2)`. -/
private theorem IsLinearStokesSolution.iSup_add_iSup_le
    (h : IsLinearStokesSolution ν 0 F a b u) (hν : 0 < ν)
    (hF : MemLp F 2 (volume.restrict (Ioo a b))) (hw : ContinuousOn w (Icc a b))
    (hae : (fun t ↦ toLpL E 2 volume (u t)) =ᵐ[volume.restrict (Ioo a b)] w) {G : ℝ → ℝ}
    (hG : MemLp G 2 (volume.restrict (Ioo a b)))
    (hFG : ∀ᵐ r ∂volume.restrict (Ioo a b), ∀ y : SolenoidalW1p E 2 (volume : Measure E),
      Lp.eHomogeneousSobolevNorm (complexificationOfRealLpₗᵢ E E
        (toLpL E 2 volume y : Lp E 2 (volume : Measure E))) (1 / 2) ≠ ∞ →
      |divergenceL volume (F r) y| ≤ G r * (‖(toLpL E 2 volume y : Lp E 2 (volume : Measure E))‖ +
        (Lp.eHomogeneousSobolevNorm (complexificationOfRealLpₗᵢ E E
          (toLpL E 2 volume y : Lp E 2 (volume : Measure E))) (1 / 2)).toReal))
    {t : ℝ} (ht : t ∈ Icc a b) :
    (⨆ N : ℕ, ENNReal.ofReal (dyadicHeatEnergy N (w t : Lp E 2 (volume : Measure E)))) +
        (⨆ N : ℕ, ENNReal.ofReal ν * ∫⁻ r in Ioo a t, ENNReal.ofReal
          (gradientForm volume (u r) (SolenoidalW1p.dyadicHeatDiff E N (u r)))) ≤
      ENNReal.ofReal (2 / π) *
        (Lp.eHomogeneousSobolevNorm (complexificationOfRealLpₗᵢ E E
          (w a : Lp E 2 (volume : Measure E)))
          (1 / 2) ^ 2 + ENNReal.ofReal ((ν * ∫ r in a..t, gradientForm volume (u r) (u r)) +
            2 / ν * ∫ r in a..t, G r ^ 2)) := by
  set X := (ν * ∫ r in a..t, gradientForm volume (u r) (u r)) + 2 / ν * ∫ r in a..t, G r ^ 2
  set R : ℕ → ℝ → ℝ := fun N r ↦
    gradientForm volume (u r) (SolenoidalW1p.dyadicHeatDiff E N (u r))
  set A : ℕ → ℝ≥0∞ := fun N ↦
    ENNReal.ofReal (dyadicHeatEnergy N (w t : Lp E 2 (volume : Measure E)))
  set B : ℕ → ℝ≥0∞ := fun N ↦ ENNReal.ofReal ν * ∫⁻ r in Ioo a t, ENNReal.ofReal (R N r)
  have hu := h.memLp
  have hRi (N : ℕ) : IntegrableOn (R N) (Ioo a t) :=
    integrableOn_gradientForm_dyadicHeatDiff hu N ht.2
  -- For each `N`, the dyadic energy inequality in extended reals.
  have hN (N : ℕ) : A N + B N ≤ ENNReal.ofReal (2 / π) *
      (Lp.eHomogeneousSobolevNorm (complexificationOfRealLpₗᵢ E E
        (w a : Lp E 2 (volume : Measure E)))
        (1 / 2) ^ 2 + ENNReal.ofReal X) := by
    have hle := h.dyadicHeatEnergy_add_integral_le hν hF hw hae hG hFG N ht
    have hR0 : 0 ≤ ∫ r in a..t, R N r :=
      intervalIntegral.integral_nonneg ht.1 fun r _ ↦ gradientForm_dyadicHeatDiff_nonneg N (u r)
    have hlint : ENNReal.ofReal (∫ r in a..t, R N r) = ∫⁻ r in Ioo a t, ENNReal.ofReal (R N r) := by
      rw [intervalIntegral.integral_of_le ht.1, ofReal_integral_eq_lintegral_ofReal
        ((hRi N).congr_set_ae Ioo_ae_eq_Ioc.symm)
        (ae_of_all _ fun r ↦ gradientForm_dyadicHeatDiff_nonneg N (u r)),
        Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    calc A N + B N = ENNReal.ofReal (dyadicHeatEnergy N (w t : Lp E 2 (volume : Measure E)) +
          ν * ∫ r in a..t, R N r) := by
          rw [ENNReal.ofReal_add (dyadicHeatEnergy_nonneg _ _) (mul_nonneg hν.le hR0),
            ENNReal.ofReal_mul hν.le, hlint]
      _ ≤ ENNReal.ofReal (dyadicHeatEnergy N (w a : Lp E 2 (volume : Measure E)) + 2 / π * X) :=
          ENNReal.ofReal_le_ofReal hle
      _ ≤ ENNReal.ofReal (dyadicHeatEnergy N (w a : Lp E 2 (volume : Measure E))) +
          ENNReal.ofReal (2 / π) * ENNReal.ofReal X := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_add_le
      _ ≤ _ := by
          rw [mul_add]
          gcongr
          rw [← dyadicHeatEnergy_compLpₗᵢ (WithLp.complexificationOfRealₗᵢ E)]
          exact ofReal_dyadicHeatEnergy_le N _
  have hA : Monotone A := fun M N hMN ↦
    ENNReal.ofReal_le_ofReal (dyadicHeatEnergy_mono _ hMN)
  have hB : Monotone B := fun M N hMN ↦ by
    dsimp only [B]
    gcongr with r
    exact gradientForm_dyadicHeatDiff_mono (u r) hMN
  rw [ENNReal.iSup_add_iSup_of_monotone hA hB]
  exact iSup_le hN

/-- The supremum over $`N` of
$`\nu \int_a^t \langle\!\langle \nabla u, \nabla A_N u \rangle\!\rangle` controls
$`\nu \int_a^t |u|^2_{\dot H^{3/2}}`:
$`((1 - e^{-1}) / (4\pi)) \nu \int_a^t |u|^2_{\dot H^{3/2}} \le \sup_N \nu \int_a^t \langle\!\langle \nabla u, \nabla A_N u \rangle\!\rangle`.
-/
private theorem ofReal_mul_lintegral_eHomogeneousSobolevNorm_le_iSup
    (hu : MemLp u 2 (volume.restrict (Ioo a b))) {t : ℝ} (ht : t ∈ Icc a b) :
    ENNReal.ofReal ((1 - exp (-1)) / (4 * π)) * (ENNReal.ofReal ν *
      ∫⁻ r in Ioo a t, Lp.eHomogeneousSobolevNorm (complexificationOfRealLpₗᵢ E E
        (toLpL E 2 volume (u r) : Lp E 2 (volume : Measure E))) (3 / 2) ^ 2) ≤
      ⨆ N : ℕ, ENNReal.ofReal ν * ∫⁻ r in Ioo a t, ENNReal.ofReal
        (gradientForm volume (u r) (SolenoidalW1p.dyadicHeatDiff E N (u r))) := by
  set bE := stdOrthonormalBasis ℝ E
  set R : ℕ → ℝ → ℝ := fun N r ↦
    gradientForm volume (u r) (SolenoidalW1p.dyadicHeatDiff E N (u r))
  have hRi (N : ℕ) : IntegrableOn (R N) (Ioo a t) :=
    integrableOn_gradientForm_dyadicHeatDiff hu N ht.2
  have hpt (r : ℝ) : ENNReal.ofReal ((1 - exp (-1)) / (4 * π)) * Lp.eHomogeneousSobolevNorm
      (complexificationOfRealLpₗᵢ E E
        (toLpL E 2 volume (u r) : Lp E 2 (volume : Measure E))) (3 / 2) ^ 2 ≤
        ⨆ N, ENNReal.ofReal (R N r) := by
    simp only [R, gradientForm_dyadicHeatDiff bE]
    exact le_iSup_ofReal_sum_dyadicHeatEnergy bE (hasWeakFDerivOn (u r))
  calc _ = ENNReal.ofReal ν * ∫⁻ r in Ioo a t, ENNReal.ofReal ((1 - exp (-1)) / (4 * π)) *
        Lp.eHomogeneousSobolevNorm (complexificationOfRealLpₗᵢ E E (toLpL E 2 volume (u r) :
          Lp E 2 (volume : Measure E))) (3 / 2) ^ 2 := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_left_comm]
    _ ≤ ENNReal.ofReal ν * ∫⁻ r in Ioo a t, ⨆ N, ENNReal.ofReal (R N r) := by
        gcongr with r
        exact hpt r
    _ = _ := by
        rw [lintegral_iSup' (fun N ↦ (hRi N).aestronglyMeasurable.aemeasurable.ennreal_ofReal)
          (ae_of_all _ fun r M N hMN ↦
            ENNReal.ofReal_le_ofReal (gradientForm_dyadicHeatDiff_mono (u r) hMN)),
          ENNReal.mul_iSup]

/-- *The $`\dot H^{1/2}` energy estimate for the linear Stokes system.* Let $`\nu > 0` and let
{lean}`u` be a weak solution of the linear Stokes system on $`(a, b)` with no force $`f`, the matrix
force $`F \in L^2`, and continuous representative {lean}`w`. Suppose that
$`|\langle \operatorname{div} F(r), y \rangle| \le G(r) (\|y\|_2 + |y|_{\dot H^{1/2}})` for almost
every $`r` and every $`y \in H^1_{\sigma}(E)` with $`|y|_{\dot H^{1/2}}` finite, with
$`G \in L^2(a, b)`. Then for every $`t \in [a, b]`,
$`|w(t)|^2_{\dot H^{1/2}} + \nu \int_a^t |u|^2_{\dot H^{3/2}}` is at most $`8 / (1 - e^{-1})` times
$`|w(a)|^2_{\dot H^{1/2}} + \nu \int_a^t \|\nabla u\|_2^2 + (2 / \nu) \int_a^t G^2`. Seminorms of
real fields are those of their complexifications. -/
theorem IsLinearStokesSolution.eHomogeneousSobolevNorm_sq_add_le
    (h : IsLinearStokesSolution ν 0 F a b u) (hν : 0 < ν)
    (hF : MemLp F 2 (volume.restrict (Ioo a b))) (hw : ContinuousOn w (Icc a b))
    (hae : (fun t ↦ toLpL E 2 volume (u t)) =ᵐ[volume.restrict (Ioo a b)] w) {G : ℝ → ℝ}
    (hG : MemLp G 2 (volume.restrict (Ioo a b)))
    (hFG : ∀ᵐ r ∂volume.restrict (Ioo a b), ∀ y : SolenoidalW1p E 2 (volume : Measure E),
      Lp.eHomogeneousSobolevNorm (complexificationOfRealLpₗᵢ E E
        (toLpL E 2 volume y : Lp E 2 (volume : Measure E))) (1 / 2) ≠ ∞ →
      |divergenceL volume (F r) y| ≤ G r * (‖(toLpL E 2 volume y : Lp E 2 (volume : Measure E))‖ +
        (Lp.eHomogeneousSobolevNorm (complexificationOfRealLpₗᵢ E E
          (toLpL E 2 volume y : Lp E 2 (volume : Measure E))) (1 / 2)).toReal))
    {t : ℝ} (ht : t ∈ Icc a b) :
    Lp.eHomogeneousSobolevNorm (complexificationOfRealLpₗᵢ E E
      (w t : Lp E 2 (volume : Measure E))) (1 / 2) ^ 2 +
        ENNReal.ofReal ν * ∫⁻ r in Ioo a t, Lp.eHomogeneousSobolevNorm
          (complexificationOfRealLpₗᵢ E E
            (toLpL E 2 volume (u r) : Lp E 2 (volume : Measure E))) (3 / 2) ^ 2 ≤
      ENNReal.ofReal (8 / (1 - exp (-1))) *
        (Lp.eHomogeneousSobolevNorm (complexificationOfRealLpₗᵢ E E
          (w a : Lp E 2 (volume : Measure E)))
          (1 / 2) ^ 2 + ENNReal.ofReal ((ν * ∫ r in a..t, gradientForm volume (u r) (u r)) +
            2 / ν * ∫ r in a..t, G r ^ 2)) := by
  have he : 0 < 1 - exp (-1) := by
    have : exp (-1) < 1 := by simp
    linarith
  -- The suprema over `N` control the homogeneous seminorms.
  have hA : ENNReal.ofReal ((1 - exp (-1)) / (4 * π)) * Lp.eHomogeneousSobolevNorm
      (complexificationOfRealLpₗᵢ E E (w t : Lp E 2 (volume : Measure E))) (1 / 2) ^ 2 ≤
        ⨆ N : ℕ, ENNReal.ofReal (dyadicHeatEnergy N (w t : Lp E 2 (volume : Measure E))) := by
    refine (le_iSup_ofReal_dyadicHeatEnergy _).trans_eq ?_
    simp only [dyadicHeatEnergy_compLpₗᵢ]
  have hB := ofReal_mul_lintegral_eHomogeneousSobolevNorm_le_iSup (ν := ν) h.memLp ht
  -- Divide by the constant `(1 - e⁻¹) / (4π)`.
  have hc : 0 < (1 - exp (-1)) / (4 * π) := div_pos he (by positivity)
  refine (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 hc).ne' ENNReal.ofReal_ne_top).1 ?_
  have hk : (1 - exp (-1)) / (4 * π) * (8 / (1 - exp (-1))) = 2 / π := by
    have hπ : π ≠ 0 := pi_ne_zero
    have he' : 1 - exp (-1) ≠ 0 := he.ne'
    field_simp
    ring
  rw [← mul_assoc, ← ENNReal.ofReal_mul hc.le, hk, mul_add]
  exact (add_le_add hA hB).trans (h.iSup_add_iSup_le hν hF hw hae hG hFG ht)

end TauCeti
