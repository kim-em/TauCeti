/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.GagliardoNirenberg.AnyDimension
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import TauCeti.Analysis.Sobolev.GagliardoNirenberg.L2
import TauCeti.Analysis.Sobolev.GagliardoNirenberg.Planar
import TauCeti.Data.ENNReal.Holder
import TauCeti.Data.ENNReal.Inv
import TauCeti.MeasureTheory.Function.Holder
import scripts.DocRoles

set_option doc.verso true

/-!
# Hölder's inequality combined with the Gagliardo–Nirenberg inequality

Let $`E` be a real inner product space of dimension $`d \ge 2` with its Lebesgue measure, and let
$`d \le p \le \infty` with $`2 < p`. For a field $`u \in L^2` with a weak derivative $`U \in L^2`
and a measurable $`v`, Hölder's inequality with the exponents $`2p / (p - 2)`, $`2` and $`p` bounds
$`\int \|u\| \, \|U\| \, \|v\|` by $`\|u\|_{2p/(p-2)} \|U\|_2 \|v\|_p`, and the Gagliardo–Nirenberg
inequality $`\|u\|_{2p/(p-2)} \le C \|u\|_2^{1 - d / p} \|U\|_2^{d / p}` gives

$`\int \|u\| \, \|U\| \, \|v\| \le C \|v\|_p \|u\|_2^{1 - d / p} \|U\|_2^{1 + d / p}`.

The Gagliardo–Nirenberg inequality is taken from
{module}`TauCeti.Analysis.Sobolev.GagliardoNirenberg.Planar` in dimension two and from
{module}`TauCeti.Analysis.Sobolev.GagliardoNirenberg.L2` in dimension at least three. This is the
trilinear estimate behind the Prodi–Serrin condition for the Navier–Stokes equations, applied in
{module -checked}`TauCeti.Analysis.PDE.Incompressible.Convective.ProdiSerrin`.

## Main declarations

* {forward}`TauCeti.exists_eLpNorm_le_mul_eLpNorm_rpow_mul_eLpNorm_rpow_of_hasWeakFDerivOn`: the
  Gagliardo–Nirenberg inequality $`\|u\|_q \le C \|u\|_2^{1 - \theta} \|U\|_2^{\theta}` for a finite
  $`q` with $`1 / q = 1 / 2 - \theta / d` in every dimension $`d \ge 2`.
* {forward}`TauCeti.exists_lintegral_enorm_mul_enorm_mul_enorm_le_of_hasWeakFDerivOn`: the bound
  $`\int \|u\| \, \|U\| \, \|v\| \le C \|v\|_p \|u\|_2^{1 - d / p} \|U\|_2^{1 + d / p}`.
* {forward}`TauCeti.HasWeakFDerivOn.norm_integral_inner_apply_le_of_memLp`: for $`d < p < \infty`, a
  field $`\Phi \in L^2` of operators and $`v \in L^p`, the bound
  $`\left|\int \langle \Phi u, v \rangle\right| \le C(d, p) \|v\|_p \|\Phi\|_2 \|u\|_2^{1 - d / p} \|U\|_2^{d / p}`
  with the explicit constant $`C(d, p) =` {name}`TauCeti.gagliardoNirenbergConst` $`d` $`p`.
-/

public section

noncomputable section

open MeasureTheory Module Set
open scoped ENNReal NNReal InnerProductSpace

namespace TauCeti

variable {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup G]

/-- *The Gagliardo–Nirenberg inequality for weak derivatives* in dimension $`d \ge 2`. For
$`0 \le \theta \le 1` and $`1 / q = 1 / 2 - \theta / d`, there is a constant $`C` such that every
field $`u \in L^2` with values in a real inner product space and with a weak derivative $`U \in L^2`
satisfies

$`\|u\|_q \le C \|u\|_2^{1 - \theta} \|U\|_2^{\theta}`,

where $`\|U\|_2` is the $`L^2` norm of the pointwise operator norm. This combines
{name}`TauCeti.HasWeakFDerivOn.eLpNorm_le_mul_eLpNorm_rpow_mul_eLpNorm_rpow_of_finrank_eq_two` in
dimension two with {name}`TauCeti.HasWeakFDerivOn.eLpNorm_le_mul_eLpNorm_rpow_mul_eLpNorm_rpow` in
dimension at least three.

The exponent $`q : \mathbb{R}\ge0` is finite. In dimension two the case $`\theta = 1` would be the
false endpoint $`q = \infty` ($`H^1 \not\subset L^\infty` in the plane); with $`0^{-1} = 0` the
hypothesis on {lean}`q` then forces $`q = 0`, where the bound is trivial. So for $`d = 2` the
statement has content only for $`\theta < 1`. -/
theorem exists_eLpNorm_le_mul_eLpNorm_rpow_mul_eLpNorm_rpow_of_hasWeakFDerivOn
    (hd : 2 ≤ finrank ℝ E) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) {q : ℝ≥0}
    (hq : (q : ℝ)⁻¹ = 2⁻¹ - θ / finrank ℝ E) :
    ∃ C : ℝ≥0, ∀ {u : E → F} {U : E → E →L[ℝ] F}, HasWeakFDerivOn volume ⊤ u U →
      MemLp u 2 → MemLp U 2 →
      eLpNorm u q volume ≤ C * eLpNorm u 2 volume ^ (1 - θ) * eLpNorm U 2 volume ^ θ := by
  rcases hd.eq_or_lt with h2 | h3
  · rcases eq_or_ne q 0 with rfl | hq0
    · exact ⟨0, fun _ hu2 _ ↦ by simp [eLpNorm_exponent_zero hu2.aestronglyMeasurable]⟩
    have h2q : 2 / (q : ℝ) = 1 - θ := by
      rw [div_eq_mul_inv, hq, ← h2]
      ring
    have hq2 : (2 : ℝ≥0) ≤ q := by
      have : 0 < (q : ℝ)⁻¹ := by positivity
      rw [← NNReal.coe_le_coe, NNReal.coe_ofNat, ← div_le_one (by positivity), h2q]
      linarith [hθ.1]
    refine ⟨planarGagliardoNirenbergConst q, fun hu hu2 hU ↦ ?_⟩
    have h := hu.eLpNorm_le_mul_eLpNorm_rpow_mul_eLpNorm_rpow_of_finrank_eq_two h2.symm hq2 hu2 hU
    rwa [h2q, sub_sub_cancel] at h
  · refine ⟨sobolevConst (finrank ℝ E) 2 ^ θ, fun hu hu2 hU ↦ ?_⟩
    rw [ENNReal.coe_rpow_of_nonneg _ hθ.1]
    exact hu.eLpNorm_le_mul_eLpNorm_rpow_mul_eLpNorm_rpow h3 hθ hq hu2 hU

/-- *Hölder and Gagliardo–Nirenberg* for fields with a weak derivative. Let {lean}`E` have dimension
$`d \ge 2`, and let $`d \le p \le \infty` with $`2 < p`. There is a constant $`C` such that every
field $`u \in L^2` with values in a real inner product space and with a weak derivative
$`U \in L^2`, and every measurable $`v`, satisfy

$`\int \|u\| \, \|U\| \, \|v\| \le C \|v\|_p \|u\|_2^{1 - d / p} \|U\|_2^{1 + d / p}`,

where $`d / p = 0` for $`p = \infty`. -/
theorem exists_lintegral_enorm_mul_enorm_mul_enorm_le_of_hasWeakFDerivOn (hd : 2 ≤ finrank ℝ E)
    {p : ℝ≥0∞} (hdp : (finrank ℝ E : ℝ≥0∞) ≤ p) (hp : 2 < p) :
    ∃ C : ℝ≥0, ∀ {u : E → F} {U : E → E →L[ℝ] F} {v : E → G}, HasWeakFDerivOn volume ⊤ u U →
      MemLp u 2 → MemLp U 2 → AEStronglyMeasurable v →
      ∫⁻ x, ‖u x‖ₑ * (‖U x‖ₑ * ‖v x‖ₑ) ≤ C * eLpNorm v p volume *
        eLpNorm u 2 volume ^ (1 - finrank ℝ E / p.toReal) *
        eLpNorm U 2 volume ^ (1 + finrank ℝ E / p.toReal) := by
  set d := finrank ℝ E
  set θ : ℝ := d / p.toReal
  -- The exponent `r = 2p / (p - 2)` of `u` in Hölder's inequality: `1 / r + 1 / p = 1 / 2`.
  set r : ℝ≥0∞ := (2⁻¹ - p⁻¹)⁻¹
  have hp2 : p⁻¹ < 2⁻¹ := ENNReal.inv_lt_inv.2 hp
  have : r.HolderTriple p 2 := ⟨by rw [inv_inv, tsub_add_cancel_of_le hp2.le]⟩
  have hr : r ≠ ∞ := ENNReal.inv_ne_top.2 (tsub_pos_of_lt hp2).ne'
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  have hθ : θ ∈ Icc (0 : ℝ) 1 := ENNReal.natCast_div_toReal_mem_Icc hdp
  have hrinv : ((r.toNNReal : ℝ))⁻¹ = 2⁻¹ - θ / d := by
    rw [ENNReal.coe_toNNReal_eq_toReal, ← ENNReal.toReal_inv, inv_inv,
      ENNReal.toReal_sub_of_le hp2.le (by simp), ENNReal.toReal_inv, div_div_cancel_left₀ hd0]
    norm_num
  obtain ⟨C, hC⟩ := exists_eLpNorm_le_mul_eLpNorm_rpow_mul_eLpNorm_rpow_of_hasWeakFDerivOn
    (F := F) hd hθ hrinv
  rw [ENNReal.coe_toNNReal hr] at hC
  refine ⟨C, fun {u U v} hu hu2 hU hv ↦ ?_⟩
  calc ∫⁻ x, ‖u x‖ₑ * (‖U x‖ₑ * ‖v x‖ₑ)
      ≤ eLpNorm u r volume * (eLpNorm U 2 volume * eLpNorm v p volume) :=
        lintegral_enorm_mul_enorm_mul_enorm_le (s := 2) hu2.aestronglyMeasurable
          hU.aestronglyMeasurable hv
    _ ≤ C * eLpNorm u 2 volume ^ (1 - θ) * eLpNorm U 2 volume ^ θ *
        (eLpNorm U 2 volume * eLpNorm v p volume) := by
        gcongr
        exact hC hu hu2 hU
    _ = _ := by
        rw [ENNReal.rpow_add_of_nonneg _ _ zero_le_one hθ.1, ENNReal.rpow_one]
        ring

variable [InnerProductSpace ℝ G] {p : ℝ≥0}

/-- *The Prodi–Serrin bound on the convective integrand.* Let $`d \ge 2` be the dimension of
{lean}`E` and $`d < p < \infty`. A field $`u \in L^2` with a weak derivative $`U \in L^2`, a field
$`\Phi \in L^2` of operators and a field $`v \in L^p` satisfy

$`\left|\int \langle \Phi(x)(u(x)), v(x) \rangle\right| \le C(d, p) \|v\|_p \|\Phi\|_2 \|u\|_2^{1 - d / p} \|U\|_2^{d / p}`

with $`C(d, p) =` {name}`TauCeti.gagliardoNirenbergConst` $`d` $`p`. For $`\Phi = U` the integrand
is $`\langle (u \cdot \nabla) u, v \rangle`; for $`\Phi = \nabla w` and $`v = u` it is
$`\langle (u \cdot \nabla) w, u \rangle`. Norms of operator fields are $`L^2` norms of the pointwise
operator norm. -/
theorem HasWeakFDerivOn.norm_integral_inner_apply_le_of_memLp (hd : 2 ≤ finrank ℝ E)
    (hp : (finrank ℝ E : ℝ) < p) {u : E → G} {U : E → E →L[ℝ] G}
    (hu : HasWeakFDerivOn volume ⊤ u U) (hu2 : MemLp u 2) (hU : MemLp U 2) {Φ : E → G →L[ℝ] F}
    (hΦ : MemLp Φ 2) {v : E → F} (hv : MemLp v p) :
    ‖∫ x, ⟪Φ x (u x), v x⟫_ℝ‖ ≤ gagliardoNirenbergConst (finrank ℝ E) p *
      (eLpNorm v p volume).toReal * (eLpNorm Φ 2 volume).toReal *
      (eLpNorm u 2 volume).toReal ^ (1 - finrank ℝ E / p : ℝ) *
      (eLpNorm U 2 volume).toReal ^ (finrank ℝ E / p : ℝ) := by
  have hp2 : 2 < p := by exact_mod_cast (by exact_mod_cast hd : (2 : ℝ) ≤ _).trans_lt hp
  have hθ : 0 ≤ (finrank ℝ E / p : ℝ) := by positivity
  have hθ' : 0 ≤ (1 - finrank ℝ E / p : ℝ) :=
    sub_nonneg.2 ((div_le_one (by positivity)).2 hp.le)
  have := ENNReal.HolderTriple.two_mul_div_sub_two hp2
  have hGN := hu.eLpNorm_two_mul_div_sub_two_le hd hp hu2 hU
  have hfin : (gagliardoNirenbergConst (finrank ℝ E) p : ℝ≥0∞) *
      eLpNorm u 2 volume ^ (1 - finrank ℝ E / p : ℝ) *
      eLpNorm U 2 volume ^ (finrank ℝ E / p : ℝ) ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top
      (ENNReal.rpow_ne_top_of_nonneg hθ' hu2.eLpNorm_ne_top))
      (ENNReal.rpow_ne_top_of_nonneg hθ hU.eLpNorm_ne_top)
  have hus0 : ((2 * p / (p - 2) : ℝ≥0) : ℝ≥0∞) ≠ 0 :=
    ENNReal.coe_ne_zero.2 (div_pos (mul_pos two_pos (zero_lt_two.trans hp2))
      (tsub_pos_of_lt hp2)).ne'
  have hus : MemLp u (2 * p / (p - 2) : ℝ≥0) :=
    (memLp_iff_eLpNorm_of_ne_zero hus0).2 (hGN.trans_lt hfin.lt_top)
  refine (norm_integral_inner_apply_le_of_holderTriple hus hΦ hv).trans ?_
  have hreal := ENNReal.toReal_mono hfin hGN
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow,
    ENNReal.coe_toReal] at hreal
  calc _ ≤ (eLpNorm v p volume).toReal * ((eLpNorm Φ 2 volume).toReal *
        (gagliardoNirenbergConst (finrank ℝ E) p * (eLpNorm u 2 volume).toReal ^
          (1 - finrank ℝ E / p : ℝ) * (eLpNorm U 2 volume).toReal ^ (finrank ℝ E / p : ℝ))) := by
        gcongr
    _ = _ := by ring

end TauCeti
