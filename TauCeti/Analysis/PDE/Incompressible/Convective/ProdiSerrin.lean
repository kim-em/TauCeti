/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Incompressible.Convective.Form
public import TauCeti.Analysis.PDE.Incompressible.LinearStokes
public import TauCeti.Analysis.Sobolev.GagliardoNirenberg.AnyDimension
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import TauCeti.Analysis.MeanInequalities
import TauCeti.Analysis.Sobolev.GagliardoNirenberg.Holder
import TauCeti.Data.ENNReal.Holder
import TauCeti.Data.ENNReal.Inv
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.Lp.Norm
import scripts.DocRoles

set_option doc.verso true

/-!
# The convective form against a velocity in $`L^p`

Let $`E` be a real inner product space of dimension $`d \ge 2`, and let $`d < p < \infty`. The
exponent $`q` with $`2 / q + d / p = 1` is the time exponent of the Prodi–Serrin class
$`L^q(0, T; L^p)`. For a field $`w \in H^1` and a field $`v \in L^p`, Hölder's inequality with the
exponents $`(2p / (p - 2), 2, p)` and the Gagliardo–Nirenberg inequality

$`\|w\|_{2p / (p - 2)} \le C(d, p) \|w\|_2^{1 - d / p} \|\nabla w\|_2^{d / p}`

give the bound

$`\left|\int \langle (w \cdot \nabla) w, v \rangle\right| \le C(d, p) \|v\|_p \|w\|_2^{2 / q} \|\nabla w\|_2^{1 + d / p}`,

with $`2 / q = 1 - d / p`; this is
{name}`TauCeti.HasWeakFDerivOn.norm_integral_inner_apply_le_of_memLp`, in
{module}`TauCeti.Analysis.Sobolev.GagliardoNirenberg.Holder`. When $`w` is divergence-free,
$`b(w, v, w) = -b(w, w, v)` for the convective form $`b`, so the same bound holds for
$`|b(w, v, w)|`. This is the estimate behind
weak–strong uniqueness in the Prodi–Serrin class: in the energy identity for the difference $`w`
of two solutions, the term $`b(w, v, w)` is absorbed by Young's inequality with the exponents
$`2 / (1 + d / p)` and $`q`, which gives

$`|b(w, v, w)| \le \nu \|\nabla w\|_2^2 + \nu^{1 - q} (C(d, p) \|v\|_p)^q \|w\|_2^2`

for every $`\nu > 0`. At the endpoint $`p = \infty`, $`q = 2` no interpolation is needed, and
$`|b(w, v, w)| \le \|v\|_{\infty} \|w\|_2 \|\nabla w\|_2`.

The same Hölder and Gagliardo–Nirenberg step, applied to $`b(u, u, w) = -b(u, w, u)`, bounds the
convective term $`B(u, u) = \mathbb{P} (u \cdot \nabla) u` of a field $`u \in H^1_{\sigma} \cap L^p`
in the dual of $`H^1_{\sigma}`:

$`\|B(u, u)\|_{(H^1_{\sigma})^*} \le C(d, p) \|u\|_p \|u\|_2^{1 - d / p} \|\nabla u\|_2^{d / p}`.

For a family $`u(t)` in the energy class $`L^{\infty}(L^2) \cap L^2(H^1)` that also lies in
$`L^q(L^p)`, Hölder's inequality in time, with $`\|u\|_p \in L^q` and
$`\|\nabla u\|_2^{d / p} \in L^{2p / d}`, then puts $`B(u, u)` in $`L^2((H^1_{\sigma})^*)`, instead
of the exponent $`4 / d` available in the energy class alone; this holds also at the endpoint
$`p = \infty`, $`q = 2`. This is what makes the energy identity of the Gelfand triple available for
weak solutions in the Prodi–Serrin class.

The constant $`C(d, p) = \operatorname{gagliardoNirenbergConst}(d, p)`, that is
{name}`TauCeti.gagliardoNirenbergConst` applied to $`d` and $`p` depends only on $`d` and $`p`; the
Gagliardo–Nirenberg inequality with this constant is
{name}`TauCeti.HasWeakFDerivOn.eLpNorm_two_mul_div_sub_two_le`, in
{module}`TauCeti.Analysis.Sobolev.GagliardoNirenberg.AnyDimension`. Norms of gradients are $`L^2`
norms of the pointwise operator norm, which is at most the Hilbert–Schmidt norm.

With an unspecified constant, the bound also holds at the endpoints. The estimate holds for
$`d \le p \le \infty` with $`2 < p`, where $`d / p = 0` for $`p = \infty`, so in dimension
$`d \in \{3, 4\}` it covers the Sobolev endpoint $`p = d`. It follows from the bound on
$`\int \|u\| \|\nabla u\| \|v\|` for fields with values in any real inner product space,
{name}`TauCeti.exists_lintegral_enorm_mul_enorm_mul_enorm_le_of_hasWeakFDerivOn` in
{module}`TauCeti.Analysis.Sobolev.GagliardoNirenberg.Holder`. The absorbed form holds for
$`d < p \le \infty` and every $`q` with $`2 / q + d / p = 1`, through Young's inequality with a
parameter, {name}`Real.mul_le_mul_rpow_add_div_mul_rpow`.

## Main declarations

* {forward}`TauCeti.norm_convectiveForm_apply_le_of_memLp`: the bound on $`b(w, v, w)`.
* {forward}`TauCeti.norm_convectiveForm_apply_le_add_of_memLp`: its absorbed form.
* {forward}`TauCeti.norm_convectiveForm_apply_le_of_memLp_top`: the endpoint $`p = \infty`.
* {forward}`TauCeti.exists_norm_convectiveForm_apply_le_of_isSolenoidalOn`: the bound on
  $`b(w, v, w)` for $`d \le p \le \infty`, with an unspecified constant.
* {forward}`TauCeti.exists_norm_convectiveForm_apply_le_add_of_isSolenoidalOn`: its absorbed form
  for $`d < p \le \infty`.
* {forward}`TauCeti.SolenoidalW1p.norm_convectiveFormL_apply_self_le_of_memLp` and
  {forward}`TauCeti.SolenoidalW1p.norm_convectiveFormL_apply_self_le_of_memLp_top`: the bound on
  $`B(u, u)` in $`(H^1_{\sigma})^*`.
* {forward}`TauCeti.SolenoidalW1p.memLp_convectiveFormL_comp_of_memLp`: in the Prodi–Serrin class,
  $`B(u, u) \in L^2((H^1_{\sigma})^*)`.
* {forward}`TauCeti.SolenoidalW1p.exists_norm_convectiveFormL_apply_self_apply_le` and
  {forward}`TauCeti.SolenoidalW1p.exists_norm_convectiveFormL_apply_le_add`: the bounds used for
  weak–strong uniqueness, in
  {module -checked}`TauCeti.Analysis.PDE.Incompressible.WeakStrongUniqueness`.

## References

* G. Prodi, _Un teorema di unicità per le equazioni di Navier–Stokes_, Ann. Mat. Pura Appl. 48
  (1959), 173–182.
* J. Serrin, _The initial value problem for the Navier–Stokes equations_, in Nonlinear Problems,
  University of Wisconsin Press, 1963, 69–98.
* G. P. Galdi, _An introduction to the Navier–Stokes initial-boundary value problem_, in
  Fundamental Directions in Mathematical Fluid Mechanics, Birkhäuser, 2000, Theorem 4.2.
* J. Bedrossian, V. Vicol, *The Mathematical Analysis of the Incompressible Euler and Navier–Stokes
  Equations*, Theorem 4.8.
-/

public section

noncomputable section

open MeasureTheory Module Set TopologicalSpace
open scoped ENNReal NNReal InnerProductSpace

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {p : ℝ≥0}

/-- The Prodi–Serrin exponents: if $`d < r` and $`2 / q + d / r = 1`, then $`0 \le d / r < 1` and
$`2 \le q`. -/
theorem div_nonneg_and_div_lt_one_and_two_le_of_prodiSerrin {d : ℕ} {r : ℝ≥0∞} {q : ℝ}
    (hr : (d : ℝ≥0∞) < r) (hqr : 2 / q + d / r.toReal = 1) :
    0 ≤ (d : ℝ) / r.toReal ∧ (d : ℝ) / r.toReal < 1 ∧ (2 : ℝ) ≤ q := by
  have hθ1 : (d : ℝ) / r.toReal < 1 := by
    simpa [div_eq_mul_inv] using
      (ENNReal.natCast_lt_natCast_mul_iff (k := 1) (bot_le.trans_lt hr).ne').1 (by simpa using hr)
  have hθ0 : 0 ≤ (d : ℝ) / r.toReal := by positivity
  have hq0 : 0 < q := (div_pos_iff_of_pos_left two_pos).1 (by linarith)
  exact ⟨hθ0, hθ1, (div_le_one hq0).1 (by linarith)⟩

/-- The Prodi–Serrin exponent {lean}`q` with $`2 / q + d / r = 1` and $`d < r` is nonzero. -/
theorem ne_zero_of_prodiSerrin {d : ℕ} {r : ℝ≥0∞} {q : ℝ} (hr : (d : ℝ≥0∞) < r)
    (hqr : 2 / q + d / r.toReal = 1) : q ≠ 0 :=
  (zero_lt_two.trans_le (div_nonneg_and_div_lt_one_and_two_le_of_prodiSerrin hr hqr).2.2).ne'

variable (hd : finrank ℝ E ∈ Icc 2 4)
  (w v : WeakDerivStep volume ⊤ 2
    (ContinuousLinearMap.id ℝ (Lp E 2 ((volume : Measure E).restrict (⊤ : Opens E)))))

/-- For a divergence-free field {lean}`w`, the convective form $`b(w, v, w)` is the integral
$`-\int \langle (w \cdot \nabla) w, v \rangle`. -/
private theorem convectiveForm_apply_eq_neg_integral
    (hw : IsSolenoidalOn volume ⊤ ⇑(WeakDerivStep.prev _ w)) :
    convectiveForm E hd w v w = -∫ x, ⟪WeakDerivStep.weakFDeriv _ w x
      (WeakDerivStep.prev _ w x), WeakDerivStep.prev _ v x⟫_ℝ := by
  rw [convectiveForm_apply_eq_neg_of_isSolenoidalOn hd v w hw, convectiveForm_apply]

/-- *The Prodi–Serrin bound on the convective form.* Let $`d \in \{2, 3, 4\}` be the dimension of
{lean}`E` and $`d < p < \infty`. For fields $`w, v \in H^1(E, E)` with {lean}`w` divergence-free and
$`v \in L^p`,

$`|b(w, v, w)| \le C(d, p) \|v\|_p \|w\|_2^{1 - d / p} \|\nabla w\|_2^{1 + d / p}`

with $`C(d, p) = \operatorname{gagliardoNirenbergConst}(d, p)`, that is
{name}`TauCeti.gagliardoNirenbergConst` applied to $`d` and $`p`. With $`2 / q + d / p = 1` the
exponent of $`\|w\|_2` is $`2 / q`. -/
theorem norm_convectiveForm_apply_le_of_memLp (hp : (finrank ℝ E : ℝ) < p)
    (hw : IsSolenoidalOn volume ⊤ ⇑(WeakDerivStep.prev _ w))
    (hv : MemLp (⇑(WeakDerivStep.prev _ v)) p) :
    ‖convectiveForm E hd w v w‖ ≤ gagliardoNirenbergConst (finrank ℝ E) p *
      (eLpNorm (⇑(WeakDerivStep.prev _ v)) p volume).toReal *
      ‖WeakDerivStep.prev _ w‖ ^ (1 - finrank ℝ E / p : ℝ) *
      ‖WeakDerivStep.weakFDeriv _ w‖ ^ (1 + finrank ℝ E / p : ℝ) := by
  rw [convectiveForm_apply_eq_neg_integral hd w v hw, norm_neg, Lp.norm_def, Lp.norm_def,
    eLpNorm_restrict_coe_opens_top, eLpNorm_restrict_coe_opens_top,
    Real.rpow_one_add' ENNReal.toReal_nonneg (by positivity)]
  refine (HasWeakFDerivOn.norm_integral_inner_apply_le_of_memLp hd.1 hp
    (WeakDerivStep.hasWeakFDerivOn_base_prev _ w) (Lp.memLp_of_restrict_coe_opens_top _)
    (Lp.memLp_of_restrict_coe_opens_top _) (Lp.memLp_of_restrict_coe_opens_top _) hv).trans_eq ?_
  rw [ContinuousLinearMap.id_apply]
  ring

/-- *The absorbed Prodi–Serrin bound on the convective form.* Let $`d \in \{2, 3, 4\}` be the
dimension of {lean}`E`, $`d < p < \infty` and $`q = 2p / (p - d)`, so that $`2 / q + d / p = 1`. For
fields $`w, v \in H^1(E, E)` with {lean}`w` divergence-free and $`v \in L^p`, and every $`\nu > 0`,

$`|b(w, v, w)| \le \nu \|\nabla w\|_2^2 + \nu^{1 - q} (C(d, p) \|v\|_p)^q \|w\|_2^2`

with $`C(d, p) = \operatorname{gagliardoNirenbergConst}(d, p)`, that is
{name}`TauCeti.gagliardoNirenbergConst` applied to $`d` and $`p`. In the energy identity for the
difference of two solutions with viscosity {lean}`ν`, the first term is absorbed by the dissipation,
and the factor $`\|v\|_p^q` is integrable in time exactly when $`v \in L^q(L^p)`. -/
theorem norm_convectiveForm_apply_le_add_of_memLp (hp : (finrank ℝ E : ℝ) < p)
    (hw : IsSolenoidalOn volume ⊤ ⇑(WeakDerivStep.prev _ w))
    (hv : MemLp (⇑(WeakDerivStep.prev _ v)) p) {ν : ℝ} (hν : 0 < ν) :
    ‖convectiveForm E hd w v w‖ ≤ ν * ‖WeakDerivStep.weakFDeriv _ w‖ ^ 2 +
      ν ^ (1 - 2 * p / (p - finrank ℝ E) : ℝ) * (gagliardoNirenbergConst (finrank ℝ E) p *
        (eLpNorm (⇑(WeakDerivStep.prev _ v)) p volume).toReal) ^ (2 * p / (p - finrank ℝ E) : ℝ) *
      ‖WeakDerivStep.prev _ w‖ ^ 2 := by
  have hp0 : (0 : ℝ) < p := (Nat.cast_nonneg _).trans_lt hp
  have hθ1 : (finrank ℝ E / p : ℝ) < 1 := (div_lt_one hp0).2 hp
  have hq : 2 / (1 - finrank ℝ E / p : ℝ) = 2 * p / (p - finrank ℝ E) := by
    field_simp
  refine (norm_convectiveForm_apply_le_of_memLp hd w v hp hw hv).trans ?_
  set A : ℝ := gagliardoNirenbergConst (finrank ℝ E) p *
    (eLpNorm (⇑(WeakDerivStep.prev _ v)) p volume).toReal
  have hA : 0 ≤ A := by positivity
  -- Young's inequality, with `x = A ‖w‖₂ ^ (1 - d / p)` and `x ^ q = A ^ q ‖w‖₂ ^ 2`.
  have h := Real.mul_rpow_one_add_le_mul_sq_add ((neg_nonpos.2 zero_le_one).trans (by positivity))
    hθ1
    (by positivity : 0 ≤ A * ‖WeakDerivStep.prev _ w‖ ^ (1 - finrank ℝ E / p : ℝ))
    (norm_nonneg (WeakDerivStep.weakFDeriv _ w)) hν
  rw [hq, Real.mul_rpow hA (by positivity), ← Real.rpow_mul (norm_nonneg _),
    show (1 - finrank ℝ E / p : ℝ) * (2 * p / (p - finrank ℝ E)) = (2 : ℕ) by
      field_simp [(sub_pos.2 hp).ne']; ring,
    Real.rpow_natCast] at h
  exact h.trans_eq (by ring)

/-- *The convective form against a bounded velocity*, the endpoint $`p = \infty` of the Prodi–Serrin
bound: for fields $`w, v \in H^1(E, E)` with {lean}`w` divergence-free and $`v \in L^{\infty}`,
$`|b(w, v, w)| \le \|v\|_{\infty} \|w\|_2 \|\nabla w\|_2`, in every dimension $`d \in \{2, 3, 4\}`
and with constant $`1`. -/
theorem norm_convectiveForm_apply_le_of_memLp_top
    (hw : IsSolenoidalOn volume ⊤ ⇑(WeakDerivStep.prev _ w))
    (hv : MemLp (⇑(WeakDerivStep.prev _ v)) ∞) :
    ‖convectiveForm E hd w v w‖ ≤ (eLpNorm (⇑(WeakDerivStep.prev _ v)) ∞ volume).toReal *
      ‖WeakDerivStep.prev _ w‖ * ‖WeakDerivStep.weakFDeriv _ w‖ := by
  rw [convectiveForm_apply_eq_neg_integral hd w v hw, norm_neg, Lp.norm_def, Lp.norm_def,
    eLpNorm_restrict_coe_opens_top, eLpNorm_restrict_coe_opens_top]
  refine (norm_integral_inner_apply_le_of_holderTriple (p := ∞) (s := 2)
    (Lp.memLp_of_restrict_coe_opens_top _) (Lp.memLp_of_restrict_coe_opens_top _) hv).trans ?_
  exact le_of_eq (by ring)

/-! ### The endpoints, with an unspecified constant -/

/-- For a divergence-free field {lean}`w`, $`|b(w, v, w)| \le \int \|w\| \|\nabla w\| \|v\|`. -/
private theorem enorm_convectiveForm_apply_le_lintegral
    (hw : IsSolenoidalOn volume ⊤ ⇑(WeakDerivStep.prev _ w)) :
    ‖convectiveForm E hd w v w‖ₑ ≤ ∫⁻ x, ‖WeakDerivStep.prev _ w x‖ₑ *
      (‖WeakDerivStep.weakFDeriv _ w x‖ₑ * ‖WeakDerivStep.prev _ v x‖ₑ) := by
  rw [convectiveForm_apply_eq_neg_integral hd w v hw, eNorm_neg]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun x ↦ ?_)
  simp only [← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ((norm_inner_le_norm _ _).trans ?_)
  rw [mul_left_comm, ← mul_assoc]
  gcongr
  exact ContinuousLinearMap.le_opNorm _ _

/-- For a divergence-free field {lean}`w`, a finite bound {lean}`X` on
$`\int \|w\| \|\nabla w\| \|v\|` gives $`|b(w, v, w)|` at most {lean}`X.toReal`. -/
private theorem norm_convectiveForm_apply_le_toReal
    (hw : IsSolenoidalOn volume ⊤ ⇑(WeakDerivStep.prev _ w)) {X : ℝ≥0∞}
    (h : ∫⁻ x, ‖WeakDerivStep.prev _ w x‖ₑ *
      (‖WeakDerivStep.weakFDeriv _ w x‖ₑ * ‖WeakDerivStep.prev _ v x‖ₑ) ≤ X) (hX : X ≠ ∞) :
    ‖convectiveForm E hd w v w‖ ≤ X.toReal :=
  (toReal_eNorm _).symm.trans_le
    (ENNReal.toReal_mono hX ((enorm_convectiveForm_apply_le_lintegral hd w v hw).trans h))

/-- *The Prodi–Serrin estimate for the convective form, up to the endpoints.* Let {lean}`E` have
dimension $`d \in \{2, 3, 4\}`, and let $`d \le p \le \infty` with $`2 < p`. There is a constant
$`C` such that for every divergence-free $`w \in H^1(E, E)` and every $`v \in H^1(E, E) \cap L^p`,

$`|b(w, v, w)| \le C \|v\|_p \|w\|_2^{1 - d / p} \|\nabla w\|_2^{1 + d / p}`,

where $`d / p = 0` for $`p = \infty`. With $`2 / q + d / p = 1`, the exponent of $`\|w\|_2` is
$`2 / q`. For $`d < p < \infty` the explicit constant $`C(d, p)` is
{name}`TauCeti.norm_convectiveForm_apply_le_of_memLp`; this form also covers $`p = \infty` and the
Sobolev endpoint $`p = d` in dimension $`d \in \{3, 4\}`. -/
theorem exists_norm_convectiveForm_apply_le_of_isSolenoidalOn {p : ℝ≥0∞}
    (hdp : (finrank ℝ E : ℝ≥0∞) ≤ p) (hp : 2 < p) :
    ∃ C : ℝ, ∀ {w v : WeakDerivStep volume ⊤ 2
      (ContinuousLinearMap.id ℝ (Lp E 2 ((volume : Measure E).restrict (⊤ : Opens E))))},
      IsSolenoidalOn volume ⊤ ⇑(WeakDerivStep.prev _ w) →
      MemLp (⇑(WeakDerivStep.prev _ v)) p →
      ‖convectiveForm E hd w v w‖ ≤ C * (eLpNorm (⇑(WeakDerivStep.prev _ v)) p volume).toReal *
        ‖WeakDerivStep.prev _ w‖ ^ (1 - finrank ℝ E / p.toReal) *
        ‖WeakDerivStep.weakFDeriv _ w‖ ^ (1 + finrank ℝ E / p.toReal) := by
  obtain ⟨C, hC⟩ := exists_lintegral_enorm_mul_enorm_mul_enorm_le_of_hasWeakFDerivOn
    (F := E) (G := E) hd.1 hdp hp
  refine ⟨C, fun {w v} hw hv ↦ ?_⟩
  have hw2 := Lp.memLp_of_restrict_coe_opens_top (WeakDerivStep.prev _ w)
  have hW2 := Lp.memLp_of_restrict_coe_opens_top (WeakDerivStep.weakFDeriv _ w)
  have hθ := ENNReal.natCast_div_toReal_mem_Icc hdp
  refine (norm_convectiveForm_apply_le_toReal hd w v hw
    (hC (WeakDerivStep.hasWeakFDerivOn_base_prev _ w) hw2 hW2 hv.aestronglyMeasurable)
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top
      hv.eLpNorm_ne_top) (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.2 hθ.2) hw2.eLpNorm_ne_top))
      (ENNReal.rpow_ne_top_of_nonneg (by linarith [hθ.1]) hW2.eLpNorm_ne_top))).trans_eq ?_
  simp only [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.coe_toReal, toReal_eLpNorm,
    Lp.norm_eq_lpNorm_of_restrict_coe_opens_top]

/-- *The absorbed Prodi–Serrin estimate, up to $`p = \infty`.* Let {lean}`E` have dimension
$`d \in \{2, 3, 4\}`, let $`d < p \le \infty` and $`2 / q + d / p = 1`, where $`d / p = 0` for
$`p = \infty`. There is a constant $`C` such that for every $`\nu > 0`, every divergence-free
$`w \in H^1(E, E)` and every $`v \in H^1(E, E) \cap L^p`,

$`|b(w, v, w)| \le \nu \|\nabla w\|_2^2 + C \nu^{1 - q} \|v\|_p^q \|w\|_2^2`.

This follows from {name}`TauCeti.exists_norm_convectiveForm_apply_le_of_isSolenoidalOn` and Young's
inequality with the exponents $`2 / (1 + d / p)` and $`2 / (1 - d / p) = q`. For $`p < \infty` the
form with the explicit constant is {name}`TauCeti.norm_convectiveForm_apply_le_add_of_memLp`; this
one also covers $`p = \infty`, $`q = 2`. -/
theorem exists_norm_convectiveForm_apply_le_add_of_isSolenoidalOn {p : ℝ≥0∞}
    (hdp : (finrank ℝ E : ℝ≥0∞) < p) {q : ℝ} (hq : 2 / q + finrank ℝ E / p.toReal = 1) :
    ∃ C : ℝ, ∀ {ν : ℝ}, 0 < ν → ∀ {w v : WeakDerivStep volume ⊤ 2
      (ContinuousLinearMap.id ℝ (Lp E 2 ((volume : Measure E).restrict (⊤ : Opens E))))},
      IsSolenoidalOn volume ⊤ ⇑(WeakDerivStep.prev _ w) →
      MemLp (⇑(WeakDerivStep.prev _ v)) p →
      ‖convectiveForm E hd w v w‖ ≤ ν * ‖WeakDerivStep.weakFDeriv _ w‖ ^ 2 +
        C * ν ^ (1 - q) * (eLpNorm (⇑(WeakDerivStep.prev _ v)) p volume).toReal ^ q *
          ‖WeakDerivStep.prev _ w‖ ^ 2 := by
  obtain ⟨K, hK⟩ := exists_norm_convectiveForm_apply_le_of_isSolenoidalOn hd hdp.le
    ((Nat.ofNat_le_cast.2 hd.1).trans_lt hdp)
  obtain ⟨hθ0, hθ1, -⟩ := div_nonneg_and_div_lt_one_and_two_le_of_prodiSerrin hdp hq
  have hq0 := ne_zero_of_prodiSerrin hdp hq
  set θ : ℝ := finrank ℝ E / p.toReal
  have hθ1' : 1 - θ ≠ 0 := by linarith
  have hθ1'' : 1 + θ ≠ 0 := by linarith
  have hqeq : q = 2 / (1 - θ) := by
    field_simp at hq ⊢
    linarith
  have hq2 : (1 - θ) * q = 2 := by rw [hqeq]; field_simp
  -- Young's inequality with the exponents `P = 2 / (1 + θ)` and `q = 2 / (1 - θ)`.
  set P : ℝ := 2 / (1 + θ)
  have hP : (1 + θ) * P = 2 := by simp only [P]; field_simp
  have hPq : P.HolderConjugate q := Real.holderConjugate_iff.2
    ⟨by simp only [P]; rw [lt_div_iff₀ (by linarith)]; linarith,
      by simp only [P]; rw [hqeq, inv_div, inv_div]; ring⟩
  refine ⟨P ^ (1 - q) / q * max K 0 ^ q, fun {ν} hν {w v} hw hv ↦ ?_⟩
  set X := ‖WeakDerivStep.weakFDeriv _ w‖
  set Y := ‖WeakDerivStep.prev _ w‖
  set V := (eLpNorm (⇑(WeakDerivStep.prev _ v)) p volume).toReal
  calc ‖convectiveForm E hd w v w‖ ≤ K * V * Y ^ (1 - θ) * X ^ (1 + θ) := hK hw hv
    _ ≤ X ^ (1 + θ) * (max K 0 * V * Y ^ (1 - θ)) := by
        rw [mul_comm]
        gcongr
        exact le_max_left _ _
    _ ≤ ν * (X ^ (1 + θ)) ^ P + (P * ν) ^ (1 - q) / q * (max K 0 * V * Y ^ (1 - θ)) ^ q :=
        Real.mul_le_mul_rpow_add_div_mul_rpow (by positivity) (by positivity) hPq hν
    _ = _ := by
        have hX : (X ^ (1 + θ)) ^ P = X ^ 2 := by
          rw [← Real.rpow_mul (by positivity), hP, Real.rpow_two]
        have hY : (max K 0 * V * Y ^ (1 - θ)) ^ q = max K 0 ^ q * V ^ q * Y ^ 2 := by
          rw [Real.mul_rpow (by positivity) (by positivity),
            Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity), hq2,
            Real.rpow_two]
        rw [hX, hY, Real.mul_rpow (by positivity) hν.le]
        ring

/-! ### The convective term on $`H^1_{\sigma}` against a velocity in $`L^p` -/

namespace SolenoidalW1p

variable (u : SolenoidalW1p E 2 (volume : Measure E))

/-- *The Prodi–Serrin bound on the convective term in $`(H^1_{\sigma})^*`.* Let $`d \in \{2, 3, 4\}`
be the dimension of {lean}`E` and $`d < p < \infty`. A field $`u \in H^1_{\sigma}(E)` that also lies
in $`L^p` satisfies

$`\|B(u, u)\| \le C(d, p) \|u\|_p \|u\|_2^{1 - d / p} \|\nabla u\|_2^{d / p}`

with $`C(d, p) = \operatorname{gagliardoNirenbergConst}(d, p)`, that is
{name}`TauCeti.gagliardoNirenbergConst` applied to $`d` and $`p`, where
$`B(u, u) = \mathbb{P} (u \cdot \nabla) u` is {name}`TauCeti.SolenoidalW1p.convectiveFormL` and the
norm is that of the dual of $`H^1_{\sigma}(E)`. -/
theorem norm_convectiveFormL_apply_self_le_of_memLp (hp : (finrank ℝ E : ℝ) < p)
    (hu : MemLp (⇑(toLpL E 2 volume u : Lp E 2 (volume : Measure E))) p) :
    ‖convectiveFormL hd u u‖ ≤ gagliardoNirenbergConst (finrank ℝ E) p *
      (eLpNorm (⇑(toLpL E 2 volume u : Lp E 2 (volume : Measure E))) p volume).toReal *
      ‖toLpL E 2 volume u‖ ^ (1 - finrank ℝ E / p : ℝ) *
      ‖weakFDerivL E 2 volume u‖ ^ (finrank ℝ E / p : ℝ) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
  -- `B(u, u) w = -B(u, w) u = -∫ ⟪(u · ∇) w, u⟫`.
  rw [convectiveFormL_apply_apply_eq_neg, norm_neg, convectiveFormL_apply_apply_apply]
  refine (HasWeakFDerivOn.norm_integral_inner_apply_le_of_memLp hd.1 hp (hasWeakFDerivOn u)
    (Lp.memLp _) (Lp.memLp _) (Lp.memLp _) hu).trans ?_
  rw [← Lp.norm_def, ← Lp.norm_def, ← Lp.norm_def, Submodule.norm_coe]
  grw [norm_weakFDerivL_apply_le w]
  exact le_of_eq (by ring)

/-- *The convective term in $`(H^1_{\sigma})^*` against a bounded velocity*, the endpoint
$`p = \infty` of {name}`TauCeti.SolenoidalW1p.norm_convectiveFormL_apply_self_le_of_memLp`: in every
dimension $`d \in \{2, 3, 4\}`, a field $`u \in H^1_{\sigma}(E)` that is also essentially bounded
satisfies $`\|B(u, u)\| \le \|u\|_{\infty} \|u\|_2`. -/
theorem norm_convectiveFormL_apply_self_le_of_memLp_top
    (hu : MemLp (⇑(toLpL E 2 volume u : Lp E 2 (volume : Measure E))) ∞) :
    ‖convectiveFormL hd u u‖ ≤
      (eLpNorm (⇑(toLpL E 2 volume u : Lp E 2 (volume : Measure E))) ∞ volume).toReal *
        ‖toLpL E 2 volume u‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
  rw [convectiveFormL_apply_apply_eq_neg, norm_neg, convectiveFormL_apply_apply_apply]
  refine (norm_integral_inner_apply_le_of_holderTriple (p := ∞) (s := 2) (Lp.memLp _)
    (Lp.memLp _) hu).trans ?_
  rw [← Lp.norm_def, ← Lp.norm_def, Submodule.norm_coe]
  grw [norm_weakFDerivL_apply_le w]
  exact le_of_eq (by ring)

/-- For $`d < r \le \infty`, the two bounds above have the common form
$`\|B(u, u)\| \le K \|u\|_r \|u\|_2^{1 - d / r} \|\nabla u\|_2^{d / r}`, with $`d / \infty = 0`. -/
private theorem exists_norm_convectiveFormL_apply_self_le {r : ℝ≥0∞}
    (hr : (finrank ℝ E : ℝ≥0∞) < r) :
    ∃ K, 0 ≤ K ∧ ∀ u : SolenoidalW1p E 2 (volume : Measure E),
      MemLp (⇑(toLpL E 2 volume u : Lp E 2 (volume : Measure E))) r →
      ‖convectiveFormL hd u u‖ ≤ K *
        (eLpNorm (⇑(toLpL E 2 volume u : Lp E 2 (volume : Measure E))) r volume).toReal *
        ‖toLpL E 2 volume u‖ ^ (1 - finrank ℝ E / r.toReal) *
        ‖weakFDerivL E 2 volume u‖ ^ (finrank ℝ E / r.toReal) := by
  rcases eq_or_ne r ∞ with rfl | hr'
  · refine ⟨1, zero_le_one, fun u hu ↦ ?_⟩
    simpa using norm_convectiveFormL_apply_self_le_of_memLp_top hd u hu
  · lift r to ℝ≥0 using hr'
    refine ⟨gagliardoNirenbergConst (finrank ℝ E) r, NNReal.coe_nonneg _, fun u hu ↦ ?_⟩
    rw [ENNReal.coe_toReal]
    exact norm_convectiveFormL_apply_self_le_of_memLp hd u (by exact_mod_cast hr) hu

/-- If the $`L^2` class of $`\varphi \in H^1_{\sigma}` is represented by $`\psi \in L^r`, then
{lean}`φ` lies in $`L^r` with $`L^r` norm $`\|\psi\|`. -/
private theorem memLp_prev_subtypeₗᵢ_and_eLpNorm_eq {r : ℝ≥0∞}
    {φ : SolenoidalW1p E 2 (volume : Measure E)} {ψ : Lp E r (volume : Measure E)}
    (hφ : ⇑(toLpL E 2 volume φ : Lp E 2 (volume : Measure E)) =ᵐ[volume] ⇑ψ) :
    MemLp (⇑(WeakDerivStep.prev _ (subtypeₗᵢ E 2 volume φ))) r ∧
      (eLpNorm (⇑(WeakDerivStep.prev _ (subtypeₗᵢ E 2 volume φ))) r volume).toReal = ‖ψ‖ := by
  rw [coeFn_prev_subtypeₗᵢ, eLpNorm_congr_ae hφ, ← Lp.norm_def]
  exact ⟨(Lp.memLp ψ).ae_eq hφ.symm, rfl⟩

/-- *The convective term against a field in $`L^r`.* For $`d < r \le \infty` and $`\theta = d / r`,
$`B(u, u) \varphi` is controlled by the $`L^r` norm of $`\varphi \in H^1_{\sigma}`:
$`|B(u, u) \varphi| = |b(u, \varphi, u)| \le K \|u\|_2^{1 - \theta} \|\nabla u\|_2^{1 + \theta} \|\psi\|_r`,
where $`\psi \in L^r` is the class of $`\varphi`. -/
theorem exists_norm_convectiveFormL_apply_self_apply_le {r : ℝ≥0∞}
    (hr : (finrank ℝ E : ℝ≥0∞) < r) :
    ∃ K : ℝ, ∀ (u φ : SolenoidalW1p E 2 (volume : Measure E)) (ψ : Lp E r (volume : Measure E)),
      ⇑(toLpL E 2 volume φ : Lp E 2 (volume : Measure E)) =ᵐ[volume] ⇑ψ →
      ‖convectiveFormL hd u u φ‖ ≤ K * ‖toLpL E 2 volume u‖ ^ (1 - finrank ℝ E / r.toReal) *
        ‖weakFDerivL E 2 volume u‖ ^ (1 + finrank ℝ E / r.toReal) * ‖ψ‖ := by
  obtain ⟨K, hK⟩ := exists_norm_convectiveForm_apply_le_of_isSolenoidalOn hd hr.le
    ((Nat.ofNat_le_cast.2 hd.1).trans_lt hr)
  refine ⟨K, fun u φ ψ hφ ↦ ?_⟩
  obtain ⟨hφr, hφn⟩ := memLp_prev_subtypeₗᵢ_and_eLpNorm_eq hφ
  have h := hK u.isSolenoidalOn hφr
  rw [hφn, norm_prev_subtypeₗᵢ, norm_weakFDeriv_subtypeₗᵢ] at h
  rw [convectiveFormL_apply_apply_eq_neg, norm_neg, convectiveFormL_apply_apply,
    ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap]
  exact h.trans_eq (by ring)

/-- *The absorbed Prodi–Serrin bound on $`H^1_{\sigma}`.* For $`d < r \le \infty` and
$`2 / q + d / r = 1`, there is $`C \ge 0` such that for $`z, v \in H^1_{\sigma}(E)` with
$`v \in L^r` and every $`\nu > 0`,
$`|b(z, v, z)| \le \nu \|\nabla z\|^2 + C \nu^{1-q} \|v\|_r^q \|z\|_2^2`, with $`\|\nabla z\|^2` the
gradient form {name}`TauCeti.SolenoidalW1p.gradientForm`. -/
theorem exists_norm_convectiveFormL_apply_le_add {r : ℝ≥0∞} [Fact (1 ≤ r)] {q : ℝ≥0}
    (hr : (finrank ℝ E : ℝ≥0∞) < r) (hqr : 2 / (q : ℝ) + finrank ℝ E / r.toReal = 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ν : ℝ}, 0 < ν → ∀ (z v : SolenoidalW1p E 2 (volume : Measure E))
      (W : Lp E r (volume : Measure E)),
      ⇑(toLpL E 2 volume v : Lp E 2 (volume : Measure E)) =ᵐ[volume] ⇑W →
      ‖convectiveFormL hd z v z‖ ≤ ν * gradientForm volume z z +
        C * ν ^ (1 - (q : ℝ)) * ‖W‖ ^ (q : ℝ) * ‖toLpL E 2 volume z‖ ^ 2 := by
  obtain ⟨C, hC⟩ := exists_norm_convectiveForm_apply_le_add_of_isSolenoidalOn hd hr hqr
  refine ⟨max C 0, le_max_right _ _, fun {ν} hν z v W hvW ↦ ?_⟩
  obtain ⟨hvr, hvn⟩ := memLp_prev_subtypeₗᵢ_and_eLpNorm_eq hvW
  have h := hC hν z.isSolenoidalOn hvr
  rw [hvn, norm_prev_subtypeₗᵢ, norm_weakFDeriv_subtypeₗᵢ] at h
  rw [convectiveFormL_apply_apply, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap]
  refine h.trans (add_le_add (mul_le_mul_of_nonneg_left
    (norm_weakFDerivL_sq_le_gradientForm (μ := volume) z) hν.le) ?_)
  gcongr
  exact le_max_left _ _

variable {α : Type*} [MeasurableSpace α] {ν : Measure α}
  {u : α → SolenoidalW1p E 2 (volume : Measure E)} {r : ℝ≥0∞} [Fact (1 ≤ r)] {q : ℝ≥0}

/-- *The convective term in the Prodi–Serrin class*, in dimension $`d \in \{2, 3, 4\}`: let
$`d < r \le \infty` and $`2 / q + d / r = 1`. If a family $`u(t)` in $`H^1_{\sigma}(E)` lies in
$`L^{\infty}(L^2)`, with gradients in $`L^2(L^2)`, and agrees almost everywhere with a family
$`v \in L^q(L^r)`, then $`B(u, u)` lies in $`L^2((H^1_{\sigma})^*)`. For a field in the energy class
alone the exponent is only $`4 / d` ({name}`TauCeti.SolenoidalW1p.memLp_convectiveFormL_comp`). -/
theorem memLp_convectiveFormL_comp_of_memLp (hr : (finrank ℝ E : ℝ≥0∞) < r)
    (hqr : 2 / (q : ℝ) + finrank ℝ E / r.toReal = 1) (hu : AEStronglyMeasurable u ν)
    (hu2 : MemLp (fun t ↦ (toLpL E 2 volume (u t) : Lp E 2 (volume : Measure E))) ∞ ν)
    (hU : MemLp (fun t ↦ weakFDerivL E 2 volume (u t)) 2 ν)
    {v : α → Lp E r (volume : Measure E)} (hv : MemLp v q ν)
    (huv : ∀ᵐ t ∂ν, ⇑(toLpL E 2 volume (u t) : Lp E 2 (volume : Measure E)) =ᵐ[volume] v t) :
    MemLp (fun t ↦ convectiveFormL hd (u t) (u t)) 2 ν := by
  obtain ⟨hθ, hθ1, -⟩ := div_nonneg_and_div_lt_one_and_two_le_of_prodiSerrin hr hqr
  set θ : ℝ := finrank ℝ E / r.toReal
  have hq := ne_zero_of_prodiSerrin hr hqr
  -- Hölder's inequality in time: `‖v‖ ∈ L^q` and `‖∇u‖ ^ θ ∈ L^{2 / θ}`, and
  -- `1 / q + θ / 2 = 1 / 2` since `2 / q + θ = 1`.
  have hT : ENNReal.HolderTriple q (2 / ENNReal.ofReal θ) 2 :=
    .of_two_div_add_eq_one (by exact_mod_cast hq) hθ hqr
  have hg : MemLp (fun t ↦ ‖weakFDerivL E 2 volume (u t)‖ ^ θ * ‖v t‖) 2 ν := by
    simpa only [ENNReal.toReal_ofReal hθ, Pi.mul_def] using
      (hU.norm_rpow_div (q := ENNReal.ofReal θ) (.inl two_ne_zero) ENNReal.ofReal_ne_top).mul
        hv.norm
  obtain ⟨K, hK, hKu⟩ := exists_norm_convectiveFormL_apply_self_le hd hr
  refine hg.of_le_mul (c := K * lpNorm (fun t ↦ (toLpL E 2 volume (u t) :
      Lp E 2 (volume : Measure E))) ∞ ν ^ (1 - θ))
    (memLp_convectiveFormL_comp hd hu hu2 hU).aestronglyMeasurable ?_
  filter_upwards [huv, ae_le_lpNorm_exponent_top hu2] with t ht hM
  rw [Submodule.norm_coe] at hM
  refine (hKu (u t) ((Lp.memLp (v t)).ae_eq ht.symm)).trans ?_
  rw [eLpNorm_congr_ae ht, ← Lp.norm_def, Real.norm_of_nonneg (by positivity)]
  have hM' : ‖toLpL E 2 volume (u t)‖ ^ (1 - θ) ≤
      lpNorm (fun t ↦ (toLpL E 2 volume (u t) : Lp E 2 (volume : Measure E))) ∞ ν ^ (1 - θ) :=
    Real.rpow_le_rpow (norm_nonneg _) hM (by linarith)
  calc K * ‖v t‖ * ‖toLpL E 2 volume (u t)‖ ^ (1 - θ) * ‖weakFDerivL E 2 volume (u t)‖ ^ θ
      ≤ K * ‖v t‖ * lpNorm (fun t ↦ (toLpL E 2 volume (u t) : Lp E 2 (volume : Measure E))) ∞ ν ^
        (1 - θ) * ‖weakFDerivL E 2 volume (u t)‖ ^ θ := by gcongr
    _ = _ := by ring

end SolenoidalW1p

end TauCeti
