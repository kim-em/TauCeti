/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Order.LiminfLimsup
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.Data.EReal.Inv
import scripts.DocRoles

set_option doc.verso true

/-!
# Scaled logarithms of extended nonnegative reals

At a nonnegative multiplier $`e`, the scaled logarithm $`x \mapsto e \cdot \log x` from
$`\mathbb{R}\ge0\infty` to {name}`EReal` is monotone. Exponential rates $`e \cdot \log(\mu(A))`, as
in large deviations, are therefore monotone in the set $`A`. Along a filter, with multipliers
$`\varepsilon i`, the upper and lower limits of the scaled logarithms
$`\varepsilon(i) \cdot \log(u(i))` are the logarithms of the upper and lower limits of the powers
$`u i^{\varepsilon} i`; this turns estimates of exponential rates into estimates in
$`\mathbb{R}\ge0\infty`. Since $`0 \cdot \log x = 0`, a negative limsup of
$`\varepsilon(i) \cdot \log(u(i))` forces the multipliers $`\varepsilon i` to be eventually
positive; if moreover $`\varepsilon i \to 0`, it forces $`u i \to 0` at an exponential rate.

The file starts with the extended logarithm of an extended norm $`\|x\|_e`: off zero it is the real
logarithm {name}`Real.log` of $`\|x\|`, which turns logarithms of distances in {name}`EReal` into
real ones.

## Main results

* {forward}`TauCeti.ENNReal.log_enorm_of_ne_zero`: off zero, the extended logarithm of the extended
  norm is the real logarithm of the norm.
* {forward}`TauCeti.ENNReal.coe_mul_log_monotone`: the scaled logarithm is monotone.
* {forward}`TauCeti.ENNReal.coe_mul_log_ofReal_exp_div_mul`: the scaled logarithm turns a factor
  $`\exp (r / e)` into the summand $`r`.
* {forward}`TauCeti.ENNReal.limsup_coe_mul_log`, {forward}`TauCeti.ENNReal.liminf_coe_mul_log`: the
  upper and lower limits of scaled logarithms as logarithms of upper and lower limits of powers.
* {forward}`TauCeti.ENNReal.limsup_coe_mul_log_mono`,
  {forward}`TauCeti.ENNReal.liminf_coe_mul_log_mono`: the upper and lower limits of scaled
  logarithms are monotone in the sequence.
* {forward}`TauCeti.ENNReal.le_liminf_coe_mul_log_of_ofReal_exp_div_le`: eventual exponential lower
  bounds $`\exp(r(i) / \varepsilon(i)) \le u(i)` with $`r i \to t` give the lower rate at least
  $`t`.
* {forward}`TauCeti.ENNReal.limsup_coe_mul_log_le_of_le_ofReal_exp_div`: eventual exponential upper
  bounds $`u(i) \le \exp(r(i) / \varepsilon(i))` with $`r i \to t` give the upper rate at most $`t`.
* {forward}`TauCeti.ENNReal.eventually_pos_of_limsup_coe_mul_log_lt_zero`: a negative limsup of
  scaled logarithms forces eventually positive multipliers.
* {forward}`TauCeti.ENNReal.eventually_pos_of_bot_lt_liminf_coe_mul_log`: at eventually positive
  multipliers, a liminf of scaled logarithms above {lean}`(⊥ : EReal)` forces the sequence to be
  eventually positive.
* {forward}`TauCeti.ENNReal.eventually_le_ofReal_exp_div_of_limsup_lt`: a limsup of scaled
  logarithms below $`c` gives the eventual bounds $`u(i) \le \exp(c / \varepsilon(i))`.
* {forward}`TauCeti.ENNReal.tendsto_zero_of_limsup_coe_mul_log_lt_zero`: at multipliers tending to
  $`0`, a negative limsup of scaled logarithms forces the sequence to tend to $`0`.
-/

public section

open Filter
open scoped ENNReal NNReal Topology

namespace TauCeti.ENNReal

/-- Off zero, the extended logarithm of the extended norm is the real logarithm of the norm. -/
theorem log_enorm_of_ne_zero {E : Type*} [NormedAddGroup E] {x : E} (hx : x ≠ 0) :
    ENNReal.log ‖x‖ₑ = (Real.log ‖x‖ : EReal) := by
  rw [← ofReal_norm, ENNReal.log_ofReal_of_pos (norm_pos_iff.2 hx)]

/-- At a nonnegative multiplier {lean}`e`, the scaled logarithm $`x \mapsto e \cdot \log x` is
monotone. -/
theorem coe_mul_log_monotone (e : ℝ≥0) :
    Monotone fun x : ℝ≥0∞ => ((e : ℝ) : EReal) * ENNReal.log x :=
  fun _ _ h => mul_le_mul_of_nonneg_left (ENNReal.log_monotone h) (by exact_mod_cast e.coe_nonneg)

/-- At a positive multiplier {lean}`e`, the scaled logarithm turns a factor $`\exp (r / e)` into the
summand {lean}`r`: $`e \cdot \log (\exp (r / e) \cdot x) = r + e \cdot \log x`. -/
theorem coe_mul_log_ofReal_exp_div_mul {e : ℝ≥0} (he : 0 < e) (r : ℝ) (x : ℝ≥0∞) :
    ((e : ℝ) : EReal) * ENNReal.log (ENNReal.ofReal (Real.exp (r / e)) * x) =
      (r : EReal) + ((e : ℝ) : EReal) * ENNReal.log x := by
  rw [ENNReal.log_mul_add, ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp,
    EReal.left_distrib_of_nonneg_of_ne_top (by exact_mod_cast e.coe_nonneg) (EReal.coe_ne_top _),
    ← EReal.coe_mul, mul_div_cancel₀ r (NNReal.coe_ne_zero.2 he.ne')]

variable {ι : Type*} {l : Filter ι} {ε : ι → ℝ≥0}

/-- The upper limit of $`\varepsilon(i) \cdot \log(u(i))` is the logarithm of the upper limit of
$`u i^{\varepsilon} i`. -/
theorem limsup_coe_mul_log (u : ι → ℝ≥0∞) :
    limsup (fun i => ((ε i : ℝ) : EReal) * ENNReal.log (u i)) l =
      ENNReal.log (limsup (fun i => u i ^ (ε i : ℝ)) l) := by
  simp_rw [← ENNReal.log_rpow]
  exact ENNReal.logOrderIso.limsup_apply.symm

/-- The lower limit of $`\varepsilon(i) \cdot \log(u(i))` is the logarithm of the lower limit of
$`u i^{\varepsilon} i`. -/
theorem liminf_coe_mul_log (u : ι → ℝ≥0∞) :
    liminf (fun i => ((ε i : ℝ) : EReal) * ENNReal.log (u i)) l =
      ENNReal.log (liminf (fun i => u i ^ (ε i : ℝ)) l) := by
  simp_rw [← ENNReal.log_rpow]
  exact ENNReal.logOrderIso.liminf_apply.symm

/-- The upper limit of $`\varepsilon(i) \cdot \log(u(i))` is monotone in {lean}`u`: an eventual
inequality $`u \le v` along {lean}`l` suffices. -/
theorem limsup_coe_mul_log_mono {u v : ι → ℝ≥0∞} (h : ∀ᶠ i in l, u i ≤ v i) :
    limsup (fun i => ((ε i : ℝ) : EReal) * ENNReal.log (u i)) l ≤
      limsup (fun i => ((ε i : ℝ) : EReal) * ENNReal.log (v i)) l :=
  limsup_le_limsup (h.mono fun i hi => coe_mul_log_monotone (ε i) hi)

/-- The lower limit of $`\varepsilon(i) \cdot \log(u(i))` is monotone in {lean}`u`: an eventual
inequality $`u \le v` along {lean}`l` suffices. -/
theorem liminf_coe_mul_log_mono {u v : ι → ℝ≥0∞} (h : ∀ᶠ i in l, u i ≤ v i) :
    liminf (fun i => ((ε i : ℝ) : EReal) * ENNReal.log (u i)) l ≤
      liminf (fun i => ((ε i : ℝ) : EReal) * ENNReal.log (v i)) l :=
  liminf_le_liminf (h.mono fun i hi => coe_mul_log_monotone (ε i) hi)

/-- *Exponential lower bounds give lower rates.* If eventually $`\varepsilon i > 0` and
$`\exp(r(i) / \varepsilon(i)) \le u(i)` along {lean}`l`, with $`r i \to t`, then the lower limit of
the scaled logarithms $`\varepsilon(i) \cdot \log(u(i))` is at least {lean}`t`. -/
theorem le_liminf_coe_mul_log_of_ofReal_exp_div_le {u : ι → ℝ≥0∞} {r : ι → ℝ} {t : ℝ}
    (hε : ∀ᶠ i in l, 0 < ε i) (hu : ∀ᶠ i in l, ENNReal.ofReal (Real.exp (r i / ε i)) ≤ u i)
    (hr : Tendsto r l (𝓝 t)) :
    (t : EReal) ≤ liminf (fun i => ((ε i : ℝ) : EReal) * ENNReal.log (u i)) l := by
  rcases l.eq_or_neBot with rfl | _
  · simp
  calc (t : EReal) = liminf (fun i => (r i : EReal)) l :=
        ((continuous_coe_real_ereal.tendsto _).comp hr).liminf_eq.symm
    _ = liminf (fun i => ((ε i : ℝ) : EReal) *
          ENNReal.log (ENNReal.ofReal (Real.exp (r i / ε i)))) l :=
        liminf_congr (hε.mono fun i hi => by
          simpa using (coe_mul_log_ofReal_exp_div_mul hi (r i) 1).symm)
    _ ≤ _ := liminf_coe_mul_log_mono hu

/-- *Exponential upper bounds give upper rates.* If eventually $`\varepsilon i > 0` and
$`u(i) \le \exp(r(i) / \varepsilon(i))` along {lean}`l`, with $`r i \to t`, then the upper limit of
the scaled logarithms $`\varepsilon(i) \cdot \log(u(i))` is at most {lean}`t`. -/
theorem limsup_coe_mul_log_le_of_le_ofReal_exp_div {u : ι → ℝ≥0∞} {r : ι → ℝ} {t : ℝ}
    (hε : ∀ᶠ i in l, 0 < ε i) (hu : ∀ᶠ i in l, u i ≤ ENNReal.ofReal (Real.exp (r i / ε i)))
    (hr : Tendsto r l (𝓝 t)) :
    limsup (fun i => ((ε i : ℝ) : EReal) * ENNReal.log (u i)) l ≤ t := by
  rcases l.eq_or_neBot with rfl | _
  · simp
  calc limsup (fun i => ((ε i : ℝ) : EReal) * ENNReal.log (u i)) l
      ≤ limsup (fun i => ((ε i : ℝ) : EReal) *
          ENNReal.log (ENNReal.ofReal (Real.exp (r i / ε i)))) l :=
        limsup_coe_mul_log_mono hu
    _ = limsup (fun i => (r i : EReal)) l :=
        limsup_congr (hε.mono fun i hi => by
          simpa using coe_mul_log_ofReal_exp_div_mul hi (r i) 1)
    _ = t := ((continuous_coe_real_ereal.tendsto _).comp hr).limsup_eq

/-- If the scaled logarithms $`\varepsilon(i) \cdot \log(u(i))` have negative limsup, the
multipliers $`\varepsilon i` are eventually positive: at $`\varepsilon i = 0` the scaled logarithm
is $`0 \cdot \log(u(i)) = 0`. -/
theorem eventually_pos_of_limsup_coe_mul_log_lt_zero {u : ι → ℝ≥0∞}
    (h : limsup (fun i => ((ε i : ℝ) : EReal) * ENNReal.log (u i)) l < 0) :
    ∀ᶠ i in l, 0 < ε i := by
  filter_upwards [eventually_lt_of_limsup_lt h] with i hi
  refine pos_iff_ne_zero.2 fun h0 => ?_
  simp [h0] at hi

/-- If the scaled logarithms $`\varepsilon(i) \cdot \log(u(i))` have liminf above
{lean}`(⊥ : EReal)` and the multipliers are eventually positive, then $`u(i)` is eventually
positive: at a positive multiplier the scaled logarithm of $`0` is
$`\varepsilon(i) \cdot \bot = \bot`. -/
theorem eventually_pos_of_bot_lt_liminf_coe_mul_log {u : ι → ℝ≥0∞}
    (h : ⊥ < liminf (fun i => ((ε i : ℝ) : EReal) * ENNReal.log (u i)) l)
    (hε : ∀ᶠ i in l, 0 < ε i) :
    ∀ᶠ i in l, 0 < u i := by
  filter_upwards [eventually_lt_of_lt_liminf h, hε] with i hi hεi
  refine pos_iff_ne_zero.2 fun h0 => ?_
  rw [h0, ENNReal.log_zero, EReal.mul_bot_of_pos (by exact_mod_cast hεi)] at hi
  exact lt_irrefl _ hi

/-- If the scaled logarithms $`\varepsilon(i) \cdot \log(u(i))` have limsup below a real number
{lean}`c` and the multipliers are eventually positive, then eventually
$`u(i) \le \exp(c / \varepsilon(i))`. -/
theorem eventually_le_ofReal_exp_div_of_limsup_lt {u : ι → ℝ≥0∞} {c : ℝ}
    (h : limsup (fun i => ((ε i : ℝ) : EReal) * ENNReal.log (u i)) l < c)
    (hε : ∀ᶠ i in l, 0 < ε i) :
    ∀ᶠ i in l, u i ≤ ENNReal.ofReal (Real.exp (c / ε i)) := by
  filter_upwards [eventually_lt_of_limsup_lt h, hε] with i hi hεi
  have hεi' : (0 : EReal) < ((ε i : ℝ) : EReal) := by exact_mod_cast hεi
  -- Divide the exponent by the multiplier.
  have hlog : ENNReal.log (u i) ≤ ENNReal.log (ENNReal.ofReal (Real.exp (c / ε i))) := by
    rw [← EReal.exp_coe, EReal.log_exp, EReal.coe_div,
      EReal.le_div_iff_mul_le hεi' (EReal.coe_ne_top _), mul_comm]
    exact hi.le
  exact ENNReal.log_le_log_iff.1 hlog

/-- At multipliers $`\varepsilon i` tending to $`0`, a negative limsup of the scaled logarithms
$`\varepsilon(i) \cdot \log(u(i))` forces $`u i \to 0`: below a negative rate $`c`, eventually
$`u(i) \le \exp(c / \varepsilon(i))`, and these bounds tend to $`0`. -/
theorem tendsto_zero_of_limsup_coe_mul_log_lt_zero (hε : Tendsto ε l (𝓝 0)) {u : ι → ℝ≥0∞}
    (h : limsup (fun i => ((ε i : ℝ) : EReal) * ENNReal.log (u i)) l < 0) :
    Tendsto u l (𝓝 0) := by
  obtain ⟨c, hc, hc0⟩ := EReal.exists_between_coe_real h
  have hpos := eventually_pos_of_limsup_coe_mul_log_lt_zero h
  have hε' : Tendsto (fun i => (ε i : ℝ)) l (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨NNReal.tendsto_coe.2 hε,
      hpos.mono fun i hi => Set.mem_Ioi.2 (NNReal.coe_pos.2 hi)⟩
  -- The bounds `exp (c / ε i)` tend to `0`.
  have hexp : Tendsto (fun i => ENNReal.ofReal (Real.exp (c / ε i))) l (𝓝 0) := by
    have hdiv : Tendsto (fun i => c / (ε i : ℝ)) l atBot := by
      simpa only [div_eq_mul_inv, Function.comp_def] using
        (tendsto_inv_nhdsGT_zero.comp hε').const_mul_atTop_of_neg (EReal.coe_neg'.1 hc0)
    simpa using ENNReal.tendsto_ofReal (Real.tendsto_exp_atBot.comp hdiv)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp
    (.of_forall fun _ => bot_le) (eventually_le_ofReal_exp_div_of_limsup_lt hc hpos)

end TauCeti.ENNReal
