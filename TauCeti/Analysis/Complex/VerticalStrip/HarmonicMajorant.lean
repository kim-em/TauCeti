/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.CircleAverage
public import TauCeti.Analysis.Complex.VerticalStrip.Disk
import TauCeti.Analysis.Complex.Poisson.Integral
import TauCeti.Analysis.Complex.VerticalStrip.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Holomorphic multipliers on the strip with prescribed boundary modulus

Let $`0 < \theta < 1` and let $`\varphi` be continuous on the unit circle. Transport $`\varphi` to
the two boundary lines of the strip $`0 \le re z \le 1` by the map
{forward_lean}`TauCeti.Complex.HadamardThreeLines.stripToDisk θ`, which sends $`\theta` to the
centre of the disc. For every $`\eta > 0` this file constructs a bounded function $`m`, holomorphic
on the open strip and continuous on its closure, with

$`\|m(z)\| \le \exp(\eta - \varphi(\operatorname{stripToDisk}(\theta, z)))` on both boundary lines
and $`\|m(\theta)\| = \exp(-⨍ \varphi)`,

where $`⨍ \varphi` is the average of $`\varphi` over the unit circle. Multiplying a holomorphic
function on the strip by $`m` turns pointwise bounds
$`\exp \circ \varphi \circ \operatorname{stripToDisk}(\theta)` on its boundary values into the
uniform bound $`\exp \eta`, at the price of the factor $`\exp(⨍ \varphi)` at $`\theta`.

The multiplier is $`\exp(-H(r \cdot \operatorname{stripToDisk}(\theta, z)))`, where $`H` is the
Herglotz–Riesz integral of $`\varphi` over the unit circle, holomorphic off the circle (Mathlib's
{name}`differentiableOn_circleAverage_herglotzRieszKernel_smul`), whose real part is the Poisson
integral of $`\varphi`
({name}`TauCeti.planarPoissonIntegral_eq_re_circleAverage_herglotzRieszKernel_smul`). The dilation
$`r < 1` keeps $`H` away from the circle, where the harmonic conjugate of continuous data need not
extend continuously; uniform radial boundary recovery of the Poisson integral
({name}`TauCeti.exists_dist_planarPoissonIntegral_add_smul_sub_lt`) chooses $`r` so that the
dilation costs at most $`\eta` on the boundary.

## References

* J. Bergh and J. Löfström, _Interpolation Spaces. An Introduction_, Grundlehren 223,
  Springer, 1976, Lemma 4.3.2.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, _Analysis in Banach Spaces I_, Springer,
  2016, Lemma C.2.10.
-/

public section

open Complex Complex.HadamardThreeLines Metric Set
open scoped Real

namespace TauCeti.Complex.HadamardThreeLines

variable {θ : ℝ}

/-- *Multipliers with prescribed boundary modulus.* Let $`0 < \theta < 1`, let {lean}`φ` be
continuous on the unit circle and $`\eta > 0`. There is a function $`m`, holomorphic on the open
strip $`0 < \operatorname{re}(z) < 1`, continuous and bounded on its closure, with
$`\|m(z)\| \le \exp(\eta - \varphi(\operatorname{stripToDisk}(\theta, z)))` on the two boundary
lines and $`\|m(\theta)\| = \exp(-⨍ \varphi)`, where $`⨍ \varphi` is the average of {lean}`φ` over
the unit circle. -/
theorem exists_diffContOnCl_norm_le_exp_sub_stripToDisk (hθ : θ ∈ Ioo 0 1) {φ : ℂ → ℝ}
    (hφ : ContinuousOn φ (sphere 0 1)) {η : ℝ} (hη : 0 < η) :
    ∃ m : ℂ → ℂ, DiffContOnCl ℂ m (verticalStrip 0 1) ∧
      (∃ K, ∀ z ∈ verticalClosedStrip 0 1, ‖m z‖ ≤ K) ∧
      (∀ t : ℝ, ‖m (t * I)‖ ≤ Real.exp (η - φ (stripToDisk θ (t * I)))) ∧
      (∀ t : ℝ, ‖m (1 + t * I)‖ ≤ Real.exp (η - φ (stripToDisk θ (1 + t * I)))) ∧
      ‖m θ‖ = Real.exp (-Real.circleAverage φ 0 1) := by
  -- `H` is the Herglotz–Riesz integral of `φ`; its real part is the Poisson integral `P` of `φ`.
  have hφ' : ContinuousOn φ (sphere 0 |1|) := by rwa [abs_one]
  have hφc : CircleIntegrable (fun ζ ↦ (φ ζ : ℂ)) 0 1 :=
    (continuous_ofReal.comp_continuousOn hφ').circleIntegrable'
  set H : ℂ → ℂ := fun w ↦ Real.circleAverage (fun ζ ↦ herglotzRieszKernel 0 w ζ • (φ ζ : ℂ)) 0 1
  obtain ⟨r, ⟨hr0, hr1⟩, hr⟩ :=
    TauCeti.exists_dist_planarPoissonIntegral_add_smul_sub_lt one_ne_zero hφ' hη
  obtain ⟨C, hC⟩ := (isCompact_sphere (0 : ℂ) 1).exists_bound_of_continuousOn hφ
  -- The dilated point `r • stripToDisk θ z` stays in the open disc.
  have hball (z : ℂ) (hz : z ∈ verticalClosedStrip 0 1) :
      r • stripToDisk θ z ∈ ball (0 : ℂ) |1| := by
    rw [abs_one, mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hr0.le]
    exact (mul_le_of_le_one_right hr0.le
      (norm_stripToDisk_le_one (Ioo_subset_Icc_self hθ) hz)).trans_lt hr1
  have hnot (z : ℂ) (hz : z ∈ verticalClosedStrip 0 1) :
      r • stripToDisk θ z ∉ sphere (0 : ℂ) |1| :=
    Set.disjoint_right.mp sphere_disjoint_ball (hball z hz)
  have hnorm (z : ℂ) (hz : z ∈ verticalClosedStrip 0 1) :
      ‖exp (-H (r • stripToDisk θ z))‖ =
        Real.exp (-TauCeti.planarPoissonIntegral φ 0 1 (r • stripToDisk θ z)) := by
    rw [norm_exp, neg_re]
    exact congrArg (fun x ↦ Real.exp (-x))
      (TauCeti.planarPoissonIntegral_eq_re_circleAverage_herglotzRieszKernel_smul
        hφ'.circleIntegrable' (hnot z hz)).symm
  -- On the boundary lines, `P (r • ·)` is `η`-close to `φ`.
  have hline (z : ℂ) (hz : z ∈ verticalClosedStrip 0 1) (hz1 : ‖stripToDisk θ z‖ = 1) :
      ‖exp (-H (r • stripToDisk θ z))‖ ≤ Real.exp (η - φ (stripToDisk θ z)) := by
    rw [hnorm z hz, Real.exp_le_exp]
    have := hr _ (by simpa using hz1)
    rw [zero_add, sub_zero] at this
    rw [Real.dist_eq, abs_lt] at this
    linarith
  refine ⟨fun z ↦ exp (-H (r • stripToDisk θ z)), ?_, ⟨Real.exp C, fun z hz ↦ ?_⟩,
    fun t ↦ hline _ (by simp) (norm_stripToDisk_mul_I hθ t),
    fun t ↦ hline _ (by simp) (norm_stripToDisk_one_add_mul_I hθ t), ?_⟩
  · refine DifferentiableOn.diffContOnCl fun z hz ↦ ?_
    rw [closure_verticalStrip zero_lt_one] at hz
    have hH := (hφc.hasDerivAt_circleAverage_herglotzRieszKernel_smul (hnot z hz)).differentiableAt
    exact (hH.comp z ((differentiableAt_stripToDisk hθ hz).const_smul r)).neg.cexp
      |>.differentiableWithinAt
  · -- The Poisson integral of `φ` is at least the lower bound `-C` of `φ`.
    rw [hnorm z hz, Real.exp_le_exp, neg_le,
      ← TauCeti.planarPoissonIntegral_const (hball z hz) (-C)]
    refine TauCeti.planarPoissonIntegral_mono continuousOn_const.circleIntegrable'
      hφ'.circleIntegrable' (hball z hz) fun ζ hζ ↦ ?_
    exact (abs_le.1 (Real.norm_eq_abs _ ▸ hC ζ (by simpa using hζ))).1
  · beta_reduce
    rw [stripToDisk_self, smul_zero, norm_exp, neg_re,
      ← TauCeti.planarPoissonIntegral_self φ 0 one_ne_zero]
    exact congrArg (fun x ↦ Real.exp (-x))
      (TauCeti.planarPoissonIntegral_eq_re_circleAverage_herglotzRieszKernel_smul
        hφ'.circleIntegrable' (by simp)).symm

end TauCeti.Complex.HadamardThreeLines
