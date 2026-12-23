/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Instances.ENNReal.Lemmas
import TauCeti.Analysis.Normed.Operator.Norming
import scripts.DocRoles

set_option doc.verso true

/-!
# The relative condition number and Rice's formula

The relative condition number of a map $`F` between seminormed groups at a point $`x` measures the
largest relative change of $`F(x + h)` over relative perturbations $`\|h\| \le \varepsilon \|x\|`:
{forward}`TauCeti.relativeCondition` applied to $`F` and $`x` is the limit superior, as
$`\varepsilon \to 0^+`, of
$`\sup_{\|h\| \le \varepsilon \|x\|} \|F (x + h) - F x\| / (\varepsilon \|F x\|)`, in
$`\mathbb{R}\ge0\infty` (Higham, (3.2)). When $`F(x) = 0` every quotient is the junk value $`0` of a
division by zero, so the condition number is $`0`.

Rice's formula (Higham, Theorem 3.1) computes it for a Fréchet differentiable map: if $`F` has
derivative $`L` at $`x`, over a densely normed field $`\mathbb{k}` such as $`\mathbb{R}` or
$`\mathbb{C}`, the largest relative change converges and the relative condition number is
$`\|L\| \|x\| / \|F x\|`. The remainder of the derivative is $`o(\varepsilon)` on the ball of radius
$`\varepsilon \|x\|`, and the supremum of $`\|L h\|` over that ball is $`\varepsilon \|x\| \|L\|` up
to an arbitrarily small relative error; this needs scalars of norm arbitrarily close to
$`\varepsilon \|x\|`, which a densely normed field provides (over $`\mathbb{Q}_p` the supremum
oscillates).

## Main definitions

* {forward}`TauCeti.relativeCondition` applied to $`F` and $`x`: the relative condition number of
  $`F` at $`x`.

## Main results

* {forward}`TauCeti.relativeCondition_eq_zero_of_norm_eq_zero`: the condition number is $`0` when
  $`\|F x\| = 0`.
* {forward}`TauCeti.relativeCondition_zero_right`: the condition number at $`x = 0` is $`0`, since
  the ball $`\|h\| \le 0` contains only $`h = 0`.
* {forward}`TauCeti.relativeCondition_eq`: *Rice's formula*, $`\|L\| \|x\| / \|F x\|`, with the
  convergence of the largest relative change.

## References

* N. J. Higham, _Functions of Matrices: Theory and Computation_, SIAM, 2008, (3.2), p. 55, and
  (3.7) and Theorem 3.1, p. 56.

The estimates follow the absolute condition number of B. Braams, lean-NASC
({url}`https://github.com/bjbraams/lean-NASC`), file NASC/Conditioning/Perturbation.lean
(its theorem computing the absolute condition number of a differentiable map), adapted with AI
assistance to the relative condition number and its limit superior.
-/

public section

open Filter Topology
open scoped ENNReal

namespace TauCeti

/-- The relative condition number of a map {lean}`F` at {lean}`x`: the limit superior as
$`\varepsilon \to 0^+` of the largest relative change $`\|F (x + h) - F x\| / (\varepsilon \|F x\|)`
over $`\|h\| \le \varepsilon \|x\|`, in $`\mathbb{R}\ge0\infty`. When {lean}`‖F x‖ = 0` every
quotient is the junk value $`0`, and so is the condition number. -/
noncomputable def relativeCondition {E G : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup G] (F : E → G) (x : E) : ℝ≥0∞ :=
  limsup (fun ε : ℝ => ⨆ (h : E) (_ : ‖h‖ ≤ ε * ‖x‖),
    ENNReal.ofReal (‖F (x + h) - F x‖ / (ε * ‖F x‖))) (𝓝[>] 0)

section Basic

variable {E G : Type*} [SeminormedAddCommGroup G]

/-- The relative condition number is the limit superior of the largest relative change. -/
theorem relativeCondition_def [SeminormedAddCommGroup E] (F : E → G) (x : E) :
    relativeCondition F x = limsup (fun ε : ℝ => ⨆ (h : E) (_ : ‖h‖ ≤ ε * ‖x‖),
      ENNReal.ofReal (‖F (x + h) - F x‖ / (ε * ‖F x‖))) (𝓝[>] 0) :=
  (rfl)

/-- When {lean}`‖F x‖ = 0`, every relative change is the junk value $`0` of a division by zero, and
the relative condition number is $`0`. -/
theorem relativeCondition_eq_zero_of_norm_eq_zero [SeminormedAddCommGroup E] {F : E → G} {x : E}
    (hx : ‖F x‖ = 0) : relativeCondition F x = 0 := by
  simp [relativeCondition_def, hx]

/-- At $`x = 0` the relative condition number is $`0`: the ball $`\|h\| \le \varepsilon \|x\|`
contains only $`h = 0`. -/
@[simp]
theorem relativeCondition_zero_right [NormedAddCommGroup E] (F : E → G) :
    relativeCondition F 0 = 0 := by
  simp [relativeCondition_def]

end Basic

variable {𝕜 E G : Type*} [DenselyNormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup G] [NormedSpace 𝕜 G] {F : E → G} {L : E →L[𝕜] G} {x : E}

/-- For {lean}`F` with derivative {lean}`L` at {lean}`x` and every $`\eta > 0`, the largest relative
change at small $`\varepsilon > 0` lies between $`(\|L\| - \eta) \|x\| / \|F x\|` and
$`(\|L\| + \eta) \|x\| / \|F x\|`. -/
private theorem eventually_le_iSup_and_iSup_le (hF : HasFDerivAt F L x) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ENNReal.ofReal ((‖L‖ - η) * ‖x‖ / ‖F x‖) ≤ (⨆ (h : E) (_ : ‖h‖ ≤ ε * ‖x‖),
        ENNReal.ofReal (‖F (x + h) - F x‖ / (ε * ‖F x‖))) ∧
      (⨆ (h : E) (_ : ‖h‖ ≤ ε * ‖x‖), ENNReal.ofReal (‖F (x + h) - F x‖ / (ε * ‖F x‖))) ≤
        ENNReal.ofReal ((‖L‖ + η) * ‖x‖ / ‖F x‖) := by
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (hF.isLittleO.def (half_pos hη))
  have hcont : Continuous fun ε : ℝ => ε * ‖x‖ := by fun_prop
  have hsmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε * ‖x‖ < δ :=
    ((hcont.tendsto' 0 0 (zero_mul _)).mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds hδ)
  filter_upwards [hsmall, self_mem_nhdsWithin] with ε hεδ (hε : 0 < ε)
  -- the remainder `F (x + h) - F x - L h` is at most `η/2 ‖h‖` on the ball
  have hrem (h : E) (hh : ‖h‖ ≤ ε * ‖x‖) : ‖F (x + h) - F x - L h‖ ≤ η / 2 * ‖h‖ := by
    simpa only [add_sub_cancel_left] using
      hball (y := x + h) (by rw [dist_self_add_left]; linarith)
  constructor
  · rcases (norm_nonneg x).eq_or_lt with hx | hx
    · rw [← hx, mul_zero, zero_div, ENNReal.ofReal_zero]
      exact zero_le
    -- a perturbation along which `‖L h‖` is almost `ε ‖x‖ ‖L‖`
    obtain ⟨h, hh, hLh⟩ :=
      L.exists_norm_le_mul_lt_apply_of_lt_opNorm (mul_pos hε hx) (sub_lt_self ‖L‖ (half_pos hη))
    have htri := norm_sub_le (F (x + h) - F x) (F (x + h) - F x - L h)
    rw [sub_sub_cancel] at htri
    have h1 : η / 2 * ‖h‖ ≤ η / 2 * (ε * ‖x‖) := mul_le_mul_of_nonneg_left hh (by positivity)
    have key : ε * ((‖L‖ - η) * ‖x‖) ≤ ‖F (x + h) - F x‖ := by
      linarith [hrem h hh]
    refine le_trans ?_ (le_iSup₂_of_le h hh le_rfl)
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← mul_div_mul_left _ _ hε.ne']
    exact div_le_div_of_nonneg_right key (by positivity)
  · refine iSup₂_le fun h hh => ENNReal.ofReal_le_ofReal ?_
    have htri := norm_add_le (L h) (F (x + h) - F x - L h)
    rw [add_sub_cancel] at htri
    have h1 : (‖L‖ + η / 2) * ‖h‖ ≤ (‖L‖ + η / 2) * (ε * ‖x‖) :=
      mul_le_mul_of_nonneg_left hh (by positivity)
    have key : ‖F (x + h) - F x‖ ≤ ε * ((‖L‖ + η) * ‖x‖) := by
      nlinarith [L.le_opNorm h, hrem h hh, norm_nonneg h]
    rw [← mul_div_mul_left ((‖L‖ + η) * ‖x‖) _ hε.ne']
    exact div_le_div_of_nonneg_right key (by positivity)

/-- *Rice's formula* (Higham, Theorem 3.1). Over a densely normed field {lean}`𝕜`, such as
$`\mathbb{R}` or $`\mathbb{C}`, if {lean}`F` has Fréchet derivative {lean}`L` at {lean}`x`, the
largest relative change
$`\sup_{\|h\| \le \varepsilon \|x\|} \|F (x + h) - F x\| / (\varepsilon \|F x\|)` converges as
$`\varepsilon \to 0^+`, and the relative condition number is $`\|L\| \|x\| / \|F x\|`. When
{lean}`‖F x‖ = 0` both sides are the junk value $`0` of a division by zero. -/
theorem relativeCondition_eq (hF : HasFDerivAt F L x) :
    Tendsto (fun ε : ℝ => ⨆ (h : E) (_ : ‖h‖ ≤ ε * ‖x‖),
        ENNReal.ofReal (‖F (x + h) - F x‖ / (ε * ‖F x‖))) (𝓝[>] 0)
        (𝓝 (ENNReal.ofReal (‖L‖ * ‖x‖ / ‖F x‖))) ∧
      relativeCondition F x = ENNReal.ofReal (‖L‖ * ‖x‖ / ‖F x‖) := by
  -- the bounds of `eventually_le_iSup_and_iSup_le` tend to the limit as `η → 0⁺`
  have hbound (s : ℝ) : Tendsto (fun η : ℝ => ENNReal.ofReal ((‖L‖ + s * η) * ‖x‖ / ‖F x‖))
      (𝓝[>] 0) (𝓝 (ENNReal.ofReal (‖L‖ * ‖x‖ / ‖F x‖))) :=
    ((ENNReal.continuous_ofReal.comp (by fun_prop :
      Continuous fun η : ℝ => (‖L‖ + s * η) * ‖x‖ / ‖F x‖)).tendsto' 0 _ (by simp)).mono_left
        nhdsWithin_le_nhds
  have hlim : Tendsto (fun ε : ℝ => ⨆ (h : E) (_ : ‖h‖ ≤ ε * ‖x‖),
      ENNReal.ofReal (‖F (x + h) - F x‖ / (ε * ‖F x‖))) (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal (‖L‖ * ‖x‖ / ‖F x‖))) := by
    refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
    · obtain ⟨η, haη, hη⟩ := (((hbound (-1)).eventually (lt_mem_nhds ha)).and
        self_mem_nhdsWithin).exists
      filter_upwards [eventually_le_iSup_and_iSup_le hF hη] with ε hε
      exact haη.trans_le (by simpa [sub_eq_add_neg] using hε.1)
    · obtain ⟨η, hbη, hη⟩ := (((hbound 1).eventually (gt_mem_nhds hb)).and
        self_mem_nhdsWithin).exists
      filter_upwards [eventually_le_iSup_and_iSup_le hF hη] with ε hε
      exact (by simpa using hε.2 : _ ≤ _).trans_lt hbη
  exact ⟨hlim, hlim.limsup_eq⟩

end TauCeti
