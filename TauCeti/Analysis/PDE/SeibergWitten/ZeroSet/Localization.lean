/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TauCeti.Analysis.PDE.SeibergWitten.CutoffCurrent
import scripts.DocRoles

set_option doc.verso true

/-!
# Localization of small spinor components near their zeros

In the large-parameter analysis of the Seiberg–Witten equations on a symplectic four-manifold, a
solution at parameter $`r` has normalized spinor $`\chi = \alpha u_0 + \beta`, and its _vacuum
defect_ is $`w_+ = \max(1 - |\alpha|^2, 0)`. Write $`h = (2 r)^{-1/2}` for the length scale of the
solution and $`Z` for the zero set of $`\alpha`. Away from $`Z` the curvature component
$`\pi_\omega(F_A - F_{A_0} - \rho) = (r / 4)(|\alpha|^2 - |\beta|^2 - 1)`, the comparison of $`A`
with the canonical connection of $`\alpha` and the estimate on $`\beta` give the *off-zero bound*

$`w_+(x) \le (C / r) w_+(x) + C / r + C \exp(-c d / h)`, for $`d \ge c_0 h`,

where $`d` is the distance from $`x` to $`Z`. This file draws the consequence of the off-zero bound:
after absorbing the term $`(C / r) w_+`, a point where $`|\alpha|` is bounded away from one lies
within a fixed multiple of $`h` of a zero of $`\alpha`. Precisely, for every threshold $`\sigma < 1`
there are constants $`K` and $`r_0`, depending only on $`C`, $`c`, $`c_0` and $`\sigma`, such that
for $`r \ge r_0` every point with $`|\alpha|^2 \le \sigma` lies within distance $`K h` of $`Z`
({forward}`TauCeti.SeibergWitten.exists_forall_exists_dist_le_of_le`). The constants do not depend
on the space, on the solution or on $`h`, which is what makes the statement uniform over a compact
family of geometric data and forcing terms once the off-zero bound holds with uniform constants.

The off-zero bound is used here in the following form: for every radius $`R \ge c_0 h` such that the
open ball of radius $`R` about $`x` misses $`Z`, the defect at $`x` is at most
$`(C / r) w_+ + C / r + C \exp(-c R / h)`. For $`C \ge 0`, $`c \ge 0` and nonempty $`Z` this follows
from the bound with $`d = \operatorname{dist}(x, Z)`, because the exponential is antitone in
$`R \le d`. When $`Z` is empty every radius is allowed, and the conclusion says that no point has
$`|\alpha|^2 \le \sigma` once $`r \ge r_0`. Points closer to $`Z` than $`c_0 h` satisfy the
conclusion because $`K \ge c_0`.

Two thresholds are used in the analysis.

* With $`\sigma = 1 / 2`, the support of the cutoff current
  $`\Theta = i F_a + d(\chi(|\alpha|^2) \tau)`, which lies in $`\{|\alpha|^2 \le 1 / 2\}`
  ({name}`TauCeti.SeibergWitten.tsupport_cutoffCurrent_subset`), lies within distance $`K h` of $`Z`
  ({forward}`TauCeti.SeibergWitten.exists_forall_exists_dist_le_of_mem_tsupport_cutoffCurrent`).
* Point constraints only control $`|\alpha|` up to a tolerance $`\varepsilon(r)` tending to zero.
  With $`\sigma = 1 / 4` the radius $`K` does not depend on the tolerance: once
  $`\varepsilon(r) \le 1 / 2`, every point with $`|\alpha| \le \varepsilon(r)` lies within distance
  $`K h` of $`Z`
  ({forward}`TauCeti.SeibergWitten.exists_forall_exists_dist_le_of_le_sq_of_tendsto`).

The core inequality is {forward}`TauCeti.SeibergWitten.exists_dist_le_of_forall_max_le`, which
states the explicit conditions on $`K` and $`r` used in the absorption.

## References

* C. H. Taubes, _SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves_,
  J. Amer. Math. Soc. 9 (1996), 845–918.
* C. H. Taubes, *Seiberg–Witten invariants and pseudo-holomorphic subvarieties for self-dual,
  harmonic 2-forms*, Geom. Topol. 3 (1999), 167–210.
-/

public section

open Filter Real Set

namespace TauCeti.SeibergWitten

universe u v

variable {X : Type u} [PseudoMetricSpace X]

/-- *Absorption in the off-zero bound.* Let $`\eta > 0` and suppose $`w \ge \eta` at the point
{lean}`x`. Suppose that for every radius $`R \ge c_0 h` such that the open ball of radius $`R` about
{lean}`x` misses {lean}`Z`, the off-zero bound $`w_+ \le (C / r) w_+ + C / r + C \exp(-c R / h)`
holds, with $`w_+ = \max w 0`. If $`K \ge c_0`, {lean}`C * exp (-c * K) ≤ η / 4`, $`2 C \le r` and
$`8 C \le \eta r`, then {lean}`x` lies within distance $`K h` of a point of {lean}`Z`. -/
theorem exists_dist_le_of_forall_max_le {Z : Set X} {x : X} {w η C c c₀ r h K : ℝ}
    (hη : 0 < η) (hw : η ≤ w) (hr : 0 < r) (hr₁ : 2 * C ≤ r) (hr₂ : 8 * C ≤ η * r)
    (hh : 0 < h) (hK₀ : c₀ ≤ K) (hK : C * exp (-(c * K)) ≤ η / 4)
    (hbound : ∀ R, c₀ * h ≤ R → (∀ z ∈ Z, R ≤ dist x z) →
      max w 0 ≤ C / r * max w 0 + C / r + C * exp (-(c * R / h))) :
    ∃ z ∈ Z, dist x z ≤ K * h := by
  by_contra! hfar
  have hR := hbound (K * h) (mul_le_mul_of_nonneg_right hK₀ hh.le) fun z hz ↦ (hfar z hz).le
  rw [max_eq_left (hη.le.trans hw), mul_div_assoc, mul_div_cancel_right₀ _ hh.ne'] at hR
  -- Multiplying by `r`, the off-zero bound reads `r w ≤ C w + C + r C exp (-c K)`.
  have hRr : r * w ≤ C * w + C + r * (C * exp (-(c * K))) := by
    have := mul_le_mul_of_nonneg_left hR hr.le
    rwa [mul_add, mul_add, ← mul_assoc, mul_div_cancel₀ _ hr.ne'] at this
  -- `2 C ≤ r` absorbs `C w` into `r w / 2`, and then `8 C ≤ η r` contradicts `w ≥ η`.
  nlinarith [mul_le_mul_of_nonneg_left hK hr.le, mul_le_mul_of_nonneg_right hr₁ (hη.le.trans hw),
    mul_le_mul_of_nonneg_left hw hr.le, mul_pos hη hr]

/-- *Quantitative zero localization.* Let $`\sigma < 1` and $`c > 0`. There are constants $`K` and
$`r_0 > 0`, depending only on {lean}`C`, {lean}`c`, {lean}`c₀` and {lean}`σ`, with the following
property. Let $`s = |\alpha|^2` be the squared norm of the component $`\alpha` on a pseudometric
space $`X`, $`Z \subseteq X` (the zero set of $`\alpha`), $`r \ge r_0` and $`h > 0`. If at a point
$`x` the off-zero bound $`w_+ \le (C / r) w_+ + C / r + C \exp(-c R / h)`, $`w_+ = \max (1 - s) 0`,
holds for every radius $`R \ge c_0 h` of an open ball about $`x` missing $`Z`, and
$`s x \le \sigma`, then $`x` lies within distance $`K h` of a point of $`Z`. -/
theorem exists_forall_exists_dist_le_of_le (C c c₀ : ℝ) (hc : 0 < c) {σ : ℝ} (hσ : σ < 1) :
    ∃ K r₀ : ℝ, 0 < r₀ ∧ ∀ {X : Type u} [PseudoMetricSpace X] (s : X → ℝ) (Z : Set X)
      (r h : ℝ), r₀ ≤ r → 0 < h → ∀ x : X,
      (∀ R, c₀ * h ≤ R → (∀ z ∈ Z, R ≤ dist x z) →
        max (1 - s x) 0 ≤ C / r * max (1 - s x) 0 + C / r + C * exp (-(c * R / h))) →
      s x ≤ σ → ∃ z ∈ Z, dist x z ≤ K * h := by
  set η := 1 - σ
  have hη : 0 < η := by linarith
  refine ⟨max c₀ (log (4 * C / η) / c), max 1 (max (2 * C) (8 * C / η)), by positivity, ?_⟩
  intro X _ s Z r h hr hh x hbound hs
  have hr₀ : 0 < r := lt_of_lt_of_le (by positivity) hr
  refine exists_dist_le_of_forall_max_le hη (by linarith) hr₀
    ((le_max_left _ _).trans ((le_max_right _ _).trans hr)) ?_ hh (le_max_left _ _) ?_ hbound
  · have := (le_max_right (2 * C) _).trans ((le_max_right _ _).trans hr)
    linarith [(div_le_iff₀ hη).1 this, mul_comm η r]
  · -- The radius `K ≥ log (4 C / η) / c` makes the exponential tail at most `η / 4`.
    rcases le_or_gt C 0 with hC | hC
    · exact (mul_nonpos_of_nonpos_of_nonneg hC (exp_pos _).le).trans (by positivity)
    have hK : log (4 * C / η) ≤ c * max c₀ (log (4 * C / η) / c) := by
      rw [← div_le_iff₀' hc]
      exact le_max_right _ _
    calc C * exp (-(c * max c₀ (log (4 * C / η) / c)))
        ≤ C * exp (-log (4 * C / η)) := by gcongr
      _ = η / 4 := by
        rw [exp_neg, exp_log (by positivity)]
        field_simp

/-- *Localization of the cutoff current.* There are constants $`K` and $`r_0 > 0`, depending only on
{lean}`C`, {lean}`c` and {lean}`c₀`, with the following property. Let
$`\Theta = i F_a + d(\chi(|\alpha|^2) \tau)` be the cutoff current of a pair $`(a, \alpha)` in a
coordinate chart $`E`, built with a cutoff $`\chi` equal to one above $`1 / 2`. For $`r \ge r_0` and
$`h > 0`, at every point of the support of $`\Theta` where the off-zero bound holds, with
$`w_+ = \max(1 - |\alpha|^2, 0)` and the set $`Z` in place of the zero set of $`\alpha`, the point
lies within distance $`K h` of $`Z`. -/
theorem exists_forall_exists_dist_le_of_mem_tsupport_cutoffCurrent (C c c₀ : ℝ) (hc : 0 < c) :
    ∃ K r₀ : ℝ, 0 < r₀ ∧ ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {χ : ℝ → ℝ} {b : E → E [⋀^Fin 1]→L[ℝ] ℝ} {α : E → ℂ} (Z : Set E) (r h : ℝ),
      ContDiff ℝ 2 α → EqOn χ 1 (Ioi (1 / 2)) → r₀ ≤ r → 0 < h →
      ∀ x ∈ tsupport (cutoffCurrent χ b α),
      (∀ R, c₀ * h ≤ R → (∀ z ∈ Z, R ≤ dist x z) →
        max (1 - Complex.normSq (α x)) 0 ≤
          C / r * max (1 - Complex.normSq (α x)) 0 + C / r + C * exp (-(c * R / h))) →
      ∃ z ∈ Z, dist x z ≤ K * h := by
  obtain ⟨K, r₀, hr₀, hK⟩ := exists_forall_exists_dist_le_of_le C c c₀ hc (σ := 1 / 2)
    (by norm_num)
  refine ⟨K, r₀, hr₀, ?_⟩
  intro E _ _ χ b α Z r h hα hχ hr hh x hx hbound
  exact hK (fun y ↦ Complex.normSq (α y)) Z r h hr hh x hbound
    (tsupport_cutoffCurrent_subset (by norm_num) hα hχ hx)

/-- *Zero localization at a vanishing tolerance.* There is a constant $`K`, depending only on
{lean}`C`, {lean}`c` and {lean}`c₀`, with the following property. For every tolerance
$`\varepsilon(r)` tending to zero as $`r \to \infty` there is $`r_0 > 0` such that, for $`r \ge r_0`
and $`h > 0`, every point $`x` at which the off-zero bound holds and
$`|\alpha(x)| \le \varepsilon(r)`, that is $`s x \le \varepsilon(r)^2` for $`s = |\alpha|^2`, lies
within distance $`K h` of $`Z`. The radius $`K` is the one of the threshold $`|\alpha| \le 1 / 2`.
-/
theorem exists_forall_exists_dist_le_of_le_sq_of_tendsto (C c c₀ : ℝ) (hc : 0 < c) :
    ∃ K : ℝ, ∀ ε : ℝ → ℝ, Tendsto ε atTop (nhds 0) → ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ {X : Type u} [PseudoMetricSpace X] (s : X → ℝ) (Z : Set X) (r h : ℝ), r₀ ≤ r → 0 < h →
      ∀ x : X,
      (∀ R, c₀ * h ≤ R → (∀ z ∈ Z, R ≤ dist x z) →
        max (1 - s x) 0 ≤ C / r * max (1 - s x) 0 + C / r + C * exp (-(c * R / h))) →
      s x ≤ ε r ^ 2 → ∃ z ∈ Z, dist x z ≤ K * h := by
  obtain ⟨K, r₀, hr₀, hK⟩ := exists_forall_exists_dist_le_of_le C c c₀ hc (σ := 1 / 4)
    (by norm_num)
  refine ⟨K, fun ε hε ↦ ?_⟩
  obtain ⟨r₁, hr₁⟩ := eventually_atTop.1 <|
    hε.eventually (Metric.closedBall_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2))
  refine ⟨max r₀ r₁, hr₀.trans_le (le_max_left _ _),
    fun s Z r h hr hh x hbound hs ↦ hK s Z r h ((le_max_left _ _).trans hr) hh x hbound ?_⟩
  have hεr : |ε r| ≤ 1 / 2 := by
    simpa [Metric.mem_closedBall, Real.dist_eq] using hr₁ r ((le_max_right _ _).trans hr)
  calc s x ≤ ε r ^ 2 := hs
    _ = |ε r| ^ 2 := (sq_abs _).symm
    _ ≤ (1 / 2) ^ 2 := by gcongr
    _ = 1 / 4 := by norm_num

end TauCeti.SeibergWitten
