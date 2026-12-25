/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.DilationGap
public import TauCeti.Analysis.Normed.Order.DisjointSumWeakNull
public import TauCeti.MeasureTheory.Function.FunctionNorm.Marcinkiewicz.Basic
import TauCeti.Analysis.Convex.Deriv
import scripts.DocRoles

set_option doc.verso true

/-!
# Disjoint sums in Marcinkiewicz spaces

Let $`\psi` be concave and nonnegative on $`(0, \infty)`. If $`f` and $`g` are disjoint and
$`\int_0^r f^*, \int_0^r g^* \le C \psi(r)` for every $`r > 0`, then
$`\int_0^t (f + g)^* \le 2 C \psi(t / 2)` for every $`t > 0`. To see this, take a supporting line
$`r \mapsto k r + d` of $`\psi` at $`t / 2`, with $`k, d \ge 0`. Truncating at the level $`C k`
gives $`\int (f - C k) \le C d`, and likewise for $`g`. Truncating $`f + g` at the same level adds
these two bounds, by disjointness, and the truncation formula
$`\int_0^t (f + g)^* \le \int (f + g - C k) + t C k` gives
$`\int_0^t (f + g)^* \le 2 C d + t C k = 2 C \psi(t / 2)`.

Under a dilation bound $`c \psi(r) \le \psi(2 r)` this gives
$`\|f + g\|_{M_{\psi}} \le (2 / c) \max(\|f\|_{M_{\psi}}, \|g\|_{M_{\psi}})` for disjoint $`f` and
$`g`. When $`\psi` has a uniform lower dilation gap, some $`c > 1` works, so the factor $`2 / c` is
below $`2`. Hence every norm-bounded disjoint sequence in the Marcinkiewicz space $`M_{\psi}(\mu)`
is weakly null, for every measure $`\mu`.

## Main results

* {forward}`MeasureTheory.Measure.integratedDecreasingRearrangement_add_le_two_mul_of_ae_disjoint`:
  $`\int_0^t (f + g)^* \le 2 C \psi(t / 2)` for a.e. disjoint $`f` and $`g` with
  $`\int_0^r f^*, \int_0^r g^* \le C \psi(r)`.
* {forward}`TauCeti.FunctionNorm.marcinkiewicz_add_le_of_ae_disjoint`: the bound
  $`\|f + g\|_{M_{\psi}} \le (2 / c) \max(\|f\|_{M_{\psi}}, \|g\|_{M_{\psi}})` for a.e. disjoint
  $`f` and $`g`.
* {forward}`TauCeti.FunctionNorm.marcinkiewicz_norm_add_le_of_disjoint`: the same bound for disjoint
  elements of the Banach lattice $`M_{\psi}(\mu)`.
* {forward}`TauCeti.FunctionNorm.marcinkiewicz_tendsto_toWeakSpace_zero_of_disjoint`: under a
  uniform lower dilation gap, norm-bounded disjoint sequences in $`M_{\psi}(\mu)` are weakly null.

## References

* P. van den Bosch, _The Grothendieck property of Weak Lp spaces and Marcinkiewicz spaces_,
  master's thesis, TU Delft, 2019, Lemmas 2.8 and 3.27 and Theorem 5.1.
* B. de Pagter and F. A. Sukochev, _The Grothendieck property in Marcinkiewicz spaces_,
  arXiv:1912.01162, §5.
-/

public noncomputable section

open Filter Set Topology
open scoped ENNReal

namespace MeasureTheory.Measure

variable {α : Type*} [MeasurableSpace α] (μ : Measure α) {f g : α → ℝ≥0∞} {ψ : ℝ → ℝ} {t : ℝ}

/-- Let {lean}`ψ` be concave and nonnegative on $`(0, \infty)`, and let {lean}`f` and {lean}`g` be
a.e. disjoint with $`\int_0^r f^* \le C \psi(r)` and $`\int_0^r g^* \le C \psi(r)` for every
$`r > 0`. Then $`\int_0^t (f + g)^* \le 2 C \psi(t / 2)` for every $`t > 0`. -/
theorem integratedDecreasingRearrangement_add_le_two_mul_of_ae_disjoint
    (hψ : ConcaveOn ℝ (Ioi 0) ψ) (hψ₀ : ∀ r, 0 < r → 0 ≤ ψ r) (hf : AEMeasurable f μ)
    (hg : AEMeasurable g μ) (hfg : ∀ᵐ y ∂μ, f y = 0 ∨ g y = 0) {C : ℝ≥0∞}
    (hfC : ∀ r, 0 < r → μ.integratedDecreasingRearrangement f r ≤ C * ENNReal.ofReal (ψ r))
    (hgC : ∀ r, 0 < r → μ.integratedDecreasingRearrangement g r ≤ C * ENNReal.ofReal (ψ r))
    (ht : 0 < t) :
    μ.integratedDecreasingRearrangement (f + g) t ≤ 2 * C * ENNReal.ofReal (ψ (t / 2)) := by
  obtain ⟨k, d, hk, hd, hle, heq⟩ := hψ.exists_le_mul_add hψ₀ (half_pos ht)
  -- Truncation at the level `C k` costs at most `C d` for each of `f` and `g`.
  have htrunc (u : α → ℝ≥0∞) (hu : AEMeasurable u μ)
      (huC : ∀ r, 0 < r → μ.integratedDecreasingRearrangement u r ≤ C * ENNReal.ofReal (ψ r)) :
      ∫⁻ y, (u y - C * ENNReal.ofReal k) ∂μ ≤ C * ENNReal.ofReal d := by
    refine μ.lintegral_sub_le_of_integratedDecreasingRearrangement_le hu fun r hr ↦
      (huC r hr).trans ?_
    calc C * ENNReal.ofReal (ψ r)
        ≤ C * (ENNReal.ofReal d + ENNReal.ofReal r * ENNReal.ofReal k) := by
          gcongr
          rw [← ENNReal.ofReal_mul hr.le, add_comm, mul_comm r]
          exact (ENNReal.ofReal_le_ofReal (hle r hr)).trans ENNReal.ofReal_add_le
      _ = C * ENNReal.ofReal d + ENNReal.ofReal r * (C * ENNReal.ofReal k) := by ring
  calc μ.integratedDecreasingRearrangement (f + g) t
      ≤ ∫⁻ y, (f y - C * ENNReal.ofReal k) ∂μ + ∫⁻ y, (g y - C * ENNReal.ofReal k) ∂μ +
          ENNReal.ofReal t * (C * ENNReal.ofReal k) :=
        μ.integratedDecreasingRearrangement_add_le_of_ae_disjoint hf hg hfg t _
    _ ≤ C * ENNReal.ofReal d + C * ENNReal.ofReal d +
          ENNReal.ofReal t * (C * ENNReal.ofReal k) := by
        gcongr
        exacts [htrunc f hf hfC, htrunc g hg hgC]
    _ = C * ENNReal.ofReal (t * k + 2 * d) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul ht.le,
          ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
        ring
    _ = 2 * C * ENNReal.ofReal (ψ (t / 2)) := by
        rw [heq, show t * k + 2 * d = 2 * (k * (t / 2) + d) by ring,
          ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
        ring

end MeasureTheory.Measure

namespace TauCeti.FunctionNorm

open MeasureTheory

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {ψ : ℝ → ℝ} {c : ℝ}

/-- Let {lean}`ψ` be concave and nonnegative on $`(0, \infty)` with $`c \psi(r) \le \psi(2 r)` for
every $`r > 0`, where $`c > 0`. For a.e. disjoint {lean}`f` and {lean}`g`,
$`\|f + g\|_{M_{\psi}} \le (2 / c) \max(\|f\|_{M_{\psi}}, \|g\|_{M_{\psi}})`. -/
theorem marcinkiewicz_add_le_of_ae_disjoint (hψ : ConcaveOn ℝ (Ioi 0) ψ)
    (hψ₀ : ∀ r, 0 < r → 0 ≤ ψ r) (hc : 0 < c) (hgap : ∀ r, 0 < r → c * ψ r ≤ ψ (2 * r))
    {f g : α →ₘ[μ] ℝ≥0∞} (hfg : ∀ᵐ y ∂μ, f y = 0 ∨ g y = 0) :
    marcinkiewicz μ ψ (f + g) ≤
      ENNReal.ofReal (2 / c) * max (marcinkiewicz μ ψ f) (marcinkiewicz μ ψ g) := by
  set M := max (marcinkiewicz μ ψ f) (marcinkiewicz μ ψ g)
  rcases eq_or_ne M ∞ with hM | hM
  · rw [hM, ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne']
    exact le_top
  rw [marcinkiewicz_le_iff (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hM)]
  intro t ht
  rw [μ.integratedDecreasingRearrangement_congr_ae (AEEqFun.coeFn_add f g)]
  refine (μ.integratedDecreasingRearrangement_add_le_two_mul_of_ae_disjoint hψ hψ₀
    f.aemeasurable g.aemeasurable hfg ((marcinkiewicz_le_iff hM).1 (le_max_left _ _))
    ((marcinkiewicz_le_iff hM).1 (le_max_right _ _)) ht).trans ?_
  -- `2 ψ(t / 2) ≤ (2 / c) ψ(t)` by the dilation bound at `t / 2`.
  have h2 : 2 * ENNReal.ofReal (ψ (t / 2)) ≤ ENNReal.ofReal (2 / c) * ENNReal.ofReal (ψ t) := by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_ofNat 2,
      ← ENNReal.ofReal_mul zero_le_two]
    refine ENNReal.ofReal_le_ofReal ?_
    have h := hgap (t / 2) (half_pos ht)
    rw [show 2 * (t / 2) = t by ring] at h
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    linarith
  calc 2 * M * ENNReal.ofReal (ψ (t / 2)) = M * (2 * ENNReal.ofReal (ψ (t / 2))) := by ring
    _ ≤ M * (ENNReal.ofReal (2 / c) * ENNReal.ofReal (ψ t)) := by gcongr
    _ = ENNReal.ofReal (2 / c) * M * ENNReal.ofReal (ψ t) := by ring

/-- Let {lean}`ψ` be concave and nonnegative on $`(0, \infty)` with $`c \psi(r) \le \psi(2 r)` for
every $`r > 0`, where $`c > 0`. Disjoint elements {lean}`u` and {lean}`v` of the Marcinkiewicz space
$`M_{\psi}(\mu)` satisfy $`\|u + v\| \le (2 / c) \max(\|u\|, \|v\|)`. -/
theorem marcinkiewicz_norm_add_le_of_disjoint (hψ : ConcaveOn ℝ (Ioi 0) ψ)
    (hψ₀ : ∀ r, 0 < r → 0 ≤ ψ r) (hc : 0 < c) (hgap : ∀ r, 0 < r → c * ψ r ≤ ψ (2 * r))
    {u v : (marcinkiewicz μ ψ).space} (huv : |u| ⊓ |v| = 0) :
    ‖u + v‖ ≤ 2 / c * max ‖u‖ ‖v‖ := by
  set F := (u : α →ₘ[μ] ℝ).comp (‖·‖ₑ) continuous_eNorm
  set G := (v : α →ₘ[μ] ℝ).comp (‖·‖ₑ) continuous_eNorm
  have hdis : ∀ᵐ x ∂μ, F x = 0 ∨ G x = 0 := by
    filter_upwards [ae_eq_zero_or_eq_zero_of_abs_inf_abs_eq_zero huv,
      AEEqFun.coeFn_comp _ continuous_eNorm (u : α →ₘ[μ] ℝ),
      AEEqFun.coeFn_comp _ continuous_eNorm (v : α →ₘ[μ] ℝ)] with x hx hFx hGx
    rw [hFx, hGx]
    simpa only [Function.comp_apply, eNorm_eq_zero] using hx
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_max]
  simp only [ofReal_norm_eq_eNormOf]
  calc (marcinkiewicz μ ψ).eNormOf ((u + v : (marcinkiewicz μ ψ).space) : α →ₘ[μ] ℝ)
      ≤ marcinkiewicz μ ψ (F + G) := by
        rw [Submodule.coe_add]
        exact eNormOf_add_le_map_add _ _
    _ ≤ ENNReal.ofReal (2 / c) * max (marcinkiewicz μ ψ F) (marcinkiewicz μ ψ G) :=
        marcinkiewicz_add_le_of_ae_disjoint hψ hψ₀ hc hgap hdis
    _ = _ := by rw [eNormOf_def, eNormOf_def]

/-- If {lean}`ψ` is concave and nonnegative on $`(0, \infty)` with a uniform lower dilation gap,
then every norm-bounded disjoint sequence in the Marcinkiewicz space $`M_{\psi}(\mu)` converges
weakly to zero. -/
theorem marcinkiewicz_tendsto_toWeakSpace_zero_of_disjoint (hψ : ConcaveOn ℝ (Ioi 0) ψ)
    (hψ₀ : ∀ r, 0 < r → 0 ≤ ψ r) (hgap : HasLowerDilationGap ψ (𝓟 (Ioi 0)))
    (u : ℕ → (marcinkiewicz μ ψ).space) (hu : Bornology.IsBounded (range u))
    (hdis : Pairwise fun i j ↦ |u i| ⊓ |u j| = 0) :
    Tendsto (fun n ↦ toWeakSpace ℝ (marcinkiewicz μ ψ).space (u n)) atTop (𝓝 0) := by
  obtain ⟨c, hc, h⟩ := hgap.exists_mul_le hψ hψ₀ (eventually_principal.2 fun _ ht ↦ ht)
    one_lt_two
  rw [eventually_principal] at h
  refine tendsto_toWeakSpace_zero_of_disjoint_sum_bound (β := 2 / c)
    ((div_lt_iff₀ (zero_lt_one.trans hc)).2 (by linarith)) (fun v w hvw ↦ ?_) u hu hdis
  exact marcinkiewicz_norm_add_le_of_disjoint hψ hψ₀ (zero_lt_one.trans hc) h hvw

end TauCeti.FunctionNorm
