/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.FunctionNorm.FullySymmetric
import scripts.DocRoles

set_option doc.verso true

/-!
# The Marcinkiewicz norm

For a gauge $`\psi : \mathbb{R} \to \mathbb{R}`, the *Marcinkiewicz norm* of a class
$`f : \alpha \to_{\mu} [0, \infty]` is

$`\|f\|_{M_{\psi}} = \sup_{t > 0} \psi(t)^{-1} \int_0^t f^*`,

where $`f^*` is the decreasing rearrangement of $`f` with respect to $`\mu`. In
$`\mathbb{R}\ge0\infty` the quotient is $`\left(\int_0^t f^*\right) / \psi(t)`, with $`\psi(t)` read
through {name}`ENNReal.ofReal`. The gauges of interest are positive and concave on $`(0, \infty)`,
but no hypothesis on $`\psi` is needed for $`\|\cdot\|_{M_{\psi}}` to be a function norm: at a point
where $`\psi(t) \le 0` the quotient is infinite unless $`\int_0^t f^* = 0`.

The Marcinkiewicz norm is a fully symmetric function norm with the Fatou property: the subadditivity
$`\int_0^t (f + g)^* \le \int_0^t f^* + \int_0^t g^*` gives the triangle inequality, monotone
convergence of the rearrangement gives the Fatou property, and full symmetry holds by construction.
Hence the Marcinkiewicz space $`M_{\psi}(\mu)` =
{forward_lean (ns := TauCeti.FunctionNorm)}`(marcinkiewicz μ ψ).space` is a Banach lattice for every
gauge and every measure. The bound $`t f^*(t) \le \psi(t) \|f\|_{M_{\psi}}`, obtained from the
monotonicity of $`f^*`, bounds the weak-type quantity $`\sup_{t > 0}(t, f)\cdot(t) / \psi(t)` by
$`\|f\|_{M_{\psi}}`; for the power gauge $`\psi(t) = t^{1 - 1 / p}` that quantity is the weak $`L^p`
quasi-norm $`\sup_{t > 0} t^{1 / p} f^*(t)`.

## Main declarations

* {forward}`TauCeti.FunctionNorm.marcinkiewicz`: the Marcinkiewicz norm $`\|\cdot\|_{M_{\psi}}` on
  $`\mu`.
* {forward}`TauCeti.FunctionNorm.marcinkiewicz_le_iff`: $`\|f\|_{M_{\psi}} \le C` exactly when
  $`\int_0^t f^* \le C \psi(t)` for all $`t > 0`, for finite $`C`.
* {forward}`TauCeti.FunctionNorm.hasFatouProperty_marcinkiewicz`,
  {forward}`TauCeti.FunctionNorm.isFullySymmetric_marcinkiewicz`: the Fatou property and full
  symmetry, and the resulting {name}`CompleteSpace` instance on the space of the function norm
  {forward}`TauCeti.FunctionNorm.marcinkiewicz` for $`\mu` and $`\psi`.
* {forward}`TauCeti.FunctionNorm.mul_decreasingRearrangement_le_marcinkiewicz_mul`,
  {forward}`TauCeti.FunctionNorm.iSup_mul_decreasingRearrangement_div_le_marcinkiewicz`: the
  comparison $`\sup_{t > 0} t f^*(t) / \psi(t) \le \|f\|_{M_{\psi}}`.

## References

* B. de Pagter and F. A. Sukochev, _The Grothendieck property in Marcinkiewicz spaces_,
  arXiv:1912.01162, §5.
* P. van den Bosch, _The Grothendieck property of Weak Lp spaces and Marcinkiewicz spaces_,
  master's thesis, TU Delft, 2019, Definition 3.28 and Lemma 3.31.
* C. Bennett and R. Sharpley, _Interpolation of Operators_, Academic Press, 1988, Chapter 2,
  Definition 5.7.
-/

public noncomputable section

open Filter Set Topology
open scoped ENNReal

namespace TauCeti

open MeasureTheory

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

namespace FunctionNorm

/-- The *Marcinkiewicz norm* $`\|f\|_{M_{\psi}} = \sup_{t > 0} \psi(t)^{-1} \int_0^t f^*` with gauge
{lean}`ψ`, where $`f^*` is the decreasing rearrangement of $`f` with respect to {lean}`μ`. -/
def marcinkiewicz (μ : Measure α) (ψ : ℝ → ℝ) : FunctionNorm μ where
  toFun f := ⨆ (t : ℝ) (_ : 0 < t),
    μ.integratedDecreasingRearrangement f t / ENNReal.ofReal (ψ t)
  eq_zero_iff' f := by
    simp only [ENNReal.iSup_eq_zero, ENNReal.div_eq_zero_iff, ENNReal.ofReal_ne_top, or_false,
      AEEqFun.ext_iff]
    refine ⟨fun h ↦ ?_, fun h t ht ↦ ?_⟩
    · exact ((μ.integratedDecreasingRearrangement_eq_zero_iff one_pos).1 (h 1 one_pos)).trans
        AEEqFun.coeFn_zero.symm
    · exact (μ.integratedDecreasingRearrangement_eq_zero_iff ht).2
        (h.trans AEEqFun.coeFn_zero)
  add_le' f g := by
    refine iSup₂_le fun t ht ↦ ?_
    calc μ.integratedDecreasingRearrangement ⇑(f + g) t / ENNReal.ofReal (ψ t)
        ≤ μ.integratedDecreasingRearrangement f t / ENNReal.ofReal (ψ t) +
            μ.integratedDecreasingRearrangement g t / ENNReal.ofReal (ψ t) := by
          rw [μ.integratedDecreasingRearrangement_congr_ae (AEEqFun.coeFn_add f g),
            ← ENNReal.add_div]
          exact ENNReal.div_le_div_right (μ.integratedDecreasingRearrangement_add_le f g t) _
      _ ≤ _ := add_le_add (le_iSup₂_of_le t ht le_rfl) (le_iSup₂_of_le t ht le_rfl)
  smul' c f := by
    have h (t : ℝ) : μ.integratedDecreasingRearrangement ⇑(c • f) t =
        c * μ.integratedDecreasingRearrangement f t := by
      rw [μ.integratedDecreasingRearrangement_congr_ae (AEEqFun.coeFn_smul c f),
        ← μ.integratedDecreasingRearrangement_const_mul]
      simp [Pi.smul_def, ENNReal.smul_def]
    simp_rw [h, mul_div_assoc, ENNReal.mul_iSup]
  mono' f g hfg := iSup₂_mono fun t _ ↦ ENNReal.div_le_div_right
    (μ.integratedDecreasingRearrangement_mono_ae (AEEqFun.coeFn_le.2 hfg) t) _

variable {ψ : ℝ → ℝ} {f g : α →ₘ[μ] ℝ≥0∞} {t : ℝ}

theorem marcinkiewicz_apply (ψ : ℝ → ℝ) (f : α →ₘ[μ] ℝ≥0∞) :
    marcinkiewicz μ ψ f = ⨆ (t : ℝ) (_ : 0 < t),
      (μ.integratedDecreasingRearrangement f t) / ENNReal.ofReal (ψ t) :=
  (rfl)

/-- For finite {lean}`C`, $`\|f\|_{M_{\psi}} \le C` exactly when $`\int_0^t f^* \le C \psi(t)` for
every $`t > 0`. -/
theorem marcinkiewicz_le_iff {C : ℝ≥0∞} (hC : C ≠ ∞) :
    marcinkiewicz μ ψ f ≤ C ↔
      ∀ t : ℝ, 0 < t →
        μ.integratedDecreasingRearrangement f t ≤ C * ENNReal.ofReal (ψ t) := by
  simp only [marcinkiewicz_apply, iSup₂_le_iff,
    ENNReal.div_le_iff_le_mul (Or.inr hC) (Or.inl ENNReal.ofReal_ne_top)]

/-- $`\int_0^t f^* \le \|f\|_{M_{\psi}} \psi(t)` wherever $`\psi(t) > 0`. -/
theorem integratedDecreasingRearrangement_le_marcinkiewicz_mul (f : α →ₘ[μ] ℝ≥0∞)
    (hψ : 0 < ψ t) :
    μ.integratedDecreasingRearrangement f t ≤
      marcinkiewicz μ ψ f * ENNReal.ofReal (ψ t) := by
  rcases le_or_gt t 0 with ht | ht
  · rw [μ.integratedDecreasingRearrangement_of_nonpos f ht]
    exact zero_le
  rw [← ENNReal.div_le_iff_le_mul (Or.inl (ENNReal.ofReal_pos.2 hψ).ne')
    (Or.inl ENNReal.ofReal_ne_top)]
  rw [marcinkiewicz_apply]
  exact le_iSup₂_of_le t ht le_rfl

/-- $`t f^*(t) \le \|f\|_{M_{\psi}} \psi(t)` wherever $`\psi(t) > 0`, since $`f^*` is antitone. -/
theorem mul_decreasingRearrangement_le_marcinkiewicz_mul (f : α →ₘ[μ] ℝ≥0∞) (hψ : 0 < ψ t) :
    ENNReal.ofReal t * μ.decreasingRearrangement f t ≤
      marcinkiewicz μ ψ f * ENNReal.ofReal (ψ t) :=
  (μ.mul_decreasingRearrangement_le_integratedDecreasingRearrangement f t).trans
    (integratedDecreasingRearrangement_le_marcinkiewicz_mul f hψ)

/-- The weak-type quantity $`\sup_{t > 0}(t, f)\cdot(t) / \psi(t)` is at most $`\|f\|_{M_{\psi}}`.
-/
theorem iSup_mul_decreasingRearrangement_div_le_marcinkiewicz (ψ : ℝ → ℝ) (f : α →ₘ[μ] ℝ≥0∞) :
    ⨆ (t : ℝ) (_ : 0 < t),
        ENNReal.ofReal t * μ.decreasingRearrangement f t / ENNReal.ofReal (ψ t) ≤
      marcinkiewicz μ ψ f :=
  iSup₂_mono fun t _ ↦
    ENNReal.div_le_div_right
      (μ.mul_decreasingRearrangement_le_integratedDecreasingRearrangement f t) _

/-- The Marcinkiewicz norm has the Fatou property: if $`f_n \uparrow g` almost everywhere, then
$`\|f_n\|_{M_{\psi}} \uparrow \|g\|_{M_{\psi}}`. -/
theorem hasFatouProperty_marcinkiewicz (μ : Measure α) (ψ : ℝ → ℝ) :
    (marcinkiewicz μ ψ).HasFatouProperty := by
  refine hasFatouProperty_iff.2 fun f g hf hg ↦ ?_
  have hdir : Directed (fun u v : α → ℝ≥0∞ ↦ u ≤ᵐ[μ] v) (fun n ↦ ⇑(f n)) :=
    fun i j ↦ ⟨max i j, AEEqFun.coeFn_le.2 (hf (le_max_left _ _)),
      AEEqFun.coeFn_le.2 (hf (le_max_right _ _))⟩
  have key (t : ℝ) : μ.integratedDecreasingRearrangement g t =
      ⨆ n, μ.integratedDecreasingRearrangement (f n) t :=
    (μ.integratedDecreasingRearrangement_congr_ae hg t).trans
      (μ.integratedDecreasingRearrangement_iSup_of_ae_directed hdir t)
  simp only [marcinkiewicz_apply, key, ENNReal.iSup_div]
  rw [iSup_comm]
  exact iSup_congr fun t ↦ iSup_comm

/-- The Marcinkiewicz norm is fully symmetric. -/
theorem isFullySymmetric_marcinkiewicz (μ : Measure α) (ψ : ℝ → ℝ) :
    (marcinkiewicz μ ψ).IsFullySymmetric := isFullySymmetric_iff.2 fun _ _ h ↦
  iSup₂_mono fun t ht ↦ ENNReal.div_le_div_right
    (h t ht) _

/-- The Marcinkiewicz space $`M_{\psi}(\mu)` is complete, by the Fatou property. -/
instance : CompleteSpace (marcinkiewicz μ ψ).space :=
  completeSpace_space (hasFatouProperty_marcinkiewicz μ ψ)

end FunctionNorm

end TauCeti
