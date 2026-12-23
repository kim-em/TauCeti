/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Analysis.Complex.OperatorNorm
import Mathlib.Analysis.Calculus.Deriv.Pow
import scripts.DocRoles

set_option doc.verso true

/-!
# Finite energy of a Cauchy--Riemann solution near a branch value

Let $`v : \mathbb{C} \to V` solve $`\partial_t v = J \partial_s v` on the punctured disc
$`B(z_0, \rho^e) \setminus \{z_0\}`, with $`J^2 = -1` and $`\|J\| \le M`, and suppose that the
pullback $`\chi \mapsto v (z_0 + \chi^e)` by the branched cover $`\chi \mapsto z_0 + \chi^e` has
$`\|\partial_s (v(z_0 + \chi^e))\| \le B` on the punctured disc $`B(0, \rho) \setminus \{0\}`. For
$`w = z_0 + \chi^e` the chain rule gives $`\partial_s (v(z_0 + \chi^e)) = Dv(w)(e \chi^{e - 1})`,
and the Cauchy--Riemann equation makes $`Dv(w)` complex linear for $`J`, so it multiplies
$`e \chi^{e - 1}` by a factor comparable to $`\|\partial_s v(w)\|`
({name}`ContinuousLinearMap.norm_mul_norm_apply_one_le_of_apply_I_eq`). Hence

$`\|\partial_s v(w)\| \le (1 + M) B / (e \|\chi\|^{e - 1}) = ((1 + M) B / e) \|w - z_0\|^{1 / e - 1}`,

and $`\|\partial_s v\|^2 \le C \|w - z_0\|^{-2 (e - 1) / e}`, a power of the distance to the centre
of exponent greater than $`-2`, which is integrable on the disc. This is the change of variables for
the branched cover in the energy, done pointwise; the map $`\chi \mapsto \chi^e` is not injective,
so the injective change of variables formula does not apply directly.

The removal of a branch point of a pseudoholomorphic curve
({name (scope := "TauCeti.Geometry.Symplectic.JHolomorphic.RemovableSingularity.BranchPoint")}`TauCeti.SymplecticForm.exists_contDiffOn_update_of_comp_pow`)
uses this finite energy to apply the removal of singularities theorem.

## Main results

* {forward}`TauCeti.norm_fderiv_apply_one_mul_le_of_comp_pow`,
  {forward}`TauCeti.norm_fderiv_apply_one_sq_le_of_comp_pow`: the pointwise bounds on
  $`\|\partial_s v\|` near $`z_0`.
* {forward}`TauCeti.integrableOn_norm_fderiv_apply_one_sq_of_comp_pow`: a solution of the
  Cauchy--Riemann equation whose pullback by $`\chi \mapsto z_0 + \chi^e` has bounded derivative has
  finite energy near $`z_0`.

## References

* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, 2nd ed., American
  Mathematical Society Colloquium Publications 52, 2012, proof of Proposition 2.5.1.
-/

public section

open Complex MeasureTheory Metric Set

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- *Derivative bound near a branch value.* If {lean}`v` solves $`\partial_t v = J \partial_s v` at
$`w = z_0 + \chi^e`, with $`J^2 = -1` and $`\|J\| \le M`, and the pullback
$`\chi \mapsto v (z_0 + \chi^e)` has $`\|\partial_s (v(z_0 + \chi^e))\| \le B` at {lean}`χ`, then
$`\|\partial_s v(w)\| (e \|\chi\|^{e - 1}) \le (1 + M) B`: the chain rule gives
$`\partial_s (v(z_0 + \chi^e)) = Dv(w)(e \chi^{e - 1})`, and $`Dv(w)` is complex linear for $`J`. -/
theorem norm_fderiv_apply_one_mul_le_of_comp_pow {v : ℂ → V} {A : V →L[ℝ] V} {M B : ℝ} {e : ℕ}
    {χ w z₀ : ℂ} (hχ : χ ^ e = w - z₀) (hv : DifferentiableAt ℝ v w)
    (hCR : fderiv ℝ v w I = A (fderiv ℝ v w 1)) (hA : ∀ x, A (A x) = -x) (hAM : ‖A‖ ≤ M)
    (hB : ‖fderiv ℝ (fun χ ↦ v (z₀ + χ ^ e)) χ 1‖ ≤ B) :
    ‖fderiv ℝ v w 1‖ * (e * ‖χ‖ ^ (e - 1)) ≤ (1 + M) * B := by
  have hw : z₀ + χ ^ e = w := by rw [hχ]; ring
  have hcomp : fderiv ℝ (fun χ ↦ v (z₀ + χ ^ e)) χ 1 = fderiv ℝ v w ((e : ℂ) * χ ^ (e - 1)) := by
    have hv' : DifferentiableAt ℝ v (z₀ + χ ^ e) := by rw [hw]; exact hv
    have h : HasFDerivAt (fun χ ↦ v (z₀ + χ ^ e)) _ χ :=
      hv'.hasFDerivAt.comp χ (((hasDerivAt_pow e χ).const_add z₀).hasFDerivAt.restrictScalars ℝ)
    rw [h.fderiv]
    simp [hw]
  have hkey := (fderiv ℝ v w).norm_mul_norm_apply_one_le_of_apply_I_eq hCR hA hAM
    ((e : ℂ) * χ ^ (e - 1))
  rw [← hcomp] at hkey
  have hM : 0 ≤ 1 + M := by linarith [(norm_nonneg A).trans hAM]
  calc ‖fderiv ℝ v w 1‖ * (e * ‖χ‖ ^ (e - 1))
      = ‖(e : ℂ) * χ ^ (e - 1)‖ * ‖fderiv ℝ v w 1‖ := by
        rw [norm_mul, norm_pow, Complex.norm_natCast, mul_comm]
    _ ≤ (1 + M) * B := hkey.trans (by gcongr)

/-- *Pointwise energy bound near a branch value.* If {lean}`v` solves
$`\partial_t v = J \partial_s v` at $`w = z_0 + \chi^e`, $`\chi \ne 0`, $`0 < e`, with $`J^2 = -1`
and $`\|J\| \le M`, and the pullback $`\chi \mapsto v (z_0 + \chi^e)` has
$`\|\partial_s (v(z_0 + \chi^e))\| \le B` at {lean}`χ`, then
$`\|\partial_s v(w)\|^2 \le ((1 + M) B / e)^2 \|w - z_0\|^{-2 (e - 1) / e}`. -/
theorem norm_fderiv_apply_one_sq_le_of_comp_pow {v : ℂ → V} {A : V →L[ℝ] V} {M B : ℝ}
    {e : ℕ} (he : 0 < e) {χ w z₀ : ℂ} (hχ₀ : χ ≠ 0) (hχ : χ ^ e = w - z₀)
    (hv : DifferentiableAt ℝ v w) (hCR : fderiv ℝ v w I = A (fderiv ℝ v w 1))
    (hA : ∀ x, A (A x) = -x) (hAM : ‖A‖ ≤ M)
    (hB : ‖fderiv ℝ (fun χ ↦ v (z₀ + χ ^ e)) χ 1‖ ≤ B) :
    ‖fderiv ℝ v w 1‖ ^ 2 ≤ ((1 + M) * B / e) ^ 2 * ‖w - z₀‖ ^ (-(2 * ((e : ℝ) - 1) / e)) := by
  -- Express the power of `‖w - z₀‖ = ‖χ‖ ^ e` through `‖χ‖ ^ (e - 1)`: the real exponent
  -- `e * (-(2 (e - 1) / e))` is the integer `-((e - 1) * 2)`.
  have hexp : (e : ℝ) * -(2 * ((e : ℝ) - 1) / e) = ((-((e - 1) * 2 : ℕ) : ℤ) : ℝ) := by
    push_cast [Nat.cast_sub he]
    field_simp
  have hrpow : ‖w - z₀‖ ^ (-(2 * ((e : ℝ) - 1) / e)) = ((‖χ‖ ^ (e - 1))⁻¹) ^ 2 := by
    rw [← hχ, norm_pow, ← Real.rpow_natCast_mul (norm_nonneg χ), hexp, Real.rpow_intCast]
    simp [zpow_mul]
  have hχ' : 0 < (e : ℝ) * ‖χ‖ ^ (e - 1) := by positivity
  rw [hrpow, ← mul_pow, ← div_eq_mul_inv, div_div]
  gcongr
  rw [le_div_iff₀ hχ']
  exact norm_fderiv_apply_one_mul_le_of_comp_pow hχ hv hCR hA hAM hB

/-- *Finite energy near a branch value.* Let {lean}`v` solve the Cauchy--Riemann equation
$`\partial_t v = J \partial_s v` on the punctured disc $`B(z_0, \rho^e) \setminus \{z_0\}`,
$`0 < e`, with $`J^2 = -1` and $`\|J\| \le M` there, and suppose that its pullback by
$`\chi \mapsto z_0 + \chi^e` has $`\|\partial_s (v(z_0 + \chi^e))\| \le B` on the punctured disc
$`B(0, \rho) \setminus \{0\}`. Then the energy density $`\|\partial_s v\|^2` is integrable on
$`B(z_0, \rho^e)`: it is at most a constant times $`\|w - z_0\|^{-2 (e - 1) / e}`. -/
theorem integrableOn_norm_fderiv_apply_one_sq_of_comp_pow [CompleteSpace V] {v : ℂ → V}
    {J : ℂ → V →L[ℝ] V} {z₀ : ℂ} {ρ M B : ℝ} {e : ℕ} (he : 0 < e) (hρ : 0 ≤ ρ)
    (hv : DifferentiableOn ℝ v (ball z₀ (ρ ^ e) \ {z₀}))
    (hCR : ∀ w ∈ ball z₀ (ρ ^ e) \ {z₀}, fderiv ℝ v w I = J w (fderiv ℝ v w 1))
    (hJsq : ∀ w ∈ ball z₀ (ρ ^ e) \ {z₀}, ∀ x, J w (J w x) = -x)
    (hJ : ∀ w ∈ ball z₀ (ρ ^ e) \ {z₀}, ‖J w‖ ≤ M)
    (hB : ∀ χ ∈ ball (0 : ℂ) ρ \ {0}, ‖fderiv ℝ (fun χ ↦ v (z₀ + χ ^ e)) χ 1‖ ≤ B) :
    IntegrableOn (fun w ↦ ‖fderiv ℝ v w 1‖ ^ 2) (ball z₀ (ρ ^ e)) := by
  borelize V
  have hopen : IsOpen (ball z₀ (ρ ^ e) \ {z₀}) := isOpen_ball.sdiff isClosed_singleton
  -- Translate the centre to `0` and bound by a power of the distance of exponent above `-2`.
  rw [← (measurePreserving_add_left volume z₀).integrableOn_comp_preimage
    (measurableEmbedding_addLeft z₀)]
  have hball : (z₀ + ·) ⁻¹' ball z₀ (ρ ^ e) = ball (0 : ℂ) (ρ ^ e) := by
    ext x
    simp
  rw [hball]
  have hα : 2 * ((e : ℝ) - 1) / e < Module.finrank ℝ ℂ := by
    rw [Complex.finrank_real_complex, div_lt_iff₀ (by positivity)]
    push_cast
    linarith
  refine integrableOn_ball_of_norm_le_rpow (by simp) (C := ((1 + M) * B / e) ^ 2) hα ?_
    (((measurable_fderiv_apply_const ℝ v 1).comp
      (measurable_const_add z₀)).norm.pow_const 2).aestronglyMeasurable
  have h0 : ∀ᵐ x ∂(volume.restrict (ball (0 : ℂ) (ρ ^ e))), x ≠ 0 :=
    ae_restrict_of_ae (compl_mem_ae_iff.2 (measure_singleton (0 : ℂ)))
  filter_upwards [ae_restrict_mem measurableSet_ball, h0] with x hx hx0
  -- A preimage `χ` of `z₀ + x` under `χ ↦ z₀ + χ ^ e` lies in the punctured disc `B(0, ρ) \ {0}`.
  obtain ⟨χ, hχ⟩ := IsAlgClosed.exists_pow_nat_eq x he
  have hχ₀ : χ ≠ 0 := by rintro rfl; exact hx0 (by simpa [he.ne'] using hχ.symm)
  have hwx : z₀ + x - z₀ = x := by ring
  have hw : z₀ + x ∈ ball z₀ (ρ ^ e) \ {z₀} := ⟨by simpa using hx, by simpa using hx0⟩
  have hχρ : χ ∈ ball (0 : ℂ) ρ \ {0} := by
    refine ⟨?_, hχ₀⟩
    rw [mem_ball_zero_iff] at hx ⊢
    rw [← hχ, norm_pow] at hx
    exact lt_of_pow_lt_pow_left₀ e hρ hx
  have h := norm_fderiv_apply_one_sq_le_of_comp_pow he hχ₀ (hχ.trans hwx.symm)
    ((hv _ hw).differentiableAt (hopen.mem_nhds hw)) (hCR _ hw) (hJsq _ hw) (hJ _ hw) (hB χ hχρ)
  rw [hwx] at h
  simpa using h

end TauCeti
