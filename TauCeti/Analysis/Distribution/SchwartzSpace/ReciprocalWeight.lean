/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import scripts.DocRoles

set_option doc.verso true

/-!
# Duality of Fourier-weighted $`L^2` norms with reciprocal weights

Let $`E` be a finite-dimensional real inner product space and $`F` a complex Hilbert space. A real
weight $`w` on the frequency side defines the norm

$`N_w(u) = \|w \mathcal{F} u\|_{L^2}`

on Schwartz functions $`u : E \to F`. The Sobolev norms are the case
$`w(\zeta) = (1 + \|\zeta\|^2)^{s/2}`, and other conventions for the frequency variable, such as the
angular frequency $`\xi = 2\pi \zeta`, only change the weight. This file proves that for *reciprocal
weights*, $`w'(\zeta) w(\zeta) = 1`, the norms $`N_w` and $`N_{w'}` are dual to each other for the
$`L^2` pairing $`\int \langle u, v \rangle` of Schwartz functions, with constant one, and deduces
that a formal adjoint satisfies the dual estimate with the same constant.

* *Pairing normalization.* By Plancherel's theorem with Mathlib's normalization of the Fourier
  transform,
  $`\int \langle u(x), v(x) \rangle \, dx = \int \langle w \mathcal{F} u, w' \mathcal{F} v \rangle \, d\zeta`
  ({forward}`SchwartzMap.integral_inner_eq_integral_inner_smul_fourier`).
* *Duality.* $`\left\| \int \langle u, v \rangle \right\| \le N_w(u) N_{w'}(v)`
  ({forward}`SchwartzMap.norm_integral_inner_le_of_mul_eq_one`), and the bound is attained: the
  Schwartz function $`u` with $`\mathcal{F} u = w'^2 \mathcal{F} v` has
  $`\int \langle u, v \rangle = N_{w'}(v)^2` and $`N_w(u) = N_{w'}(v)`
  ({forward}`SchwartzMap.exists_integral_inner_eq_and_eLpNorm_eq`). Hence $`N_{w'}(v) \le M` exactly
  when $`\left\| \int \langle u, v \rangle \right\| \le M N_w(u)` for every Schwartz $`u`
  ({forward}`SchwartzMap.eLpNorm_smul_fourier_le_iff_forall_norm_integral_inner_le`).
* *Transpose bound.* If $`A'` is a formal adjoint of $`A`,
  $`\int \langle A u, v \rangle = \int \langle u, A' v \rangle`, and
  $`N_{w_2}(A u) \le C N_{w_1}(u)` for every $`u`, then $`N_{w_1'}(A' v) \le C N_{w_2'}(v)` for
  every $`v`, for the reciprocal weights $`w_1'` and $`w_2'` and with the same constant $`C`
  ({forward}`SchwartzMap.eLpNorm_smul_fourier_le_of_integral_inner_eq`). No linearity or continuity
  of $`A` and $`A'` is used.

The constant is preserved because the dual norms are computed exactly, not up to equivalence.
Passing to another norm equivalent to $`N_w` changes the constant by the equivalence constants.

## References

* G. B. Folland, _Real Analysis: Modern Techniques and Their Applications_, 2nd ed., Wiley, 1999,
  §9.3 (the dual of $`H_s` is $`H_{-s}`).
* M. E. Taylor, _Partial Differential Equations I_, 2nd ed., Springer, 2011, Chapter 4, §1.
-/

public section

noncomputable section

open MeasureTheory FourierTransform
open scoped SchwartzMap InnerProductSpace

namespace SchwartzMap

variable {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

/-- *Pairing normalization.* For real Fourier weights with $`w'(\zeta) \cdot w(\zeta) = 1`, the
$`L^2` pairing of two Schwartz functions is the $`L^2` pairing of their weighted Fourier transforms
$`w \mathcal{F} u` and $`w' \mathcal{F} v`. -/
theorem integral_inner_eq_integral_inner_smul_fourier {w w' : E → ℝ}
    (hww' : ∀ ζ, w' ζ * w ζ = 1) (u v : 𝓢(E, F)) :
    ∫ x, ⟪u x, v x⟫_ℂ = ∫ ζ, ⟪(w ζ : ℂ) • 𝓕 u ζ, (w' ζ : ℂ) • 𝓕 v ζ⟫_ℂ := by
  rw [← integral_inner_fourier_fourier]
  congr 1
  funext ζ
  simp [inner_smul_left, inner_smul_right, ← mul_assoc, ← Complex.ofReal_mul, hww',
    -Complex.coe_smul]

omit [CompleteSpace F] in
/-- For a weight of temperate growth, the weighted $`L^2` norm $`\|w \mathcal{F} u\|_{L^2}` of a
Schwartz function is the $`L^2` norm of the Schwartz function $`w \mathcal{F} u`. -/
private theorem eLpNorm_smul_fourier_toReal_eq {w : E → ℝ}
    (hw : (fun ζ ↦ (w ζ : ℂ)).HasTemperateGrowth) (u : 𝓢(E, F)) :
    (eLpNorm (fun ζ ↦ (w ζ : ℂ) • 𝓕 u ζ) 2 volume).toReal =
      ‖(smulLeftCLM F (fun ζ ↦ (w ζ : ℂ)) (𝓕 u)).toLp 2‖ := by
  rw [norm_toLp, smulLeftCLM_apply hw]

/-- *Duality of reciprocal weights.* For real Fourier weights of temperate growth with
$`w'(\zeta) \cdot w(\zeta) = 1`,
$`\left\| \int \langle u, v \rangle \right\| \le \|w \mathcal{F} u\|_{L^2} \|w' \mathcal{F} v\|_{L^2}`
for Schwartz functions {lean}`u` and {lean}`v`. -/
theorem norm_integral_inner_le_of_mul_eq_one {w w' : E → ℝ}
    (hw : (fun ζ ↦ (w ζ : ℂ)).HasTemperateGrowth) (hw' : (fun ζ ↦ (w' ζ : ℂ)).HasTemperateGrowth)
    (hww' : ∀ ζ, w' ζ * w ζ = 1) (u v : 𝓢(E, F)) :
    ‖∫ x, ⟪u x, v x⟫_ℂ‖ ≤
      (eLpNorm (fun ζ ↦ (w ζ : ℂ) • 𝓕 u ζ) 2 volume).toReal *
        (eLpNorm (fun ζ ↦ (w' ζ : ℂ) • 𝓕 v ζ) 2 volume).toReal := by
  rw [eLpNorm_smul_fourier_toReal_eq hw, eLpNorm_smul_fourier_toReal_eq hw',
    integral_inner_eq_integral_inner_smul_fourier hww']
  refine le_of_eq_of_le ?_ (norm_inner_le_norm (𝕜 := ℂ) _ _)
  simp only [inner_toL2_toL2_eq _ _ volume, smulLeftCLM_apply_apply hw,
    smulLeftCLM_apply_apply hw']

/-- *The duality bound is attained.* For real Fourier weights with $`w'(\zeta) \cdot w(\zeta) = 1`
and {lean}`w'` of temperate growth, every Schwartz function {lean}`v` has a partner $`u`, the
Schwartz function with $`\mathcal{F} u = w'^2 \mathcal{F} v`, such that
$`\int \langle u, v \rangle = \|w' \mathcal{F} v\|^2_{L^2}` and
$`\|w \mathcal{F} u\|_{L^2} = \|w' \mathcal{F} v\|_{L^2}`. -/
theorem exists_integral_inner_eq_and_eLpNorm_eq {w w' : E → ℝ}
    (hw' : (fun ζ ↦ (w' ζ : ℂ)).HasTemperateGrowth) (hww' : ∀ ζ, w' ζ * w ζ = 1)
    (v : 𝓢(E, F)) :
    ∃ u : 𝓢(E, F),
      ∫ x, ⟪u x, v x⟫_ℂ = (((eLpNorm (fun ζ ↦ (w' ζ : ℂ) • 𝓕 v ζ) 2 volume).toReal ^ 2 : ℝ) : ℂ) ∧
        (eLpNorm (fun ζ ↦ (w ζ : ℂ) • 𝓕 u ζ) 2 volume).toReal =
          (eLpNorm (fun ζ ↦ (w' ζ : ℂ) • 𝓕 v ζ) 2 volume).toReal := by
  set b := smulLeftCLM F (fun ζ ↦ (w' ζ : ℂ)) (𝓕 v)
  refine ⟨𝓕⁻ (smulLeftCLM F (fun ζ ↦ (w' ζ : ℂ)) b), ?_⟩
  -- The weighted Fourier transform of the partner is `w' 𝓕 v`, since `w' w = 1`.
  have hu (ζ : E) : (w ζ : ℂ) • 𝓕 (𝓕⁻ (smulLeftCLM F (fun ζ ↦ (w' ζ : ℂ)) b)) ζ = b ζ := by
    rw [fourier_fourierInv_eq, smulLeftCLM_apply_apply hw']
    simp [smul_smul, mul_comm (w ζ), hww']
  have hb (ζ : E) : (w' ζ : ℂ) • 𝓕 v ζ = b ζ := (smulLeftCLM_apply_apply hw' _ ζ).symm
  refine ⟨?_, by simp only [hu, hb]⟩
  simp_rw [integral_inner_eq_integral_inner_smul_fourier hww', hu, hb]
  rw [← inner_toL2_toL2_eq b b volume, inner_self_eq_norm_sq_to_K, norm_toLp, Complex.ofReal_pow]
  -- The two sides differ only by the eta-expansion `fun ζ ↦ b ζ` of `b`.
  rfl

/-- *A bound on the dual norm.* For real Fourier weights with $`w'(\zeta) \cdot w(\zeta) = 1`,
{lean}`w'` of temperate growth and $`M \ge 0`, if
$`\left\| \int \langle u, v \rangle \right\| \le M \|w \mathcal{F} u\|_{L^2}` for every Schwartz
function $`u`, then $`\|w' \mathcal{F} v\|_{L^2} \le M`. -/
theorem eLpNorm_smul_fourier_le_of_forall_norm_integral_inner_le {w w' : E → ℝ}
    (hw' : (fun ζ ↦ (w' ζ : ℂ)).HasTemperateGrowth) (hww' : ∀ ζ, w' ζ * w ζ = 1) {M : ℝ}
    (hM : 0 ≤ M) {v : 𝓢(E, F)}
    (h : ∀ u : 𝓢(E, F),
      ‖∫ x, ⟪u x, v x⟫_ℂ‖ ≤ M * (eLpNorm (fun ζ ↦ (w ζ : ℂ) • 𝓕 u ζ) 2 volume).toReal) :
    (eLpNorm (fun ζ ↦ (w' ζ : ℂ) • 𝓕 v ζ) 2 volume).toReal ≤ M := by
  obtain ⟨u, hu, hnorm⟩ := exists_integral_inner_eq_and_eLpNorm_eq hw' hww' v
  have huv := h u
  rw [hu, hnorm, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at huv
  -- `N ^ 2 ≤ M N` with `N, M ≥ 0` forces `N ≤ M`.
  nlinarith [ENNReal.toReal_nonneg (a := eLpNorm (fun ζ ↦ (w' ζ : ℂ) • 𝓕 v ζ) 2 volume)]

/-- *The dual norm of a weighted $`L^2` norm.* For real Fourier weights of temperate growth with
$`w'(\zeta) \cdot w(\zeta) = 1` and $`M \ge 0`, a Schwartz function {lean}`v` satisfies
$`\|w' \mathcal{F} v\|_{L^2} \le M` exactly when
$`\left\| \int \langle u, v \rangle \right\| \le M \|w \mathcal{F} u\|_{L^2}` for every Schwartz
function $`u`. -/
theorem eLpNorm_smul_fourier_le_iff_forall_norm_integral_inner_le {w w' : E → ℝ}
    (hw : (fun ζ ↦ (w ζ : ℂ)).HasTemperateGrowth) (hw' : (fun ζ ↦ (w' ζ : ℂ)).HasTemperateGrowth)
    (hww' : ∀ ζ, w' ζ * w ζ = 1) {M : ℝ} (hM : 0 ≤ M) (v : 𝓢(E, F)) :
    (eLpNorm (fun ζ ↦ (w' ζ : ℂ) • 𝓕 v ζ) 2 volume).toReal ≤ M ↔
      ∀ u : 𝓢(E, F),
        ‖∫ x, ⟪u x, v x⟫_ℂ‖ ≤ M * (eLpNorm (fun ζ ↦ (w ζ : ℂ) • 𝓕 u ζ) 2 volume).toReal := by
  refine ⟨fun h u ↦ (norm_integral_inner_le_of_mul_eq_one hw hw' hww' u v).trans ?_,
    eLpNorm_smul_fourier_le_of_forall_norm_integral_inner_le hw' hww' hM⟩
  rw [mul_comm M]
  exact mul_le_mul_of_nonneg_left h ENNReal.toReal_nonneg

/-- *Transpose bound with the same constant.* Let $`(w_1, w_1')` and $`(w_2, w_2')` be pairs of real
Fourier weights with $`w_1' \zeta \cdot w_1(\zeta) = 1` and $`w_2' \zeta \cdot w_2(\zeta) = 1`, and
let {lean}`A'` be a formal adjoint of {lean}`A` for the $`L^2` pairing of Schwartz functions. If
$`\|w_2 \mathcal{F} (A u)\|_{L^2} \le C \|w_1 \mathcal{F} u\|_{L^2}` for every $`u`, then
$`\|w_1' \mathcal{F} (A' v)\|_{L^2} \le C \|w_2' \mathcal{F} v\|_{L^2}` for every {lean}`v`. -/
theorem eLpNorm_smul_fourier_le_of_integral_inner_eq {w₁ w₁' w₂ w₂' : E → ℝ}
    (hw₁' : (fun ζ ↦ (w₁' ζ : ℂ)).HasTemperateGrowth) (hww₁ : ∀ ζ, w₁' ζ * w₁ ζ = 1)
    (hw₂ : (fun ζ ↦ (w₂ ζ : ℂ)).HasTemperateGrowth)
    (hw₂' : (fun ζ ↦ (w₂' ζ : ℂ)).HasTemperateGrowth) (hww₂ : ∀ ζ, w₂' ζ * w₂ ζ = 1)
    {A : 𝓢(E, F) → 𝓢(E, G)} {A' : 𝓢(E, G) → 𝓢(E, F)}
    (hA : ∀ u v, ∫ x, ⟪A u x, v x⟫_ℂ = ∫ x, ⟪u x, A' v x⟫_ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hAC : ∀ u, (eLpNorm (fun ζ ↦ (w₂ ζ : ℂ) • 𝓕 (A u) ζ) 2 volume).toReal ≤
      C * (eLpNorm (fun ζ ↦ (w₁ ζ : ℂ) • 𝓕 u ζ) 2 volume).toReal) (v : 𝓢(E, G)) :
    (eLpNorm (fun ζ ↦ (w₁' ζ : ℂ) • 𝓕 (A' v) ζ) 2 volume).toReal ≤
      C * (eLpNorm (fun ζ ↦ (w₂' ζ : ℂ) • 𝓕 v ζ) 2 volume).toReal := by
  -- By duality it suffices to bound `‖∫ ⟪u, A' v⟫‖ = ‖∫ ⟪A u, v⟫‖`.
  refine eLpNorm_smul_fourier_le_of_forall_norm_integral_inner_le hw₁' hww₁
    (mul_nonneg hC ENNReal.toReal_nonneg) fun u ↦ ?_
  rw [← hA, mul_right_comm]
  exact (norm_integral_inner_le_of_mul_eq_one hw₂ hw₂' hww₂ (A u) v).trans
    (mul_le_mul_of_nonneg_right (hAC u) ENNReal.toReal_nonneg)

end SchwartzMap
