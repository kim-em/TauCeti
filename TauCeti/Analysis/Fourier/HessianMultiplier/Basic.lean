/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
public import TauCeti.Analysis.Fourier.L2Multiplier.Basic
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompContinuousLinearEquiv
import TauCeti.Analysis.Calculus.IteratedFDeriv.Homogeneous
import scripts.DocRoles

set_option doc.verso true

/-!
# Second derivatives as a Fourier multiplier of the Laplacian

On the Fourier side, $`\partial_v \partial_w` is multiplication by
$`-(2\pi)^2 \langle \xi, v \rangle \langle \xi, w \rangle` and the Laplacian $`\Delta` is
multiplication by $`-(2\pi)^2 \|\xi\|^2`. The operator $`\partial_v \partial_w \Delta^{-1}` is
therefore the Fourier multiplier with symbol

$`m_{v,w}(\xi) = \langle \xi, v \rangle \langle \xi, w \rangle / \|\xi\|^2`
({forward}`TauCeti.hessianSymbol`),

which is bounded by $`\|v\| \|w\|` but, for nonzero $`v` and $`w`, not continuous at the origin. It
lies in $`L^{\infty}` ({forward}`TauCeti.hessianSymbolLp`), so the $`L^2` multiplier
{name}`MeasureTheory.Lp.fourierMultiplierCLM` defines $`T_{m_{v,w}}` as a bounded operator on
$`L^2(E, F)`, and for every Schwartz function $`u`

$`\partial_v \partial_w u = T_{m_{v,w}}(\Delta u)` in $`L^2`
({forward}`SchwartzMap.toLp_lineDerivOp_lineDerivOp_eq_fourierMultiplierCLM`).

In particular $`\|\partial_v \partial_w u\|_{L^2} \le \|v\| \|w\| \|\Delta u\|_{L^2}`.

Away from the origin the symbol is smooth ({forward}`TauCeti.contDiffOn_hessianSymbol`) and
homogeneous of degree $`0` ({forward}`TauCeti.hessianSymbol_smul`), so it satisfies Mihlin's
condition. The bound holds uniformly in $`v`, $`w` and in a linear change of variables $`e`
({forward}`TauCeti.exists_norm_iteratedFDeriv_hessianSymbol_comp_le`); the symbols
$`\langle \xi, v \rangle \langle \xi, w \rangle / \xi^T A \xi` of constant-coefficient elliptic
operators are of this form.

This realizes $`D^2 \Delta^{-1}` as an $`L^2`-bounded operator, which is the starting point of the
Calderón–Zygmund theory: combined with the standard bounds on its kernel, the Hessian of the
Newtonian kernel, that theory upgrades the $`L^2` bound to
$`\|\partial_v \partial_w u\|_{L^p} \le C \|\Delta u\|_{L^p}` for $`1 < p < \infty`.

## Main declarations

* {forward}`TauCeti.hessianSymbol`: the symbol
  $`\xi \mapsto \langle \xi, v \rangle \langle \xi, w \rangle / \|\xi\|^2` of
  $`\partial_v \partial_w \Delta^{-1}`, with the bound {forward}`TauCeti.norm_hessianSymbol_le`.
* {forward}`TauCeti.exists_norm_iteratedFDeriv_hessianSymbol_comp_le`: Mihlin's condition for
  $`m_{v,w} \circ e`, uniformly in $`v`, $`w` and the linear automorphism $`e`.
* {forward}`TauCeti.hessianSymbolLp`: the same symbol as an element of $`L^{\infty}`.
* {forward}`SchwartzMap.fourier_lineDerivOp_lineDerivOp_apply_eq_hessianSymbol_smul`: pointwise on
  the Fourier side, $`\mathcal{F}(\partial_v \partial_w u) = m_{v,w} \cdot \mathcal{F}(\Delta u)`.
* {forward}`SchwartzMap.toLp_lineDerivOp_lineDerivOp_eq_fourierMultiplierCLM`:
  $`\partial_v \partial_w u = T_{m_{v,w}}(\Delta u)` in $`L^2`.
* {forward}`SchwartzMap.norm_toLp_lineDerivOp_lineDerivOp_le`:
  $`\|\partial_v \partial_w u\|_{L^2} \le \|v\| \|w\| \|\Delta u\|_{L^2}`.

## References

* E. M. Stein, _Singular Integrals and Differentiability Properties of Functions_, Chapter III,
  §1.
* D. Gilbarg, N. S. Trudinger, _Elliptic Partial Differential Equations of Second Order_,
  Section 9.4.
-/

public section

noncomputable section

open scoped ENNReal NNReal FourierTransform SchwartzMap RealInnerProductSpace Real Laplacian
  LineDeriv ContDiff
open FourierTransform MeasureTheory

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The symbol $`\xi \mapsto \langle \xi, v \rangle \langle \xi, w \rangle / \|\xi\|^2` of the
operator $`\partial_v \partial_w \Delta^{-1}`. At the origin it takes the value $`0`. -/
def hessianSymbol (v w : E) (ξ : E) : ℂ :=
  ((⟪ξ, v⟫ * ⟪ξ, w⟫ / ‖ξ‖ ^ 2 : ℝ) : ℂ)

theorem hessianSymbol_apply (v w ξ : E) :
    hessianSymbol v w ξ = ((⟪ξ, v⟫ * ⟪ξ, w⟫ / ‖ξ‖ ^ 2 : ℝ) : ℂ) := (rfl)

/-- Multiplying the symbol of $`\partial_v \partial_w \Delta^{-1}` by the symbol $`\|\xi\|^2` of
$`-(2\pi)^{-2} \Delta` gives the symbol $`\langle \xi, v \rangle \langle \xi, w \rangle` of
$`-(2\pi)^{-2} \partial_v \partial_w`, at every point including the origin. -/
theorem hessianSymbol_mul_norm_sq (v w ξ : E) :
    hessianSymbol v w ξ * ((‖ξ‖ ^ 2 : ℝ) : ℂ) = ((⟪ξ, v⟫ * ⟪ξ, w⟫ : ℝ) : ℂ) := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp [hessianSymbol]
  · rw [hessianSymbol, ← Complex.ofReal_mul, div_mul_cancel₀ _ (by positivity)]

/-- The symbol of $`\partial_v \partial_w \Delta^{-1}` is bounded by $`\|v\| \|w\|`, by the
Cauchy–Schwarz inequality. -/
theorem norm_hessianSymbol_le (v w ξ : E) : ‖hessianSymbol v w ξ‖ ≤ ‖v‖ * ‖w‖ := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simpa [hessianSymbol] using by positivity
  rw [hessianSymbol, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_mul,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ ‖ξ‖ ^ 2), div_le_iff₀ (by positivity)]
  calc |⟪ξ, v⟫| * |⟪ξ, w⟫| ≤ (‖ξ‖ * ‖v‖) * (‖ξ‖ * ‖w‖) := by
        gcongr <;> exact abs_real_inner_le_norm _ _
    _ = ‖v‖ * ‖w‖ * ‖ξ‖ ^ 2 := by ring

/-- For an orthonormal basis $`e_j`, the symbols of $`\partial_j \partial_j \Delta^{-1}` sum to $`1`
away from the origin: the trace of $`D^2 \Delta^{-1}` is the identity. -/
theorem sum_hessianSymbol_self {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) {ξ : E}
    (hξ : ξ ≠ 0) : ∑ i, hessianSymbol (b i) (b i) ξ = 1 := by
  simp_rw [hessianSymbol_apply, ← sq]
  rw [← Complex.ofReal_sum, ← Finset.sum_div, b.sum_sq_inner_left,
    div_self (pow_ne_zero 2 (norm_ne_zero_iff.2 hξ)), Complex.ofReal_one]

/-- The symbol of $`\partial_v \partial_w \Delta^{-1}` is smooth away from the origin. -/
theorem contDiffOn_hessianSymbol (v w : E) : ContDiffOn ℝ ∞ (hessianSymbol v w) {0}ᶜ := by
  have h : ContDiffOn ℝ ∞ (fun ξ : E => ⟪ξ, v⟫ * ⟪ξ, w⟫ / ‖ξ‖ ^ 2) {0}ᶜ :=
    ((contDiff_id.inner ℝ contDiff_const).mul (contDiff_id.inner ℝ contDiff_const)).contDiffOn.div
      (contDiff_norm_sq ℝ).contDiffOn fun ξ hξ => by
        simpa using Set.mem_compl_singleton_iff.1 hξ
  exact Complex.ofRealCLM.contDiff.comp_contDiffOn h

/-- The symbol of $`\partial_v \partial_w \Delta^{-1}` is homogeneous of degree $`0`. -/
theorem hessianSymbol_smul (v w : E) {t : ℝ} (ht : t ≠ 0) (ξ : E) :
    hessianSymbol v w (t • ξ) = hessianSymbol v w ξ := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · rw [smul_zero]
  have hξ' : ‖ξ‖ ≠ 0 := norm_ne_zero_iff.2 hξ
  simp only [hessianSymbol, real_inner_smul_left, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  congr 1
  field_simp

/-- The orthogonal projection $`a \mapsto (\langle \eta, a \rangle / \|\eta\|^2) \eta` onto the line
through {lean}`η`, and $`0` for $`\eta = 0`. The Hessian symbols are its matrix coefficients,
$`m_{v,w}(\eta) = \langle w, P_\eta v \rangle`, so it carries all of them at once. -/
private def lineProj (η : E) : E →L[ℝ] E :=
  ((‖η‖ ^ 2)⁻¹ • innerSL ℝ η).smulRight η

private theorem hessianSymbol_eq_inner_lineProj (v w η : E) :
    hessianSymbol v w η = ((⟪w, lineProj η v⟫ : ℝ) : ℂ) := by
  simp [hessianSymbol, lineProj, inner_smul_right, real_inner_comm w η, div_eq_inv_mul, mul_assoc]

private theorem contDiffOn_lineProj : ContDiffOn ℝ ∞ (lineProj (E := E)) {0}ᶜ := by
  have h₂ : ContDiffOn ℝ ∞ (fun η : E => (‖η‖ ^ 2)⁻¹) {0}ᶜ :=
    (contDiff_norm_sq ℝ).contDiffOn.inv fun η hη => by
      simpa using Set.mem_compl_singleton_iff.1 hη
  exact (h₂.smul (innerSL ℝ (E := E)).contDiff.contDiffOn).smulRight contDiffOn_id

private theorem lineProj_smul {t : ℝ} (ht : 0 < t) (η : E) :
    lineProj (t • η) = lineProj η := by
  rcases eq_or_ne η 0 with rfl | hη
  · rw [smul_zero]
  ext a
  have hη' : ‖η‖ ≠ 0 := norm_ne_zero_iff.2 hη
  simp only [lineProj, ContinuousLinearMap.smulRight_apply, smul_apply,
    innerSL_apply_apply, inner_smul_left, norm_smul, Real.norm_of_nonneg ht.le,
    RCLike.conj_to_real, smul_smul, smul_eq_mul]
  congr 1
  field_simp

/-- *Mihlin's condition for the symbols of $`\partial_v \partial_w \Delta^{-1}`, uniformly.* For
every order {lean}`N` there is a constant $`A_0` such that, for every linear automorphism $`e` with
$`c \|\xi\| \le \|e \xi\|`, $`c > 0`, the symbol
$`\xi \mapsto \langle e \xi, v \rangle \langle e \xi, w \rangle / \|e \xi\|^2` satisfies Mihlin's
condition of order {lean}`N` with constant $`A_0 \|v\| \|w\| (\|e\| / c)^k` in order $`k`. The
constant $`A_0` depends neither on $`e` nor on $`v, w`. -/
theorem exists_norm_iteratedFDeriv_hessianSymbol_comp_le [FiniteDimensional ℝ E] (N : ℕ) :
    ∃ A₀ : ℝ≥0, ∀ (e : E ≃L[ℝ] E) (v w : E) {c : ℝ}, 0 < c → (∀ ξ, c * ‖ξ‖ ≤ ‖e ξ‖) →
      ∀ k ≤ N, ∀ ξ : E, ξ ≠ 0 →
        ‖iteratedFDeriv ℝ k (hessianSymbol v w ∘ e) ξ‖ ≤
          A₀ * ‖v‖ * ‖w‖ * (‖(e : E →L[ℝ] E)‖ / c) ^ k / ‖ξ‖ ^ k := by
  obtain ⟨A₀, hA₀⟩ := exists_norm_iteratedFDeriv_le_div_pow_of_smul_eq (N := N)
    ((contDiffOn_lineProj (E := E)).of_le (by exact_mod_cast le_top))
    fun t ht ξ => lineProj_smul ht ξ
  refine ⟨A₀, fun e v w c hc he k hk ξ hξ => ?_⟩
  -- Evaluation `β ↦ ⟪w, β v⟫` followed by the inclusion `ℝ → ℂ`, of norm at most `‖v‖ ‖w‖`.
  set L : (E →L[ℝ] E) →L[ℝ] ℂ := Complex.ofRealCLM.comp
    ((innerSL ℝ w).comp (ContinuousLinearMap.apply ℝ E v))
  have hL : ‖L‖ ≤ ‖v‖ * ‖w‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun β => ?_
    simp only [L, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
      Complex.ofRealCLM_apply, Complex.norm_real, innerSL_apply_apply, Real.norm_eq_abs]
    calc |⟪w, β v⟫| ≤ ‖w‖ * ‖β v‖ := abs_real_inner_le_norm w (β v)
      _ ≤ ‖w‖ * (‖β‖ * ‖v‖) := by gcongr; exact β.le_opNorm v
      _ = ‖v‖ * ‖w‖ * ‖β‖ := by ring
  have heξ : e ξ ≠ 0 := (map_ne_zero_iff e e.injective).2 hξ
  have hg : ContDiffAt ℝ ∞ (lineProj ∘ e) ξ :=
    ((contDiffOn_lineProj (E := E)).contDiffAt
      (isOpen_compl_singleton.mem_nhds (Set.mem_compl_singleton_iff.2 heξ))).comp ξ
        e.contDiff.contDiffAt
  have hcomp : hessianSymbol v w ∘ e = L ∘ (lineProj ∘ e) := by
    ext ξ
    simp [L, hessianSymbol_eq_inner_lineProj]
  rw [hcomp]
  calc ‖iteratedFDeriv ℝ k (L ∘ (lineProj ∘ e)) ξ‖
      ≤ ‖L‖ * ‖iteratedFDeriv ℝ k (lineProj ∘ e) ξ‖ :=
        L.norm_iteratedFDeriv_comp_left hg (by exact_mod_cast le_top)
    _ ≤ (‖v‖ * ‖w‖) * (‖iteratedFDeriv ℝ k lineProj (e ξ)‖ *
          ‖(e : E →L[ℝ] E)‖ ^ k) := by
        gcongr
        exact (e.norm_iteratedFDeriv_comp_right_le lineProj ξ k).trans_eq (mul_comm _ _)
    _ ≤ (‖v‖ * ‖w‖) * (A₀ / (c * ‖ξ‖) ^ k * ‖(e : E →L[ℝ] E)‖ ^ k) := by
        gcongr
        exact (hA₀ k hk (e ξ) heξ).trans (by gcongr; exact he ξ)
    _ = A₀ * ‖v‖ * ‖w‖ * (‖(e : E →L[ℝ] E)‖ / c) ^ k / ‖ξ‖ ^ k := by
        rw [div_pow, mul_pow]
        field_simp

variable [MeasurableSpace E]

@[fun_prop]
theorem measurable_hessianSymbol [OpensMeasurableSpace E] (v w : E) :
    Measurable (hessianSymbol v w) := by
  unfold hessianSymbol
  fun_prop

/-- The symbol of $`\partial_v \partial_w \Delta^{-1}` is essentially bounded for every measure. -/
theorem memLp_hessianSymbol [OpensMeasurableSpace E] (v w : E) (μ : Measure E) :
    MemLp (hessianSymbol v w) ∞ μ :=
  memLp_top_of_bound (measurable_hessianSymbol v w).aestronglyMeasurable _
    (.of_forall (norm_hessianSymbol_le v w))

variable [BorelSpace E] [FiniteDimensional ℝ E]

/-- The symbol $`\xi \mapsto \langle \xi, v \rangle \langle \xi, w \rangle / \|\xi\|^2` of
$`\partial_v \partial_w \Delta^{-1}`, as an element of $`L^{\infty}`. -/
def hessianSymbolLp (v w : E) : Lp ℂ ∞ (volume : Measure E) :=
  (memLp_hessianSymbol v w volume).toLp _

theorem coeFn_hessianSymbolLp (v w : E) : hessianSymbolLp v w =ᵐ[volume] hessianSymbol v w :=
  (memLp_hessianSymbol v w volume).coeFn_toLp

/-- The Hessian symbol is real, hence fixed by complex conjugation. -/
@[simp]
theorem star_hessianSymbolLp (v w : E) : star (hessianSymbolLp v w) = hessianSymbolLp v w := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_star (hessianSymbolLp v w), coeFn_hessianSymbolLp v w]
    with ξ hstar hξ
  rw [hstar]
  calc
    star ((hessianSymbolLp v w : E → ℂ) ξ) = star (hessianSymbol v w ξ) := congrArg star hξ
    _ = hessianSymbol v w ξ := by simp [hessianSymbol]
    _ = (hessianSymbolLp v w : E → ℂ) ξ := hξ.symm

/-- The $`L^{\infty}` norm of the symbol of $`\partial_v \partial_w \Delta^{-1}` is at most
$`\|v\| \|w\|`. -/
theorem norm_hessianSymbolLp_le (v w : E) : ‖hessianSymbolLp v w‖ ≤ ‖v‖ * ‖w‖ := by
  refine Lp.norm_le_of_ae_bound_top (by positivity) ?_
  filter_upwards [coeFn_hessianSymbolLp v w] with ξ hξ
  rw [hξ]
  exact norm_hessianSymbol_le v w ξ

end TauCeti

namespace SchwartzMap

open TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F]

/-- On the Fourier side, the second directional derivative $`\partial_v \partial_w u` of a Schwartz
function is the symbol $`\langle \xi, v \rangle \langle \xi, w \rangle / \|\xi\|^2` times the
Fourier transform of {lean}`Δ u`. -/
theorem fourier_lineDerivOp_lineDerivOp_apply_eq_hessianSymbol_smul [NormedSpace ℂ F]
    (u : 𝓢(E, F)) (v w ξ : E) :
    𝓕 (∂_{v} (∂_{w} u)) ξ = hessianSymbol v w ξ • 𝓕 (Δ u) ξ := by
  rw [fourier_lineDerivOp_lineDerivOp_apply, fourier_laplacian_apply,
    RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul]
  congr 1
  have := hessianSymbol_mul_norm_sq v w ξ
  push_cast at this ⊢
  linear_combination ((2 * π) ^ 2 : ℂ) * this

variable [InnerProductSpace ℂ F] [CompleteSpace F]

/-- In $`L^2`, the second directional derivative $`\partial_v \partial_w u` of a Schwartz function
is the Fourier multiplier with symbol $`\langle \xi, v \rangle \langle \xi, w \rangle / \|\xi\|^2`
applied to {lean}`Δ u`: on Schwartz functions, $`\partial_v \partial_w = T_{m_{v,w}} \circ \Delta`.
-/
theorem toLp_lineDerivOp_lineDerivOp_eq_fourierMultiplierCLM (u : 𝓢(E, F)) (v w : E) :
    (∂_{v} (∂_{w} u)).toLp 2 =
      Lp.fourierMultiplierCLM F (hessianSymbolLp v w) ((Δ u).toLp 2) :=
  toLp_eq_fourierMultiplierCLM_of_fourier_eq_smul _ (coeFn_hessianSymbolLp v w)
    (fourier_lineDerivOp_lineDerivOp_apply_eq_hessianSymbol_smul u v w)

/-- The Laplacian bounds every second directional derivative in $`L^2`:
$`\|\partial_v \partial_w u\|_{L^2} \le \|v\| \|w\| \|\Delta u\|_{L^2}` for a Schwartz function
{lean}`u`. -/
theorem norm_toLp_lineDerivOp_lineDerivOp_le (u : 𝓢(E, F)) (v w : E) :
    ‖(∂_{v} (∂_{w} u)).toLp 2‖ ≤ ‖v‖ * ‖w‖ * ‖(Δ u).toLp 2‖ := by
  rw [toLp_lineDerivOp_lineDerivOp_eq_fourierMultiplierCLM]
  exact (Lp.norm_fourierMultiplierCLM_apply_le _ _).trans
    (mul_le_mul_of_nonneg_right (norm_hessianSymbolLp_le v w) (norm_nonneg _))

end SchwartzMap
