/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.TemperedDistribution.HomogeneousLittlewoodPaley
public import TauCeti.Analysis.Distribution.TemperedDistribution.LittlewoodPaley
public import TauCeti.Analysis.Fourier.FourierCharDeriv
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Distribution.TemperedDistribution.FourierMultiplier
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Distribution.TemperedDistribution.SmulLeft
import scripts.DocRoles

set_option doc.verso true

/-!
# Plane waves and their Littlewood–Paley blocks

For a frequency $`\xi` in a finite-dimensional real inner product space $`E`, the *plane wave*
$`e_{\xi}(x) = \mathbf{e}(\langle x, \xi \rangle) = \exp(2\pi i \langle x, \xi \rangle)` is a smooth
function of temperate growth, and as a tempered distribution it is the inverse Fourier transform of
the Dirac mass at $`\xi` ({forward}`TemperedDistribution.fourierInv_delta`). Its spectrum is the
single point $`\xi`, so it is the basic example on which the dyadic decomposition can be computed
exactly.

* Every Fourier multiplier acts on $`e_{\xi}` by its value at $`\xi`; in particular the
  Littlewood–Paley blocks are $`\Delta_j e_{\xi} = \psi_j(\xi) e_{\xi}`
  ({name}`TemperedDistribution.littlewoodPaleyBlock_fourierInv_delta` in
  {module}`TauCeti.Analysis.Distribution.TemperedDistribution.LittlewoodPaley`). If
  $`2^j \operatorname{rOut}(\varphi) \le \|\xi\| \le 2^{j+1} \operatorname{rIn}(\varphi)`, the plane
  wave is its own block of index $`j + 1` and all its other blocks vanish
  ({forward}`TemperedDistribution.littlewoodPaleyBlock_fourierInv_delta_of_le_norm_of_norm_le`); for
  the bump with $`\operatorname{rIn}(\varphi) = 1` and $`\operatorname{rOut}(\varphi) = 2` this is
  the frequency $`\|\xi\| = 2^{j+1}`. The index is that of the piece
  $`\psi_{j+1} = \varphi (2^{-(j+1)} \cdot) - \varphi (2^{-j} \cdot)` of the convention here, which
  is supported in the annulus
  $`2^j \operatorname{rIn}(\varphi) \le \|\xi\| \le 2^{j+1} \operatorname{rOut}(\varphi)`. If
  $`\|\xi\| \le \operatorname{rIn}(\varphi)`, the plane wave is its own low-frequency block
  $`\Delta_0` and has no other block
  ({name}`TemperedDistribution.littlewoodPaleyBlock_fourierInv_delta_of_norm_le` in
  {module}`TauCeti.Analysis.Distribution.TemperedDistribution.LittlewoodPaley`). For $`\xi = 0` this
  is the constant function $`1`, which is the distribution
  {name}`MeasureTheory.Measure.toTemperedDistribution` of {name}`MeasureTheory.volume`
  ({name}`TemperedDistribution.fourierInv_delta_zero` in
  {module}`TauCeti.Analysis.Distribution.TemperedDistribution.FourierMultiplier`): $`\Delta_0 1 = 1`
  and $`\Delta_j 1 = 0` for $`j \ge 1`
  ({name}`TemperedDistribution.littlewoodPaleyBlock_toTemperedDistribution_volume` in
  {module}`TauCeti.Analysis.Distribution.TemperedDistribution.LittlewoodPaley`), while all its
  homogeneous blocks vanish
  ({forward}`TemperedDistribution.homogeneousLittlewoodPaleyBlock_toTemperedDistribution_volume`).
* Differentiation multiplies $`e_{\xi}` by its frequency,
  $`\partial_m e_{\xi} = 2\pi i \langle \xi, m \rangle e_{\xi}`
  ({forward}`TemperedDistribution.lineDerivOp_fourierInv_delta`). Since $`|e_{\xi}| = 1`, the plane
  wave of frequency $`\|\xi\| = R` in the direction $`m = \xi / R` has
  $`\|\partial_m e_{\xi}\|_{\infty} = 2\pi R \|e_{\xi}\|_{\infty}`, while its spectrum lies in the
  closed ball of radius $`R`. Hence the constant in Bernstein's inequality
  $`\|\partial_m f\|_{\infty} \le C R \|m\| \|f\|_{\infty}` for functions with spectrum in the ball
  of radius $`R`
  ({name (scope := "TauCeti.Analysis.Distribution.TemperedDistribution.Bernstein")}`TauCeti.exists_lineDerivOp_eq_and_norm_le_of_isVanishingOn_fourier`)
  is at least $`2\pi` ({forward}`TauCeti.two_mul_pi_le_of_forall_lineDerivOp_eq_and_norm_le`).
* Derivatives of every order act in the same way,
  $`\partial_{m_1} \cdots \partial_{m_k} e_{\xi} = \left(\prod_i 2\pi i \langle \xi, m_i \rangle\right) e_{\xi}`
  ({forward}`TemperedDistribution.iteratedLineDerivOp_fourierInv_delta`). For an orthonormal basis
  $`b` and $`\xi = R b_j`, the spectrum $`\{\xi\}` lies in every annulus $`R \le \|\xi\| \le B R`
  with $`1 \le B`, the only nonzero derivative of order $`k` along $`b` is
  $`\partial_{b_j}^k e_{\xi} = (2\pi i R)^k e_{\xi}`, and so
  $`\|e_{\xi}\|_{\infty} = (2\pi R)^{-k} \sum_i \|\partial_{b_{i_1}} \cdots \partial_{b_{i_k}} e_{\xi}\|_{\infty}`.
  Hence the constant $`C` in the reverse Bernstein inequality
  $`\|f\|_{\infty} \le (C / R)^k \sum_i \|\partial_{b_{i_1}} \cdots \partial_{b_{i_k}} f\|_{\infty}`
  on that annulus
  ({name (scope := "TauCeti.Analysis.Distribution.TemperedDistribution.Bernstein")}`OrthonormalBasis.exists_norm_le_div_pow_mul_sum_norm_of_iteratedLineDerivOp_eq`)
  is at least $`(2\pi)^{-1}`, for one derivative
  ({forward}`OrthonormalBasis.inv_two_mul_pi_le_of_forall_norm_le_div_mul_sum_norm`) and for every
  order $`k \ge 1`
  ({forward}`OrthonormalBasis.inv_two_mul_pi_le_of_forall_norm_le_div_pow_mul_sum_norm`): on a plane
  wave the reverse inequality is an equality up to the factor $`2\pi`.

## Main declarations

* {forward}`TemperedDistribution.fourierInv_delta`: the inverse Fourier transform of $`\delta_{\xi}`
  is the plane wave $`e_{\xi}`.
* {forward}`TemperedDistribution.fourierInv_delta_ne_zero`: the plane wave
  $`\mathcal{F}^- \delta_{\xi}` is nonzero.
* {forward}`TemperedDistribution.littlewoodPaleyBlock_fourierInv_delta_of_le_norm_of_norm_le`: a
  plane wave of dyadic frequency
  $`2^j \operatorname{rOut}(\varphi) \le \|\xi\| \le 2^{j+1} \operatorname{rIn}(\varphi)` is its own
  block $`\Delta_{j+1}`.
* {forward}`TemperedDistribution.homogeneousLittlewoodPaleyBlock_toTemperedDistribution_volume`: the
  homogeneous blocks of the constant $`1` vanish.
* {forward}`TemperedDistribution.isVanishingOn_fourier_fourierInv_delta`: the spectrum of
  $`\mathcal{F}^- \delta_{\xi}` is contained in $`\{\xi\}`.
* {forward}`TemperedDistribution.homogeneousLittlewoodPaleyBlock_fourierInv_delta`: the homogeneous
  blocks $`P_j e_{\xi} = \psi_j(\xi) e_{\xi}`, $`j \in \mathbb{Z}`, and
  {forward}`TemperedDistribution.homogeneousLittlewoodPaleyBlock_fourierInv_delta_of_le_norm_of_norm_le`:
  a plane wave with
  $`2^{j-1} \operatorname{rOut}(\varphi) \le \|\xi\| \le 2^j \operatorname{rIn}(\varphi)` is its own
  homogeneous block $`P_j`.
* {forward}`TemperedDistribution.lineDerivOp_fourierInv_delta`,
  {forward}`TemperedDistribution.iteratedLineDerivOp_fourierInv_delta`: the derivatives of a plane
  wave.
* {forward}`TemperedDistribution.smulLeftCLM_fourierChar_inner_fourierInv_delta`: modulation by
  $`e_{\xi}` maps the plane wave $`e_{\eta}` to $`e_{\xi + \eta}`.
* {forward}`TauCeti.two_mul_pi_le_of_forall_lineDerivOp_eq_and_norm_le`: the constant of Bernstein's
  inequality for one derivative in $`L^{\infty}` is at least $`2\pi`.
* {forward}`OrthonormalBasis.inv_two_mul_pi_le_of_forall_norm_le_div_mul_sum_norm`,
  {forward}`OrthonormalBasis.inv_two_mul_pi_le_of_forall_norm_le_div_pow_mul_sum_norm`: the constant
  of the reverse Bernstein inequality on an annulus in $`L^{\infty}` is at least $`(2\pi)^{-1}`.

## References

* H. Bahouri, J.-Y. Chemin and R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Section 2.1 (Bernstein's lemma) and Section 2.2 (the Littlewood–Paley
  decomposition).
-/

public section

open MeasureTheory Metric
open FourierTransform Real
open scoped SchwartzMap LineDeriv RealInnerProductSpace ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

namespace TemperedDistribution

/-- *The inverse Fourier transform of a Dirac mass is a plane wave.* As tempered distributions,
$`\mathcal{F}^- \delta_{\xi}` is the function {lean}`fun x : E ↦ (𝐞 ⟪x, ξ⟫ : ℂ)`. -/
theorem fourierInv_delta (ξ : E) :
    𝓕⁻ (delta ξ) = (hasTemperateGrowth_fourierChar_inner ξ).toTemperedDistribution := by
  ext f
  simp [SchwartzMap.fourierInv_coe, Real.fourierInv_eq, Circle.smul_def, mul_comm]

/-- *A plane wave is nonzero.* The tempered distribution $`\mathcal{F}^- \delta_{\xi}` is nonzero,
since its Fourier transform is $`\delta_{\xi} \ne 0`. -/
theorem fourierInv_delta_ne_zero (ξ : E) : 𝓕⁻ (delta ξ) ≠ 0 := fun h ↦
  delta_ne_zero ξ <| by
    rw [← FourierTransform.fourier_fourierInv_eq (F := 𝓢'(E, ℂ)) (delta ξ), h,
      FourierTransform.fourier_zero]

variable (φ : ContDiffBump (0 : E))

/-- *A plane wave of dyadic frequency is a single block.* If
$`2^j \operatorname{rOut}(\varphi) \le \|\xi\| \le 2^{j+1} \operatorname{rIn}(\varphi)`, then the
plane wave $`\mathcal{F}^- \delta_{\xi}` is its own block of index $`j + 1`, and all its other
blocks vanish. -/
theorem littlewoodPaleyBlock_fourierInv_delta_of_le_norm_of_norm_le {j : ℕ} {ξ : E}
    (h₁ : 2 ^ j * φ.rOut ≤ ‖ξ‖) (h₂ : ‖ξ‖ ≤ 2 ^ (j + 1) * φ.rIn) (k : ℕ) :
    littlewoodPaleyBlock ℂ φ k (𝓕⁻ (delta ξ)) = if k = j + 1 then 𝓕⁻ (delta ξ) else 0 := by
  rw [littlewoodPaleyBlock_fourierInv_delta,
    φ.inhomogeneousLittlewoodPaley_eq_ite_of_le_norm_of_norm_le h₁ h₂ k]
  split_ifs <;> simp

/-- *The homogeneous blocks of the constant $`1` vanish.* The Fourier transform of the constant
function $`1`, the tempered distribution {name}`MeasureTheory.Measure.toTemperedDistribution` of
{name}`MeasureTheory.volume`, is the Dirac mass at the origin, which every homogeneous block $`P_j`
annihilates. -/
@[simp]
theorem homogeneousLittlewoodPaleyBlock_toTemperedDistribution_volume (j : ℤ) :
    homogeneousLittlewoodPaleyBlock ℂ φ j (volume : Measure E).toTemperedDistribution = 0 := by
  refine homogeneousLittlewoodPaleyBlock_eq_zero_of_isVanishingOn_compl_zero φ
    (fun ψ hψ ↦ ?_) j
  -- `𝓕 1 ψ = ∫ 𝓕 ψ = ψ 0`, and `ψ 0 = 0` since `ψ` vanishes near the origin.
  have h0 : ψ 0 = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hψ h rfl
  simpa [SchwartzMap.integral_fourier_eq] using h0

/-- *The spectrum of a plane wave lies at its frequency.* The Fourier transform of the plane wave
$`\mathcal{F}^- \delta_{\xi}` vanishes on every set that does not contain {lean}`ξ`. -/
theorem isVanishingOn_fourier_fourierInv_delta {ξ : E} {s : Set E} (hξ : ξ ∉ s) :
    Distribution.IsVanishingOn (𝓕 (𝓕⁻ (delta ξ)) : 𝓢'(E, ℂ)) s := by
  rw [FourierTransform.fourier_fourierInv_eq]
  exact (isVanishingOn_delta ξ).mono (Set.subset_compl_singleton_iff.2 hξ)

/-- *The homogeneous blocks of a plane wave.* The homogeneous block $`P_j`, $`j \in \mathbb{Z}`,
multiplies the plane wave $`\mathcal{F}^- \delta_{\xi}` by the value $`\psi_j(\xi)` of the
{lean}`j`-th dyadic cutoff. -/
@[simp]
theorem homogeneousLittlewoodPaleyBlock_fourierInv_delta (j : ℤ) (ξ : E) :
    homogeneousLittlewoodPaleyBlock ℂ φ j (𝓕⁻ (delta ξ)) =
      (φ.littlewoodPaley j ξ : ℂ) • 𝓕⁻ (delta ξ) := by
  rw [homogeneousLittlewoodPaleyBlock_apply,
    fourierMultiplierCLM_fourierInv_delta (φ.hasTemperateGrowth_ofReal_littlewoodPaley j)]

/-- *A plane wave of dyadic frequency is a single homogeneous block.* If
$`2^{j-1} \operatorname{rOut}(\varphi) \le \|\xi\| \le 2^j \operatorname{rIn}(\varphi)` for some
$`j \in \mathbb{Z}`, then the plane wave $`\mathcal{F}^- \delta_{\xi}` is its own homogeneous block
$`P_j`, and all its other homogeneous blocks vanish. Unlike the inhomogeneous blocks, this holds at
every dyadic frequency, also at the low frequencies $`j \le 0`. -/
theorem homogeneousLittlewoodPaleyBlock_fourierInv_delta_of_le_norm_of_norm_le {j : ℤ} {ξ : E}
    (h₁ : 2 ^ (j - 1) * φ.rOut ≤ ‖ξ‖) (h₂ : ‖ξ‖ ≤ 2 ^ j * φ.rIn) (k : ℤ) :
    homogeneousLittlewoodPaleyBlock ℂ φ k (𝓕⁻ (delta ξ)) = if k = j then 𝓕⁻ (delta ξ) else 0 :=
  homogeneousLittlewoodPaleyBlock_eq_ite_of_isVanishingOn φ
    (isVanishingOn_fourier_fourierInv_delta fun h ↦ h.elim h₁.not_gt h₂.not_gt) k

/-- *The derivatives of a plane wave.* Differentiating the plane wave $`\mathcal{F}^- \delta_{\xi}`
in the direction {lean}`m` multiplies it by $`2\pi i \langle \xi, m \rangle`. -/
@[simp]
theorem lineDerivOp_fourierInv_delta (m ξ : E) :
    ∂_{m} (𝓕⁻ (delta ξ)) = (2 * π * Complex.I * ⟪ξ, m⟫) • 𝓕⁻ (delta ξ) := by
  have hg : (fun x : E ↦ ((⟪x, m⟫ : ℝ) : ℂ)).HasTemperateGrowth := by fun_prop
  rw [lineDerivOp_fourierInv_eq, smulLeftCLM_delta hg, smul_smul,
    FourierTransform.fourierInv_smul]

/-- *The derivatives of a plane wave of every order.* Differentiating the plane wave
$`\mathcal{F}^- \delta_{\xi}` in the directions $`m_1, \ldots, m_k` multiplies it by
$`\prod_i 2\pi i \langle \xi, m_i \rangle`. -/
@[simp]
theorem iteratedLineDerivOp_fourierInv_delta {k : ℕ} (m : Fin k → E) (ξ : E) :
    ∂^{m} (𝓕⁻ (delta ξ)) = (∏ i, 2 * π * Complex.I * ⟪ξ, m i⟫) • 𝓕⁻ (delta ξ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [LineDeriv.iteratedLineDerivOp_succ_left, ih, LineDeriv.lineDerivOp_smul,
      lineDerivOp_fourierInv_delta, smul_smul, Fin.prod_univ_succ, mul_comm]
    simp only [Fin.tail]

/-- *Modulation shifts the frequency of a plane wave.* Multiplying the plane wave
$`\mathcal{F}^- \delta_{\eta}` by the plane wave {lean}`fun x : E ↦ (𝐞 ⟪x, ξ⟫ : ℂ)` gives the plane
wave $`\mathcal{F}^- \delta_{\xi + \eta}`. For $`\eta = 0` this is the plane wave $`e_{\xi}` as the
product of $`e_{\xi}` and the constant $`1`. -/
theorem smulLeftCLM_fourierChar_inner_fourierInv_delta (ξ η : E) :
    smulLeftCLM ℂ (fun x : E ↦ (𝐞 ⟪x, ξ⟫ : ℂ)) (𝓕⁻ (delta η)) = 𝓕⁻ (delta (ξ + η)) := by
  rw [fourierInv_delta, fourierInv_delta]
  ext f
  simp [smulLeftCLM_apply_apply,
    SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_fourierChar_inner ξ), inner_add_right,
    AddChar.map_add_eq_mul, mul_assoc, mul_left_comm]

end TemperedDistribution

namespace TauCeti

open TemperedDistribution

/-- The plane wave {lean}`fun x : E ↦ (𝐞 ⟪x, ξ⟫ : ℂ)`, as an element of $`L^{\infty}`, is the
tempered distribution $`\mathcal{F}^- \delta_{\xi}`. -/
theorem toTemperedDistribution_toLp_fourierChar_inner (ξ : E) :
    (((memLp_top_fourierChar_inner ξ).toLp _ : Lp ℂ ∞ (volume : Measure E)) : 𝓢'(E, ℂ)) =
      𝓕⁻ (delta ξ) := by
  rw [MemLp.toTemperedDistribution_toLp _ (hasTemperateGrowth_fourierChar_inner ξ),
    fourierInv_delta]

/-- *The constant of Bernstein's inequality is at least $`2\pi`.* Suppose that {lean}`C` is a
constant in Bernstein's inequality for one derivative in $`L^{\infty}` at a radius $`R > 0`: every
$`f \in L^{\infty}` whose Fourier transform vanishes outside the closed ball of radius {lean}`R` has
$`\partial_m f \in L^{\infty}` with $`\|\partial_m f\|_{\infty} \le C R \|m\| \|f\|_{\infty}`, as
{name (scope := "TauCeti.Analysis.Distribution.TemperedDistribution.Bernstein")}`TauCeti.exists_lineDerivOp_eq_and_norm_le_of_isVanishingOn_fourier`
provides. Then $`2\pi \le C`: a plane wave $`e_{\xi}` with $`\|\xi\| = R` has
$`\partial_{\xi} e_{\xi} = 2\pi i R^2 e_{\xi}`. -/
theorem two_mul_pi_le_of_forall_lineDerivOp_eq_and_norm_le [Nontrivial E] {C R : ℝ} (hR : 0 < R)
    (hC : ∀ f : Lp ℂ ∞ (volume : Measure E),
      Distribution.IsVanishingOn (𝓕 (f : 𝓢'(E, ℂ)) : 𝓢'(E, ℂ)) (closedBall 0 R)ᶜ → ∀ m : E,
      ∃ g : Lp ℂ ∞ (volume : Measure E), ∂_{m} (f : 𝓢'(E, ℂ)) = g ∧
        ‖g‖ ≤ C * R * ‖m‖ * ‖f‖) :
    2 * π ≤ C := by
  obtain ⟨ξ, hξ⟩ := exists_norm_eq E hR.le
  set f : Lp ℂ ∞ (volume : Measure E) := (memLp_top_fourierChar_inner ξ).toLp _
  have hf : (f : 𝓢'(E, ℂ)) = 𝓕⁻ (delta ξ) := toTemperedDistribution_toLp_fourierChar_inner ξ
  have hvan : Distribution.IsVanishingOn (𝓕 (f : 𝓢'(E, ℂ)) : 𝓢'(E, ℂ)) (closedBall 0 R)ᶜ := by
    rw [hf, FourierTransform.fourier_fourierInv_eq]
    exact (isVanishingOn_delta ξ).mono <| Set.compl_subset_compl.2 <|
      Set.singleton_subset_iff.2 (by rw [mem_closedBall_zero_iff, hξ])
  obtain ⟨g, hg, hgC⟩ := hC f hvan ξ
  have hge : g = (2 * π * Complex.I * (R ^ 2 : ℝ)) • f := Lp.toTemperedDistribution_injective <| by
    dsimp only
    rw [← hg, Lp.toTemperedDistribution_smul, hf, lineDerivOp_fourierInv_delta,
      real_inner_self_eq_norm_sq, hξ]
  have hn : ‖2 * π * Complex.I * ((R ^ 2 : ℝ) : ℂ)‖ = 2 * π * R ^ 2 := by
    simp [abs_of_pos Real.pi_pos]
  rw [hge, norm_smul, norm_toLp_fourierChar_inner, hξ, hn] at hgC
  nlinarith [mul_pos hR hR]

/-! ### Sharpness of the reverse Bernstein inequality -/

variable {ι : Type*} [Fintype ι]

/-- A plane wave whose frequency has norm {lean}`R` has its spectrum in the annulus
$`R \le \|\xi\| \le B R` when $`1 \le B`. -/
private theorem isVanishingOn_fourier_toLp_fourierChar_inner {B R : ℝ} (hB : 1 ≤ B) {ξ : E}
    (hξ : ‖ξ‖ = R) :
    Distribution.IsVanishingOn
      (𝓕 (((memLp_top_fourierChar_inner ξ).toLp _ : Lp ℂ ∞ (volume : Measure E)) : 𝓢'(E, ℂ)) :
        𝓢'(E, ℂ)) (ball 0 R ∪ (closedBall 0 (B * R))ᶜ) := by
  rw [toTemperedDistribution_toLp_fourierChar_inner, FourierTransform.fourier_fourierInv_eq]
  refine (isVanishingOn_delta ξ).mono (Set.subset_compl_singleton_iff.2 ?_)
  rintro (hx | hx)
  · rw [mem_ball_zero_iff, hξ] at hx
    exact lt_irrefl _ hx
  · rw [Set.mem_compl_iff, mem_closedBall_zero_iff, hξ] at hx
    exact hx (le_mul_of_one_le_left (hξ ▸ norm_nonneg ξ) hB)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Along an orthonormal basis, the frequency {lean}`R • b i₀` has
$`\sum_j \|2\pi i \langle R b_{i_0}, b_j \rangle\| = 2\pi R`. -/
private theorem _root_.OrthonormalBasis.sum_norm_two_mul_pi_mul_I_inner_smul
    (b : OrthonormalBasis ι ℝ E) {R : ℝ} (hR : 0 ≤ R) (i₀ : ι) :
    ∑ j, ‖2 * π * Complex.I * ⟪R • b i₀, b j⟫‖ = 2 * π * R := by
  classical
  simp [real_inner_smul_left, b.inner_eq_ite, apply_ite, abs_of_nonneg hR, abs_of_pos pi_pos]

/-- *The reverse Bernstein inequality for one derivative is sharp up to $`2\pi`.* Let {lean}`b` be
an orthonormal basis of {lean}`E`, let $`1 \le B` and $`R > 0`, and suppose that {lean}`C` is a
constant in the reverse Bernstein inequality in $`L^{\infty}` on the annulus
$`R \le \|\xi\| \le B R`: every $`f \in L^{\infty}` whose Fourier transform vanishes on the ball of
radius {lean}`R` and outside the closed ball of radius {lean}`B * R`, and whose derivatives
$`\partial_{b_i} f` are the $`L^{\infty}` functions $`g_i`, has
$`\|f\|_{\infty} \le C R^{-1} \sum_i \|g_i\|_{\infty}`, as
{name (scope := "TauCeti.Analysis.Distribution.TemperedDistribution.Bernstein")}`OrthonormalBasis.exists_norm_le_div_mul_sum_norm_of_lineDerivOp_eq`
provides. Then $`(2\pi)^{-1} \le C`: the plane wave $`e_{\xi}` with $`\xi = R b_j` has
$`\partial_{b_j} e_{\xi} = 2\pi i R e_{\xi}` and $`\partial_{b_i} e_{\xi} = 0` for $`i \ne j`. -/
theorem _root_.OrthonormalBasis.inv_two_mul_pi_le_of_forall_norm_le_div_mul_sum_norm
    [Nontrivial E] (b : OrthonormalBasis ι ℝ E) {B C R : ℝ} (hB : 1 ≤ B) (hR : 0 < R)
    (hC : ∀ (f : Lp ℂ ∞ (volume : Measure E)) (g : ι → Lp ℂ ∞ (volume : Measure E)),
      Distribution.IsVanishingOn (𝓕 (f : 𝓢'(E, ℂ)) : 𝓢'(E, ℂ))
        (ball 0 R ∪ (closedBall 0 (B * R))ᶜ) →
      (∀ i, ∂_{b i} (f : 𝓢'(E, ℂ)) = g i) → ‖f‖ ≤ C / R * ∑ i, ‖g i‖) :
    (2 * π)⁻¹ ≤ C := by
  obtain ⟨i₀⟩ := b.toBasis.index_nonempty
  have hξ : ‖R • b i₀‖ = R := by simp [norm_smul, abs_of_pos hR]
  set f : Lp ℂ ∞ (volume : Measure E) := (memLp_top_fourierChar_inner (R • b i₀)).toLp _
  have hf : (f : 𝓢'(E, ℂ)) = 𝓕⁻ (delta (R • b i₀)) :=
    toTemperedDistribution_toLp_fourierChar_inner _
  have hf₁ : ‖f‖ = 1 := norm_toLp_fourierChar_inner _
  have h := hC f (fun j ↦ (2 * π * Complex.I * ⟪R • b i₀, b j⟫) • f)
    (isVanishingOn_fourier_toLp_fourierChar_inner hB hξ) fun j ↦ by
      rw [Lp.toTemperedDistribution_smul, hf, lineDerivOp_fourierInv_delta]
  simp_rw [norm_smul, hf₁, mul_one, b.sum_norm_two_mul_pi_mul_I_inner_smul hR.le] at h
  rw [inv_le_iff_one_le_mul₀' (by positivity)]
  calc 1 ≤ C / R * (2 * π * R) := h
    _ = 2 * π * C := by field_simp

/-- *The reverse Bernstein inequality is sharp up to $`2\pi`.* Let {lean}`b` be an orthonormal basis
of {lean}`E`, let $`1 \le B`, $`R > 0` and $`k \ne 0`, and suppose that $`C \ge 0` is a constant in
the reverse Bernstein inequality of order {lean}`k` in $`L^{\infty}` on the annulus
$`R \le \|\xi\| \le B R`: every $`f \in L^{\infty}` whose Fourier transform vanishes on the ball of
radius {lean}`R` and outside the closed ball of radius {lean}`B * R`, and whose derivatives
$`\partial_{b_{i_0}} \cdots \partial_{b_{i_{k-1}}} f` are the $`L^{\infty}` functions $`g_i` for
$`i` of type {lean}`Fin k → ι`, has $`\|f\|_{\infty} \le (C / R)^k \sum_i \|g_i\|_{\infty}`, as
{name (scope := "TauCeti.Analysis.Distribution.TemperedDistribution.Bernstein")}`OrthonormalBasis.exists_norm_le_div_pow_mul_sum_norm_of_iteratedLineDerivOp_eq`
provides. Then $`(2\pi)^{-1} \le C`: for the plane wave $`e_{\xi}` with $`\xi = R b_j` the only
nonzero derivative of order {lean}`k` along {lean}`b` is
$`\partial_{b_j}^k e_{\xi} = (2\pi i R)^k e_{\xi}`. -/
theorem _root_.OrthonormalBasis.inv_two_mul_pi_le_of_forall_norm_le_div_pow_mul_sum_norm
    [Nontrivial E] (b : OrthonormalBasis ι ℝ E) {B C R : ℝ} {k : ℕ} (hB : 1 ≤ B) (hC₀ : 0 ≤ C)
    (hk : k ≠ 0) (hR : 0 < R)
    (hC : ∀ (f : Lp ℂ ∞ (volume : Measure E)) (g : (Fin k → ι) → Lp ℂ ∞ (volume : Measure E)),
      Distribution.IsVanishingOn (𝓕 (f : 𝓢'(E, ℂ)) : 𝓢'(E, ℂ))
        (ball 0 R ∪ (closedBall 0 (B * R))ᶜ) →
      (∀ i, ∂^{⇑b ∘ i} (f : 𝓢'(E, ℂ)) = g i) → ‖f‖ ≤ (C / R) ^ k * ∑ i, ‖g i‖) :
    (2 * π)⁻¹ ≤ C := by
  obtain ⟨i₀⟩ := b.toBasis.index_nonempty
  have hξ : ‖R • b i₀‖ = R := by simp [norm_smul, abs_of_pos hR]
  set f : Lp ℂ ∞ (volume : Measure E) := (memLp_top_fourierChar_inner (R • b i₀)).toLp _
  have hf : (f : 𝓢'(E, ℂ)) = 𝓕⁻ (delta (R • b i₀)) :=
    toTemperedDistribution_toLp_fourierChar_inner _
  have hf₁ : ‖f‖ = 1 := norm_toLp_fourierChar_inner _
  have h := hC f (fun i ↦ (∏ j, 2 * π * Complex.I * ⟪R • b i₀, b (i j)⟫) • f)
    (isVanishingOn_fourier_toLp_fourierChar_inner hB hξ) fun i ↦ by
      rw [Lp.toTemperedDistribution_smul, hf, iteratedLineDerivOp_fourierInv_delta]
      simp only [Function.comp_apply]
  simp_rw [norm_smul, hf₁, mul_one, norm_prod] at h
  -- `∑ᵢ ∏ⱼ ‖cᵢⱼ‖ = (∑ⱼ ‖2πi ⟪R • b i₀, b j⟫‖) ^ k = (2π R) ^ k`.
  rw [← Fintype.sum_pow (fun j ↦ ‖2 * π * Complex.I * ⟪R • b i₀, b j⟫‖),
    b.sum_norm_two_mul_pi_mul_I_inner_smul hR.le, ← mul_pow] at h
  rw [inv_le_iff_one_le_mul₀' (by positivity), ← one_le_pow_iff_of_nonneg (by positivity) hk]
  calc 1 ≤ (C / R * (2 * π * R)) ^ k := h
    _ = (2 * π * C) ^ k := by field_simp

end TauCeti
