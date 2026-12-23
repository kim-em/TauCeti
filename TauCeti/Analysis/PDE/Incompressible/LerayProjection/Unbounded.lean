/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.TestFunction.Lp
public import TauCeti.Analysis.PDE.Incompressible.LerayProjection.Basic
import TauCeti.Analysis.Distribution.TestFunction.Integral
import TauCeti.Analysis.Distribution.TestFunction.NormDuality
import TauCeti.Analysis.Fourier.HessianMultiplier.Basic
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.Analysis.PDE.Incompressible.Fourier
import scripts.DocRoles

set_option doc.verso true

/-!
# The Leray projection is unbounded on $`L^1` and on $`L^{\infty}`

Let $`E` be a finite-dimensional real inner product space of dimension $`d \ge 2`, with Lebesgue
measure. The Leray projection $`\mathbb{P}`, the orthogonal projection of $`L^2(E; E)` onto the
solenoidal fields, is a singular integral operator, bounded on $`L^p` for $`1 < p < \infty` but not
at the two endpoints: no constant $`C` satisfies $`\|\mathbb{P}u\|_1 \le C \|u\|_1` for all test
fields $`u` ({forward}`TauCeti.not_exists_eLpNorm_lerayProjection_one_le`), and no constant
satisfies $`\|\mathbb{P}u\|_\infty \le C \|u\|_\infty`
({forward}`TauCeti.not_exists_eLpNorm_lerayProjection_top_le`).

Both follow from one obstruction at the frequency $`0`
({forward}`TauCeti.integral_eq_zero_of_integrable_lerayProjection`): if $`u \in L^1 \cap L^2` and
$`\mathbb{P}u` is integrable, then $`\int u = 0`. So for a field $`(\varphi, 0)` with
$`\int \varphi \ne 0`, the projection $`\mathbb{P}(\varphi, 0)` is not integrable.

## The argument

In components along a vector $`v` and an orthonormal basis $`e_k`, the Leray projection is the
Fourier multiplier
$`\widehat{(\mathbb{P}u)_v}(\xi) = \hat{u}_v(\xi) - \sum_k \frac{\langle \xi, v\rangle \langle \xi, e_k\rangle}{\|\xi\|^2} \hat{u}_k(\xi)`
({name}`TauCeti.coeFn_fourier_compLp_lerayProjection`). If $`u` and $`\mathbb{P}u` are integrable,
these Fourier transforms are continuous, and $`\hat{u}(0) = a = \int u`. The symbol is constant
along each ray, so letting $`\xi = t \eta \to 0` gives
$`\widehat{(\mathbb{P}u)_a}(0) = \|a\|^2 - \frac{\langle \eta, a\rangle^2}{\|\eta\|^2}` for every
direction $`\eta \ne 0`. For $`\eta = a` this is $`0`, and for $`\eta = e_j` it is
$`\|a\|^2 - \langle e_j, a\rangle^2`. So $`\langle e_j, a\rangle^2 = \|a\|^2` for every $`j`, and
summing over the basis gives $`d \|a\|^2 = \|a\|^2`, which forces $`a = 0` when $`d \ne 1`.

The bound on $`L^{\infty}` fails by duality. If
$`\|\mathbb{P}\varphi\|_\infty \le C \|\varphi\|_\infty` for every test field $`\varphi`, then since
$`\mathbb{P}` is self-adjoint,
$`\int \langle \mathbb{P}\psi, \varphi\rangle = \int \langle \psi, \mathbb{P}\varphi\rangle \le C \|\psi\|_1`
whenever $`\|\varphi x\| \le 1` everywhere, and the supremum of the left side over such $`\varphi`
is $`\|\mathbb{P}\psi\|_1`
({name}`MeasureTheory.LocallyIntegrableOn.iSup_ofReal_integral_apply_eq_setLIntegral_enorm`). So
$`\mathbb{P}\psi` would be integrable for every test field $`\psi`.

## References

* J. Bedrossian, V. Vicol, *The Mathematical Analysis of the Incompressible Euler and
  Navier–Stokes Equations: An Introduction*, American Mathematical Society, 2022, (1.42)–(1.43),
  for the symbol $`1 - \frac{\xi \otimes \xi}{\|\xi\|^2}` of $`\mathbb{P}`.
-/

public section

noncomputable section

open MeasureTheory TopologicalSpace Filter Set
open scoped ENNReal NNReal FourierTransform InnerProductSpace Distributions

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The symbol of the Leray projection, for the Fourier integrals of the components of an integrable
field {lean}`u` with integrable projection $`\mathbb{P}u`: at every frequency $`\xi \ne 0`,
$`\widehat{(\mathbb{P}u)_v}(\xi) = \hat{u}_v(\xi) - \sum_k \frac{\langle \xi, v\rangle \langle \xi, e_k\rangle}{\|\xi\|^2} \hat{u}_k(\xi)`.
-/
private theorem eqOn_fourier_inner_lerayProjection {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) (v : E) {u : Lp E 2 (volume : Measure E)} (hu : Integrable u)
    (hPu : Integrable (lerayProjection volume u)) :
    EqOn (𝓕 fun x ↦ ((⟪v, lerayProjection volume u x⟫_ℝ : ℝ) : ℂ))
      (fun ξ ↦ 𝓕 (fun x ↦ ((⟪v, u x⟫_ℝ : ℝ) : ℂ)) ξ -
        ∑ k, hessianSymbol v (b k) ξ * 𝓕 (fun x ↦ ((⟪b k, u x⟫_ℝ : ℝ) : ℂ)) ξ) {0}ᶜ := by
  have hg (w : E) : Continuous (𝓕 fun x ↦ ((⟪w, u x⟫_ℝ : ℝ) : ℂ)) :=
    ((Complex.ofRealCLM ∘L innerSL ℝ w).integrable_comp hu).continuous_fourier
  refine Measure.eqOn_open_of_ae_eq (μ := volume) (ae_restrict_of_ae ?_) isOpen_compl_singleton
    ((Complex.ofRealCLM ∘L innerSL ℝ v).integrable_comp hPu).continuous_fourier.continuousOn
    ((hg v).continuousOn.sub (continuousOn_finsetSum _ fun k _ ↦
      (contDiffOn_hessianSymbol v (b k)).continuousOn.mul (hg (b k)).continuousOn))
  filter_upwards [coeFn_fourier_compLp_lerayProjection b v u,
    hPu.coeFn_fourier_compLp (Complex.ofRealCLM ∘L innerSL ℝ v),
    hu.coeFn_fourier_compLp (Complex.ofRealCLM ∘L innerSL ℝ v),
    ae_all_iff.2 fun k ↦ hu.coeFn_fourier_compLp (Complex.ofRealCLM ∘L innerSL ℝ (b k))]
    with ξ h₁ h₂ h₃ h₄
  simp only [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, innerSL_apply_apply]
    at h₂ h₃ h₄
  rw [← h₂, h₁, h₃]
  simp only [h₄]

/-- The symbol of $`\mathbb{P}` is constant along each ray, so its identity extends to the frequency
$`0` along any direction $`\eta \ne 0`:
$`\widehat{(\mathbb{P}u)_v}(0) = \hat{u}_v(0) - \sum_k \frac{\langle \eta, v\rangle \langle \eta, e_k\rangle}{\|\eta\|^2} \hat{u}_k(0)`.
-/
private theorem fourier_inner_lerayProjection_apply_zero {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) (v : E) {u : Lp E 2 (volume : Measure E)} (hu : Integrable u)
    (hPu : Integrable (lerayProjection volume u)) {η : E} (hη : η ≠ 0) :
    𝓕 (fun x ↦ ((⟪v, lerayProjection volume u x⟫_ℝ : ℝ) : ℂ)) 0 =
      𝓕 (fun x ↦ ((⟪v, u x⟫_ℝ : ℝ) : ℂ)) 0 -
        ∑ k, hessianSymbol v (b k) η * 𝓕 (fun x ↦ ((⟪b k, u x⟫_ℝ : ℝ) : ℂ)) 0 := by
  have hg (w : E) : Continuous (𝓕 fun x ↦ ((⟪w, u x⟫_ℝ : ℝ) : ℂ)) :=
    ((Complex.ofRealCLM ∘L innerSL ℝ w).integrable_comp hu).continuous_fourier
  have hsmul : Continuous fun t : ℝ ↦ t • η := continuous_id.smul continuous_const
  have hc : Continuous fun t : ℝ ↦ 𝓕 (fun x ↦ ((⟪v, lerayProjection volume u x⟫_ℝ : ℝ) : ℂ))
      (t • η) - (𝓕 (fun x ↦ ((⟪v, u x⟫_ℝ : ℝ) : ℂ)) (t • η) -
        ∑ k, hessianSymbol v (b k) η * 𝓕 (fun x ↦ ((⟪b k, u x⟫_ℝ : ℝ) : ℂ)) (t • η)) :=
    (((Complex.ofRealCLM ∘L innerSL ℝ v).integrable_comp hPu).continuous_fourier.comp hsmul).sub
      (((hg v).comp hsmul).sub
        (continuous_finsetSum _ fun k _ ↦ continuous_const.mul ((hg (b k)).comp hsmul)))
  have h0 := Continuous.ext_on (dense_compl_singleton (0 : ℝ)) hc
    (continuous_const : Continuous fun _ : ℝ ↦ (0 : ℂ)) fun t ht ↦ by
      have ht₀ : t ≠ 0 := ht
      have ht' : t • η ∈ ({0}ᶜ : Set E) := smul_ne_zero ht₀ hη
      simp only [eqOn_fourier_inner_lerayProjection b v hu hPu ht', hessianSymbol_smul v _ ht₀,
        sub_self]
  simpa only [zero_smul, sub_eq_zero] using congrFun h0 0

/-- *The obstruction at the frequency $`0`.* Let $`d \ne 1`. If a field $`u \in L^1 \cap L^2` has an
integrable Leray projection $`\mathbb{P}u`, then $`\int u = 0`. So $`\mathbb{P}u` is not integrable
when $`\int u \ne 0`. In dimension one $`\mathbb{P} = 0`, and the conclusion fails. -/
theorem integral_eq_zero_of_integrable_lerayProjection (hE : Module.finrank ℝ E ≠ 1)
    {u : Lp E 2 (volume : Measure E)} (hu : Integrable u)
    (hPu : Integrable (lerayProjection volume u)) :
    ∫ x, u x = 0 := by
  by_contra ha
  set a : E := ∫ x, u x
  let b := stdOrthonormalBasis ℝ E
  set g : E → E → ℂ := fun v ↦ 𝓕 (fun x ↦ ((⟪v, u x⟫_ℝ : ℝ) : ℂ)) with hg_def
  -- The symbol of `ℙ` at the frequency `0`, approached along the direction `η`.
  have hray (η : E) (hη : η ≠ 0) :
      𝓕 (fun x ↦ ((⟪a, lerayProjection volume u x⟫_ℝ : ℝ) : ℂ)) 0 =
        g a 0 - ∑ k, hessianSymbol a (b k) η * g (b k) 0 :=
    fourier_inner_lerayProjection_apply_zero b a hu hPu hη
  -- At the frequency `0`, the components are those of `a = ∫ u`.
  have hg0 (v : E) : g v 0 = ((⟪v, a⟫_ℝ : ℝ) : ℂ) := by
    simp only [hg_def, Real.fourier_apply_zero]
    rw [integral_complex_ofReal, integral_inner hu]
  have hsum (η : E) : ∑ k, hessianSymbol a (b k) η * g (b k) 0 =
      ((⟪η, a⟫_ℝ ^ 2 / ‖η‖ ^ 2 : ℝ) : ℂ) := by
    simp only [hg0, hessianSymbol_apply, ← Complex.ofReal_mul, ← Complex.ofReal_sum]
    congr 1
    calc ∑ k, ⟪η, a⟫_ℝ * ⟪η, b k⟫_ℝ / ‖η‖ ^ 2 * ⟪b k, a⟫_ℝ
        = ⟪η, a⟫_ℝ / ‖η‖ ^ 2 * ∑ k, ⟪η, b k⟫_ℝ * ⟪b k, a⟫_ℝ := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
      _ = ⟪η, a⟫_ℝ ^ 2 / ‖η‖ ^ 2 := by rw [b.sum_inner_mul_inner]; ring
  have hr (η : E) (hη : η ≠ 0) : 𝓕 (fun x ↦ ((⟪a, lerayProjection volume u x⟫_ℝ : ℝ) : ℂ)) 0 =
      ((‖a‖ ^ 2 - ⟪η, a⟫_ℝ ^ 2 / ‖η‖ ^ 2 : ℝ) : ℂ) := by
    rw [hray η hη, hsum, hg0, real_inner_self_eq_norm_sq, Complex.ofReal_sub]
  -- `η = a` gives `0`, and a basis vector `η = eⱼ` gives `‖a‖² - ⟪eⱼ, a⟫²`.
  have hna : ‖a‖ ≠ 0 := norm_ne_zero_iff.2 ha
  have hb (j) : ⟪b j, a⟫_ℝ ^ 2 = ‖a‖ ^ 2 := by
    have h := (hr (b j) (b.orthonormal.ne_zero j)).symm.trans (hr a ha)
    rw [Complex.ofReal_inj, b.orthonormal.1 j, real_inner_self_eq_norm_sq] at h
    field_simp at h
    linarith
  -- Summing over the basis, `d ‖a‖² = ‖a‖²`.
  have hsq := b.sum_sq_inner_right a
  simp only [hb, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsq
  exact hE (by exact_mod_cast mul_right_cancel₀ (pow_ne_zero 2 hna) (hsq.trans (one_mul _).symm))

/-- If $`\mathbb{P}\varphi` lies in $`L^1` for a test field $`\varphi \in \mathcal{D}(E, E)`, then
{lean}`∫ x, φ x = 0`. -/
private theorem integral_eq_zero_of_eLpNorm_lerayProjection_ne_top (hE : Module.finrank ℝ E ≠ 1)
    (φ : 𝓓((⊤ : Opens E), E))
    (hφ : eLpNorm (lerayProjection volume (TestFunction.ambientToLp ℝ 2 volume φ)) 1 volume ≠ ∞) :
    ∫ x, φ x = 0 := by
  have hint : Integrable φ := φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
  have hae := TestFunction.coeFn_ambientToLp (𝕜 := ℝ) (p := 2) (ν := volume) φ
  rw [← integral_congr_ae hae]
  refine integral_eq_zero_of_integrable_lerayProjection hE (hint.congr hae.symm) ?_
  exact memLp_one_iff_integrable.1 ((memLp_iff_eLpNorm_of_ne_zero one_ne_zero).2 hφ.lt_top)

/-- *The Leray projection is unbounded on $`L^1`.* For $`d \ge 2`, no constant $`C` satisfies
$`\|\mathbb{P}\varphi\|_1 \le C \|\varphi\|_1` for every test field
$`\varphi \in \mathcal{D}(E, E)`. -/
theorem not_exists_eLpNorm_lerayProjection_one_le (hE : 2 ≤ Module.finrank ℝ E) :
    ¬∃ C : ℝ≥0, ∀ φ : 𝓓((⊤ : Opens E), E),
      eLpNorm (lerayProjection volume (TestFunction.ambientToLp ℝ 2 volume φ)) 1 volume ≤
        C * eLpNorm φ 1 volume := by
  rintro ⟨C, hC⟩
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) (by omega)
  obtain ⟨a, ha⟩ := exists_ne (0 : E)
  obtain ⟨φ, -, hφa⟩ := TestFunction.exists_integral_eq (n := (⊤ : ℕ∞)) (μ := (volume : Measure E))
    (Ω := ⊤) isOpen_univ univ_nonempty (subset_univ _) a
  have hint : Integrable φ := φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
  refine ha (hφa ▸ integral_eq_zero_of_eLpNorm_lerayProjection_ne_top (by omega) φ ?_)
  exact ((hC φ).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top
    (memLp_one_iff_integrable.2 hint).eLpNorm_lt_top)).ne

/-- If $`\|\mathbb{P}\varphi\|_\infty \le C \|\varphi\|_\infty` for all test fields, then pairing
$`\mathbb{P}\psi` with a test field {lean}`φ` of norm at most one gives at most $`C \|\psi\|_1`,
since $`\mathbb{P}` is self-adjoint. -/
private theorem integral_innerSL_lerayProjection_le {C : ℝ≥0}
    (hC : ∀ φ : 𝓓((⊤ : Opens E), E),
      eLpNorm (lerayProjection volume (TestFunction.ambientToLp ℝ 2 volume φ)) ∞ volume ≤
        C * eLpNorm φ ∞ volume)
    (ψ φ : 𝓓((⊤ : Opens E), E)) (hφ : ∀ x, ‖φ x‖ ≤ 1) :
    ENNReal.ofReal (∫ x, innerSL ℝ
      (lerayProjection volume (TestFunction.ambientToLp ℝ 2 volume ψ) x) (φ x)) ≤
        C * eLpNorm ψ 1 volume := by
  set Pψ := lerayProjection volume (TestFunction.ambientToLp ℝ 2 volume ψ)
  set Φ := TestFunction.ambientToLp ℝ 2 volume φ
  have hΦ := TestFunction.coeFn_ambientToLp (𝕜 := ℝ) (p := 2) (ν := volume) φ
  have hψΦ := TestFunction.coeFn_ambientToLp (𝕜 := ℝ) (p := 2) (ν := volume) ψ
  have hpair : ∫ x, innerSL ℝ (Pψ x) (φ x) =
      ∫ x, ⟪ψ x, lerayProjection volume Φ x⟫_ℝ := by
    have h₁ : ∫ x, innerSL ℝ (Pψ x) (φ x) = ⟪Pψ, Φ⟫_ℝ := by
      rw [MeasureTheory.L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hΦ] with x hx
      rw [hx, innerSL_apply_apply]
    rw [h₁, inner_lerayProjection_left_eq_right, MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hψΦ] with x hx
    rw [hx]
  have hbound : eLpNorm (lerayProjection volume Φ) ∞ volume ≤ C := by
    refine (hC φ).trans (mul_le_of_le_one_right' ?_)
    exact (eLpNorm_le_of_ae_bound φ.continuous.aestronglyMeasurable (C := 1)
      (ae_of_all _ hφ)).trans (by simp)
  rw [hpair]
  calc ENNReal.ofReal (∫ x, ⟪ψ x, lerayProjection volume Φ x⟫_ℝ)
      ≤ ∫⁻ x, ‖ψ x‖ₑ * ‖lerayProjection volume Φ x‖ₑ := by
        refine (ENNReal.ofReal_le_ofReal (le_abs_self _)).trans ?_
        rw [← Real.norm_eq_abs, ofReal_norm]
        refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun x ↦ ?_)
        simpa only [eNorm_eq_nnNorm, ← ENNReal.coe_mul, ENNReal.coe_le_coe] using
          nnNorm_inner_le_nnNorm (𝕜 := ℝ) (ψ x) (lerayProjection volume Φ x)
    _ ≤ ∫⁻ x, ‖ψ x‖ₑ * C := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_le_eLpNormEssSup (f := lerayProjection volume Φ)] with x hx
        gcongr
        rw [← eLpNorm_exponent_top (Lp.aestronglyMeasurable (lerayProjection volume Φ))] at hx
        exact hx.trans hbound
    _ = C * eLpNorm ψ 1 volume := by
        rw [lintegral_mul_const' _ _ ENNReal.coe_ne_top,
          eLpNorm_one_eq_lintegral_eNorm ψ.continuous.aestronglyMeasurable, mul_comm]

/-- *The Leray projection is unbounded on $`L^{\infty}`.* For $`d \ge 2`, no constant $`C` satisfies
$`\|\mathbb{P}\varphi\|_\infty \le C \|\varphi\|_\infty` for every test field
$`\varphi \in \mathcal{D}(E, E)`. -/
theorem not_exists_eLpNorm_lerayProjection_top_le (hE : 2 ≤ Module.finrank ℝ E) :
    ¬∃ C : ℝ≥0, ∀ φ : 𝓓((⊤ : Opens E), E),
      eLpNorm (lerayProjection volume (TestFunction.ambientToLp ℝ 2 volume φ)) ∞ volume ≤
        C * eLpNorm φ ∞ volume := by
  rintro ⟨C, hC⟩
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) (by omega)
  obtain ⟨a, ha⟩ := exists_ne (0 : E)
  obtain ⟨ψ, -, hψa⟩ := TestFunction.exists_integral_eq (n := (⊤ : ℕ∞)) (μ := (volume : Measure E))
    (Ω := ⊤) isOpen_univ univ_nonempty (subset_univ _) a
  set Pψ := lerayProjection volume (TestFunction.ambientToLp ℝ 2 volume ψ)
  have hψint : Integrable ψ := ψ.continuous.integrable_of_hasCompactSupport ψ.hasCompactSupport
  refine ha (hψa ▸ integral_eq_zero_of_eLpNorm_lerayProjection_ne_top (by omega) ψ ?_)
  -- The pairings of `ℙψ` with test fields of norm at most one are at most `C ‖ψ‖₁`.
  have hpair := integral_innerSL_lerayProjection_le hC ψ
  -- By duality, `‖ℙψ‖₁ ≤ C ‖ψ‖₁ < ∞`.
  have hloc : LocallyIntegrableOn (fun x ↦ innerSL ℝ (Pψ x)) ((⊤ : Opens E) : Set E) volume :=
    (((innerSL ℝ).comp_memLp' (Lp.memLp Pψ)).locallyIntegrable one_le_two).locallyIntegrableOn _
  have hdual := hloc.iSup_ofReal_integral_apply_eq_setLIntegral_enorm
  simp only [Opens.coe_top, Measure.restrict_univ] at hdual
  have hnorm (x : E) : ‖innerSL ℝ (Pψ x)‖ₑ = ‖Pψ x‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm, innerSL_apply_norm]
  simp only [hnorm] at hdual
  rw [eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable _), ← hdual]
  refine ((iSup₂_le hpair).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top
    (memLp_one_iff_integrable.2 hψint).eLpNorm_lt_top)).ne

end TauCeti
