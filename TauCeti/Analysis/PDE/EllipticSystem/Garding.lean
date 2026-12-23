/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.EllipticSystem.EnergyForm
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Distribution.TestFunction.Pi
import TauCeti.Analysis.Matrix.ContinuousBilinearForm
import TauCeti.Analysis.PDE.EllipticSystem.Hadamard
import TauCeti.Analysis.PDE.EllipticSystem.Legendre
import TauCeti.Data.Matrix.DotProduct
import TauCeti.MeasureTheory.Integral.Bochner.Finset
import TauCeti.Topology.Algebra.Support
import scripts.DocRoles

set_option doc.verso true

/-!
# Gårding's inequality for systems with constant coefficients

Let $`A` be a constant coefficient tensor of a system of $`N` equations in $`d` variables satisfying
the Legendre–Hadamard condition
$`A(\zeta \otimes \eta) : (\zeta \otimes \eta) \ge \lambda |\zeta|^2 |\eta|^2`. Then

$`\int_\Omega A\nabla u : \nabla u \ge \lambda \|\nabla u\|^2_{L^2(\Omega)}` for every
$`u \in H^1_0(\Omega)^N`

on every open set $`\Omega \subseteq \mathbb{R}^d` ({forward}`TauCeti.PDE.garding_of_constant`), for
every real $`\lambda` and every additive Haar measure. Unlike the Legendre condition, the
Legendre–Hadamard condition does not bound the integrand $`A\nabla u : \nabla u` below pointwise;
the inequality holds only after integration. For a smooth compactly supported $`\varphi`
({forward}`TauCeti.PDE.garding_of_constant_of_hasCompactSupport`), Plancherel's theorem turns
$`\partial_\alpha` into multiplication by $`2\pi i \xi_\alpha`, so that
$`\int A\nabla\varphi : \nabla\varphi = \int \operatorname{Re}\left((\zeta(\xi) \otimes \xi)^* A (\zeta(\xi) \otimes \xi)\right) d\xi`
with $`\zeta(\xi) = 2\pi i \hat{\varphi}(\xi)`. The Legendre–Hadamard condition applied to the real
and imaginary parts of $`\zeta(\xi)` ({name}`TauCeti.PDE.legendreHadamard_complex`) bounds the
integrand below by $`\lambda |\zeta(\xi)|^2 |\xi|^2`, whose integral is
$`\lambda \int |\nabla\varphi|^2`. Both sides of the inequality are continuous on $`H^1(\Omega)^N`,
and test functions are dense in $`H^1_0(\Omega)`.

The constant is optimal: on a nonempty open set, the inequality with constant $`\lambda` implies the
Legendre–Hadamard condition with constant $`\lambda`
({forward}`TauCeti.PDE.legendreHadamard_of_garding`), by Hadamard's oscillating test maps
({name}`IsOpen.legendreHadamard_of_integral_nonneg`) applied to the bilinear form of
$`A - \lambda I`.

## References

* M. Giaquinta and L. Martinazzi, *An Introduction to the Regularity Theory for Elliptic Systems,
  Harmonic Maps and Minimal Graphs*, 2nd ed., Edizioni della Normale, 2012, Chapter 3.
* W. McLean, _Strongly Elliptic Systems and Boundary Integral Equations_, Cambridge University
  Press, 2000, Chapter 4.
-/

public section

noncomputable section

open MeasureTheory TopologicalSpace SchwartzMap LineDeriv
open scoped FourierTransform ContDiff Matrix InnerProductSpace ComplexConjugate

namespace TauCeti.PDE

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {A : Matrix (κ × ι) (κ × ι) ℝ} {lam : ℝ}

/-- Gårding's inequality for complex Schwartz maps, by Plancherel's theorem. -/
private theorem garding_schwartz
    (hA : ∀ (ζ : κ → ℝ) (η : ι → ℝ), lam * (∑ i, ζ i ^ 2) * (∑ α, η α ^ 2) ≤
      (fun q : κ × ι => ζ q.1 * η q.2) ⬝ᵥ (A *ᵥ fun q : κ × ι => ζ q.1 * η q.2))
    (f : κ → 𝓢(EuclideanSpace ℝ ι, ℂ)) :
    lam * ∑ q : κ × ι, ∫ x, ‖∂_{EuclideanSpace.basisFun ι ℝ q.2} (f q.1) x‖ ^ 2 ≤
      ∑ q, ∑ q', A q q' * ∫ x, (⟪∂_{EuclideanSpace.basisFun ι ℝ q.2} (f q.1) x,
        ∂_{EuclideanSpace.basisFun ι ℝ q'.2} (f q'.1) x⟫_ℂ).re := by
  have hint (g h : 𝓢(EuclideanSpace ℝ ι, ℂ)) : Integrable fun x => ⟪g x, h x⟫_ℂ := by
    refine (L2.integrable_inner (𝕜 := ℂ) (g.toLp 2) (h.toLp 2)).congr ?_
    filter_upwards [g.coeFn_toLp two_ne_zero, h.coeFn_toLp two_ne_zero] with x hg hh
    rw [hg, hh]
  set e := EuclideanSpace.basisFun ι ℝ
  set D : κ × ι → 𝓢(EuclideanSpace ℝ ι, ℂ) := fun q => ∂_{e q.2} (f q.1)
  set G : κ × ι → 𝓢(EuclideanSpace ℝ ι, ℂ) := fun q => 𝓕 (D q)
  -- On the Fourier side the derivative is multiplication by `2πi ξ_α`.
  have hG (q : κ × ι) (ξ : EuclideanSpace ℝ ι) :
      G q ξ = (2 * Real.pi * Complex.I * 𝓕 (f q.1) ξ) * (ξ q.2 : ℂ) := by
    simp only [G, D, SchwartzMap.fourier_lineDerivOp_apply, e, EuclideanSpace.inner_basisFun_real,
      smul_eq_mul]
    ring
  have hre (g h : 𝓢(EuclideanSpace ℝ ι, ℂ)) :
      ∫ x, (⟪g x, h x⟫_ℂ).re = ∫ ξ, (⟪𝓕 g ξ, 𝓕 h ξ⟫_ℂ).re := by
    have h₁ := Complex.reCLM.integral_comp_comm (hint g h)
    have h₂ := Complex.reCLM.integral_comp_comm (hint (𝓕 g) (𝓕 h))
    simp only [Complex.reCLM_apply] at h₁ h₂
    rw [h₁, h₂, integral_inner_fourier_fourier]
  have hnorm (q : κ × ι) : Integrable fun ξ => ‖G q ξ‖ ^ 2 :=
    ((G q).memLp 2 two_ne_zero).integrable_norm_pow two_ne_zero
  have hinner (q q' : κ × ι) : Integrable fun ξ => A q q' * (⟪G q ξ, G q' ξ⟫_ℂ).re :=
    (hint (G q) (G q')).re.const_mul _
  calc lam * ∑ q, ∫ x, ‖D q x‖ ^ 2 = lam * ∑ q, ∫ ξ, ‖G q ξ‖ ^ 2 := by
        simp only [G, integral_norm_sq_fourier]
    _ = ∫ ξ, lam * ∑ q, ‖G q ξ‖ ^ 2 := by
        rw [integral_const_mul, integral_finsetSum _ fun q _ => hnorm q]
    _ ≤ ∫ ξ, ∑ q, ∑ q', A q q' * (⟪G q ξ, G q' ξ⟫_ℂ).re := by
        refine integral_mono ((integrable_finsetSum _ fun q _ => hnorm q).const_mul lam)
          (integrable_finsetSum _ fun q _ => integrable_finsetSum _ fun q' _ => hinner q q')
          fun ξ => ?_
        have h := legendreHadamard_complex hA (fun i => 2 * Real.pi * Complex.I * 𝓕 (f i) ξ)
          fun α => ξ α
        simp only [mul_comm (starRingEnd ℂ _)] at h
        simp only [hG, RCLike.inner_apply]
        refine le_trans (le_of_eq ?_) h
        rw [mul_assoc lam, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
        simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    _ = ∑ q, ∑ q', A q q' * ∫ ξ, (⟪G q ξ, G q' ξ⟫_ℂ).re := by
        rw [integral_finsetSum _ fun q _ => integrable_finsetSum _ fun q' _ => hinner q q']
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [integral_finsetSum _ fun q' _ => hinner q q']
        simp only [integral_const_mul]
    _ = ∑ q, ∑ q', A q q' * ∫ x, (⟪D q x, D q' x⟫_ℂ).re := by
        refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun q' _ => ?_
        exact congrArg _ (hre (D q) (D q')).symm

/-- Gårding's inequality for smooth compactly supported maps under Lebesgue measure, from the one
for complex Schwartz maps. -/
private theorem garding_volume
    (hA : ∀ (ζ : κ → ℝ) (η : ι → ℝ), lam * (∑ i, ζ i ^ 2) * (∑ α, η α ^ 2) ≤
      (fun q : κ × ι => ζ q.1 * η q.2) ⬝ᵥ (A *ᵥ fun q : κ × ι => ζ q.1 * η q.2))
    {φ : EuclideanSpace ℝ ι → κ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    lam * ∫ x, ∑ q, classicalGradMatrix φ x q ^ 2 ≤
      ∫ x, classicalGradMatrix φ x ⬝ᵥ (A *ᵥ classicalGradMatrix φ x) := by
  set M := classicalGradMatrix φ with hMdef
  have hint (q q' : κ × ι) : Integrable fun x => M x q * M x q' :=
    hφ.integrable_comp_classicalGradMatrix (g := fun m => m q * m q') (by simp) hc (by fun_prop)
      (by simp)
  have hφi (i : κ) : ContDiff ℝ ∞ fun x => φ x i := contDiff_pi.1 hφ i
  have hci (i : κ) : HasCompactSupport fun x => (φ x i : ℂ) :=
    hc.mono fun x hx h0 => hx (by simp [h0])
  let g (i : κ) : 𝓢(EuclideanSpace ℝ ι, ℂ) :=
    (hci i).toSchwartzMap (Complex.ofRealCLM.contDiff.comp (hφi i))
  have hg (q : κ × ι) (x : EuclideanSpace ℝ ι) :
      ∂_{EuclideanSpace.basisFun ι ℝ q.2} (g q.1) x = (M x q : ℂ) := by
    have hd : DifferentiableAt ℝ (fun y => φ y q.1) x :=
      ((hφi q.1).differentiable (by simp)).differentiableAt
    have hcoe : ⇑(g q.1) = Complex.ofRealCLM ∘ fun y => φ y q.1 :=
      funext (HasCompactSupport.toSchwartzMap_toFun _ _)
    rw [lineDerivOp_apply_eq_fderiv, hcoe, hMdef,
      (Complex.ofRealCLM.hasFDerivAt.comp x hd.hasFDerivAt).fderiv,
      ((hφ.differentiable (by simp)) x).classicalGradMatrix_apply,
      ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply]
  have h := garding_schwartz hA g
  simp only [hg, Complex.norm_real, Real.norm_eq_abs, sq_abs, RCLike.inner_apply,
    Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re] at h
  rw [integral_dotProduct_mulVec A hint,
    integral_finsetSum _ fun q _ => by simpa only [sq] using hint q q]
  refine h.trans_eq (Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun q' _ => ?_)
  simp only [mul_comm (M _ q')]

/-- *Gårding's inequality for smooth compactly supported maps.* If the constant tensor {lean}`A`
satisfies the Legendre–Hadamard condition with constant $`\lambda`, then for every smooth compactly
supported $`\varphi : \mathbb{R}^d \to \mathbb{R}^N` and every additive Haar measure,
$`\int A\nabla\varphi : \nabla\varphi \ge \lambda \int |\nabla\varphi|^2`. -/
theorem garding_of_constant_of_hasCompactSupport {mu : Measure (EuclideanSpace ℝ ι)}
    [mu.IsAddHaarMeasure]
    (hA : ∀ (ζ : κ → ℝ) (η : ι → ℝ), lam * (∑ i, ζ i ^ 2) * (∑ α, η α ^ 2) ≤
      (fun q : κ × ι => ζ q.1 * η q.2) ⬝ᵥ (A *ᵥ fun q : κ × ι => ζ q.1 * η q.2))
    {φ : EuclideanSpace ℝ ι → κ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    lam * ∫ x, ∑ q, classicalGradMatrix φ x q ^ 2 ∂mu ≤
      ∫ x, classicalGradMatrix φ x ⬝ᵥ (A *ᵥ classicalGradMatrix φ x) ∂mu := by
  -- `mu` is a nonnegative multiple of Lebesgue measure.
  rw [Measure.isAddLeftInvariant_eq_smul mu volume]
  simp only [integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul, mul_left_comm lam]
  gcongr
  exact garding_volume hA hφ hc

open scoped Distributions in
/-- *Gårding's inequality for constant coefficients.* If the constant tensor {lean}`A` satisfies the
Legendre–Hadamard condition with constant $`\lambda`, then
$`\int_\Omega A\nabla u : \nabla u \ge \lambda \|\nabla u\|^2_{L^2(\Omega)}` for every
$`u \in H^1_0(\Omega)^N`, on every open set $`\Omega`, for every real $`\lambda` and every additive
Haar measure. -/
theorem garding_of_constant {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
    (Omega : Opens (EuclideanSpace ℝ ι))
    (hA : ∀ (ζ : κ → ℝ) (η : ι → ℝ), lam * (∑ i, ζ i ^ 2) * (∑ α, η α ^ 2) ≤
      (fun q : κ × ι => ζ q.1 * η q.2) ⬝ᵥ (A *ᵥ fun q : κ × ι => ζ q.1 * η q.2))
    (u : κ → W1p0 mu Omega 2) :
    lam * ∑ i, ‖W1p.gradient (u i : W1p mu Omega 2)‖ ^ 2 ≤
      systemEnergyForm (fun _ => A) 0 0 (fun i => (u i : W1p mu Omega 2))
        (fun i => (u i : W1p mu Omega 2)) := by
  -- The inequality is a closed condition on `H¹(Ω)^N`.
  let S : Set (κ → W1p mu Omega 2) :=
    {v | lam * ∑ i, ‖W1p.gradient (v i)‖ ^ 2 ≤ systemEnergyForm (fun _ => A) 0 0 v v}
  have hS : IsClosed S := isClosed_le
    (continuous_const.mul (continuous_finsetSum _ fun i _ =>
      ((W1p.gradient.continuous.comp (continuous_apply i)).norm.pow 2)))
    ((continuous_systemEnergyForm_const_zero_zero A).comp (continuous_id.prodMk continuous_id))
  -- It holds for families of test functions, by the inequality for smooth maps.
  let T : (κ → 𝓓(Omega, ℝ)) → κ → W1p mu Omega 2 :=
    fun ψ i => W1p.ofTestFunctionₗ mu Omega 2 (ψ i)
  have htest (ψ : κ → 𝓓(Omega, ℝ)) : T ψ ∈ S := by
    have h := garding_of_constant_of_hasCompactSupport (mu := mu) hA
      (TestFunction.contDiff_pi ψ)
      (hasCompactSupport_pi_iff.2 fun i => (ψ i).hasCompactSupport)
    rwa [← sum_norm_gradient_ofTestFunctionₗ_sq,
      ← systemEnergyForm_const_zero_zero_ofTestFunctionₗ] at h
  -- Families of test functions are dense in `H¹₀(Ω)^N`.
  have hu : (fun i => (u i : W1p mu Omega 2)) ∈ closure (Set.range T) := by
    -- `T` is `Pi.map` of the embedding, so its range is a product of ranges.
    rw [show Set.range T = _ from Set.range_piMap fun _ => W1p.ofTestFunctionₗ mu Omega 2,
      closure_pi_set]
    exact fun i _ => coe_w1p0Submodule (mu := mu) (Omega := Omega) (p := 2) ▸ (u i).property
  exact closure_minimal (Set.range_subset_iff.2 htest) hS hu

open scoped Distributions in
/-- *The constant in Gårding's inequality is optimal.* If a constant tensor {lean}`A` satisfies
$`\int_\Omega A\nabla u : \nabla u \ge \lambda \|\nabla u\|^2_{L^2(\Omega)}` for every
$`u \in H^1_0(\Omega)^N` on a nonempty open set $`\Omega`, then {lean}`A` satisfies the
Legendre–Hadamard condition with constant $`\lambda`. -/
theorem legendreHadamard_of_garding {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
    {Omega : Opens (EuclideanSpace ℝ ι)} (hΩ : (Omega : Set (EuclideanSpace ℝ ι)).Nonempty)
    (h : ∀ u : κ → W1p0 mu Omega 2,
      lam * ∑ i, ‖W1p.gradient (u i : W1p mu Omega 2)‖ ^ 2 ≤
        systemEnergyForm (fun _ => A) 0 0 (fun i => (u i : W1p mu Omega 2))
          (fun i => (u i : W1p mu Omega 2)))
    (ζ : κ → ℝ) (η : ι → ℝ) :
    lam * (∑ i, ζ i ^ 2) * (∑ α, η α ^ 2) ≤
      (fun q : κ × ι => ζ q.1 * η q.2) ⬝ᵥ (A *ᵥ fun q : κ × ι => ζ q.1 * η q.2) := by
  classical
  obtain ⟨x, hx⟩ := hΩ
  set B := (A - lam • 1).toContinuousLinearMap₂'
  have hB (ξ : κ × ι → ℝ) : B ξ ξ = ξ ⬝ᵥ (A *ᵥ ξ) - lam * (ξ ⬝ᵥ ξ) := by
    simp [B, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec]
  -- The bilinear form of `A - λ I` is nonnegative on gradients of test maps.
  have hnonneg (φ : EuclideanSpace ℝ ι → κ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
      (hs : tsupport φ ⊆ Omega) :
      0 ≤ ∫ y, B (classicalGradMatrix φ y) (classicalGradMatrix φ y) ∂mu := by
    -- The components of the test map `φ` are test functions on `Ω`.
    let Φ : 𝓓(Omega, κ → ℝ) := ⟨φ, hφ, hc, hs⟩
    have hu := h fun i =>
      ⟨W1p.ofTestFunctionₗ mu Omega 2 (TestFunction.postcompCLM (𝕜 := ℝ) (.proj i) Φ),
        W1p.ofTestFunctionₗ_mem_w1p0Submodule _⟩
    rw [sum_norm_gradient_ofTestFunctionₗ_sq, systemEnergyForm_const_zero_zero_ofTestFunctionₗ]
      at hu
    simp only [hB, Matrix.dotProduct_self_eq_sum_sq]
    rw [integral_sub
      (hφ.integrable_comp_classicalGradMatrix (g := fun ξ => ξ ⬝ᵥ (A *ᵥ ξ)) (by simp) hc
        (by fun_prop) (by simp))
      ((hφ.integrable_comp_classicalGradMatrix (g := fun ξ => ∑ q, ξ q ^ 2) (by simp) hc
        (by fun_prop) (by simp)).const_mul lam), integral_const_mul, sub_nonneg]
    exact hu
  -- Hence it is nonnegative on rank-one matrices, by Hadamard's oscillating test maps.
  have key := Omega.isOpen.legendreHadamard_of_integral_nonneg (μ := mu) (A := fun _ => B)
    continuousOn_const hnonneg hx ζ η
  rw [hB, Matrix.mul_dotProduct_mul, Matrix.dotProduct_self_eq_sum_sq,
    Matrix.dotProduct_self_eq_sum_sq, sub_nonneg, ← mul_assoc] at key
  exact key

end TauCeti.PDE
