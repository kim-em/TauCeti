/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Analysis.Matrix.Contraction
public import TauCeti.Topology.Algebra.Module.Trace
public import TauCeti.Analysis.PDE.Regularity.Hessian.ConstantCoefficient
public import TauCeti.Analysis.Sobolev.Wkp.Basic
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.Analysis.Sobolev.Wkp.Density
import TauCeti.Analysis.Sobolev.Wkp.Laplacian
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.Lp.Trace
import scripts.DocRoles

set_option doc.verso true

/-!
# The Calderón–Zygmund estimate for strong solutions in $`W^{2,p}` of the whole space

For $`1 < p < \infty`, this file proves the $`W^{2,p}` estimate of the Hessian on the whole space
for constant-coefficient operators on $`\mathbb{R}^n`, and for the Laplacian on every
finite-dimensional real inner product space $`V`. Here $`D^2u` is the highest recorded weak
derivative {name}`TauCeti.Wkp.iteratedGradient` applied to $`1` and $`u`, the weak Hessian as an
$`L^p` field of endomorphisms with the operator norm, so that $`\langle D^2u(x)\, e_i, e_j \rangle`
is the weak second derivative $`\partial_i \partial_j u`.

* *Constant coefficients*
  ({forward}`TauCeti.exists_norm_iteratedGradient_le_mul_norm_of_sum_mul_inner_eq`). There is a
  constant $`C`, depending only on $`n` and $`p`, such that for every matrix $`A` with
  $`\lambda \|\xi\|^2 \le \xi^T A \xi` and $`0 < \lambda`, every $`u \in W^{2,p}(\mathbb{R}^n)` with
  $`\sum_{ij} A_{ij} \partial_i \partial_j u = f \in L^p(\mathbb{R}^n)` almost everywhere satisfies
  $`\|D^2u\|_{L^p} \le (C / \lambda) \|f\|_{L^p}`.
* *The Laplacian*. There is a constant $`C`, depending only on $`V` and $`p`, such that
  $`\|D^2u\|_{L^p} \le C \|f\|_{L^p}` for every $`u \in W^{2,p}(V)` and $`f \in L^p(V)` with
  $`\Delta u = f`. The equation $`\Delta u = f` is taken either strongly, the trace of the weak
  Hessian of $`u` being $`f` in $`L^p`
  ({forward}`TauCeti.exists_norm_iteratedGradient_le_mul_norm_of_traceCLM_compLpL_eq`), or against
  test functions, $`\int \Delta\varphi \cdot u = \int \varphi \cdot f` for every
  $`\varphi \in C_c^{\infty}(V)`
  ({forward}`TauCeti.exists_norm_iteratedGradient_le_mul_norm_of_integral_laplacian_smul_eq`); the
  two agree by {name}`TauCeti.Wkp.forall_integral_laplacian_smul_value_eq_iff`. Stating this on a
  general $`V` rather than on $`\mathbb{R}^n` lets it apply on products such as
  $`\mathbb{R} \times E`, where half-spaces are described.

On an open set $`\Omega \subseteq V`, a non-divergence-form operator
$`u \mapsto \operatorname{tr}(A \circ D^2u) + \langle b, \nabla u \rangle + c u` with bounded
measurable coefficients is a bounded operator $`W^{2,p}(\Omega) \to L^p(\Omega)`
({forward}`TauCeti.exists_continuousLinearMap_traceCLM_comp_add_inner_add_mul`).

## The argument

For Schwartz functions the constant-coefficient estimate is
{name}`TauCeti.PDE.exists_eLpNorm_iteratedFDeriv_two_le_eLpNorm_sum_smul_fderiv_fderiv_real` and the
estimate for the Laplacian is
{name}`TauCeti.exists_eLpNorm_iteratedFDeriv_two_le_eLpNorm_laplacian_real`, the singular integral
estimates for the Hessian, and test functions are Schwartz functions. Both sides of each estimate
are continuous on $`W^{2,p}`: $`D^2u` is a continuous projection, and
$`D^2u \mapsto \sum_{ij} A_{ij} \langle D^2u\, e_i, e_j \rangle` and $`D^2u \mapsto tr D^2u` are
continuous linear functionals ({forward_lean}`Matrix.contraction A` and
{forward_lean (ns := TauCeti)}`traceCLM`) applied pointwise. For a test function $`\varphi` the
trace of the Hessian is $`\Delta\varphi`
({name}`TauCeti.Wkp.trace_iteratedGradient_ofTestFunctionₗ_ae_eq`). Test functions are dense in
$`W^{2,p}` of the whole space for $`p < \infty`
({name}`TauCeti.Wkp.denseRange_ofTestFunctionₗ_top`), so the estimates hold on all of $`W^{2,p}`.

## References

* D. Gilbarg, N. S. Trudinger, _Elliptic Partial Differential Equations of Second Order_,
  Theorem 9.9 and §9.4.
* E. M. Stein, _Singular Integrals and Differentiability Properties of Functions_, Chapter III,
  §1.3.
-/

public section

noncomputable section

namespace TauCeti

open Filter InnerProductSpace MeasureTheory TopologicalSpace
open scoped ENNReal NNReal Laplacian Distributions SchwartzMap Topology

variable {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The Hessian of a test function {lean}`φ`, regarded as an element of $`W^{2,p}(\mathbb{R}^n)`,
contracted with a matrix {lean}`A` is $`\sum_{ij} A_{ij} \partial_i \partial_j \varphi` almost
everywhere. -/
private theorem contraction_compLpL_iteratedGradient_ofTestFunctionₗ_ae_eq
    (A : Matrix (Fin n) (Fin n) ℝ) (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ)) :
    ((Matrix.contraction A).compLpL p _ (Wkp.iteratedGradient 1
      (Wkp.ofTestFunctionₗ (mu := volume) (p := p) 2 φ)) : EuclideanSpace ℝ (Fin n) → ℝ)
        =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
          ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n)))]
      fun x => ∑ i, ∑ j, A i j • fderiv ℝ (fderiv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ)) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  filter_upwards [(Matrix.contraction A).coeFn_compLpL (Wkp.iteratedGradient 1
      (Wkp.ofTestFunctionₗ (mu := volume) (p := p) 2 φ)),
    iteratedGradientTestFunctionLp_apply_ae (mu := volume) p 1 φ] with x hx hHx
  rw [hx, Matrix.contraction_apply, Wkp.iteratedGradient_ofTestFunctionₗ 1 φ, hHx,
    iteratedGradientTestFunction_def]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [smul_eq_mul, inner_iteratedGradientChain_one_apply]

/-- An $`L^p` bound on the classical Hessian of a test function {lean}`φ` bounds the weak Hessian of
{lean}`φ`, regarded as an element of $`W^{2,p}(\mathbb{R}^n)`. -/
private theorem norm_iteratedGradient_ofTestFunctionₗ_le {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {c : ℝ} (hc : 0 ≤ c) {L : V → ℝ} (hL : eLpNorm L p volume ≠ ∞) (φ : 𝓓((⊤ : Opens V), ℝ))
    (h : eLpNorm (iteratedFDeriv ℝ 2 (φ : V → ℝ)) p volume ≤
      ENNReal.ofReal c * eLpNorm L p volume) :
    ‖Wkp.iteratedGradient 1 (Wkp.ofTestFunctionₗ (mu := volume) (p := p) 2 φ)‖ ≤
      c * lpNorm L p volume := by
  have hφ : ContDiff ℝ 2 (φ : V → ℝ) := φ.contDiff.of_le (by simp)
  rw [Wkp.norm_iteratedGradient_eq_lpNorm_of_contDiffOn 1 _ hφ.contDiffOn
    (by rw [Wkp.value_ofTestFunctionₗ]; exact testFunctionLp_apply_ae p φ), Opens.coe_top,
    Measure.restrict_univ]
  calc lpNorm (iteratedFDeriv ℝ (1 + 1) (φ : V → ℝ)) p volume
      ≤ (ENNReal.ofReal c * eLpNorm L p volume).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hL) h
    _ = c * lpNorm L p volume := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc, lpNorm]

/-- *The Calderón–Zygmund estimate for constant coefficients in $`W^{2,p}(\mathbb{R}^n)`.* Let
$`1 < p < \infty`, in any dimension {lean}`n`. There is a constant $`C`, depending only on {lean}`n`
and {lean}`p`, such that for every matrix $`A` with $`\lambda \|\xi\|^2 \le \xi^T A \xi` and
$`0 < \lambda`, every $`u \in W^{2,p}(\mathbb{R}^n)` solving
$`\sum_{ij} A_{ij} \partial_i \partial_j u = f` almost everywhere, with $`f \in L^p(\mathbb{R}^n)`,
satisfies

$`\|D^2u\|_{L^p} \le (C / \lambda) \|f\|_{L^p}`,

where $`D^2u` is the weak Hessian {name}`TauCeti.Wkp.iteratedGradient` applied to $`1` and $`u`,
with the operator norm on endomorphisms of $`\mathbb{R}^n`. -/
theorem exists_norm_iteratedGradient_le_mul_norm_of_sum_mul_inner_eq
    (hp : 1 < p) (hp_top : p ≠ ∞) :
    ∃ C : ℝ≥0, ∀ {A : Matrix (Fin n) (Fin n) ℝ} {lam : ℝ}, 0 < lam →
      (∀ ξ : EuclideanSpace ℝ (Fin n), lam * ‖ξ‖ ^ 2 ≤ A.toQuadraticForm' ξ) →
      ∀ (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ p 2)
        (f : Lp ℝ p ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
          (⊤ : Opens (EuclideanSpace ℝ (Fin n))))),
        (∀ᵐ x, ∑ i, ∑ j, A i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
          EuclideanSpace.single j 1⟫_ℝ = f x) →
        ‖Wkp.iteratedGradient 1 u‖ ≤ C / lam * ‖f‖ := by
  obtain ⟨C, hC⟩ :=
    PDE.exists_eLpNorm_iteratedFDeriv_two_le_eLpNorm_sum_smul_fderiv_fderiv_real hp hp_top
  refine ⟨C, fun {A lam} hlam hA u f hf => ?_⟩
  set T := Matrix.contraction A
  have hvol : ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
      ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n)))) = volume := by
    rw [Opens.coe_top, Measure.restrict_univ]
  -- The equation says that `f` is the contraction of the weak Hessian with `A`.
  have hTf : T.compLpL p _ (Wkp.iteratedGradient 1 u) = f := by
    refine Lp.ext ?_
    filter_upwards [T.coeFn_compLpL (Wkp.iteratedGradient 1 u), ae_restrict_of_ae hf]
      with x hx hfx
    rw [hx, Matrix.contraction_apply, hfx]
  rw [← hTf]
  -- Both sides are continuous on `W^{2,p}(ℝⁿ)`, so it suffices to treat test functions.
  refine (Wkp.denseRange_ofTestFunctionₗ_top hp_top 2).induction_on u
    (isClosed_le ?_ ?_) fun φ => ?_
  · simp only [← Wkp.iteratedGradientL_apply]
    exact (Wkp.iteratedGradientL 1).continuous.norm
  · simp only [← Wkp.iteratedGradientL_apply]
    exact continuous_const.mul ((T.compLpL p _).continuous.comp
      (Wkp.iteratedGradientL 1).continuous).norm
  -- For a test function, the right side is the norm of `∑ᵢⱼ Aᵢⱼ ∂ᵢ∂ⱼφ`, and the estimate is the
  -- one for Schwartz functions.
  obtain ⟨L, hL⟩ : ∃ L : EuclideanSpace ℝ (Fin n) → ℝ, L = fun x => ∑ i, ∑ j, A i j •
    fderiv ℝ (fderiv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ)) x
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := ⟨_, rfl⟩
  have hae := contraction_compLpL_iteratedGradient_ofTestFunctionₗ_ae_eq (p := p) A φ
  rw [← hL] at hae
  have hLfin : eLpNorm L p volume ≠ ∞ := by
    rw [← hvol, ← eLpNorm_congr_ae hae]
    exact Lp.eLpNorm_ne_top _
  have h : eLpNorm (iteratedFDeriv ℝ 2 (φ : EuclideanSpace ℝ (Fin n) → ℝ)) p volume ≤
      ENNReal.ofReal (C / lam) * eLpNorm L p volume := by
    have hcoe : ⇑(φ.hasCompactSupport.toSchwartzMap φ.contDiff) = φ :=
      funext (HasCompactSupport.toSchwartzMap_toFun _ _)
    have := hC hlam hA (φ.hasCompactSupport.toSchwartzMap φ.contDiff)
    rwa [hcoe, ← hL] at this
  have hTH : ‖T.compLpL p _ (Wkp.iteratedGradient 1
      (Wkp.ofTestFunctionₗ (mu := volume) (p := p) 2 φ))‖ = lpNorm L p volume := by
    rw [Lp.norm_eq_lpNorm_of_ae_eq hae, hvol]
  rw [hTH]
  exact norm_iteratedGradient_ofTestFunctionₗ_le (by positivity) hLfin φ h

section InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- *The Calderón–Zygmund estimate for strong solutions in $`W^{2,p}`.* Let $`1 < p < \infty`, and
let {lean}`V` be a finite-dimensional real inner product space with its volume measure. There is a
constant $`C` such that every $`u \in W^{2,p}(V)` solving $`\Delta u = f` with $`f \in L^p(V)`
strongly, in the sense that the trace of the weak Hessian of $`u` is $`f` in $`L^p`, satisfies

$`\|D^2u\|_{L^p} \le C \|f\|_{L^p}`,

where $`D^2u` is the weak Hessian {name}`TauCeti.Wkp.iteratedGradient` applied to $`1` and $`u`,
with the operator norm on endomorphisms of {lean}`V`. -/
theorem exists_norm_iteratedGradient_le_mul_norm_of_traceCLM_compLpL_eq
    (hp : 1 < p) (hp_top : p ≠ ∞) :
    ∃ C : ℝ≥0, ∀ (u : Wkp (volume : Measure V) ⊤ p 2)
      (f : Lp ℝ p ((volume : Measure V).restrict (⊤ : Opens V))),
      (traceCLM ℝ V).compLpL p _ (Wkp.iteratedGradient 1 u) = f →
      ‖Wkp.iteratedGradient 1 u‖ ≤ C * ‖f‖ := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_iteratedFDeriv_two_le_eLpNorm_laplacian_real (V := V) hp hp_top
  refine ⟨C, fun u f hf => ?_⟩
  subst hf
  set T := (traceCLM ℝ V).compLpL p ((volume : Measure V).restrict ((⊤ : Opens V) : Set V))
  -- Both sides are continuous on `W^{2,p}(V)`, so it suffices to treat test functions.
  refine (Wkp.denseRange_ofTestFunctionₗ_top hp_top 2).induction_on u
    (isClosed_le ?_ ?_) fun φ => ?_
  · simp only [← Wkp.iteratedGradientL_apply]
    exact (Wkp.iteratedGradientL 1).continuous.norm
  · simp only [← Wkp.iteratedGradientL_apply]
    exact continuous_const.mul (T.continuous.comp (Wkp.iteratedGradientL 1).continuous).norm
  -- For a test function, the right side is the norm of `Δφ`, and the estimate is the one for
  -- Schwartz functions.
  have hvol : (volume : Measure V).restrict ((⊤ : Opens V) : Set V) = volume := by
    rw [Opens.coe_top, Measure.restrict_univ]
  have hae : (T (Wkp.iteratedGradient 1 (Wkp.ofTestFunctionₗ (mu := volume) (p := p) 2 φ)) :
      V → ℝ) =ᵐ[(volume : Measure V).restrict ((⊤ : Opens V) : Set V)] Δ (φ : V → ℝ) := by
    filter_upwards [(traceCLM ℝ V).coeFn_compLpL (Wkp.iteratedGradient 1
        (Wkp.ofTestFunctionₗ (mu := volume) (p := p) 2 φ)),
      Wkp.trace_iteratedGradient_ofTestFunctionₗ_ae_eq (mu := volume) (p := p) φ] with x hx hΔ
    rw [hx, traceCLM_apply, hΔ]
  have hLfin : eLpNorm (Δ (φ : V → ℝ)) p volume ≠ ∞ := by
    rw [← hvol, ← eLpNorm_congr_ae hae]
    exact Lp.eLpNorm_ne_top _
  have h : eLpNorm (iteratedFDeriv ℝ 2 (φ : V → ℝ)) p volume ≤
      ENNReal.ofReal C * eLpNorm (Δ (φ : V → ℝ)) p volume := by
    set ψ := φ.hasCompactSupport.toSchwartzMap φ.contDiff
    have hcoe : ⇑ψ = φ := funext (HasCompactSupport.toSchwartzMap_toFun _ _)
    have hΔ : ⇑(Δ ψ : 𝓢(V, ℝ)) = Δ (φ : V → ℝ) := funext fun x => by
      rw [SchwartzMap.laplacian_apply, hcoe]
    rw [ENNReal.ofReal_coe_nnreal, ← hΔ, ← hcoe]
    exact hC ψ
  have hTH : ‖T (Wkp.iteratedGradient 1 (Wkp.ofTestFunctionₗ (mu := volume) (p := p) 2 φ))‖ =
      lpNorm (Δ (φ : V → ℝ)) p volume := by
    rw [Lp.norm_eq_lpNorm_of_ae_eq hae, hvol]
  rw [hTH]
  exact norm_iteratedGradient_ofTestFunctionₗ_le C.coe_nonneg hLfin φ h

/-- *The Calderón–Zygmund estimate in $`W^{2,p}`, against test functions.* Let $`1 < p < \infty`,
and let {lean}`V` be a finite-dimensional real inner product space with its volume measure. There is
a constant $`C` such that every $`u \in W^{2,p}(V)` solving $`\Delta u = f` with $`f \in L^p(V)`, in
the sense that $`\int \Delta\varphi \cdot u = \int \varphi \cdot f` for every test function
$`\varphi`, satisfies

$`\|D^2u\|_{L^p} \le C \|f\|_{L^p}`,

where $`D^2u` is the weak Hessian {name}`TauCeti.Wkp.iteratedGradient` applied to $`1` and $`u`,
with the operator norm on endomorphisms of {lean}`V`. -/
theorem exists_norm_iteratedGradient_le_mul_norm_of_integral_laplacian_smul_eq
    (hp : 1 < p) (hp_top : p ≠ ∞) :
    ∃ C : ℝ≥0, ∀ (u : Wkp (volume : Measure V) ⊤ p 2)
      (f : Lp ℝ p ((volume : Measure V).restrict (⊤ : Opens V))),
      (∀ φ : 𝓓((⊤ : Opens V), ℝ), ∫ x, Δ (φ : V → ℝ) x • Wkp.value 2 u x = ∫ x, φ x • f x) →
      ‖Wkp.iteratedGradient 1 u‖ ≤ C * ‖f‖ := by
  obtain ⟨C, hC⟩ := exists_norm_iteratedGradient_le_mul_norm_of_traceCLM_compLpL_eq (V := V) hp
    hp_top
  refine ⟨C, fun u f hf => hC u f ?_⟩
  -- A solution against test functions is a strong solution: the trace of its weak Hessian is `f`.
  have hloc : LocallyIntegrableOn (f : V → ℝ) ⊤ volume :=
    (((Lp.memLp f).locallyIntegrable Fact.out).mono_measure
      (by rw [Opens.coe_top, Measure.restrict_univ])).locallyIntegrableOn _
  refine Lp.ext ?_
  filter_upwards [(traceCLM ℝ V).coeFn_compLpL (Wkp.iteratedGradient 1 u),
    (Wkp.forall_integral_laplacian_smul_value_eq_iff u hloc).1 hf] with x hx htr
  rw [hx, traceCLM_apply, htr]

/-- *A non-divergence-form operator with bounded measurable coefficients is bounded on $`W^{2,p}`.*
Let {lean}`A`, {lean}`b` and {lean}`c` be almost everywhere strongly measurable on $`\Omega`, with
$`\|A x\| \le \Lambda`, $`\|b x\| \le \beta` and $`|c x| \le \gamma` almost everywhere. Then
$`u \mapsto \operatorname{tr}(A \circ D^2u) + \langle b, \nabla u \rangle + c u` is a continuous
linear map $`W^{2,p}(\Omega) \to L^p(\Omega)`. -/
theorem exists_continuousLinearMap_traceCLM_comp_add_inner_add_mul {μ : Measure V}
    [μ.IsAddHaarMeasure] {Omega : Opens V} {A : V → V →L[ℝ] V} {b : V → V} {c : V → ℝ}
    {Λ β γ : ℝ} (hA : AEStronglyMeasurable A (μ.restrict Omega))
    (hAΛ : ∀ᵐ x ∂μ.restrict Omega, ‖A x‖ ≤ Λ) (hb : AEStronglyMeasurable b (μ.restrict Omega))
    (hbβ : ∀ᵐ x ∂μ.restrict Omega, ‖b x‖ ≤ β) (hc : AEStronglyMeasurable c (μ.restrict Omega))
    (hcγ : ∀ᵐ x ∂μ.restrict Omega, |c x| ≤ γ) :
    ∃ T : Wkp μ Omega p 2 →L[ℝ] Lp ℝ p (μ.restrict Omega),
      ∀ u, ∀ᵐ x ∂μ.restrict Omega,
        T u x = traceCLM ℝ V (A x ∘L Wkp.iteratedGradient 1 u x) +
          ⟪b x, Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) x⟫_ℝ + c x * Wkp.value 2 u x := by
  obtain ⟨T₁, hT₁⟩ := exists_continuousLinearMap_traceCLM_comp (p := p) hA hAΛ
  -- The lower-order terms are pointwise pairings with the `L^∞` classes of `b` and `c`.
  have hb' := memLp_top_of_bound hb β hbβ
  have hc' := memLp_top_of_bound hc γ (hcγ.mono fun x hx => by rwa [Real.norm_eq_abs])
  set B := (innerSL ℝ : V →L[ℝ] V →L[ℝ] ℝ).holderL (μ.restrict Omega) ∞ p p (hb'.toLp b)
  set M := (ContinuousLinearMap.mul ℝ ℝ).holderL (μ.restrict Omega) ∞ p p (hc'.toLp c)
  refine ⟨T₁.comp (Wkp.iteratedGradientL 1) +
    B.comp ((Wkp.iteratedGradientL 0).comp (Wkp.lowerOrderL 1)) + M.comp (Wkp.valueL 2),
    fun u => ?_⟩
  filter_upwards [Lp.coeFn_add (T₁ (Wkp.iteratedGradientL 1 u) +
      B (Wkp.iteratedGradientL 0 (Wkp.lowerOrderL 1 u))) (M (Wkp.valueL 2 u)),
    Lp.coeFn_add (T₁ (Wkp.iteratedGradientL 1 u))
      (B (Wkp.iteratedGradientL 0 (Wkp.lowerOrderL 1 u))),
    hT₁ (Wkp.iteratedGradientL 1 u),
    (innerSL ℝ : V →L[ℝ] V →L[ℝ] ℝ).coeFn_holder (r := p) (hb'.toLp b)
      (Wkp.iteratedGradientL 0 (Wkp.lowerOrderL 1 u)),
    (ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := p) (hc'.toLp c) (Wkp.valueL 2 u),
    hb'.coeFn_toLp, hc'.coeFn_toLp] with x h1 h2 h3 h4 h5 h6 h7
  simp only [add_apply, ContinuousLinearMap.comp_apply, B, M,
    ContinuousLinearMap.holderL_apply_apply, Wkp.iteratedGradientL_apply 1 u,
    Wkp.lowerOrderL_apply 1 u, Wkp.iteratedGradientL_apply 0 (Wkp.lowerOrder 1 u),
    Wkp.valueL_apply 2 u] at h1 h2 h3 h4 h5 ⊢
  simp only [h1, Pi.add_apply, h2, h3, h4, h5, h6, h7, ContinuousLinearMap.mul_apply']
  rw [innerSL_apply_apply]

end InnerProductSpace

end TauCeti
