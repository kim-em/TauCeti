/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.EndpointEstimates
public import TauCeti.Analysis.Sobolev.W1p.Density
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Analysis.Normed.Lp.ProdLp
import TauCeti.Analysis.Calculus.FDeriv.WithLp
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Normed.Operator.Extend
import scripts.DocRoles

set_option doc.verso true

/-!
# Flat traces in $`W^{1,p}`

For $`1 \le p < \infty`, restriction to the hyperplane $`\{a\} \times E` extends uniquely to a
bounded linear map {forward}`TauCeti.W1p.hyperplaneTrace` applied to $`hp` and $`a` from the weak
Sobolev space $`W^{1,p}(\mathbb{R} \times E)` to $`L^p(E)`. The ambient product has its Euclidean
norm, represented by {lean}`WithLp 2`. The trace agrees with restriction on test functions, has
operator norm at most $`p^{1 / p}`, and sends Sobolev convergence to convergence of boundary values.
The construction uses the whole-space test-function density theorem and Mathlib's
{name}`LinearMap.extendOfNorm`.

The estimate behind it is the $`L^r` trace inequality for compactly supported $`C^1` functions with
values in a real normed space,
$`\int \|u(a, y)\|^r \, dy \le \int_{x_1 > a} \left((r - 1) \|u\|^r + \|Du\|^r\right)` for
$`1 \le r` ({forward}`TauCeti.integral_hyperplane_norm_rpow_le_integral_halfSpace`), obtained by
integrating the one-dimensional estimate {name}`ContDiff.norm_rpow_le_integral_Ioi` over the normal
lines. For $`r = 2` its right side is the $`H^1` energy on the half-space, and for $`r = 1` it is
the $`L^1` norm of the gradient there. For a test function,
{forward}`TauCeti.integral_rpow_energy_eq_of_ae_eq` writes that right side as
$`(p - 1) \|u\|^p + \|\nabla u\|^p` in terms of $`L^p` norms.

This flat trace is the local model for boundary conditions on strips and on smooth domains.
No pointwise representative of an arbitrary Sobolev function is evaluated: agreement with
classical restriction is first proved on the dense space of test functions.

The proof follows L. C. Evans, _Partial Differential Equations_, Chapter 5, §5.5.
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory Set TopologicalSpace Topology
open scoped Distributions Gradient ENNReal

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E]

private theorem hyperplane_memLp (p : ℝ≥0∞) (a : ℝ)
    (φ : 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), ℝ)) :
    MemLp (fun y ↦ φ (WithLp.toLp 2 (a, y))) p volume := by
  have he : IsClosedEmbedding (fun y : E ↦ WithLp.toLp 2 (a, y)) :=
    WithLp.isClosedEmbedding_toLp_prodMk_left 2 a
  exact (φ.continuous.comp he.continuous).memLp_of_hasCompactSupport
    (φ.hasCompactSupport.comp_isClosedEmbedding he)

private def hyperplaneTestFunctionₗ (p : ℝ≥0∞) (a : ℝ) :
    𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), ℝ) →ₗ[ℝ] Lp ℝ p (volume : Measure E) where
  toFun φ := (hyperplane_memLp p a φ).toLp (fun y ↦ φ (WithLp.toLp 2 (a, y)))
  map_add' φ ψ := by
    rw [← MemLp.toLp_add]
    apply MemLp.toLp_congr
    exact Filter.Eventually.of_forall fun y ↦ by simp
  map_smul' c φ := by
    rw [← MemLp.toLp_const_smul]
    apply MemLp.toLp_congr
    exact Filter.Eventually.of_forall fun y ↦ by simp

section Estimate

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

omit [MeasurableSpace E] [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem rpow_energy_nonneg (u : WithLp 2 (ℝ × E) → G) {r : ℝ} (hr : 1 ≤ r)
    (x : WithLp 2 (ℝ × E)) : 0 ≤ (r - 1) * ‖u x‖ ^ r + ‖fderiv ℝ u x‖ ^ r :=
  add_nonneg (mul_nonneg (sub_nonneg.2 hr) (Real.rpow_nonneg (norm_nonneg _) _))
    (Real.rpow_nonneg (norm_nonneg (fderiv ℝ u x)) _)

omit [MeasurableSpace E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- *The one-dimensional trace estimate on a normal line.* For $`1 \le r` and a compactly supported
$`C^1` function {lean}`u` on $`\mathbb{R} \times E`, $`\|u(a, y)\|^r` is bounded by the integral of
$`(r - 1) \|u\|^r + \|Du\|^r` over the half-line $`t > a` of the normal line through $`(a, y)`. -/
private theorem norm_rpow_le_integral_Ioi_energy [NormedSpace ℝ E]
    {u : WithLp 2 (ℝ × E) → G} (hu : ContDiff ℝ 1 u) (hsupp : HasCompactSupport u)
    (a : ℝ) {r : ℝ} (hr : 1 ≤ r) (y : E) :
    ‖u (WithLp.toLp 2 (a, y))‖ ^ r ≤
      ∫ t : ℝ in Ioi a, ((r - 1) * ‖u (WithLp.toLp 2 (t, y))‖ ^ r +
        ‖fderiv ℝ u (WithLp.toLp 2 (t, y))‖ ^ r) := by
  set F : WithLp 2 (ℝ × E) → ℝ := fun x ↦ (r - 1) * ‖u x‖ ^ r + ‖fderiv ℝ u x‖ ^ r
  have hFc : Continuous F := hu.continuous_rpow_energy (zero_le_one.trans hr)
  have hs : HasCompactSupport F := hsupp.rpow_energy r
  have he : IsClosedEmbedding (fun t : ℝ ↦ WithLp.toLp 2 (t, y)) :=
    WithLp.isClosedEmbedding_toLp_prodMk_right 2 y
  have hg : ContDiff ℝ 1 (fun s : ℝ ↦ u (WithLp.toLp 2 (s, y))) :=
    hu.comp (WithLp.contDiff_toLp.comp (contDiff_id.prodMk contDiff_const))
  have hgs : HasCompactSupport (fun s : ℝ ↦ u (WithLp.toLp 2 (s, y))) :=
    hsupp.comp_isClosedEmbedding he
  have hd (t : ℝ) : deriv (fun s : ℝ ↦ u (WithLp.toLp 2 (s, y))) t =
      fderiv ℝ u (WithLp.toLp 2 (t, y)) (WithLp.toLp 2 (1, (0 : E))) :=
    (hasDerivAt_comp_toLp_fst (hu.differentiable one_ne_zero _)).deriv
  refine (hg.norm_rpow_le_integral_Ioi hgs a hr).trans (integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun t ↦ add_nonneg
      (mul_nonneg (sub_nonneg.2 hr) (Real.rpow_nonneg (norm_nonneg _) _))
      (Real.rpow_nonneg (norm_nonneg _) _))
    ((hFc.comp he.continuous).integrable_of_hasCompactSupport
      (hs.comp_isClosedEmbedding he)).integrableOn
    (Filter.Eventually.of_forall fun t ↦ ?_))
  have hb := (fderiv ℝ u (WithLp.toLp 2 (t, y))).le_opNorm (WithLp.toLp 2 (1, (0 : E)))
  simp only [WithLp.norm_toLp_fst, norm_one, mul_one] at hb
  simp only [hd t]
  gcongr

/-- *The one-sided flat $`L^r` trace inequality.* For $`1 \le r` and a compactly supported $`C^1`
function {lean}`u` on $`\mathbb{R} \times E` with values in a real normed space, the integral of
$`\|u\|^r` over the hyperplane $`\{a\} \times E` is bounded by the integral of
$`(r - 1) \|u\|^r + \|Du\|^r` over the half-space {lean}`{x : WithLp 2 (ℝ × E) | a < x.fst}`. -/
theorem integral_hyperplane_norm_rpow_le_integral_halfSpace
    {u : WithLp 2 (ℝ × E) → G} (hu : ContDiff ℝ 1 u) (hsupp : HasCompactSupport u)
    (a : ℝ) {r : ℝ} (hr : 1 ≤ r) :
    (∫ y : E, ‖u (WithLp.toLp 2 (a, y))‖ ^ r) ≤
      ∫ x : WithLp 2 (ℝ × E) in {x | a < (WithLp.ofLp x).1},
        (r - 1) * ‖u x‖ ^ r + ‖fderiv ℝ u x‖ ^ r := by
  set F : WithLp 2 (ℝ × E) → ℝ := fun x ↦ (r - 1) * ‖u x‖ ^ r + ‖fderiv ℝ u x‖ ^ r
  have hint : Integrable F volume :=
    (hu.continuous_rpow_energy (zero_le_one.trans hr)).integrable_of_hasCompactSupport
      (hsupp.rpow_energy r)
  have hprod : Integrable (fun z : ℝ × E ↦ F (WithLp.toLp 2 z)) (volume.prod volume) :=
    (WithLp.volume_preserving_toLp ℝ E).integrable_comp hint.aestronglyMeasurable |>.mpr hint
  have hprodR : Integrable (fun z : ℝ × E ↦ F (WithLp.toLp 2 z))
      ((volume.restrict (Ioi a)).prod volume) := by
    rw [Measure.restrict_prod_eq_prod_univ]
    exact hprod.integrableOn
  have hline (y : E) : ‖u (WithLp.toLp 2 (a, y))‖ ^ r ≤
      ∫ t : ℝ in Ioi a, F (WithLp.toLp 2 (t, y)) :=
    norm_rpow_le_integral_Ioi_energy hu hsupp a hr y
  -- Integrate the slice estimates and use the volume-preserving product coordinates.
  calc
    _ ≤ ∫ y : E, ∫ t : ℝ in Ioi a, F (WithLp.toLp 2 (t, y)) :=
      integral_mono_of_nonneg
        (Filter.Eventually.of_forall fun y ↦ Real.rpow_nonneg (norm_nonneg _) _)
        hprodR.integral_prod_right (Filter.Eventually.of_forall hline)
    _ = _ := by
      rw [← integral_prod_symm _ hprodR]
      rw [Measure.restrict_prod_eq_prod_univ, Set.prod_univ]
      simpa only [Measure.volume_eq_prod, Set.preimage_ofPred_eq, WithLp.ofLp_toLp,
        Set.Ioi] using
        (WithLp.volume_preserving_toLp ℝ E).setIntegral_preimage_emb
          (MeasurableEquiv.toLp 2 (ℝ × E)).measurableEmbedding F
          {x | a < (WithLp.ofLp x).1}

/-- *The flat $`L^r` trace inequality.* For $`1 \le r` and a compactly supported $`C^1` function
{lean}`u` on $`\mathbb{R} \times E` with values in a real normed space, the integral of $`\|u\|^r`
over the hyperplane $`\{a\} \times E` is bounded by the integral of $`(r - 1) \|u\|^r + \|Du\|^r`
over the whole space.
-/
theorem integral_hyperplane_norm_rpow_le_integral
    {u : WithLp 2 (ℝ × E) → G} (hu : ContDiff ℝ 1 u) (hsupp : HasCompactSupport u)
    (a : ℝ) {r : ℝ} (hr : 1 ≤ r) :
    (∫ y : E, ‖u (WithLp.toLp 2 (a, y))‖ ^ r) ≤
      ∫ x : WithLp 2 (ℝ × E), (r - 1) * ‖u x‖ ^ r + ‖fderiv ℝ u x‖ ^ r :=
  (integral_hyperplane_norm_rpow_le_integral_halfSpace hu hsupp a hr).trans
    (setIntegral_le_integral
      ((hu.continuous_rpow_energy (zero_le_one.trans hr)).integrable_of_hasCompactSupport
        (hsupp.rpow_energy r))
      (Filter.Eventually.of_forall (rpow_energy_nonneg u hr)))

end Estimate

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

omit [Fact (1 ≤ p)] in
/-- If {lean}`V` and {lean}`G` represent {lean}`u` and its gradient {lean}`μ`-almost everywhere, the
integral of the $`L^p` energy density $`(p - 1) |u|^p + \|Du\|^p` is $`(p - 1) \|V\|^p + \|G\|^p`.
With {lean}`μ` the volume restricted to a domain, this evaluates the right side of the flat trace
inequality on test functions. -/
theorem integral_rpow_energy_eq_of_ae_eq {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F] [MeasurableSpace F] {μ : Measure F}
    (hp : p ≠ ∞) {u : F → ℝ} {V : Lp ℝ p μ} {G : Lp F p μ} (hV : V =ᵐ[μ] u)
    (hG : G =ᵐ[μ] ∇ u) :
    ∫ x, (p.toReal - 1) * |u x| ^ p.toReal + ‖fderiv ℝ u x‖ ^ p.toReal ∂μ =
      (p.toReal - 1) * ‖V‖ ^ p.toReal + ‖G‖ ^ p.toReal := by
  rcases eq_or_ne p 0 with rfl | hp0
  · simp
  have hv : (fun x ↦ ‖V x‖ ^ p.toReal) =ᵐ[μ] fun x ↦ |u x| ^ p.toReal := by
    filter_upwards [hV] with x hx
    rw [hx, Real.norm_eq_abs]
  have hg : (fun x ↦ ‖G x‖ ^ p.toReal) =ᵐ[μ] fun x ↦ ‖fderiv ℝ u x‖ ^ p.toReal := by
    filter_upwards [hG] with x hx
    rw [hx, norm_gradient_eq_norm_fderiv]
  rw [integral_add ((((Lp.memLp V).integrable_norm_rpow hp0 hp).congr hv).const_mul _)
      (((Lp.memLp G).integrable_norm_rpow hp0 hp).congr hg), integral_const_mul,
    ← integral_congr_ae hv, ← integral_congr_ae hg, Lp.integral_norm_rpow_eq_norm_rpow hp0 hp,
    Lp.integral_norm_rpow_eq_norm_rpow hp0 hp]

/-- On test functions, the $`L^p` norm of the restriction to $`\{a\} \times E` is at most
$`p^{1 / p}` times the $`W^{1,p}` norm. -/
private theorem norm_hyperplaneTestFunction_le (hp : p ≠ ∞) (a : ℝ)
    (φ : 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), ℝ)) :
    ‖hyperplaneTestFunctionₗ p a φ‖ ≤
      p.toReal ^ p.toReal⁻¹ * ‖W1p.ofTestFunctionₗ volume ⊤ p φ‖ := by
  have hp1 : 1 ≤ p := Fact.out
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hr : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp hp1
  set w := W1p.ofTestFunctionₗ volume ⊤ p φ
  have hu : ContDiff ℝ 1 (φ : WithLp 2 (ℝ × E) → ℝ) := φ.contDiff.of_le (by simp)
  -- The three integrals in the trace inequality, as powers of `Lᵖ` norms.
  have htr : ‖hyperplaneTestFunctionₗ p a φ‖ ^ p.toReal =
      ∫ y : E, |φ (WithLp.toLp 2 (a, y))| ^ p.toReal := by
    rw [← Lp.integral_norm_rpow_eq_norm_rpow hp0 hp]
    apply integral_congr_ae
    filter_upwards [(hyperplane_memLp p a φ).coeFn_toLp] with y hy
    simp only [hyperplaneTestFunctionₗ, LinearMap.coe_mk, AddHom.coe_mk, hy, Real.norm_eq_abs]
  have henergy := integral_rpow_energy_eq_of_ae_eq hp (u := φ) (V := W1p.value w)
    (G := W1p.gradient w)
    (by rw [W1p.value_ofTestFunctionₗ]; exact testFunctionLp_apply_ae (mu := volume) p φ)
    (by rw [W1p.gradient_ofTestFunctionₗ]; exact gradientTestFunctionLp_apply_ae (mu := volume) p φ)
  simp only [Opens.coe_top, Measure.restrict_univ] at henergy
  have key := integral_hyperplane_norm_rpow_le_integral hu φ.hasCompactSupport a hr
  simp only [Real.norm_eq_abs] at key
  rw [henergy, ← htr] at key
  -- Both norms on the right are at most the Sobolev norm.
  exact Real.le_rpow_inv_mul_of_rpow_le hr (norm_nonneg _) (norm_nonneg _)
    (W1p.norm_value_le w) (W1p.norm_gradient_le w) key

/-- The $`L^p` trace on the hyperplane $`\{a\} \times E` of a whole-space $`W^{1,p}` function,
defined as the unique continuous extension of restriction of test functions. It is characterized by
{forward}`TauCeti.W1p.hyperplaneTrace_ofTestFunction_apply_ae` and
{forward}`TauCeti.W1p.hyperplaneTrace_unique`. The exponent is finite because test functions are
dense in $`W^{1,p}` only for $`p < \infty`. -/
def W1p.hyperplaneTrace (_hp : p ≠ ∞) (a : ℝ) :
    W1p (volume : Measure (WithLp 2 (ℝ × E))) ⊤ p →L[ℝ] Lp ℝ p (volume : Measure E) :=
  (hyperplaneTestFunctionₗ p a).extendOfNorm (W1p.ofTestFunctionₗ volume ⊤ p)

/-- On test functions, the hyperplane trace agrees almost everywhere with classical restriction. -/
theorem W1p.hyperplaneTrace_ofTestFunction_apply_ae (hp : p ≠ ∞) (a : ℝ)
    (φ : 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), ℝ)) :
    ∀ᵐ y ∂(volume : Measure E),
      W1p.hyperplaneTrace hp a (W1p.ofTestFunctionₗ volume ⊤ p φ) y =
        φ (WithLp.toLp 2 (a, y)) := by
  rw [W1p.hyperplaneTrace, LinearMap.extendOfNorm_eq
    (W1p.denseRange_ofTestFunctionₗ_top (mu := (volume : Measure (WithLp 2 (ℝ × E)))) (p := p) hp)
    ⟨p.toReal ^ p.toReal⁻¹, norm_hyperplaneTestFunction_le hp a⟩]
  exact (hyperplane_memLp p a φ).coeFn_toLp

/-- The flat trace has norm at most $`p^{1 / p}` times the whole-space $`W^{1,p}` norm. -/
theorem W1p.norm_hyperplaneTrace_le (hp : p ≠ ∞) (a : ℝ)
    (u : W1p (volume : Measure (WithLp 2 (ℝ × E))) ⊤ p) :
    ‖W1p.hyperplaneTrace hp a u‖ ≤ p.toReal ^ p.toReal⁻¹ * ‖u‖ :=
  (hyperplaneTestFunctionₗ p a).norm_extendOfNorm_apply_le
    (W1p.denseRange_ofTestFunctionₗ_top (mu := (volume : Measure (WithLp 2 (ℝ × E)))) (p := p) hp) _
    (norm_hyperplaneTestFunction_le hp a) u

/-- The operator norm of the hyperplane trace is at most $`p^{1 / p}`. -/
theorem W1p.opNorm_hyperplaneTrace_le (hp : p ≠ ∞) (a : ℝ) :
    ‖W1p.hyperplaneTrace (E := E) (p := p) hp a‖ ≤ p.toReal ^ p.toReal⁻¹ :=
  LinearMap.opNorm_extendOfNorm_le (f := hyperplaneTestFunctionₗ p a)
    (W1p.denseRange_ofTestFunctionₗ_top (mu := (volume : Measure (WithLp 2 (ℝ × E)))) (p := p) hp)
    (by positivity) (norm_hyperplaneTestFunction_le hp a)

/-- A continuous linear boundary operator agreeing with restriction on every test function is
the hyperplane trace. -/
theorem W1p.hyperplaneTrace_unique (hp : p ≠ ∞) (a : ℝ)
    (T : W1p (volume : Measure (WithLp 2 (ℝ × E))) ⊤ p →L[ℝ] Lp ℝ p (volume : Measure E))
    (hT : ∀ φ : 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), ℝ),
      ∀ᵐ y ∂(volume : Measure E), T (W1p.ofTestFunctionₗ volume ⊤ p φ) y =
        φ (WithLp.toLp 2 (a, y))) : T = W1p.hyperplaneTrace hp a := by
  apply Eq.symm
  unfold W1p.hyperplaneTrace
  refine LinearMap.extendOfNorm_unique
    (W1p.denseRange_ofTestFunctionₗ_top (mu := (volume : Measure (WithLp 2 (ℝ × E)))) (p := p) hp) _
    (norm_hyperplaneTestFunction_le hp a) T ?_
  ext φ
  filter_upwards [hT φ, (hyperplane_memLp p a φ).coeFn_toLp] with y ht hf
  exact ht.trans hf.symm

end TauCeti
