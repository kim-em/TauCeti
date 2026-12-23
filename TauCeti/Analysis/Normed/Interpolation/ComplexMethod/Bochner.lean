/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
public import TauCeti.Analysis.Normed.Interpolation.Bochner
public import TauCeti.Analysis.Normed.Interpolation.ComplexMethod.Basic
import TauCeti.Analysis.Normed.Interpolation.ComplexMethod.Density
public import TauCeti.Analysis.Normed.Interpolation.PiLp
import TauCeti.Analysis.Normed.Interpolation.ComplexMethod.Map
import TauCeti.Analysis.Normed.Interpolation.ComplexMethod.PiLp
import TauCeti.Analysis.SpecialFunctions.Pow.ENorm
import TauCeti.Data.ENNReal.InterpolatedExponent
import TauCeti.MeasureTheory.Function.Lp.IntermediateExponent
import TauCeti.MeasureTheory.Function.Lp.LiftSimpleFunc
import TauCeti.MeasureTheory.Function.Lp.PiLp
import scripts.DocRoles

set_option doc.verso true

/-!
# Complex interpolation of Bochner spaces

Let $`(X_0, X_1)` be a compatible couple of complex Banach spaces, $`1 \le p_0, p_1 \le \infty`,
$`0 \le \theta \le 1` and $`1 / p = (1 - \theta) / p_0 + \theta / p_1` with $`p < \infty`. Every
$`f \in L^p(\mu; [X_0, X_1]_{\theta})` lies in the complex interpolation space of the Bochner couple
$`(L^{p_0}(\mu; X_0), L^{p_1}(\mu; X_1))` ({name}`TauCeti.CompatibleCouple.bochnerCouple`), with

$`\|f\|_{[L^{p_0}(X_0), L^{p_1}(X_1)]_{\theta}} \le \|f\|_{L^p([X_0, X_1]_{\theta})}`.

This is one of the two inclusions of the isometry
$`[L^{p_0}(\mu; X_0), L^{p_1}(\mu; X_1)]_{\theta} = L^p(\mu; [X_0, X_1]_{\theta})` (Bergh–Löfström,
Theorem 5.1.2). For a single fibre $`X_0 = X_1 = E` the corresponding inclusion is
{name (scope := "TauCeti.Analysis.Normed.Interpolation.ComplexMethod.Lebesgue")}`TauCeti.CompatibleCouple.lpToLebesgueComplexMethod`.
The measure is arbitrary.

For the reverse inclusion, this file reduces simple functions to finite sequences. For pairwise
disjoint measurable sets $`A i` of finite measure, the map

$`f \mapsto (\mu(A i)^{1 / p} \frac{1}{\mu(A i)} \int_{A i} f)_i`,

with the convention that the coordinate on a cell of measure zero is $`0`, is a contraction
$`[L^{p_0}(\mu; X_0), L^{p_1}(\mu; X_1)]_{\theta} \to [\mathcal{l}^{p_0}(X_0), \mathcal{l}^{p_1}(X_1)]_{\theta}`
for every $`1 \le p_0, p_1 \le \infty`. When $`p < \infty`, it sends a simple function
$`\sum_i \mathbb{1}_{A i} x i` to $`(\mu(A i)^{1 / p} x i)_i`. For every $`p`, each value $`x i` on
a cell of positive measure lies in $`[X_0, X_1]_{\theta}`, with
$`\mu(A i)^{1 / p} \|x i\|_{\theta} \le \|f\|_{[L^{p_0}(X_0), L^{p_1}(X_1)]_{\theta}}`. The reverse
norm inequality for finite $`\mathcal{l}^p` sums,
$`\|(\|u i\|_{\theta})_i\|_{\mathcal{l}^p} \le \|u\|_{[\mathcal{l}^{p_0}(X_0), \mathcal{l}^{p_1}(X_1)]_{\theta}}`,
is not proved here. Combined with it, the contraction would bound
$`\|f\|_{L^p([X_0, X_1]_{\theta})}` by the interpolation norm of a simple function.

## Main declarations

* {forward}`TauCeti.CompatibleCouple.lpToBochnerComplexMethod`: the inclusion
  $`L^p(\mu; [X_0, X_1]_{\theta}) \to [L^{p_0}(\mu; X_0), L^{p_1}(\mu; X_1)]_{\theta}`, a continuous
  linear map of norm at most one
  ({forward (full := TauCeti.CompatibleCouple.norm_lpToBochnerComplexMethod_le)}`norm_lpToBochnerComplexMethod_le`).
  It lies over the embedding of $`L^p(\mu; X_0 + X_1)` into $`L^1 + L^{\infty}`
  ({forward (full := TauCeti.CompatibleCouple.sumSpaceEmbed_toSum_lpToBochnerComplexMethod)}`sumSpaceEmbed_toSum_lpToBochnerComplexMethod`),
  and is injective.
* {forward}`TauCeti.CompatibleCouple.lpToBochnerComplexMethod_eq_ofInter_iff`: the inclusion sends
  $`f` to an element $`u` of the intersection of the Bochner couple exactly when $`f` is the
  function $`s \mapsto v s` for a pointwise representative $`v : \alpha \to X_0 \cap X_1` of $`u`.
* {forward}`TauCeti.CompatibleCouple.exists_lpToBochnerComplexMethod_eq_ofInter`: every such $`u` is
  the image of such a function, of norm at most
  $`\|u\|_{L^{p_0}(X_0)}^{1 - \theta} \|u\|_{L^{p_1}(X_1)}^{\theta}`
  ({name}`TauCeti.CompatibleCouple.exists_interFst_ae_eq_and_memLp_comp`). Hence the inclusion has
  dense range ({forward}`TauCeti.CompatibleCouple.denseRange_lpToBochnerComplexMethod`).
* {forward}`TauCeti.CompatibleCouple.bochnerToPiLpComplexMethod`: the map to the weighted cell
  averages
  $`[L^{p_0}(\mu; X_0), L^{p_1}(\mu; X_1)]_{\theta} \to [\mathcal{l}^{p_0}(X_0), \mathcal{l}^{p_1}(X_1)]_{\theta}`,
  zero on null cells
  ({forward (full := TauCeti.CompatibleCouple.toSum_bochnerToPiLpComplexMethod)}`toSum_bochnerToPiLpComplexMethod`,
  and at the endpoints
  {forward (full := TauCeti.CompatibleCouple.toFst_bochnerToPiLpComplexMethod)}`toFst_bochnerToPiLpComplexMethod`
  and
  {forward (full := TauCeti.CompatibleCouple.toSnd_bochnerToPiLpComplexMethod)}`toSnd_bochnerToPiLpComplexMethod`),
  a contraction for pairwise disjoint cells
  ({forward (full := TauCeti.CompatibleCouple.norm_bochnerToPiLpComplexMethod_le)}`norm_bochnerToPiLpComplexMethod_le`).
  On simple functions it gives the weighted values when $`p < \infty`
  ({forward (full := TauCeti.CompatibleCouple.toSum_bochnerToPiLpComplexMethod_of_eq_sum_indicatorConstLp)}`toSum_bochnerToPiLpComplexMethod_of_eq_sum_indicatorConstLp`).
* {forward}`TauCeti.CompatibleCouple.exists_toSum_eq_and_rpow_mul_norm_le`: the values on cells of
  positive measure of a simple function in $`[L^{p_0}(\mu; X_0), L^{p_1}(\mu; X_1)]_{\theta}` lie in
  $`[X_0, X_1]_{\theta}`, with the bound above.

## The argument

Let $`f = \sum_j \mathbb{1}_{A_j} x_j` be a simple function with distinct nonzero values
$`x_j \in [X_0, X_1]_{\theta}` on sets $`A_j` of finite measure $`m_j`. The finite family
$`u = (m_j^{1 / p} x_j)_j` has $`\mathcal{l}^p` norm $`\|f\|_p`, so by the complex interpolation of
finite $`\mathcal{l}^p` sums ({name}`TauCeti.CompatibleCouple.ComplexMethodSpace.ofPiLp`) it is an
element of $`[\mathcal{l}^{p_0}(X_0), \mathcal{l}^{p_1}(X_1)]_{\theta}` of norm at most $`\|f\|_p`.
The analytic family

$`T(z)(y) = \sum_j m_j^{-((1 - z) / p_0 + z / p_1)} \mathbb{1}_{A_j} y_j`

maps $`\mathcal{l}^{p_k}(X_k)` contractively into $`L^{p_k}(\mu; X_k)` on the line
$`\operatorname{re} z = k`, since there the weight has modulus $`m_j^{-1 / p_k}`. Stein's
interpolation theorem
({name}`TauCeti.CompatibleCouple.ComplexMethodSpace.norm_analyticFamilyMap_le`) shows that
$`T \theta` is a contraction of the complex interpolation spaces, and $`T \theta u = f`. Simple
functions are dense in $`L^p` for $`p < \infty`, so the inclusion extends by continuity
({name}`ContinuousLinearMap.liftOfSimpleFunc`).

The map to the cell values uses the inverse weights. The analytic family

$`S z (g) = (m_i^{(1 - z) / p_0 + z / p_1 - 1} \int_{A_i} g)_i`, where $`m_i = \mu(A_i)`,

built from the cell integrals {name}`TauCeti.CompatibleCouple.bochnerSetIntegral` on the sum of the
Bochner couple, maps $`L^{p_k}(\mu; X_k)` contractively into $`\mathcal{l}^{p_k}(X_k)` on the line
$`\operatorname{re} z = k`. On a cell with $`m_i > 0` the weight there has modulus
$`m_i^{1 / p_k - 1}`, and Hölder's inequality on the cell gives
$`m_i^{1 / p_k - 1} \|\int_{A_i} g\| \le \|g\|_{L^{p_k}(A_i)}`. On a cell with $`m_i = 0` the set
integral vanishes, so whatever the weight, the coordinate is zero. Since the cells are disjoint,
these bounds add up in $`\mathcal{l}^{p_k}` ({name}`TauCeti.norm_toLp_smul_setIntegral_le`). Stein's
interpolation theorem then shows that $`S \theta` is a contraction.

## References

* J. Bergh and J. Löfström, _Interpolation Spaces. An Introduction_, Grundlehren 223,
  Springer, 1976, §5.1 (Theorem 5.1.2).
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, _Analysis in Banach Spaces_, Volume I,
  Springer, 2016, Chapter 2.
-/

public noncomputable section

open MeasureTheory Complex Complex.HadamardThreeLines Set
open scoped ENNReal

namespace TauCeti.CompatibleCouple

/-! ### The weights $`m^{-((1 - z) a_0 + z a_1)}` -/

section Weight

/-- The weight $`m^{-((1 - z) a_0 + z a_1)}`, written as an exponential so that it is entire in
{lean}`z` for every {lean}`m`. -/
private def weight (a₀ a₁ m : ℝ) (z : ℂ) : ℂ :=
  exp (-(((1 - z) * a₀ + z * a₁) * (Real.log m : ℂ)))

private theorem differentiable_weight (a₀ a₁ m : ℝ) : Differentiable ℂ (weight a₀ a₁ m) := by
  unfold weight
  fun_prop

private theorem norm_weight (a₀ a₁ m : ℝ) (z : ℂ) :
    ‖weight a₀ a₁ m z‖ = Real.exp (-(((1 - z.re) * a₀ + z.re * a₁) * Real.log m)) := by
  simp [weight, norm_exp]

/-- On the closed strip the weight is bounded uniformly in {lean}`z`. -/
private theorem norm_weight_le (a₀ a₁ m : ℝ) {z : ℂ} (hz : z ∈ verticalClosedStrip 0 1) :
    ‖weight a₀ a₁ m z‖ ≤ Real.exp (|a₀ * Real.log m| + |a₁ * Real.log m|) := by
  rw [norm_weight]
  obtain ⟨h0, h1⟩ := hz
  refine Real.exp_le_exp.2 ?_
  have key : -(((1 - z.re) * a₀ + z.re * a₁) * Real.log m) =
      (1 - z.re) * -(a₀ * Real.log m) + z.re * -(a₁ * Real.log m) := by ring
  rw [key]
  nlinarith [neg_le_abs (a₀ * Real.log m), neg_le_abs (a₁ * Real.log m),
    abs_nonneg (a₀ * Real.log m), abs_nonneg (a₁ * Real.log m)]

/-- {lean}`m ^ a * Real.exp (-(a * Real.log m)) ≤ 1` for $`m \ge 0`: on the lines
{forward_lean}`re z = 0` and {forward_lean}`re z = 1` the weight has modulus at most $`m^{-a_0}` and
$`m^{-a_1}`. -/
private theorem rpow_mul_exp_neg_mul_log_le {m : ℝ} (hm : 0 ≤ m) (a : ℝ) :
    m ^ a * Real.exp (-(a * Real.log m)) ≤ 1 := by
  rcases hm.eq_or_lt with rfl | hm
  · simpa using Real.zero_rpow_le_one a
  · rw [Real.rpow_def_of_pos hm, ← Real.exp_add, mul_comm, add_neg_cancel, Real.exp_zero]

/-- At the real point {lean}`θ` the weight with $`m > 0` is the real power
$`m^{-((1 - \theta) a_0 + \theta a_1)}`. -/
private theorem weight_ofReal {a₀ a₁ m : ℝ} (hm : 0 < m) (θ : ℝ) :
    weight a₀ a₁ m θ = ((m ^ (-((1 - θ) * a₀ + θ * a₁)) : ℝ) : ℂ) := by
  rw [weight, Real.rpow_def_of_pos hm, ofReal_exp]
  push_cast
  ring_nf

/-- At the real point {lean}`θ` the weight with $`m > 0` cancels
$`m^{(1 - \theta) a_0 + \theta a_1}`. -/
private theorem weight_ofReal_mul_rpow {a₀ a₁ m : ℝ} (hm : 0 < m) (θ : ℝ) :
    weight a₀ a₁ m θ * ((m ^ ((1 - θ) * a₀ + θ * a₁) : ℝ) : ℂ) = 1 := by
  rw [weight_ofReal hm, ← ofReal_mul, ← Real.rpow_add hm, neg_add_cancel, Real.rpow_zero,
    ofReal_one]

/-- At the real point {lean}`θ`, the weight acts on a vector {lean}`y` as the real power
$`m^{-((1 - \theta) a_0 + \theta a_1)}`, provided {lean}`y` vanishes when $`m = 0`. -/
private theorem weight_smul_eq_rpow_smul {a₀ a₁ m : ℝ} (hm : 0 ≤ m) (θ : ℝ) {M : Type*}
    [AddCommGroup M] [Module ℂ M] {y : M} (hy : m = 0 → y = 0) :
    weight a₀ a₁ m θ • y = ((m ^ (-((1 - θ) * a₀ + θ * a₁)) : ℝ) : ℂ) • y := by
  rcases hm.eq_or_lt with rfl | hm
  · simp [hy rfl]
  · rw [weight_ofReal hm]

end Weight

/-! ### The bound for simple functions -/

section SimpleFunc

variable {X₀ X₁ V : Type*} [NormedAddCommGroup X₀] [NormedSpace ℂ X₀] [NormedAddCommGroup X₁]
  [NormedSpace ℂ X₁] [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [ContinuousAdd V]
  [T1Space V] {C : CompatibleCouple ℂ X₀ X₁ V} {α : Type*} {mα : MeasurableSpace α}
  {μ : Measure α} {p₀ p₁ p : ℝ≥0∞} [Fact (1 ≤ p₀)] [Fact (1 ≤ p₁)] [Fact (1 ≤ p)] {θ : ℝ}

omit [Fact (1 ≤ p)] in
/-- At $`z = \theta`, the weighted indicator of $`m^a \cdot v`, with $`m` the measure of the set and
$`a` the interpolated inverse exponent, is the indicator of {lean}`v`. -/
private theorem weight_smul_indicatorConstLp {a₀ a₁ : ℝ} {A : Set α} (hA : MeasurableSet A)
    (hμA : μ A ≠ ∞) (v : C.SumSpace) :
    weight a₀ a₁ (μ.real A) θ • indicatorConstLp p hA hμA
        ((((μ.real A) ^ ((1 - θ) * a₀ + θ * a₁) : ℝ) : ℂ) • v) =
      indicatorConstLp p hA hμA v := by
  by_cases hm : μ A = 0
  · rw [indicatorConstLp_eq_zero_iff.2 (Or.inl hm), indicatorConstLp_eq_zero_iff.2 (Or.inl hm),
      smul_zero]
  rw [indicatorConstLp_smul, smul_smul,
    weight_ofReal_mul_rpow (m := μ.real A) (ENNReal.toReal_pos hm hμA) θ, one_smul]

variable (C p₀ p₁) in
/-- The analytic family
$`z \mapsto \sum_i \mu(A i)^{-((1 - z) a_0 + z a_1)} \mathbb{1}_{A i} (\cdot)_i` from the couple
$`(\mathcal{l}^{p_0}(X_0), \mathcal{l}^{p_1}(X_1))` to the Bochner couple, for pairwise disjoint
sets $`A i` of finite measure. -/
private theorem isBoundedAnalyticFamily_weightedIndicator {ι : Type*} [Fintype ι]
    {A : ι → Set α} (hA : ∀ i, MeasurableSet (A i)) (hμA : ∀ i, μ (A i) ≠ ∞) (a₀ a₁ : ℝ) :
    IsBoundedAnalyticFamily
      (fun z => ∑ i, weight a₀ a₁ (μ.real (A i)) z •
        (C.bochnerIndicator p₀ p₁ (hA i) (hμA i)).comp (C.sumProj p₀ p₁ i))
      (fun t => ∑ i, weight a₀ a₁ (μ.real (A i)) (t * I) •
        (indicatorConstLpL ℂ p₀ (hA i) (hμA i)).comp (PiLp.proj p₀ (fun _ : ι => X₀) i))
      (fun t => ∑ i, weight a₀ a₁ (μ.real (A i)) (1 + t * I) •
        (bochnerUpperIndicatorL ℂ p₁ (hA i) (hμA i)).comp (PiLp.proj p₁ (fun _ : ι => X₁) i)) :=
  IsBoundedAnalyticFamily.sum_smul Finset.univ (fun i => differentiable_weight _ _ _)
    (fun i => ⟨_, fun z hz => norm_weight_le _ _ _ hz⟩) _ _ _ (fun i x => by simp)
    (fun i x => by simp)

variable (C) in
/-- *The bound for simple functions.* A simple function $`f \in L^p(\mu; [X_0, X_1]_{\theta})` lies
in $`[L^{p_0}(\mu; X_0), L^{p_1}(\mu; X_1)]_{\theta}` with norm at most $`\|f\|_p`. -/
private theorem exists_sumSpaceEmbed_toSum_eq_and_norm_le (hθ : θ ∈ Icc (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) (hp_top : p ≠ ∞)
    (f : SimpleFunc α (C.ComplexMethodSpace θ)) (g : Lp (C.ComplexMethodSpace θ) p μ)
    (hfg : ⇑g =ᵐ[μ] f) :
    ∃ v : (C.bochnerCouple p₀ p₁ μ).ComplexMethodSpace θ,
      (C.bochnerCouple p₀ p₁ μ).sumSpaceEmbed (ComplexMethodSpace.toSum v) =
        L1AddLinfty.ofLp (ComplexMethodSpace.toSum.compLp g) ∧ ‖v‖ ≤ ‖g‖ := by
  classical
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  -- `g` is the sum of the indicators of the cells `A y = f ⁻¹' {y}` of the nonzero values `y`
  obtain ⟨hμA, hd, hg⟩ := exists_eq_sum_indicatorConstLp_fiber hp_top hfg
  set S : Finset (C.ComplexMethodSpace θ) := f.range.erase 0
  set A : S → Set α := fun y => f ⁻¹' {y.val}
  have hA (y : S) : MeasurableSet (A y) := f.measurableSet_fiber _
  have ha : p.toReal⁻¹ = (1 - θ) * p₀.toReal⁻¹ + θ * p₁.toReal⁻¹ :=
    inv_toReal_eq_of_inv_eq (one_pos.trans_le Fact.out).ne' (one_pos.trans_le Fact.out).ne' hθ hp
  -- `u = (μ(A y) ^ (1 / p) y)_y` in `[ℓ^{p₀}(X₀), ℓ^{p₁}(X₁)]_θ`, and `T` with `T θ u = f`
  set u : PiLp p fun _ : S => C.ComplexMethodSpace θ :=
    WithLp.toLp p fun y => (((μ.real (A y)) ^ p.toReal⁻¹ : ℝ) : ℂ) • y.val
  have hT := isBoundedAnalyticFamily_weightedIndicator C p₀ p₁ hA hμA p₀.toReal⁻¹ p₁.toReal⁻¹
  refine ⟨ComplexMethodSpace.analyticFamilyMap θ hT
    (ComplexMethodSpace.ofPiLp hθ hp (fun h => absurd h hp_top) u), ?_, ?_⟩
  · rw [ComplexMethodSpace.toSum_analyticFamilyMap, hg, ← ContinuousLinearMap.compLpL_apply,
      map_sum, map_sum]
    simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
      Pi.smul_apply, ContinuousLinearMap.comp_apply, map_sum, map_smul]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [ContinuousLinearMap.compLpL_apply, ContinuousLinearMap.compLp_indicatorConstLp]
    have hu_y : ComplexMethodSpace.toSum (u y) = (((μ.real (A y)) ^
        ((1 - θ) * p₀.toReal⁻¹ + θ * p₁.toReal⁻¹) : ℝ) : ℂ) • ComplexMethodSpace.toSum y.val := by
      simp [u, ha]
    rw [C.sumSpaceEmbed_bochnerIndicator p, ← ComplexMethodSpace.toSum_piLpProj,
      ComplexMethodSpace.piLpProj_ofPiLp, hu_y,
      ← map_smul (L1AddLinfty.ofLp : Lp C.SumSpace p μ →L[ℂ] L1AddLinfty ℂ C.SumSpace μ),
      weight_smul_indicatorConstLp (hA y) (hμA y)]
  · -- Stein's interpolation theorem with contractive boundary operators
    refine (ComplexMethodSpace.norm_analyticFamilyMap_le hT hθ zero_le_one zero_le_one
      (fun t x => ?_) (fun t x => ?_) _).trans ?_
    · rw [one_mul]
      simpa [indicatorConstLp_smul] using norm_sum_indicatorConstLp_smul_le hA hμA hd
        (c := fun y => weight p₀.toReal⁻¹ p₁.toReal⁻¹ (μ.real (A y)) (t * I))
        (fun y => by simpa [norm_weight] using rpow_mul_exp_neg_mul_log_le measureReal_nonneg _) x
    · rw [one_mul, ← Submodule.norm_coe]
      simpa [indicatorConstLp_smul] using norm_sum_indicatorConstLp_smul_le hA hμA hd
        (c := fun y => weight p₀.toReal⁻¹ p₁.toReal⁻¹ (μ.real (A y)) (1 + t * I))
        (fun y => by simpa [norm_weight] using rpow_mul_exp_neg_mul_log_le measureReal_nonneg _) x
    · rw [Real.one_rpow, Real.one_rpow, one_mul, one_mul, hg,
        ← norm_toLp_smul_eq_norm_sum_indicatorConstLp hp0 hp_top hA hμA hd
        (c := fun y => (((μ.real (A y)) ^ p.toReal⁻¹ : ℝ) : ℂ))
        (fun y => by simp [Real.rpow_nonneg measureReal_nonneg])]
      exact ComplexMethodSpace.norm_ofPiLp_le hθ hp _ u

variable (C) in
/-- {name}`exists_sumSpaceEmbed_toSum_eq_and_norm_le` for the simple functions of $`L^p`. -/
private theorem exists_sumSpaceEmbed_toSum_eq_and_norm_le_simpleFunc (hθ : θ ∈ Icc (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) (hp_top : p ≠ ∞)
    (g : Lp.simpleFunc (C.ComplexMethodSpace θ) p μ) :
    ∃ v : (C.bochnerCouple p₀ p₁ μ).ComplexMethodSpace θ,
      (C.bochnerCouple p₀ p₁ μ).sumSpaceEmbed (ComplexMethodSpace.toSum v) =
        (L1AddLinfty.ofLp.comp (ComplexMethodSpace.toSum.compLpL p μ))
          (g : Lp (C.ComplexMethodSpace θ) p μ) ∧
        ‖v‖ ≤ ‖(g : Lp (C.ComplexMethodSpace θ) p μ)‖ :=
  exists_sumSpaceEmbed_toSum_eq_and_norm_le C hθ hp hp_top (Lp.simpleFunc.toSimpleFunc g)
    (g : Lp (C.ComplexMethodSpace θ) p μ) (Lp.simpleFunc.toSimpleFunc_eq_toFun g).symm

end SimpleFunc

/-! ### The inclusion $`L^p([X_0, X_1]_{\theta}) \to [L^{p_0}(X_0), L^{p_1}(X_1)]_{\theta}` -/

section Inclusion

variable {X₀ X₁ V : Type*} [NormedAddCommGroup X₀] [NormedSpace ℂ X₀] [NormedAddCommGroup X₁]
  [NormedSpace ℂ X₁] [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [ContinuousAdd V]
  [T1Space V] (C : CompatibleCouple ℂ X₀ X₁ V) {α : Type*} {mα : MeasurableSpace α}
  {μ : Measure α} {p₀ p₁ p : ℝ≥0∞} [Fact (1 ≤ p₀)] [Fact (1 ≤ p₁)] [Fact (1 ≤ p)] {θ : ℝ}
  [CompleteSpace X₀] [CompleteSpace X₁]

/-- *Complex interpolation of Bochner spaces,
$`L^p([X_0, X_1]_{\theta}) \subseteq [L^{p_0}(X_0), L^{p_1}(X_1)]_{\theta}`.* For
$`0 \le \theta \le 1` and the interpolated exponent $`1 / p = (1 - \theta) / p_0 + \theta / p_1`
with $`p < \infty`, the inclusion of $`L^p(\mu; [X_0, X_1]_{\theta})` into the complex interpolation
space of the Bochner couple $`(L^{p_0}(\mu; X_0), L^{p_1}(\mu; X_1))`. It lies over the embedding of
$`L^p(\mu; X_0 + X_1)` into $`L^1 + L^{\infty}`
({forward}`sumSpaceEmbed_toSum_lpToBochnerComplexMethod`) and has norm at most one
({forward}`norm_lpToBochnerComplexMethod_le`). -/
def lpToBochnerComplexMethod (hθ : θ ∈ Icc (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) (hp_top : p ≠ ∞) :
    Lp (C.ComplexMethodSpace θ) p μ →L[ℂ] (C.bochnerCouple p₀ p₁ μ).ComplexMethodSpace θ :=
  (L1AddLinfty.ofLp.comp (ComplexMethodSpace.toSum.compLpL p μ)).liftOfSimpleFunc
    ((C.bochnerCouple p₀ p₁ μ).sumSpaceEmbed.comp ComplexMethodSpace.toSum)
    (by
      rw [ContinuousLinearMap.coe_comp]
      exact (C.bochnerCouple p₀ p₁ μ).sumSpaceEmbed_injective.comp
        ComplexMethodSpace.toSum_injective)
    fun g ↦ by
      simpa only [ContinuousLinearMap.comp_apply] using
        exists_sumSpaceEmbed_toSum_eq_and_norm_le_simpleFunc C hθ hp hp_top g

variable (hθ : θ ∈ Icc (0 : ℝ) 1)
  (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) (hp_top : p ≠ ∞)

/-- The inclusion $`L^p([X_0, X_1]_{\theta}) \to [L^{p_0}(X_0), L^{p_1}(X_1)]_{\theta}` lies over
the embedding into $`L^1 + L^{\infty}`: the element it produces is the function {lean}`f`, with
values taken in $`X_0 + X_1`. -/
@[simp]
theorem sumSpaceEmbed_toSum_lpToBochnerComplexMethod (f : Lp (C.ComplexMethodSpace θ) p μ) :
    (C.bochnerCouple p₀ p₁ μ).sumSpaceEmbed
        (ComplexMethodSpace.toSum (C.lpToBochnerComplexMethod hθ hp hp_top f)) =
      L1AddLinfty.ofLp (ComplexMethodSpace.toSum.compLp f) :=
  ContinuousLinearMap.apply_liftOfSimpleFunc
    (ι := (C.bochnerCouple p₀ p₁ μ).sumSpaceEmbed.comp ComplexMethodSpace.toSum) _ hp_top f

/-- The inclusion $`L^p([X_0, X_1]_{\theta}) \to [L^{p_0}(X_0), L^{p_1}(X_1)]_{\theta}` does not
increase norms. -/
theorem norm_lpToBochnerComplexMethod_le (f : Lp (C.ComplexMethodSpace θ) p μ) :
    ‖C.lpToBochnerComplexMethod hθ hp hp_top f‖ ≤ ‖f‖ :=
  ContinuousLinearMap.norm_liftOfSimpleFunc_le _ hp_top f

/-- The inclusion $`L^p([X_0, X_1]_{\theta}) \to [L^{p_0}(X_0), L^{p_1}(X_1)]_{\theta}` has operator
norm at most one. -/
theorem opNorm_lpToBochnerComplexMethod_le :
    ‖(C.lpToBochnerComplexMethod hθ hp hp_top :
      Lp (C.ComplexMethodSpace θ) p μ →L[ℂ] (C.bochnerCouple p₀ p₁ μ).ComplexMethodSpace θ)‖ ≤
      1 :=
  ContinuousLinearMap.opNorm_liftOfSimpleFunc_le _ hp_top

/-- The inclusion $`L^p([X_0, X_1]_{\theta}) \to [L^{p_0}(X_0), L^{p_1}(X_1)]_{\theta}` is
injective. -/
theorem lpToBochnerComplexMethod_injective :
    Function.Injective (C.lpToBochnerComplexMethod hθ hp hp_top :
      Lp (C.ComplexMethodSpace θ) p μ → (C.bochnerCouple p₀ p₁ μ).ComplexMethodSpace θ) :=
  ContinuousLinearMap.liftOfSimpleFunc_injective _ hp_top fun f g hfg =>
    ComplexMethodSpace.toSum.compLp_injective ComplexMethodSpace.toSum_injective
      (L1AddLinfty.ofLp_injective (by simpa using hfg))

/-- The inclusion $`L^p([X_0, X_1]_{\theta}) \to [L^{p_0}(X_0), L^{p_1}(X_1)]_{\theta}` sends
{lean}`f` to an element {lean}`u` of the intersection of the Bochner couple exactly when {lean}`f`
is the function $`s \mapsto v s`, with values in $`X_0 \cap X_1 \subseteq [X_0, X_1]_{\theta}`, for
a pointwise representative {lean}`v` of the first component of {lean}`u`. -/
theorem lpToBochnerComplexMethod_eq_ofInter_iff (f : Lp (C.ComplexMethodSpace θ) p μ)
    (u : (C.bochnerCouple p₀ p₁ μ).inter) {v : α → C.inter}
    (hv : ((C.bochnerCouple p₀ p₁ μ).interFst u : α → X₀) =ᵐ[μ] fun s ↦ C.interFst (v s)) :
    C.lpToBochnerComplexMethod hθ hp hp_top f = ComplexMethodSpace.ofInter θ u ↔
      (f : α → C.ComplexMethodSpace θ) =ᵐ[μ] fun s ↦ ComplexMethodSpace.ofInter θ (v s) := by
  rw [← ComplexMethodSpace.toSum_injective.eq_iff,
    ← (C.bochnerCouple p₀ p₁ μ).sumSpaceEmbed_injective.eq_iff,
    sumSpaceEmbed_toSum_lpToBochnerComplexMethod, ComplexMethodSpace.toSum_ofInter hθ]
  exact C.ofLp_compLp_eq_sumSpaceEmbed_fstToSum_iff _ ComplexMethodSpace.toSum_injective _
    (ComplexMethodSpace.toSum_ofInter hθ) f u hv

/-- Every element {lean}`u` of the intersection of the Bochner couple is the image of a function in
$`L^p([X_0, X_1]_{\theta})` under the inclusion
$`L^p([X_0, X_1]_{\theta}) \to [L^{p_0}(X_0), L^{p_1}(X_1)]_{\theta}`, of norm at most
$`\|u\|_{L^{p_0}(X_0)}^{1 - \theta} \|u\|_{L^{p_1}(X_1)}^{\theta}`. -/
theorem exists_lpToBochnerComplexMethod_eq_ofInter [T2Space V]
    (u : (C.bochnerCouple p₀ p₁ μ).inter) :
    ∃ f : Lp (C.ComplexMethodSpace θ) p μ,
      C.lpToBochnerComplexMethod hθ hp hp_top f = ComplexMethodSpace.ofInter θ u ∧
      ‖f‖ ≤ ‖(C.bochnerCouple p₀ p₁ μ).interFst u‖ ^ (1 - θ) *
        ‖(C.bochnerCouple p₀ p₁ μ).interSnd u‖ ^ θ := by
  obtain ⟨v, hvu, hmem, hle⟩ := C.exists_interFst_ae_eq_and_memLp_comp hθ hp
    (ComplexMethodSpace.ofInter θ) (fun x ↦ (enorm_le_ofReal_mul_rpow_mul_rpow_iff zero_le_one hθ).2
      ((ComplexMethodSpace.norm_ofInter_le_rpow_mul_rpow hθ x).trans_eq (one_mul _).symm)) u
  rw [ENNReal.ofReal_one, one_mul, ← eLpNorm_congr_ae hmem.coeFn_toLp] at hle
  exact ⟨hmem.toLp _, (C.lpToBochnerComplexMethod_eq_ofInter_iff hθ hp hp_top _ u
    hvu).2 hmem.coeFn_toLp, Lp.norm_le_norm_rpow_mul_norm_rpow_of_eLpNorm_le hθ hle⟩

/-- The inclusion $`L^p([X_0, X_1]_{\theta}) \to [L^{p_0}(X_0), L^{p_1}(X_1)]_{\theta}` has dense
range: its range contains the image of the intersection of the Bochner couple. -/
theorem denseRange_lpToBochnerComplexMethod [T2Space V] :
    DenseRange (C.lpToBochnerComplexMethod (μ := μ) hθ hp hp_top) := by
  refine Dense.mono ?_ (ComplexMethodSpace.denseRange_ofInter (C := C.bochnerCouple p₀ p₁ μ) θ)
  rintro _ ⟨u, rfl⟩
  obtain ⟨f, hf, -⟩ := C.exists_lpToBochnerComplexMethod_eq_ofInter hθ hp hp_top u
  exact ⟨f, hf⟩

end Inclusion

/-! ### From the Bochner couple to the cell values -/

section CellValues

variable {X₀ X₁ V : Type*} [NormedAddCommGroup X₀] [NormedSpace ℂ X₀] [NormedAddCommGroup X₁]
  [NormedSpace ℂ X₁] [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [ContinuousAdd V]
  [T1Space V] (C : CompatibleCouple ℂ X₀ X₁ V) {α : Type*} {mα : MeasurableSpace α}
  {μ : Measure α} (p₀ p₁ : ℝ≥0∞) [Fact (1 ≤ p₀)] [Fact (1 ≤ p₁)] {θ : ℝ}
  [CompleteSpace X₀] [CompleteSpace X₁] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {A : ι → Set α} (hμA : ∀ i, μ (A i) ≠ ∞)

/-- The analytic family
$`z \mapsto (\operatorname{weight}(a_0, a_1, \mu(A i), z) \int_{A i} (\cdot))_i` from the Bochner
couple to the couple $`(\mathcal{l}^{p_0}(X_0), \mathcal{l}^{p_1}(X_1))`. On a cell with
$`\mu(A i) > 0` the weight is the power $`\mu(A i)^{-((1 - z) a_0 + z a_1)}`; on a null cell the set
integral, and hence the summand, is zero. -/
private theorem isBoundedAnalyticFamily_weightedSetIntegral (a₀ a₁ : ℝ) :
    IsBoundedAnalyticFamily
      (fun z => ∑ i, weight a₀ a₁ (μ.real (A i)) z •
        (C.sumSingle p₀ p₁ i).comp (C.bochnerSetIntegral p₀ p₁ (hμA i)))
      (fun t => ∑ i, weight a₀ a₁ (μ.real (A i)) (t * I) •
        (PiLp.singleCLM p₀ ℂ (fun _ : ι => X₀) i).comp
          (Set.setIntegralLp (A i) (hμA i).lt_top))
      (fun t => ∑ i, weight a₀ a₁ (μ.real (A i)) (1 + t * I) •
        (PiLp.singleCLM p₁ ℂ (fun _ : ι => X₁) i).comp
          ((Set.setIntegralLp (A i) (hμA i).lt_top).comp
            (bochnerUpperEndpoint ℂ X₁ p₁ μ).subtypeL)) :=
  IsBoundedAnalyticFamily.sum_smul Finset.univ (fun i => differentiable_weight _ _ _)
    (fun i => ⟨_, fun z hz => norm_weight_le _ _ _ hz⟩) _ _ _ (fun i x => by simp)
    (fun i x => by simp)

/-- *From the Bochner couple to the cell values.* For sets $`A i` of finite measure, the map
$`[L^{p_0}(\mu; X_0), L^{p_1}(\mu; X_1)]_{\theta} \to [\mathcal{l}^{p_0}(X_0), \mathcal{l}^{p_1}(X_1)]_{\theta}`
sending $`f` to the family $`(\mu(A i)^{1 / p} \frac{1}{\mu(A i)} \int_{A i} f)_i`, where
$`1 / p = (1 - \theta) / p_0 + \theta / p_1`, with coordinate $`0` on a cell of measure zero
({forward}`toSum_bochnerToPiLpComplexMethod`). It is induced by the analytic family of weights
$`\mu(A i)^{(1 - z) / p_0 + z / p_1 - 1}` and, for pairwise disjoint sets, does not increase norms
({forward}`norm_bochnerToPiLpComplexMethod_le`). -/
def bochnerToPiLpComplexMethod :
    (C.bochnerCouple p₀ p₁ μ).ComplexMethodSpace θ →L[ℂ] (C.piLp ι p₀ p₁).ComplexMethodSpace θ :=
  ComplexMethodSpace.analyticFamilyMap θ
    (isBoundedAnalyticFamily_weightedSetIntegral C p₀ p₁ hμA (1 - p₀.toReal⁻¹) (1 - p₁.toReal⁻¹))

variable {p₀ p₁}

/-- The map to the cell values lies over the weighted cell integrals
$`u \mapsto (\mu(A i)^{(1 - \theta) / p_0 + \theta / p_1 - 1} \int_{A i} u)_i` of the sum spaces. On
a null cell the integral, and hence the coordinate, is zero. -/
@[simp]
theorem toSum_bochnerToPiLpComplexMethod (v : (C.bochnerCouple p₀ p₁ μ).ComplexMethodSpace θ) :
    ComplexMethodSpace.toSum (C.bochnerToPiLpComplexMethod p₀ p₁ hμA v) =
      ∑ i, C.sumSingle p₀ p₁ i
        (((μ.real (A i) ^ ((1 - θ) * p₀.toReal⁻¹ + θ * p₁.toReal⁻¹ - 1) : ℝ) : ℂ) •
          C.bochnerSetIntegral p₀ p₁ (hμA i) (ComplexMethodSpace.toSum v)) := by
  rw [bochnerToPiLpComplexMethod, ComplexMethodSpace.toSum_analyticFamilyMap]
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    Pi.smul_apply, ContinuousLinearMap.comp_apply, map_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  -- on a null set the cell integral vanishes
  have hnull (h0 : μ.real (A i) = 0) :
      C.bochnerSetIntegral p₀ p₁ (hμA i) (ComplexMethodSpace.toSum v) = 0 := by
    obtain ⟨x₀, x₁, hx⟩ := (C.bochnerCouple p₀ p₁ μ).exists_fstToSum_add_sndToSum_eq
      (ComplexMethodSpace.toSum v)
    simp [← hx, Measure.restrict_eq_zero.2 ((measureReal_eq_zero_iff (hμA i)).1 h0)]
  rw [weight_smul_eq_rpow_smul measureReal_nonneg θ fun h0 => by rw [hnull h0, map_zero]]
  ring_nf

/-- At $`\theta = 0` the map to the cell values is
$`f \mapsto (\mu(A i)^{1 / p_0 - 1} \int_{A i} f)_i` from $`L^{p_0}(\mu; X_0)` to
$`\mathcal{l}^{p_0}(X_0)`. On a null cell the coordinate is zero. -/
@[simp]
theorem toFst_bochnerToPiLpComplexMethod (v : (C.bochnerCouple p₀ p₁ μ).ComplexMethodSpace 0) :
    ComplexMethodSpace.toFst (C.bochnerToPiLpComplexMethod p₀ p₁ hμA v) =
      WithLp.toLp p₀ fun i => ((μ.real (A i) ^ (p₀.toReal⁻¹ - 1) : ℝ) : ℂ) •
        ∫ a in A i, ComplexMethodSpace.toFst v a ∂μ := by
  rw [bochnerToPiLpComplexMethod, ComplexMethodSpace.toFst_analyticFamilyMap,
    ← PiLp.univ_sum_single (WithLp.toLp p₀ _)]
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.comp_apply, Set.setIntegralLp_apply, PiLp.singleCLM_apply,
    ← PiLp.single_smul]
  refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
  rw [ofReal_zero, zero_mul, ← ofReal_zero,
    weight_smul_eq_rpow_smul measureReal_nonneg 0 fun h0 => by
    simp [Measure.restrict_eq_zero.2 ((measureReal_eq_zero_iff (hμA i)).1 h0)]]
  ring_nf

/-- At $`\theta = 1` the map to the cell values is
$`f \mapsto (\mu(A i)^{1 / p_1 - 1} \int_{A i} f)_i` from $`L^{p_1}(\mu; X_1)` to
$`\mathcal{l}^{p_1}(X_1)`. On a null cell the coordinate is zero. -/
@[simp]
theorem toSnd_bochnerToPiLpComplexMethod (v : (C.bochnerCouple p₀ p₁ μ).ComplexMethodSpace 1) :
    ComplexMethodSpace.toSnd (C.bochnerToPiLpComplexMethod p₀ p₁ hμA v) =
      WithLp.toLp p₁ fun i => ((μ.real (A i) ^ (p₁.toReal⁻¹ - 1) : ℝ) : ℂ) •
        ∫ a in A i, ((ComplexMethodSpace.toSnd v : bochnerUpperEndpoint ℂ X₁ p₁ μ) :
          Lp X₁ p₁ μ) a ∂μ := by
  rw [bochnerToPiLpComplexMethod, ComplexMethodSpace.toSnd_analyticFamilyMap,
    ← PiLp.univ_sum_single (WithLp.toLp p₁ _)]
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.comp_apply, Set.setIntegralLp_apply, Submodule.subtypeL_apply,
    PiLp.singleCLM_apply, ← PiLp.single_smul]
  refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
  rw [ofReal_zero, zero_mul, add_zero, ← ofReal_one,
    weight_smul_eq_rpow_smul measureReal_nonneg 1 fun h0 => by
    simp [Measure.restrict_eq_zero.2 ((measureReal_eq_zero_iff (hμA i)).1 h0)]]
  ring_nf

variable {hμA}

/-- *The map to the cell values does not increase norms.* For pairwise disjoint measurable sets
$`A i` of finite measure,
$`\|(\mu(A i)^{1 / p} \frac{1}{\mu(A i)} \int_{A i} f)_i\|_{[\mathcal{l}^{p_0}(X_0), \mathcal{l}^{p_1}(X_1)]_{\theta}} \le \|f\|_{[L^{p_0}(X_0), L^{p_1}(X_1)]_{\theta}}`,
where the coordinate on a cell of measure zero is $`0`. For {lean}`θ` outside $`[0, 1]` both spaces
are zero. -/
theorem norm_bochnerToPiLpComplexMethod_le (hA : ∀ i, MeasurableSet (A i))
    (hd : Pairwise (Function.onFun Disjoint A))
    (v : (C.bochnerCouple p₀ p₁ μ).ComplexMethodSpace θ) :
    ‖C.bochnerToPiLpComplexMethod p₀ p₁ hμA v‖ ≤ ‖v‖ := by
  by_cases hθ : θ ∉ Icc (0 : ℝ) 1
  · simp [ComplexMethodSpace.eq_zero_of_notMem hθ v]
  rw [not_not] at hθ
  have hc₀ (i : ι) (t : ℝ) : μ.real (A i) ^ (1 - p₀.toReal⁻¹) *
      ‖weight (1 - p₀.toReal⁻¹) (1 - p₁.toReal⁻¹) (μ.real (A i)) (t * I)‖ ≤ 1 := by
    simpa [norm_weight] using rpow_mul_exp_neg_mul_log_le measureReal_nonneg _
  have hc₁ (i : ι) (t : ℝ) : μ.real (A i) ^ (1 - p₁.toReal⁻¹) *
      ‖weight (1 - p₀.toReal⁻¹) (1 - p₁.toReal⁻¹) (μ.real (A i)) (1 + t * I)‖ ≤ 1 := by
    simpa [norm_weight] using rpow_mul_exp_neg_mul_log_le measureReal_nonneg _
  refine (ComplexMethodSpace.norm_analyticFamilyMap_le _ hθ zero_le_one zero_le_one
    (fun t x => ?_) (fun t x => ?_) v).trans (by simp)
  · have h := TauCeti.norm_toLp_smul_setIntegral_le hA hμA hd (fun i => hc₀ i t) x
    rw [← PiLp.univ_sum_single (WithLp.toLp p₀ _)] at h
    simpa using h
  · have h := TauCeti.norm_toLp_smul_setIntegral_le hA hμA hd (fun i => hc₁ i t) (x : Lp X₁ p₁ μ)
    rw [← PiLp.univ_sum_single (WithLp.toLp p₁ _)] at h
    simpa using h

/-- The operator norm form of {name}`norm_bochnerToPiLpComplexMethod_le`. -/
theorem opNorm_bochnerToPiLpComplexMethod_le (hA : ∀ i, MeasurableSet (A i))
    (hd : Pairwise (Function.onFun Disjoint A)) :
    ‖(C.bochnerToPiLpComplexMethod p₀ p₁ hμA :
      (C.bochnerCouple p₀ p₁ μ).ComplexMethodSpace θ →L[ℂ]
        (C.piLp ι p₀ p₁).ComplexMethodSpace θ)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
    simpa using C.norm_bochnerToPiLpComplexMethod_le hA hd v

/-! ### Simple functions -/

variable {p q : ℝ≥0∞} [Fact (1 ≤ q)]

omit [DecidableEq ι] in
/-- On a cell of positive measure, the weighted cell integral of $`f = \sum_i \mathbb{1}_{A i} x i`
is $`\mu(A i)^{1 / p} x i`, where $`1 / p = (1 - \theta) / p_0 + \theta / p_1`. -/
private theorem weight_smul_bochnerSetIntegral_eq
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) (hθ : θ ∈ Icc (0 : ℝ) 1)
    (hA : ∀ i, MeasurableSet (A i)) (hd : Pairwise (Function.onFun Disjoint A))
    (x : ι → C.SumSpace) {u : (C.bochnerCouple p₀ p₁ μ).SumSpace}
    (hu : (C.bochnerCouple p₀ p₁ μ).sumSpaceEmbed u =
      L1AddLinfty.ofLp (∑ i, indicatorConstLp q (hA i) (hμA i) (x i))) {i : ι}
    (hi : μ (A i) ≠ 0) :
    ((μ.real (A i) ^ ((1 - θ) * p₀.toReal⁻¹ + θ * p₁.toReal⁻¹ - 1) : ℝ) : ℂ) •
      C.bochnerSetIntegral p₀ p₁ (hμA i) u = ((μ.real (A i) ^ p.toReal⁻¹ : ℝ) : ℂ) • x i := by
  have hm : 0 < μ.real (A i) := ENNReal.toReal_pos hi (hμA i)
  rw [C.bochnerSetIntegral_eq_measureReal_smul hA hd x hu i, ← Complex.coe_smul, smul_smul,
    ← ofReal_mul, inv_toReal_eq_of_inv_eq (one_pos.trans_le Fact.out).ne'
      (one_pos.trans_le Fact.out).ne' hθ hp,
    ← Real.rpow_add_one hm.ne', sub_add_cancel]

/-- *The cell values of a simple function.* Let $`f = \sum_i \mathbb{1}_{A i} x i` for pairwise
disjoint measurable sets $`A i` of finite measure and $`x i \in X_0 + X_1`, and let
$`1 / p = (1 - \theta) / p_0 + \theta / p_1` with $`p < \infty`. The map to the cell values sends
$`f`, seen in $`[L^{p_0}(X_0), L^{p_1}(X_1)]_{\theta}`, to the family $`(\mu(A i)^{1 / p} x i)_i`.
-/
theorem toSum_bochnerToPiLpComplexMethod_of_eq_sum_indicatorConstLp
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) (hp_top : p ≠ ∞)
    (hA : ∀ i, MeasurableSet (A i)) (hd : Pairwise (Function.onFun Disjoint A))
    (x : ι → C.SumSpace) {v : (C.bochnerCouple p₀ p₁ μ).ComplexMethodSpace θ}
    (hv : (C.bochnerCouple p₀ p₁ μ).sumSpaceEmbed (ComplexMethodSpace.toSum v) =
      L1AddLinfty.ofLp (∑ i, indicatorConstLp q (hA i) (hμA i) (x i))) :
    ComplexMethodSpace.toSum (C.bochnerToPiLpComplexMethod p₀ p₁ hμA v) =
      ∑ i, C.sumSingle p₀ p₁ i (((μ.real (A i) ^ p.toReal⁻¹ : ℝ) : ℂ) • x i) := by
  have hp₀ (r : ℝ≥0∞) [Fact (1 ≤ r)] : r⁻¹ ≠ ∞ :=
    ENNReal.inv_ne_top.2 (one_pos.trans_le (Fact.out : 1 ≤ r)).ne'
  have hp' : 0 < p.toReal := ENNReal.toReal_pos (ENNReal.inv_ne_top.1 (by
    rw [hp]; exact ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hp₀ p₀),
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hp₀ p₁)⟩)) hp_top
  have hnull (i : ι) (h0 : μ (A i) = 0) : ((μ.real (A i) ^ p.toReal⁻¹ : ℝ) : ℂ) • x i = 0 := by
    simp [measureReal_def, h0, Real.zero_rpow (inv_pos.2 hp').ne']
  by_cases hθ : θ ∉ Icc (0 : ℝ) 1
  · -- outside `[0, 1]` the element is zero, so `x i = 0` on every cell of positive measure
    obtain rfl := ComplexMethodSpace.eq_zero_of_notMem hθ v
    simp only [map_zero]
    refine (Finset.sum_eq_zero fun i _ => ?_).symm
    rcases eq_or_ne (μ (A i)) 0 with h0 | h0
    · rw [hnull i h0, map_zero]
    · rw [eq_zero_of_sum_indicatorConstLp_eq_zero (x := x) hd
        (L1AddLinfty.ofLp_injective (𝕜 := ℂ) (by rw [← hv]; simp)) h0, smul_zero, map_zero]
  rw [not_not] at hθ
  rw [toSum_bochnerToPiLpComplexMethod]
  refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
  rcases eq_or_ne (μ (A i)) 0 with h0 | h0
  · rw [hnull i h0, C.bochnerSetIntegral_eq_measureReal_smul hA hd x hv i]
    simp [measureReal_def, h0]
  · exact C.weight_smul_bochnerSetIntegral_eq hp hθ hA hd x hv h0

omit [DecidableEq ι] in
/-- *The values of a simple function in $`[L^{p_0}(X_0), L^{p_1}(X_1)]_{\theta}` lie in
$`[X_0, X_1]_{\theta}`.* Let $`f = \sum_i \mathbb{1}_{A i} x i` for pairwise disjoint measurable
sets {lean}`A i` of finite measure and $`x i \in X_0 + X_1`, and let
$`1 / p = (1 - \theta) / p_0 + \theta / p_1`. If $`f` lies in the complex interpolation space of the
Bochner couple, then on every cell of positive measure its value is an element $`y` of
$`[X_0, X_1]_{\theta}` with
$`\mu(A i)^{1 / p} \|y\|_{\theta} \le \|f\|_{[L^{p_0}(X_0), L^{p_1}(X_1)]_{\theta}}`. -/
theorem exists_toSum_eq_and_rpow_mul_norm_le
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hA : ∀ i, MeasurableSet (A i)) (hd : Pairwise (Function.onFun Disjoint A))
    (x : ι → C.SumSpace) {v : (C.bochnerCouple p₀ p₁ μ).ComplexMethodSpace θ}
    (hv : (C.bochnerCouple p₀ p₁ μ).sumSpaceEmbed (ComplexMethodSpace.toSum v) =
      L1AddLinfty.ofLp (∑ i, indicatorConstLp q (hA i) (hμA i) (x i))) {i : ι}
    (hi : μ (A i) ≠ 0) :
    ∃ y : C.ComplexMethodSpace θ, ComplexMethodSpace.toSum y = x i ∧
      μ.real (A i) ^ p.toReal⁻¹ * ‖y‖ ≤ ‖v‖ := by
  classical
  by_cases hθ : θ ∉ Icc (0 : ℝ) 1
  · -- outside `[0, 1]` the element is zero, and so is its value on a cell of positive measure
    obtain rfl := ComplexMethodSpace.eq_zero_of_notMem hθ v
    exact ⟨0, by rw [map_zero, eq_zero_of_sum_indicatorConstLp_eq_zero (x := x) hd
      (L1AddLinfty.ofLp_injective (𝕜 := ℂ) (by rw [← hv]; simp)) hi], by simp⟩
  rw [not_not] at hθ
  have hm : 0 < μ.real (A i) ^ p.toReal⁻¹ :=
    Real.rpow_pos_of_pos (ENNReal.toReal_pos hi (hμA i)) _
  set w := ComplexMethodSpace.piLpProj p₀ p₁ i (C.bochnerToPiLpComplexMethod p₀ p₁ hμA v)
  refine ⟨((μ.real (A i) ^ p.toReal⁻¹ : ℝ) : ℂ)⁻¹ • w, ?_, ?_⟩
  · rw [map_smul, ComplexMethodSpace.toSum_piLpProj, toSum_bochnerToPiLpComplexMethod, map_sum,
      Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp), sumProj_sumSingle,
      Pi.single_eq_same, C.weight_smul_bochnerSetIntegral_eq hp hθ hA hd x hv hi,
      inv_smul_smul₀ (ofReal_ne_zero.2 hm.ne')]
  · rw [norm_smul, norm_inv, norm_real, Real.norm_of_nonneg hm.le, mul_inv_cancel_left₀ hm.ne']
    exact (ComplexMethodSpace.norm_piLpProj_le _ _).trans
      (C.norm_bochnerToPiLpComplexMethod_le hA hd v)

end CellValues

end TauCeti.CompatibleCouple
