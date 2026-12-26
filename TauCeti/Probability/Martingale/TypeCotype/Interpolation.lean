/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Interpolation.RealMethod.SecondMean.Comparison
public import TauCeti.Probability.Martingale.TypeCotype
import TauCeti.Analysis.Normed.Interpolation.RealMethod.SecondMean.Matrix
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.Data.ENNReal.InterpolatedExponent
import TauCeti.Probability.Martingale.TypeCotype.Matrix
import TauCeti.Probability.Martingale.TypeCotype.OnCover
import scripts.DocRoles

set_option doc.verso true

/-!
# Real interpolation of martingale type and cotype

Let $`(X_0, X_1)` be a compatible couple of Banach spaces over a normed $`\mathbb{R}`-algebra
$`\mathbb{k}`, such as $`\mathbb{R}` or $`\mathbb{C}`, let $`0 < \theta < 1`,
$`1 \le p_0, p_1 < \infty` and $`1 / p = (1 - \theta) / p_0 + \theta / p_1`, and let $`S(X_0, X_1)`
be the Lions–Peetre second mean space {name}`TauCeti.CompatibleCouple.MeanSpace` with parameters θ,
p₀, p₁, Lions and Peetre's description, up to equivalent norms, of the real interpolation space
$`(X_0, X_1)_{\theta,p}`. Martingale type and cotype interpolate:

* if $`X_0` has martingale type $`p_0` and $`X_1` has martingale type $`p_1`, each with equal inner
  and outer exponents and constants $`C_0` and $`C_1`, then $`S(X_0, X_1)` has martingale type $`p`
  with constant $`2 C_0^{1 - \theta} C_1^{\theta}`
  ({forward}`TauCeti.martingaleTypeBound_meanSpace`);
* if $`X_0` has martingale cotype $`p_0` and $`X_1` has martingale cotype $`p_1`, then
  $`S(X_0, X_1)` has martingale cotype $`p` with constant $`C_0^{1 - \theta} C_1^{\theta}`
  ({forward}`TauCeti.martingaleCotypeBound_meanSpace`).

For cotype one endpoint exponent may also be infinite: since every Banach space has martingale
cotype $`\infty` with constant $`2`, if $`X_0` has martingale cotype $`p_0 < \infty` then
$`S(X_0, X_1)` with exponents $`p_0` and $`\infty` has martingale cotype $`p_0 / (1 - \theta)` with
constant $`C_0^{1 - \theta} 2^{\theta}`, whatever $`X_1` is
({forward}`TauCeti.martingaleCotypeBound_meanSpace_top_right`), and symmetrically
({forward}`TauCeti.martingaleCotypeBound_meanSpace_top_left`). When both exponents are infinite, so
is $`p`, and the cotype $`\infty` bound holds in every Banach space
({name (scope := "TauCeti.Probability.Martingale.TypeCotype.CotypeTop")}`MeasureTheory.Martingale.eLpNorm_jumpMax_top_le`).

The second mean space is isomorphic to the real interpolation space $`(X_0, X_1)_{\theta,p}` of the
$`K`-method ({name}`TauCeti.CompatibleCouple.MeanSpace.equivKMethodSpace`), so all four statements
hold for $`(X_0, X_1)_{\theta,p}` with the constants multiplied by
$`48 \max(1 / \theta, 1 / (1 - \theta))` ({forward}`TauCeti.martingaleTypeBound_kMethodSpace`,
{forward}`TauCeti.martingaleCotypeBound_kMethodSpace`,
{forward}`TauCeti.martingaleCotypeBound_kMethodSpace_top_right`,
{forward}`TauCeti.martingaleCotypeBound_kMethodSpace_top_left`). More generally, every type or
cotype bound of the second mean space transfers to $`(X_0, X_1)_{\theta,p}` with this factor
({forward}`TauCeti.martingaleTypeBound_kMethodSpace_of_meanSpace`,
{forward}`TauCeti.martingaleCotypeBound_kMethodSpace_of_meanSpace`).

Martingale type and cotype concern the underlying real Banach spaces, so the statements take real
normed space structures on $`S(X_0, X_1)` and on $`(X_0, X_1)_{\theta,p}`, compatible with the
scalar action of $`\mathbb{k}`, as instance arguments; for $`\mathbb{k} = \mathbb{R}` and
$`\mathbb{k} = \mathbb{C}` they are found automatically.

Both bounds are tested on finite probability spaces, and it suffices to test them on
{forward_lean}`Fin N` with its discrete σ-algebra ({name}`TauCeti.martingaleTypeBound_iff_fin`).
There the conditional expectations act on functions with values in every Banach space by one real
matrix
({name (scope := "TauCeti.MeasureTheory.Function.ConditionalExpectation.Partition")}`TauCeti.condExp_ae_eq_sum_smul`),
and so do the maps built from them:

* for cotype, the difference map $`f \mapsto (E_0 f, E_1 f - E_0 f, \ldots, E_N f - E_{N-1} f)`,
  from $`L^p(\Omega; X)` to $`L^p(\Omega \times \{0, \ldots, N\}; X)`, has norm at most the cotype
  constant at the diagonal exponent, and at most $`2` at the exponent $`\infty`, by conditional
  contraction;
* for type, the synthesis map
  $`(u_0, \ldots, u_N) \mapsto E_0 u_0 + \sum_{j \ge 1} (E_j - E_{j-1}) u_j` has norm at most twice
  the type constant
  ({name (scope := "TauCeti.Probability.Martingale.TypeCotype.Duality")}`TauCeti.MartingaleTypeBound.eLpNorm_condExp_add_sum_condExp_sub_le`).

The matrices and these two bounds
({name}`TauCeti.MartingaleTypeBound.eLpNorm_sum_diffCoeff_smul_le`,
{name}`TauCeti.MartingaleCotypeBound.eLpNorm_sum_diffCoeff_smul_le`) do not depend on the
interpolation method. The matrices are bounded on $`L^{p_0}` of $`X_0` and on $`L^{p_1}` of $`X_1`,
so they are bounded on $`L^p` of the second mean space with the geometric mean of the two bounds
({name}`TauCeti.CompatibleCouple.MeanSpace.eLpNorm_sum_smul_le`). The difference map sends the
terminal value of a martingale to its differences, and the synthesis map sends the differences back
to the terminal value.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, _Analysis in Banach Spaces_, Volume I,
  Springer, 2016, Section 3.5, pp. 238–244, and Proposition 2.4.17, p. 113.
* J.-L. Lions and J. Peetre, _Sur une classe d'espaces d'interpolation_, Publ. Math. IHÉS 19
  (1964), Chapter I.
-/

public section

open MeasureTheory Finset
open scoped ENNReal NNReal

namespace TauCeti

section Interpolation

variable {𝕜 X₀ X₁ V : Type*} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜]
  [NormedAddCommGroup X₀] [NormedSpace 𝕜 X₀] [NormedSpace ℝ X₀] [IsScalarTower ℝ 𝕜 X₀]
  [CompleteSpace X₀]
  [NormedAddCommGroup X₁] [NormedSpace 𝕜 X₁] [NormedSpace ℝ X₁] [IsScalarTower ℝ 𝕜 X₁]
  [CompleteSpace X₁]
  [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V] [ContinuousAdd V] [T1Space V]
  {C : CompatibleCouple 𝕜 X₀ X₁ V} {θ : ℝ} {p₀ p₁ p : ℝ≥0∞}
  [hp₀ : Fact (1 ≤ p₀)] [hp₁ : Fact (1 ≤ p₁)] [hθ : Fact (θ ∈ Set.Ioo 0 1)]
  [NormedSpace ℝ (C.MeanSpace θ p₀ p₁)] [IsScalarTower ℝ 𝕜 (C.MeanSpace θ p₀ p₁)]
  {K : Type} [Finite K] {mK : MeasurableSpace K} [DiscreteMeasurableSpace K]
  {ν : Measure K} [IsProbabilityMeasure ν] {F : Filtration ℕ mK}

omit [Finite K] in
/-- The synthesis matrix bound of {name}`TauCeti.MartingaleTypeBound.eLpNorm_sum_diffCoeff_smul_le`,
stated at a finite exponent $`r \ge 1` of $`\mathbb{R}\ge0\infty`. -/
private theorem eLpNorm_sum_diffCoeff_smul_le_of_type [Fintype K] {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] {r : ℝ≥0∞} [Fact (1 ≤ r)]
    (hr : r ≠ ∞) {C : ℝ≥0} (h : MartingaleTypeBound X r.toReal r.toReal C) (n : ℕ)
    (u : K × Fin (n + 1) → X) :
    eLpNorm (fun x ↦ ∑ z, diffCoeff ν F z.2 x z.1 • u z) r ν ≤
      ↑(2 * C) * eLpNorm u r (ν.prod Measure.count) := by
  simpa only [ENNReal.ofReal_toReal hr] using
    h.eLpNorm_sum_diffCoeff_smul_le ((ENNReal.dichotomy r).resolve_left hr) n u

omit [Finite K] in
/-- The difference matrix bound of
{name}`TauCeti.MartingaleCotypeBound.eLpNorm_sum_diffCoeff_smul_le`, stated at a finite exponent
$`r \ge 1` of $`\mathbb{R}\ge0\infty`. -/
private theorem eLpNorm_sum_diffCoeff_smul_le_of_cotype [Fintype K] {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] {r : ℝ≥0∞} [Fact (1 ≤ r)]
    (hr : r ≠ ∞) {C : ℝ≥0} (h : MartingaleCotypeBound X r.toReal r.toReal C) (n : ℕ)
    (u : K → X) :
    eLpNorm (fun z : K × Fin (n + 1) ↦ ∑ y, diffCoeff ν F z.2 z.1 y • u y) r
      (ν.prod Measure.count) ≤ C * eLpNorm u r ν := by
  simpa only [ENNReal.ofReal_toReal hr] using
    h.eLpNorm_sum_diffCoeff_smul_le ((ENNReal.dichotomy r).resolve_left hr) n u

omit [CompleteSpace X₀] [CompleteSpace X₁] [IsProbabilityMeasure ν]
  [NormedSpace ℝ (C.MeanSpace θ p₀ p₁)] [IsScalarTower ℝ 𝕜 (C.MeanSpace θ p₀ p₁)] in
/-- At a finite interpolated exponent {lean}`p`, the $`L^p` seminorm of the jump norm is the
$`L^p(\nu \otimes \operatorname{count})` seminorm of the differences. -/
private theorem eLpNorm_jumpNorm_eq_of_inv_eq (hp_top : p ≠ ∞)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (f : ℕ → K → C.MeanSpace θ p₀ p₁) (n : ℕ) :
    eLpNorm (jumpNorm f n p.toReal) p ν =
      eLpNorm (fun z : K × Fin (n + 1) ↦ jumpDiff f z.2 z.1) p (ν.prod Measure.count) := by
  have hp1 : 1 ≤ p := one_le_of_inv_eq hp₀.out hp₁.out (Set.Ioo_subset_Icc_self hθ.out) hp
  simpa only [ENNReal.ofReal_toReal hp_top] using
    eLpNorm_jumpNorm_eq_eLpNorm_jumpDiff (ν := ν) f n
      (ENNReal.toReal_pos (one_pos.trans_le hp1).ne' hp_top)

/-- Martingale type interpolates, tested on a finite discrete probability space. -/
private theorem eLpNorm_le_jumpNorm_of_meanSpace (hp₀' : p₀ ≠ ∞) (hp₁' : p₁ ≠ ∞)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) {C₀ C₁ : ℝ≥0}
    (h₀ : MartingaleTypeBound X₀ p₀.toReal p₀.toReal C₀)
    (h₁ : MartingaleTypeBound X₁ p₁.toReal p₁.toReal C₁) {f : ℕ → K → C.MeanSpace θ p₀ p₁}
    (hf : Martingale f F ν) (n : ℕ) :
    eLpNorm (f n) p ν ≤ ↑(2 * (C₀ ^ (1 - θ) * C₁ ^ θ)) * eLpNorm (jumpNorm f n p.toReal) p ν := by
  have := Fintype.ofFinite K
  classical
  -- The synthesis matrix applied to the differences, interpolated between the endpoints.
  have key := CompatibleCouple.MeanSpace.eLpNorm_sum_smul_le (ρ := ν.prod Measure.count)
    (σ := ν) hp (fun x (z : K × Fin (n + 1)) ↦ algebraMap ℝ 𝕜 (diffCoeff ν F z.2 x z.1))
    (by simpa only [algebraMap_smul] using eLpNorm_sum_diffCoeff_smul_le_of_type hp₀' h₀ n)
    (by simpa only [algebraMap_smul] using eLpNorm_sum_diffCoeff_smul_le_of_type hp₁' h₁ n)
    (fun z ↦ jumpDiff f z.2 z.1)
  simp only [algebraMap_smul] at key
  -- It sends the differences of the martingale to its terminal value.
  have hL : (fun x ↦ ∑ z : K × Fin (n + 1), diffCoeff ν F z.2 x z.1 • jumpDiff f z.2 z.1) =ᵐ[ν]
      f n := by
    filter_upwards [ae_sum_diffCoeff_smul_eq (ν := ν) (F := F) (jumpDiff f),
      hf.ae_condDiff_jumpDiff_eq] with x h₁ h₂
    rw [Fintype.sum_prod_type_right]
    simp only [h₁, h₂, sum_jumpDiff]
  rw [eLpNorm_congr_ae hL, ← eLpNorm_jumpNorm_eq_of_inv_eq (ne_top_of_inv_eq hθ.out hp₀' hp) hp]
    at key
  refine key.trans_eq ?_
  -- `(2 C₀) ^ (1 - θ) (2 C₁) ^ θ = 2 C₀ ^ (1 - θ) C₁ ^ θ`.
  rw [mul_comm 2 C₀, mul_comm 2 C₁, mul_comm 2 (C₀ ^ (1 - θ) * C₁ ^ θ)]
  simp only [ENNReal.coe_mul, ENNReal.coe_rpow_of_nonneg _ (sub_nonneg.2 hθ.out.2.le),
    ENNReal.coe_rpow_of_nonneg _ hθ.out.1.le]
  rw [ENNReal.mul_rpow_one_sub_mul_mul_rpow hθ.out.1.le hθ.out.2.le]

omit [Finite K] in
/-- Martingale cotype interpolates, tested on a finite discrete probability space: if the difference
matrices up to time {lean}`n` are bounded on $`L^{p_0}(\nu; X_0)` with constant {lean}`C₀` and on
$`L^{p_1}(\nu; X_1)` with constant {lean}`C₁`, the jump norm of a martingale with values in the
second mean space is bounded at the interpolated exponent {lean}`p` with constant
$`C_0^{1 - \theta} C_1^{\theta}`. -/
private theorem eLpNorm_jumpNorm_le_of_meanSpace [Fintype K] (hp_top : p ≠ ∞)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) {C₀ C₁ : ℝ≥0} {n : ℕ}
    (h₀ : ∀ u : K → X₀, eLpNorm (fun z : K × Fin (n + 1) ↦ ∑ y, diffCoeff ν F z.2 z.1 y • u y) p₀
      (ν.prod Measure.count) ≤ C₀ * eLpNorm u p₀ ν)
    (h₁ : ∀ u : K → X₁, eLpNorm (fun z : K × Fin (n + 1) ↦ ∑ y, diffCoeff ν F z.2 z.1 y • u y) p₁
      (ν.prod Measure.count) ≤ C₁ * eLpNorm u p₁ ν)
    {f : ℕ → K → C.MeanSpace θ p₀ p₁} (hf : Martingale f F ν) :
    eLpNorm (jumpNorm f n p.toReal) p ν ≤ ↑(C₀ ^ (1 - θ) * C₁ ^ θ) * eLpNorm (f n) p ν := by
  -- The difference matrix applied to the terminal value, interpolated between the endpoints.
  have key := CompatibleCouple.MeanSpace.eLpNorm_sum_smul_le (ρ := ν)
    (σ := ν.prod Measure.count) hp
    (fun (z : K × Fin (n + 1)) y ↦ algebraMap ℝ 𝕜 (diffCoeff ν F z.2 z.1 y))
    (by simpa only [algebraMap_smul] using h₀) (by simpa only [algebraMap_smul] using h₁) (f n)
  simp only [algebraMap_smul] at key
  -- It sends the terminal value of the martingale to its differences.
  have hL : (fun z : K × Fin (n + 1) ↦ ∑ y, diffCoeff ν F z.2 z.1 y • f n y) =ᵐ[ν.prod
      Measure.count] fun z ↦ jumpDiff f z.2 z.1 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (ae_sum_diffCoeff_smul_eq (ν := ν) (F := F) fun _ ↦ f n),
      Measure.quasiMeasurePreserving_fst.ae (hf.ae_condDiff_eq_jumpDiff (n := n))] with z h₁ h₂
    rw [h₁ z.2, h₂ z.2 (Nat.lt_succ_iff.1 z.2.isLt)]
  rw [eLpNorm_congr_ae hL, ← eLpNorm_jumpNorm_eq_of_inv_eq hp_top hp] at key
  refine key.trans_eq ?_
  rw [ENNReal.coe_mul, ENNReal.coe_rpow_of_nonneg _ (sub_nonneg.2 hθ.out.2.le),
    ENNReal.coe_rpow_of_nonneg _ hθ.out.1.le]

end Interpolation

variable {𝕜 X₀ X₁ V : Type*} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜]
  [NormedAddCommGroup X₀] [NormedSpace 𝕜 X₀] [NormedSpace ℝ X₀] [IsScalarTower ℝ 𝕜 X₀]
  [CompleteSpace X₀]
  [NormedAddCommGroup X₁] [NormedSpace 𝕜 X₁] [NormedSpace ℝ X₁] [IsScalarTower ℝ 𝕜 X₁]
  [CompleteSpace X₁]
  [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V] [ContinuousAdd V] [T1Space V]
  {θ : ℝ} {p₀ p₁ p : ℝ≥0∞} [Fact (1 ≤ p₀)] [Fact (1 ≤ p₁)] [Fact (θ ∈ Set.Ioo 0 1)]

/-- *Martingale type interpolates under the real method.* Let $`0 < \theta < 1`,
$`1 \le p_0, p_1 < \infty` and $`1 / p = (1 - \theta) / p_0 + \theta / p_1`. If {lean}`X₀` has
martingale type {lean}`p₀` and {lean}`X₁` has martingale type {lean}`p₁`, with equal inner and outer
exponents and constants {lean}`C₀` and {lean}`C₁`, then the Lions–Peetre second mean space
$`S(X_0, X_1) =` {lean}`C.MeanSpace θ p₀ p₁` has martingale type {lean}`p` with constant
$`2 C_0^{1 - \theta} C_1^{\theta}`. -/
theorem martingaleTypeBound_meanSpace (C : CompatibleCouple 𝕜 X₀ X₁ V)
    [NormedSpace ℝ (C.MeanSpace θ p₀ p₁)] [IsScalarTower ℝ 𝕜 (C.MeanSpace θ p₀ p₁)] (hp₀ : p₀ ≠ ∞)
    (hp₁ : p₁ ≠ ∞) (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    {C₀ C₁ : ℝ≥0} (h₀ : MartingaleTypeBound X₀ p₀.toReal p₀.toReal C₀)
    (h₁ : MartingaleTypeBound X₁ p₁.toReal p₁.toReal C₁) :
    MartingaleTypeBound (C.MeanSpace θ p₀ p₁) p.toReal p.toReal (2 * (C₀ ^ (1 - θ) * C₁ ^ θ)) :=
  martingaleTypeBound_iff_fin.2 fun _ ν _ _ _ hf n ↦ by
    simpa only [ENNReal.ofReal_toReal (ne_top_of_inv_eq Fact.out hp₀ hp)] using
      eLpNorm_le_jumpNorm_of_meanSpace (ν := ν) hp₀ hp₁ hp h₀ h₁ hf n

/-- *Martingale cotype interpolates under the real method.* Let $`0 < \theta < 1`,
$`1 \le p_0, p_1 < \infty` and $`1 / p = (1 - \theta) / p_0 + \theta / p_1`. If {lean}`X₀` has
martingale cotype {lean}`p₀` and {lean}`X₁` has martingale cotype {lean}`p₁`, with equal inner and
outer exponents and constants {lean}`C₀` and {lean}`C₁`, then the Lions–Peetre second mean space
$`S(X_0, X_1) =` {lean}`C.MeanSpace θ p₀ p₁` has martingale cotype {lean}`p` with constant
$`C_0^{1 - \theta} C_1^{\theta}`. -/
theorem martingaleCotypeBound_meanSpace (C : CompatibleCouple 𝕜 X₀ X₁ V)
    [NormedSpace ℝ (C.MeanSpace θ p₀ p₁)] [IsScalarTower ℝ 𝕜 (C.MeanSpace θ p₀ p₁)] (hp₀ : p₀ ≠ ∞)
    (hp₁ : p₁ ≠ ∞) (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    {C₀ C₁ : ℝ≥0} (h₀ : MartingaleCotypeBound X₀ p₀.toReal p₀.toReal C₀)
    (h₁ : MartingaleCotypeBound X₁ p₁.toReal p₁.toReal C₁) :
    MartingaleCotypeBound (C.MeanSpace θ p₀ p₁) p.toReal p.toReal (C₀ ^ (1 - θ) * C₁ ^ θ) :=
  martingaleCotypeBound_iff_fin.2 fun _ ν _ _ _ hf n ↦ by
    simpa only [ENNReal.ofReal_toReal (ne_top_of_inv_eq Fact.out hp₀ hp)] using
      eLpNorm_jumpNorm_le_of_meanSpace (ν := ν) (ne_top_of_inv_eq Fact.out hp₀ hp) hp
        (eLpNorm_sum_diffCoeff_smul_le_of_cotype hp₀ h₀ n)
        (eLpNorm_sum_diffCoeff_smul_le_of_cotype hp₁ h₁ n) hf

/-- *Martingale cotype interpolates under the real method, with an infinite second exponent.* Let
$`0 < \theta < 1`, $`1 \le p_0 < \infty` and $`1 / p = (1 - \theta) / p_0`. If {lean}`X₀` has
martingale cotype {lean}`p₀`, with equal inner and outer exponents and constant {lean}`C₀`, then for
every Banach space {lean}`X₁` the Lions–Peetre second mean space $`S(X_0, X_1) =`
{lean}`C.MeanSpace θ p₀ ∞` has martingale cotype {lean}`p` with constant
$`C_0^{1 - \theta} 2^{\theta}`. No hypothesis on {lean}`X₁` is needed: every Banach space has
martingale cotype $`\infty`, with constant $`2` for the outer exponent $`\infty`. -/
theorem martingaleCotypeBound_meanSpace_top_right (C : CompatibleCouple 𝕜 X₀ X₁ V)
    [NormedSpace ℝ (C.MeanSpace θ p₀ ∞)] [IsScalarTower ℝ 𝕜 (C.MeanSpace θ p₀ ∞)]
    (hp₀ : p₀ ≠ ∞) (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹) {C₀ : ℝ≥0}
    (h₀ : MartingaleCotypeBound X₀ p₀.toReal p₀.toReal C₀) :
    MartingaleCotypeBound (C.MeanSpace θ p₀ ∞) p.toReal p.toReal (C₀ ^ (1 - θ) * 2 ^ θ) := by
  have hp' : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * ∞⁻¹ := by
    rw [ENNReal.inv_top, mul_zero, add_zero, hp]
  have hp_top : p ≠ ∞ := ne_top_of_inv_eq Fact.out hp₀ hp'
  exact martingaleCotypeBound_iff_fin.2 fun _ ν _ F _ hf n ↦ by
    simpa only [ENNReal.ofReal_toReal hp_top] using
      eLpNorm_jumpNorm_le_of_meanSpace (ν := ν) hp_top hp'
        (eLpNorm_sum_diffCoeff_smul_le_of_cotype hp₀ h₀ n)
        (fun u ↦ by simpa using eLpNorm_sum_diffCoeff_smul_top_le (ν := ν) (F := F) n u) hf

/-- *Martingale cotype interpolates under the real method, with an infinite first exponent.* Let
$`0 < \theta < 1`, $`1 \le p_1 < \infty` and $`1 / p = \theta / p_1`. If {lean}`X₁` has martingale
cotype {lean}`p₁`, with equal inner and outer exponents and constant {lean}`C₁`, then for every
Banach space {lean}`X₀` the Lions–Peetre second mean space $`S(X_0, X_1) =`
{lean}`C.MeanSpace θ ∞ p₁` has martingale cotype {lean}`p` with constant
$`2^{1 - \theta} C_1^{\theta}`. No hypothesis on {lean}`X₀` is needed: every Banach space has
martingale cotype $`\infty`, with constant $`2` for the outer exponent $`\infty`. -/
theorem martingaleCotypeBound_meanSpace_top_left (C : CompatibleCouple 𝕜 X₀ X₁ V)
    [NormedSpace ℝ (C.MeanSpace θ ∞ p₁)] [IsScalarTower ℝ 𝕜 (C.MeanSpace θ ∞ p₁)]
    (hp₁ : p₁ ≠ ∞) (hp : p⁻¹ = ENNReal.ofReal θ * p₁⁻¹) {C₁ : ℝ≥0}
    (h₁ : MartingaleCotypeBound X₁ p₁.toReal p₁.toReal C₁) :
    MartingaleCotypeBound (C.MeanSpace θ ∞ p₁) p.toReal p.toReal (2 ^ (1 - θ) * C₁ ^ θ) := by
  have hp' : p⁻¹ = ENNReal.ofReal (1 - θ) * ∞⁻¹ + ENNReal.ofReal θ * p₁⁻¹ := by
    rw [ENNReal.inv_top, mul_zero, zero_add, hp]
  have hp_top : p ≠ ∞ := fun h ↦ hp₁ ((eq_top_iff_of_inv_eq Fact.out hp').1 h).2
  exact martingaleCotypeBound_iff_fin.2 fun _ ν _ F _ hf n ↦ by
    simpa only [ENNReal.ofReal_toReal hp_top] using
      eLpNorm_jumpNorm_le_of_meanSpace (ν := ν) hp_top hp'
        (fun u ↦ by simpa using eLpNorm_sum_diffCoeff_smul_top_le (ν := ν) (F := F) n u)
        (eLpNorm_sum_diffCoeff_smul_le_of_cotype hp₁ h₁ n) hf

/-! ### The $`K`-method

The second mean space and the real interpolation space $`(X_0, X_1)_{\theta,p}` of the $`K`-method
are isomorphic ({name}`TauCeti.CompatibleCouple.MeanSpace.equivKMethodSpace`), so every type and
cotype bound transfers between them, at the cost of the factor
$`48 \max(1 / \theta, 1 / (1 - \theta))`. -/

section KMethod

variable [Fact (1 ≤ p)]

/-- The distortion of the transfer from the second mean space to the $`K`-method: the antilipschitz
constant $`4 \max(1 / \theta, 1 / (1 - \theta))` of the inverse isomorphism, times its norm, which
is at most $`12`. -/
private theorem distortion_kMethodSpace_le (C : CompatibleCouple 𝕜 X₀ X₁ V)
    [NormedSpace ℝ (C.MeanSpace θ p₀ p₁)] [IsScalarTower ℝ 𝕜 (C.MeanSpace θ p₀ p₁)]
    [NormedSpace ℝ (C.KMethodSpace θ p)] [IsScalarTower ℝ 𝕜 (C.KMethodSpace θ p)]
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) (D : ℝ≥0) :
    4 * (max θ⁻¹ (1 - θ)⁻¹).toNNReal * D *
        ‖(((CompatibleCouple.MeanSpace.equivKMethodSpace C θ hp).symm :
          C.KMethodSpace θ p →L[𝕜] C.MeanSpace θ p₀ p₁).restrictScalars ℝ)‖₊ ≤
      48 * (max θ⁻¹ (1 - θ)⁻¹).toNNReal * D :=
  calc _ ≤ 4 * (max θ⁻¹ (1 - θ)⁻¹).toNNReal * D * 12 := by
        gcongr
        exact ContinuousLinearMap.opNNNorm_le_bound _ 12 fun z ↦ by
          rw [← NNReal.coe_le_coe]
          exact CompatibleCouple.MeanSpace.norm_equivKMethodSpace_symm_le hp z
    _ = 48 * (max θ⁻¹ (1 - θ)⁻¹).toNNReal * D := by ring

/-- *Martingale type transfers from the second mean space to the $`K`-method.* For
$`1 / p = (1 - \theta) / p_0 + \theta / p_1`, a martingale type bound with constant {lean}`D` on the
second mean space $`S(X_0, X_1) =` {lean}`C.MeanSpace θ p₀ p₁` gives the bound with constant
$`48 \max(1 / \theta, 1 / (1 - \theta)) D` on the real interpolation space $`(X_0, X_1)_{\theta,p}`.
-/
theorem martingaleTypeBound_kMethodSpace_of_meanSpace (C : CompatibleCouple 𝕜 X₀ X₁ V)
    [NormedSpace ℝ (C.MeanSpace θ p₀ p₁)] [IsScalarTower ℝ 𝕜 (C.MeanSpace θ p₀ p₁)]
    [NormedSpace ℝ (C.KMethodSpace θ p)] [IsScalarTower ℝ 𝕜 (C.KMethodSpace θ p)]
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) {s r : ℝ} (hs : 0 < s)
    {D : ℝ≥0} (h : MartingaleTypeBound (C.MeanSpace θ p₀ p₁) s r D) :
    MartingaleTypeBound (C.KMethodSpace θ p) s r (48 * (max θ⁻¹ (1 - θ)⁻¹).toNNReal * D) := by
  let L : C.KMethodSpace θ p →L[ℝ] C.MeanSpace θ p₀ p₁ :=
    ((CompatibleCouple.MeanSpace.equivKMethodSpace C θ hp).symm :
      C.KMethodSpace θ p →L[𝕜] C.MeanSpace θ p₀ p₁).restrictScalars ℝ
  exact (h.of_antilipschitz hs L
    (CompatibleCouple.MeanSpace.antilipschitz_equivKMethodSpace_symm hp)).mono hs le_rfl
    (distortion_kMethodSpace_le C hp D)

/-- *Martingale cotype transfers from the second mean space to the $`K`-method.* For
$`1 / p = (1 - \theta) / p_0 + \theta / p_1`, a martingale cotype bound with constant {lean}`D` on
the second mean space $`S(X_0, X_1) =` {lean}`C.MeanSpace θ p₀ p₁` gives the bound with constant
$`48 \max(1 / \theta, 1 / (1 - \theta)) D` on the real interpolation space $`(X_0, X_1)_{\theta,p}`.
-/
theorem martingaleCotypeBound_kMethodSpace_of_meanSpace (C : CompatibleCouple 𝕜 X₀ X₁ V)
    [NormedSpace ℝ (C.MeanSpace θ p₀ p₁)] [IsScalarTower ℝ 𝕜 (C.MeanSpace θ p₀ p₁)]
    [NormedSpace ℝ (C.KMethodSpace θ p)] [IsScalarTower ℝ 𝕜 (C.KMethodSpace θ p)]
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) {s r : ℝ} (hs : 0 < s)
    {D : ℝ≥0} (h : MartingaleCotypeBound (C.MeanSpace θ p₀ p₁) s r D) :
    MartingaleCotypeBound (C.KMethodSpace θ p) s r (48 * (max θ⁻¹ (1 - θ)⁻¹).toNNReal * D) := by
  let L : C.KMethodSpace θ p →L[ℝ] C.MeanSpace θ p₀ p₁ :=
    ((CompatibleCouple.MeanSpace.equivKMethodSpace C θ hp).symm :
      C.KMethodSpace θ p →L[𝕜] C.MeanSpace θ p₀ p₁).restrictScalars ℝ
  exact (h.of_antilipschitz hs L
    (CompatibleCouple.MeanSpace.antilipschitz_equivKMethodSpace_symm hp)).mono hs le_rfl
    (distortion_kMethodSpace_le C hp D)

/-- *Martingale type interpolates under the $`K`-method.* Let $`0 < \theta < 1`,
$`1 \le p_0, p_1 < \infty` and $`1 / p = (1 - \theta) / p_0 + \theta / p_1`. If {lean}`X₀` has
martingale type {lean}`p₀` and {lean}`X₁` has martingale type {lean}`p₁`, with equal inner and outer
exponents and constants {lean}`C₀` and {lean}`C₁`, then the real interpolation space
$`(X_0, X_1)_{\theta,p}` has martingale type {lean}`p` with constant
$`96 \max(1 / \theta, 1 / (1 - \theta)) C_0^{1 - \theta} C_1^{\theta}`. -/
theorem martingaleTypeBound_kMethodSpace (C : CompatibleCouple 𝕜 X₀ X₁ V)
    [NormedSpace ℝ (C.KMethodSpace θ p)] [IsScalarTower ℝ 𝕜 (C.KMethodSpace θ p)] (hp₀ : p₀ ≠ ∞)
    (hp₁ : p₁ ≠ ∞) (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    {C₀ C₁ : ℝ≥0} (h₀ : MartingaleTypeBound X₀ p₀.toReal p₀.toReal C₀)
    (h₁ : MartingaleTypeBound X₁ p₁.toReal p₁.toReal C₁) :
    MartingaleTypeBound (C.KMethodSpace θ p) p.toReal p.toReal
      (96 * (max θ⁻¹ (1 - θ)⁻¹).toNNReal * (C₀ ^ (1 - θ) * C₁ ^ θ)) := by
  let := NormedSpace.restrictScalars ℝ 𝕜 (C.MeanSpace θ p₀ p₁)
  have := IsScalarTower.restrictScalars ℝ 𝕜 (C.MeanSpace θ p₀ p₁)
  have hpos : 0 < p.toReal := ENNReal.toReal_pos (one_pos.trans_le Fact.out).ne'
    (ne_top_of_inv_eq Fact.out hp₀ hp)
  exact (martingaleTypeBound_kMethodSpace_of_meanSpace C hp hpos
    (martingaleTypeBound_meanSpace C hp₀ hp₁ hp h₀ h₁)).mono hpos le_rfl (le_of_eq (by ring))

/-- *Martingale cotype interpolates under the $`K`-method.* Let $`0 < \theta < 1`,
$`1 \le p_0, p_1 < \infty` and $`1 / p = (1 - \theta) / p_0 + \theta / p_1`. If {lean}`X₀` has
martingale cotype {lean}`p₀` and {lean}`X₁` has martingale cotype {lean}`p₁`, with equal inner and
outer exponents and constants {lean}`C₀` and {lean}`C₁`, then the real interpolation space
$`(X_0, X_1)_{\theta,p}` has martingale cotype {lean}`p` with constant
$`48 \max(1 / \theta, 1 / (1 - \theta)) C_0^{1 - \theta} C_1^{\theta}`. -/
theorem martingaleCotypeBound_kMethodSpace (C : CompatibleCouple 𝕜 X₀ X₁ V)
    [NormedSpace ℝ (C.KMethodSpace θ p)] [IsScalarTower ℝ 𝕜 (C.KMethodSpace θ p)] (hp₀ : p₀ ≠ ∞)
    (hp₁ : p₁ ≠ ∞) (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    {C₀ C₁ : ℝ≥0} (h₀ : MartingaleCotypeBound X₀ p₀.toReal p₀.toReal C₀)
    (h₁ : MartingaleCotypeBound X₁ p₁.toReal p₁.toReal C₁) :
    MartingaleCotypeBound (C.KMethodSpace θ p) p.toReal p.toReal
      (48 * (max θ⁻¹ (1 - θ)⁻¹).toNNReal * (C₀ ^ (1 - θ) * C₁ ^ θ)) := by
  let := NormedSpace.restrictScalars ℝ 𝕜 (C.MeanSpace θ p₀ p₁)
  have := IsScalarTower.restrictScalars ℝ 𝕜 (C.MeanSpace θ p₀ p₁)
  exact martingaleCotypeBound_kMethodSpace_of_meanSpace C hp
    (ENNReal.toReal_pos (one_pos.trans_le Fact.out).ne' (ne_top_of_inv_eq Fact.out hp₀ hp))
    (martingaleCotypeBound_meanSpace C hp₀ hp₁ hp h₀ h₁)

/-- *Martingale cotype interpolates under the $`K`-method, with an infinite second exponent.* Let
$`0 < \theta < 1`, $`1 \le p_0 < \infty` and $`1 / p = (1 - \theta) / p_0`. If {lean}`X₀` has
martingale cotype {lean}`p₀`, with equal inner and outer exponents and constant {lean}`C₀`, then for
every Banach space {lean}`X₁` the real interpolation space $`(X_0, X_1)_{\theta,p}` has martingale
cotype {lean}`p` with constant $`48 \max(1 / \theta, 1 / (1 - \theta)) C_0^{1 - \theta} 2^{\theta}`.
-/
theorem martingaleCotypeBound_kMethodSpace_top_right (C : CompatibleCouple 𝕜 X₀ X₁ V)
    [NormedSpace ℝ (C.KMethodSpace θ p)] [IsScalarTower ℝ 𝕜 (C.KMethodSpace θ p)]
    (hp₀ : p₀ ≠ ∞) (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹) {C₀ : ℝ≥0}
    (h₀ : MartingaleCotypeBound X₀ p₀.toReal p₀.toReal C₀) :
    MartingaleCotypeBound (C.KMethodSpace θ p) p.toReal p.toReal
      (48 * (max θ⁻¹ (1 - θ)⁻¹).toNNReal * (C₀ ^ (1 - θ) * 2 ^ θ)) := by
  let := NormedSpace.restrictScalars ℝ 𝕜 (C.MeanSpace θ p₀ ∞)
  have := IsScalarTower.restrictScalars ℝ 𝕜 (C.MeanSpace θ p₀ ∞)
  have hp' : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * ∞⁻¹ := by
    rw [ENNReal.inv_top, mul_zero, add_zero, hp]
  exact martingaleCotypeBound_kMethodSpace_of_meanSpace C hp'
    (ENNReal.toReal_pos (one_pos.trans_le Fact.out).ne' (ne_top_of_inv_eq Fact.out hp₀ hp'))
    (martingaleCotypeBound_meanSpace_top_right C hp₀ hp h₀)

/-- *Martingale cotype interpolates under the $`K`-method, with an infinite first exponent.* Let
$`0 < \theta < 1`, $`1 \le p_1 < \infty` and $`1 / p = \theta / p_1`. If {lean}`X₁` has martingale
cotype {lean}`p₁`, with equal inner and outer exponents and constant {lean}`C₁`, then for every
Banach space {lean}`X₀` the real interpolation space $`(X_0, X_1)_{\theta,p}` has martingale cotype
{lean}`p` with constant $`48 \max(1 / \theta, 1 / (1 - \theta)) 2^{1 - \theta} C_1^{\theta}`. -/
theorem martingaleCotypeBound_kMethodSpace_top_left (C : CompatibleCouple 𝕜 X₀ X₁ V)
    [NormedSpace ℝ (C.KMethodSpace θ p)] [IsScalarTower ℝ 𝕜 (C.KMethodSpace θ p)]
    (hp₁ : p₁ ≠ ∞) (hp : p⁻¹ = ENNReal.ofReal θ * p₁⁻¹) {C₁ : ℝ≥0}
    (h₁ : MartingaleCotypeBound X₁ p₁.toReal p₁.toReal C₁) :
    MartingaleCotypeBound (C.KMethodSpace θ p) p.toReal p.toReal
      (48 * (max θ⁻¹ (1 - θ)⁻¹).toNNReal * (2 ^ (1 - θ) * C₁ ^ θ)) := by
  let := NormedSpace.restrictScalars ℝ 𝕜 (C.MeanSpace θ ∞ p₁)
  have := IsScalarTower.restrictScalars ℝ 𝕜 (C.MeanSpace θ ∞ p₁)
  have hp' : p⁻¹ = ENNReal.ofReal (1 - θ) * ∞⁻¹ + ENNReal.ofReal θ * p₁⁻¹ := by
    rw [ENNReal.inv_top, mul_zero, zero_add, hp]
  have hp_top : p ≠ ∞ := fun h ↦ hp₁ ((eq_top_iff_of_inv_eq Fact.out hp').1 h).2
  exact martingaleCotypeBound_kMethodSpace_of_meanSpace C hp'
    (ENNReal.toReal_pos (one_pos.trans_le Fact.out).ne' hp_top)
    (martingaleCotypeBound_meanSpace_top_left C hp₁ hp h₁)

end KMethod

end TauCeti
