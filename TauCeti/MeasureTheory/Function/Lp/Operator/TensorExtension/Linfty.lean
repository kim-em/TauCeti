/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.Operator.CountablePartition
import TauCeti.MeasureTheory.Function.Lp.Basic
import TauCeti.MeasureTheory.Function.Lp.Linfty.Approximation
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.Lp.ScalarEvaluation
import TauCeti.MeasureTheory.Function.StronglyMeasurable.AEScalarTests
import scripts.DocRoles

set_option doc.verso true

/-!
# Extensions of adjoint operators on $`L^\infty` to Bochner spaces

Let $`T : L^\infty(\mu) \to L^q(\nu)` be a bounded operator between scalar Lebesgue spaces on
σ-finite measure spaces, and let $`X` be a Banach space. On $`L^\infty(\mu; X)` finitely valued
simple functions are not dense, so the density argument used for finite source exponents does not
extend $`T` to $`X`-valued functions. When $`T` is the adjoint of an operator
$`V : L^r(\nu) \to L^1(\mu)`, $`q = r'`, and $`T` is moreover positive or $`q = \infty`, it extends
to countably valued functions instead, and these are dense.

We assume that for every measurable $`E` of finite $`\nu`-measure the functional
$`f \mapsto \int_E T f \, d\nu` is integration against some $`w \in L^1(\mu)` (for a preadjoint
$`V`, take $`w = V 𝟙_E`, see
{name}`ContinuousLinearMap.exists_integrable_setIntegral_eq_of_preadjoint`), and that $`T` is
positive or $`q = \infty`. Then:

* {forward}`ContinuousLinearMap.linftyExtension`: the operator
  $`T_X : L^\infty(\mu; X) \to L^q(\nu; X)` commuting with scalar tests,
  $`l \circ T_X f = T (l \circ f)` for every $`l \in X^*`
  ({forward}`ContinuousLinearMap.compLp_linftyExtension`). It is the only such operator
  ({forward}`ContinuousLinearMap.eq_linftyExtension_of_forall`).
* {forward}`ContinuousLinearMap.linftyExtension_toSpanSingleton_compLp`: the tensor identity
  $`T_X (\varphi \otimes x) = (T \varphi) \otimes x`.
* {forward}`ContinuousLinearMap.ae_hasSum_linftyExtension_apply`: on a countably valued class
  $`f = \sum_i \mathbf{1}_{A_i} x_i` with pairwise disjoint $`A_i`, the series
  $`\sum_i (T \mathbf{1}_{A_i}) x_i` converges almost everywhere to $`T_X f`. These series for sets
  $`A_i` of finite measure already determine $`T_X`
  ({forward}`ContinuousLinearMap.eq_linftyExtension_of_ae_hasSum`).
* {forward}`ContinuousLinearMap.norm_linftyExtension_le` and
  {forward}`ContinuousLinearMap.norm_linftyExtension`: $`\|T_X\| \le \|T\|`, with equality for a
  nonzero fibre.
* {forward}`ContinuousLinearMap.existsUnique_linftyExtension_of_preadjoint`: the statement in terms
  of a preadjoint $`V : L^r(\nu) \to L^1(\mu)`, with $`1/r + 1/q = 1` and $`T` positive when
  $`r > 1`.

The norm bound rests on a pointwise estimate for scalar tests
({forward}`ContinuousLinearMap.norm_le_of_forall_compLp_eq`): if $`l \circ F = T (l \circ f)` for
every $`l`, then $`\|F\| \le \|T\| \|f\|`. For positive $`T`, $`|T (l \circ f)| \le \|f\| T 1` when
$`\|l\| \le 1`; at $`q = \infty`, $`|T (l \circ f)| \le \|T\| \|f\|` almost everywhere. Scalar tests
separate the classes of $`L^q(\nu; X)` ({name}`MeasureTheory.Lp.eq_of_forall_compLp_eq`), so the
image of each countably valued class is determined, and the images of an approximating sequence form
a Cauchy sequence.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, _Analysis in Banach Spaces_, Volume I,
  Springer, 2016, Section 2.1 (Propositions 2.1.4–2.1.7, adjoint operators on $`L^\infty`).
-/

public section

noncomputable section

open Filter Function MeasureTheory Set TauCeti RCLike
open scoped ENNReal NNReal ComplexOrder Topology

namespace ContinuousLinearMap

variable {𝕜 S R X ι : Type*} [RCLike 𝕜] [MeasurableSpace S] [MeasurableSpace R]
  {μ : Measure S} {ν : Measure R} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  {q : ℝ≥0∞} [Fact (1 ≤ q)] {T : Lp 𝕜 ∞ μ →L[𝕜] Lp 𝕜 q ν} {A : ι → Set S}

/-- *The norm bound from scalar tests.* Let $`T : L^\infty(\mu) \to L^q(\nu)` be positive, or let
$`q = \infty`. If $`F \in L^q(\nu; X)` and $`f \in L^\infty(\mu; X)` satisfy
$`l \circ F = T (l \circ f)` for every $`l \in X^*`, then $`\|F\| \le \|T\| \|f\|`. -/
theorem norm_le_of_forall_compLp_eq (hT : T.IsPositiveOnLp ∨ q = ∞) {f : Lp X ∞ μ}
    {F : Lp X q ν} (hF : ∀ l : StrongDual 𝕜 X, l.compLp F = T (l.compLp f)) :
    ‖F‖ ≤ ‖T‖ * ‖f‖ := by
  have hre (l : StrongDual 𝕜 X) : ∀ᵐ t ∂ν, |re (l (F t))| ≤ ‖T (l.compLp f) t‖ := by
    filter_upwards [l.coeFn_compLp F] with t ht
    rw [← ht, hF l]
    exact abs_re_le_norm _
  rcases hT with hT | rfl
  · -- For `‖l‖ ≤ 1`, positivity gives `|T (l ∘ f)| ≤ re (T b)` with `b = ‖f‖ 𝟙`.
    set b : Lp 𝕜 ∞ μ := (‖f‖ : 𝕜) • linftyIndicator μ 𝕜 univ .univ
    have hb : ∀ᵐ t ∂ν, ‖F t‖ ≤ re (T b t) := by
      refine (Lp.aestronglyMeasurable F).ae_norm_le_of_forall_ae_abs_re_le (𝕜 := 𝕜)
        fun l hl => ?_
      have hlf : ∀ᵐ s ∂μ, ((‖l.compLp f s‖ : ℝ) : 𝕜) ≤ b s := by
        filter_upwards [l.coeFn_compLp f, Lp.ae_norm_le_norm_top f,
          Lp.coeFn_smul (‖f‖ : 𝕜) (linftyIndicator μ 𝕜 univ .univ),
          coeFn_linftyIndicator (μ := μ) (R := 𝕜) MeasurableSet.univ] with s h₁ h₂ h₃ h₄
        simp only [b, h₃, h₄, h₁, Pi.smul_apply, indicator_univ, Pi.one_apply, smul_eq_mul,
          mul_one, ofReal_le_ofReal]
        exact ((l.le_of_opNorm_le hl _).trans_eq (one_mul _)).trans h₂
      filter_upwards [hre l, hT.ae_norm_le_re_of_ae_norm_le hlf] with t h₁ h₂
      exact h₁.trans h₂
    calc ‖F‖ ≤ ‖T b‖ := Lp.norm_le_norm_of_ae_le (hb.mono fun t ht => ht.trans (re_le_norm _))
      _ ≤ ‖T‖ * ‖b‖ := T.le_opNorm b
      _ ≤ ‖T‖ * ‖f‖ := by
          gcongr
          calc ‖b‖ ≤ ‖(‖f‖ : 𝕜)‖ * ‖linftyIndicator μ 𝕜 univ .univ‖ := norm_smul_le _ _
            _ ≤ ‖f‖ * 1 := by
                rw [norm_ofReal, abs_norm]
                gcongr
                exact (norm_linftyIndicator_le _).trans_eq norm_one
            _ = ‖f‖ := mul_one _
  · -- At `q = ∞`, `|T (l ∘ f)| ≤ ‖T‖ ‖l ∘ f‖ ≤ ‖T‖ ‖f‖` almost everywhere when `‖l‖ ≤ 1`.
    refine Lp.norm_le_of_ae_bound_top (by positivity) ?_
    refine (Lp.aestronglyMeasurable F).ae_norm_le_of_forall_ae_abs_re_le (𝕜 := 𝕜)
      (b := fun _ => ‖T‖ * ‖f‖) fun l hl => ?_
    filter_upwards [hre l, Lp.ae_norm_le_norm_top (T (l.compLp f))] with t h₁ h₂
    refine h₁.trans (h₂.trans ((T.le_opNorm _).trans ?_))
    gcongr
    exact (l.norm_compLp_le f).trans (mul_le_of_le_one_left (norm_nonneg _) hl)

/-- *Images of countably valued classes.* Let $`T : L^\infty(\mu) \to L^q(\nu)`, with {lean}`ν`
σ-finite, be positive or have $`q = \infty`, and let each functional
$`f \mapsto \int_E T f \, d\nu`, $`\nu E < \infty`, be integration against some $`w \in L^1(\mu)`.
If $`f = \sum_i \mathbf{1}_{A_i} x_i` almost everywhere with pairwise disjoint measurable $`A_i`,
then $`\sum_i (T \mathbf{1}_{A_i}) x_i` converges almost everywhere to some $`F \in L^q(\nu; X)`
with $`l \circ F = T (l \circ f)` for every $`l \in X^*`. -/
theorem exists_ae_hasSum_and_forall_compLp_eq [SigmaFinite ν] [CompleteSpace X] [Countable ι]
    (hw : ∀ E : Set R, MeasurableSet E → ν E < ∞ → ∃ w : S → 𝕜, Integrable w μ ∧
      ∀ f : Lp 𝕜 ∞ μ, ∫ t in E, T f t ∂ν = ∫ s, f s * w s ∂μ)
    (hT : T.IsPositiveOnLp ∨ q = ∞) (hA : ∀ i, MeasurableSet (A i))
    (hd : Pairwise (Disjoint on A)) {x : ι → X} {f : Lp X ∞ μ}
    (hf : ∀ᵐ s ∂μ, HasSum (fun i => (A i).indicator (fun _ => x i) s) (f s)) :
    ∃ F : Lp X q ν,
      (∀ᵐ t ∂ν, HasSum (fun i => T (linftyIndicator μ 𝕜 (A i) (hA i)) t • x i) (F t)) ∧
        ∀ l : StrongDual 𝕜 X, l.compLp F = T (l.compLp f) := by
  -- Replace the values on null sets by zero, to bound them by `‖f‖`.
  obtain ⟨y, hy, hyx, hfy⟩ := hd.exists_norm_le_ae_hasSum_indicator hf
  have hTy : ∀ᵐ t ∂ν, ∀ i, T (linftyIndicator μ 𝕜 (A i) (hA i)) t • y i =
      T (linftyIndicator μ 𝕜 (A i) (hA i)) t • x i := by
    refine ae_all_iff.2 fun i => ?_
    by_cases h : μ (A i) = 0
    · have h₀ : linftyIndicator μ 𝕜 (A i) (hA i) = 0 := (linftyIndicator_eq_zero_iff (hA i)).2 h
      filter_upwards [Lp.coeFn_zero 𝕜 q ν] with t ht
      simp only [h₀, map_zero, ht, Pi.zero_apply, zero_smul]
    · exact .of_forall fun t => by rw [hyx i h]
  obtain ⟨G, hG, hAG, -⟩ := exists_memLp_ae_sum_norm_le hT hA hd
  obtain ⟨F, hF, -⟩ := exists_ae_hasSum_apply_linftyIndicator_smul hT hA hd
    (C := ‖f‖₊) fun i => (hy i).trans_eq (coe_nnNorm f).symm
  refine ⟨F, ?_, fun l => Lp.ext ?_⟩
  · filter_upwards [hF, hTy] with t ht hty
    simpa only [hty] using ht
  -- A scalar test of the series is the image of the scalar test of `f`.
  have hly : ∀ i, ‖l (y i)‖ ≤ ((‖l‖₊ * ‖f‖₊ : ℝ≥0) : ℝ) := fun i => by
    rw [NNReal.coe_mul, coe_nnNorm, coe_nnNorm]
    exact (l.le_opNorm _).trans (by gcongr; exact hy i)
  have hlf : ∀ᵐ s ∂μ, HasSum (fun i => (A i).indicator (fun _ => l (y i)) s) (l.compLp f s) := by
    filter_upwards [hfy, l.coeFn_compLp f] with s hs hls
    rw [hls]
    convert hs.map l l.continuous using 2 with i
    by_cases h : s ∈ A i <;> simp [h]
  filter_upwards [l.coeFn_compLp F, hF,
    ae_hasSum_apply_linftyIndicator_mul hw hA hd hG hAG hly hlf] with t h₁ h₂ h₃
  rw [h₁]
  exact (h₂.map l l.continuous).unique (by simpa [comp_def, mul_comm] using h₃)

/-- *Existence of images under scalar tests.* Let {lean}`μ` and {lean}`ν` be σ-finite, let
$`T : L^\infty(\mu) \to L^q(\nu)` be positive or have $`q = \infty`, and let each functional
$`f \mapsto \int_E T f \, d\nu`, $`\nu E < \infty`, be integration against some $`w \in L^1(\mu)`.
Then every $`f \in L^\infty(\mu; X)` has some $`F \in L^q(\nu; X)` with $`l \circ F = T (l \circ f)`
for every $`l \in X^*`. -/
private theorem exists_forall_compLp_eq [SigmaFinite μ] [SigmaFinite ν] [CompleteSpace X]
    (hw : ∀ E : Set R, MeasurableSet E → ν E < ∞ → ∃ w : S → 𝕜, Integrable w μ ∧
      ∀ f : Lp 𝕜 ∞ μ, ∫ t in E, T f t ∂ν = ∫ s, f s * w s ∂μ)
    (hT : T.IsPositiveOnLp ∨ q = ∞) (f : Lp X ∞ μ) :
    ∃ F : Lp X q ν, ∀ l : StrongDual 𝕜 X, l.compLp F = T (l.compLp f) := by
  -- Countably valued classes have images, and they are dense.
  have hdense (ε : ℝ) (hε : 0 < ε) : ∃ g : Lp X ∞ μ,
      (∃ G : Lp X q ν, ∀ l : StrongDual 𝕜 X, l.compLp G = T (l.compLp g)) ∧ dist f g < ε := by
    obtain ⟨g, ⟨A, c, hA, -, hd, hg⟩, hfg⟩ := dense_setOf_ae_hasSum_indicator.exists_dist_lt f hε
    obtain ⟨G, -, hG⟩ := exists_ae_hasSum_and_forall_compLp_eq hw hT hA hd hg
    exact ⟨g, ⟨G, hG⟩, hfg⟩
  choose g hgD hg using fun n : ℕ => hdense (1 / (n + 1)) Nat.one_div_pos_of_nat
  choose F hF using hgD
  have hgf : Tendsto g atTop (𝓝 f) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
      tendsto_one_div_add_atTop_nhds_zero_nat
    rw [dist_comm]
    exact (hg n).le
  -- The images form a Cauchy sequence, since `F n - F m` is an image of `g n - g m`.
  have hFF (n m : ℕ) : dist (F n) (F m) ≤ ‖T‖ * dist (g n) (g m) := by
    rw [dist_eq_norm, dist_eq_norm]
    refine norm_le_of_forall_compLp_eq hT fun l => ?_
    rw [compLp_sub, compLp_sub, map_sub, hF, hF]
  have hcauchy : CauchySeq F := by
    refine Metric.cauchySeq_iff.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hgf.cauchySeq (ε / (‖T‖ + 1)) (by positivity)
    refine ⟨N, fun m hm n hn => (hFF m n).trans_lt ?_⟩
    calc ‖T‖ * dist (g m) (g n) ≤ (‖T‖ + 1) * dist (g m) (g n) := by
          gcongr
          linarith
      _ < (‖T‖ + 1) * (ε / (‖T‖ + 1)) := mul_lt_mul_of_pos_left (hN m hm n hn) (by positivity)
      _ = ε := by field_simp
  obtain ⟨F₀, hF₀⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨F₀, fun l => tendsto_nhds_unique (((l.compLpL q ν).continuous.tendsto F₀).comp hF₀) ?_⟩
  exact ((T.continuous.tendsto _).comp (((l.compLpL ∞ μ).continuous.tendsto f).comp hgf)).congr
    fun n => (hF n l).symm

variable (X) in
/-- The extension $`T_X : L^\infty(\mu; X) \to L^q(\nu; X)` of $`T : L^\infty(\mu) \to L^q(\nu)`
that commutes with scalar tests: $`l \circ T_X f = T (l \circ f)` for every $`l \in X^*`. Such an
operator is unique ({forward}`ContinuousLinearMap.eq_linftyExtension_of_forall`). It exists when
{lean}`μ` and {lean}`ν` are σ-finite, {lean}`T` is positive or $`q = \infty`, and each functional
$`f \mapsto \int_E T f \, d\nu`, $`\nu E < \infty`, is integration against an integrable function
({forward}`ContinuousLinearMap.compLp_linftyExtension`), as it is for an adjoint operator
({name}`ContinuousLinearMap.exists_integrable_setIntegral_eq_of_preadjoint`). When no such operator
exists, this is zero ({forward}`ContinuousLinearMap.linftyExtension_eq_zero_of_not_exists`). -/
def linftyExtension (T : Lp 𝕜 ∞ μ →L[𝕜] Lp 𝕜 q ν) : Lp X ∞ μ →L[𝕜] Lp X q ν :=
  open Classical in
  if h : ∃ U : Lp X ∞ μ →L[𝕜] Lp X q ν, ∀ (l : StrongDual 𝕜 X) (f : Lp X ∞ μ),
      l.compLp (U f) = T (l.compLp f) then h.choose else 0

/-- When no bounded operator commutes with scalar tests, {name}`ContinuousLinearMap.linftyExtension`
is zero. -/
theorem linftyExtension_eq_zero_of_not_exists
    (h : ¬∃ U : Lp X ∞ μ →L[𝕜] Lp X q ν, ∀ (l : StrongDual 𝕜 X) (f : Lp X ∞ μ),
      l.compLp (U f) = T (l.compLp f)) :
    T.linftyExtension X = 0 :=
  dite_eq_right h

/-- When some bounded operator commutes with scalar tests, so does
{name}`ContinuousLinearMap.linftyExtension`: $`l \circ T_X f = T (l \circ f)` for every
$`l \in X^*`. -/
theorem compLp_linftyExtension_of_exists
    (h : ∃ U : Lp X ∞ μ →L[𝕜] Lp X q ν, ∀ (l : StrongDual 𝕜 X) (f : Lp X ∞ μ),
      l.compLp (U f) = T (l.compLp f)) (l : StrongDual 𝕜 X) (f : Lp X ∞ μ) :
    l.compLp (T.linftyExtension X f) = T (l.compLp f) := by
  rw [linftyExtension, dite_eq_left h]
  exact h.choose_spec l f

/-- Under the hypotheses of {name}`ContinuousLinearMap.exists_forall_compLp_eq`, the images of
scalar tests assemble into a bounded operator. -/
private theorem exists_forall_compLp_apply_eq [SigmaFinite μ] [SigmaFinite ν] [CompleteSpace X]
    (hw : ∀ E : Set R, MeasurableSet E → ν E < ∞ → ∃ w : S → 𝕜, Integrable w μ ∧
      ∀ f : Lp 𝕜 ∞ μ, ∫ t in E, T f t ∂ν = ∫ s, f s * w s ∂μ)
    (hT : T.IsPositiveOnLp ∨ q = ∞) :
    ∃ U : Lp X ∞ μ →L[𝕜] Lp X q ν, ∀ (l : StrongDual 𝕜 X) (f : Lp X ∞ μ),
      l.compLp (U f) = T (l.compLp f) := by
  choose Φ hΦ using exists_forall_compLp_eq (X := X) hw hT
  let Ψ : Lp X ∞ μ →ₗ[𝕜] Lp X q ν :=
    { toFun := Φ
      map_add' := fun f g => Lp.eq_of_forall_compLp_eq (𝕜 := 𝕜) fun l => by
        simp [hΦ]
      map_smul' := fun c f => Lp.eq_of_forall_compLp_eq (𝕜 := 𝕜) fun l => by
        simp [hΦ] }
  exact ⟨Ψ.mkContinuous ‖T‖ fun f => norm_le_of_forall_compLp_eq hT (hΦ f),
    fun l f => hΦ f l⟩

/-- *The extension commutes with scalar tests.* Let {lean}`μ` and {lean}`ν` be σ-finite, let
$`T : L^\infty(\mu) \to L^q(\nu)` be positive or have $`q = \infty`, and let each functional
$`f \mapsto \int_E T f \, d\nu`, $`\nu E < \infty`, be integration against some $`w \in L^1(\mu)`.
Then $`l \circ T_X f = T (l \circ f)` for every $`l \in X^*`. -/
theorem compLp_linftyExtension [SigmaFinite μ] [SigmaFinite ν] [CompleteSpace X]
    (hw : ∀ E : Set R, MeasurableSet E → ν E < ∞ → ∃ w : S → 𝕜, Integrable w μ ∧
      ∀ f : Lp 𝕜 ∞ μ, ∫ t in E, T f t ∂ν = ∫ s, f s * w s ∂μ)
    (hT : T.IsPositiveOnLp ∨ q = ∞) (l : StrongDual 𝕜 X) (f : Lp X ∞ μ) :
    l.compLp (T.linftyExtension X f) = T (l.compLp f) :=
  compLp_linftyExtension_of_exists (exists_forall_compLp_apply_eq hw hT) l f

/-- The operator form of {name}`ContinuousLinearMap.compLp_linftyExtension`:
$`l \circ T_X = T \circ l` for every $`l \in X^*`. -/
theorem compLpL_comp_linftyExtension [SigmaFinite μ] [SigmaFinite ν] [CompleteSpace X]
    (hw : ∀ E : Set R, MeasurableSet E → ν E < ∞ → ∃ w : S → 𝕜, Integrable w μ ∧
      ∀ f : Lp 𝕜 ∞ μ, ∫ t in E, T f t ∂ν = ∫ s, f s * w s ∂μ)
    (hT : T.IsPositiveOnLp ∨ q = ∞) (l : StrongDual 𝕜 X) :
    l.compLpL q ν ∘L T.linftyExtension X = T ∘L l.compLpL ∞ μ :=
  ext fun f => compLp_linftyExtension hw hT l f

/-- *Uniqueness.* A bounded operator $`U : L^\infty(\mu; X) \to L^q(\nu; X)` with
$`l \circ U f = T (l \circ f)` for every $`l \in X^*` is
{name}`ContinuousLinearMap.linftyExtension`. -/
theorem eq_linftyExtension_of_forall {U : Lp X ∞ μ →L[𝕜] Lp X q ν}
    (hU : ∀ (l : StrongDual 𝕜 X) (f : Lp X ∞ μ), l.compLp (U f) = T (l.compLp f)) :
    U = T.linftyExtension X := by
  ext1 f
  refine Lp.eq_of_forall_compLp_eq (𝕜 := 𝕜) fun l => ?_
  rw [hU, compLp_linftyExtension_of_exists ⟨U, hU⟩]

/-- *The norm bound.* For positive {lean}`T` or $`q = \infty`, $`\|T_X\| \le \|T\|`. -/
theorem norm_linftyExtension_le (hT : T.IsPositiveOnLp ∨ q = ∞) :
    ‖T.linftyExtension X‖ ≤ ‖T‖ := by
  by_cases h : ∃ U : Lp X ∞ μ →L[𝕜] Lp X q ν, ∀ (l : StrongDual 𝕜 X) (f : Lp X ∞ μ),
      l.compLp (U f) = T (l.compLp f)
  · exact opNorm_le_bound _ (norm_nonneg _) fun f =>
      norm_le_of_forall_compLp_eq hT (compLp_linftyExtension_of_exists h · f)
  · rw [linftyExtension_eq_zero_of_not_exists h, norm_zero]
    exact norm_nonneg _

/-- *The tensor identity.* Under the hypotheses of
{name}`ContinuousLinearMap.compLp_linftyExtension`,
$`T_X (\varphi \otimes x) = (T \varphi) \otimes x`. -/
theorem linftyExtension_toSpanSingleton_compLp [SigmaFinite μ] [SigmaFinite ν] [CompleteSpace X]
    (hw : ∀ E : Set R, MeasurableSet E → ν E < ∞ → ∃ w : S → 𝕜, Integrable w μ ∧
      ∀ f : Lp 𝕜 ∞ μ, ∫ t in E, T f t ∂ν = ∫ s, f s * w s ∂μ)
    (hT : T.IsPositiveOnLp ∨ q = ∞) (φ : Lp 𝕜 ∞ μ) (x : X) :
    T.linftyExtension X ((toSpanSingleton 𝕜 x).compLp φ) = (toSpanSingleton 𝕜 x).compLp (T φ) := by
  refine Lp.eq_of_forall_compLp_eq (𝕜 := 𝕜) fun l => ?_
  simp [compLp_linftyExtension hw hT, compLp_comp_toSpanSingleton]

/-- Under the hypotheses of {name}`ContinuousLinearMap.compLp_linftyExtension`, {lean}`T` has a
tensor extension to {lean}`X`: {name}`ContinuousLinearMap.linftyExtension` satisfies the tensor
identity ({name}`ContinuousLinearMap.linftyExtension_toSpanSingleton_compLp`). -/
theorem hasTensorExtension_of_exists_integrable_setIntegral_eq [SigmaFinite μ] [SigmaFinite ν]
    [CompleteSpace X]
    (hw : ∀ E : Set R, MeasurableSet E → ν E < ∞ → ∃ w : S → 𝕜, Integrable w μ ∧
      ∀ f : Lp 𝕜 ∞ μ, ∫ t in E, T f t ∂ν = ∫ s, f s * w s ∂μ)
    (hT : T.IsPositiveOnLp ∨ q = ∞) : T.HasTensorExtension X :=
  .intro _ (linftyExtension_toSpanSingleton_compLp hw hT)

/-- *The norm of the extension.* Under the hypotheses of
{name}`ContinuousLinearMap.compLp_linftyExtension`, $`\|T_X\| = \|T\|` for a nonzero fibre. -/
theorem norm_linftyExtension [Nontrivial X] [SigmaFinite μ] [SigmaFinite ν] [CompleteSpace X]
    (hw : ∀ E : Set R, MeasurableSet E → ν E < ∞ → ∃ w : S → 𝕜, Integrable w μ ∧
      ∀ f : Lp 𝕜 ∞ μ, ∫ t in E, T f t ∂ν = ∫ s, f s * w s ∂μ)
    (hT : T.IsPositiveOnLp ∨ q = ∞) : ‖T.linftyExtension X‖ = ‖T‖ :=
  (norm_linftyExtension_le hT).antisymm
    (norm_le_norm_of_forall_toSpanSingleton_compLp (linftyExtension_toSpanSingleton_compLp hw hT))

/-- *The extension on countably valued classes.* Under the hypotheses of
{name}`ContinuousLinearMap.compLp_linftyExtension`, if $`f = \sum_i \mathbf{1}_{A_i} x_i` almost
everywhere with pairwise disjoint measurable sets $`A_i`, then $`\sum_i (T \mathbf{1}_{A_i}) x_i`
converges almost everywhere to $`T_X f`. -/
theorem ae_hasSum_linftyExtension_apply [SigmaFinite μ] [SigmaFinite ν] [CompleteSpace X]
    [Countable ι]
    (hw : ∀ E : Set R, MeasurableSet E → ν E < ∞ → ∃ w : S → 𝕜, Integrable w μ ∧
      ∀ f : Lp 𝕜 ∞ μ, ∫ t in E, T f t ∂ν = ∫ s, f s * w s ∂μ)
    (hT : T.IsPositiveOnLp ∨ q = ∞) (hA : ∀ i, MeasurableSet (A i))
    (hd : Pairwise (Disjoint on A)) {x : ι → X} {f : Lp X ∞ μ}
    (hf : ∀ᵐ s ∂μ, HasSum (fun i => (A i).indicator (fun _ => x i) s) (f s)) :
    ∀ᵐ t ∂ν, HasSum (fun i => T (linftyIndicator μ 𝕜 (A i) (hA i)) t • x i)
      (T.linftyExtension X f t) := by
  obtain ⟨F, hF, hFl⟩ := exists_ae_hasSum_and_forall_compLp_eq hw hT hA hd hf
  have h : F = T.linftyExtension X f :=
    Lp.eq_of_forall_compLp_eq (𝕜 := 𝕜) fun l => by rw [hFl, compLp_linftyExtension hw hT]
  exact h ▸ hF

/-- *The series determine the extension.* Under the hypotheses of
{name}`ContinuousLinearMap.compLp_linftyExtension`, a bounded operator
$`U : L^\infty(\mu; X) \to L^q(\nu; X)` such that $`\sum_n (T \mathbf{1}_{A_n}) x_n = U f` almost
everywhere whenever $`f = \sum_n \mathbf{1}_{A_n} x_n` with pairwise disjoint measurable sets $`A_n`
of finite measure is {name}`ContinuousLinearMap.linftyExtension`. -/
theorem eq_linftyExtension_of_ae_hasSum [SigmaFinite μ] [SigmaFinite ν] [CompleteSpace X]
    (hw : ∀ E : Set R, MeasurableSet E → ν E < ∞ → ∃ w : S → 𝕜, Integrable w μ ∧
      ∀ f : Lp 𝕜 ∞ μ, ∫ t in E, T f t ∂ν = ∫ s, f s * w s ∂μ)
    (hT : T.IsPositiveOnLp ∨ q = ∞) {U : Lp X ∞ μ →L[𝕜] Lp X q ν}
    (hU : ∀ (A : ℕ → Set S) (hA : ∀ n, MeasurableSet (A n)), (∀ n, μ (A n) ≠ ∞) →
      Pairwise (Disjoint on A) → ∀ (x : ℕ → X) (f : Lp X ∞ μ),
        (∀ᵐ s ∂μ, HasSum (fun n => (A n).indicator (fun _ => x n) s) (f s)) →
        ∀ᵐ t ∂ν, HasSum (fun n => T (linftyIndicator μ 𝕜 (A n) (hA n)) t • x n) (U f t)) :
    U = T.linftyExtension X := by
  refine coeFn_injective (Continuous.ext_on dense_setOf_ae_hasSum_indicator U.continuous
    (T.linftyExtension X).continuous ?_)
  rintro g ⟨A, x, hA, hμA, hd, hg⟩
  refine Lp.ext ?_
  filter_upwards [hU A hA (fun n => (hμA n).ne) hd x g hg,
    ae_hasSum_linftyExtension_apply hw hT hA hd hg] with t h₁ h₂
  exact h₁.unique h₂

/-- *Adjoint operators on $`L^\infty` extend to Bochner spaces.* Let {lean}`μ` and {lean}`ν` be
σ-finite, let $`1 \le r \le \infty` and $`1/r + 1/q = 1`, and let $`T : L^\infty(\mu) \to L^q(\nu)`
have a preadjoint $`V : L^r(\nu) \to L^1(\mu)`: $`\int (T f) g \, d\nu = \int f (V g) \, d\mu`.
Assume that {lean}`T` is positive when $`r > 1`. Then there is a unique bounded operator
$`T_X : L^\infty(\mu; X) \to L^q(\nu; X)` that satisfies the tensor identity
$`T_X (\varphi \otimes x) = (T \varphi) \otimes x`, has $`\|T_X\| \le \|T\|`, with equality for a
nonzero fibre, and has $`\sum_n (T \mathbf{1}_{A_n}) x_n = T_X f` almost everywhere whenever
$`f = \sum_n \mathbf{1}_{A_n} x_n` with pairwise disjoint measurable sets $`A_n` of finite measure.
This series property alone already determines $`T_X`
({name}`ContinuousLinearMap.eq_linftyExtension_of_ae_hasSum`), and it holds without the finiteness
condition ({name}`ContinuousLinearMap.ae_hasSum_linftyExtension_apply`). -/
theorem existsUnique_linftyExtension_of_preadjoint [SigmaFinite μ] [SigmaFinite ν]
    [CompleteSpace X] {r : ℝ≥0∞} [Fact (1 ≤ r)] (hqr : r⁻¹ + q⁻¹ = 1)
    (V : Lp 𝕜 r ν → Lp 𝕜 1 μ)
    (hV : ∀ (f : Lp 𝕜 ∞ μ) (g : Lp 𝕜 r ν), ∫ t, T f t * g t ∂ν = ∫ s, f s * V g s ∂μ)
    (hpos : 1 < r → T.IsPositiveOnLp) :
    ∃! U : Lp X ∞ μ →L[𝕜] Lp X q ν,
      (∀ (φ : Lp 𝕜 ∞ μ) (x : X),
        U ((toSpanSingleton 𝕜 x).compLp φ) = (toSpanSingleton 𝕜 x).compLp (T φ)) ∧
      ‖U‖ ≤ ‖T‖ ∧ (Nontrivial X → ‖U‖ = ‖T‖) ∧
      ∀ (A : ℕ → Set S) (hA : ∀ n, MeasurableSet (A n)), (∀ n, μ (A n) ≠ ∞) →
        Pairwise (Disjoint on A) → ∀ (x : ℕ → X) (f : Lp X ∞ μ),
          (∀ᵐ s ∂μ, HasSum (fun n => (A n).indicator (fun _ => x n) s) (f s)) →
          ∀ᵐ t ∂ν, HasSum (fun n => T (linftyIndicator μ 𝕜 (A n) (hA n)) t • x n) (U f t) := by
  have hT : T.IsPositiveOnLp ∨ q = ∞ := by
    rcases (Fact.out : 1 ≤ r).lt_or_eq with h | rfl
    · exact .inl (hpos h)
    · exact .inr (by simpa using hqr)
  have hw := fun (E : Set R) (hE : MeasurableSet E) (hνE : ν E < ∞) =>
    exists_integrable_setIntegral_eq_of_preadjoint V hV hE hνE
  refine ⟨T.linftyExtension X, ⟨linftyExtension_toSpanSingleton_compLp hw hT,
      norm_linftyExtension_le hT, fun _ => norm_linftyExtension hw hT,
      fun A hA _ hd x f hf => ae_hasSum_linftyExtension_apply hw hT hA hd hf⟩,
    fun U hU => eq_linftyExtension_of_ae_hasSum hw hT hU.2.2.2⟩

end ContinuousLinearMap
