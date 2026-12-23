/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.FourierType.Basic
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.Fourier.Prod
import TauCeti.Analysis.Normed.Lp.WithLp
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Data.ENNReal.Holder
import TauCeti.MeasureTheory.Function.Lp.Iterated
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Function.Lp.MixedNorm.Interchange
import TauCeti.MeasureTheory.Function.Lp.WithLpVolume
import TauCeti.MeasureTheory.Function.LpSeminorm.ContinuousOn
import scripts.DocRoles

set_option doc.verso true

/-!
# Fourier type in different dimensions

Let $`X` be a complex Banach space. A _Fourier bound_ $`A` for $`X` on a finite-dimensional real
inner product space $`V` at the exponents $`(p, q)` ({name}`TauCeti.FourierBound` applied to $`X`,
$`V`, $`p`, $`q`, $`A`) bounds the $`X`-valued Fourier integral from $`L^p(V; X)` to $`L^q(V; X)`.
This file compares Fourier bounds on spaces of different dimensions.

* A Fourier bound only depends on $`V` up to linear isometry
  ({name}`LinearIsometryEquiv.fourierBound_domain_iff`), hence only on the dimension of $`V`
  ({name}`TauCeti.fourierBound_congr_of_finrank_eq`): the Fourier integral commutes with isometries.
  These, and the bound $`1` in dimension zero ({name}`TauCeti.fourierBound_of_finrank_eq_zero`), are
  proved in {module}`TauCeti.Analysis.Fourier.FourierType.Basic`.
* *Products.* For $`p \le q` and $`p < \infty`, Fourier bounds $`A` on $`V` and $`B` on $`W` give
  the Fourier bound $`A B` on the Euclidean product $`V \times W`
  ({forward}`TauCeti.FourierBound.withLp_prod`). On the product the Fourier integral is the partial
  transform in the second variable followed by the partial transform in the first. The bound for
  $`W` controls each section $`x \mapsto \|\mathcal{F}_W f (x, \cdot)\|_q`, the bound for $`V` then
  controls $`\|\mathcal{F} f (\cdot, \eta)\|_q` for almost every frequency $`\eta`, and the two
  estimates are joined by Minkowski's inequality
  $`\|\|\cdot\|_{L^p_x}\|_{L^q_{\eta}} \le \|\|\cdot\|_{L^q_{\eta}}\|_{L^p_x}` for mixed norms. For
  $`q = \infty` the sections $`\mathcal{F}_W f (x, \cdot)` are continuous, so the bound for $`W`
  holds at every frequency and no exchange of norms is needed.
* *Factors.* Conversely, a Fourier bound on $`W \times V` descends to $`V`. Tensoring $`f : V \to X`
  with a scalar test function $`g` on $`W` multiplies both sides of the Fourier estimate by norms of
  $`g` ({forward}`TauCeti.FourierBound.eLpNorm_fourier_mul_le_of_withLp_prod`), so the bound on $`V`
  loses the factor $`\|g\|_p / \|\mathcal{F} g\|_q`
  ({forward}`TauCeti.FourierBound.of_withLp_prod_of_eLpNorm_le`). The Gaussian $`\exp(-\pi \|w\|^2)`
  is its own Fourier transform, and it gives the factor $`(q^{1 / q} / p^{1 / p})^{\dim W / 2}`
  ({forward}`TauCeti.FourierBound.of_withLp_prod`). Its bases $`r^{1 / r}` are positive for every
  exponent $`r \ne 0`, including $`r = \infty` ({name}`ENNReal.toReal_rpow_inv_toReal_pos` in
  {module}`TauCeti.Analysis.SpecialFunctions.Pow.Real`).

Iterating these transfers admissible bounds between positive dimensions
({forward}`TauCeti.FourierBound.pow_finrank`, {forward}`TauCeti.FourierBound.of_finrank_le`, and
{forward}`TauCeti.fourierBound_euclideanSpace_dimension` on $`\mathbb{R}^d`). In particular a Banach
space has Fourier type $`p` in one positive dimension exactly when it has Fourier type $`p` in every
positive dimension. For $`F_d = \operatorname{fourierENorm}(X, \mathbb{R}^d, p, p')`, the
comparison

$`(p^{1 / p} / p'^{1 / p'})^{(d - 1) / 2} F_1 \le F_d \le F_1^d`

at conjugate exponents $`(p, p')`, $`1 \le p \le 2`, and $`d \ge 1` is proved by
{name (scope := "TauCeti.Analysis.Fourier.FourierType.Norm")}`TauCeti.fourierENorm_euclideanSpace_dimension`
in {module -checked}`TauCeti.Analysis.Fourier.FourierType.Norm`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces, Volume I:
  Martingales and Littlewood–Paley Theory*, Section 2.4, on Fourier type in different
  dimensions.
-/

public section

noncomputable section

open MeasureTheory Filter Module WithLp ContinuousLinearMap
open scoped ENNReal NNReal FourierTransform Real RealInnerProductSpace SchwartzMap

namespace TauCeti

variable {X V W : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W]
  {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] {A B : ℝ≥0}

/-! ### Functions on a Euclidean product -/

section Product

/-- *Tensoring a Fourier estimate.* If {lean}`A` is a Fourier bound for {lean}`X` on the Euclidean
product $`W \times V`, then for an integrable scalar $`g \in L^p(W)` and an integrable
$`f \in L^p(V; X)`, $`\|\mathcal{F} g\|_q \|\mathcal{F} f\|_q \le A \|g\|_p \|f\|_p`: apply the
bound to $`(w, v) \mapsto g w \cdot f v`. -/
theorem FourierBound.eLpNorm_fourier_mul_le_of_withLp_prod
    (h : FourierBound X (WithLp 2 (W × V)) p q A) {g : W → ℂ} (hg : Integrable g)
    (hgp : MemLp g p volume) {f : V → X} (hf : Integrable f) (hfp : MemLp f p volume) :
    eLpNorm (𝓕 g) q volume * eLpNorm (𝓕 f) q volume ≤
      A * (eLpNorm g p volume * eLpNorm f p volume) := by
  set F : WithLp 2 (W × V) → X := fun z ↦ g z.fst • f z.snd
  have hF : Integrable F := integrable_comp_toLp_prod_iff.mp (by
    simpa only [F, WithLp.toLp_fst, WithLp.toLp_snd] using hg.smul_prod hf)
  have hFp : MemLp F p volume := by
    rw [memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le Fact.out).ne',
      eLpNorm_withLp_prod_smul hg.aestronglyMeasurable hf.aestronglyMeasurable]
    exact ENNReal.mul_lt_top hgp.eLpNorm_lt_top hfp.eLpNorm_lt_top
  have key := h.eLpNorm_fourier_le hF hFp
  rwa [funext (Real.fourier_prod_smul g f), eLpNorm_withLp_prod_smul
    hg.continuous_fourier.aestronglyMeasurable hf.continuous_fourier.aestronglyMeasurable,
    eLpNorm_withLp_prod_smul hg.aestronglyMeasurable hf.aestronglyMeasurable] at key

/-- *Fourier bounds descend to factors.* Let {lean}`A` be a Fourier bound for {lean}`X` on the
Euclidean product $`W \times V`, with $`p < \infty`. If an integrable scalar test function {lean}`g`
on {lean}`W` has $`0 < \|\mathcal{F} g\|_q < \infty` and $`\|g\|_p \le c \|\mathcal{F} g\|_q`, then
{lean}`A * c` is a Fourier bound for {lean}`X` on {lean}`V`. -/
theorem FourierBound.of_withLp_prod_of_eLpNorm_le [CompleteSpace X]
    (h : FourierBound X (WithLp 2 (W × V)) p q A) (hp : p ≠ ∞) {g : W → ℂ} (hg : Integrable g)
    (hFg₀ : eLpNorm (𝓕 g) q volume ≠ 0)
    (hFg : eLpNorm (𝓕 g) q volume ≠ ∞) {c : ℝ≥0}
    (hc : eLpNorm g p volume ≤ c * eLpNorm (𝓕 g) q volume) :
    FourierBound X V p q (A * c) := by
  -- `‖g‖_p ≤ c ‖𝓕 g‖_q < ∞`, so `g ∈ Lᵖ(W)`.
  have hgp : MemLp g p volume :=
    (memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le Fact.out).ne').2
      (hc.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hFg.lt_top))
  refine fourierBound_of_forall_eLpNorm_fourier_le hp fun f hf hfp ↦ ?_
  refine (ENNReal.mul_le_mul_iff_right hFg₀ hFg).1 ?_
  calc eLpNorm (𝓕 g) q volume * eLpNorm (𝓕 f) q volume
      ≤ A * (eLpNorm g p volume * eLpNorm f p volume) :=
        h.eLpNorm_fourier_mul_le_of_withLp_prod hg hgp hf hfp
    _ ≤ A * (c * eLpNorm (𝓕 g) q volume * eLpNorm f p volume) := by gcongr
    _ = eLpNorm (𝓕 g) q volume * (↑(A * c) * eLpNorm f p volume) := by
        push_cast
        ring

/-- *Fourier bounds descend to factors, with the Gaussian constant.* If {lean}`A` is a Fourier bound
for {lean}`X` on the Euclidean product $`W \times V`, with $`p < \infty`, then
$`A (q^{1 / q} / p^{1 / p})^{\dim W / 2}` is a Fourier bound for {lean}`X` on {lean}`V` (with
{name}`ENNReal.toReal` reading $`\infty` and $`1 / \infty` as $`0`, and $`0^0 = 1`). Test with the
self-dual Gaussian $`\exp(-\pi \|w\|^2)` on {lean}`W`, whose $`L^r` norm is $`r^{-\dim W / (2 r)}`.
-/
theorem FourierBound.of_withLp_prod [CompleteSpace X]
    (h : FourierBound X (WithLp 2 (W × V)) p q A) (hp : p ≠ ∞) :
    FourierBound X V p q
      (A * ((q.toReal ^ (q⁻¹).toReal / p.toReal ^ (p⁻¹).toReal) ^
        ((finrank ℝ W : ℝ) / 2)).toNNReal) := by
  have hp₀ : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hq₀ : q ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  -- The self-dual Gaussian `g = exp (-π ‖w‖²)` has `‖g‖_r = (r ^ (1 / r)) ^ (-dim W / 2)`.
  set g : 𝓢(W, ℂ) := SchwartzMap.gaussian (b := π) (by simpa using Real.pi_pos)
  have hFg : 𝓕 (g : W → ℂ) = g := by
    rw [← SchwartzMap.fourier_coe, SchwartzMap.fourier_gaussian_pi]
  have hgr {r : ℝ≥0∞} (hr : r ≠ 0) := SchwartzMap.eLpNorm_gaussian_pi (V := W) hr
  -- The bases `a = p ^ (1 / p)` and `b = q ^ (1 / q)` are positive.
  set a := p.toReal ^ (p⁻¹).toReal
  set b := q.toReal ^ (q⁻¹).toReal
  have ha : 0 < a := ENNReal.toReal_rpow_inv_toReal_pos hp₀
  have hb : 0 < b := ENNReal.toReal_rpow_inv_toReal_pos hq₀
  refine h.of_withLp_prod_of_eLpNorm_le hp g.integrable ?_ ?_ (le_of_eq ?_)
  · rw [hFg, hgr hq₀, ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact Real.rpow_pos_of_pos hb _
  · rw [hFg, hgr hq₀]
    exact ENNReal.ofReal_ne_top
  · -- The ratio identity `a ^ (-n / 2) = (b / a) ^ (n / 2) * b ^ (-n / 2)` with `n = dim W`.
    have hab : a ^ (-(finrank ℝ W : ℝ) / 2) =
        (b / a) ^ ((finrank ℝ W : ℝ) / 2) * b ^ (-(finrank ℝ W : ℝ) / 2) := by
      rw [neg_div, Real.rpow_neg ha.le, Real.rpow_neg hb.le, Real.div_rpow hb.le ha.le]
      field_simp
    rw [hFg, hgr hp₀, hgr hq₀, ENNReal.ofNNReal_toNNReal, ← ENNReal.ofReal_mul (by positivity),
      hab]

/-- The first half of the product estimate: if {lean}`B` is a Fourier bound for {lean}`X` on
{lean}`W` and $`p \le q`, the partial Fourier transform
$`G (x, \eta) = \mathcal{F} (F (x, \cdot)) \eta` of an integrable $`F \in L^p(V \times W; X)` has
mixed norm $`\|\|G (\cdot, \eta)\|_{L^p}\|_{L^q_{\eta}} \le B \|F\|_p`. Exchange the two norms by
Minkowski's inequality and apply {lean}`B` on almost every section $`F (x, \cdot)`. -/
private theorem eLpNorm_eLpNorm_fourier_prod_right_le (hB : FourierBound X W p q B)
    (hpq : p ≤ q) {F : V × W → X}
    (hF : Integrable F ((volume : Measure V).prod volume))
    (hFp : MemLp F p ((volume : Measure V).prod volume)) :
    eLpNorm (fun η ↦ eLpNorm (fun x ↦ 𝓕 (fun y ↦ F (x, y)) η) p volume) q volume ≤
      B * eLpNorm F p ((volume : Measure V).prod volume) := by
  have hG := hF.aestronglyMeasurable.fourier_prod_right
  have hsec : ∀ᵐ x ∂(volume : Measure V), eLpNorm (fun η ↦ 𝓕 (fun y ↦ F (x, y)) η) q volume ≤
      B * eLpNorm (fun y ↦ F (x, y)) p volume := by
    filter_upwards [hF.prod_right_ae, hFp.ae_memLp_prod_right] with x hx₁ hxp
    exact hB.eLpNorm_fourier_le hx₁ hxp
  refine (eLpNorm_eLpNorm_swap_le hG hpq).trans ?_
  calc eLpNorm (fun x ↦ eLpNorm (fun η ↦ 𝓕 (fun y ↦ F (x, y)) η) q volume) p volume
      ≤ B * eLpNorm (fun x ↦ eLpNorm (fun y ↦ F (x, y)) p volume) p volume :=
        eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' p hG.eLpNorm_prod_right (by simpa using hsec)
    _ = B * eLpNorm F p ((volume : Measure V).prod volume) := by
        rw [← eLpNorm_prod_eq_eLpNorm_eLpNorm hF.aestronglyMeasurable]

/-- *Fourier bounds multiply on products.* For $`p \le q` and $`p < \infty`, if {lean}`A` is a
Fourier bound for {lean}`X` on {lean}`V` and {lean}`B` is one on {lean}`W`, then $`A B` is a Fourier
bound for {lean}`X` on the Euclidean product $`V \times W`.

The Fourier integral on $`V \times W` is the partial transform in $`y \in W` followed by the partial
transform in $`x \in V`. The bound {lean}`B` controls $`\|\mathcal{F}_W f (x, \cdot)\|_q` for almost
every $`x`, Minkowski's inequality for mixed norms ($`p \le q`) exchanges the order of the norms,
and the bound {lean}`A` then controls $`\|\mathcal{F} f (\cdot, \eta)\|_q` for almost every $`\eta`.
-/
theorem FourierBound.withLp_prod [CompleteSpace X] (hA : FourierBound X V p q A)
    (hB : FourierBound X W p q B) (hpq : p ≤ q) (hp : p ≠ ∞) :
    FourierBound X (WithLp 2 (V × W)) p q (A * B) := by
  have hq₀ : q ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  refine fourierBound_of_forall_eLpNorm_fourier_le hp fun f hf hfp ↦ ?_
  set μ := (volume : Measure V)
  set ν := (volume : Measure W)
  -- Work with `F = f ∘ toLp` on `V × W` and its partial transform `G` in the second variable.
  have hto : MeasurePreserving (toLp 2) (μ.prod ν) (volume : Measure (WithLp 2 (V × W))) :=
    WithLp.volume_preserving_toLp V W
  set F : V × W → X := fun z ↦ f (toLp 2 z)
  have hF : Integrable F (μ.prod ν) := hf.comp_toLp_prod
  have hFp : eLpNorm F p (μ.prod ν) = eLpNorm f p volume :=
    eLpNorm_comp_measurePreserving hfp.aestronglyMeasurable hto
  set G : V × W → X := fun z ↦ 𝓕 (fun y ↦ F (z.1, y)) z.2
  have hG : AEStronglyMeasurable G (μ.prod ν) :=
    hF.aestronglyMeasurable.fourier_prod_right
  have hfG (ξ : V) (η : W) : 𝓕 f (toLp 2 (ξ, η)) = 𝓕 (fun x ↦ G (x, η)) ξ := by
    rw [Real.fourier_eq_partialFourierFst_partialFourierSnd hf]
    -- Both sides are the iterated transform; the right side unfolds the local definition of `G`.
    simp only [Real.partialFourierFst_apply, Real.partialFourierSnd_apply, toLp_fst, toLp_snd]
    rfl
  -- The bound `B` and Minkowski's inequality control the mixed norm of `G`.
  have hmix : eLpNorm (fun η ↦ eLpNorm (fun x ↦ G (x, η)) p μ) q ν ≤ B * eLpNorm f p volume :=
    (eLpNorm_eLpNorm_fourier_prod_right_le hB hpq hF
      (hfp.comp_measurePreserving hto)).trans_eq (by rw [hFp])
  -- Almost every section `G (·, η)` is integrable and in `Lᵖ`, so the bound `A` applies.
  have hsecV : ∀ᵐ η ∂ν, eLpNorm (fun ξ ↦ 𝓕 f (toLp 2 (ξ, η))) q μ ≤
      A * eLpNorm (fun x ↦ G (x, η)) p μ := by
    have hfin : ∀ᵐ η ∂ν, eLpNorm (fun x ↦ G (x, η)) p μ < ∞ :=
      ae_lt_top_of_eLpNorm_ne_top hq₀ (hmix.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top
        ((memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le Fact.out).ne').1 hfp))).ne
    filter_upwards [hfin, hG.prodMk_right] with η hηp hηm
    -- `‖G (x, η)‖ ≤ ∫ ‖F (x, y)‖ dy`, which is integrable in `x`.
    have hη₁ : Integrable (fun x ↦ G (x, η)) μ :=
      hF.integral_norm_prod_left.mono' hηm
        (ae_of_all _ fun x ↦ Real.norm_fourier_le_integral_norm _ _)
    simp_rw [hfG]
    exact hA.eLpNorm_fourier_le hη₁
      ((memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le Fact.out).ne').2 hηp)
  -- Compute the `L^q` norm on `V × W` with the inner integral over `V`, and combine.
  have hFf : AEStronglyMeasurable (fun z : V × W ↦ 𝓕 f (toLp 2 z)) (μ.prod ν) :=
    (hf.continuous_fourier.comp (by fun_prop)).aestronglyMeasurable
  calc eLpNorm (𝓕 f) q volume
      = eLpNorm (fun η ↦ eLpNorm (fun ξ ↦ 𝓕 f (toLp 2 (ξ, η))) q μ) q ν := by
        rw [← eLpNorm_comp_measurePreserving hf.continuous_fourier.aestronglyMeasurable hto,
          ← eLpNorm_prod_eq_eLpNorm_eLpNorm_left hFf]
        -- `𝓕 f ∘ toLp 2` is `z ↦ 𝓕 f (toLp 2 z)` by definition of composition.
        rfl
    _ ≤ A * eLpNorm (fun η ↦ eLpNorm (fun x ↦ G (x, η)) p μ) q ν :=
        eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' q hFf.eLpNorm_prod_left (by simpa using hsecV)
    _ ≤ A * (B * eLpNorm f p volume) := by gcongr
    _ = ↑(A * B) * eLpNorm f p volume := by push_cast; ring

end Product

/-! ### Comparison between dimensions -/

section Dimension

/-- *Fourier bounds in higher dimensions.* For $`p \le q` and $`p < \infty`, if {lean}`A` is a
Fourier bound for {lean}`X` on a space {lean}`V` of dimension one, then $`A^{\dim W}` is a Fourier
bound for {lean}`X` on every space {lean}`W`. -/
theorem FourierBound.pow_finrank [CompleteSpace X] (h : FourierBound X V p q A)
    (hV : finrank ℝ V = 1) (hpq : p ≤ q) (hp : p ≠ ∞) :
    FourierBound X W p q (A ^ finrank ℝ W) := by
  -- Induction on the dimension, through the Euclidean spaces `ℝⁿ⁺¹ ≃ ℝⁿ × V`.
  have key (n : ℕ) : FourierBound X (EuclideanSpace ℝ (Fin n)) p q (A ^ n) := by
    induction n with
    | zero => simpa using fourierBound_of_finrank_eq_zero (by simp)
    | succ n ih =>
      rw [pow_succ]
      exact (fourierBound_congr_of_finrank_eq
        (by simp [WithLp.finrank_eq, Module.finrank_prod, hV])).1 (ih.withLp_prod h hpq hp)
  exact (fourierBound_congr_of_finrank_eq (by simp)).1 (key _)

/-- *Fourier bounds in lower dimensions.* For $`p < \infty`, if {lean}`A` is a Fourier bound for
{lean}`X` on {lean}`W`, then $`A (q^{1 / q} / p^{1 / p})^{(\dim W - \dim V) / 2}` is a Fourier bound
for {lean}`X` on every space {lean}`V` of dimension at most $`\dim W` (with {name}`ENNReal.toReal`
reading $`\infty` and $`1 / \infty` as $`0`, and $`0^0 = 1`). Write {lean}`W` as
$`\mathbb{R}^k \times V` and tensor with a Gaussian on $`\mathbb{R}^k`. -/
theorem FourierBound.of_finrank_le [CompleteSpace X] (h : FourierBound X W p q A) (hp : p ≠ ∞)
    (hVW : finrank ℝ V ≤ finrank ℝ W) :
    FourierBound X V p q
      (A * ((q.toReal ^ (q⁻¹).toReal / p.toReal ^ (p⁻¹).toReal) ^
        (((finrank ℝ W - finrank ℝ V : ℕ) : ℝ) / 2)).toNNReal) := by
  have h' := (fourierBound_congr_of_finrank_eq
    (W := WithLp 2 (EuclideanSpace ℝ (Fin (finrank ℝ W - finrank ℝ V)) × V))
    (by simp [WithLp.finrank_eq, Module.finrank_prod, Nat.sub_add_cancel hVW])).1 h
  simpa using h'.of_withLp_prod hp

/-- *Fourier type in different dimensions on $`\mathbb{R}^d`.* Let $`1 \le p \le 2` and $`q = p'`
the conjugate exponent, and $`d \ge 1`. A Fourier bound {lean}`A` for {lean}`X` on $`\mathbb{R}`
gives the Fourier bound $`A^d` on $`\mathbb{R}^d`, and a Fourier bound {lean}`A` on $`\mathbb{R}^d`
gives the Fourier bound $`A (q^{1 / q} / p^{1 / p})^{(d - 1) / 2}` on $`\mathbb{R}`. Hence {lean}`X`
has Fourier type {lean}`p` on $`\mathbb{R}` exactly when it has Fourier type {lean}`p` on
$`\mathbb{R}^d`. -/
theorem fourierBound_euclideanSpace_dimension [CompleteSpace X] {d : ℕ} (hd : 0 < d)
    (hp : p ≤ 2) (hpq : p⁻¹ + q⁻¹ = 1) (A : ℝ≥0) :
    (FourierBound X (EuclideanSpace ℝ (Fin 1)) p q A →
      FourierBound X (EuclideanSpace ℝ (Fin d)) p q (A ^ d)) ∧
    (FourierBound X (EuclideanSpace ℝ (Fin d)) p q A →
      FourierBound X (EuclideanSpace ℝ (Fin 1)) p q
        (A * ((q.toReal ^ (q⁻¹).toReal / p.toReal ^ (p⁻¹).toReal) ^
          (((d : ℝ) - 1) / 2)).toNNReal)) := by
  have : p.HolderConjugate q := (ENNReal.holderTriple_iff p q 1).2 (by rwa [inv_one])
  have hp' : p ≠ ∞ := (hp.trans_lt ENNReal.ofNat_lt_top).ne
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa using h.pow_finrank (W := EuclideanSpace ℝ (Fin d)) (by simp)
      (hp.trans (ENNReal.HolderConjugate.two_le hp)) hp'
  · have hcast : (((finrank ℝ (EuclideanSpace ℝ (Fin d)) -
        finrank ℝ (EuclideanSpace ℝ (Fin 1)) : ℕ) : ℝ)) = (d : ℝ) - 1 := by
      simp [Nat.cast_sub (Nat.one_le_iff_ne_zero.2 hd.ne')]
    simpa only [hcast] using
      h.of_finrank_le (V := EuclideanSpace ℝ (Fin 1)) hp'
        (by simp only [finrank_euclideanSpace_fin]; omega)

end Dimension

end TauCeti
