/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lorentz.Embedding
public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
import TauCeti.MeasureTheory.Function.Lorentz.Distribution
import scripts.DocRoles

set_option doc.verso true

/-!
# Continuous functions in $`L^{p, 1}` and factorization of dominated operators

Let $`K` be a compact space with a probability measure $`\mu`, and let $`1 \le p < \infty`. A
continuous function $`f : C(K, E)` has Lorentz gauge $`\|f\|_{p, 1} \le p \|f\|_{\infty}`, so taking
classes is a bounded linear map {forward}`ContinuousMap.toLorentz` p μ 𝕜 hp from $`C(K, E)` to
$`L^{p, 1}(\mu; E)` (Lorentz E p 1 μ), continuous and $`\Bbbk`-linear.

When $`K` is a normal space and $`\mu` is weakly regular, continuous functions are dense in
$`L^{p, 1}(\mu; E)` ({forward}`ContinuousMap.toLorentz_denseRange`). A function of $`L^{p, 1}` is
approximated by its truncations at large heights, by dominated convergence in the distribution
formula; a bounded function lies in $`L^r` for $`r = p + 1`, where continuous functions are dense,
and the probability-space embedding $`\|\cdot\|_{p, 1} / p \le L(p, r) \|\cdot\|_r` transfers the
approximation back to $`L^{p, 1}`.

Consequently an operator $`T` on $`C(K, E)` with values in a Banach space and dominated by the
normalized Lorentz gauge, $`\|T f\| \le C \|f\|_{p, 1} / p`, factors as $`T = S \circ J` through the
class map $`J` into $`L^{p, 1}(\mu; E)`, with $`\|S v\| \le C \|v\|_{p, 1} / p`, and the factor $`S`
is unique ({forward}`ContinuousLinearMap.exists_comp_toLorentz_eq`,
{forward}`ContinuousLinearMap.comp_toLorentz_injective`). Restricting $`S` to
$`L^r(\mu; E) \subseteq L^{p, 1}(\mu; E)` for $`p < r < \infty` extends $`T` to $`L^r` with norm at
most {forward_lean (ns := TauCeti.MemLorentz)}`C * lorentzEmbeddingConstant p r`
({forward}`ContinuousLinearMap.exists_comp_toLp_eq`). This is the factorization step of Pisier's
theorem on operators from $`C(K)` into spaces of finite cotype.

## Main declarations

* {forward}`MeasureTheory.MemLp.exists_continuousMap_eLorentzNorm_sub_le`,
  {forward}`TauCeti.MemLorentz.exists_continuousMap_eLorentzNorm_sub_lt`: approximation of functions
  of $`L^r` and of $`L^{p, 1}` by continuous functions in the gauge $`\|\cdot\|_{p, 1}`.
* {forward}`ContinuousMap.toLorentz`: the continuous $`\Bbbk`-linear class map
  $`C(K, E) \to L^{p, 1}(\mu; E)`, and
  {forward}`ContinuousMap.toLorentz_denseRange`: its range is dense.
* {forward}`ContinuousLinearMap.exists_comp_toLorentz_eq`: factorization of a dominated operator
  through $`L^{p, 1}(\mu; E)`, unique by {forward}`ContinuousLinearMap.comp_toLorentz_injective`.
* {forward}`ContinuousLinearMap.exists_comp_toLp_eq`: its extension to $`L^r(\mu; E)` for
  $`p < r < \infty`.

## References

* G. Pisier, *Factorization of operators through $`L_{p\infty}` or $`L_{p_1}` and non-commutative
  generalizations*, Math. Ann. *276* (1986), 105–136.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, _Analysis in Banach Spaces II_,
  Springer, 2017, §7.2.b.
-/

public noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal

namespace TauCeti

variable {K E : Type*} [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K]
  [NormalSpace K] [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure K}
  [IsProbabilityMeasure μ] [μ.WeaklyRegular] {g : K → E}

/-- On a normal space with a weakly regular probability measure, a function of $`L^r` is
approximated by continuous functions in the Lorentz gauge $`\|\cdot\|_{q, 1}`, for $`0 < q < r` and
$`1 < r < \infty`. -/
theorem _root_.MeasureTheory.MemLp.exists_continuousMap_eLorentzNorm_sub_le {q r : ℝ}
    (hq : 0 < q) (hqr : q < r) (hr : 1 < r) (hg : MemLp g (ENNReal.ofReal r) μ) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ h : C(K, E), eLorentzNorm (g - ⇑h) (ENNReal.ofReal q) 1 μ ≤ ENNReal.ofReal ε := by
  have hL := lorentzEmbeddingConstant_pos hq hqr hr
  set δ := ε / (q * lorentzEmbeddingConstant q r)
  obtain ⟨h, hh, -⟩ := hg.exists_boundedContinuous_eLpNorm_sub_le ENNReal.ofReal_ne_top
    (ENNReal.ofReal_pos.2 (by positivity : 0 < δ)).ne'
  refine ⟨h.toContinuousMap, ?_⟩
  have hemb := eLorentzNorm_div_le_lorentzEmbeddingConstant_mul_eLpNorm (f := g - ⇑h) (μ := μ)
    hq hqr hr
  rw [ENNReal.div_le_iff (by positivity) ENNReal.ofReal_ne_top] at hemb
  refine hemb.trans ((mul_le_mul_left (mul_le_mul_right hh _) _).trans_eq ?_)
  rw [← ENNReal.ofReal_mul hL.le, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  simp only [δ]
  field_simp

/-- On a normal space with a weakly regular probability measure, a function of
$`L^{q, 1}` is approximated by continuous functions in the Lorentz gauge $`\|\cdot\|_{q, 1}`, for
$`1 \le q < \infty`. -/
theorem MemLorentz.exists_continuousMap_eLorentzNorm_sub_lt {q : ℝ} (hq : 1 ≤ q)
    (hg : MemLorentz g (ENNReal.ofReal q) 1 μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ h : C(K, E), eLorentzNorm (g - ⇑h) (ENNReal.ofReal q) 1 μ < ENNReal.ofReal ε := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  -- Cut `g` at a height `n` where the part above `n` is small in `‖·‖_{q, 1}`.
  obtain ⟨n, hn⟩ : ∃ n : ℕ, eLorentzNorm ({x | (n : ℝ≥0∞) < ‖g x‖ₑ}.indicator g)
      (ENNReal.ofReal q) 1 μ < ENNReal.ofReal (ε / 2) := by
    have h := MemLorentz.tendsto_eLorentzNorm_indicator_lt hq0 one_pos
      (by rwa [ENNReal.ofReal_one])
    rw [ENNReal.ofReal_one] at h
    exact ((tendsto_order.1 h).2 _ (by positivity)).exists
  set s := {x | (n : ℝ≥0∞) < ‖g x‖ₑ}
  have hs : NullMeasurableSet s μ :=
    nullMeasurableSet_lt aemeasurable_const hg.aestronglyMeasurable.eNorm
  -- The part of `g` below `n` is bounded, so it lies in `L^{q + 1}`.
  have hg₀ : MemLp (sᶜ.indicator g) (ENNReal.ofReal (q + 1)) μ := by
    refine MemLp.of_bound (hg.aestronglyMeasurable.indicator₀ hs.compl) n
      (ae_of_all _ fun x ↦ ?_)
    by_cases hx : x ∈ s
    · simp [indicator_of_notMem (notMem_compl_iff.2 hx)]
    · rw [indicator_of_mem hx]
      simpa using ENNReal.toReal_mono (ENNReal.natCast_ne_top n) (not_lt.1 hx)
  obtain ⟨h, hh⟩ := hg₀.exists_continuousMap_eLorentzNorm_sub_le hq0 (lt_add_one q) (by linarith)
    (half_pos hε)
  refine ⟨h, ?_⟩
  have hsplit : g - ⇑h = s.indicator g + (sᶜ.indicator g - ⇑h) := by
    rw [← add_sub_assoc, indicator_self_add_compl]
  calc _ ≤ eLorentzNorm (s.indicator g) (ENNReal.ofReal q) 1 μ +
        eLorentzNorm (sᶜ.indicator g - ⇑h) (ENNReal.ofReal q) 1 μ := by
        rw [hsplit]
        exact eLorentzNorm_one_add_le (by simpa using hq) _ _
    _ < ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) :=
        ENNReal.add_lt_add_of_lt_of_le (hh.trans_lt ENNReal.ofReal_lt_top).ne hn hh
    _ = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

end TauCeti

namespace ContinuousMap

open TauCeti

variable {K E : Type*} [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K]
  [OpensMeasurableSpace K] [NormedAddCommGroup E] [SecondCountableTopologyEither K E]
  {p : ℝ≥0∞} {μ : Measure K} [IsProbabilityMeasure μ]

/-- On a compact probability space, a continuous function has Lorentz gauge
$`\|f\|_{p, 1} \le p \|f\|_{\infty}` for every finite exponent {lean}`p`. -/
theorem eLorentzNorm_one_le (f : C(K, E)) (hp : p ≠ ∞) :
    eLorentzNorm f p 1 μ ≤ p * ‖f‖ₑ := by
  have hf : AEStronglyMeasurable f μ := f.continuous.aestronglyMeasurable
  rcases eq_or_ne p 0 with rfl | hp0
  · simp [eLorentzNorm_exponent_zero_left hf]
  have hpos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have h := eLorentzNorm_div_le_eLpNorm_top (f := ⇑f) (μ := μ) hpos
  rw [ENNReal.ofReal_toReal hp, ENNReal.div_le_iff hp0 hp] at h
  refine h.trans ?_
  rw [mul_comm, eLpNorm_exponent_top hf]
  gcongr
  exact eLpNormEssSup_le_of_ae_eNorm_bound
    (ae_of_all _ fun x ↦ eNorm_le_iff_norm_le.2 (f.norm_coe_le_norm x))

theorem memLorentz_one (f : C(K, E)) (hp : p ≠ ∞) : MemLorentz f p 1 μ :=
  memLorentz_iff.2 <|
    (f.eLorentzNorm_one_le hp).trans_lt (ENNReal.mul_lt_top hp.lt_top eNorm_lt_top)

private theorem norm_toLorentz_le_aux (hp : p ≠ ∞) (f : C(K, E)) :
    ‖(f.memLorentz_one (μ := μ) hp).toLorentz f‖ ≤ p.toReal * ‖f‖ := by
  rw [Lorentz.norm_toLorentz]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hp, ofReal_norm]
  exact f.eLorentzNorm_one_le hp

section toLorentz

variable (p μ) (𝕜 : Type*) [NormedField 𝕜] [NormedSpace 𝕜 E] [Fact (1 ≤ p)]

/-- The class of a continuous function on a compact probability space in $`L^{p, 1}(\mu; E)`, for
$`1 \le p < \infty`, as a bounded linear map of norm at most {lean}`p`. -/
def toLorentz (hp : p ≠ ∞) : C(K, E) →L[𝕜] Lorentz E p 1 μ :=
  LinearMap.mkContinuous
    { toFun f := (f.memLorentz_one hp).toLorentz f
      map_add' f g := (f.memLorentz_one hp).toLorentz_add (g.memLorentz_one hp)
      map_smul' c f := (f.memLorentz_one hp).toLorentz_const_smul c }
    p.toReal (norm_toLorentz_le_aux hp)

variable {p μ 𝕜}

theorem coeFn_toLorentz (hp : p ≠ ∞) (f : C(K, E)) : toLorentz p μ 𝕜 hp f =ᵐ[μ] f :=
  (f.memLorentz_one hp).coeFn_toLorentz

@[simp]
theorem norm_toLorentz (hp : p ≠ ∞) (f : C(K, E)) :
    ‖toLorentz p μ 𝕜 hp f‖ = (eLorentzNorm f p 1 μ).toReal :=
  Lorentz.norm_toLorentz _

/-- The class map from continuous functions to $`L^{p, 1}` has norm at most {lean}`p`. -/
theorem norm_toLorentz_le (hp : p ≠ ∞) (f : C(K, E)) :
    ‖toLorentz p μ 𝕜 hp f‖ ≤ p.toReal * ‖f‖ :=
  norm_toLorentz_le_aux hp f

/-- *Density of continuous functions in $`L^{p, 1}`.* On a compact normal space with a weakly
regular probability measure, the classes of continuous functions are dense in $`L^{p, 1}(\mu; E)`
for $`1 \le p < \infty`. -/
theorem toLorentz_denseRange [NormalSpace K] [BorelSpace K] [μ.WeaklyRegular] [NormedSpace ℝ E]
    (hp : p ≠ ∞) : DenseRange (toLorentz p μ 𝕜 hp : C(K, E) →L[𝕜] Lorentz E p 1 μ) := by
  have hq1 : 1 ≤ p.toReal := p.dichotomy.resolve_left hp
  rw [Metric.denseRange_iff]
  intro F ε hε
  have hF : MemLorentz F (ENNReal.ofReal p.toReal) 1 μ := by
    rw [ENNReal.ofReal_toReal hp]
    exact Lorentz.memLorentz F
  obtain ⟨h, hh⟩ := MemLorentz.exists_continuousMap_eLorentzNorm_sub_lt hq1 hF hε
  rw [ENNReal.ofReal_toReal hp] at hh
  refine ⟨h, ?_⟩
  rw [dist_eq_norm, Lorentz.norm_sub_eq, eLorentzNorm_congr_ae
    ((Filter.EventuallyEq.refl _ _).sub (coeFn_toLorentz hp h))]
  exact ENNReal.toReal_lt_of_lt_ofReal hh

/-- For $`1 \le p < r < \infty`, the class map $`C(K, E) \to L^{p, 1}(\mu; E)` factors through
$`L^r(\mu; E)`. -/
theorem toLorentz_comp_toLp [BorelSpace K] {r : ℝ≥0∞} [Fact (1 ≤ r)] (hpr : p < r)
    (hr : r ≠ ∞) :
    (Lp.toLorentz 𝕜 hpr hr).comp (toLp (E := E) r μ 𝕜) = toLorentz p μ 𝕜 hpr.ne_top := by
  refine ContinuousLinearMap.ext fun f ↦ Lorentz.ext ?_
  filter_upwards [Lp.coeFn_toLorentz (𝕜 := 𝕜) hpr hr (toLp r μ 𝕜 f),
    coeFn_toLp (E := E) (𝕜 := 𝕜) (p := r) μ f, coeFn_toLorentz (𝕜 := 𝕜) (μ := μ) hpr.ne_top f]
    with x h₁ h₂ h₃
  rw [ContinuousLinearMap.comp_apply, h₁, h₂, h₃]

end toLorentz

end ContinuousMap

namespace ContinuousLinearMap

open TauCeti ContinuousMap

variable {K E X 𝕜 : Type*} [TopologicalSpace K] [CompactSpace K] [NormalSpace K]
  [MeasurableSpace K] [BorelSpace K] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [SecondCountableTopologyEither K E] {p : ℝ≥0∞} [Fact (1 ≤ p)] {μ : Measure K}
  [IsProbabilityMeasure μ] [μ.WeaklyRegular] [NormedField 𝕜] [NormedSpace 𝕜 E]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- A bounded operator on $`L^{p, 1}(\mu; E)` is determined by its values on continuous functions.
-/
theorem comp_toLorentz_injective (hp : p ≠ ∞) :
    Function.Injective fun S : Lorentz E p 1 μ →L[𝕜] X ↦ S.comp (toLorentz p μ 𝕜 hp) :=
  fun S S' h ↦ DFunLike.coe_injective <| (toLorentz_denseRange (𝕜 := 𝕜) hp).equalizer
    S.continuous S'.continuous <| funext fun f ↦ congr($h f)

/-- *Factorization through $`L^{p, 1}`.* Let {lean}`K` be a compact normal space with a weakly
regular probability measure {lean}`μ`, $`1 \le p < \infty`, and {lean}`T` an operator on $`C(K, E)`
with values in a Banach space that is dominated by the normalized Lorentz gauge:
$`\|T f\| \le C \|f\|_{p, 1} / p`. Then $`T = S \circ J` for the class map
$`J : C(K, E) \to L^{p, 1}(\mu; E)` and an operator $`S` with $`\|S v\| \le C \|v\|_{p, 1} / p`. The
factor $`S` is unique by {name}`ContinuousLinearMap.comp_toLorentz_injective`. -/
theorem exists_comp_toLorentz_eq [CompleteSpace X] (hp : p ≠ ∞) (T : C(K, E) →L[𝕜] X) {C : ℝ}
    (hT : ∀ f : C(K, E), ‖T f‖ ≤ C * ((eLorentzNorm f p 1 μ).toReal / p.toReal)) :
    ∃ S : Lorentz E p 1 μ →L[𝕜] X, S.comp (toLorentz p μ 𝕜 hp) = T ∧
      ∀ v, ‖S v‖ ≤ C * (‖v‖ / p.toReal) := by
  have hJ : ∀ f, ‖(T : C(K, E) →ₗ[𝕜] X) f‖ ≤
      C / p.toReal * ‖(toLorentz (E := E) p μ 𝕜 hp : C(K, E) →ₗ[𝕜] Lorentz E p 1 μ) f‖ := fun f ↦ by
    rw [coe_coe, coe_coe, norm_toLorentz]
    exact (hT f).trans_eq (by ring)
  refine ⟨(T : C(K, E) →ₗ[𝕜] X).extendOfNorm
    (toLorentz (E := E) p μ 𝕜 hp : C(K, E) →ₗ[𝕜] Lorentz E p 1 μ), ?_, ?_⟩
  · ext f
    exact LinearMap.extendOfNorm_eq (toLorentz_denseRange (𝕜 := 𝕜) hp) ⟨_, hJ⟩ f
  · intro v
    exact (LinearMap.norm_extendOfNorm_apply_le (toLorentz_denseRange (𝕜 := 𝕜) hp) _ hJ v).trans_eq
      (by ring)

/-- *Extension to $`L^r`.* Under the hypotheses of
{name}`ContinuousLinearMap.exists_comp_toLorentz_eq` with $`C \ge 0`, for every {lean}`r` with
$`p < r < \infty` the operator {lean}`T` extends to $`L^r(\mu; E)` with norm at most
$`C \cdot \operatorname{lorentzEmbeddingConstant}(p, r)`. -/
theorem exists_comp_toLp_eq [CompleteSpace X] {r : ℝ≥0∞} [Fact (1 ≤ r)] (hpr : p < r) (hr : r ≠ ∞)
    (T : C(K, E) →L[𝕜] X) {C : ℝ} (hC : 0 ≤ C)
    (hT : ∀ f : C(K, E), ‖T f‖ ≤ C * ((eLorentzNorm f p 1 μ).toReal / p.toReal)) :
    ∃ R : Lp E r μ →L[𝕜] X, R.comp (toLp r μ 𝕜) = T ∧
      ∀ f, ‖R f‖ ≤ C * lorentzEmbeddingConstant p.toReal r.toReal * ‖f‖ := by
  obtain ⟨S, hST, hS⟩ := exists_comp_toLorentz_eq hpr.ne_top T hT
  have hq : 0 < p.toReal :=
    (ENNReal.toReal_pos_iff_ne_top p).2 hpr.ne_top
  refine ⟨S.comp (Lp.toLorentz 𝕜 hpr hr), by rw [comp_assoc, toLorentz_comp_toLp, hST],
    fun f ↦ ?_⟩
  calc ‖S (Lp.toLorentz 𝕜 hpr hr f)‖ ≤ C * (‖Lp.toLorentz 𝕜 hpr hr f‖ / p.toReal) := hS _
    _ ≤ C * (p.toReal * lorentzEmbeddingConstant p.toReal r.toReal * ‖f‖ / p.toReal) := by
        gcongr
        exact Lp.norm_toLorentz_le hpr hr f
    _ = C * lorentzEmbeddingConstant p.toReal r.toReal * ‖f‖ := by
        field_simp

end ContinuousLinearMap
