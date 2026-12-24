/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.W1p.Zero
public import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
public import TauCeti.Analysis.FunctionalSpaces.SobolevInequality
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.Data.ENNReal.Inv
import TauCeti.MeasureTheory.Function.Lp.IntermediateExponent
import scripts.DocRoles

set_option doc.verso true

/-!
# The Sobolev embedding $`W^{1,p}_0(\Omega) \hookrightarrow L^{p^\star}(\Omega)`

This file proves the *critical Sobolev embedding in the $`p < n` regime* on $`W^{1,p}_0(\Omega)`:
for a domain $`\Omega \subseteq E` in a finite-dimensional real inner product space of dimension
$`n`, an exponent $`1 \le p` and the Sobolev conjugate $`p^\star` determined by
$`1/p^\star + 1/n = 1/p` (so $`p < n`),

$`\|u\|_{p^\star} \le C \|\nabla u\|_p` for every $`u \in W^{1,p}_0(\Omega)`,

and it bundles the resulting map $`u \mapsto u` as a continuous linear map from $`W^{1,p}_0(\Omega)`
to $`L^{p^\star}(\Omega)` over $`\mathbb{R}`. The Morrey regime $`p > n` and the borderline $`p = n`
are not proved here.

## Consuming Gagliardo--Nirenberg--Sobolev

The inequality for a _test function_ is Mathlib's
{name}`MeasureTheory.eLpNorm_le_eLpNorm_fderiv_of_eq`, with the explicit constant
{name}`MeasureTheory.SNormLESNormFDerivOfEqConst`; nothing is reproved here. What this file adds is
the passage from test functions to their closure $`W^{1,p}_0(\Omega)`, which is not formal: the two
sides of the estimate live at _different_ exponents, so, unlike the Poincaré inequality of
{module -checked}`TauCeti.Analysis.Sobolev.Poincare.W1p0`, the left-hand side is not a continuous
function of the jet.

The fix is that it is still _lower semicontinuous_ along $`L^p` convergence, which is what
{forward}`TauCeti.W1p.isClosed_setOf_eLpNorm_value_le` records: convergence in $`W^{1,p}(\Omega)`
gives convergence in measure of the values, hence an almost-everywhere convergent subsequence, and
Fatou's lemma in the form {name}`MeasureTheory.Lp.eLpNorm_lim_le_liminf_eLpNorm` passes the bound to
the limit. With the set closed, {name}`TauCeti.w1p0Submodule_subset_of_isClosed` finishes.

The estimate is stated for an arbitrary target exponent $`q` and constant $`C` in
{forward}`TauCeti.W1p.eLpNorm_value_le_of_forall_testFunction`, so that any
Gagliardo--Nirenberg--Sobolev variant proved for test functions transfers to $`W^{1,p}_0(\Omega)` by
supplying it as a hypothesis. Interpolation inequalities $`\|u\|_q \le C \|u\|_p^a \|\nabla u\|_p^b`
transfer in the same way
({forward}`TauCeti.W1p.eLpNorm_value_le_mul_rpow_mul_rpow_of_forall_testFunction`).

## The boundary condition is load-bearing

No embedding of this shape holds on all of $`W^{1,p}(\Omega)` with $`\|\nabla u\|_p` alone on the
right: a nonzero constant function on a bounded $`\Omega` has vanishing gradient. Membership in
$`W^{1,p}_0(\Omega)` is exactly what rules this out, and it is carried as an explicit hypothesis
throughout.

## Main declarations

* {forward}`TauCeti.one_sub_two_div_toReal_nonneg` and
  {forward}`TauCeti.W1p.integral_value_sq_le_of_eLpNorm_le`: exponent and support estimates used
  with a Sobolev inequality.
* {forward}`TauCeti.toReal_inv_add_inv_eq_inv`: the exponent relation $`1/p^\star + 1/n = 1/p` of
  $`W^{1,p}` read in $`\mathbb{R}`, with converse
  {forward}`TauCeti.inv_add_inv_eq_inv_of_toReal_inv_add_inv_eq_inv`. The relation forces $`n \ne 0`
  ({forward}`TauCeti.ne_zero_of_inv_add_inv_eq_inv`) and $`p \ne \infty`
  ({forward}`TauCeti.ne_top_of_inv_add_inv_eq_inv`). For finite $`p^\star` it gives $`p < n`
  ({forward}`TauCeti.lt_of_inv_add_inv_eq_inv`), hence $`n \ge 2` when $`p \ge 1`
  ({forward}`TauCeti.two_le_of_inv_add_inv_eq_inv`) and $`n > 2` when $`p = 2`
  ({forward}`TauCeti.two_lt_of_inv_add_inv_eq_inv_two`). Multiplying by $`n` gives
  $`n/p^\star + 1 = n/p` ({forward}`TauCeti.natCast_div_toReal_add_one_of_inv_add_inv_eq_inv`), so
  that the conditions $`(s - 1) p > -n` and $`s p^\star > -n` agree when $`p^\star` is finite
  ({forward}`TauCeti.neg_natCast_lt_sub_one_mul_iff_of_inv_add_inv_eq_inv`); a space of dimension
  $`n` admitting the relation is nontrivial ({forward}`TauCeti.nontrivial_of_inv_add_inv_eq_inv`).
  With $`\gamma = p^\star (1 - 1/n)` and $`p'` the conjugate exponent of $`p`,
  $`(\gamma - 1) p' = p^\star` and $`1 - 1/n = 1/p^\star + 1/p'`
  ({forward}`TauCeti.exists_holderConjugate_sub_one_mul_eq`). Conversely, every $`p < n` has a
  finite Sobolev conjugate ({forward}`TauCeti.exists_inv_add_inv_eq_inv_of_lt`).

* {forward}`TauCeti.W1p.eLpNorm_value_le_mul_rpow_mul_rpow_of_forall_testFunction`: the transfer
  principle, from an interpolation inequality on test functions to the same inequality on
  $`W^{1,p}_0(\Omega)`, and {forward}`TauCeti.W1p.eLpNorm_value_le_of_forall_testFunction`, its case
  of an estimate by the gradient alone.
* {forward}`TauCeti.W1p0.toLpL`: the inclusion of $`W^{1,p}_0(\Omega)` into $`L^r(\Omega)` as a
  continuous $`\mathbb{R}`-linear map defined by an estimate $`\|u\|_r \le C \|u\|_{W^{1,p}}`,
  identified with the function itself by {forward}`TauCeti.W1p0.coeFn_toLpL` and bounded by $`C` in
  {forward}`TauCeti.W1p0.norm_toLpL_le`.
* {forward}`TauCeti.W1p.eLpNorm_value_le_mul_enorm_gradient`: the Gagliardo--Nirenberg--Sobolev
  inequality on $`W^{1,p}_0(\Omega)` at the critical exponent $`p^\star`.
* {forward}`TauCeti.norm_testFunctionLp_le_mul_norm_gradientTestFunctionLp`: the same inequality
  between the $`L^{p^\star}` class of a test function and the $`L^p` class of its gradient.
* {forward}`TauCeti.W1p.eLpNorm_value_le_mul_enorm_gradient_of_isBounded`: the inequality on
  $`W^{1,p}_0(\Omega)` for every $`q \le p^\star` when $`\Omega` is bounded.
* {forward}`TauCeti.W1p.memLp_value_of_mem_w1p0Submodule`: a $`W^{1,p}_0(\Omega)` function is
  $`L^{p^\star}`.
* {forward}`TauCeti.W1p0.sobolevEmbeddingL`: the embedding from $`W^{1,p}_0(\Omega)` to
  $`L^{p^\star}(\Omega)` over $`\mathbb{R}`, together with
  {forward}`TauCeti.W1p0.coeFn_sobolevEmbeddingL` identifying it with the function itself and
  {forward}`TauCeti.W1p0.norm_sobolevEmbeddingL_le` bounding it by the gradient alone.
* {forward}`TauCeti.W1p.eLpNorm_value_le_sobolevConst_mul_enorm_gradient`: for the Lebesgue measure,
  the inequality $`\|u\|_{p^\star} \le C(n, p) \|\nabla u\|_p` on $`W^{1,p}_0(\Omega)` with the
  constant $`C(n, p)`, the value of {name}`TauCeti.sobolevConst` at $`n` and $`p`, depending on $`n`
  and $`p` alone.
* {forward}`TauCeti.W1p.eLpNorm_value_le_max_mul_enorm`: for $`p \le q \le p^\star`, the bound
  $`\|u\|_{L^q(\Omega)} \le \max(1, C(n, p)) \|u\|_{W^{1,p}(\Omega)}` on $`W^{1,p}_0(\Omega)`, with
  {forward}`TauCeti.W1p.memLp_value_of_mem_w1p0Submodule_of_mem_Icc` the inclusion into
  $`L^q(\Omega)` and {forward}`TauCeti.W1p0.lpEmbeddingL` the embedding of $`W^{1,p}_0(\Omega)` into
  $`L^q(\Omega)` as a continuous $`\mathbb{R}`-linear map, identified with the function itself by
  {forward}`TauCeti.W1p0.coeFn_lpEmbeddingL` and bounded by the same constant in
  {forward}`TauCeti.W1p0.norm_lpEmbeddingL_le`.

## References

L. C. Evans, _Partial Differential Equations_, Section 5.6.1; H. Brezis, *Functional Analysis,
Sobolev Spaces and Partial Differential Equations*, Corollary 9.9.
-/

public section

noncomputable section

namespace TauCeti

open Filter MeasureTheory Module Set TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace NNReal Topology

section AnyDimension

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure] {Omega : Opens E} {p : ENNReal}
  [Fact (1 ≤ p)]

/-! ### Sobolev estimates on a set of finite measure -/

/-- For $`q \ge 2`, the Hölder exponent $`1 - 2/q` is nonnegative (it is $`1` at $`q = \infty`). -/
theorem one_sub_two_div_toReal_nonneg {q : ℝ≥0∞} (hq : 2 ≤ q) :
    0 ≤ 1 - 2 / q.toReal := by
  rcases eq_or_ne q (∞ : ℝ≥0∞) with rfl | hqt
  · simp
  · have h2q : (2 : ℝ) ≤ q.toReal := by
      simpa using ENNReal.toReal_mono hqt hq
    rw [sub_nonneg, div_le_one (by linarith)]
    exact h2q

/-- A Sobolev estimate $`\|v\|_q \le S \|\nabla v\|_2`, combined with Hölder's inequality on a set
{lean}`A` off which {lean}`v` vanishes, bounds $`\int_{\Omega} v^2` by
$`S^2 \|\nabla v\|_2^2 \, \mu(\Omega \cap A)^{1 - 2/q}`. -/
theorem W1p.integral_value_sq_le_of_eLpNorm_le {q : ℝ≥0∞} (hq : 2 ≤ q) {S : ℝ≥0}
    {v : W1p mu Omega 2}
    (hS : eLpNorm (W1p.value v) q (mu.restrict Omega) ≤ S * ‖W1p.gradient v‖ₑ)
    {A : Set E}
    (hAfin : mu ((Omega : Set E) ∩ A) ≠ (∞ : ℝ≥0∞))
    (hvA : ∀ᵐ x ∂mu.restrict Omega, x ∉ A → W1p.value v x = 0) :
    ∫ x in Omega, W1p.value v x ^ 2 ∂mu ≤
      S ^ 2 * ‖W1p.gradient v‖ ^ 2 *
        mu.real ((Omega : Set E) ∩ A) ^ (1 - 2 / q.toReal) := by
  suffices key : ∀ B : Set E, MeasurableSet B → mu ((Omega : Set E) ∩ B) ≠ (∞ : ℝ≥0∞) →
      (∀ᵐ x ∂mu.restrict Omega, x ∉ B → W1p.value v x = 0) →
      ∫ x in Omega, W1p.value v x ^ 2 ∂mu ≤
        S ^ 2 * ‖W1p.gradient v‖ ^ 2 *
          mu.real ((Omega : Set E) ∩ B) ^ (1 - 2 / q.toReal) by
    -- Replace `A` by a measurable hull of `Ω ∩ A`, which has the same intersection measure.
    obtain ⟨A', hA', hAA', hmeas⟩ : ∃ A' : Set E, MeasurableSet A' ∧
        (Omega : Set E) ∩ A ⊆ A' ∧ mu A' = mu ((Omega : Set E) ∩ A) :=
      ⟨toMeasurable mu ((Omega : Set E) ∩ A), measurableSet_toMeasurable _ _,
        subset_toMeasurable _ _, measure_toMeasurable _⟩
    have hinter : mu ((Omega : Set E) ∩ A') = mu ((Omega : Set E) ∩ A) :=
      le_antisymm ((measure_mono inter_subset_right).trans hmeas.le)
        (measure_mono (subset_inter inter_subset_left hAA'))
    have hvA' : ∀ᵐ x ∂mu.restrict Omega, x ∉ A' → W1p.value v x = 0 := by
      filter_upwards [hvA, ae_restrict_mem Omega.isOpen.measurableSet] with x hx hxΩ hxA'
      exact hx fun hxA => hxA' (hAA' ⟨hxΩ, hxA⟩)
    rw [show mu.real ((Omega : Set E) ∩ A) = mu.real ((Omega : Set E) ∩ A') by
      rw [measureReal_def, measureReal_def, hinter]]
    exact key A' hA' (hinter ▸ hAfin) hvA'
  intro A hA hAfin hvA
  set β : ℝ := 1 / (2 : ℝ≥0∞).toReal - 1 / q.toReal
  have hβ : 0 ≤ β := by
    have := one_sub_two_div_toReal_nonneg hq
    rw [div_eq_mul_inv] at this
    simp only [β, ENNReal.toReal_ofNat, one_div]
    linarith
  have hind : (W1p.value v : E → ℝ) =ᵐ[mu.restrict Omega]
      A.indicator (W1p.value v) := by
    filter_upwards [hvA] with x hx
    by_cases hxA : x ∈ A
    · simp [hxA]
    · simp [hxA, hx hxA]
  -- Hölder's inequality on `A`, then the Sobolev estimate.
  have hle : eLpNorm (W1p.value v) 2 (mu.restrict Omega) ≤
      S * ‖W1p.gradient v‖ₑ * mu ((Omega : Set E) ∩ A) ^ β := by
    calc eLpNorm (W1p.value v) 2 (mu.restrict Omega)
        = eLpNorm (W1p.value v) 2 ((mu.restrict Omega).restrict A) := by
          rw [eLpNorm_congr_ae hind, eLpNorm_indicator_eq_eLpNorm_restrict hA.nullMeasurableSet]
      _ ≤ eLpNorm (W1p.value v) q ((mu.restrict Omega).restrict A) *
            ((mu.restrict Omega).restrict A) univ ^ β :=
          eLpNorm_le_eLpNorm_mul_rpow_measure_univ hq (Lp.aestronglyMeasurable _).restrict
      _ ≤ S * ‖W1p.gradient v‖ₑ * mu ((Omega : Set E) ∩ A) ^ β := by
          rw [Measure.restrict_apply MeasurableSet.univ, univ_inter,
            Measure.restrict_apply hA, inter_comm]
          gcongr
          exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans hS
  have hfin : (S : ℝ≥0∞) * ‖W1p.gradient v‖ₑ *
      mu ((Omega : Set E) ∩ A) ^ β ≠ (∞ : ℝ≥0∞) :=
    ENNReal.mul_ne_top (by finiteness) (ENNReal.rpow_ne_top_of_nonneg hβ hAfin)
  have hreal := ENNReal.toReal_mono hfin hle
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ← ENNReal.toReal_rpow, toReal_eNorm,
    ENNReal.coe_toReal, ← measureReal_def] at hreal
  rw [W1p.integral_value_sq_eq_norm_value_sq, Lp.norm_def]
  calc (eLpNorm (W1p.value v) 2 (mu.restrict Omega)).toReal ^ 2
      ≤ ((S : ℝ) * ‖W1p.gradient v‖ *
          mu.real ((Omega : Set E) ∩ A) ^ β) ^ 2 :=
        pow_le_pow_left₀ ENNReal.toReal_nonneg hreal 2
    _ = S ^ 2 * ‖W1p.gradient v‖ ^ 2 *
          mu.real ((Omega : Set E) ∩ A) ^ (1 - 2 / q.toReal) := by
        rw [mul_pow, mul_pow, ← Real.rpow_mul_natCast measureReal_nonneg]
        congr 2
        simp only [β, ENNReal.toReal_ofNat]
        push_cast
        ring

/-! ### Transferring an estimate from test functions to $`W^{1,p}_0(\Omega)` -/

/-- The jets whose value has $`L^q` norm at most a continuous function {lean}`Φ` of the jet, for
instance a product of powers of $`\|u\|_p` and $`\|\nabla u\|_p`, form a *closed* set, for any
exponent {lean}`q`.

Unlike the equal-exponent case, $`u \mapsto \|u\|_q` is not continuous on $`W^{1,p}(\Omega)` when
$`q \ne p`, so this is not a matter of composing continuous maps. It is instead the lower
semicontinuity of $`\|\cdot\|_q`: convergence in $`W^{1,p}(\Omega)` forces convergence in measure of
the values, an almost-everywhere convergent subsequence, and then Fatou's lemma. -/
theorem W1p.isClosed_setOf_eLpNorm_value_le (q : ENNReal) {Φ : W1p mu Omega p → ℝ≥0∞}
    (hΦ : Continuous Φ) :
    IsClosed {u : W1p mu Omega p |
      eLpNorm (W1p.value u : E → ℝ) q (mu.restrict Omega) ≤ Φ u} := by
  refine IsSeqClosed.isClosed fun v u hv hvu => ?_
  have hvalue : Tendsto (fun k => W1p.value (v k)) atTop (𝓝 (W1p.value u)) := by
    simpa only [Function.comp_def] using
      ((map_continuous (W1p.value (mu := mu) (Omega := Omega) (p := p))).tendsto u).comp hvu
  obtain ⟨ns, hns, hae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp hvalue).exists_seq_tendsto_ae
  calc eLpNorm (W1p.value u : E → ℝ) q (mu.restrict Omega)
      ≤ atTop.liminf fun i => eLpNorm (W1p.value (v (ns i)) : E → ℝ) q (mu.restrict Omega) :=
        Lp.eLpNorm_lim_le_liminf_eLpNorm (fun _ => Lp.aestronglyMeasurable _) _
          (Lp.aestronglyMeasurable _) hae
    _ ≤ atTop.liminf fun i => Φ (v (ns i)) :=
        liminf_le_liminf (.of_forall fun i => hv (ns i))
    _ = Φ u := (((hΦ.tendsto u).comp hvu).comp hns.tendsto_atTop).liminf_eq

end AnyDimension

section TestFunctionTransfer

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E} {p : ENNReal} [Fact (1 ≤ p)]

/-- *Transfer of an interpolation inequality to $`W^{1,p}_0(\Omega)`.* If every test function on
$`\Omega` satisfies $`\|\varphi\|_q \le C \|\varphi\|_p^a \|D\varphi\|_p^b`, where $`a, b \ge 0`,
then so does every $`u \in W^{1,p}_0(\Omega)`.

Only the closedness of the estimate is used, so the hypothesis may be any
Gagliardo--Nirenberg--Sobolev variant available for test functions; the target exponent {lean}`q` is
unrelated to {lean}`p`. The norms in the hypothesis are taken with respect to the ambient measure,
which is harmless for a test function because it vanishes outside $`\Omega`. -/
theorem W1p.eLpNorm_value_le_mul_rpow_mul_rpow_of_forall_testFunction {q : ENNReal} {C : ℝ≥0}
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ phi : 𝓓(Omega, ℝ), eLpNorm (phi : E → ℝ) q mu ≤
      C * eLpNorm (phi : E → ℝ) p mu ^ a * eLpNorm (fderiv ℝ (phi : E → ℝ)) p mu ^ b)
    {u : W1p mu Omega p} (hu : u ∈ w1p0Submodule mu Omega p) :
    eLpNorm (W1p.value u : E → ℝ) q (mu.restrict Omega) ≤
      C * ‖W1p.value u‖ₑ ^ a * ‖W1p.gradient u‖ₑ ^ b := by
  have hΦ : Continuous fun u : W1p mu Omega p =>
      (C : ℝ≥0∞) * ‖W1p.value u‖ₑ ^ a * ‖W1p.gradient u‖ₑ ^ b := by
    have hv : Continuous fun u : W1p mu Omega p => ‖W1p.value u‖ₑ ^ a := by
      simpa only [Function.comp_def] using ENNReal.continuous_rpow_const.comp
        (W1p.value (mu := mu) (Omega := Omega) (p := p)).continuous.eNorm
    have hg : Continuous fun u : W1p mu Omega p => ‖W1p.gradient u‖ₑ ^ b := by
      simpa only [Function.comp_def] using ENNReal.continuous_rpow_const.comp
        (W1p.gradient (mu := mu) (Omega := Omega) (p := p)).continuous.eNorm
    exact ((ENNReal.continuous_const_mul ENNReal.coe_ne_top).comp hv).ennreal_mul hg
      (fun _ => .inr (ENNReal.rpow_ne_top_of_nonneg hb eNorm_ne_top))
      (fun _ => .inr (ENNReal.mul_ne_top ENNReal.coe_ne_top
        (ENNReal.rpow_ne_top_of_nonneg ha eNorm_ne_top)))
  refine w1p0Submodule_subset_of_isClosed (W1p.isClosed_setOf_eLpNorm_value_le q hΦ)
    (fun phi => ?_) hu
  have hvalue (r : ℝ≥0∞) : eLpNorm (W1p.value (W1p.ofTestFunctionₗ mu Omega p phi) : E → ℝ) r
      (mu.restrict Omega) = eLpNorm (phi : E → ℝ) r mu := by
    rw [W1p.value_ofTestFunctionₗ, eLpNorm_congr_ae (testFunctionLp_apply_ae p phi),
      eLpNorm_restrict_eq_of_support_subset phi.aestronglyMeasurable
        ((subset_tsupport _).trans phi.tsupport_subset)]
  have hgradient : ‖W1p.gradient (W1p.ofTestFunctionₗ mu Omega p phi)‖ₑ =
      eLpNorm (fderiv ℝ (phi : E → ℝ)) p mu := by
    rw [W1p.gradient_ofTestFunctionₗ, enorm_gradientTestFunctionLp_eq_eLpNorm_fderiv]
  simpa only [Set.mem_ofPred_eq, Lp.eNorm_def (W1p.value _), hvalue, hgradient] using h phi

/-- *Transfer of a Sobolev estimate to $`W^{1,p}_0(\Omega)`.* If every test function on $`\Omega`
satisfies $`\|\varphi\|_q \le C \|D\varphi\|_p`, then so does every $`u \in W^{1,p}_0(\Omega)`. This
is the case $`a = 0`, $`b = 1` of
{name}`TauCeti.W1p.eLpNorm_value_le_mul_rpow_mul_rpow_of_forall_testFunction`.
-/
theorem W1p.eLpNorm_value_le_of_forall_testFunction {q : ENNReal} {C : ℝ≥0}
    (h : ∀ phi : 𝓓(Omega, ℝ),
      eLpNorm (phi : E → ℝ) q mu ≤ C * eLpNorm (fderiv ℝ (phi : E → ℝ)) p mu)
    {u : W1p mu Omega p} (hu : u ∈ w1p0Submodule mu Omega p) :
    eLpNorm (W1p.value u : E → ℝ) q (mu.restrict Omega) ≤ C * ‖W1p.gradient u‖ₑ := by
  simpa using W1p.eLpNorm_value_le_mul_rpow_mul_rpow_of_forall_testFunction (q := q) (C := C)
    le_rfl zero_le_one (by simpa using h) hu

end TestFunctionTransfer

/-! ### The Sobolev embedding at the critical exponent -/

variable {p : ENNReal} [Fact (1 ≤ p)] {pstar : ENNReal} in
/-- If $`1 \le p` and $`{p^\star}^{-1} + r = p^{-1}` for some {lean}`r`, then $`1 \le p^\star`;
nothing about the summand {lean}`r` is used beyond its being an element of $`\mathbb{R}\ge0\infty`.
Instantiated at $`r = (\operatorname{finrank}_{\mathbb{R}} E)^{-1}`, it discharges the {name}`Fact`
$`(1 \le p^\star)` instance that $`L^{p^\star}` needs in order to be a normed space, and so it
occurs in the _type_ of {forward}`TauCeti.W1p0.sobolevEmbeddingL`. -/
theorem one_le_of_inv_add_eq_inv {r : ENNReal} (hexp : pstar⁻¹ + r = p⁻¹) : 1 ≤ pstar := by
  have hp1 : (1 : ℝ≥0∞) ≤ p := Fact.out
  rw [← ENNReal.inv_le_one]
  calc pstar⁻¹ ≤ pstar⁻¹ + r := le_self_add
    _ = p⁻¹ := hexp
    _ ≤ 1 := ENNReal.inv_le_one.2 hp1

/-- For $`q < \infty` and any {lean}`s`, there is an exponent $`r < \infty` with $`1/r = 1/q + s`:
the intermediate exponent of a chain of Sobolev embeddings ending in $`L^q`. -/
theorem exists_inv_eq_inv_add_of_ne_top {q : ENNReal} (hq : q ≠ ∞) (s : ENNReal) :
    ∃ r : ENNReal, r ≠ ∞ ∧ r⁻¹ = q⁻¹ + s :=
  ⟨(q⁻¹ + s)⁻¹, ENNReal.inv_ne_top.2 (by simp [hq]), inv_inv _⟩

/-- *The Sobolev conjugate below the dimension.* For $`p < n` there is a finite exponent $`p^\star`
with $`1/p^\star + 1/n = 1/p`, namely $`p^\star = (1/p - 1/n)^{-1}`. -/
theorem exists_inv_add_inv_eq_inv_of_lt {p : ENNReal} {n : ℕ} (hpn : p < n) :
    ∃ pstar : ENNReal, pstar ≠ ∞ ∧ pstar⁻¹ + (n : ℝ≥0∞)⁻¹ = p⁻¹ :=
  ⟨(p⁻¹ - (n : ℝ≥0∞)⁻¹)⁻¹,
    ENNReal.inv_ne_top.2 (tsub_pos_of_lt (ENNReal.inv_lt_inv.2 hpn)).ne',
    by rw [inv_inv, tsub_add_cancel_of_le (ENNReal.inv_le_inv.2 hpn.le)]⟩

variable {p pstar : ENNReal} in
/-- The exponent relation $`1/p^\star + 1/n = 1/p` of the Sobolev embedding of $`W^{1,p}` in
dimension {lean}`n`, read in $`\mathbb{R}`. No finiteness hypothesis on $`p^\star` is needed: at
$`p^\star = \infty` the relation forces $`n = p`, and both sides use {lean}`ENNReal.toReal ∞ = 0`.
-/
theorem toReal_inv_add_inv_eq_inv {n : ℕ} (hp : p ≠ 0) (hexp : pstar⁻¹ + (n : ℝ≥0∞)⁻¹ = p⁻¹) :
    pstar.toReal⁻¹ + (n : ℝ)⁻¹ = p.toReal⁻¹ := by
  have hpinv : p⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 hp
  have := congrArg ENNReal.toReal hexp
  rwa [ENNReal.toReal_add (ne_top_of_le_ne_top hpinv (hexp ▸ le_self_add))
    (ne_top_of_le_ne_top hpinv (hexp ▸ le_add_self)), ENNReal.toReal_inv, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, ENNReal.toReal_inv] at this

variable {p pstar : ENNReal} in
/-- The exponent relation $`1/p^\star + 1/n = 1/p` in $`\mathbb{R}\ge0\infty` from its reading in
$`\mathbb{R}`, the converse of {name}`TauCeti.toReal_inv_add_inv_eq_inv`. Here $`p^\star = \infty`
is allowed, since then both sides use {lean}`ENNReal.toReal ∞ = 0`. -/
theorem inv_add_inv_eq_inv_of_toReal_inv_add_inv_eq_inv {n : ℕ} (hpstar : pstar ≠ 0) (hp : p ≠ 0)
    (hn : n ≠ 0) (h : pstar.toReal⁻¹ + (n : ℝ)⁻¹ = p.toReal⁻¹) :
    pstar⁻¹ + (n : ℝ≥0∞)⁻¹ = p⁻¹ := by
  have hpstar' : pstar⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 hpstar
  have hn' : (n : ℝ≥0∞)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 (Nat.cast_ne_zero.2 hn)
  rwa [← ENNReal.toReal_eq_toReal_iff' (ENNReal.add_ne_top.2 ⟨hpstar', hn'⟩)
    (ENNReal.inv_ne_top.2 hp), ENNReal.toReal_add hpstar' hn', ENNReal.toReal_inv,
    ENNReal.toReal_inv, ENNReal.toReal_inv, ENNReal.toReal_natCast]

variable {p pstar : ENNReal} in
/-- A Sobolev exponent $`p^\star` with $`1/p^\star + 1/n = 1/p` exists only in positive dimension
{lean}`n`. -/
theorem ne_zero_of_inv_add_inv_eq_inv {n : ℕ} (hp : p ≠ 0)
    (hexp : pstar⁻¹ + (n : ℝ≥0∞)⁻¹ = p⁻¹) : n ≠ 0 :=
  Nat.cast_ne_zero.1 <| ENNReal.inv_ne_top.1 <|
    ne_top_of_le_ne_top (ENNReal.inv_ne_top.2 hp) (hexp ▸ le_add_self)

variable {p pstar : ENNReal} in
/-- A finite Sobolev conjugate of a nonzero exponent forces that exponent to be strictly
below the dimension. -/
theorem lt_of_inv_add_inv_eq_inv {n : ℕ} (hp : p ≠ 0) (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (n : ℝ≥0∞)⁻¹ = p⁻¹) : p < n := by
  rw [← ENNReal.inv_lt_inv, ← hexp]
  exact ENNReal.inv_lt_inv_add_inv_of_le le_rfl
    (Nat.cast_ne_zero.2 (ne_zero_of_inv_add_inv_eq_inv hp hexp)) hpstar

/-- A finite Sobolev conjugate of $`2` exists only in dimension greater than two. -/
theorem two_lt_of_inv_add_inv_eq_inv_two {n : ℕ} {pstar : ENNReal} (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (n : ℝ≥0∞)⁻¹ = 2⁻¹) : 2 < n := by
  exact_mod_cast lt_of_inv_add_inv_eq_inv two_ne_zero hpstar hexp

variable {p : ENNReal} [Fact (1 ≤ p)] {pstar : ENNReal} in
/-- A finite Sobolev exponent $`p^\star` with $`1/p^\star + 1/n = 1/p` and $`p \ge 1` exists only in
dimension $`n \ge 2`. -/
theorem two_le_of_inv_add_inv_eq_inv {n : ℕ} (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (n : ℝ≥0∞)⁻¹ = p⁻¹) : 2 ≤ n := by
  have hp1 : (1 : ℝ≥0∞) ≤ p := Fact.out
  have h := hp1.trans_lt (lt_of_inv_add_inv_eq_inv (zero_lt_one.trans_le hp1).ne' hpstar hexp)
  exact_mod_cast h

variable {p pstar : ENNReal} in
/-- A Sobolev exponent $`p^\star` with $`1/p^\star + 1/n = 1/p` exists only for finite {lean}`p`. -/
theorem ne_top_of_inv_add_inv_eq_inv {n : ℕ} (hexp : pstar⁻¹ + (n : ℝ≥0∞)⁻¹ = p⁻¹) : p ≠ ∞ := by
  rintro rfl
  rw [ENNReal.inv_top, add_eq_zero] at hexp
  exact ENNReal.natCast_ne_top n (ENNReal.inv_eq_zero.1 hexp.2)

variable {p pstar : ENNReal} in
/-- Multiplying the exponent relation $`1/p^\star + 1/n = 1/p` by the dimension {lean}`n` gives
$`n/p^\star + 1 = n/p`: the Sobolev-conjugate scaling exponent $`n/p^\star` is one less than $`n/p`.
-/
theorem natCast_div_toReal_add_one_of_inv_add_inv_eq_inv {n : ℕ} (hp : p ≠ 0)
    (hexp : pstar⁻¹ + (n : ℝ≥0∞)⁻¹ = p⁻¹) :
    (n : ℝ) / pstar.toReal + 1 = n / p.toReal := by
  rw [div_eq_mul_inv, div_eq_mul_inv, ← toReal_inv_add_inv_eq_inv hp hexp, mul_add,
    mul_inv_cancel₀ (Nat.cast_ne_zero.2 (ne_zero_of_inv_add_inv_eq_inv hp hexp))]

variable {p pstar : ENNReal} in
/-- Under the exponent relation $`1/p^\star + 1/n = 1/p` with $`p^\star` finite, the conditions
$`(s - 1) p > -n` and $`s p^\star > -n` agree. -/
theorem neg_natCast_lt_sub_one_mul_iff_of_inv_add_inv_eq_inv {n : ℕ} {s : ℝ} (hp : p ≠ 0)
    (hpstar : pstar ≠ ∞) (hexp : pstar⁻¹ + (n : ℝ≥0∞)⁻¹ = p⁻¹) :
    -(n : ℝ) < (s - 1) * p.toReal ↔ -(n : ℝ) < s * pstar.toReal := by
  have hc : 0 < p.toReal := ENNReal.toReal_pos hp (ne_top_of_inv_add_inv_eq_inv hexp)
  have ha : 0 < pstar.toReal := by
    refine ENNReal.toReal_pos (fun h => hp ?_) hpstar
    rw [h, ENNReal.inv_zero, top_add, eq_comm, ENNReal.inv_eq_top] at hexp
    exact hexp
  -- Dividing by `p` and `p⋆`, the conditions read `-n / p < s - 1` and `-n / p⋆ < s`, which
  -- agree since `n / p⋆ + 1 = n / p`.
  rw [← div_lt_iff₀ hc, ← div_lt_iff₀ ha, neg_div, neg_div,
    ← natCast_div_toReal_add_one_of_inv_add_inv_eq_inv hp hexp]
  constructor <;> intro h <;> linarith

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {p pstar : ENNReal} in
/-- A space admitting a Sobolev exponent $`p^\star` with $`1/p^\star + 1/n = 1/p`, $`n` its
dimension, is nontrivial. -/
theorem nontrivial_of_inv_add_inv_eq_inv (hp : p ≠ 0)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹) : Nontrivial E :=
  nontrivial_of_finrank_pos (Nat.pos_of_ne_zero (ne_zero_of_inv_add_inv_eq_inv hp hexp))

/-- *The exponents of the power trick.* If $`1/q + 1/N = 1/P` with $`P > 1` and $`q > 0`, then
$`\gamma = q (1 - 1/N)` and the conjugate exponent $`P'` of {lean}`P` satisfy $`(\gamma - 1) P' = q`
and $`1 - 1/N = 1/q + 1/P'`. Read with $`q = p^\star` and $`N = n`, these are the exponents with
which Hölder's inequality turns the $`L^{n/(n-1)}` estimate for $`|u|^{\gamma}` into the
$`L^{p^\star}` estimate for $`u`. -/
theorem exists_holderConjugate_sub_one_mul_eq {P q N : ℝ} (hP1 : 1 < P) (hq0 : 0 < q)
    (h : q⁻¹ + N⁻¹ = P⁻¹) :
    ∃ P' : ℝ, P'.HolderConjugate P ∧ (q * (1 - N⁻¹) - 1) * P' = q ∧ 1 - N⁻¹ = q⁻¹ + P'⁻¹ := by
  have hPinv : P⁻¹ < 1 := inv_lt_one_of_one_lt₀ hP1
  refine ⟨(1 - P⁻¹)⁻¹, by simpa using
    Real.HolderConjugate.one_sub_inv_inv (inv_pos.2 (by linarith)) hPinv, ?_, ?_⟩
  · have hγ : q * (1 - N⁻¹) - 1 = q * (1 - P⁻¹) := by
      have hN : N⁻¹ = P⁻¹ - q⁻¹ := by linarith
      rw [hN, mul_sub, mul_sub, mul_sub, mul_one,
        mul_inv_cancel₀ hq0.ne']
      ring
    rw [hγ, mul_assoc, mul_inv_cancel₀ (sub_pos.2 hPinv).ne', mul_one]
  · rw [inv_inv]
    linarith

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E} {p : ENNReal} [Fact (1 ≤ p)] {pstar : ENNReal}

/-- *The Gagliardo--Nirenberg--Sobolev inequality on $`W^{1,p}_0(\Omega)`.* If $`1 \le p` and the
Sobolev conjugate $`p^\star` satisfies $`1/p^\star + 1/n = 1/p`, where $`n = \dim E`, then every
$`u \in W^{1,p}_0(\Omega)` obeys

$`\|u\|_{p^\star} \le C \|\nabla u\|_p`

with Mathlib's explicit constant {name}`MeasureTheory.SNormLESNormFDerivOfEqConst`, which depends
only on {lean}`E`, {lean}`mu` and {lean}`p`.

The hypothesis $`p^\star \ne \infty` is the subcritical regime $`p < n` in disguise, and the
remaining side conditions come free: $`p \ne \infty`, $`p^\star \ne 0` and $`0 < n` all follow from
the exponent identity together with $`1 \le p`. No regularity, and no boundedness, of $`\Omega` is
assumed. -/
theorem W1p.eLpNorm_value_le_mul_enorm_gradient (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹)
    {u : W1p mu Omega p} (hu : u ∈ w1p0Submodule mu Omega p) :
    eLpNorm (W1p.value u : E → ℝ) pstar (mu.restrict Omega) ≤
      SNormLESNormFDerivOfEqConst ℝ mu p.toReal * ‖W1p.gradient u‖ₑ := by
  have hp1 : (1 : ℝ≥0∞) ≤ p := Fact.out
  have hn : 0 < finrank ℝ E := by
    rcases Nat.eq_zero_or_pos (finrank ℝ E) with h | h
    · rw [h, Nat.cast_zero, ENNReal.inv_zero, add_top, eq_comm, ENNReal.inv_eq_top] at hexp
      rw [hexp] at hp1
      simp at hp1
    · exact h
  have hpne : p ≠ ∞ := ne_top_of_inv_add_inv_eq_inv hexp
  have hpstar0 : pstar ≠ 0 := by
    intro h
    rw [h, ENNReal.inv_zero, top_add, eq_comm, ENNReal.inv_eq_top] at hexp
    rw [hexp] at hp1
    simp at hp1
  have hreal : ((pstar.toNNReal : ℝ))⁻¹ = ((p.toNNReal : ℝ))⁻¹ - ((finrank ℝ E : ℝ))⁻¹ := by
    have htoReal := congrArg ENNReal.toReal hexp
    rw [ENNReal.toReal_add (ENNReal.inv_ne_top.2 hpstar0)
      (ENNReal.inv_ne_top.2 (Nat.cast_ne_zero.2 hn.ne'))] at htoReal
    simp only [ENNReal.toReal_inv, ENNReal.toReal_natCast,
      ENNReal.coe_toNNReal_eq_toReal] at htoReal ⊢
    linarith
  have hp1' : (1 : ℝ≥0) ≤ p.toNNReal := by
    rw [← ENNReal.coe_le_coe, ENNReal.coe_one, ENNReal.coe_toNNReal hpne]
    exact hp1
  refine W1p.eLpNorm_value_le_of_forall_testFunction (fun phi => ?_) hu
  have hphi := eLpNorm_le_eLpNorm_fderiv_of_eq (F := ℝ) mu (phi.contDiff.of_le (by simp))
    phi.hasCompactSupport hp1' hn hreal
  rwa [ENNReal.coe_toNNReal hpstar, ENNReal.coe_toNNReal hpne,
    ENNReal.coe_toNNReal_eq_toReal] at hphi

/-- *The Gagliardo--Nirenberg--Sobolev inequality on $`W^{1,p}_0(\Omega)` with a dimensional
constant.* For the Lebesgue measure {name (full := MeasureTheory.MeasureSpace.volume)}`volume` of
{lean}`E`, $`1 \le p` and the Sobolev conjugate $`p^\star < \infty` with $`1/p^\star + 1/n = 1/p`,
every $`u \in W^{1,p}_0(\Omega)` obeys $`\|u\|_{p^\star} \le C(n, p) \|\nabla u\|_p` with
$`C(n, p)`, the value of {name}`TauCeti.sobolevConst` at $`n` and $`p`,, which depends on the
dimension $`n` and on {lean}`p` alone. It is transferred from the inequality for test functions,
{name}`TauCeti.eLpNorm_le_sobolevConst_mul_eLpNorm_fderiv`. -/
theorem W1p.eLpNorm_value_le_sobolevConst_mul_enorm_gradient (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹)
    {u : W1p (volume : Measure E) Omega p} (hu : u ∈ w1p0Submodule volume Omega p) :
    eLpNorm (W1p.value u : E → ℝ) pstar (volume.restrict Omega) ≤
      sobolevConst (finrank ℝ E) p.toReal * ‖W1p.gradient u‖ₑ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ p)).ne'
  have hpne : p ≠ ∞ := ne_top_of_inv_add_inv_eq_inv hexp
  have hreal := toReal_inv_add_inv_eq_inv hp0 hexp
  have hp1 : (1 : ℝ≥0) ≤ p.toNNReal := by
    rw [← ENNReal.coe_le_coe, ENNReal.coe_one, ENNReal.coe_toNNReal hpne]
    exact Fact.out
  refine W1p.eLpNorm_value_le_of_forall_testFunction (fun phi => ?_) hu
  have hphi := eLpNorm_le_sobolevConst_mul_eLpNorm_fderiv (p' := pstar.toNNReal)
    (phi.contDiff.of_le (by simp)) phi.hasCompactSupport hp1
    (Nat.pos_of_ne_zero (ne_zero_of_inv_add_inv_eq_inv hp0 hexp))
    (by rw [NNReal.coe_inv, ENNReal.coe_toNNReal_eq_toReal, ENNReal.coe_toNNReal_eq_toReal]
        linarith)
  rwa [ENNReal.coe_toNNReal hpstar, ENNReal.coe_toNNReal hpne,
    ENNReal.coe_toNNReal_eq_toReal] at hphi

/-- *The Gagliardo--Nirenberg--Sobolev inequality between test-function classes.* If $`1 \le p` and
the Sobolev conjugate $`p^\star \ne \infty` satisfies $`1/p^\star + 1/n = 1/p`, where $`n = \dim E`,
then every test function $`\varphi` on $`\Omega` satisfies
$`\|\varphi\|_{p^\star} \le C \|\nabla \varphi\|_p` for its classes in $`L^{p^\star}(\Omega)` and
$`L^p(\Omega, E)`, with Mathlib's constant {name}`MeasureTheory.SNormLESNormFDerivOfEqConst`. This
is the bound along which a map defined on test functions by the gradient norm extends to its
completion. -/
theorem norm_testFunctionLp_le_mul_norm_gradientTestFunctionLp (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹) (phi : 𝓓(Omega, ℝ)) :
    ‖testFunctionLp (mu := mu) pstar phi‖ ≤
      SNormLESNormFDerivOfEqConst ℝ mu p.toReal * ‖gradientTestFunctionLp (mu := mu) p phi‖ := by
  have h := W1p.eLpNorm_value_le_mul_enorm_gradient hpstar hexp
    (W1p.ofTestFunctionₗ_mem_w1p0Submodule (mu := mu) (p := p) phi)
  rw [W1p.value_ofTestFunctionₗ, W1p.gradient_ofTestFunctionₗ,
    eLpNorm_congr_ae (testFunctionLp_apply_ae p phi)] at h
  rw [Lp.norm_def, eLpNorm_congr_ae (testFunctionLp_apply_ae pstar phi), ← toReal_eNorm]
  simpa using ENNReal.toReal_mono (by finiteness) h

/-! ### Subcritical exponents on a bounded domain -/

/-- *The subcritical Sobolev embedding on a bounded domain.* For $`1 \le p < n` and any exponent
{lean}`q` with $`1/p - 1/n \le 1/q`, a bounded $`\Omega` gives

$`\|u\|_q \le C \|\nabla u\|_p` for every $`u \in W^{1,p}_0(\Omega)`,

with the constant {name}`MeasureTheory.eLpNormLESNormFDerivOfLeConst`, which additionally depends on
$`\Omega` through its measure. Taking $`q = p^\star` recovers
{name}`TauCeti.W1p.eLpNorm_value_le_mul_enorm_gradient` with a worse constant; the point of this
form is the whole range $`q \le p^\star`, where the estimate is obtained from the critical one by
Hölder on a set of finite measure.

Boundedness of $`\Omega` is genuinely needed here, unlike at the critical exponent: the
interpolation step needs finite measure, and on the whole space the scaling
$`u \mapsto u(\lambda\,\cdot)` rules the estimate out for every $`q \ne p^\star`. -/
theorem W1p.eLpNorm_value_le_mul_enorm_gradient_of_isBounded {q : ℝ≥0}
    (hpn : p < (finrank ℝ E : ℝ≥0∞))
    (hpq : (p.toReal)⁻¹ - (finrank ℝ E : ℝ)⁻¹ ≤ (q : ℝ)⁻¹)
    (hOmega : Bornology.IsBounded (Omega : Set E))
    {u : W1p mu Omega p} (hu : u ∈ w1p0Submodule mu Omega p) :
    eLpNorm (W1p.value u : E → ℝ) q (mu.restrict Omega) ≤
      eLpNormLESNormFDerivOfLeConst ℝ mu (Omega : Set E) p.toNNReal q * ‖W1p.gradient u‖ₑ := by
  have hpne : p ≠ ∞ := hpn.ne_top
  have hp1 : (1 : ℝ≥0) ≤ p.toNNReal := by
    rw [← ENNReal.coe_le_coe, ENNReal.coe_one, ENNReal.coe_toNNReal hpne]
    exact Fact.out
  have h2p : p.toNNReal < (finrank ℝ E : ℝ≥0) := by
    rw [← ENNReal.coe_lt_coe, ENNReal.coe_toNNReal hpne, ENNReal.coe_natCast]
    exact hpn
  refine W1p.eLpNorm_value_le_of_forall_testFunction (fun phi => ?_) hu
  have hphi := eLpNorm_le_eLpNorm_fderiv_of_le (F := ℝ) (q := q) mu
    (phi.contDiff.of_le (by simp)) ((subset_tsupport _).trans phi.tsupport_subset) hp1 h2p
    (by rwa [NNReal.coe_inv, ENNReal.coe_toNNReal_eq_toReal]) hOmega
  rwa [ENNReal.coe_toNNReal hpne] at hphi

/-! ### The embedding as a continuous linear map -/

/-- A function in $`W^{1,p}_0(\Omega)` is $`p^\star`-integrable: this is what makes the Sobolev
embedding a map into $`L^{p^\star}(\Omega)` rather than merely an estimate. -/
theorem W1p.memLp_value_of_mem_w1p0Submodule (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹)
    {u : W1p mu Omega p} (hu : u ∈ w1p0Submodule mu Omega p) :
    MemLp (W1p.value u : E → ℝ) pstar (mu.restrict Omega) :=
  (memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le (one_le_of_inv_add_eq_inv hexp)).ne').2 <|
    lt_of_le_of_lt (W1p.eLpNorm_value_le_mul_enorm_gradient hpstar hexp hu) (by finiteness)

/-- The $`p^\star`-integrability of an element of $`W^{1,p}_0(\Omega)`, packaged for the subtype. -/
theorem W1p0.memLp_value (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹) (u : W1p0 mu Omega p) :
    MemLp (W1p.value (u : W1p mu Omega p) : E → ℝ) pstar (mu.restrict Omega) :=
  W1p.memLp_value_of_mem_w1p0Submodule hpstar hexp
    ((ClosedSubmodule.mem_toSubmodule_iff _ _).1 u.property)

/-- Sending $`u \in W^{1,p}_0(\Omega)` to the $`L^r(\Omega)` class of its value is linear, once
every value is known to be {lean}`r`-integrable. -/
private def W1p0.toLpₗ {r : ℝ≥0∞}
    (hm : ∀ u : W1p0 mu Omega p, MemLp (W1p.value (u : W1p mu Omega p) : E → ℝ) r
      (mu.restrict Omega)) :
    W1p0 mu Omega p →ₗ[ℝ] Lp ℝ r (mu.restrict Omega) where
  toFun u := (hm u).toLp _
  map_add' u v := by
    rw [← MemLp.toLp_add]
    refine MemLp.toLp_congr _ _ ?_
    have hvalue : W1p.value ((u : W1p mu Omega p) + (v : W1p mu Omega p)) =
        W1p.value (u : W1p mu Omega p) + W1p.value (v : W1p mu Omega p) := by
      simp only [map_add]
    simp only [Submodule.coe_add, hvalue]
    exact Lp.coeFn_add _ _
  map_smul' c u := by
    rw [← MemLp.toLp_const_smul]
    refine MemLp.toLp_congr _ _ ?_
    have hvalue : W1p.value (c • (u : W1p mu Omega p)) = c • W1p.value (u : W1p mu Omega p) := by
      simp only [map_smul]
    simp only [RingHom.id_apply, Submodule.coe_smul, hvalue]
    exact Lp.coeFn_smul _ _

private theorem W1p0.toLpₗ_apply {r : ℝ≥0∞}
    (hm : ∀ u : W1p0 mu Omega p, MemLp (W1p.value (u : W1p mu Omega p) : E → ℝ) r
      (mu.restrict Omega)) (u : W1p0 mu Omega p) :
    W1p0.toLpₗ hm u = (hm u).toLp _ :=
  (rfl)

/-- If every $`u \in W^{1,p}_0(\Omega)` satisfies
$`\|u\|_{L^r(\Omega)} \le C \|u\|_{W^{1,p}(\Omega)}`, the inclusion
$`W^{1,p}_0(\Omega) \subseteq L^r(\Omega)` is a continuous linear map. It sends $`u` to its own
class in $`L^r(\Omega)` ({forward}`TauCeti.W1p0.coeFn_toLpL`). -/
def W1p0.toLpL {r : ℝ≥0∞} [Fact (1 ≤ r)] {C : ℝ≥0}
    (h : ∀ u : W1p0 mu Omega p,
      eLpNorm (W1p.value (u : W1p mu Omega p) : E → ℝ) r (mu.restrict Omega) ≤
        C * ‖(u : W1p mu Omega p)‖ₑ) :
    W1p0 mu Omega p →L[ℝ] Lp ℝ r (mu.restrict Omega) :=
  (W1p0.toLpₗ fun u => (memLp_iff_eLpNorm_of_ne_zero
      (zero_lt_one.trans_le (Fact.out : 1 ≤ r)).ne').2
        ((h u).trans_lt (by finiteness))).mkContinuous C fun u => by
    rw [W1p0.toLpₗ_apply, Lp.norm_toLp]
    simpa only [ENNReal.toReal_mul, ENNReal.coe_toReal, toReal_eNorm, Submodule.norm_coe] using
      ENNReal.toReal_mono (by finiteness) (h u)

/-- The inclusion {name}`TauCeti.W1p0.toLpL` of $`W^{1,p}_0(\Omega)` into $`L^r(\Omega)` does not
change the function. -/
theorem W1p0.coeFn_toLpL {r : ℝ≥0∞} [Fact (1 ≤ r)] {C : ℝ≥0}
    (h : ∀ u : W1p0 mu Omega p,
      eLpNorm (W1p.value (u : W1p mu Omega p) : E → ℝ) r (mu.restrict Omega) ≤
        C * ‖(u : W1p mu Omega p)‖ₑ)
    (u : W1p0 mu Omega p) :
    W1p0.toLpL h u =ᵐ[mu.restrict Omega] (W1p.value (u : W1p mu Omega p) : E → ℝ) := by
  rw [W1p0.toLpL, LinearMap.mkContinuous_apply, W1p0.toLpₗ_apply]
  exact MemLp.coeFn_toLp _

/-- The inclusion {name}`TauCeti.W1p0.toLpL` of $`W^{1,p}_0(\Omega)` into $`L^r(\Omega)` is bounded
by the constant of the estimate it is built from. -/
theorem W1p0.norm_toLpL_le {r : ℝ≥0∞} [Fact (1 ≤ r)] {C : ℝ≥0}
    (h : ∀ u : W1p0 mu Omega p,
      eLpNorm (W1p.value (u : W1p mu Omega p) : E → ℝ) r (mu.restrict Omega) ≤
        C * ‖(u : W1p mu Omega p)‖ₑ) :
    ‖W1p0.toLpL h‖ ≤ C := by
  rw [W1p0.toLpL]
  exact LinearMap.mkContinuous_norm_le _ C.coe_nonneg _

/-- The *Sobolev embedding* $`W^{1,p}_0(\Omega) \to L^{p^\star}(\Omega)` as a linear map, before
recording its boundedness. It sends a Sobolev function to its own $`L^{p^\star}` class, so the
underlying function is unchanged; see {forward}`TauCeti.W1p0.coeFn_sobolevEmbeddingL`. -/
private def W1p0.sobolevEmbeddingₗ (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹) :
    W1p0 mu Omega p →ₗ[ℝ] Lp ℝ pstar (mu.restrict Omega) :=
  W1p0.toLpₗ (W1p0.memLp_value hpstar hexp)

private theorem W1p0.coeFn_sobolevEmbeddingₗ (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹) (u : W1p0 mu Omega p) :
    W1p0.sobolevEmbeddingₗ hpstar hexp u =ᵐ[mu.restrict Omega]
      (W1p.value (u : W1p mu Omega p) : E → ℝ) :=
  (W1p0.memLp_value hpstar hexp u).coeFn_toLp

/-- The $`L^{p^\star}` norm of the image is controlled by the $`L^p` norm of the _gradient_ alone,
which is sharper than the bound by the full graph norm that makes the embedding continuous. -/
private theorem W1p0.norm_sobolevEmbeddingₗ_le (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹) (u : W1p0 mu Omega p) :
    ‖W1p0.sobolevEmbeddingₗ hpstar hexp u‖ ≤
      SNormLESNormFDerivOfEqConst ℝ mu p.toReal * ‖W1p.gradient (u : W1p mu Omega p)‖ := by
  rw [W1p0.sobolevEmbeddingₗ, W1p0.toLpₗ_apply, Lp.norm_toLp]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  refine (W1p.eLpNorm_value_le_mul_enorm_gradient hpstar hexp
    ((ClosedSubmodule.mem_toSubmodule_iff _ _).1 u.property)).trans_eq ?_
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_coe_nnreal, ofReal_norm]

/-- *The Sobolev embedding $`W^{1,p}_0(\Omega) \hookrightarrow L^{p^\star}(\Omega)`.* For $`1 \le p`
and $`1/p^\star + 1/n = 1/p`, inclusion is a continuous linear map, bounded by Mathlib's
Gagliardo--Nirenberg--Sobolev constant times the graph norm. The sharper bound by the gradient alone
is {forward}`TauCeti.W1p0.norm_sobolevEmbeddingL_le`.

This is an embedding in the honest sense: {forward}`TauCeti.W1p0.coeFn_sobolevEmbeddingL` says the
image of $`u` is the function $`u` itself, so nothing is being reinterpreted. -/
def W1p0.sobolevEmbeddingL (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹) :
    letI := Fact.mk (one_le_of_inv_add_eq_inv hexp)
    W1p0 mu Omega p →L[ℝ] Lp ℝ pstar (mu.restrict Omega) := by
  letI := Fact.mk (one_le_of_inv_add_eq_inv hexp)
  exact (W1p0.sobolevEmbeddingₗ hpstar hexp).mkContinuous
    (SNormLESNormFDerivOfEqConst ℝ mu p.toReal) fun u =>
    (W1p0.norm_sobolevEmbeddingₗ_le hpstar hexp u).trans
      (mul_le_mul_of_nonneg_left (W1p.norm_gradient_le _) (NNReal.coe_nonneg _))

/-- The Sobolev embedding does not change the function: the image of {lean}`u` in
$`L^{p^\star}(\Omega)` is {lean}`u` itself. -/
theorem W1p0.coeFn_sobolevEmbeddingL (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹) (u : W1p0 mu Omega p) :
    W1p0.sobolevEmbeddingL hpstar hexp u =ᵐ[mu.restrict Omega]
      (W1p.value (u : W1p mu Omega p) : E → ℝ) :=
  by
    let _ := Fact.mk (one_le_of_inv_add_eq_inv hexp)
    rw [W1p0.sobolevEmbeddingL, LinearMap.mkContinuous_apply]
    exact W1p0.coeFn_sobolevEmbeddingₗ hpstar hexp u

/-- The Sobolev embedding of $`W^{1,p}_0(\Omega)` sends a test-function jet to the class of the test
function. -/
@[simp]
theorem W1p0.sobolevEmbeddingL_ofTestFunctionₗ (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹) (phi : 𝓓(Omega, ℝ)) :
    W1p0.sobolevEmbeddingL hpstar hexp
        ⟨W1p.ofTestFunctionₗ mu Omega p phi, W1p.ofTestFunctionₗ_mem_w1p0Submodule phi⟩ =
      testFunctionLp pstar phi := by
  let _ := Fact.mk (one_le_of_inv_add_eq_inv hexp)
  refine Lp.ext ?_
  filter_upwards [W1p0.coeFn_sobolevEmbeddingL hpstar hexp
      ⟨_, W1p.ofTestFunctionₗ_mem_w1p0Submodule phi⟩, testFunctionLp_apply_ae p phi,
    testFunctionLp_apply_ae pstar phi] with x h1 h2 h3
  rw [h1, W1p.value_ofTestFunctionₗ, h2, h3]

/-- The Sobolev embedding is injective. -/
theorem W1p0.sobolevEmbeddingL_injective (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹) :
    Function.Injective
      (W1p0.sobolevEmbeddingL (mu := mu) (Omega := Omega) (p := p) hpstar hexp) := by
  intro u v huv
  apply Subtype.ext
  apply W1p.ext_value
  apply Lp.ext
  filter_upwards [W1p0.coeFn_sobolevEmbeddingL hpstar hexp u,
    W1p0.coeFn_sobolevEmbeddingL hpstar hexp v] with x hu hv
  rw [← hu, ← hv, huv]

/-- The image of {lean}`u` under the Sobolev embedding is bounded in $`L^{p^\star}` by the $`L^p`
norm of the gradient of {lean}`u` alone. This is the quantitative content of the embedding, sharper
than the bound by the graph norm that {name}`TauCeti.W1p0.sobolevEmbeddingL` records as its operator
bound.
-/
theorem W1p0.norm_sobolevEmbeddingL_le (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹) (u : W1p0 mu Omega p) :
    ‖W1p0.sobolevEmbeddingL hpstar hexp u‖ ≤
      SNormLESNormFDerivOfEqConst ℝ mu p.toReal * ‖W1p.gradient (u : W1p mu Omega p)‖ := by
  let _ := Fact.mk (one_le_of_inv_add_eq_inv hexp)
  rw [W1p0.sobolevEmbeddingL, LinearMap.mkContinuous_apply]
  exact W1p0.norm_sobolevEmbeddingₗ_le hpstar hexp u

/-! ### Intermediate exponents with a dimensional constant -/

/-- *The Sobolev embedding of $`W^{1,p}_0(\Omega)` into $`L^q(\Omega)` with a dimensional constant.*
For the Lebesgue measure {name (full := MeasureTheory.MeasureSpace.volume)}`volume` of {lean}`E`,
$`1 \le p`, the Sobolev conjugate $`p^\star < \infty` with $`1/p^\star + 1/n = 1/p`, and
$`p \le q \le p^\star`, every $`u \in W^{1,p}_0(\Omega)` satisfies
$`\|u\|_{L^q(\Omega)} \le \max(1, C(n, p)) \|u\|_{W^{1,p}(\Omega)}` with $`C(n, p)`, the value of
{name}`TauCeti.sobolevConst` at $`n` and $`p`,, which depends on $`n` and {lean}`p` alone. The
endpoints are $`\|u\|_p \le \|u\|_{W^{1,p}}` and
{name}`TauCeti.W1p.eLpNorm_value_le_sobolevConst_mul_enorm_gradient`; the exponents in between
follow from logarithmic convexity of the $`L^p` norms. -/
theorem W1p.eLpNorm_value_le_max_mul_enorm (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹) {q : ℝ≥0∞} (hq : q ∈ Icc p pstar)
    {u : W1p (volume : Measure E) Omega p} (hu : u ∈ w1p0Submodule volume Omega p) :
    eLpNorm (W1p.value u : E → ℝ) q (volume.restrict Omega) ≤
      (max 1 (sobolevConst (finrank ℝ E) p.toReal) : ℝ≥0) * ‖u‖ₑ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ p)).ne'
  refine (eLpNorm_le_max_of_le_of_le hp0 hq.1 hq.2).trans (max_le ?_ ?_)
  · rw [← Lp.eNorm_def]
    calc ‖W1p.value u‖ₑ ≤ 1 * ‖u‖ₑ := by rw [one_mul]; exact W1p.enorm_value_le u
      _ ≤ _ := by gcongr; exact_mod_cast le_max_left _ _
  · refine (W1p.eLpNorm_value_le_sobolevConst_mul_enorm_gradient hpstar hexp hu).trans ?_
    gcongr
    · exact le_max_right _ _
    · exact W1p.enorm_gradient_le u

/-- *The Sobolev embedding $`W^{1,p}_0(\Omega) \subseteq L^q(\Omega)`* for the Lebesgue measure and
every $`p \le q \le p^\star`, where $`1 \le p` and the Sobolev conjugate $`p^\star < \infty`
satisfies $`1/p^\star + 1/n = 1/p`. -/
theorem W1p.memLp_value_of_mem_w1p0Submodule_of_mem_Icc (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹) {q : ℝ≥0∞} (hq : q ∈ Icc p pstar)
    {u : W1p (volume : Measure E) Omega p} (hu : u ∈ w1p0Submodule volume Omega p) :
    MemLp (W1p.value u : E → ℝ) q (volume.restrict Omega) :=
  (memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le ((Fact.out : 1 ≤ p).trans hq.1)).ne').2 <|
    lt_of_le_of_lt (W1p.eLpNorm_value_le_max_mul_enorm hpstar hexp hq hu) (by finiteness)

/-- *The Sobolev embedding $`W^{1,p}_0(\Omega) \to L^q(\Omega)`* for the Lebesgue measure and
$`p \le q \le p^\star`, where $`1 \le p` and the Sobolev conjugate $`p^\star < \infty` satisfies
$`1/p^\star + 1/n = 1/p`, as a continuous linear map bounded by $`\max(1, C(n, p))` with $`C(n, p)`,
the value of {name}`TauCeti.sobolevConst` at $`n` and $`p`,. It sends $`u` to its own class in
$`L^q(\Omega)` ({forward}`TauCeti.W1p0.coeFn_lpEmbeddingL`). -/
def W1p0.lpEmbeddingL (hpstar : pstar ≠ ∞) (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹)
    {q : ℝ≥0∞} (hq : q ∈ Icc p pstar) :
    letI := Fact.mk ((Fact.out : (1 : ℝ≥0∞) ≤ p).trans hq.1)
    W1p0 (volume : Measure E) Omega p →L[ℝ] Lp ℝ q (volume.restrict (Omega : Set E)) := by
  letI := Fact.mk ((Fact.out : (1 : ℝ≥0∞) ≤ p).trans hq.1)
  exact W1p0.toLpL fun u => W1p.eLpNorm_value_le_max_mul_enorm hpstar hexp hq
    ((ClosedSubmodule.mem_toSubmodule_iff _ _).1 u.property)

/-- The embedding {name}`TauCeti.W1p0.lpEmbeddingL` does not change the function: the image of
{lean}`u` in $`L^q(\Omega)` is {lean}`u` itself. -/
theorem W1p0.coeFn_lpEmbeddingL (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹) {q : ℝ≥0∞} (hq : q ∈ Icc p pstar)
    (u : W1p0 (volume : Measure E) Omega p) :
    W1p0.lpEmbeddingL hpstar hexp hq u =ᵐ[volume.restrict Omega]
      (W1p.value (u : W1p volume Omega p) : E → ℝ) := by
  let _ := Fact.mk ((Fact.out : (1 : ℝ≥0∞) ≤ p).trans hq.1)
  rw [W1p0.lpEmbeddingL]
  exact W1p0.coeFn_toLpL _ u

/-- The image of {lean}`u` under {name}`TauCeti.W1p0.lpEmbeddingL` is bounded in $`L^q(\Omega)` by
$`\max(1, C(n, p))` times the graph norm of {lean}`u`, with $`C(n, p)`, the value of
{name}`TauCeti.sobolevConst` at $`n` and $`p`,. -/
theorem W1p0.norm_lpEmbeddingL_le (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹) {q : ℝ≥0∞} (hq : q ∈ Icc p pstar)
    (u : W1p0 (volume : Measure E) Omega p) :
    ‖W1p0.lpEmbeddingL hpstar hexp hq u‖ ≤
      max 1 (sobolevConst (finrank ℝ E) p.toReal) * ‖u‖ := by
  let _ := Fact.mk ((Fact.out : (1 : ℝ≥0∞) ≤ p).trans hq.1)
  rw [W1p0.lpEmbeddingL]
  exact_mod_cast ContinuousLinearMap.le_of_opNorm_le _ (W1p0.norm_toLpL_le _) u

end TauCeti
