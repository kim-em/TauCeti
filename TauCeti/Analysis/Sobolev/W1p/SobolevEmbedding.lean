/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Embedding
public import TauCeti.Analysis.Sobolev.W1p.Density
public import TauCeti.Analysis.Sobolev.W1p.Localization
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Sobolev.FiniteMeasure
import TauCeti.Analysis.Sobolev.W1p.HolderEmbedding
import TauCeti.MeasureTheory.Function.Lp.Exponent
import TauCeti.MeasureTheory.Function.Lp.Restriction
import scripts.DocRoles

set_option doc.verso true

/-!
# Whole-space and interior Sobolev embeddings

Let $`E` be a finite-dimensional real inner product space of dimension $`n`, with an additive Haar
measure, let $`1 \le p < n` and let $`p^\star = np/(n - p)` be the Sobolev conjugate, so that
$`1/p^\star + 1/n = 1/p`. The embedding $`W^{1,p}_0(\Omega) \hookrightarrow L^{p^\star}(\Omega)` of
{name}`TauCeti.W1p0.sobolevEmbeddingL` needs vanishing boundary values. This file removes that
hypothesis in the two situations where no boundary regularity is needed.

* *The whole space.* Test functions are dense in $`W^{1,p}(E)` for $`p < \infty`
  ({name}`TauCeti.W1p.mem_w1p0Submodule_top`), so $`W^{1,p}(E) = W^{1,p}_0(E)` and the embedding
  applies to every $`u \in W^{1,p}(E)`, with the bound $`\|u\|_{p^\star} \le C \|\nabla u\|_p` by
  the gradient alone.
* *The interior of a domain.* If $`V` has compact closure inside an open set $`\Omega`, a smooth
  cutoff $`\chi` equal to $`1` near $`\operatorname{closure}(V)` and compactly supported in
  $`\Omega` turns $`u \in W^{1,p}(\Omega)` into $`\chi u \in W^{1,p}(E)`
  ({name}`TauCeti.W1p.localizeL`), which agrees with $`u` on $`V`. The whole-space embedding then
  bounds $`u` in $`L^{p^\star}(V)` by $`C \|u\|_{W^{1,p}(\Omega)}`. Here the full norm is needed on
  the right, since the cutoff produces the term $`u \nabla\chi`.

As $`V` has finite measure, Hölder's inequality also gives the bound in $`L^q(V)` for every
$`q \le p^\star`. No boundedness or regularity of $`\Omega` itself is assumed.

Where the boundary is regular enough, the estimate reaches it: if $`\Omega` carries a bounded linear
extension operator $`T : W^{1,p}(\Omega) \to W^{1,p}(E)`, as bounded Lipschitz domains do, then
inclusion is a bounded linear map $`W^{1,p}(\Omega) \to L^{p^\star}(\Omega)` of norm at most
$`\|T\|` times that of the whole-space embedding, and
$`\|u\|_{L^{p^\star}(\Omega)} \le C \|T\| \|u\|_{W^{1,p}(\Omega)}` with the whole-space constant
$`C`. So the constant of the embedding of $`W^{1,p}(\Omega)` depends on $`\Omega` only through the
extension constant $`\|T\|`.

For arbitrary finite source exponents, the interior inclusion into finite $`L^s` is also bounded
whenever the source exponent $`q` satisfies $`q \le s` and $`1/q - 1/s < 1/n`.
This includes $`q = n` and $`q > n`. The proof localizes
into a bounded zero-boundary domain and uses the finite-measure Sobolev inequality. For $`q > n`,
the native Morrey embedding also gives a bounded interior inclusion into $`L^{\infty}`.

## Main declarations

* {forward}`TauCeti.W1p.sobolevEmbeddingTopL`: the embedding of $`W^{1,p}(E)` into $`L^{p^\star}(E)`
  as a continuous $`\mathbb{R}`-linear map, with {forward}`TauCeti.W1p.coeFn_sobolevEmbeddingTopL`
  (it does not change the function) and {forward}`TauCeti.W1p.norm_sobolevEmbeddingTopL_le` (the
  Gagliardo--Nirenberg--Sobolev bound), whose operator norm is bounded by
  {forward}`TauCeti.W1p.opNorm_sobolevEmbeddingTopL_le`.
* {forward}`TauCeti.W1p.exists_sobolevEmbeddingL_of_restrictL_comp_eq_id`: the embedding of
  $`W^{1,p}(\Omega)` into $`L^{p^\star}(\Omega)` as a continuous $`\mathbb{R}`-linear map for an
  extension operator $`T`, of norm at most $`\|T\|` times that of
  {forward}`TauCeti.W1p.sobolevEmbeddingTopL`.
* {forward}`TauCeti.W1p.eLpNorm_value_le_of_restrictL_comp_eq_id`: the estimate
  $`\|u\|_{L^{p^\star}(\Omega)} \le C \|T\| \|u\|_{W^{1,p}(\Omega)}` for an extension operator $`T`.
* {forward}`TauCeti.W1p.exists_eLpNorm_value_le_of_ae_eq`: a bounded linear map into
  $`L^{p^\star}(V)` representing the values gives $`L^q(V)` bounds for $`q \le p^\star` when $`V`
  has finite measure.
* {forward}`TauCeti.W1p.exists_lpEmbeddingL_of_eLpNorm_value_le`: conversely, a uniform $`L^r(V)`
  bound on the values gives a bounded linear map into $`L^r(V)` representing them.
* {forward}`TauCeti.W1p.exists_sobolevEmbeddingL_of_isCompact_closure`: the interior embedding
  of $`W^{1,p}(\Omega)` into $`L^{p^\star}(V)` as a continuous $`\mathbb{R}`-linear map.
* {forward}`TauCeti.W1p.exists_eLpNorm_value_le_of_isCompact_closure` and
  {forward}`TauCeti.W1p.memLp_value_of_isCompact_closure`: the interior estimate
  $`\|u\|_{L^q(V)} \le C \|u\|_{W^{1,p}(\Omega)}` and integrability for $`q \le p^\star`.

* {forward}`TauCeti.W1p.exists_sobolevEmbeddingL_of_subcritical_gain`: the bounded interior
  inclusion for finite source exponent $`q` and target exponent $`s` with $`q \le s` and
  $`1/q - 1/s < 1/n`.
* {forward}`TauCeti.W1p.exists_eLpNorm_value_le_of_inv_sub_inv_le`: the interior estimate
  $`\|u\|_{L^s(V)} \le C \|u\|_{W^{1,q}(\Omega)}` whenever $`q \le s < \infty` and
  $`1/q - 1/s \le 1/n`, including the critical exponent.
* {forward}`TauCeti.W1p.exists_sobolevEmbeddingL_of_inv_sub_inv_le`: the corresponding bounded
  interior inclusion.
* {forward}`TauCeti.W1p.exists_lpInftyEmbeddingL_of_isCompact_closure`: the supercritical interior
  inclusion into $`L^{\infty}`.
* {forward}`TauCeti.W1p.memLp_value_of_isCompact_closure_of_finrank_le`: for $`n \le p \le \infty`,
  interior integrability in $`L^r(V)` for every finite $`r`.

## References

* L. C. Evans, _Partial Differential Equations_, 2nd ed., §5.6.1, Theorems 1 and 2.
* H. Brezis, _Functional Analysis, Sobolev Spaces and Partial Differential Equations_,
  Theorem 9.9 and Corollary 9.10.
-/

public section

noncomputable section

open MeasureTheory Module Set TopologicalSpace
open scoped ENNReal NNReal

namespace TauCeti

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E} {p pstar : ℝ≥0∞} [Fact (1 ≤ p)]

/-! ### The whole space -/

/-- *The Sobolev embedding $`W^{1,p}(E) \hookrightarrow L^{p^\star}(E)` on the whole space.* For
$`1 \le p` and $`1/p^\star + 1/n = 1/p` with $`p^\star < \infty`, inclusion is a continuous linear
map. Unlike on a domain, no boundary condition is needed: every $`u \in W^{1,p}(E)` is a limit of
test functions. {forward}`TauCeti.W1p.coeFn_sobolevEmbeddingTopL` says the image of $`u` is $`u`
itself, and {forward}`TauCeti.W1p.norm_sobolevEmbeddingTopL_le` bounds it by the gradient alone. -/
def W1p.sobolevEmbeddingTopL (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹) :
    letI := Fact.mk (one_le_of_inv_add_eq_inv hexp)
    W1p mu ⊤ p →L[ℝ] Lp ℝ pstar (mu.restrict (⊤ : Opens E)) := by
  letI := Fact.mk (one_le_of_inv_add_eq_inv hexp)
  exact (W1p0.sobolevEmbeddingL hpstar hexp).comp <|
    (ContinuousLinearMap.id ℝ (W1p mu ⊤ p)).codRestrict (w1p0Submodule mu ⊤ p).toSubmodule
      fun u => (ClosedSubmodule.mem_toSubmodule_iff _ _).2
        (W1p.mem_w1p0Submodule_top (ne_top_of_inv_add_inv_eq_inv hexp) u)

private theorem W1p.sobolevEmbeddingTopL_apply (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹) (u : W1p mu ⊤ p) :
    letI := Fact.mk (one_le_of_inv_add_eq_inv hexp)
    W1p.sobolevEmbeddingTopL hpstar hexp u = W1p0.sobolevEmbeddingL hpstar hexp
      ⟨u, (ClosedSubmodule.mem_toSubmodule_iff _ _).2
        (W1p.mem_w1p0Submodule_top (ne_top_of_inv_add_inv_eq_inv hexp) u)⟩ :=
  (rfl)

/-- The whole-space Sobolev embedding does not change the function. -/
theorem W1p.coeFn_sobolevEmbeddingTopL (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹) (u : W1p mu ⊤ p) :
    W1p.sobolevEmbeddingTopL hpstar hexp u =ᵐ[mu.restrict (⊤ : Opens E)] W1p.value u := by
  rw [W1p.sobolevEmbeddingTopL_apply]
  exact W1p0.coeFn_sobolevEmbeddingL hpstar hexp _

/-- *The Gagliardo--Nirenberg--Sobolev inequality on $`W^{1,p}(E)`.* The image of {lean}`u` under
the whole-space Sobolev embedding is bounded in $`L^{p^\star}` by the $`L^p` norm of the gradient of
{lean}`u` alone, with Mathlib's constant {name}`MeasureTheory.SNormLESNormFDerivOfEqConst`. -/
theorem W1p.norm_sobolevEmbeddingTopL_le (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹) (u : W1p mu ⊤ p) :
    ‖W1p.sobolevEmbeddingTopL hpstar hexp u‖ ≤
      SNormLESNormFDerivOfEqConst ℝ mu p.toReal * ‖W1p.gradient u‖ := by
  rw [W1p.sobolevEmbeddingTopL_apply]
  exact W1p0.norm_sobolevEmbeddingL_le hpstar hexp _

/-- The whole-space Sobolev embedding is injective. -/
theorem W1p.sobolevEmbeddingTopL_injective (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹) :
    Function.Injective (W1p.sobolevEmbeddingTopL (mu := mu) (p := p) hpstar hexp) := by
  intro u v huv
  apply W1p.ext_value
  apply Lp.ext
  filter_upwards [W1p.coeFn_sobolevEmbeddingTopL hpstar hexp u,
    W1p.coeFn_sobolevEmbeddingTopL hpstar hexp v] with x hu hv
  rw [← hu, ← hv, huv]

/-! ### Extension domains -/

/-- The operator norm of the whole-space Sobolev embedding is at most Mathlib's
Gagliardo--Nirenberg--Sobolev constant {name}`MeasureTheory.SNormLESNormFDerivOfEqConst`. -/
theorem W1p.opNorm_sobolevEmbeddingTopL_le (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹) :
    letI := Fact.mk (one_le_of_inv_add_eq_inv hexp)
    ‖W1p.sobolevEmbeddingTopL (mu := mu) hpstar hexp‖ ≤
      SNormLESNormFDerivOfEqConst ℝ mu p.toReal :=
  letI := Fact.mk (one_le_of_inv_add_eq_inv hexp)
  ContinuousLinearMap.opNorm_le_bound _ NNReal.zero_le_coe fun u =>
    (W1p.norm_sobolevEmbeddingTopL_le hpstar hexp u).trans <| by
      gcongr
      exact W1p.norm_gradient_le u

/-- *The Sobolev embedding on an extension domain.* Let $`T : W^{1,p}(\Omega) \to W^{1,p}(E)` be a
bounded linear extension operator, a right inverse of restriction to the open set $`\Omega`. For
$`1 \le p` and $`1/p^\star + 1/n = 1/p` with $`p^\star < \infty`, inclusion is a bounded linear map
$`S : W^{1,p}(\Omega) \to L^{p^\star}(\Omega)` with $`\|S\| \le C \|T\|`, where $`C` is the norm of
the whole-space embedding {name}`TauCeti.W1p.sobolevEmbeddingTopL`. So $`C` depends only on the
dimension, {lean}`p` and {lean}`mu`, and $`\Omega` enters only through the extension constant
$`\|T\|`. -/
theorem W1p.exists_sobolevEmbeddingL_of_restrictL_comp_eq_id (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹) {T : W1p mu Omega p →L[ℝ] W1p mu ⊤ p}
    (hT : (W1p.restrictL le_top).comp T = ContinuousLinearMap.id ℝ (W1p mu Omega p)) :
    letI := Fact.mk (one_le_of_inv_add_eq_inv hexp)
    ∃ S : W1p mu Omega p →L[ℝ] Lp ℝ pstar (mu.restrict Omega),
      ‖S‖ ≤ ‖W1p.sobolevEmbeddingTopL (mu := mu) hpstar hexp‖ * ‖T‖ ∧
        ∀ u, S u =ᵐ[mu.restrict Omega] W1p.value u := by
  let _ := Fact.mk (one_le_of_inv_add_eq_inv hexp)
  have hsub : (Omega : Set E) ⊆ ((⊤ : Opens E) : Set E) := by simp
  let R := Lp.restrictOfSubsetL (F := ℝ) (p := pstar) (μ := mu) hsub
  refine ⟨R.comp ((W1p.sobolevEmbeddingTopL hpstar hexp).comp T), ?_, fun u => ?_⟩
  · calc ‖R.comp ((W1p.sobolevEmbeddingTopL hpstar hexp).comp T)‖
        ≤ ‖R‖ * (‖W1p.sobolevEmbeddingTopL (mu := mu) hpstar hexp‖ * ‖T‖) :=
          (R.opNorm_comp_le _).trans (by gcongr; exact ContinuousLinearMap.opNorm_comp_le _ _)
      _ ≤ 1 * (‖W1p.sobolevEmbeddingTopL (mu := mu) hpstar hexp‖ * ‖T‖) := by
          gcongr
          exact Lp.norm_restrictOfSubsetL_le hsub
      _ = ‖W1p.sobolevEmbeddingTopL (mu := mu) hpstar hexp‖ * ‖T‖ := one_mul _
  · filter_upwards [Lp.coeFn_restrictOfSubsetL hsub (W1p.sobolevEmbeddingTopL hpstar hexp (T u)),
      ae_restrict_of_ae_restrict_of_subset hsub
        (W1p.coeFn_sobolevEmbeddingTopL hpstar hexp (T u)),
      W1p.value_ae_eq_of_restrictL_comp_eq_id le_top hT u] with x h1 h2 h3
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, h1, h2, h3]

/-- *The Sobolev inequality on an extension domain.* Let $`T : W^{1,p}(\Omega) \to W^{1,p}(E)` be a
bounded linear extension operator, a right inverse of restriction to the open set $`\Omega`. For
$`1 \le p` and $`1/p^\star + 1/n = 1/p` with $`p^\star < \infty`, every $`u \in W^{1,p}(\Omega)`
satisfies $`\|u\|_{L^{p^\star}(\Omega)} \le C \|T\| \|u\|_{W^{1,p}(\Omega)}`, where $`C` is the
whole-space Gagliardo--Nirenberg--Sobolev constant
{name}`MeasureTheory.SNormLESNormFDerivOfEqConst`. So $`C` depends only on the dimension, {lean}`p`
and {lean}`mu`, and $`\Omega` enters only through the extension constant $`\|T\|`. -/
theorem W1p.eLpNorm_value_le_of_restrictL_comp_eq_id (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹) {T : W1p mu Omega p →L[ℝ] W1p mu ⊤ p}
    (hT : (W1p.restrictL le_top).comp T = ContinuousLinearMap.id ℝ (W1p mu Omega p))
    (u : W1p mu Omega p) :
    eLpNorm (W1p.value u) pstar (mu.restrict Omega) ≤
      SNormLESNormFDerivOfEqConst ℝ mu p.toReal * ‖T‖₊ * ‖u‖ₑ := by
  let _ := Fact.mk (one_le_of_inv_add_eq_inv hexp)
  obtain ⟨S, hSn, hS⟩ := W1p.exists_sobolevEmbeddingL_of_restrictL_comp_eq_id hpstar hexp hT
  have hS' : ‖S‖ₑ ≤ SNormLESNormFDerivOfEqConst ℝ mu p.toReal * ‖T‖₊ := by
    have h : ‖S‖ ≤ SNormLESNormFDerivOfEqConst ℝ mu p.toReal * ‖T‖ :=
      hSn.trans (by grw [W1p.opNorm_sobolevEmbeddingTopL_le hpstar hexp])
    exact_mod_cast h
  rw [← eLpNorm_congr_ae (hS u), ← Lp.eNorm_def]
  exact (S.le_opENorm u).trans (by gcongr)

/-! ### Lower exponents on a set of finite measure -/

omit [FiniteDimensional ℝ E] in
/-- *Lower exponents on a set of finite measure.* If a bounded linear map
$`S : W^{1,p}(\Omega) \to L^{p^\star}(V)` represents the values, $`S(u) = u` almost everywhere on
{lean}`V`, and {lean}`V` has finite measure, then $`\|u\|_{L^q(V)} \le C \|u\|_{W^{1,p}(\Omega)}`
for every $`q \le p^\star`, by Hölder's inequality on {lean}`V`. -/
theorem W1p.exists_eLpNorm_value_le_of_ae_eq [Fact (1 ≤ pstar)] {V : Set E} (hV : mu V ≠ ∞)
    {q : ℝ≥0∞} (hq : q ≤ pstar) (S : W1p mu Omega p →L[ℝ] Lp ℝ pstar (mu.restrict V))
    (hS : ∀ u, S u =ᵐ[mu.restrict V] W1p.value u) :
    ∃ C : ℝ≥0, ∀ u : W1p mu Omega p,
      eLpNorm (W1p.value u) q (mu.restrict V) ≤ C * ‖u‖ₑ := by
  refine exists_eLpNorm_le_mul_enorm_of_eLpNorm_le (by rwa [Measure.restrict_apply_univ]) hq
    (K := ‖S‖₊) fun u ↦ ?_
  rw [← eLpNorm_congr_ae (hS u), ← Lp.eNorm_def, ← eNorm_eq_nnNorm]
  exact S.le_opENorm u

omit [FiniteDimensional ℝ E] in
/-- *Inclusions from value bounds.* A uniform estimate
$`\|u\|_{L^r(V)} \le C \|u\|_{W^{1,p}(\Omega)}` on a subset $`V \subseteq \Omega` makes restricting
the values of $`u \in W^{1,p}(\Omega)` to {lean}`V` a continuous linear map
$`W^{1,p}(\Omega) \to L^r(V)`. -/
theorem W1p.exists_lpEmbeddingL_of_eLpNorm_value_le {r : ℝ≥0∞} [Fact (1 ≤ r)] {V : Set E}
    (hVΩ : V ⊆ Omega) (hbound : ∃ C : ℝ≥0, ∀ u : W1p mu Omega p,
      eLpNorm (W1p.value u) r (mu.restrict V) ≤ C * ‖u‖ₑ) :
    ∃ S : W1p mu Omega p →L[ℝ] Lp ℝ r (mu.restrict V),
      ∀ u, S u =ᵐ[mu.restrict V] W1p.value u := by
  obtain ⟨C, hC⟩ := hbound
  have hm (u : W1p mu Omega p) : MemLp (W1p.value u) r (mu.restrict V) :=
    (memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le Fact.out).ne').2
      ((hC u).trans_lt (by finiteness))
  let L : W1p mu Omega p →ₗ[ℝ] Lp ℝ r (mu.restrict V) :=
    { toFun u := (hm u).toLp (W1p.value u)
      map_add' u v := by
        rw [← MemLp.toLp_add]
        apply MemLp.toLp_congr
        apply ae_restrict_of_ae_restrict_of_subset hVΩ
        exact W1p.value_add_ae u v
      map_smul' c u := by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        apply MemLp.toLp_congr
        apply ae_restrict_of_ae_restrict_of_subset hVΩ
        exact W1p.value_smul_ae c u }
  refine ⟨L.mkContinuous C (fun u ↦ ?_), fun u ↦ (hm u).coeFn_toLp⟩
  -- This bound is for the anonymous linear map L before mkContinuous is constructed.
  -- Its function projection is the chosen toLp representative; exposing that projection
  -- lets the public norm_toLp law apply without unfolding the representative itself.
  change ‖(hm u).toLp (W1p.value u)‖ ≤ _
  rw [Lp.norm_toLp]
  simpa only [ENNReal.toReal_mul, ENNReal.coe_toReal, toReal_eNorm] using
    ENNReal.toReal_mono (by finiteness : C * ‖u‖ₑ ≠ ∞) (hC u)

/-! ### The interior of a domain -/

/-- *The interior Sobolev embedding.* If {lean}`V` has compact closure contained in the open set
$`\Omega`, $`1 \le p` and $`1/p^\star + 1/n = 1/p` with $`p^\star < \infty`, then restricting
$`u \in W^{1,p}(\Omega)` to {lean}`V` is a continuous linear map
$`W^{1,p}(\Omega) \to L^{p^\star}(V)`. Neither boundedness nor boundary regularity of $`\Omega` is
assumed. -/
theorem W1p.exists_sobolevEmbeddingL_of_isCompact_closure (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹) {V : Set E}
    (hVc : IsCompact (closure V)) (hVO : closure V ⊆ Omega) :
    letI := Fact.mk (one_le_of_inv_add_eq_inv hexp)
    ∃ S : W1p mu Omega p →L[ℝ] Lp ℝ pstar (mu.restrict V),
      ∀ u, S u =ᵐ[mu.restrict V] W1p.value u := by
  let _ := Fact.mk (one_le_of_inv_add_eq_inv hexp)
  obtain ⟨ψ, M, hψ, -, hone, -, hts, hM, hψM, hgM⟩ :=
    hVc.exists_contDiff_cutoff_with_bounds Omega.isOpen hVO
  -- Multiply by the cutoff and extend by zero to the whole space.
  let T := W1p.localizeL (μ := mu) (p := p) (le_top : Omega ≤ ⊤) ψ hψ hM (fun x _ => hψM x)
    (fun x _ => hgM x) (fun x hx => hts hx.2)
  have hle : mu.restrict V ≤ (1 : ℝ≥0∞) • mu.restrict ((⊤ : Opens E) : Set E) := by
    rw [one_smul]
    exact Measure.restrict_mono_set mu (by simp)
  refine ⟨(Lp.LpToLpOfMeasureLeSMul ENNReal.one_ne_top hle).comp
    ((W1p.sobolevEmbeddingTopL hpstar hexp).comp T), fun u => ?_⟩
  -- On the open set `W ⊇ V` where `ψ = 1`, the localized function is `u`.
  set W : Set E := interior (ψ ⁻¹' {1}) ∩ Omega
  have hVW : V ⊆ W := fun x hx => ⟨hone (subset_closure hx), hVO (subset_closure hx)⟩
  have hTW : W1p.value (T u) =ᵐ[mu.restrict W] W1p.value u := by
    have hW : MeasurableSet W := (isOpen_interior.inter Omega.isOpen).measurableSet
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (by simp)
        (W1p.value_localizeL_ae (μ := mu) (p := p) (le_top : Omega ≤ ⊤) hψ hM
          (fun x _ => hψM x) (fun x _ => hgM x) (fun x hx => hts hx.2) u),
      ae_restrict_mem hW] with x hx hxW
    have hψx : ψ x = 1 := interior_subset hxW.1
    rw [hx, indicator_of_mem hxW.2, hψx, one_smul]
  filter_upwards [Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.one_ne_top hle
      (W1p.sobolevEmbeddingTopL hpstar hexp (T u)),
    ae_restrict_of_ae_restrict_of_subset (by simp)
      (W1p.coeFn_sobolevEmbeddingTopL hpstar hexp (T u)),
    ae_restrict_of_ae_restrict_of_subset hVW hTW] with x h1 h2 h3
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, h1, h2, h3]

omit [FiniteDimensional ℝ E] in
/-- *The interior Sobolev inequality.* If {lean}`V` has compact closure contained in the open set
$`\Omega`, $`1 \le p` and $`1/p^\star + 1/n = 1/p` with $`p^\star < \infty`, then for every
$`q \le p^\star` there is a constant $`C` with $`\|u\|_{L^q(V)} \le C \|u\|_{W^{1,p}(\Omega)}` for
all $`u \in W^{1,p}(\Omega)`. The full Sobolev norm is needed on the right: on a bounded $`\Omega`,
a nonzero constant has vanishing gradient. -/
theorem W1p.exists_eLpNorm_value_le_of_isCompact_closure (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹) {V : Set E}
    (hVc : IsCompact (closure V)) (hVO : closure V ⊆ Omega) {q : ℝ≥0∞} (hq : q ≤ pstar) :
    ∃ C : ℝ≥0, ∀ u : W1p mu Omega p,
      eLpNorm (W1p.value u) q (mu.restrict V) ≤ C * ‖u‖ₑ := by
  let _ := Fact.mk (one_le_of_inv_add_eq_inv hexp)
  by_cases hfin : FiniteDimensional ℝ E
  · obtain ⟨S, hS⟩ := W1p.exists_sobolevEmbeddingL_of_isCompact_closure (mu := mu)
      (Omega := Omega) (p := p) hpstar hexp hVc hVO
    exact W1p.exists_eLpNorm_value_le_of_ae_eq
      (measure_ne_top_of_subset subset_closure hVc.measure_lt_top.ne) hq S hS
  · -- Without finite dimension `finrank = 0`, so the exponent relation is impossible.
    rw [Module.finrank_of_infinite_dimensional hfin, Nat.cast_zero, ENNReal.inv_zero,
      add_top] at hexp
    have h1 : (1 : ℝ≥0∞) ≤ p := Fact.out
    simp [ENNReal.inv_eq_top.1 hexp.symm] at h1

omit [FiniteDimensional ℝ E] in
/-- *Interior integrability.* If {lean}`V` has compact closure contained in the open set $`\Omega`,
every $`u \in W^{1,p}(\Omega)` lies in $`L^q(V)` for every $`q \le p^\star`, where
$`1/p^\star + 1/n = 1/p` and $`p^\star < \infty`. -/
theorem W1p.memLp_value_of_isCompact_closure (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹) {V : Set E}
    (hVc : IsCompact (closure V)) (hVO : closure V ⊆ Omega) {q : ℝ≥0∞} (hq : q ≤ pstar)
    (u : W1p mu Omega p) : MemLp (W1p.value u) q (mu.restrict V) := by
  obtain ⟨C, hC⟩ := W1p.exists_eLpNorm_value_le_of_isCompact_closure (mu := mu) hpstar hexp
    hVc hVO hq
  have hfin : C * ‖u‖ₑ < ∞ := by finiteness
  have : IsFiniteMeasure (mu.restrict V) :=
    isFiniteMeasure_restrict.2 (measure_ne_top_of_subset subset_closure hVc.measure_lt_top.ne)
  exact memLp_iff_eLpNorm_of_isFiniteMeasure.2 ((hC u).trans_lt hfin)

end TauCeti

public noncomputable section

namespace TauCeti

open MeasureTheory Metric Set TopologicalSpace Module
open scoped ENNReal NNReal Gradient Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}
  {q s : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

omit [Nontrivial E] in
/-- Interior Sobolev embedding with any finite subcritical gain, including when the source
exponent equals or exceeds the dimension. -/
theorem W1p.exists_eLpNorm_value_le_of_subcritical_gain
    (hqs : q ≤ s) (hgap : (q : ℝ)⁻¹ - (s : ℝ)⁻¹ < (finrank ℝ E : ℝ)⁻¹)
    {V : Set E} (hVc : IsCompact (closure V)) (hVΩ : closure V ⊆ Ω) :
    ∃ C : ℝ≥0, ∀ u : W1p μ Ω (q : ℝ≥0∞),
      eLpNorm (W1p.value u) s (μ.restrict V) ≤ C * ‖u‖ₑ := by
  obtain ⟨U, hUf, hVU, T, hTrep⟩ :=
    W1p.exists_zeroBoundaryLocalization (μ := μ) (Ω := Ω) (p := (q : ℝ≥0∞))
      ENNReal.coe_ne_top hVc hVΩ
  let δ : ℝ := (q : ℝ)⁻¹ - (s : ℝ)⁻¹
  let A : ℝ≥0∞ := ENNReal.ofReal ((finrank ℝ E : ℝ)⁻¹ *
    μ.real (ball 0 1) ^ (-(finrank ℝ E : ℝ)⁻¹) *
    ((1 - δ) / ((finrank ℝ E : ℝ)⁻¹ - δ)) ^ (1 - δ)) *
    μ U ^ ((finrank ℝ E : ℝ)⁻¹ - δ)
  have hAf : A ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.2 hgap.le) hUf)
  refine ⟨(A * ‖T‖ₑ).toNNReal, fun u ↦ ?_⟩
  rw [ENNReal.coe_toNNReal (ENNReal.mul_ne_top hAf (by finiteness))]
  calc
    _ = eLpNorm (W1p.value (T u).val) s (μ.restrict V) := eLpNorm_congr_ae (hTrep u).symm
    _ ≤ eLpNorm (W1p.value (T u).val) s (μ.restrict U) :=
      eLpNorm_mono_measure _ (Measure.restrict_mono_set μ hVU)
    _ ≤ A * ‖W1p.gradient (T u).val‖ₑ := by
      exact W1p.eLpNorm_value_le_mul_measure_rpow_mul_enorm_gradient_of_lt
        hUf (by exact_mod_cast hqs)
        (by simp) hgap (T u).property
    _ ≤ A * ‖T u‖ₑ := by
      gcongr
      exact W1p.enorm_gradient_le (T u).val
    _ ≤ A * (‖T‖ₑ * ‖u‖ₑ) := by gcongr; exact T.le_opENorm u
    _ = _ := (mul_assoc _ _ _).symm

omit [Nontrivial E] in
/-- *The interior Sobolev inequality for every admissible gain.* If {lean}`V` has compact closure
contained in the open set {lean}`Ω`, $`1 \le q \le s < \infty` and $`1/q - 1/s \le 1/n`, there is a
constant $`C` with $`\|u\|_{L^s(V)} \le C \|u\|_{W^{1,q}(\Omega)}` for all $`u \in W^{1,q}(\Omega)`.
This joins the strict gain of {name}`TauCeti.W1p.exists_eLpNorm_value_le_of_subcritical_gain` and
the critical exponent $`1/s = 1/q - 1/n` of
{name}`TauCeti.W1p.exists_eLpNorm_value_le_of_isCompact_closure`. -/
theorem W1p.exists_eLpNorm_value_le_of_inv_sub_inv_le
    (hqs : q ≤ s) (hgap : (q : ℝ)⁻¹ - (s : ℝ)⁻¹ ≤ (finrank ℝ E : ℝ)⁻¹)
    {V : Set E} (hVc : IsCompact (closure V)) (hVΩ : closure V ⊆ Ω) :
    ∃ C : ℝ≥0, ∀ u : W1p μ Ω (q : ℝ≥0∞),
      eLpNorm (W1p.value u) s (μ.restrict V) ≤ C * ‖u‖ₑ := by
  rcases hqs.eq_or_lt with rfl | hqs'
  · refine ⟨1, fun u ↦ ?_⟩
    rw [ENNReal.coe_one, one_mul]
    calc eLpNorm (W1p.value u) q (μ.restrict V)
        ≤ ‖W1p.value u‖ₑ := (eLpNorm_mono_measure _
          (Measure.restrict_mono_set μ (subset_closure.trans hVΩ))).trans_eq (Lp.eNorm_def _).symm
      _ ≤ ‖u‖ₑ := W1p.enorm_value_le u
  rcases hgap.lt_or_eq with hlt | heq
  · exact W1p.exists_eLpNorm_value_le_of_subcritical_gain hqs hlt hVc hVΩ
  have hq : (1 : ℝ≥0) ≤ q := by exact_mod_cast (Fact.out : (1 : ℝ≥0∞) ≤ q)
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq).ne'
  have hs0 : s ≠ 0 := (hq0.bot_lt.trans hqs').ne'
  have hn : (finrank ℝ E : ℝ≥0) ≠ 0 := by
    intro h
    have : (s : ℝ)⁻¹ < (q : ℝ)⁻¹ :=
      inv_strictAnti₀ (NNReal.coe_pos.2 hq0.bot_lt) (by exact_mod_cast hqs')
    rw [← NNReal.coe_natCast, h, NNReal.coe_zero, inv_zero] at heq
    linarith
  have h : s⁻¹ + (finrank ℝ E : ℝ≥0)⁻¹ = q⁻¹ := NNReal.coe_injective (by push_cast; linarith)
  have hexp : (s : ℝ≥0∞)⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = (q : ℝ≥0∞)⁻¹ := by
    rw [← ENNReal.coe_natCast, ← ENNReal.coe_inv hs0, ← ENNReal.coe_inv hn,
      ← ENNReal.coe_inv hq0, ← h, ENNReal.coe_add]
  exact W1p.exists_eLpNorm_value_le_of_isCompact_closure ENNReal.coe_ne_top hexp hVc hVΩ le_rfl

omit [Nontrivial E] in
/-- A bounded linear interior Sobolev inclusion for every finite subcritical gain. -/
theorem W1p.exists_sobolevEmbeddingL_of_subcritical_gain [Fact (1 ≤ (s : ℝ≥0∞))]
    (hqs : q ≤ s) (hgap : (q : ℝ)⁻¹ - (s : ℝ)⁻¹ < (finrank ℝ E : ℝ)⁻¹)
    {V : Set E} (hVc : IsCompact (closure V)) (hVΩ : closure V ⊆ Ω) :
    ∃ S : W1p μ Ω (q : ℝ≥0∞) →L[ℝ] Lp ℝ (s : ℝ≥0∞) (μ.restrict V),
      ∀ u, S u =ᵐ[μ.restrict V] W1p.value u :=
  W1p.exists_lpEmbeddingL_of_eLpNorm_value_le (subset_closure.trans hVΩ)
    (W1p.exists_eLpNorm_value_le_of_subcritical_gain hqs hgap hVc hVΩ)

omit [Nontrivial E] in
/-- A bounded linear interior Sobolev inclusion whenever $`q \le s < \infty` and
$`1/q - 1/s \le 1/n`, including the critical exponent. -/
theorem W1p.exists_sobolevEmbeddingL_of_inv_sub_inv_le [Fact (1 ≤ (s : ℝ≥0∞))]
    (hqs : q ≤ s) (hgap : (q : ℝ)⁻¹ - (s : ℝ)⁻¹ ≤ (finrank ℝ E : ℝ)⁻¹)
    {V : Set E} (hVc : IsCompact (closure V)) (hVΩ : closure V ⊆ Ω) :
    ∃ S : W1p μ Ω (q : ℝ≥0∞) →L[ℝ] Lp ℝ (s : ℝ≥0∞) (μ.restrict V),
      ∀ u, S u =ᵐ[μ.restrict V] W1p.value u :=
  W1p.exists_lpEmbeddingL_of_eLpNorm_value_le (subset_closure.trans hVΩ)
    (W1p.exists_eLpNorm_value_le_of_inv_sub_inv_le hqs hgap hVc hVΩ)

omit [Nontrivial E] in
/-- The supercritical interior inclusion into $`L^{\infty}` is bounded and preserves the Sobolev
value. -/
theorem W1p.exists_lpInftyEmbeddingL_of_isCompact_closure
    (hq : (finrank ℝ E : ℝ≥0) < q) {V : Set E}
    (hVc : IsCompact (closure V)) (hVΩ : closure V ⊆ Ω) :
    ∃ S : W1p μ Ω (q : ℝ≥0∞) →L[ℝ] Lp ℝ ∞ (μ.restrict V),
      ∀ u, S u =ᵐ[μ.restrict V] W1p.value u := by
  obtain ⟨U, -, hVU, T, hT⟩ :=
    W1p.exists_zeroBoundaryLocalization (μ := μ) (Ω := Ω) (p := (q : ℝ≥0∞))
      ENNReal.coe_ne_top hVc hVΩ
  let Z : W1p μ Ω (q : ℝ≥0∞) →L[ℝ] W1p μ ⊤ (q : ℝ≥0∞) :=
    (w1p0Submodule μ ⊤ (q : ℝ≥0∞)).toSubmodule.subtypeL.comp
      ((W1p0.extendByZeroL le_top).comp T)
  let H := (W1p.morreyEmbedding (mu := μ) hq).comp Z
  have hH (u : W1p μ Ω (q : ℝ≥0∞)) :
      H u =ᵐ[μ.restrict V] W1p.value u := by
    have hz := coeFn_extendByZeroLpₗᵢ ℝ U.isOpen.nullMeasurableSet
      (show (U : Set E) ⊆ ((⊤ : Opens E) : Set E) from subset_univ _)
      (W1p.value (T u).val)
    rw [← W1p0.value_extendByZeroL (le_top : U ≤ ⊤)] at hz
    have hmor := ae_restrict_of_ae (s := V) (W1p.value_ae_eq_morreyEmbedding hq (Z u))
    have hmem : ∀ᵐ x ∂μ.restrict V, x ∈ U :=
      ae_restrict_of_ae_restrict_of_subset hVU (ae_restrict_mem U.isOpen.measurableSet)
    filter_upwards [hmor, ae_restrict_of_ae_restrict_of_subset (subset_univ V) hz,
      hT u, hmem] with x hm he ht hx
    simp only [H, ContinuousLinearMap.comp_apply]
    rw [← hm]
    simp only [Z, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply]
    rw [he, indicator_of_mem hx, ht]
  apply W1p.exists_lpEmbeddingL_of_eLpNorm_value_le (subset_closure.trans hVΩ)
  refine ⟨‖H‖₊, fun u ↦ ?_⟩
  rw [← eLpNorm_congr_ae (hH u)]
  calc
    _ ≤ ‖(H u).toBoundedContinuousFunction‖ₑ := by
      have hb := eLpNorm_le_of_ae_bound (p := ∞) (μ := μ.restrict V)
        (H u).toBoundedContinuousFunction.continuous.aestronglyMeasurable
        (.of_forall fun x ↦ (H u).toBoundedContinuousFunction.norm_coe_le_norm x)
      have he : ((H u).toBoundedContinuousFunction : E → ℝ) = H u := by
        funext x
        exact HolderSpace.toBoundedContinuousFunction_apply _ _
      rw [he] at hb
      simpa only [ENNReal.toReal_top, inv_zero, ENNReal.rpow_zero, one_mul, ofReal_norm] using hb
    _ ≤ ‖H u‖ₑ := by
      rw [← ofReal_norm, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (HolderSpace.norm_toBoundedContinuousFunction_le (H u))
    _ ≤ _ := H.le_opENorm u

section FinrankLE

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

omit [Nontrivial E] in
/-- *Interior integrability at and above the dimension.* If $`n \le p \le \infty`, where $`n` is the
dimension, and {lean}`V` has compact closure contained in the open set {lean}`Ω`, every
$`u \in W^{1,p}(\Omega)` lies in $`L^r(V)` for every finite {lean}`r`. -/
theorem W1p.memLp_value_of_isCompact_closure_of_finrank_le (hp : (finrank ℝ E : ℝ≥0∞) ≤ p)
    {V : Set E} (hVc : IsCompact (closure V)) (hVΩ : closure V ⊆ Ω) (r : ℝ≥0)
    (u : W1p μ Ω p) : MemLp (W1p.value u) r (μ.restrict V) := by
  have : IsFiniteMeasure (μ.restrict V) :=
    isFiniteMeasure_restrict.2 (measure_ne_top_of_subset subset_closure hVc.measure_lt_top.ne)
  rcases subsingleton_or_nontrivial E with hE | hE
  · -- On a trivial space every function is constant.
    rw [show (W1p.value u : E → ℝ) = fun _ => W1p.value u 0 from
      funext fun x => congrArg _ (Subsingleton.elim x 0)]
    exact memLp_const _
  rcases eq_or_ne p ∞ with rfl | hptop
  · -- For `p = ∞` the value is bounded, hence in every `L^r(V)`.
    exact ((Lp.memLp (W1p.value u)).mono_measure
      (Measure.restrict_mono (subset_closure.trans hVΩ) le_rfl)).mono_exponent le_top
  lift p to ℝ≥0 using hptop
  -- The borderline embedding into `L^m(V)`, `m = max p r`, then Hölder's inequality on `V`.
  set m := max p r
  have hp1 : (1 : ℝ≥0) ≤ p := by exact_mod_cast (Fact.out : (1 : ℝ≥0∞) ≤ p)
  have hn : (0 : ℝ) < finrank ℝ E := by exact_mod_cast finrank_pos
  have hgap : (p : ℝ)⁻¹ - (m : ℝ)⁻¹ < (finrank ℝ E : ℝ)⁻¹ := by
    have hm : (0 : ℝ) < m := lt_of_lt_of_le (by exact_mod_cast zero_lt_one.trans_le hp1)
      (by exact_mod_cast le_max_left p r)
    have hpn : (p : ℝ)⁻¹ ≤ (finrank ℝ E : ℝ)⁻¹ := inv_anti₀ hn (by exact_mod_cast hp)
    linarith [inv_pos.2 hm]
  obtain ⟨C, hC⟩ := W1p.exists_eLpNorm_value_le_of_subcritical_gain (μ := μ) (le_max_left p r)
    hgap hVc hVΩ
  exact (memLp_iff_eLpNorm_of_isFiniteMeasure.2
    ((hC u).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top eNorm_lt_top))
    : MemLp _ m _).mono_exponent (by exact_mod_cast le_max_right p r)

end FinrankLE

end TauCeti
