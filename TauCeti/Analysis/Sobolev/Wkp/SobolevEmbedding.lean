/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Wkp.Embedding
public import TauCeti.Analysis.Sobolev.Wkp.Extension
import TauCeti.Analysis.Calculus.IteratedFDeriv.Lp
import TauCeti.Analysis.FunctionalSpaces.SobolevInequality
import TauCeti.Analysis.Sobolev.Wkp.Density
import TauCeti.MeasureTheory.Function.Lp.Integral.Functional
import scripts.DocRoles

set_option doc.verso true

/-!
# Higher-order Sobolev embeddings on the whole space and with zero boundary values

Let $`E` be a real inner product space of dimension $`n`, with an additive Haar measure $`\mu`, let
$`1 \le p` and let $`p^\star` be the Sobolev conjugate, $`1/p^\star + 1/n = 1/p`, with
$`p^\star < \infty`. Every derivative of order at most $`k` of a function in $`W^{k+1,p}` lies in
$`W^{1,p}`, so a first-order embedding $`W^{1,p} \to L^{p^\star}` gives one of order $`k + 1`,
$`W^{k+1,p} \to W^{k,p^\star}` ({name}`TauCeti.Wkp.exists_sobolevEmbeddingL_of_ae_eq`). This file
supplies it in the two settings where no boundary regularity is needed, with constants that do not
depend on the domain.

* *The whole space.* The first-order embedding is {name}`TauCeti.W1p.sobolevEmbeddingTopL`, so
  inclusion is a continuous linear map $`W^{k+1,p}(E) \to W^{k,p^\star}(E)`
  ({forward}`TauCeti.Wkp.exists_sobolevEmbeddingL_top`).
* *Zero boundary values.* On an arbitrary open set $`\Omega`, extension by zero
  ({name}`TauCeti.Wkp0.extendByZeroₗᵢ`) carries $`W^{k+1,p}_0(\Omega)` isometrically into
  $`W^{k+1,p}_0(E) = W^{k+1,p}(E)`, and restriction back to $`\Omega` carries the whole-space
  embedding to a continuous linear map $`W^{k+1,p}_0(\Omega) \to W^{k,p^\star}_0(\Omega)`, whose
  norm is bounded by a constant independent of $`\Omega`
  ({forward}`TauCeti.Wkp0.exists_sobolevEmbeddingL`). Its image has zero boundary values because it
  sends test functions to themselves.

Composing these maps $`m` times reaches the exponent $`q` with $`1/q = 1/p - m/n`. At that exponent
the full Sobolev norm is not needed: for every open $`\Omega` and every $`u \in W^{m,p}_0(\Omega)`,
$`m \ge 1`,

$`\|u\|_{L^q(\Omega)} \le C \|D^m u\|_{L^p(\Omega)}`,

with $`C` depending only on $`\mu`, $`p` and $`m`
({forward}`TauCeti.Wkp.exists_eLpNorm_value_le_mul_enorm_iteratedGradient_of_mem_wkp0Submodule`).
This is the classical homogeneous inequality for test functions,
{name}`TauCeti.exists_eLpNorm_iteratedFDeriv_le_mul_of_inv_eq`, passed to the closure of the test
functions. Passing to the closure does not need an embedding into $`L^q(\Omega)` to be established
first: the right-hand side is continuous on $`W^{m,p}(\Omega)`, and $`\|\cdot\|_{L^q(\Omega)}` is
lower semicontinuous along convergence in $`L^p(\Omega)`
({name}`TauCeti.lowerSemicontinuous_eLpNorm_Lp`), so the inequality defines a closed set. On the
whole space every function has zero boundary values, so the inequality holds on all of $`W^{m,p}(E)`
({forward}`TauCeti.Wkp.exists_eLpNorm_value_le_mul_enorm_iteratedGradient_top`).

The zero boundary condition cannot be dropped: on a bounded $`\Omega` a nonzero constant lies in
every $`W^{m,p}(\Omega)` and has vanishing derivatives.

## Main declarations

* {forward}`TauCeti.Wkp.exists_sobolevEmbeddingL_top`: the embedding
  (a continuous $`\mathbb{R}`-linear map from $`W^{k+1,p}(E)` to $`W^{k,p^\star}(E)`).
* {forward}`TauCeti.Wkp0.exists_sobolevEmbeddingL`: the embeddings (continuous $`\mathbb{R}`-linear
  maps from $`W^{k+1,p}_0(\Omega)` to $`W^{k,p^\star}_0(\Omega)`), bounded uniformly in $`\Omega`.
* {forward}`TauCeti.Wkp.exists_eLpNorm_value_le_mul_enorm_iteratedGradient_of_mem_wkp0Submodule`:
  the higher-order Gagliardo–Nirenberg–Sobolev inequality
  $`\|u\|_{L^q(\Omega)} \le C \|D^m u\|_{L^p(\Omega)}` on $`W^{m,p}_0(\Omega)`, uniformly in
  $`\Omega`, and {forward}`TauCeti.Wkp.memLp_value_of_mem_wkp0Submodule`, the resulting
  integrability.
* {forward}`TauCeti.Wkp.exists_eLpNorm_value_le_mul_enorm_iteratedGradient_top`: the same inequality
  on $`W^{m,p}(E)`.

## References

* L. C. Evans, _Partial Differential Equations_, 2nd ed., §5.6.3, Theorem 6 (i).
* R. A. Adams, J. J. F. Fournier, _Sobolev Spaces_, 2nd ed., Theorem 4.12, Part I, Case B.
-/

public section

noncomputable section

open MeasureTheory Module Set TopologicalSpace
open scoped ENNReal NNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-! ### The embedding of order $`k + 1` -/

section Embedding

variable {p pstar : ℝ≥0∞} [Fact (1 ≤ p)]

/-- *Higher-order Sobolev embedding on the whole space.* If $`1 \le p` and $`1/p^\star + 1/n = 1/p`
with $`p^\star < \infty`, where $`n` is the dimension of {lean}`E`, then for every {lean}`k`
inclusion is a continuous linear map $`W^{k+1,p}(E) \to W^{k,p^\star}(E)`, preserving the value and
hence, by uniqueness of weak derivatives, every weak derivative of order at most {lean}`k`. -/
theorem Wkp.exists_sobolevEmbeddingL_top (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹) (k : ℕ) :
    letI := Fact.mk (one_le_of_inv_add_eq_inv hexp)
    ∃ T : Wkp μ ⊤ p (k + 1) →L[ℝ] Wkp μ ⊤ pstar k,
      ∀ u, Wkp.value k (T u) =ᵐ[μ] Wkp.value (k + 1) u := by
  let _ := Fact.mk (one_le_of_inv_add_eq_inv hexp)
  simpa only [Opens.coe_top, Measure.restrict_univ] using
    Wkp.exists_sobolevEmbeddingL_of_ae_eq le_rfl (W1p.sobolevEmbeddingTopL hpstar hexp)
      (W1p.coeFn_sobolevEmbeddingTopL hpstar hexp) k

/-- *Higher-order Sobolev embedding with zero boundary values.* If $`1 \le p` and
$`1/p^\star + 1/n = 1/p` with $`p^\star < \infty`, where $`n` is the dimension of {lean}`E`, then
for every {lean}`k` there is a constant $`C` such that on every open set $`\Omega` inclusion is a
continuous linear map $`W^{k+1,p}_0(\Omega) \to W^{k,p^\star}_0(\Omega)` of norm at most $`C`,
preserving the value. No boundedness or boundary regularity of $`\Omega` is assumed, and $`C` does
not depend on $`\Omega`. -/
theorem Wkp0.exists_sobolevEmbeddingL (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹) (k : ℕ) :
    letI := Fact.mk (one_le_of_inv_add_eq_inv hexp)
    ∃ C : ℝ≥0, ∀ Ω : Opens E, ∃ T : Wkp0 μ Ω p (k + 1) →L[ℝ] Wkp0 μ Ω pstar k, ‖T‖ ≤ C ∧
      ∀ u, Wkp.value k (T u : Wkp μ Ω pstar k) =ᵐ[μ.restrict Ω]
        Wkp.value (k + 1) (u : Wkp μ Ω p (k + 1)) := by
  let _ := Fact.mk (one_le_of_inv_add_eq_inv hexp)
  obtain ⟨T₀, hT₀⟩ := Wkp.exists_sobolevEmbeddingL_top (μ := μ) hpstar hexp k
  refine ⟨‖T₀‖₊, fun Ω ↦ ?_⟩
  -- Extend by zero to `E`, embed there, and restrict back to `Ω`.
  let A : Wkp0 μ Ω p (k + 1) →L[ℝ] Wkp μ ⊤ p (k + 1) :=
    (wkp0Submodule μ ⊤ p (k + 1)).toSubmodule.subtypeL.comp
      (Wkp0.extendByZeroₗᵢ (le_top : Ω ≤ ⊤) (k + 1)).toContinuousLinearMap
  let B : Wkp0 μ Ω p (k + 1) →L[ℝ] Wkp μ Ω pstar k :=
    (Wkp.restrictL (le_top : Ω ≤ ⊤) k).comp (T₀.comp A)
  have hB (u : Wkp0 μ Ω p (k + 1)) :
      Wkp.value k (B u) =ᵐ[μ.restrict Ω] Wkp.value (k + 1) (u : Wkp μ Ω p (k + 1)) := by
    have hA : Wkp.value (k + 1) (A u) =ᵐ[μ.restrict Ω] Wkp.value (k + 1) (u : Wkp μ Ω p (k + 1)) :=
      (Wkp0.value_extendByZeroₗᵢ (le_top : Ω ≤ ⊤) (k + 1) u).symm ▸
        coeFn_extendByZeroLpₗᵢ_restrict ℝ Ω.isOpen.nullMeasurableSet _ _
    filter_upwards [Wkp.value_restrictL_ae (le_top : Ω ≤ ⊤) k (T₀ (A u)),
      ae_restrict_of_ae (s := (Ω : Set E)) (hT₀ (A u)), hA] with x h₁ h₂ h₃
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, h₁, h₂, h₃]
  -- A test function is sent to itself, so the image has zero boundary values.
  have hmem (u : Wkp0 μ Ω p (k + 1)) : B u ∈ wkp0Submodule μ Ω pstar k := by
    refine (Wkp0.denseRange_ofTestFunctionₗ (k + 1)).induction_on u
      ((wkp0Submodule μ Ω pstar k).isClosed.preimage B.continuous) fun φ ↦ ?_
    have hφ : B (Wkp0.ofTestFunctionₗ (k + 1) φ) = Wkp.ofTestFunctionₗ k φ := by
      refine Wkp.ext k (Lp.ext ?_)
      filter_upwards [hB (Wkp0.ofTestFunctionₗ (k + 1) φ),
        Wkp.value_ofTestFunctionₗ_ae (mu := μ) (p := p) (k + 1) φ,
        Wkp.value_ofTestFunctionₗ_ae (mu := μ) (p := pstar) k φ] with x h₁ h₂ h₃
      rw [Wkp0.coe_ofTestFunctionₗ] at h₁
      rw [h₁, h₂, h₃]
    rw [hφ]
    exact Wkp.ofTestFunctionₗ_mem_wkp0Submodule k φ
  refine ⟨B.codRestrict _ hmem, ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_,
    hB⟩
  rw [← Submodule.norm_coe, ContinuousLinearMap.coe_codRestrict_apply, coe_nnNorm]
  calc ‖B u‖ ≤ ‖T₀ (A u)‖ := Wkp.norm_restrictL_le _ k _
    _ ≤ ‖T₀‖ * ‖A u‖ := T₀.le_opNorm _
    _ = ‖T₀‖ * ‖u‖ := by
      rw [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, Submodule.norm_coe,
        LinearIsometry.coe_toContinuousLinearMap, LinearIsometry.norm_map]

end Embedding

/-! ### The homogeneous inequality at the Sobolev exponent -/

section Homogeneous

variable {p q : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]

/-- *The higher-order Gagliardo–Nirenberg–Sobolev inequality with zero boundary values.* Let
{lean}`E` have dimension $`n > 0`, let $`1 \le p < \infty` and let $`1/q = 1/p - (m + 1)/n`. There
is a constant $`C`, depending only on {lean}`μ`, {lean}`p` and {lean}`m`, such that for every open
set $`\Omega` and every $`u \in W^{m+1,p}_0(\Omega)`,

$`\|u\|_{L^q(\Omega)} \le C \|D^{m+1} u\|_{L^p(\Omega)}`.

Only the highest derivative appears on the right, and $`\Omega` need not be bounded. The statement
has content only when $`(m + 1) p < n`: when $`(m + 1) p = n` the relation gives $`q = 0` in
$`\mathbb{R}\ge0`, and the inequality is trivial. -/
theorem Wkp.exists_eLpNorm_value_le_mul_enorm_iteratedGradient_of_mem_wkp0Submodule
    (hn : 0 < finrank ℝ E) (m : ℕ)
    (hq : (q : ℝ)⁻¹ = (p : ℝ)⁻¹ - (m + 1 : ℕ) / finrank ℝ E) :
    ∃ C : ℝ≥0, ∀ (Ω : Opens E) (u : Wkp μ Ω p (m + 1)), u ∈ wkp0Submodule μ Ω p (m + 1) →
      eLpNorm (Wkp.value (m + 1) u : E → ℝ) q (μ.restrict Ω) ≤
        C * ‖Wkp.iteratedGradient m u‖ₑ := by
  have hp : (1 : ℝ≥0) ≤ p := by exact_mod_cast (Fact.out : (1 : ℝ≥0∞) ≤ p)
  obtain ⟨C, hC⟩ := exists_eLpNorm_iteratedFDeriv_le_mul_of_inv_eq μ (F := ℝ) hp hn 0 (m + 1) hq
  refine ⟨C, fun Ω u hu ↦ ?_⟩
  have hΦ : Continuous fun v : Wkp μ Ω p (m + 1) ↦ (C : ℝ≥0∞) * ‖Wkp.iteratedGradient m v‖ₑ :=
    (ENNReal.continuous_const_mul ENNReal.coe_ne_top).comp
      ((Wkp.iteratedGradientL (mu := μ) (Omega := Ω) (p := p) m).continuous.eNorm.congr
        fun v ↦ by rw [Wkp.iteratedGradientL_apply])
  -- The `L^q(Ω)` norm is lower semicontinuous along convergence of the values in `L^p(Ω)`, so the
  -- estimate defines a closed set.
  have hclosed : IsClosed {v : Wkp μ Ω p (m + 1) |
      eLpNorm (Wkp.value (m + 1) v : E → ℝ) q (μ.restrict Ω) ≤
        C * ‖Wkp.iteratedGradient m v‖ₑ} := by
    have hvalue : Continuous fun v : Wkp μ Ω p (m + 1) ↦ Wkp.value (m + 1) v :=
      (Wkp.valueL (m + 1)).continuous.congr fun v ↦ Wkp.valueL_apply (m + 1) v
    simpa only [preimage_ofPred_eq, Function.comp_apply, id_eq] using
      (((lowerSemicontinuous_eLpNorm_Lp .rfl q).comp hvalue).isClosed_epigraph).preimage
        (continuous_id.prodMk hΦ)
  refine wkp0Submodule_subset_of_isClosed (m + 1) hclosed (fun φ ↦ ?_) hu
  -- For a test function this is the classical inequality on all of `E`.
  have hφ := hC φ (φ.contDiff.of_le (by simp)) φ.hasCompactSupport
  rw [eLpNorm_iteratedFDeriv_zero, zero_add] at hφ
  rw [mem_ofPred_eq, eLpNorm_congr_ae (Wkp.value_ofTestFunctionₗ_ae (m + 1) φ),
    Wkp.enorm_iteratedGradient_ofTestFunctionₗ]
  exact (eLpNorm_restrict_le _ _ _ _).trans hφ

/-- *Integrability at the Sobolev exponent with zero boundary values.* If {lean}`E` has dimension
$`n > 0`, $`1 \le p < \infty` and $`1/q = 1/p - (m + 1)/n`, then every $`u \in W^{m+1,p}_0(\Omega)`
lies in $`L^q(\Omega)`, on every open set {lean}`Ω`. The statement has content only when
$`(m + 1) p < n`: when $`(m + 1) p = n` the relation gives $`q = 0` in $`\mathbb{R}\ge0`, which
{lean}`hq0` excludes. -/
theorem Wkp.memLp_value_of_mem_wkp0Submodule (hn : 0 < finrank ℝ E) {Ω : Opens E} {m : ℕ}
    (hq0 : q ≠ 0)
    (hq : (q : ℝ)⁻¹ = (p : ℝ)⁻¹ - (m + 1 : ℕ) / finrank ℝ E) {u : Wkp μ Ω p (m + 1)}
    (hu : u ∈ wkp0Submodule μ Ω p (m + 1)) :
    MemLp (Wkp.value (m + 1) u : E → ℝ) q (μ.restrict Ω) := by
  obtain ⟨C, hC⟩ :=
    Wkp.exists_eLpNorm_value_le_mul_enorm_iteratedGradient_of_mem_wkp0Submodule (μ := μ) hn m hq
  exact (memLp_iff_eLpNorm_of_ne_zero (by exact_mod_cast hq0)).2
    ((hC Ω u hu).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top eNorm_lt_top))

/-- *The higher-order Gagliardo–Nirenberg–Sobolev inequality on the whole space.* If {lean}`E` has
dimension $`n > 0`, $`1 \le p < \infty` and $`1/q = 1/p - (m + 1)/n`, there is a constant $`C` with

$`\|u\|_{L^q(E)} \le C \|D^{m+1} u\|_{L^p(E)}`

for every $`u \in W^{m+1,p}(E)`. The statement has content only when $`(m + 1) p < n`: when
$`(m + 1) p = n` the relation gives $`q = 0` in $`\mathbb{R}\ge0`, and the inequality is trivial. -/
theorem Wkp.exists_eLpNorm_value_le_mul_enorm_iteratedGradient_top (hn : 0 < finrank ℝ E)
    (m : ℕ) (hq : (q : ℝ)⁻¹ = (p : ℝ)⁻¹ - (m + 1 : ℕ) / finrank ℝ E) :
    ∃ C : ℝ≥0, ∀ u : Wkp μ ⊤ p (m + 1),
      eLpNorm (Wkp.value (m + 1) u : E → ℝ) q μ ≤ C * ‖Wkp.iteratedGradient m u‖ₑ := by
  obtain ⟨C, hC⟩ :=
    Wkp.exists_eLpNorm_value_le_mul_enorm_iteratedGradient_of_mem_wkp0Submodule (μ := μ) hn m hq
  refine ⟨C, fun u ↦ ?_⟩
  have hμ : μ.restrict ((⊤ : Opens E) : Set E) = μ := by simp
  calc eLpNorm (Wkp.value (m + 1) u : E → ℝ) q μ
      = eLpNorm (Wkp.value (m + 1) u : E → ℝ) q (μ.restrict ((⊤ : Opens E) : Set E)) :=
        congrArg _ hμ.symm
    _ ≤ _ := hC ⊤ u (by simp [wkp0Submodule_top_eq_top ENNReal.coe_ne_top])

end Homogeneous

end TauCeti
