/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.SymbolQuantization
import TauCeti.Geometry.Manifold.MFDeriv.ModelChart.Frequency
import scripts.DocRoles

set_option doc.verso true

/-!
# The principal symbol of a sum of chart quantizations

Let $`M` be a manifold modelled on $`\mathbb{R}^n`, let $`e_i` be finitely many charts of its
maximal atlas with cutoffs $`\theta_i` and $`\varphi_i` on their targets, and let $`c_i` be
classical symbols of order $`m` on $`\mathbb{R}^n`. Operators built chart by chart, such as Seeley's
description $`\sum_i \theta_i \operatorname{Op}(c_i) \varphi_i` of the powers of a positive elliptic
operator, are sums $`\sum_i \operatorname{Op}_{e_i}(c_i)` of chart quantizations localized by
$`\theta_i` on the left and $`\varphi_i` on the right
({name}`OpenPartialHomeomorph.chartQuantization`). This file computes their principal symbols from
those of the $`c_i` when the cutoffs $`\varphi_i`, read on $`M`, add up to $`1`.

The principal symbol of $`\operatorname{Op}_{e_i}(c_i)` at $`(x, \xi)` is
$`\theta_i(e_i x) \varphi_i(e_i x) \sigma(c_i)(e_i x, \eta_i)`, where $`\eta_i` is the frequency
dual to $`\xi \circ (de_i)_x^{-1}`
({name}`OpenPartialHomeomorph.classicalPrincipalSymbol_chartQuantization`). So if
$`\theta_i(e_i x) \sigma(c_i)(e_i x, \eta_i) = z` in every chart at $`x` where $`\varphi_i` does not
vanish, the sum has principal symbol $`\sum_i \varphi_i(e_i x) z = z` at $`(x, \xi)`
({forward}`TauCeti.classicalPrincipalSymbol_sum_chartQuantization_of_forall_eq`).

The symbols $`c_i` produced by parametrix constructions are usually known only at large frequencies,
where they agree with homogeneous symbols. Principal symbols are positively homogeneous in the
covector ({name}`TauCeti.classicalPrincipalSymbol_smul_covector`), and scaling a nonzero covector
makes its frequencies in finitely many charts as large as we like
({name}`TauCeti.exists_pos_forall_lt_norm_toDual_symm_comp_inverse_mvfderiv_smul`). Hence it
suffices that the weighted chart principal symbols read a positively homogeneous function $`s` of
degree $`m` at frequencies of norm greater than some $`R`: then the sum has principal symbol $`s`
off the zero section ({forward}`TauCeti.classicalPrincipalSymbol_sum_chartQuantization_eq`).

## Main results

* {forward}`TauCeti.classicalPrincipalSymbol_sum_chartQuantization_of_forall_eq`: the principal
  symbol of $`\sum_i \operatorname{Op}_{e_i}(c_i)` at one covector.
* {forward}`TauCeti.classicalPrincipalSymbol_sum_chartQuantization_eq`: the principal symbol of
  $`\sum_i \operatorname{Op}_{e_i}(c_i)` from the chart principal symbols at large frequencies.

## References

* R. T. Seeley, _Complex powers of an elliptic operator_, in _Singular Integrals_, Proc. Sympos.
  Pure Math. *10*, Amer. Math. Soc., 1967, 288–307.
* L. Hörmander, _The Analysis of Linear Partial Differential Operators III_, §18.1 (principal
  symbols as functions on the cotangent bundle).
-/

public section

noncomputable section

open Filter
open scoped ContDiff Distributions Manifold

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] {m : ℝ} {ι : Type*} [Fintype ι]
  {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  {θ φ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}
  (hφ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (φ i) 1 x = 1) (c : ι → ClassicalSymbol n ℂ ℂ m)

include hφ

/-- *The principal symbol of a sum of chart quantizations at one covector.* Let the cutoffs
$`\varphi_i`, read on {lean}`M`, add up to $`1`. Suppose that in every chart $`e_i` whose source
contains {lean}`x` and where $`\varphi_i(e_i x) \ne 0`, the principal symbol of $`c_i` at the
frequency of {lean}`ξ`, weighted by $`\theta_i(e_i x)`, is {lean}`z`. Then the sum
$`\sum_i \operatorname{Op}_{e_i}(c_i)` of the chart quantizations localized by $`\theta_i` and
$`\varphi_i` has principal symbol {lean}`z` at $`(x, \xi)`. -/
theorem classicalPrincipalSymbol_sum_chartQuantization_of_forall_eq {x : M}
    {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ} {z : ℂ}
    (hc : ∀ i, x ∈ (e i).source → φ i (e i x) ≠ 0 →
      (θ i (e i x) : ℂ) * (c i).principal.coefficient (e i x,
        (InnerProductSpace.toDual ℝ (CoordinateSpace n)).symm
          (ξ.comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) (e i) x).inverse)) 1 = z) :
    classicalPrincipalSymbol m (∑ i, (e i).chartQuantization (he i) (θ i) (φ i) (c i)) x ξ = z := by
  -- The `i`-th chart contributes `φᵢ(eᵢ x) z`, and the `φᵢ` add up to `1`.
  have hterm (i : ι) :
      classicalPrincipalSymbol m ((e i).chartQuantization (he i) (θ i) (φ i) (c i)) x ξ =
        ((e i).cutoffPullback (he i) (φ i) 1 x : ℂ) * z := by
    by_cases hx : x ∈ (e i).source
    · rw [(e i).classicalPrincipalSymbol_chartQuantization (he i) _ _ _ hx,
        (e i).cutoffPullback_one_apply_of_mem (he i) _ hx]
      by_cases hφx : φ i (e i x) = 0
      · simp [hφx]
      rw [← hc i hx hφx]
      push_cast
      ring
    · rw [(e i).classicalPrincipalSymbol_chartQuantization_of_notMem (he i) _ _ _ hx,
        (e i).cutoffPullback_apply_of_notMem (he i) _ _ hx]
      simp
  rw [classicalPrincipalSymbol_sum _ (fun i _ ↦
      (e i).chartQuantization_mem_classicalPseudodifferentialOperators (he i) _ _ _) x ξ,
    Finset.sum_congr rfl fun i _ ↦ hterm i, ← Finset.sum_mul, ← Complex.ofReal_sum, hφ x,
    Complex.ofReal_one, one_mul]

/-- *The principal symbol of a sum of chart quantizations.* Let the cutoffs $`\varphi_i`, read on
{lean}`M`, add up to $`1`, and let {lean}`s` be a positively homogeneous function of degree
{lean}`m` on the nonzero covectors of {lean}`M`. Suppose that at frequencies of norm greater than
{lean}`R`, in every chart $`e_i` at a point {lean}`x` with $`\varphi_i(e_i x) \ne 0`, the principal
symbol of $`c_i`, weighted by $`\theta_i(e_i x)`, reads {lean}`s`. Then the sum
$`\sum_i \operatorname{Op}_{e_i}(c_i)` of the chart quantizations localized by $`\theta_i` and
$`\varphi_i` has principal symbol {lean}`s` at every nonzero covector. -/
theorem classicalPrincipalSymbol_sum_chartQuantization_eq
    {s : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → ℂ}
    (hs : ∀ x (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ), ξ ≠ 0 → ∀ t : ℝ, 0 < t →
      s x (t • ξ) = (t ^ m : ℝ) * s x ξ) {R : ℝ}
    (hc : ∀ i x (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ), x ∈ (e i).source →
      φ i (e i x) ≠ 0 → R < ‖(InnerProductSpace.toDual ℝ (CoordinateSpace n)).symm
        (ξ.comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) (e i) x).inverse)‖ →
      (θ i (e i x) : ℂ) * (c i).principal.coefficient (e i x,
        (InnerProductSpace.toDual ℝ (CoordinateSpace n)).symm
          (ξ.comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) (e i) x).inverse)) 1 = s x ξ)
    (x : M) {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ} (hξ : ξ ≠ 0) :
    classicalPrincipalSymbol m (∑ i, (e i).chartQuantization (he i) (θ i) (φ i) (c i)) x ξ =
      s x ξ := by
  -- Scale `ξ` by `t > 0` so that its frequencies in all charts at `x` exceed `R`; both sides are
  -- homogeneous of degree `m` in `ξ`.
  obtain ⟨t, ht, htR⟩ := exists_pos_forall_lt_norm_toDual_symm_comp_inverse_mvfderiv_smul
    (fun i ↦ IsManifold.maximalAtlas_subset_of_le (by simp) (he i)) hξ R
  have h := classicalPrincipalSymbol_sum_chartQuantization_of_forall_eq he hφ c
    fun i hx hφx ↦ hc i x (t • ξ) hx hφx (htR i hx)
  rw [classicalPrincipalSymbol_smul_covector x ξ ht, hs x ξ hξ t ht] at h
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (Real.rpow_pos_of_pos ht m).ne') h

end TauCeti
