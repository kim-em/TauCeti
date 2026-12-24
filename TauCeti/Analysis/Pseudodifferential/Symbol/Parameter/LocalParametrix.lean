/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Symbol.Parameter.Differential
public import TauCeti.Analysis.Pseudodifferential.Symbol.Parameter.OperatorParametrix
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Pseudodifferential.Symbol.Differential
import scripts.DocRoles

set_option doc.verso true

/-!
# The local right parametrix of an operator of Laplace type minus a spectral parameter

Let $`P = \sum_{i \in s} b_i(x) \partial^{v_i}` be a differential operator of order $`2` on
$`\mathbb{R}^n` with smooth coefficients, of Laplace type on an open set $`U` only: at every
$`x \in U` its principal symbol is $`q(x, \xi) \cdot id` with $`q(x, \xi) \ge \mu \|\xi\|^2` and
$`\mu > 0`. This is how an operator of Laplace type on a manifold reads in a chart, once its
coefficients, defined on the chart target, are extended smoothly to $`\mathbb{R}^n` (for example
after multiplying them by a cutoff): ellipticity holds with a uniform constant only on compact
subsets of the chart target. The parameter-dependent calculus needs more: the right parametrix
$`B_n(z)` of $`P - z` ({name}`TauCeti.ParameterSymbol.rightParametrix`) is defined for a symbol
elliptic with parameter at every position, and
{name}`TauCeti.ParameterSymbol.exists_isElliptic_ofDifferentialSymbol_sub_spectralParameter` gives
that ellipticity only when the principal symbol is positive at every $`x \in \mathbb{R}^n` and the
coefficients of order at most $`1` are bounded on $`\mathbb{R}^n`.

This file removes those global hypotheses near a compact set $`K \subseteq U`. Let $`\chi` be a
smooth cutoff with values in $`[0, 1]`, equal to $`1` near $`K` and compactly supported in $`U`. The
operator

$`P_{\chi} = \chi P - (1 - \chi) \Delta`,

the blend of $`P` with the flat Laplacian $`-\Delta = -\sum_j \partial_j^2`, has principal symbol
$`(\chi q + (1 - \chi) \|\xi\|^2) \cdot id \ge \min(\mu, 1) \|\xi\|^2` at every position and lower
order coefficients $`\chi b_i` bounded on $`\mathbb{R}^n`, and it agrees with $`P` near $`K`
({forward}`TauCeti.ParameterSymbol.exists_differentialSymbol_eq_smul_of_laplaceType`). So for every
$`c < 1` there is $`R` such that on every open set $`\Lambda` of spectral parameters with
$`\operatorname{Re} z \le c \|z\|` and $`R \le \|z\|` the symbol $`a` of $`P_{\chi} - z` is elliptic
with parameter, is a polynomial of degree $`2` in the frequency, equals the symbol $`p(x, \xi) - z`
of $`P - z` near $`K`, and quantizes to $`P - z` on Schwartz functions supported in $`K`
({forward}`TauCeti.ParameterSymbol.exists_isElliptic_eq_sub_spectralParameter_of_laplaceType`).

The right parametrix of $`a` then inverts $`P - z` near $`K` up to a remainder of order $`-N`
bounded uniformly in $`z`: for cutoffs $`\varphi`, $`\psi` with $`\psi` compactly supported in $`U`
and equal to $`1` near the support of $`\varphi`, there are symbols $`T(z)` of order $`-N`,
vanishing outside the support of $`\psi`, with every seminorm bounded uniformly in $`z \in \Lambda`,
such that for every Schwartz function $`u`

$`(P - z) (\psi \cdot \operatorname{Op}(B_n(z)) (\varphi \cdot u)) = \varphi \cdot u + \operatorname{Op}(T(z)) u`

({forward (full := TauCeti.ParameterSymbol.exists_quantizeSchwartzValue_rightParametrix_eq_add_of_laplaceType)}`ParameterSymbol.exists_quantizeSchwartzValue_rightParametrix_eq_add_of_laplaceType`),
and the operators $`\operatorname{Op}(T(z)) : H^s \to H^{s + N}` are bounded uniformly in
$`z \in \Lambda`
({forward (full := TauCeti.ParameterSymbol.exists_norm_quantizeSobolev_le_and_rightParametrix_eq_add_of_laplaceType)}`ParameterSymbol.exists_norm_quantizeSobolev_le_and_rightParametrix_eq_add_of_laplaceType`).
These identities only involve $`P` near the support of $`\psi`: the Laplace-type hypothesis is
needed only on $`U`, while the coefficients must be smooth on all of $`\mathbb{R}^n`. So they apply
to the reading of an operator of Laplace type on a manifold in each chart of a finite atlas, with
its coefficients extended smoothly to $`\mathbb{R}^n` and $`\varphi` running over a partition of
unity subordinate to the atlas. Summed over such an atlas, they give a right parametrix of the
operator minus $`z` with a remainder bounded uniformly in $`z`, the input to the comparison of the
resolvent with the parametrix in Seeley's construction of the complex powers: one chart is
{name (scope := "TauCeti.Analysis.Pseudodifferential.Manifold.ResolventParametrix.Basic")}`TauCeti.exists_complexifyLinearMap_rightParametrix_sub_smul_eq_add`
and the sum over a finite atlas is
{name (scope := "TauCeti.Analysis.Pseudodifferential.Manifold.ResolventParametrix.Basic")}`TauCeti.exists_complexifyLinearMap_sum_rightParametrix_sub_smul_eq_add`.

## Main results

* {forward}`TauCeti.ParameterSymbol.exists_differentialSymbol_eq_smul_of_laplaceType`: an operator
  of Laplace type at every position of $`\mathbb{R}^n`, the blend $`\chi P - (1 - \chi) \Delta`,
  which is $`P` near $`K`.
* {forward}`TauCeti.ParameterSymbol.exists_isElliptic_eq_sub_spectralParameter_of_laplaceType`: a
  symbol elliptic with parameter which is the symbol of $`P - z` near $`K`.
* {forward (full := TauCeti.ParameterSymbol.exists_quantizeSchwartzValue_rightParametrix_eq_add_of_laplaceType)}`ParameterSymbol.exists_quantizeSchwartzValue_rightParametrix_eq_add_of_laplaceType`:
  the local right parametrix of $`P - z` with a cutoff on the input.
* {forward (full := TauCeti.ParameterSymbol.exists_norm_quantizeSobolev_le_and_rightParametrix_eq_add_of_laplaceType)}`ParameterSymbol.exists_norm_quantizeSobolev_le_and_rightParametrix_eq_add_of_laplaceType`:
  its remainder operators are bounded $`H^s \to H^{s + N}` uniformly in $`z`.

## References

* M. A. Shubin, _Pseudodifferential Operators and Spectral Theory_, Chapter II, §9 and §11.
* R. T. Seeley, _Complex powers of an elliptic operator_, Proc. Sympos. Pure Math. 10 (1967),
  288–307.
-/

public section

noncomputable section

open Filter Finset TopologicalSpace
open scoped ContDiff Topology SchwartzMap LineDeriv RealInnerProductSpace

namespace TauCeti

namespace ParameterSymbol

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {ι : Type*} {k : ι → ℕ}

/-! ### Blending with the flat Laplacian -/

/-- The orders of the summands of the blend $`\chi P - (1 - \chi) \Delta`: those of $`P`, and $`2`
for the {lean}`n` summands $`-(1 - \chi) \partial_j^2` of the flat Laplacian. -/
private abbrev blendOrder (n : ℕ) (k : ι → ℕ) : ι ⊕ Fin n → ℕ :=
  Sum.elim k fun _ => 2

/-- The derivative directions of the summands of the blend $`\chi P - (1 - \chi) \Delta`. -/
private def blendDirection (v : ∀ i, Fin (k i) → CoordinateSpace n) :
    ∀ i : ι ⊕ Fin n, Fin (blendOrder n k i) → CoordinateSpace n
  | .inl i => v i
  | .inr j => fun _ => EuclideanSpace.single j 1

/-- The coefficients of the summands of the blend $`\chi P - (1 - \chi) \Delta`. -/
private def blendCoeff (χ : CoordinateSpace n → ℝ) (b : ι → CoordinateSpace n → V →L[ℂ] V) :
    ι ⊕ Fin n → CoordinateSpace n → V →L[ℂ] V :=
  Sum.elim (fun i x => (χ x : ℂ) • b i x)
    fun _ x => ((1 - χ x : ℝ) : ℂ) • -ContinuousLinearMap.id ℂ V

/-- The symbol of the blend $`\chi P - (1 - \chi) \Delta` is
$`\chi(x) p(x, \xi) + (1 - \chi(x)) \|\xi\|^2`. -/
private theorem differentialSymbol_blend (χ : CoordinateSpace n → ℝ) (s : Finset ι)
    (v : ∀ i, Fin (k i) → CoordinateSpace n) (b : ι → CoordinateSpace n → V →L[ℂ] V)
    (x ξ : CoordinateSpace n) :
    differentialSymbol (s.disjSum univ) (blendDirection v) (blendCoeff χ b) (x, ξ) =
      (χ x : ℂ) • differentialSymbol s v b (x, ξ) +
        (((1 - χ x) * ‖ξ‖ ^ 2 : ℝ) : ℂ) • ContinuousLinearMap.id ℂ V := by
  -- Unfolding the blend, its two parts are `χ P` and `1 - χ` times the flat Laplacian `-∑ⱼ ∂ⱼ²`.
  simp only [differentialSymbol_disjSum, blendCoeff, blendDirection, Sum.elim_inl, Sum.elim_inr]
  rw [differentialSymbol_fun_smul, differentialSymbol_fun_smul,
    ClassicalSymbol.differentialSymbol_negLaplacian, Complex.ofReal_mul, mul_smul,
    Complex.coe_smul (‖ξ‖ ^ 2)]

/-- The top-order summands of the blend are those of $`P` and the flat Laplacian. -/
private theorem filter_disjSum_blendOrder (s : Finset ι) :
    {i ∈ s.disjSum (univ : Finset (Fin n)) | blendOrder n k i = 2} =
      ({i ∈ s | k i = 2}).disjSum univ := by
  ext (i | j) <;> simp

section Blend

variable {s : Finset ι} {v : ∀ i, Fin (k i) → CoordinateSpace n}
  {b : ι → CoordinateSpace n → V →L[ℂ] V} {χ : CoordinateSpace n → ℝ}

/-- The coefficients of the blend are smooth. -/
private theorem contDiff_blendCoeff (hχ : ContDiff ℝ ∞ χ) (hb : ∀ i ∈ s, ContDiff ℝ ∞ (b i)) :
    ∀ i ∈ s.disjSum (univ : Finset (Fin n)), ContDiff ℝ ∞ (blendCoeff χ b i) := by
  rintro (i | j) hi
  · exact (Complex.ofRealCLM.contDiff.comp hχ).smul (hb i (inl_mem_disjSum.1 hi))
  · exact (Complex.ofRealCLM.contDiff.comp (contDiff_const.sub hχ)).smul contDiff_const

/-- The summands of the blend have order at most $`2`. -/
private theorem blendOrder_le (hk : ∀ i ∈ s, k i ≤ 2) :
    ∀ i ∈ s.disjSum (univ : Finset (Fin n)), blendOrder n k i ≤ 2 := by
  rintro (i | j) hi
  exacts [hk i (inl_mem_disjSum.1 hi), le_rfl]

/-- For a cutoff {lean}`χ` with values in $`[0, 1]` supported in {lean}`U`, the blend
$`\chi P - (1 - \chi) \Delta` of an operator $`P` of Laplace type on {lean}`U` with constant
{lean}`μ` is of Laplace type at every position, with constant {lean}`min μ 1`. -/
private theorem exists_differentialSymbol_blend_eq_smul {U : Set (CoordinateSpace n)} {μ : ℝ}
    (hχ01 : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1) (hχU : tsupport χ ⊆ U)
    (hprin : ∀ x ∈ U, ∀ ξ, ∃ q : ℝ, μ * ‖ξ‖ ^ 2 ≤ q ∧
      differentialSymbol {i ∈ s | k i = 2} v b (x, ξ) = (q : ℂ) • ContinuousLinearMap.id ℂ V)
    (x ξ : CoordinateSpace n) : ∃ q : ℝ, min μ 1 * ‖ξ‖ ^ 2 ≤ q ∧
      differentialSymbol {i ∈ s.disjSum univ | blendOrder n k i = 2} (blendDirection v)
        (blendCoeff χ b) (x, ξ) = (q : ℂ) • ContinuousLinearMap.id ℂ V := by
  rw [filter_disjSum_blendOrder, differentialSymbol_blend]
  by_cases hx : χ x = 0
  · exact ⟨‖ξ‖ ^ 2, mul_le_of_le_one_left (sq_nonneg _) (min_le_right _ _), by simp [hx]⟩
  obtain ⟨q, hq, hpq⟩ := hprin x (hχU (subset_tsupport _ hx)) ξ
  refine ⟨χ x * q + (1 - χ x) * ‖ξ‖ ^ 2, ?_, ?_⟩
  · have h₁ := mul_le_mul_of_nonneg_left hq (hχ01 x).1
    have h₂ := mul_le_mul_of_nonneg_right (min_le_left μ 1) (sq_nonneg ‖ξ‖)
    have h₃ := mul_le_mul_of_nonneg_right (min_le_right μ 1) (sq_nonneg ‖ξ‖)
    nlinarith [(hχ01 x).1, (hχ01 x).2]
  · rw [hpq, smul_smul, ← add_smul]
    congr 1
    push_cast
    ring

/-- On Schwartz functions supported in a set {lean}`K` where $`\chi = 1`, the blend acts as $`P`:
near {lean}`K` the blend is $`P`, and away from {lean}`K` the input vanishes with all its
derivatives. -/
private theorem sum_blend_eq {K : Set (CoordinateSpace n)} (hχK : ∀ x ∈ K, χ x = 1)
    {u : 𝓢(CoordinateSpace n, V)} (hu : tsupport u ⊆ K) (x : CoordinateSpace n) :
    ∑ i ∈ s.disjSum (univ : Finset (Fin n)),
        blendCoeff χ b i x (∂^{blendDirection v i} u x) = ∑ i ∈ s, b i x (∂^{v i} u x) := by
  rw [sum_disjSum]
  by_cases hx : x ∈ K
  · rw [sum_eq_zero (s := univ) fun j _ => by simp [blendCoeff, hχK x hx], add_zero]
    exact sum_congr rfl fun i _ => by simp [blendCoeff, hχK x hx, blendDirection]
  · have hux {l : ℕ} (w : Fin l → CoordinateSpace n) : (∂^{w} u) x = 0 :=
      image_eq_zero_of_notMem_tsupport fun h =>
        hx (hu (SchwartzMap.tsupport_iteratedLineDerivOp_subset w u h))
    rw [sum_eq_zero fun i _ => by rw [hux, map_zero], sum_eq_zero fun j _ => by rw [hux, map_zero],
      sum_eq_zero fun i _ => by rw [hux, map_zero], add_zero]

end Blend

/-! ### An operator of Laplace type on $`\mathbb{R}^n` which is $`P` near a compact set -/

/-- *An operator of Laplace type on $`\mathbb{R}^n` which is $`P` near a compact set.* Let
$`P = \sum_{i \in s} b_i(x) \partial^{v_i}` be a differential operator of order at most $`2` with
smooth coefficients which is of Laplace type on an open set {lean}`U`: at every $`x \in U` its
principal symbol is $`q(x, \xi) \cdot id` with $`q(x, \xi) \ge \mu \|\xi\|^2`. Let $`K \subseteq U`
be compact. Then there is a differential operator $`P' = \sum_{i \in s'} b'_i(x) \partial^{v'_i}` of
order at most $`2` with smooth coefficients which

* is of Laplace type at every position: its principal symbol is $`q'(x, \xi) \cdot id` with
  $`q'(x, \xi) \ge \min(\mu, 1) \|\xi\|^2` for all $`x`;
* has bounded coefficients of order at most $`1`;
* has the symbol of $`P` at the positions near {lean}`K`; and
* acts as $`P` on the Schwartz functions supported in {lean}`K`.

It is the blend $`\chi P - (1 - \chi) \Delta` of $`P` with the flat Laplacian
$`-\Delta = -\sum_j \partial_j^2`, for a cutoff $`\chi` with values in $`[0, 1]`, equal to $`1` near
{lean}`K` and compactly supported in {lean}`U`: its summands are those of $`P`, indexed by
{lean}`s`, and the {lean}`n` summands $`-(1 - \chi) \partial_j^2`, indexed by {lean}`Fin n`. The
global Laplace-type hypothesis of the parameter-dependent calculus then holds for $`P'`, while the
identities it gives only involve $`P` near {lean}`K`. -/
theorem exists_differentialSymbol_eq_smul_of_laplaceType (s : Finset ι)
    (v : ∀ i, Fin (k i) → CoordinateSpace n) (b : ι → CoordinateSpace n → V →L[ℂ] V)
    (hb : ∀ i ∈ s, ContDiff ℝ ∞ (b i)) (hk : ∀ i ∈ s, k i ≤ 2) {U K : Set (CoordinateSpace n)}
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) {μ : ℝ}
    (hprin : ∀ x ∈ U, ∀ ξ, ∃ q : ℝ, μ * ‖ξ‖ ^ 2 ≤ q ∧
      differentialSymbol {i ∈ s | k i = 2} v b (x, ξ) = (q : ℂ) • ContinuousLinearMap.id ℂ V) :
    ∃ (k' : ι ⊕ Fin n → ℕ) (s' : Finset (ι ⊕ Fin n)) (v' : ∀ i, Fin (k' i) → CoordinateSpace n)
      (b' : ι ⊕ Fin n → CoordinateSpace n → V →L[ℂ] V)
      (q : CoordinateSpace n × CoordinateSpace n → ℝ) (B : ℝ),
      (∀ i ∈ s', ContDiff ℝ ∞ (b' i)) ∧ (∀ i ∈ s', k' i ≤ 2) ∧
      (∀ x ξ, min μ 1 * ‖ξ‖ ^ 2 ≤ q (x, ξ)) ∧
      (∀ x ξ, differentialSymbol {i ∈ s' | k' i = 2} v' b' (x, ξ) =
        (q (x, ξ) : ℂ) • ContinuousLinearMap.id ℂ V) ∧
      (∀ i ∈ s', k' i < 2 → ∀ x, ‖b' i x‖ ≤ B) ∧
      (∀ᶠ x in 𝓝ˢ K, ∀ ξ, differentialSymbol s' v' b' (x, ξ) = differentialSymbol s v b (x, ξ)) ∧
      ∀ u : 𝓢(CoordinateSpace n, V), tsupport u ⊆ K → ∀ x,
        ∑ i ∈ s', b' i x (∂^{v' i} u x) = ∑ i ∈ s, b i x (∂^{v i} u x) := by
  obtain ⟨χ, hχ, hχr, hχ1, hχc, hχU⟩ := hK.exists_contDiff_cutoff_eventuallyEq_one hU hKU
  choose q hq hpq using
    exists_differentialSymbol_blend_eq_smul (s := s) (v := v) (b := b) (fun x => hχr ⟨x, rfl⟩)
      hχU hprin
  -- The coefficients `χ bᵢ` of order at most `1` are compactly supported, hence bounded.
  obtain ⟨B, hB⟩ : ∃ B, ∀ x, ‖∑ i ∈ s, ‖(χ x : ℂ) • b i x‖‖ ≤ B := by
    refine Continuous.bounded_above_of_compact_support (continuous_finsetSum _ fun i hi =>
      ((Complex.continuous_ofReal.comp hχ.continuous).smul (hb i hi).continuous).norm)
      (hχc.mono fun x hx => ?_)
    contrapose hx
    simp [Function.notMem_support.1 hx]
  refine ⟨blendOrder n k, s.disjSum univ, blendDirection v, blendCoeff χ b, fun p => q p.1 p.2, B,
    contDiff_blendCoeff hχ hb, blendOrder_le hk, hq, hpq, ?_, ?_,
    fun u hu x => sum_blend_eq (fun x hx => (hχ1 x hx).self_of_nhds) hu x⟩
  -- Only the coefficients `χ bᵢ` of `P` have order at most `1`.
  · rintro (i | j) hi hlt x
    · refine le_trans ?_ ((Real.le_norm_self _).trans (hB x))
      exact single_le_sum (f := fun i => ‖(χ x : ℂ) • b i x‖) (fun _ _ => norm_nonneg _)
        (inl_mem_disjSum.1 hi)
    · exact absurd hlt (lt_irrefl 2)
  -- Near `K` the cutoff is `1`, so the blend is `P`.
  · filter_upwards [eventually_nhdsSet_iff_forall.2 hχ1] with x hx ξ
    simp [-differentialSymbol_disjSum, differentialSymbol_blend, hx]

/-! ### The local right parametrix -/

/-- *A symbol elliptic with parameter which is the symbol of $`P - z` near a compact set.* Let
$`P = \sum_{i \in s} b_i(x) \partial^{v_i}` be a differential operator of order $`2` with smooth
coefficients which is of Laplace type on an open set {lean}`U`: at every $`x \in U` its principal
symbol is $`q(x, \xi) \cdot id` with $`q(x, \xi) \ge \mu \|\xi\|^2` and $`\mu > 0`. Let
$`K \subseteq U` be compact and $`c < 1`. Then there is $`R` such that on every open set $`\Lambda`
of spectral parameters with $`\operatorname{Re} z \le c \|z\|` and $`R \le \|z\|` there is a symbol
$`a` of order $`2` which is

* elliptic with parameter,
* a polynomial of degree $`2` in the frequency: its frequency derivatives of order $`3` vanish,
* equal to the symbol $`p(x, \xi) - z` of $`P - z` at the positions $`x` near {lean}`K`, and
* quantized to $`P - z` on the Schwartz functions supported in {lean}`K`.

The symbol is that of $`\chi P - (1 - \chi) \Delta - z` for a cutoff $`\chi` equal to $`1` near
{lean}`K` and supported in {lean}`U`. Unlike
{name}`TauCeti.ParameterSymbol.exists_isElliptic_ofDifferentialSymbol_sub_spectralParameter`, the
Laplace-type hypothesis is needed only on {lean}`U`, and no boundedness hypothesis on the
coefficients of order at most $`1` is needed; the coefficients must still be smooth on all of
$`\mathbb{R}^n`, as for the reading of an operator on a manifold in a chart extended by a cutoff. -/
theorem exists_isElliptic_eq_sub_spectralParameter_of_laplaceType [CompleteSpace V]
    (s : Finset ι) (v : ∀ i, Fin (k i) → CoordinateSpace n)
    (b : ι → CoordinateSpace n → V →L[ℂ] V) (hb : ∀ i ∈ s, ContDiff ℝ ∞ (b i))
    (hk : ∀ i ∈ s, k i ≤ 2) {U K : Set (CoordinateSpace n)} (hU : IsOpen U) (hK : IsCompact K)
    (hKU : K ⊆ U) {μ c : ℝ} (hμ : 0 < μ) (hc : c < 1)
    (hprin : ∀ x ∈ U, ∀ ξ, ∃ q : ℝ, μ * ‖ξ‖ ^ 2 ≤ q ∧
      differentialSymbol {i ∈ s | k i = 2} v b (x, ξ) = (q : ℂ) • ContinuousLinearMap.id ℂ V) :
    ∃ R : ℝ, ∀ Λ : Opens ℂ, (∀ z ∈ Λ, z.re ≤ c * ‖z‖ ∧ R ≤ ‖z‖) →
      ∃ a : ParameterSymbol n Λ V V 2, a.IsElliptic ∧
        (∀ x, ∀ z ∈ Λ, ∀ w : List (Fin n), w.length = 3 →
          coordinateDeriv w (fun η => a.coefficient ((x, η), z)) = 0) ∧
        (∀ᶠ x in 𝓝ˢ K, ∀ ξ, ∀ z ∈ Λ, a.coefficient ((x, ξ), z) =
          differentialSymbol s v b (x, ξ) - z • ContinuousLinearMap.id ℂ V) ∧
        ∀ z ∈ Λ, ∀ u : 𝓢(CoordinateSpace n, V), tsupport u ⊆ K → ∀ x,
          quantizeSchwartzValue (a.toSymbol z).coefficient u x =
            ∑ i ∈ s, b i x (∂^{v i} u x) - z • u x := by
  obtain ⟨k', s', v', b', q, B, hb', hk', hq, hpq, hlow, heq, hop⟩ :=
    exists_differentialSymbol_eq_smul_of_laplaceType s v b hb hk hU hK hKU hprin
  obtain ⟨R, hR⟩ := exists_isElliptic_ofDifferentialSymbol_sub_spectralParameter s' v' b' hb' hk'
    (lt_min hμ one_pos) hc (fun x ξ => ⟨q (x, ξ), hq x ξ, hpq x ξ⟩) hlow
  refine ⟨R, fun Λ hΛ => ⟨ofDifferentialSymbol 2 s' v' b' hb' hk' - spectralParameter V, hR Λ hΛ,
    fun x z hz w hw => coordinateDeriv_ofDifferentialSymbol_sub_spectralParameter_eq_zero _ _ _
      hb' hk' x hz (by omega), ?_, fun z hz u hu x => ?_⟩⟩
  · filter_upwards [heq] with x hx ξ z hz
    simp [hz, hx]
  · rw [quantizeSchwartzValue_toSymbol_ofDifferentialSymbol_sub_spectralParameter _ _ _ hb' hk' hz,
      hop u hu x]

variable [CompleteSpace V]

/-- *The local right parametrix of an operator of Laplace type minus a spectral parameter.* Let
$`P = \sum_{i \in s} b_i(x) \partial^{v_i}` be a differential operator of order $`2` with smooth
coefficients which is of Laplace type on an open set {lean}`U`, with principal symbol
$`q(x, \xi) \cdot id`, $`q(x, \xi) \ge \mu \|\xi\|^2`, at every $`x \in U`. Let {lean}`φ`, {lean}`ψ`
be compactly supported smooth functions with {lean}`ψ` supported in {lean}`U` and equal to $`1` near
the support of {lean}`φ`, let $`c < 1` and $`N \ne 0`. Then there is $`R` such that on every open
set $`\Lambda` of spectral parameters with $`\operatorname{Re} z \le c \|z\|` and $`R \le \|z\|`
there are

* a symbol $`a` elliptic with parameter, equal to the symbol $`p(x, \xi) - z` of $`P - z` near the
  support of {lean}`ψ`, whose truncated right parametrix is $`B_n`, the truncation
  {name}`TauCeti.ParameterSymbol.rightParametrix` of $`a` at order $`N` for its ellipticity
  hypothesis ha, and
* symbols $`T(z)` of order $`-N`, vanishing outside the support of {lean}`ψ`, with every seminorm
  bounded uniformly in $`z \in \Lambda`,

such that
$`(P - z) (\psi \cdot \operatorname{Op}(B_n(z)) (\varphi \cdot u)) = \varphi \cdot u + \operatorname{Op}(T(z)) u`
for every Schwartz function $`u`: if $`f = \varphi u` and
$`w = \psi \cdot \operatorname{Op}(B_n(z)) f`, then

$`\sum_{i \in s} b_i(x) (\partial^{v_i} w)(x) - z w(x) = f(x) + \operatorname{Op}(T(z)) u(x)`.

This is {name}`TauCeti.ParameterSymbol.exists_quantizeSchwartzValue_eq_add_of_sum_sharpTerm_eq`,
applied to {name}`TauCeti.ParameterSymbol.sum_coefficient_sharpTerm_rightParametrix` for the symbol
of {name}`TauCeti.ParameterSymbol.exists_isElliptic_eq_sub_spectralParameter_of_laplaceType`, with
$`P` in place of the quantization of that symbol. -/
theorem exists_quantizeSchwartzValue_rightParametrix_eq_add_of_laplaceType (s : Finset ι)
    (v : ∀ i, Fin (k i) → CoordinateSpace n) (b : ι → CoordinateSpace n → V →L[ℂ] V)
    (hb : ∀ i ∈ s, ContDiff ℝ ∞ (b i)) (hk : ∀ i ∈ s, k i ≤ 2) {U : Set (CoordinateSpace n)}
    (hU : IsOpen U) {μ c : ℝ} (hμ : 0 < μ) (hc : c < 1)
    (hprin : ∀ x ∈ U, ∀ ξ, ∃ q : ℝ, μ * ‖ξ‖ ^ 2 ≤ q ∧
      differentialSymbol {i ∈ s | k i = 2} v b (x, ξ) = (q : ℂ) • ContinuousLinearMap.id ℂ V)
    {φ ψ : CoordinateSpace n → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) (hψU : tsupport ψ ⊆ U)
    (hφψ : ∀ᶠ x in 𝓝ˢ (tsupport φ), ψ x = 1) {N : ℕ} (hN : N ≠ 0) :
    ∃ R : ℝ, ∀ Λ : Opens ℂ, (∀ z ∈ Λ, z.re ≤ c * ‖z‖ ∧ R ≤ ‖z‖) →
      ∃ (a : ParameterSymbol n Λ V V 2) (ha : a.IsElliptic) (T : ℂ → Symbol n V V (-N)),
        (∀ᶠ x in 𝓝ˢ (tsupport ψ), ∀ ξ, ∀ z ∈ Λ, a.coefficient ((x, ξ), z) =
          differentialSymbol s v b (x, ξ) - z • ContinuousLinearMap.id ℂ V) ∧
        (∀ z ∈ Λ, ∀ x ∉ tsupport ψ, ∀ ξ, (T z).coefficient (x, ξ) = 0) ∧
        (∀ K α β, BddAbove (Set.range fun z : Λ => Symbol.seminorm K α β (T z))) ∧
        ∀ z ∈ Λ, ∀ u f w : 𝓢(CoordinateSpace n, V), (∀ x, f x = φ x • u x) →
          ⇑w = quantizeSchwartzValue (((ofSpatial (fun x => ψ x • ContinuousLinearMap.id ℂ V)
            (hψ.smul contDiff_const)).comp (a.rightParametrix ha N)).toSymbol z).coefficient f →
          ∀ x, ∑ i ∈ s, b i x (∂^{v i} w x) - z • w x =
            f x + quantizeSchwartzValue (T z).coefficient u x := by
  obtain ⟨R, hR⟩ := exists_isElliptic_eq_sub_spectralParameter_of_laplaceType s v b hb hk hU
    hψc.isCompact hψU hμ hc hprin
  refine ⟨R, fun Λ hΛ => ?_⟩
  obtain ⟨a, ha, hd, ha_eq, hop⟩ := hR Λ hΛ
  obtain ⟨T, hTψ, hTb, hT⟩ :=
    exists_quantizeSchwartzValue_eq_add_of_sum_sharpTerm_eq hN hd
      (sum_coefficient_sharpTerm_rightParametrix ha hN hd) hφ hφc hψ hψc hφψ
  refine ⟨a, ha, T, ha_eq, hTψ, hTb, fun z hz u f w hf hw x => ?_⟩
  rw [← hop z hz w (tsupport_subset_of_eq_quantizeSchwartzValue_ofSpatial_comp hψ _ z hw) x]
  exact hT z hz u f w hf hw x

/-- *The local right parametrix of an operator of Laplace type minus a spectral parameter, on
Sobolev spaces.* In the identity
$`(P - z) (\psi \cdot \operatorname{Op}(B_n(z)) (\varphi \cdot u)) = \varphi \cdot u + \operatorname{Op}(T(z)) u`
of
{name}`TauCeti.ParameterSymbol.exists_quantizeSchwartzValue_rightParametrix_eq_add_of_laplaceType`,
the remainder symbols $`T(z)`, which vanish outside the support of {lean}`ψ` and have seminorms
bounded uniformly in $`z \in \Lambda`, also give operators
$`\operatorname{Op}(T(z)) : H^r \to H^{r + N}` bounded uniformly in $`z \in \Lambda`, for every
$`r`. -/
theorem exists_norm_quantizeSobolev_le_and_rightParametrix_eq_add_of_laplaceType
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] (s : Finset ι)
    (v : ∀ i, Fin (k i) → CoordinateSpace n) (b : ι → CoordinateSpace n → V →L[ℂ] V)
    (hb : ∀ i ∈ s, ContDiff ℝ ∞ (b i)) (hk : ∀ i ∈ s, k i ≤ 2) {U : Set (CoordinateSpace n)}
    (hU : IsOpen U) {μ c : ℝ} (hμ : 0 < μ) (hc : c < 1)
    (hprin : ∀ x ∈ U, ∀ ξ, ∃ q : ℝ, μ * ‖ξ‖ ^ 2 ≤ q ∧
      differentialSymbol {i ∈ s | k i = 2} v b (x, ξ) = (q : ℂ) • ContinuousLinearMap.id ℂ V)
    {φ ψ : CoordinateSpace n → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) (hψU : tsupport ψ ⊆ U)
    (hφψ : ∀ᶠ x in 𝓝ˢ (tsupport φ), ψ x = 1) {N : ℕ} (hN : N ≠ 0) :
    ∃ R : ℝ, ∀ Λ : Opens ℂ, (∀ z ∈ Λ, z.re ≤ c * ‖z‖ ∧ R ≤ ‖z‖) →
      ∃ (a : ParameterSymbol n Λ V V 2) (ha : a.IsElliptic) (T : ℂ → Symbol n V V (-N)),
        (∀ᶠ x in 𝓝ˢ (tsupport ψ), ∀ ξ, ∀ z ∈ Λ, a.coefficient ((x, ξ), z) =
          differentialSymbol s v b (x, ξ) - z • ContinuousLinearMap.id ℂ V) ∧
        (∀ z ∈ Λ, ∀ x ∉ tsupport ψ, ∀ ξ, (T z).coefficient (x, ξ) = 0) ∧
        (∀ K α β, BddAbove (Set.range fun z : Λ => Symbol.seminorm K α β (T z))) ∧
        (∀ r : ℝ, ∃ C, ∀ z ∈ Λ, ∀ hT : (T z).HasCompactSpatialSupport,
          ‖(T z).quantizeSobolev hT r‖ ≤ C) ∧
        ∀ z ∈ Λ, ∀ u f w : 𝓢(CoordinateSpace n, V), (∀ x, f x = φ x • u x) →
          ⇑w = quantizeSchwartzValue (((ofSpatial (fun x => ψ x • ContinuousLinearMap.id ℂ V)
            (hψ.smul contDiff_const)).comp (a.rightParametrix ha N)).toSymbol z).coefficient f →
          ∀ x, ∑ i ∈ s, b i x (∂^{v i} w x) - z • w x =
            f x + quantizeSchwartzValue (T z).coefficient u x := by
  obtain ⟨R, hR⟩ := exists_isElliptic_eq_sub_spectralParameter_of_laplaceType s v b hb hk hU
    hψc.isCompact hψU hμ hc hprin
  refine ⟨R, fun Λ hΛ => ?_⟩
  obtain ⟨a, ha, hd, ha_eq, hop⟩ := hR Λ hΛ
  obtain ⟨T, hTψ, hTb, hTs, hT⟩ :=
    exists_norm_quantizeSobolev_le_and_eq_add_of_sum_sharpTerm_eq hN hd
      (sum_coefficient_sharpTerm_rightParametrix ha hN hd) hφ hφc hψ hψc hφψ
  refine ⟨a, ha, T, ha_eq, hTψ, hTb, hTs, fun z hz u f w hf hw x => ?_⟩
  rw [← hop z hz w (tsupport_subset_of_eq_quantizeSchwartzValue_ofSpatial_comp hψ _ z hw) x]
  exact hT z hz u f w hf hw x

end ParameterSymbol

end TauCeti
