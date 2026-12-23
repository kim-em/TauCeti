/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.ResolventParametrix.PositivePower
public import TauCeti.Analysis.Pseudodifferential.Manifold.Sobolev.Remainder
public import TauCeti.Geometry.Manifold.ContMDiffMap.L2
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.Analysis.Pseudodifferential.Manifold.Parametrix
import TauCeti.Analysis.Pseudodifferential.Manifold.Power.Classical
import TauCeti.Analysis.Pseudodifferential.Manifold.Power.Remainder
import TauCeti.Analysis.Pseudodifferential.Manifold.PrincipalSymbol.ChartQuantization
import TauCeti.Analysis.Pseudodifferential.Symbol.ChartCompression
import TauCeti.Geometry.Manifold.MFDeriv.ModelChart
import scripts.DocRoles

set_option doc.verso true

/-!
# The powers of an operator of Laplace type are classical pseudodifferential operators

Let $`D` be a real differential operator of order at most $`2` on a compact manifold $`M` of
positive dimension modelled on $`\mathbb{R}^n`, whose geometric principal symbol is negative
definite (an operator of Laplace type such as $`1 - \Delta`), $`P` its complexification, and $`A`
the realization of $`P` in $`L^2(M, \mu)` with domain $`H^2(M)`, assumed self-adjoint, strictly
positive and with compact resolvent. Its spectral powers map smooth functions to smooth functions
({name}`TauCeti.IsClassicalElliptic.exists_toLp_eq_posPow_chartSobolevRealization_toLp`,
{name}`TauCeti.IsClassicalElliptic.exists_toLp_eq_negPow_chartSobolevRealization_toLp`). This file
shows that on smooth functions they are classical pseudodifferential operators of the expected
orders:

* for every real $`\sigma \ge 0`, $`A^{\sigma}` is a classical pseudodifferential operator of order
  $`2 \sigma`
  ({forward}`TauCeti.exists_mem_classicalPseudodifferentialOperators_posPow_chartSobolevRealization`);
* for every real $`\sigma \ge 0`, $`A^{-\sigma}` is a classical pseudodifferential operator of order
  $`-2 \sigma`
  ({forward}`TauCeti.exists_mem_classicalPseudodifferentialOperators_negPow_chartSobolevRealization`).

So every real power $`A^z` is classical of order $`2 z` on smooth functions. Its principal symbol is
the $`z`-th power of that of $`P`: at a nonzero covector $`\xi \in T^*_x M` it is
$`(-\sigma(D)(\xi))^z`, where $`\sigma(D)` is the geometric principal symbol of $`D`
({forward}`TauCeti.classicalPrincipalSymbol_eq_rpow_of_posPow_chartSobolevRealization`,
{forward}`TauCeti.classicalPrincipalSymbol_eq_rpow_neg_of_negPow_chartSobolevRealization`). For
instance, for the operator $`1 - \Delta` of a Riemannian metric, if its realization in
$`L^2(M, \mu)` is self-adjoint, strictly positive and has compact resolvent, then
$`(1 - \Delta)^{1/2}` is a classical pseudodifferential operator of order $`1` with principal symbol
$`\|\xi\|`
({forward}`TauCeti.IsLaplaceType.classicalPrincipalSymbol_eq_of_posPow_chartSobolevRealization`).

## The argument

Seeley's construction describes these powers as chart quantizations
$`Q = \sum_i \theta_i \operatorname{Op}(c_i) \varphi_i` of classical symbols $`c_i`, modulo
remainders that map one fixed Sobolev space, $`H^{2 \sigma}(M)` for $`A^{\sigma}` and $`L^2(M, \mu)`
for $`A^{-\sigma}`, into every $`H^s(M)`
({name}`TauCeti.exists_posPow_chartSobolevRealization_eq_chartSobolevQuantization_classicalSymbol_sub`,
{name}`TauCeti.exists_negPow_chartSobolevRealization_eq_chartSobolevQuantization_classicalSymbol_sub`).
On smooth functions $`Q` is a classical pseudodifferential operator, a sum of chart quantizations
({name}`OpenPartialHomeomorph.chartQuantization_mem_classicalPseudodifferentialOperators`).

The inverse $`G` of $`P` on smooth functions, which is $`A^{-1}` there, is a classical
pseudodifferential operator of order $`-2`
({name (scope := "TauCeti.Analysis.Pseudodifferential.Manifold.Inverse")}`TauCeti.IsClassicalElliptic.mem_classicalPseudodifferentialOperators_of_comp_eq_id`),
and the powers of $`A` commute with $`A^{-1}`. So the operator $`T` on smooth functions given by a
power satisfies $`T = P T G`, and the remainder $`T - Q` has order $`-\infty` by
{name}`TauCeti.sub_mem_smoothingPseudodifferentialOperators_of_comp_comp_eq`: conjugating by $`P`
and $`G` moves the fixed source space of the remainder down by two orders at a time. This argument
holds for elliptic operators of every positive order, and is applied here in the forms
{name}`TauCeti.IsClassicalElliptic.exists_mem_classicalPseudodifferentialOperators_negPow_of_eq_sub`
and
{name}`TauCeti.IsClassicalElliptic.exists_mem_classicalPseudodifferentialOperators_posPow_of_eq_sub`,
to remainders read from $`L^2(M, \mu)` on smooth functions. This shows that $`A^{-\sigma}` is
classical for $`0 < \sigma < 1`, and that $`A^{\sigma} - Q` has order $`-\infty` for the chart
quantization $`Q` describing $`A^{\sigma}`. Every real power is then classical by composition
({name}`TauCeti.exists_mem_classicalPseudodifferentialOperators_negPow_of_forall_lt_one` and its
positive counterpart in {module}`TauCeti.Analysis.Pseudodifferential.Manifold.Power.Classical`):
$`A^{-\sigma} = (A^{-\sigma / N})^N` for $`N > \sigma`, and $`A^{\sigma} = A^k A^{-(k - \sigma)}`
with $`k = \lceil\sigma\rceil`, where $`A^k` is $`P^k` on smooth functions.

*Principal symbols.* The principal symbol of $`A^{\sigma}` is that of Seeley's chart quantization
$`Q`, since $`A^{\sigma} - Q` has order $`-\infty`. In the chart $`e_i`, Seeley's symbol of
$`A^{\sigma}` has principal symbol $`\psi_i q_i^{\sigma}`, where $`q_i` is the principal symbol of
$`-D` read in the chart, so $`q_i(e_i(x), \eta_i) = -\sigma(D)(\xi)` at the frequency $`\eta_i` dual
to $`\xi \circ (de_i)^{-1}`. The partition $`\sum_i \varphi_i = 1` then gives
$`\sigma(Q)(x, \xi) = (-\sigma(D)(\xi))^{\sigma}`. The operator describing $`A^{-\sigma}` is a left
inverse of the one describing $`A^{\sigma}`, so their principal symbols are inverse.

## Main results

* {forward}`TauCeti.exists_mem_classicalPseudodifferentialOperators_posPow_chartSobolevRealization`:
  the positive powers $`A^{\sigma}` are classical of order $`2 \sigma`.
* {forward}`TauCeti.exists_mem_classicalPseudodifferentialOperators_negPow_chartSobolevRealization`:
  the negative powers $`A^{-\sigma}` are classical of order $`-2 \sigma`.
* {forward}`TauCeti.classicalPrincipalSymbol_eq_rpow_of_posPow_chartSobolevRealization`,
  {forward}`TauCeti.classicalPrincipalSymbol_eq_rpow_neg_of_negPow_chartSobolevRealization`: their
  principal symbols are $`(-\sigma(D)(\xi))^{\sigma}` and $`(-\sigma(D)(\xi))^{-\sigma}`.
* {forward}`TauCeti.IsLaplaceType.classicalPrincipalSymbol_eq_of_posPow_chartSobolevRealization`,
  {forward}`TauCeti.IsLaplaceType.classicalPrincipalSymbol_eq_of_negPow_chartSobolevRealization`:
  for $`\sigma(D)(\xi) = -c \|\xi\|^2`, these are $`c^{\sigma} \|\xi\|^{2 \sigma}` and
  $`c^{-\sigma} \|\xi\|^{-2 \sigma}`.

## References

* R. T. Seeley, _Complex powers of an elliptic operator_, in _Singular Integrals_, Proc. Sympos.
  Pure Math. *10*, Amer. Math. Soc., 1967, 288–307.
* M. A. Shubin, _Pseudodifferential Operators and Spectral Theory_, 2nd ed., Springer, 2001,
  Chapter II, §§10–11 (the complex powers of an elliptic operator are classical).
-/

public section

noncomputable section

open Filter Finset Set OpenPartialHomeomorph MeasureTheory
open scoped ContDiff Manifold Topology NNReal Distributions

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  {D : differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯
    C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯ 2}
  [CompactSpace M] [MeasurableSpace M] [BorelSpace M] {μ : Measure M} [IsFiniteMeasure μ]
  (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
  {ι : Type*} [Fintype ι] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  {φ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}
  (hφ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (φ i) 1 x = 1)

/-! ### Seeley's chart symbols and the principal symbol of $`D` -/

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [IsFiniteMeasure μ] in
/-- *The scalar principal symbol in a chart.* Let {lean}`q` be the scalar symbol of the summands of
order $`2` of a differential symbol that agrees, near the support of {lean}`ψ`, with the classical
symbol of the chart compression of {lean}`D` by a cutoff {lean}`θ` equal to $`1` on the support of
{lean}`ψ`, as in Seeley's construction. At a point {lean}`e x` of the support of {lean}`ψ`,
{lean}`q` is the principal symbol of $`-D`: for a nonzero covector $`\xi \in T^*_x M`,
$`q(e(x), \eta) = -\sigma(D)(\xi)` at the frequency $`\eta` dual to $`\xi \circ (de_x)^{-1}`. -/
private theorem apply_eq_neg_smoothPrincipalSymbol {e : OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {θ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} (hθψ : ∀ y ∈ tsupport ψ, θ y = 1) {κ : Type*}
    {k : κ → ℕ} {s : Finset κ} {v : ∀ α, Fin (k α) → CoordinateSpace n}
    {b : κ → CoordinateSpace n → ℂ →L[ℂ] ℂ} (hb : ∀ α ∈ s, ContDiff ℝ ∞ (b α))
    (hk : ∀ α ∈ s, k α ≤ 2) {q : CoordinateSpace n × CoordinateSpace n → ℝ}
    (hq : ∀ y η, differentialSymbol {α ∈ s | k α = 2} v b (y, η) =
      (q (y, η) : ℂ) • ContinuousLinearMap.id ℂ ℂ)
    (heq : ∀ᶠ y in 𝓝ˢ (tsupport ψ), ∀ η, differentialSymbol s v b (y, η) =
      (ClassicalSymbol.ofDifferentialOperator ℂ
        (e.chartCompressionDifferentialOperators he θ θ 2 D)).toSymbol.coefficient (y, η))
    {x : M} (hx : x ∈ e.source) (hψx : e x ∈ tsupport ψ)
    {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ} (hξ : ξ ≠ 0) :
    q (e x, (InnerProductSpace.toDual ℝ (CoordinateSpace n)).symm
        (ξ.comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) e x).inverse)) =
      -smoothPrincipalSymbol 𝓘(ℝ, CoordinateSpace n) BoundarylessManifold.isInteriorPoint D ξ := by
  set η := (InnerProductSpace.toDual ℝ (CoordinateSpace n)).symm
    (ξ.comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) e x).inverse)
  have hη : η ≠ 0 := toDual_symm_comp_inverse_mvfderiv_ne_zero
    (IsManifold.maximalAtlas_subset_of_le (by simp) he) hx hξ
  have hηξ := innerSL_toDual_symm_comp_inverse_mvfderiv
    (IsManifold.maximalAtlas_subset_of_le (by simp) he) hx ξ
  -- The summands of order `2` of the two differential symbols agree at `e x`, and those of the
  -- chart compression give its principal symbol.
  have h := differentialSymbol_filter_eq_of_forall_eq hb hk
    (fun α _ ↦ ClassicalSymbol.contDiff_coordinateCoeffMap ℂ _ α)
    (fun α hα ↦ (ClassicalSymbol.mem_coordinateIndices (α := α)).1 hα) (x := e x)
    (fun η' ↦ by rw [heq.self_of_nhdsSet _ hψx η',
      ClassicalSymbol.coefficient_toSymbol_ofDifferentialOperator_eq_differentialSymbol]) hη
  rw [hq, ← ClassicalSymbol.coefficient_principal_ofDifferentialOperator_eq_differentialSymbol _ hη,
    ClassicalSymbol.coefficient_principal_ofDifferentialOperator_chartCompression he θ θ _
      (e.map_source hx) hη] at h
  -- `mvfderiv` is `mfderiv` followed by the identification of the tangent spaces of `ℝⁿ` with
  -- `ℝⁿ`, which is the identity.
  have hmv : (innerSL ℝ η).comp (mfderiv 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) e x) =
      (innerSL ℝ η).comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) e x) := by
    ext v
    exact congrArg (innerSL ℝ η) (mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply _ x v).symm
  rw [e.left_inv hx, hmv, hηξ, hθψ _ hψx] at h
  have h1 := congrArg (fun L : ℂ →L[ℂ] ℂ ↦ L 1) h
  simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, mul_one,
    one_mul, Complex.I_sq] at h1
  exact_mod_cast h1.trans (neg_one_mul _)

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [IsFiniteMeasure μ] in
include hφ in
/-- *The principal symbol of Seeley's chart quantization of a power.* If {lean}`D` has negative
definite principal symbol and the symbols $`d_i` of order $`2 \sigma` have principal symbol
$`\psi_i q_i^{\sigma}` at large frequencies, where $`q_i` is the scalar symbol of the summands of
order $`2` of Seeley's chart symbol of {lean}`D`, then the chart quantization
$`\sum_i \theta_i \operatorname{Op}(d_i) \varphi_i` has principal symbol
$`(-\sigma(D)(\xi))^{\sigma}` at every nonzero covector $`\xi \in T^*_x M`. -/
private theorem classicalPrincipalSymbol_sum_chartQuantization
    (hD : ∀ (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ), ξ ≠ 0 →
      smoothPrincipalSymbol 𝓘(ℝ, CoordinateSpace n) BoundarylessManifold.isInteriorPoint D ξ < 0)
    {ψ θ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}
    (hφψ : ∀ i, ∀ᶠ y in 𝓝ˢ (tsupport (φ i)), ψ i y = 1)
    (hθψ : ∀ i, ∀ y ∈ tsupport (ψ i), θ i y = 1) {κ : Type*} {k : ι → κ → ℕ}
    {s : ι → Finset κ} {v : ∀ i α, Fin (k i α) → CoordinateSpace n}
    {b : ι → κ → CoordinateSpace n → ℂ →L[ℂ] ℂ} (hb : ∀ i, ∀ α ∈ s i, ContDiff ℝ ∞ (b i α))
    (hk : ∀ i, ∀ α ∈ s i, k i α ≤ 2) {q : ι → CoordinateSpace n × CoordinateSpace n → ℝ}
    (hq : ∀ i y η, differentialSymbol {α ∈ s i | k i α = 2} (v i) (b i) (y, η) =
      (q i (y, η) : ℂ) • ContinuousLinearMap.id ℂ ℂ)
    (heq : ∀ i, ∀ᶠ y in 𝓝ˢ (tsupport (ψ i)), ∀ η, differentialSymbol (s i) (v i) (b i) (y, η) =
      (ClassicalSymbol.ofDifferentialOperator ℂ ((e i).chartCompressionDifferentialOperators
        (he i) (θ i) (θ i) 2 D)).toSymbol.coefficient (y, η))
    {σ : ℝ≥0} {d : ι → ClassicalSymbol n ℂ ℂ (2 * σ)}
    (hd : ∀ i y η, 2 < ‖η‖ → (d i).principal.coefficient (y, η) =
      (ψ i y * q i (y, η) ^ (σ : ℝ)) • ContinuousLinearMap.id ℂ ℂ)
    (x : M) {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ} (hξ : ξ ≠ 0) :
    classicalPrincipalSymbol (2 * σ) (∑ i, (e i).chartQuantization (he i) (θ i) (φ i) (d i)) x ξ =
      ((-smoothPrincipalSymbol 𝓘(ℝ, CoordinateSpace n) BoundarylessManifold.isInteriorPoint D ξ) ^
        (σ : ℝ) : ℝ) := by
  refine classicalPrincipalSymbol_sum_chartQuantization_eq (θ := θ) he hφ d (R := 2)
    (s := fun x ξ ↦ ((-smoothPrincipalSymbol 𝓘(ℝ, CoordinateSpace n)
      BoundarylessManifold.isInteriorPoint D ξ) ^ (σ : ℝ) : ℝ))
    (fun x ξ hξ t ht ↦ ?_) (fun i x ξ hx hφx hη ↦ ?_) x hξ
  · -- `(-σ(D)(ξ)) ^ σ` is homogeneous of degree `2 σ`, since `σ(D)` is homogeneous of degree `2`.
    rw [smoothPrincipalSymbol_smul_covector, neg_mul_eq_mul_neg,
      Real.mul_rpow (by positivity) (neg_pos.2 (hD x ξ hξ)).le, ← Real.rpow_natCast,
      ← Real.rpow_mul ht.le]
    push_cast
    ring_nf
  · -- Where `φᵢ` does not vanish, `θᵢ = ψᵢ = 1` and `qᵢ` reads `-σ(D)` in the chart `eᵢ`.
    have hξ' : ξ ≠ 0 := by
      rintro rfl
      norm_num at hη
    have hψ1 : ψ i (e i x) = 1 := (hφψ i).self_of_nhdsSet _ (subset_tsupport _ hφx)
    have hψx : e i x ∈ tsupport (ψ i) := subset_tsupport _ <| by
      rw [Function.mem_support, hψ1]
      exact one_ne_zero
    rw [hd i _ _ hη, hθψ i _ hψx, hψ1,
      apply_eq_neg_smoothPrincipalSymbol (he i) (hθψ i) (hb i) (hk i) (hq i) (heq i) hx hψx hξ']
    simp

/-! ### The core argument -/

section Core

variable {hμ he hφ}
  (hA : IsSelfAdjoint (chartSobolevRealization hμ he φ hφ
    (ContMDiffMap.complexifyLinearMap D.val) (zero_le_two : (0 : ℝ) ≤ 2)))
  (h : (chartSobolevRealization hμ he φ hφ (ContMDiffMap.complexifyLinearMap D.val)
    (zero_le_two : (0 : ℝ) ≤ 2)).HasCompactResolvent)
  (hpos : ∀ u : (chartSobolevRealization hμ he φ hφ (ContMDiffMap.complexifyLinearMap D.val)
      (zero_le_two : (0 : ℝ) ≤ 2)).domain,
    0 ≤ RCLike.re (inner ℂ (chartSobolevRealization hμ he φ hφ
      (ContMDiffMap.complexifyLinearMap D.val) (zero_le_two : (0 : ℝ) ≤ 2) u) (u : Lp ℂ 2 μ)))
  (hker : (chartSobolevRealization hμ he φ hφ (ContMDiffMap.complexifyLinearMap D.val)
    (zero_le_two : (0 : ℝ) ≤ 2)).ker = ⊥)

/-- A bounded operator $`S : L^2(M, \mu) \to H^{2 (s / 2)}(M)`, followed by the inclusion, is a
bounded operator $`L^2(M, \mu) \to H^s(M)` with the same values in $`L^2(M, \mu)`. This puts
Seeley's remainders, which gain the orders $`2 s`, in the form gaining every order {lean}`s`. -/
private theorem exists_chartSobolevToLp_eq_of_div_two (s : ℝ≥0)
    (S : Lp ℂ 2 μ →L[ℂ] chartSobolevSpace he φ (((s / 2 : ℝ≥0) : ℝ) * 2)) :
    ∃ S' : Lp ℂ 2 μ →L[ℂ] chartSobolevSpace he φ s, ∀ f,
      chartSobolevToLp μ he φ hμ hφ s.coe_nonneg (S' f) =
        chartSobolevToLp μ he φ hμ hφ (by positivity) (S f) :=
  ⟨chartSobolevInclusion he φ (le_of_eq (by push_cast; ring)) ∘L S, fun f ↦ by
    rw [ContinuousLinearMap.comp_apply, chartSobolevToLp_chartSobolevInclusion]⟩

include hpos hker in
/-- Seeley's chart quantization $`Q = \sum_i \theta_i \operatorname{Op}(d_i) \varphi_i` of
$`A^{\sigma}`, whose remainder $`A^{\sigma} - Q` maps $`H^{2 \sigma}(M)` into every $`H^{2 s}(M)`,
differs from every operator {lean}`T` that is $`A^{\sigma}` on smooth functions by an operator of
order $`-\infty`. -/
private theorem sub_sum_chartQuantization_mem_smoothingPseudodifferentialOperators_of_posPow
    [NeZero n]
    (hD : ∀ (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ), ξ ≠ 0 →
      smoothPrincipalSymbol 𝓘(ℝ, CoordinateSpace n) BoundarylessManifold.isInteriorPoint D ξ < 0)
    {σ : ℝ≥0} {θ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}
    {d : ι → ClassicalSymbol n ℂ ℂ (2 * σ)} (hd : ∀ i, (d i).toSymbol.HasCompactSpatialSupport)
    (H : ∀ s : ℝ≥0, ∃ S : Lp ℂ 2 μ →L[ℂ] chartSobolevSpace he φ (s * 2),
      ∀ x : chartSobolevSpace he φ (2 * σ),
        ∃ hx : chartSobolevToLp μ he φ hμ hφ (by positivity) x ∈
          ((chartSobolevRealization hμ he φ hφ (ContMDiffMap.complexifyLinearMap D.val)
            (zero_le_two : (0 : ℝ) ≤ 2)).posPow hA h σ).domain,
          (chartSobolevRealization hμ he φ hφ (ContMDiffMap.complexifyLinearMap D.val)
              (zero_le_two : (0 : ℝ) ≤ 2)).posPow hA h σ ⟨_, hx⟩ =
            chartSobolevToLp μ he φ hμ hφ (sub_self _).ge (chartSobolevQuantization he φ θ φ
              (fun i ↦ (d i).toSymbol) hd (2 * σ) x) -
            chartSobolevToLp μ he φ hμ hφ (by positivity)
              (S (chartSobolevToLp μ he φ hμ hφ (by positivity) x)))
    {T : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hT : ∀ u, ∃ hu : ContMDiffMap.toL2 (I := 𝓘(ℝ, CoordinateSpace n)) μ u ∈
        ((chartSobolevRealization hμ he φ hφ (ContMDiffMap.complexifyLinearMap D.val)
          (zero_le_two : (0 : ℝ) ≤ 2)).posPow hA h σ).domain,
      (chartSobolevRealization hμ he φ hφ (ContMDiffMap.complexifyLinearMap D.val)
        (zero_le_two : (0 : ℝ) ≤ 2)).posPow hA h σ ⟨_, hu⟩ = ContMDiffMap.toL2 μ (T u)) :
    T - ∑ i, (e i).chartQuantization (he i) (θ i) (φ i) (d i) ∈
      smoothingPseudodifferentialOperators := by
  set A := chartSobolevRealization hμ he φ hφ (ContMDiffMap.complexifyLinearMap D.val)
    (zero_le_two : (0 : ℝ) ≤ 2)
  have := hμ.isPositiveDensityMeasure.isOpenPosMeasure
  have hPe : IsClassicalElliptic 2 (ContMDiffMap.complexifyLinearMap D.val) :=
    (isClassicalElliptic_complexifyLinearMap_iff D.property).2 fun x ξ hξ ↦ (hD x ξ hξ).ne
  have hQ : ∑ i, (e i).chartQuantization (he i) (θ i) (φ i) (d i) ∈
      classicalPseudodifferentialOperators (2 * σ) := Submodule.sum_mem _ fun i _ ↦
    (e i).chartQuantization_mem_classicalPseudodifferentialOperators (he i) _ _ _
  -- The remainder of Seeley's description gains every order from `L²(M, μ)`.
  obtain ⟨T', -, hT'Q, hT'⟩ :=
    hPe.exists_mem_classicalPseudodifferentialOperators_posPow_of_eq_sub two_pos hA h hpos hker hQ
      fun s ↦ by
        obtain ⟨S, hS⟩ := H (s / 2)
        obtain ⟨S', hS'⟩ := exists_chartSobolevToLp_eq_of_div_two s S
        refine ⟨S', fun u hu ↦ ?_⟩
        obtain ⟨hx, hEq⟩ := hS (toChartSobolevSpace he φ (2 * σ) u)
        have e1 : A.posPow hA h σ ⟨_, hx⟩ = A.posPow hA h σ ⟨_, hu⟩ := by
          congr 2
          rw [chartSobolevToLp_toChartSobolevSpace, ContMDiffMap.toL2_apply]
        rw [e1, chartSobolevQuantization_toChartSobolevSpace_eq_sum_chartQuantization he _ _ hφ,
          chartSobolevToLp_toChartSobolevSpace, chartSobolevToLp_toChartSobolevSpace] at hEq
        rw [hEq, hS', ContMDiffMap.toL2_apply, ContMDiffMap.toL2_apply]
  -- `T` is the operator `T'` describing `A^σ` on smooth functions.
  obtain rfl : T = T' := LinearMap.ext fun u ↦ ContMDiffMap.toL2_injective μ <| by
    obtain ⟨hu, hTu⟩ := hT u
    obtain ⟨hu', hT'u⟩ := hT' u
    rw [← hTu, ← hT'u]
  exact hT'Q

include hpos hker in
/-- The negative powers $`A^{-\sigma}`, $`0 < \sigma < 1`, of an operator of Laplace type are
classical pseudodifferential operators of order $`-2 \sigma` on smooth functions. -/
private theorem exists_mem_classicalPseudodifferentialOperators_negPow_of_lt_one [NeZero n]
    (hD : ∀ (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ), ξ ≠ 0 →
      smoothPrincipalSymbol 𝓘(ℝ, CoordinateSpace n) BoundarylessManifold.isInteriorPoint D ξ < 0)
    {σ : ℝ≥0} (hσ : 0 < σ) (hσ1 : σ < 1) :
    ∃ T : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
        C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯,
      T ∈ classicalPseudodifferentialOperators (-(2 * σ)) ∧
      ∀ u, (chartSobolevRealization hμ he φ hφ (ContMDiffMap.complexifyLinearMap D.val)
          (zero_le_two : (0 : ℝ) ≤ 2)).negPow hA h σ (ContMDiffMap.toL2 μ u) =
        ContMDiffMap.toL2 μ (T u) := by
  have hPe : IsClassicalElliptic 2 (ContMDiffMap.complexifyLinearMap D.val) :=
    (isClassicalElliptic_complexifyLinearMap_iff D.property).2 fun x ξ hξ ↦ (hD x ξ hξ).ne
  obtain ⟨ψ, θ, -, hψ, hθ, -⟩ := TestFunction.exists_nested_cutoffs (n := ⊤) φ
  replace hθ := fun i ↦ (hθ i).self_of_nhdsSet
  -- Seeley's chart quantization `Q = ∑ᵢ θᵢ Op(cᵢ) φᵢ` of `A^{-σ}`.
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, c, hc, -, -, H⟩ :=
    exists_negPow_chartSobolevRealization_eq_chartSobolevQuantization_classicalSymbol_sub hμ he hφ
      hD hψ hθ hA h hpos hker hσ hσ1
  -- Its remainders gain every order from `L²(M, μ)`.
  obtain ⟨T, hTmem, -, hT⟩ :=
    hPe.exists_mem_classicalPseudodifferentialOperators_negPow_of_eq_chartSobolevQuantization_sub
      two_pos hA h hpos hker (by ring) hc H
  exact ⟨T, hTmem, hT⟩

include hpos hker in
/-- *The positive powers of an operator of Laplace type are classical pseudodifferential operators.*
Let {lean}`D` be a real differential operator of order at most $`2` on a compact manifold of
positive dimension whose geometric principal symbol is negative definite, and suppose that the
realization $`A` of its complexification $`P` in $`L^2(M, \mu)` with domain $`H^2(M)` is
self-adjoint, strictly positive and has compact resolvent. For every real $`\sigma \ge 0` there is a
classical pseudodifferential operator $`T` of order $`2 \sigma` which is $`A^{\sigma}` on smooth
functions: every smooth $`u` lies in the domain of $`A^{\sigma}`, and $`A^{\sigma} u = T u`. -/
theorem exists_mem_classicalPseudodifferentialOperators_posPow_chartSobolevRealization [NeZero n]
    (hD : ∀ (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ), ξ ≠ 0 →
      smoothPrincipalSymbol 𝓘(ℝ, CoordinateSpace n) BoundarylessManifold.isInteriorPoint D ξ < 0)
    (σ : ℝ≥0) :
    ∃ T : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
        C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯,
      T ∈ classicalPseudodifferentialOperators (2 * σ) ∧
      ∀ u, ∃ hu : ContMDiffMap.toL2 (I := 𝓘(ℝ, CoordinateSpace n)) μ u ∈
          ((chartSobolevRealization hμ he φ hφ (ContMDiffMap.complexifyLinearMap D.val)
            (zero_le_two : (0 : ℝ) ≤ 2)).posPow hA h σ).domain,
        (chartSobolevRealization hμ he φ hφ (ContMDiffMap.complexifyLinearMap D.val)
          (zero_le_two : (0 : ℝ) ≤ 2)).posPow hA h σ ⟨_, hu⟩ = ContMDiffMap.toL2 μ (T u) :=
  -- The fractional negative powers are classical, hence so are all positive powers.
  exists_mem_classicalPseudodifferentialOperators_posPow_of_forall_lt_one hA h hpos hker
    (complexifyLinearMap_mem_classicalPseudodifferentialOperators D.property) (fun _ hτ hτ1 ↦
      exists_mem_classicalPseudodifferentialOperators_negPow_of_lt_one hA h hpos hker hD hτ hτ1) σ

include hpos hker in
/-- *The negative powers of an operator of Laplace type are classical pseudodifferential operators.*
Let {lean}`D` be a real differential operator of order at most $`2` on a compact manifold of
positive dimension whose geometric principal symbol is negative definite, and suppose that the
realization $`A` of its complexification in $`L^2(M, \mu)` with domain $`H^2(M)` is self-adjoint,
strictly positive and has compact resolvent. For every real $`\sigma \ge 0` there is a classical
pseudodifferential operator $`T` of order $`-2 \sigma` which is $`A^{-\sigma}` on smooth functions:
$`A^{-\sigma} u = T u` for every smooth $`u`. -/
theorem exists_mem_classicalPseudodifferentialOperators_negPow_chartSobolevRealization [NeZero n]
    (hD : ∀ (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ), ξ ≠ 0 →
      smoothPrincipalSymbol 𝓘(ℝ, CoordinateSpace n) BoundarylessManifold.isInteriorPoint D ξ < 0)
    (σ : ℝ≥0) :
    ∃ T : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
        C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯,
      T ∈ classicalPseudodifferentialOperators (-(2 * σ)) ∧
      ∀ u, (chartSobolevRealization hμ he φ hφ (ContMDiffMap.complexifyLinearMap D.val)
          (zero_le_two : (0 : ℝ) ≤ 2)).negPow hA h σ (ContMDiffMap.toL2 μ u) =
        ContMDiffMap.toL2 μ (T u) :=
  -- The fractional negative powers are classical, hence so are all negative powers.
  exists_mem_classicalPseudodifferentialOperators_negPow_of_forall_lt_one hA h hpos (fun _ hτ hτ1 ↦
    exists_mem_classicalPseudodifferentialOperators_negPow_of_lt_one hA h hpos hker hD hτ hτ1) σ

/-! ### Principal symbols of the powers -/

include hpos hker in
/-- *The principal symbol of the positive powers of an operator of Laplace type.* Let {lean}`D` be a
real differential operator of order at most $`2` on a compact manifold of positive dimension whose
geometric principal symbol is negative definite, and suppose that the realization $`A` of its
complexification $`P` in $`L^2(M, \mu)` with domain $`H^2(M)` is self-adjoint, strictly positive and
has compact resolvent. Let $`\sigma \ge 0` and {lean}`T` an operator on smooth functions which is
$`A^{\sigma}` there, as in
{name}`TauCeti.exists_mem_classicalPseudodifferentialOperators_posPow_chartSobolevRealization`. Then
at every nonzero covector $`\xi \in T^*_x M` the principal symbol of order $`2 \sigma` of {lean}`T`
is $`(-\sigma(D)(\xi))^{\sigma}`, the {lean}`σ`-th power of the principal symbol
$`\sigma_2(P)(x, \xi) = -\sigma(D)(\xi) > 0` of $`P`. -/
theorem classicalPrincipalSymbol_eq_rpow_of_posPow_chartSobolevRealization [NeZero n]
    (hD : ∀ (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ), ξ ≠ 0 →
      smoothPrincipalSymbol 𝓘(ℝ, CoordinateSpace n) BoundarylessManifold.isInteriorPoint D ξ < 0)
    {σ : ℝ≥0} {T : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hT : ∀ u, ∃ hu : ContMDiffMap.toL2 (I := 𝓘(ℝ, CoordinateSpace n)) μ u ∈
        ((chartSobolevRealization hμ he φ hφ (ContMDiffMap.complexifyLinearMap D.val)
          (zero_le_two : (0 : ℝ) ≤ 2)).posPow hA h σ).domain,
      (chartSobolevRealization hμ he φ hφ (ContMDiffMap.complexifyLinearMap D.val)
        (zero_le_two : (0 : ℝ) ≤ 2)).posPow hA h σ ⟨_, hu⟩ = ContMDiffMap.toL2 μ (T u))
    (x : M) {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ} (hξ : ξ ≠ 0) :
    classicalPrincipalSymbol (2 * σ) T x ξ =
      ((-smoothPrincipalSymbol 𝓘(ℝ, CoordinateSpace n) BoundarylessManifold.isInteriorPoint D ξ) ^
        (σ : ℝ) : ℝ) := by
  obtain ⟨ψ, θ, -, hψ, hθ, -⟩ := TestFunction.exists_nested_cutoffs (n := ⊤) φ
  replace hθ := fun i ↦ (hθ i).self_of_nhdsSet
  -- Seeley's chart quantization `Q = ∑ᵢ θᵢ Op(dᵢ) φᵢ` of `A^σ`, which differs from `T` by an
  -- operator of order `-∞`.
  obtain ⟨_, _, _, _, _, _, hb, hk, _, _, hq, heq, d, hd, -, hdp, H⟩ :=
    exists_posPow_chartSobolevRealization_eq_chartSobolevQuantization_classicalSymbol_sub hμ he hφ
      hD hψ hθ hA h hpos hker σ
  have hTQ := sub_sum_chartQuantization_mem_smoothingPseudodifferentialOperators_of_posPow hA h
    hpos hker hD hd H hT
  rw [← add_sub_cancel (∑ i, (e i).chartQuantization (he i) (θ i) (φ i) (d i)) T,
    classicalPrincipalSymbol_add_of_mem_sub_one
      (smoothingPseudodifferentialOperators_le_classicalPseudodifferentialOperators _ hTQ)]
  exact classicalPrincipalSymbol_sum_chartQuantization he hφ hD hψ hθ hb hk hq heq hdp x hξ

include hpos hker in
/-- *The principal symbol of the negative powers of an operator of Laplace type.* Let {lean}`D`,
$`P` and $`A` be as in
{name}`TauCeti.classicalPrincipalSymbol_eq_rpow_of_posPow_chartSobolevRealization`, $`\sigma \ge 0`,
and {lean}`T` an operator on smooth functions which is $`A^{-\sigma}` there, as in
{name}`TauCeti.exists_mem_classicalPseudodifferentialOperators_negPow_chartSobolevRealization`. Then
at every nonzero covector $`\xi \in T^*_x M` the principal symbol of order $`-2 \sigma` of {lean}`T`
is $`(-\sigma(D)(\xi))^{-\sigma}`. -/
theorem classicalPrincipalSymbol_eq_rpow_neg_of_negPow_chartSobolevRealization [NeZero n]
    (hD : ∀ (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ), ξ ≠ 0 →
      smoothPrincipalSymbol 𝓘(ℝ, CoordinateSpace n) BoundarylessManifold.isInteriorPoint D ξ < 0)
    {σ : ℝ≥0} {T : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hT : ∀ u, (chartSobolevRealization hμ he φ hφ (ContMDiffMap.complexifyLinearMap D.val)
        (zero_le_two : (0 : ℝ) ≤ 2)).negPow hA h σ (ContMDiffMap.toL2 μ u) =
      ContMDiffMap.toL2 μ (T u))
    (x : M) {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ} (hξ : ξ ≠ 0) :
    classicalPrincipalSymbol (-(2 * σ)) T x ξ =
      ((-smoothPrincipalSymbol 𝓘(ℝ, CoordinateSpace n) BoundarylessManifold.isInteriorPoint D ξ) ^
        (-(σ : ℝ)) : ℝ) := by
  have := hμ.isPositiveDensityMeasure.isOpenPosMeasure
  have hinj := ContMDiffMap.toL2_injective (I := 𝓘(ℝ, CoordinateSpace n)) μ
  -- `T` is classical of order `-2 σ`, being the operator describing `A^{-σ}` on smooth functions.
  obtain ⟨T', hT'mem, hT'⟩ :=
    exists_mem_classicalPseudodifferentialOperators_negPow_chartSobolevRealization hA h hpos hker
      hD σ
  obtain rfl : T = T' := LinearMap.ext fun u ↦ hinj (by rw [← hT, ← hT'])
  -- The operator `U` describing `A^σ` is a right inverse of `T`, so the principal symbols of `T`
  -- and `U` are inverse.
  obtain ⟨U, hUmem, hU⟩ :=
    exists_mem_classicalPseudodifferentialOperators_posPow_chartSobolevRealization hA h hpos hker
      hD σ
  have hcomp : T ∘ₗ U = LinearMap.id := LinearMap.ext fun u ↦ hinj <| by
    obtain ⟨hu, hUu⟩ := hU u
    rw [LinearMap.comp_apply, LinearMap.id_apply, ← hT]
    exact ((LinearPMap.posPow_apply_eq_iff hpos hker σ _ _).1 hUu).symm
  have h1 := classicalPrincipalSymbol_mul_classicalPrincipalSymbol_of_comp_sub_id_mem hT'mem
    (by rwa [neg_neg]) (by rw [hcomp, sub_self]; exact zero_mem _) hξ
  rw [neg_neg, classicalPrincipalSymbol_eq_rpow_of_posPow_chartSobolevRealization hA h hpos hker
    hD hU x hξ] at h1
  rw [eq_inv_of_mul_eq_one_left h1, Real.rpow_neg (neg_pos.2 (hD x ξ hξ)).le, Complex.ofReal_inv]

section LaplaceType

open Bundle

variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)] {c : ℝ}

include hpos hker in
/-- *The principal symbol of the positive powers of an operator of Laplace type*, in terms of the
metric. If $`\sigma(D)(\xi) = -c \|\xi\|^2` ({name}`TauCeti.IsLaplaceType`), then an operator
{lean}`T` on smooth functions which is $`A^{\sigma}` there has principal symbol
$`c^{\sigma} \|\xi\|^{2 \sigma}` of order $`2 \sigma` at every nonzero covector $`\xi \in T^*_x M`.
For instance, if $`A` is the realization of $`1 - \Delta` for a Riemannian metric, then
$`A^{\sigma}` has principal symbol $`\|\xi\|^{2 \sigma}`. -/
theorem IsLaplaceType.classicalPrincipalSymbol_eq_of_posPow_chartSobolevRealization [NeZero n]
    (hL : IsLaplaceType D c) {σ : ℝ≥0}
    {T : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hT : ∀ u, ∃ hu : ContMDiffMap.toL2 (I := 𝓘(ℝ, CoordinateSpace n)) μ u ∈
        ((chartSobolevRealization hμ he φ hφ (ContMDiffMap.complexifyLinearMap D.val)
          (zero_le_two : (0 : ℝ) ≤ 2)).posPow hA h σ).domain,
      (chartSobolevRealization hμ he φ hφ (ContMDiffMap.complexifyLinearMap D.val)
        (zero_le_two : (0 : ℝ) ≤ 2)).posPow hA h σ ⟨_, hu⟩ = ContMDiffMap.toL2 μ (T u))
    (x : M) {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ} (hξ : ξ ≠ 0) :
    classicalPrincipalSymbol (2 * σ) T x ξ = (c ^ (σ : ℝ) * ‖ξ‖ ^ (2 * (σ : ℝ)) : ℝ) := by
  rw [classicalPrincipalSymbol_eq_rpow_of_posPow_chartSobolevRealization hA h hpos hker
      (fun _ _ hξ ↦ hL.smoothPrincipalSymbol_lt_zero _ hξ) hT x hξ, hL.smoothPrincipalSymbol_eq,
    neg_neg, Real.mul_rpow hL.pos.le (by positivity), ← Real.rpow_natCast,
    ← Real.rpow_mul (x := ‖ξ‖) (by positivity), Nat.cast_ofNat]

include hpos hker in
/-- *The principal symbol of the negative powers of an operator of Laplace type*, in terms of the
metric. If $`\sigma(D)(\xi) = -c \|\xi\|^2` ({name}`TauCeti.IsLaplaceType`), then an operator
{lean}`T` on smooth functions which is $`A^{-\sigma}` there has principal symbol
$`c^{-\sigma} \|\xi\|^{-2 \sigma}` of order $`-2 \sigma` at every nonzero covector
$`\xi \in T^*_x M`. -/
theorem IsLaplaceType.classicalPrincipalSymbol_eq_of_negPow_chartSobolevRealization [NeZero n]
    (hL : IsLaplaceType D c) {σ : ℝ≥0}
    {T : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hT : ∀ u, (chartSobolevRealization hμ he φ hφ (ContMDiffMap.complexifyLinearMap D.val)
        (zero_le_two : (0 : ℝ) ≤ 2)).negPow hA h σ (ContMDiffMap.toL2 μ u) =
      ContMDiffMap.toL2 μ (T u))
    (x : M) {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ} (hξ : ξ ≠ 0) :
    classicalPrincipalSymbol (-(2 * σ)) T x ξ =
      (c ^ (-(σ : ℝ)) * ‖ξ‖ ^ (-(2 * (σ : ℝ))) : ℝ) := by
  rw [classicalPrincipalSymbol_eq_rpow_neg_of_negPow_chartSobolevRealization hA h hpos hker
      (fun _ _ hξ ↦ hL.smoothPrincipalSymbol_lt_zero _ hξ) hT x hξ, hL.smoothPrincipalSymbol_eq,
    neg_neg, Real.mul_rpow hL.pos.le (by positivity), ← Real.rpow_natCast,
    ← Real.rpow_mul (x := ‖ξ‖) (by positivity), Nat.cast_ofNat, mul_neg]

end LaplaceType

end Core

end TauCeti
