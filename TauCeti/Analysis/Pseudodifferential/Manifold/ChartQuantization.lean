/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.CoordinateChange.Chart
public import TauCeti.Analysis.Pseudodifferential.Manifold.Basic
public import TauCeti.Analysis.Pseudodifferential.Symbol.Classical.SmulLeft
public import TauCeti.Geometry.Manifold.DifferentialOperator.ChartCompression.Schwartz
import TauCeti.Algebra.GroupWithZero.Indicator
import TauCeti.Geometry.Manifold.MFDeriv.ModelChart
import scripts.DocRoles

set_option doc.verso true

/-!
# Quantizing a symbol in a chart of a manifold

Let $`M` be a manifold modelled on $`\mathbb{R}^n`, $`e` a chart of its maximal smooth atlas,
$`\varphi` and $`\psi` cutoffs with compact supports in the chart target and $`a` a classical symbol
of order $`m` on $`\mathbb{R}^n`. The *chart quantization* of $`a` is the operator

$`u \mapsto (\varphi \cdot \operatorname{Op}(a) (\psi \cdot (u \circ e^{-1}))) \circ e`

on the complex-valued smooth functions on $`M`, extended by $`0` off the chart source
({forward}`OpenPartialHomeomorph.chartQuantization`). This is how a pseudodifferential operator on
$`M` is assembled from local data: for a finite atlas $`e_i` with cutoffs $`\varphi_i`, $`\psi_i`
and local symbols $`a_i`, the patched operator is $`\sum_i \operatorname{Op}_{e_i}(a_i)`.

The main result is that a chart quantization is a classical pseudodifferential operator of order
$`m` in the sense of {name}`TauCeti.classicalPseudodifferentialOperators`, defined by its
compressions to every chart of the maximal atlas
({forward}`OpenPartialHomeomorph.chartQuantization_mem_classicalPseudodifferentialOperators`). Since
these operators form a submodule, so are the finite sums $`\sum_i \operatorname{Op}_{e_i}(a_i)`.

The compression of the chart quantization in a second chart $`e'`, by cutoffs $`\varphi'` and
$`\psi'`, is the operator
$`u \mapsto \Phi \cdot \operatorname{Op}(a) ((\Psi u) \circ \kappa^{-1}) \circ \kappa` for the
transition map $`\kappa = e \circ e'^{-1}` and the cutoffs
$`\Phi = \varphi' \cdot (\varphi \circ \kappa)` and $`\Psi = \psi' \cdot (\psi \circ \kappa)` on the
chart overlap. By the change of coordinates theorem between open sets
({name}`TauCeti.ClassicalSymbol.exists_smul_quantizeSchwartzValue_comp_eq`) it is
$`\operatorname{Op}(b)` for a classical symbol $`b` of order $`m` whose principal symbol is

$`\sigma(b)(x, \xi) = \varphi'(x) \varphi(\kappa(x)) \psi'(x) \psi(\kappa(x)) \sigma(a)(\kappa(x), (D\kappa(x)^*)^{-1} \xi)`

on the overlap and vanishes off it
({forward}`OpenPartialHomeomorph.exists_complexChartCompression_chartQuantization_eq`). The complete
change of coordinates between open sets
({name}`TauCeti.Symbol.exists_isAsymptoticSum_kuranishiTerm_and_smul_quantizeSchwartzValue_comp_eq`)
describes the full symbol: $`b \sim \sum_k \Phi T_k(a)` for the terms $`T_k(a) = `
{name}`TauCeti.kuranishiTerm` $`(\kappa, \Psi, a, k)` of order $`m - k`
({forward}`OpenPartialHomeomorph.exists_isAsymptoticSum_complexChartCompression_chartQuantization_eq`).

## Main definitions

* {forward}`OpenPartialHomeomorph.chartQuantization`: the quantization $`\operatorname{Op}_e(a)` of
  a classical symbol $`a` in a chart $`e`, localized by cutoffs $`\varphi` and $`\psi`.

## Main results

* {forward}`OpenPartialHomeomorph.isProperlySupported_chartQuantization`: a chart quantization is
  properly supported.
* {forward}`OpenPartialHomeomorph.chartQuantization_smulLeft`: multiplying the symbol by a function
  $`\theta` equal to $`1` on the support of $`\varphi` does not change the chart quantization.
* {forward}`OpenPartialHomeomorph.chartQuantization_eq_mulLeft_comp_comp_mulLeft`: localization, the
  chart quantization of the symbol of a chart compression of $`P` by $`\varphi` and $`\psi` is
  $`\varphi P \psi`, with the cutoffs read on $`M`. Localized by arbitrary cutoffs $`\varphi_1` and
  $`\psi_1` it is $`\varphi_1 \varphi P \psi_1 \psi`
  ({forward}`OpenPartialHomeomorph.chartQuantization_eq_mulLeft_mul_comp_comp_mulLeft_mul`), hence
  $`\varphi_1 P \psi_1` when $`\varphi` and $`\psi` equal $`1` on the supports of $`\varphi_1` and
  $`\psi_1`
  ({forward}`OpenPartialHomeomorph.chartQuantization_eq_mulLeft_comp_comp_mulLeft_of_eq_one`).
* {forward}`OpenPartialHomeomorph.chartQuantization_eq_of_eqOn_symm`: the chart quantization only
  depends on the inverse of the chart over the supports of the cutoffs.
* {forward}`OpenPartialHomeomorph.exists_complexChartCompression_chartQuantization_eq`: the
  compression of a chart quantization in any chart is the quantization of a classical symbol of the
  same order, with principal symbol transformed by the cotangent map of the transition map.
* {forward}`OpenPartialHomeomorph.exists_isAsymptoticSum_complexChartCompression_chartQuantization_eq`:
  the full symbol of that compression is the complete expansion of the change of coordinates.
* {forward}`OpenPartialHomeomorph.chartQuantization_mem_classicalPseudodifferentialOperators`: a
  chart quantization of a classical symbol of order $`m` is a classical pseudodifferential operator
  of order $`m`.

## References

* L. Hörmander, _The Analysis of Linear Partial Differential Operators III_, §18.1, Theorem 18.1.17
  and Definition 18.1.20.
* M. Taylor, _Pseudodifferential Operators: Four Lectures at MSRI_ (2008), Lecture I, §8.
* R. Melrose, _Introduction to Microlocal Analysis_, §5.3.
-/

public section

noncomputable section

open Set Filter TauCeti
open scoped ContDiff Manifold Distributions SchwartzMap Topology

namespace OpenPartialHomeomorph

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] {e : OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M) {m : ℝ}

include he

/-! ### The chart quantization -/

/-- The pullback by {lean}`ψ` of the Schwartz function $`\psi_1 \cdot (u \circ e^{-1})`, read on
{lean}`M`, is $`\psi_1 \psi u`, with the cutoffs read on {lean}`M` through the chart and extended by
$`0`. -/
theorem complexCutoffPullback_cutoffPushforwardSchwartz_eq_mul
    (ψ ψ₁ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    e.complexCutoffPullback he ψ (ContMDiffMap.ofContDiff (e.cutoffPushforwardSchwartz he ψ₁ u)
      ((e.cutoffPushforwardSchwartz he ψ₁ u).smooth ⊤)) =
      e.complexCutoffPullback he ψ₁ 1 * e.complexCutoffPullback he ψ 1 * u := by
  ext q
  by_cases hq : q ∈ e.source
  · simp only [ContMDiffMap.coe_mul, Pi.mul_apply, complexCutoffPullback_apply_of_mem he _ _ hq,
      ContMDiffMap.coe_ofContDiff, cutoffPushforwardSchwartz_apply, e.left_inv hq,
      ContMDiffMap.coe_one, Pi.one_apply, Complex.real_smul]
    ring
  · simp [complexCutoffPullback_apply_of_notMem he _ _ hq]

/-- For a cutoff {lean}`ψ₁` equal to $`1` on the support of {lean}`ψ`, the pullback by {lean}`ψ` of
the Schwartz function $`\psi_1 \cdot (u \circ e^{-1})`, read on {lean}`M`, is $`\psi u`, with
{lean}`ψ` read on {lean}`M` through the chart. -/
theorem complexCutoffPullback_cutoffPushforwardSchwartz {ψ ψ₁ : 𝓓(⟨e.target, e.open_target⟩, ℝ)}
    (hψ₁ : EqOn ψ₁ 1 (tsupport ψ)) (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    e.complexCutoffPullback he ψ (ContMDiffMap.ofContDiff (e.cutoffPushforwardSchwartz he ψ₁ u)
      ((e.cutoffPushforwardSchwartz he ψ₁ u).smooth ⊤)) = e.complexCutoffPullback he ψ 1 * u := by
  rw [complexCutoffPullback_cutoffPushforwardSchwartz_eq_mul,
    mul_comm (e.complexCutoffPullback he ψ₁ 1),
    complexCutoffPullback_one_mul_complexCutoffPullback_one_of_tsupport_subset he fun y hy ↦ hψ₁ hy]

/-- The *quantization of a classical symbol {lean}`a` in the chart {lean}`e`*, localized by cutoffs
{lean}`φ` and {lean}`ψ` with compact supports in the chart target: the operator
$`u \mapsto (\varphi \cdot \operatorname{Op}(a) (\psi \cdot (u \circ e^{-1}))) \circ e` on the
complex-valued smooth functions on {lean}`M`, extended by $`0` off the chart source. Here
$`\operatorname{Op}(a)` is the left quantization of {lean}`a` on Schwartz functions. -/
def chartQuantization (φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) (a : ClassicalSymbol n ℂ ℂ m) :
    C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ where
  toFun u := e.complexCutoffPullback he φ (ContMDiffMap.ofContDiff
    (quantizeSchwartzValue a.toSymbol.coefficient (cutoffPushforwardSchwartz he ψ u))
    (a.toSymbol.contDiff_quantizeSchwartzValue _))
  map_add' u u' := by
    rw [← map_add]
    congr 1
    ext x
    obtain ⟨C, -, hC⟩ := a.toSymbol.exists_bound_coefficient_slice x
    rw [ContMDiffMap.coe_add, Pi.add_apply, ContMDiffMap.coe_ofContDiff,
      ContMDiffMap.coe_ofContDiff, ContMDiffMap.coe_ofContDiff,
      ← quantizeSchwartzValue_add_right
        (a.toSymbol.continuous_coefficient_slice x).aestronglyMeasurable hC]
    rw [map_add]
  map_smul' c u := by
    rw [RingHom.id_apply, ← map_smul]
    congr 1
    ext x
    rw [ContMDiffMap.complex_smul_apply, ContMDiffMap.coe_ofContDiff, ContMDiffMap.coe_ofContDiff,
      ← smul_eq_mul, ← quantizeSchwartzValue_smul_right]
    rw [map_smul]

/-- The chart quantization of {lean}`a` is the pullback through the cutoff {lean}`φ` of
$`\operatorname{Op}(a) v`, for the Schwartz function $`v = \psi \cdot (u \circ e^{-1})`. -/
theorem chartQuantization_eq_complexCutoffPullback (φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ))
    (a : ClassicalSymbol n ℂ ℂ m) (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    e.chartQuantization he φ ψ a u =
      e.complexCutoffPullback he φ (ContMDiffMap.ofContDiff
        (quantizeSchwartzValue a.toSymbol.coefficient (cutoffPushforwardSchwartz he ψ u))
        (a.toSymbol.contDiff_quantizeSchwartzValue _)) :=
  (rfl)

/-- On the chart source, the chart quantization of {lean}`a` is
$`\varphi \cdot \operatorname{Op}(a) v` read through the chart, for the Schwartz function
$`v = \psi \cdot (u \circ e^{-1})`. -/
theorem chartQuantization_apply_of_mem (φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ))
    (a : ClassicalSymbol n ℂ ℂ m) (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯)
    {v : 𝓢(CoordinateSpace n, ℂ)} (hv : ∀ y, v y = ψ y • u (e.symm y)) {p : M}
    (hp : p ∈ e.source) :
    e.chartQuantization he φ ψ a u p =
      φ (e p) • quantizeSchwartzValue a.toSymbol.coefficient v (e p) := by
  have hv' : cutoffPushforwardSchwartz he ψ u = v :=
    SchwartzMap.ext fun y ↦ by rw [cutoffPushforwardSchwartz_apply, hv]
  simp only [chartQuantization, LinearMap.coe_mk, AddHom.coe_mk,
    complexCutoffPullback_apply_of_mem he _ _ hp, ContMDiffMap.coe_ofContDiff, hv']

/-- Off the chart source, the chart quantization vanishes. -/
theorem chartQuantization_apply_of_notMem (φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ))
    (a : ClassicalSymbol n ℂ ℂ m) (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) {p : M}
    (hp : p ∉ e.source) : e.chartQuantization he φ ψ a u p = 0 :=
  complexCutoffPullback_apply_of_notMem he _ _ hp

/-- The chart quantization only depends on the full symbol: classical symbols of possibly different
orders with the same full symbol have the same chart quantization. -/
theorem chartQuantization_congr (φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) {m' : ℝ}
    {a : ClassicalSymbol n ℂ ℂ m} {b : ClassicalSymbol n ℂ ℂ m'}
    (h : a.toSymbol.coefficient = b.toSymbol.coefficient) :
    e.chartQuantization he φ ψ a = e.chartQuantization he φ ψ b := by
  ext u p
  by_cases hp : p ∈ e.source
  · rw [chartQuantization_apply_of_mem he φ ψ a u (cutoffPushforwardSchwartz_apply he ψ u) hp,
      chartQuantization_apply_of_mem he φ ψ b u (cutoffPushforwardSchwartz_apply he ψ u) hp, h]
  · rw [chartQuantization_apply_of_notMem he φ ψ a u hp,
      chartQuantization_apply_of_notMem he φ ψ b u hp]

/-- The chart quantization is additive in the full symbol, also for classical symbols of different
orders: if the full symbol of {lean}`a` is the sum of those of {lean}`b` and {lean}`c`, then
$`\operatorname{Op}_e(a) = \operatorname{Op}_e(b) + \operatorname{Op}_e(c)`. -/
theorem chartQuantization_eq_add (φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) {m₁ m₂ : ℝ}
    {a : ClassicalSymbol n ℂ ℂ m} {b : ClassicalSymbol n ℂ ℂ m₁} {c : ClassicalSymbol n ℂ ℂ m₂}
    (h : a.toSymbol.coefficient = b.toSymbol.coefficient + c.toSymbol.coefficient) :
    e.chartQuantization he φ ψ a = e.chartQuantization he φ ψ b + e.chartQuantization he φ ψ c := by
  ext u p
  rw [LinearMap.add_apply, ContMDiffMap.coe_add, Pi.add_apply]
  by_cases hp : p ∈ e.source
  · rw [chartQuantization_apply_of_mem he φ ψ a u (cutoffPushforwardSchwartz_apply he ψ u) hp,
      chartQuantization_apply_of_mem he φ ψ b u (cutoffPushforwardSchwartz_apply he ψ u) hp,
      chartQuantization_apply_of_mem he φ ψ c u (cutoffPushforwardSchwartz_apply he ψ u) hp, h,
      Symbol.quantizeSchwartzValue_coefficient_add, smul_add]
  · rw [chartQuantization_apply_of_notMem he φ ψ a u hp,
      chartQuantization_apply_of_notMem he φ ψ b u hp,
      chartQuantization_apply_of_notMem he φ ψ c u hp, add_zero]

/-- The chart quantization is homogeneous in the full symbol, also for classical symbols of
different orders: if the full symbol of {lean}`a` is {lean}`c` times that of {lean}`b`, then
$`\operatorname{Op}_e(a) = c \cdot \operatorname{Op}_e(b)`. -/
theorem chartQuantization_eq_smul (φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) {m₁ : ℝ}
    {a : ClassicalSymbol n ℂ ℂ m} {b : ClassicalSymbol n ℂ ℂ m₁} (c : ℂ)
    (h : a.toSymbol.coefficient = c • b.toSymbol.coefficient) :
    e.chartQuantization he φ ψ a = c • e.chartQuantization he φ ψ b := by
  ext u p
  rw [LinearMap.smul_apply, ContMDiffMap.complex_smul_apply]
  by_cases hp : p ∈ e.source
  · rw [chartQuantization_apply_of_mem he φ ψ a u (cutoffPushforwardSchwartz_apply he ψ u) hp,
      chartQuantization_apply_of_mem he φ ψ b u (cutoffPushforwardSchwartz_apply he ψ u) hp, h,
      quantizeSchwartzValue_smul_left, smul_eq_mul, Complex.real_smul, Complex.real_smul]
    ring
  · rw [chartQuantization_apply_of_notMem he φ ψ a u hp,
      chartQuantization_apply_of_notMem he φ ψ b u hp, mul_zero]

/-- The chart quantization is additive in the symbol:
$`\operatorname{Op}_e(a + b) = \operatorname{Op}_e(a) + \operatorname{Op}_e(b)`. -/
@[simp]
theorem chartQuantization_add (φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ))
    (a b : ClassicalSymbol n ℂ ℂ m) :
    e.chartQuantization he φ ψ (a + b) =
      e.chartQuantization he φ ψ a + e.chartQuantization he φ ψ b :=
  chartQuantization_eq_add he φ ψ (by rw [ClassicalSymbol.toSymbol_add, Symbol.coefficient_add])

/-- The chart quantization is homogeneous in the symbol:
$`\operatorname{Op}_e(c \cdot a) = c \cdot \operatorname{Op}_e(a)`. -/
@[simp]
theorem chartQuantization_smul (φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) (c : ℂ)
    (a : ClassicalSymbol n ℂ ℂ m) :
    e.chartQuantization he φ ψ (c • a) = c • e.chartQuantization he φ ψ a :=
  chartQuantization_eq_smul he φ ψ c
    (by rw [ClassicalSymbol.toSymbol_smul, Symbol.coefficient_smul])

/-- The chart quantization of the zero symbol is zero. -/
@[simp]
theorem chartQuantization_zero (φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) :
    e.chartQuantization he φ ψ (0 : ClassicalSymbol n ℂ ℂ m) = 0 := by
  rw [← zero_smul ℂ (0 : ClassicalSymbol n ℂ ℂ m), chartQuantization_smul, zero_smul]

/-- *Localizing the symbol of a chart quantization.* If {lean}`θ` is equal to $`1` on the support of
{lean}`φ`, the chart quantization of $`\theta a` by {lean}`φ` and {lean}`ψ` is that of {lean}`a`,
since $`\operatorname{Op}(\theta a) = \theta \operatorname{Op}(a)` and $`\varphi \theta = \varphi`.
-/
theorem chartQuantization_smulLeft (φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ))
    {θ : CoordinateSpace n → ℂ} (hθ : ContDiff ℝ ∞ θ) (hθφ : ∀ y ∈ tsupport φ, θ y = 1)
    (a : ClassicalSymbol n ℂ ℂ m) :
    e.chartQuantization he φ ψ (ClassicalSymbol.smulLeft hθ a) = e.chartQuantization he φ ψ a := by
  ext u p
  by_cases hp : p ∈ e.source
  · rw [chartQuantization_apply_of_mem he φ ψ _ u (cutoffPushforwardSchwartz_apply he ψ u) hp,
      chartQuantization_apply_of_mem he φ ψ a u (cutoffPushforwardSchwartz_apply he ψ u) hp,
      ClassicalSymbol.toSymbol_smulLeft, Symbol.quantizeSchwartzValue_smulLeft]
    by_cases hφp : φ (e p) = 0
    · simp [hφp]
    · rw [hθφ _ (subset_tsupport _ hφp), one_smul]
  · rw [chartQuantization_apply_of_notMem he φ ψ _ u hp,
      chartQuantization_apply_of_notMem he φ ψ a u hp]

/-- *Changing the chart of a chart quantization.* If two charts have the same inverse on the
supports of the cutoffs {lean}`φ` and {lean}`ψ`, read as test functions on both chart targets, then
the quantizations of {lean}`a` in either chart are the same operator. -/
theorem chartQuantization_eq_of_eqOn_symm {e' : OpenPartialHomeomorph M (CoordinateSpace n)}
    (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} {φ' ψ' : 𝓓(⟨e'.target, e'.open_target⟩, ℝ)}
    (hφφ' : (φ : CoordinateSpace n → ℝ) = φ') (hψψ' : (ψ : CoordinateSpace n → ℝ) = ψ')
    (h : EqOn e.symm e'.symm (tsupport φ ∪ tsupport ψ)) (a : ClassicalSymbol n ℂ ℂ m) :
    e.chartQuantization he φ ψ a = e'.chartQuantization he' φ' ψ' a := by
  ext u : 1
  rw [chartQuantization_eq_complexCutoffPullback, chartQuantization_eq_complexCutoffPullback,
    e.complexCutoffPullback_congr he he' hφφ' (h.mono subset_union_left),
    e.cutoffPushforwardSchwartz_congr he he' hψψ' (h.mono subset_union_right)]

/-- The chart quantization is supported in the image of the support of {lean}`φ` under the inverse
of the chart. -/
theorem tsupport_chartQuantization_subset (φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ))
    (a : ClassicalSymbol n ℂ ℂ m) (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    tsupport (e.chartQuantization he φ ψ a u) ⊆ e.symm '' tsupport φ :=
  tsupport_complexCutoffPullback_subset he φ _

/-- The chart quantization only sees its input on the image of the support of {lean}`ψ` under the
inverse of the chart: it vanishes on every input vanishing there. -/
theorem chartQuantization_eq_zero (φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ))
    (a : ClassicalSymbol n ℂ ℂ m) {u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hu : ∀ p ∈ e.symm '' tsupport ψ, u p = 0) : e.chartQuantization he φ ψ a u = 0 := by
  -- Since `u` vanishes on `e⁻¹(supp ψ)`, the function `ψ · (u ∘ e⁻¹)` is zero.
  have hv (y : CoordinateSpace n) : (0 : 𝓢(CoordinateSpace n, ℂ)) y = ψ y • u (e.symm y) := by
    by_cases hy : y ∈ tsupport ψ
    · rw [hu _ (mem_image_of_mem _ hy), smul_zero, zero_apply]
    · rw [image_eq_zero_of_notMem_tsupport hy, zero_smul, zero_apply]
  ext p
  rw [ContMDiffMap.coe_zero, Pi.zero_apply]
  by_cases hp : p ∈ e.source
  · rw [chartQuantization_apply_of_mem he φ ψ a u hv hp, quantizeSchwartzValue_zero_right,
      smul_zero]
  · exact chartQuantization_apply_of_notMem he φ ψ a u hp

/-- The chart quantization only depends on its input on the image of the support of {lean}`ψ` under
the inverse of the chart: inputs agreeing there have the same image. -/
theorem chartQuantization_apply_eq_of_eqOn (φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ))
    (a : ClassicalSymbol n ℂ ℂ m) {u u' : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (h : EqOn u u' (e.symm '' tsupport ψ)) :
    e.chartQuantization he φ ψ a u = e.chartQuantization he φ ψ a u' := by
  rw [← sub_eq_zero, ← map_sub]
  exact chartQuantization_eq_zero he φ ψ a fun p hp ↦ by
    rw [ContMDiffMap.coe_sub, Pi.sub_apply, h hp, sub_self]

/-- *Chart quantizations are properly supported.* For every compact set, one may take
$`K' = e^{-1}(\operatorname{supp}(\varphi)) \cup e^{-1}(\operatorname{supp}(\psi))`: the output is
always supported in $`e^{-1}(\operatorname{supp}(\varphi))`, and it vanishes when the input vanishes
near $`e^{-1}(\operatorname{supp}(\psi))`. -/
theorem isProperlySupported_chartQuantization (φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ))
    (a : ClassicalSymbol n ℂ ℂ m) : IsProperlySupported (e.chartQuantization he φ ψ a) :=
  isProperlySupported_iff.2 fun _ _ ↦ ⟨e.symm '' tsupport φ ∪ e.symm '' tsupport ψ,
    (e.isCompact_symm_image_tsupport φ).union (e.isCompact_symm_image_tsupport ψ),
    fun u _ ↦ (tsupport_chartQuantization_subset he φ ψ a u).trans subset_union_left,
    fun u hu p _ ↦ by
      rw [chartQuantization_eq_zero he φ ψ a fun q hq ↦
        (hu.filter_mono (nhdsSet_mono subset_union_right)).self_of_nhdsSet q hq,
        ContMDiffMap.coe_zero, Pi.zero_apply]⟩

/-! ### Localization -/

section Localization

variable {P : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
  C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}

/-- *Localization.* Let {lean}`a` be the symbol of the chart compression of an operator {lean}`P` by
cutoffs {lean}`φ` and {lean}`ψ` in a chart {lean}`e`. For all cutoffs {lean}`φ₁` and {lean}`ψ₁`, the
chart quantization of {lean}`a` localized by {lean}`φ₁` and {lean}`ψ₁` is
$`u \mapsto \varphi_1 \varphi \cdot P(\psi_1 \psi u)`, where the cutoffs are read on {lean}`M`
through the chart and extended by $`0`. -/
theorem chartQuantization_eq_mulLeft_mul_comp_comp_mulLeft_mul
    {φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} {a : ClassicalSymbol n ℂ ℂ m}
    (ha : ∀ (u : 𝓢(CoordinateSpace n, ℂ)) (x : CoordinateSpace n),
      quantizeSchwartzValue a.toSymbol.coefficient u x =
        e.complexChartCompression he φ ψ P (ContMDiffMap.ofContDiff u (u.smooth ⊤)) x)
    (φ₁ ψ₁ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) :
    e.chartQuantization he φ₁ ψ₁ a =
      LinearMap.mulLeft ℂ (e.complexCutoffPullback he φ₁ 1 * e.complexCutoffPullback he φ 1) ∘ₗ P ∘ₗ
        LinearMap.mulLeft ℂ (e.complexCutoffPullback he ψ₁ 1 * e.complexCutoffPullback he ψ 1) := by
  ext u p
  by_cases hp : p ∈ e.source
  · rw [chartQuantization_apply_of_mem he φ₁ ψ₁ a u (cutoffPushforwardSchwartz_apply he ψ₁ u) hp,
      ha, complexChartCompression_apply, e.left_inv hp,
      complexCutoffPullback_cutoffPushforwardSchwartz_eq_mul]
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, ContMDiffMap.coe_mul, Pi.mul_apply,
      complexCutoffPullback_apply_of_mem he _ _ hp, ContMDiffMap.coe_one, Pi.one_apply,
      Complex.real_smul]
    ring
  · simp [chartQuantization_apply_of_notMem he _ _ a u hp,
      complexCutoffPullback_apply_of_notMem he _ _ hp]

/-- *Localization by larger cutoffs.* Let {lean}`a` be the symbol of the chart compression of an
operator {lean}`P` by cutoffs {lean}`φ` and {lean}`ψ` in a chart {lean}`e`. For cutoffs {lean}`φ₁`
and {lean}`ψ₁` equal to $`1` on the supports of {lean}`φ` and {lean}`ψ`, the chart quantization of
{lean}`a` localized by {lean}`φ₁` and {lean}`ψ₁` is $`u \mapsto \varphi \cdot P(\psi u)`, where
{lean}`φ` and {lean}`ψ` are read on {lean}`M` through the chart and extended by $`0`. -/
theorem chartQuantization_eq_mulLeft_comp_comp_mulLeft {φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)}
    {a : ClassicalSymbol n ℂ ℂ m}
    (ha : ∀ (u : 𝓢(CoordinateSpace n, ℂ)) (x : CoordinateSpace n),
      quantizeSchwartzValue a.toSymbol.coefficient u x =
        e.complexChartCompression he φ ψ P (ContMDiffMap.ofContDiff u (u.smooth ⊤)) x)
    {φ₁ ψ₁ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} (hφ₁ : EqOn φ₁ 1 (tsupport φ))
    (hψ₁ : EqOn ψ₁ 1 (tsupport ψ)) :
    e.chartQuantization he φ₁ ψ₁ a =
      LinearMap.mulLeft ℂ (e.complexCutoffPullback he φ 1) ∘ₗ P ∘ₗ
        LinearMap.mulLeft ℂ (e.complexCutoffPullback he ψ 1) := by
  rw [chartQuantization_eq_mulLeft_mul_comp_comp_mulLeft_mul he ha, mul_comm,
    complexCutoffPullback_one_mul_complexCutoffPullback_one_of_tsupport_subset he
      fun y hy ↦ hφ₁ hy, mul_comm,
    complexCutoffPullback_one_mul_complexCutoffPullback_one_of_tsupport_subset he
      fun y hy ↦ hψ₁ hy]

/-- *Localization by smaller cutoffs.* Let {lean}`a` be the symbol of the chart compression of an
operator {lean}`P` by cutoffs {lean}`φ` and {lean}`ψ` in a chart {lean}`e`. For cutoffs {lean}`φ₁`
and {lean}`ψ₁` on whose supports {lean}`φ` and {lean}`ψ` equal $`1`, the chart quantization of
{lean}`a` localized by {lean}`φ₁` and {lean}`ψ₁` is $`u \mapsto \varphi_1 \cdot P(\psi_1 u)`: the
symbol {lean}`a` is a full symbol of {lean}`P` over the region where {lean}`φ` and {lean}`ψ` equal
$`1`. -/
theorem chartQuantization_eq_mulLeft_comp_comp_mulLeft_of_eq_one
    {φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} {a : ClassicalSymbol n ℂ ℂ m}
    (ha : ∀ (u : 𝓢(CoordinateSpace n, ℂ)) (x : CoordinateSpace n),
      quantizeSchwartzValue a.toSymbol.coefficient u x =
        e.complexChartCompression he φ ψ P (ContMDiffMap.ofContDiff u (u.smooth ⊤)) x)
    {φ₁ ψ₁ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} (hφ₁ : EqOn φ 1 (tsupport φ₁))
    (hψ₁ : EqOn ψ 1 (tsupport ψ₁)) :
    e.chartQuantization he φ₁ ψ₁ a =
      LinearMap.mulLeft ℂ (e.complexCutoffPullback he φ₁ 1) ∘ₗ P ∘ₗ
        LinearMap.mulLeft ℂ (e.complexCutoffPullback he ψ₁ 1) := by
  rw [chartQuantization_eq_mulLeft_mul_comp_comp_mulLeft_mul he ha,
    complexCutoffPullback_one_mul_complexCutoffPullback_one_of_tsupport_subset he
      fun y hy ↦ hφ₁ hy,
    complexCutoffPullback_one_mul_complexCutoffPullback_one_of_tsupport_subset he
      fun y hy ↦ hψ₁ hy]

/-- *A chart quantization as a multiplication of a pullback.* For a cutoff {lean}`θ` equal to $`1`
on the support of {lean}`φ`, the chart quantization $`\operatorname{Op}_e(a)` localized by {lean}`φ`
and {lean}`ψ` is $`u \mapsto \varphi \cdot ((\theta \cdot \operatorname{Op}(a) w) \circ e)`, where
$`w = \psi \cdot (u \circ e^{-1})` is the reading of {lean}`u` in {lean}`e` and the cutoffs
{lean}`φ` and {lean}`θ` are read on {lean}`M` through the chart and extended by $`0`. -/
theorem mulLeft_complexCutoffPullback_eq_chartQuantization
    {φ ψ θ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} (hθ : ∀ y ∈ tsupport φ, θ y = 1)
    (a : ClassicalSymbol n ℂ ℂ m) (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    LinearMap.mulLeft ℂ (ContMDiffMap.ofReal (e.cutoffPullback he φ 1))
        (e.complexCutoffPullback he θ (ContMDiffMap.ofContDiff
          (quantizeSchwartzValue a.toSymbol.coefficient (e.cutoffPushforwardSchwartz he ψ u))
          (a.toSymbol.contDiff_quantizeSchwartzValue _))) =
      e.chartQuantization he φ ψ a u := by
  ext p
  simp only [LinearMap.mulLeft_apply, ContMDiffMap.coe_mul, Pi.mul_apply,
    ContMDiffMap.ofReal_apply]
  by_cases hp : p ∈ e.source
  · rw [complexCutoffPullback_apply_of_mem he _ _ hp, cutoffPullback_one_apply_of_mem he _ hp,
      chartQuantization_apply_of_mem he φ ψ a u (cutoffPushforwardSchwartz_apply he ψ u) hp,
      ContMDiffMap.coe_ofContDiff]
    by_cases hφ : φ (e p) = 0
    · simp [hφ]
    · rw [hθ _ (subset_tsupport _ hφ), one_smul, Complex.real_smul]
  · rw [cutoffPullback_apply_of_notMem he _ _ hp, chartQuantization_apply_of_notMem he φ ψ a u hp]
    simp

end Localization

/-! ### Compressions of a chart quantization -/

section Compression

variable {e' : OpenPartialHomeomorph M (CoordinateSpace n)}
  (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)

include he'

/-- The input of $`\operatorname{Op}(a)` in the compression of the chart quantization to the chart
{lean}`e'`: on the chart overlap, the Schwartz function
$`\psi \cdot (((\psi' u) \circ e') \circ e^{-1})` read through the transition map
$`\kappa = e \circ e'^{-1}` is $`\Psi u`, for the overlap cutoff
$`\Psi = \psi' \cdot (\psi \circ \kappa)`. -/
private theorem cutoffPushforwardSchwartz_complexCutoffPullback_apply
    (ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) (ψ' : 𝓓(⟨e'.target, e'.open_target⟩, ℝ))
    (u : 𝓢(CoordinateSpace n, ℂ)) :
    ∀ y ∈ (e'.symm.trans e).source, cutoffPushforwardSchwartz he ψ
      (e'.complexCutoffPullback he' ψ' (ContMDiffMap.ofContDiff u (u.smooth ⊤)))
        ((e'.symm.trans e) y) = overlapCutoff he he' ψ' ψ y • u y := by
  intro y hy
  rw [trans_source, symm_source] at hy
  rw [cutoffPushforwardSchwartz_apply, overlapCutoff_apply_of_mem he he' ψ' ψ hy.2, coe_trans,
    Function.comp_apply, e.left_inv hy.2,
    complexCutoffPullback_apply_of_mem he' _ _ (e'.map_target hy.1), e'.right_inv hy.1]
  simp [mul_comm, mul_left_comm]

/-- Off the target of the transition map $`e \circ e'^{-1}`, the Schwartz function
$`\psi \cdot (((\psi' u) \circ e') \circ e^{-1})` vanishes: either {lean}`ψ` or the pullback by
{lean}`ψ'` does. -/
private theorem cutoffPushforwardSchwartz_complexCutoffPullback_eq_zero
    (ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) (ψ' : 𝓓(⟨e'.target, e'.open_target⟩, ℝ))
    (u : 𝓢(CoordinateSpace n, ℂ)) :
    ∀ z ∉ (e'.symm.trans e).target, cutoffPushforwardSchwartz he ψ
      (e'.complexCutoffPullback he' ψ' (ContMDiffMap.ofContDiff u (u.smooth ⊤))) z = 0 := by
  intro z hz
  rw [cutoffPushforwardSchwartz_apply]
  by_cases hz' : z ∈ e.target
  · rw [complexCutoffPullback_apply_of_notMem he' _ _ fun h ↦ hz ⟨hz', h⟩, smul_zero]
  · rw [image_eq_zero_of_notMem_tsupport fun h ↦ hz' (ψ.tsupport_subset h), zero_smul]

/-- The compression of a chart quantization $`\operatorname{Op}_e(a)` to the chart {lean}`e'` is
$`\operatorname{Op}(b)` for any symbol {lean}`b` whose quantization is
$`\Phi \cdot (\operatorname{Op}(a) v) \circ \kappa` whenever $`v \circ \kappa = \Psi u` on the chart
overlap and $`v` vanishes off it, where $`\kappa = e \circ e'^{-1}` and $`\Phi`, $`\Psi` are the
overlap cutoffs. -/
private theorem quantizeSchwartzValue_eq_complexChartCompression_chartQuantization
    (φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) (a : ClassicalSymbol n ℂ ℂ m)
    (φ' ψ' : 𝓓(⟨e'.target, e'.open_target⟩, ℝ))
    {b : CoordinateSpace n × CoordinateSpace n → ℂ →L[ℂ] ℂ}
    (hop : ∀ u v : 𝓢(CoordinateSpace n, ℂ),
      (∀ y ∈ (e'.symm.trans e).source,
        v ((e'.symm.trans e) y) = overlapCutoff he he' ψ' ψ y • u y) →
      (∀ z ∉ (e'.symm.trans e).target, v z = 0) → ∀ x,
        overlapCutoff he he' φ' φ x •
            quantizeSchwartzValue a.toSymbol.coefficient v ((e'.symm.trans e) x) =
          quantizeSchwartzValue b u x)
    (u : 𝓢(CoordinateSpace n, ℂ)) (x : CoordinateSpace n) :
    quantizeSchwartzValue b u x =
      e'.complexChartCompression he' φ' ψ' (e.chartQuantization he φ ψ a)
        (ContMDiffMap.ofContDiff u (u.smooth ⊤)) x := by
  rw [← hop u _ (cutoffPushforwardSchwartz_complexCutoffPullback_apply he he' ψ ψ' u)
    (cutoffPushforwardSchwartz_complexCutoffPullback_eq_zero he he' ψ ψ' u),
    complexChartCompression_apply, overlapCutoff_apply]
  by_cases hx : e'.symm x ∈ e.source
  · rw [chartQuantization_apply_of_mem he φ ψ a _ (cutoffPushforwardSchwartz_apply he ψ _) hx,
      cutoffPullback_one_apply_of_mem he _ hx]
    simp [mul_assoc]
  · rw [chartQuantization_apply_of_notMem he φ ψ a _ hx, cutoffPullback_apply_of_notMem he _ _ hx,
      mul_zero, zero_smul, smul_zero]

/-- *The compression of a chart quantization in another chart.* Let $`\operatorname{Op}_e(a)` be the
quantization of a classical symbol {lean}`a` of order {lean}`m` in the chart {lean}`e`, localized by
{lean}`φ` and {lean}`ψ`. Its compression to any chart {lean}`e'` of the maximal atlas, by cutoffs
{lean}`φ'` and {lean}`ψ'`, is $`\operatorname{Op}(b)` for a classical symbol $`b` of order
{lean}`m`. On the overlap, where the transition map $`\kappa = e \circ e'^{-1}` is defined, the
principal symbol of $`b` is

$`\sigma(b)(x, \xi) = \varphi'(x) \varphi(\kappa(x)) \psi'(x) \psi(\kappa(x)) \sigma(a)(\kappa(x), (D\kappa(x)^*)^{-1} \xi)`,

and off the overlap it vanishes. -/
theorem exists_complexChartCompression_chartQuantization_eq
    (φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) (a : ClassicalSymbol n ℂ ℂ m)
    (φ' ψ' : 𝓓(⟨e'.target, e'.open_target⟩, ℝ)) :
    ∃ b : ClassicalSymbol n ℂ ℂ m,
      (∀ x ∈ (e'.symm.trans e).source, ∀ ξ, b.principal.coefficient (x, ξ) =
        (φ' x * φ (e (e'.symm x)) * (ψ' x * ψ (e (e'.symm x)))) •
          a.principal.coefficient (e (e'.symm x),
            ContinuousLinearMap.adjoint (Ring.inverse (fderiv ℝ (e ∘ e'.symm) x)) ξ)) ∧
      (∀ x ∉ (e'.symm.trans e).source, ∀ ξ, b.principal.coefficient (x, ξ) = 0) ∧
      ∀ (u : 𝓢(CoordinateSpace n, ℂ)) (x : CoordinateSpace n),
        quantizeSchwartzValue b.toSymbol.coefficient u x =
          e'.complexChartCompression he' φ' ψ' (e.chartQuantization he φ ψ a)
            (ContMDiffMap.ofContDiff u (u.smooth ⊤)) x := by
  set κ := e'.symm.trans e with hκ_def
  have hκ : ContDiffOn ℝ ∞ κ κ.source := contDiffOn_symm_trans_of_mem_maximalAtlas he' he
  have hκ' : ContDiffOn ℝ ∞ κ.symm κ.target := fun _ hz ↦
    (contDiffAt_symm_trans_symm_of_mem_maximalAtlas he' he hz).contDiffWithinAt
  obtain ⟨hΦ, hΦc, hΦs⟩ := overlapCutoff_spec he he' φ' φ
  obtain ⟨hΨ, hΨc, hΨs⟩ := overlapCutoff_spec he he' ψ' ψ
  obtain ⟨b, hb, hop⟩ := a.exists_smul_quantizeSchwartzValue_comp_eq κ hκ hκ' hΦ hΦc hΦs hΨ hΨc hΨs
  refine ⟨b, fun x hx ξ ↦ ?_, fun x hx ξ ↦ ?_,
    quantizeSchwartzValue_eq_complexChartCompression_chartQuantization he he' φ ψ a φ' ψ' hop⟩
  · rw [hb, overlapCutoff_apply_of_mem he he' φ' φ hx.2,
      overlapCutoff_apply_of_mem he he' ψ' ψ hx.2]
    simp [hκ_def]
  · rw [hb, overlapCutoff_apply_of_notMem he he' φ' φ hx, zero_mul, zero_smul]

/-- *The complete expansion of a chart quantization in another chart.* Let $`\operatorname{Op}_e(a)`
be the quantization of a classical symbol {lean}`a` of order {lean}`m` in the chart {lean}`e`,
localized by {lean}`φ` and {lean}`ψ`. Its compression to any chart {lean}`e'` of the maximal atlas,
by cutoffs {lean}`φ'` and {lean}`ψ'`, is $`\operatorname{Op}(b)` for a symbol $`b` of order
{lean}`m` with

$`b \sim \sum_k \Phi T_k(a)` ({name}`TauCeti.Symbol.IsAsymptoticSum`),

where $`\kappa = e \circ e'^{-1}` is the transition map,
$`\Phi = \varphi' \cdot (\varphi \circ \kappa)` and $`\Psi = \psi' \cdot (\psi \circ \kappa)` are
the overlap cutoffs ({name}`OpenPartialHomeomorph.overlapCutoff`) and $`T_k(a) = `
{name}`TauCeti.kuranishiTerm` $`(\kappa, \Psi, a, k)` is the term of order $`m - k` of the change of
coordinates, computed from the Kuranishi amplitude of {lean}`a`. This determines $`b` modulo
smoothing symbols, so it describes the full symbol of the chart quantization in every other chart,
and not only its principal symbol as
{name}`OpenPartialHomeomorph.exists_complexChartCompression_chartQuantization_eq` does. -/
theorem exists_isAsymptoticSum_complexChartCompression_chartQuantization_eq
    (φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) (a : ClassicalSymbol n ℂ ℂ m)
    (φ' ψ' : 𝓓(⟨e'.target, e'.open_target⟩, ℝ)) :
    ∃ (b : Symbol n ℂ ℂ m) (t : ∀ k : ℕ, Symbol n ℂ ℂ (m - k)),
      (∀ k x ξ, (t k).coefficient (x, ξ) = overlapCutoff he he' φ' φ x •
        kuranishiTerm (e'.symm.trans e) (overlapCutoff he he' ψ' ψ) a.toSymbol.coefficient k
          (x, ξ)) ∧
      Symbol.IsAsymptoticSum (m := fun k : ℕ ↦ m - k) (Symbol.inclusion (by simp) b) t ∧
      ∀ (u : 𝓢(CoordinateSpace n, ℂ)) (x : CoordinateSpace n),
        quantizeSchwartzValue b.coefficient u x =
          e'.complexChartCompression he' φ' ψ' (e.chartQuantization he φ ψ a)
            (ContMDiffMap.ofContDiff u (u.smooth ⊤)) x := by
  obtain ⟨hΦ, hΦc, hΦs⟩ := overlapCutoff_spec he he' φ' φ
  obtain ⟨hΨ, hΨc, hΨs⟩ := overlapCutoff_spec he he' ψ' ψ
  obtain ⟨b, t, ht, hbt, hop⟩ :=
    a.toSymbol.exists_isAsymptoticSum_kuranishiTerm_and_smul_quantizeSchwartzValue_comp_eq _
      (contDiffOn_symm_trans_of_mem_maximalAtlas he' he)
      (fun _ hz ↦ (contDiffAt_symm_trans_symm_of_mem_maximalAtlas he' he hz).contDiffWithinAt)
      hΦ hΦc hΦs hΨ hΨc hΨs
  exact ⟨b, t, ht, hbt,
    quantizeSchwartzValue_eq_complexChartCompression_chartQuantization he he' φ ψ a φ' ψ' hop⟩

end Compression

/-- *Chart quantizations are classical pseudodifferential operators.* The quantization of a
classical symbol of order {lean}`m` in a chart of the maximal atlas, localized by cutoffs with
compact supports in the chart target, is a classical pseudodifferential operator of order {lean}`m`
on {lean}`M`. -/
theorem chartQuantization_mem_classicalPseudodifferentialOperators
    (φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) (a : ClassicalSymbol n ℂ ℂ m) :
    e.chartQuantization he φ ψ a ∈ classicalPseudodifferentialOperators m :=
  mem_classicalPseudodifferentialOperators_iff.2 ⟨isProperlySupported_chartQuantization he φ ψ a,
    fun _ he' φ' ψ' ↦
      let ⟨b, _, _, hb⟩ := exists_complexChartCompression_chartQuantization_eq he he' φ ψ a φ' ψ'
      ⟨b, hb⟩⟩

end OpenPartialHomeomorph
