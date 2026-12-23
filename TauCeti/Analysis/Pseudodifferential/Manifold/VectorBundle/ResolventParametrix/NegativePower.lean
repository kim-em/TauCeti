/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.ChartQuantization.Balakrishnan
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Power.ApproximateResolvent
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.ResolventParametrix.Sobolev
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Complexification
import scripts.DocRoles

set_option doc.verso true

/-!
# Negative powers from Seeley's resolvent parametrix on a vector bundle

Let $`V` be a real vector bundle over a compact manifold $`M` modelled on $`\mathbb{R}^n`, with a
smooth Riemannian metric $`g`, and let $`P : \Gamma(V) \to \Gamma(V)` be a real differential
operator of order at most $`2` whose geometric principal symbol is a negative scalar at every
nonzero covector, such as an operator of Laplace type $`1 + \nabla\cdot\nabla`. It acts on the
sections of the complexification $`\mathbb{C} \otimes V` by complexification. Give the fibres of
$`\mathbb{C} \otimes V` the Hermitian metric of the complexification of $`g`
({name}`Bundle.ContMDiffRiemannianMetric.complexificationInnerProductSpace`), let $`\mu` be a finite
measure on $`M` with a smooth positive density, and let $`A` be the realization of $`P` in
$`L^2(\mathbb{C} \otimes V, \mu)` with domain $`H^2(M; \mathbb{C} \otimes V)`
({name}`TauCeti.sectionChartSobolevRealization`). This file describes the negative powers
$`A^{-\sigma}`, $`0 < \sigma < 1`, when $`A` is self-adjoint, strictly positive and has compact
resolvent. It is the bundle form of
{name (scope := "TauCeti.Analysis.Pseudodifferential.Manifold.ResolventParametrix.NegativePower")}`TauCeti.exists_negPow_chartSobolevRealization_eq_chartSobolevQuantization_sub`
for functions, and it follows that proof.

*Negative powers as Balakrishnan's integral.* Seeley's resolvent parametrix $`G(z)` on the Sobolev
scale of $`\mathbb{C} \otimes V`
({name}`TauCeti.exists_sectionChartSobolevExtension_comp_sectionChartSobolevQuantization_sub_smul_eq_add`)
is a family of right parametrices of $`P - z` whose remainders gain $`N` orders uniformly in $`z`,
on an open set of spectral parameters containing the closed negative real axis. These are the
hypotheses of Balakrishnan's formula for the negative powers of the realization of an elliptic
operator on a Hermitian bundle
({name}`TauCeti.IsSectionClassicalElliptic.exists_negPow_eq_integral_sub_of_sub_smul_eq_add`), so
for $`2 s < N`

$`A^{-\sigma} = \frac{\sin(\pi \sigma)}{\pi} \int_0^\infty t^{-\sigma} G(-t) \, dt - S`

with $`G(-t)` read in $`L^2(\mathbb{C} \otimes V, \mu)` and
$`S : L^2(\mathbb{C} \otimes V, \mu) \to H^{2 s}(M; \mathbb{C} \otimes V)` bounded, in the namespace
TauCeti:
{forward (full := TauCeti.exists_negPow_sectionChartSobolevRealization_eq_integral_sectionChartSobolevQuantization_sub)}`exists_negPow_sectionChartSobolevRealization_eq_integral_sectionChartSobolevQuantization_sub`.

*Seeley's symbol of the negative powers.* The parametrices $`G(z)` are chart quantizations of
parameter-dependent matrix symbols $`B_i`. Between the $`L^2` spaces of any Hermitian bundles, the
chart quantization of Balakrishnan integrals of symbols is the Balakrishnan integral of their chart
quantizations
({forward}`TauCeti.sectionChartSobolevToLpSection_comp_sectionChartSobolevQuantization_balakrishnanIntegral`,
from {name}`TauCeti.comp_sectionChartSobolevQuantization_balakrishnanIntegral_comp`). Hence

$`A^{-\sigma} = \operatorname{Op}_{\chi}(B_{\sigma}(B)) - S`,

where $`B_\sigma(B_i) = \frac{\sin(\pi \sigma)}{\pi} \int_0^\infty t^{-\sigma} B_i(-t) \, dt`
({name}`TauCeti.ParameterSymbol.balakrishnanIntegral`) are the symbols of order $`-2 \sigma` that
Seeley's construction assigns to $`A^{-\sigma}` in the charts
({forward}`TauCeti.exists_negPow_sectionChartSobolevRealization_eq_sectionChartSobolevQuantization_sub`).

*Classical symbols.* Seeley's symbols are classical up to any order. In each chart there is one
classical matrix symbol $`c_i` of order $`-2 \sigma` on $`\mathbb{C}^{\iota}`, vanishing at the
positions outside the support of $`\psi_i`, with principal symbol
$`\psi_i(x) q_i(x, \xi)^{-\sigma} \cdot id`, where $`q_i` is the principal symbol of $`P` read in
the chart, such that $`B_{\sigma}(B_i)` is $`c_i` up to a symbol of order $`-N - 2 \sigma` for the
truncation with $`N` terms
({name (full := TauCeti.ParameterSymbol.exists_classicalSymbol_forall_balakrishnanIntegral_ofSpatial_comp_eq_sub)}`exists_classicalSymbol_forall_balakrishnanIntegral_ofSpatial_comp_eq_sub`
in the namespace {name}`TauCeti.ParameterSymbol`). The principal symbol of $`P` is a positive
scalar, so its powers need no functional calculus on $`\mathbb{C}^{\iota}`, which with its sup norm
is not a Hilbert space. Splitting the quantization of $`B_{\sigma}(B_i) = c_i - R_i` gives

$`A^{-\sigma} = \operatorname{Op}_{\chi}(c) - S`,

with $`S : L^2(\mathbb{C} \otimes V, \mu) \to H^{2 s}(M; \mathbb{C} \otimes V)`, for every
$`s \ge 0` and the same symbols $`c_i`
({forward}`TauCeti.exists_negPow_sectionChartSobolevRealization_eq_quantization_classicalSymbol_sub`).
So $`A^{-\sigma}` is patched from classical pseudodifferential operators of order $`-2 \sigma` in
the charts, whose principal symbols are the powers of that of $`P`, modulo an operator mapping
$`L^2(\mathbb{C} \otimes V, \mu)` into every $`H^{2 s}(M; \mathbb{C} \otimes V)`.

*The real structure of $`\mathbb{C} \otimes V`.* The $`L^2` theory of a Hermitian bundle reads the
real vector space structure of its fibres from the complex one ({name}`NormedSpace.complexToReal`),
while the Sobolev scale of $`\mathbb{C} \otimes V` and Seeley's parametrix use the real structure of
the tensor products $`\mathbb{C} \otimes_{\mathbb{R}} V x`, and that of the model fibre
{forward_lean}`TauCeti.Complexification F`. The two are definitionally equal, but instance search
does not identify them. The statements therefore install the real structures
{name}`NormedSpace.complexToReal` on the fibres and on the model fibre as local instances, together
with the real vector bundle structure and smoothness of $`\mathbb{C} \otimes V` for them and the
continuity of the fibre norm
({name}`Bundle.ContMDiffRiemannianMetric.continuousFiberNorm_complexification`).

## Main results

* In the namespace TauCeti,
  {forward (full := TauCeti.sectionChartSobolevToLpSection_comp_sectionChartSobolevQuantization_balakrishnanIntegral)}`sectionChartSobolevToLpSection_comp_sectionChartSobolevQuantization_balakrishnanIntegral`:
  Balakrishnan's formula for chart quantizations between Hermitian bundles on $`L^2`.
* In the namespace TauCeti,
  {forward (full := TauCeti.exists_negPow_sectionChartSobolevRealization_eq_integral_sectionChartSobolevQuantization_sub)}`exists_negPow_sectionChartSobolevRealization_eq_integral_sectionChartSobolevQuantization_sub`:
  the negative powers of the realization as Balakrishnan's integral of Seeley's parametrix on the
  bundle, modulo an operator gaining $`2 s < N` orders.
* {forward}`TauCeti.exists_negPow_sectionChartSobolevRealization_eq_sectionChartSobolevQuantization_sub`:
  the negative powers of the realization as the chart quantization of Seeley's symbol on the bundle,
  modulo an operator gaining $`2 s < N` orders.
* {forward}`TauCeti.exists_negPow_sectionChartSobolevRealization_eq_quantization_classicalSymbol_sub`:
  the negative powers of the realization as the chart quantization of classical symbols of order
  $`-2 \sigma` with principal symbol $`q^{-\sigma} \cdot id`, modulo an operator mapping
  $`L^2(\mathbb{C} \otimes V, \mu)` into every $`H^{2 s}(M; \mathbb{C} \otimes V)`.

## References

* R. T. Seeley, _Complex powers of an elliptic operator_, in _Singular Integrals_, Proc. Sympos.
  Pure Math. *10*, Amer. Math. Soc., 1967, 288–307.
* M. A. Shubin, _Pseudodifferential Operators and Spectral Theory_, 2nd ed., Springer, 2001,
  Chapter II, §§9–11 (the resolvent parametrix and the complex powers).
* A. V. Balakrishnan, _Fractional powers of closed operators and the semigroups generated by them_,
  Pacific J. Math. *10* (1960), 419–437.
-/

public section

noncomputable section

open Bundle Filter Finset Set TopologicalSpace OpenPartialHomeomorph MeasureTheory TauCeti
open scoped ContDiff Manifold Topology Distributions SchwartzMap TensorProduct NNReal

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] {μ : Measure M}
  [IsFiniteMeasure μ] (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, CoordinateSpace n)]
  [∀ x, TopologicalSpace (ℂ ⊗[ℝ] V x)] [∀ x, IsComplexificationTopology (V x)]
  {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ F)

/-- Matrices in `ℂ^ι` transported to operators on `F_ℂ` by the coordinates along `b`. -/
local notation "Φ" =>
  ContinuousLinearMap.restrictScalars ℝ (ContinuousLinearEquiv.arrowCongr
    b.complexification.equivFunL.symm b.complexification.equivFunL.symm :
    ((ι → ℂ) →L[ℂ] (ι → ℂ)) →L[ℂ] (Complexification F →L[ℂ] Complexification F))

namespace TauCeti

variable {κ γ : Type*} [Fintype κ] [Fintype γ]
  {e₀ : κ → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he₀ : ∀ i, e₀ i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  {φ₀ : ∀ i, 𝓓(⟨(e₀ i).target, (e₀ i).open_target⟩, ℝ)}
  {t₀ : κ → Trivialization (Complexification F) (π (Complexification F) fun x ↦ ℂ ⊗[ℝ] V x)}
  [∀ i, MemTrivializationAtlas (t₀ i)] {ρ₀ : κ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
  (hρ₀ : ∀ i, tsupport (ρ₀ i) ⊆ (t₀ i).baseSet)
  (hφ₀ : ∀ x, ∑ i, (e₀ i).cutoffPullback (he₀ i) (φ₀ i) 1 x = 1)
  (hρ₀φ₀ : ∀ i, ∀ y ∈ tsupport (φ₀ i), ρ₀ i ((e₀ i).symm y) = 1)
  {e : γ → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  {t : γ → Trivialization F (π F V)} [∀ i, MemTrivializationAtlas (t i)]
  (ht : ∀ i, (e i).source ⊆ (t i).baseSet)
  {ρ : γ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} (hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet)
  {P : differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ 2} [DecidableEq ι]
  (g : ContMDiffRiemannianMetric 𝓘(ℝ, CoordinateSpace n) ∞ F V)

/-! ### Balakrishnan's formula on $`L^2` -/

section Balakrishnan

variable {W₁ : Type*} [NormedAddCommGroup W₁] [NormedSpace ℂ W₁] [FiniteDimensional ℂ W₁]
  {E₁ : M → Type*} [TopologicalSpace (TotalSpace W₁ E₁)] [∀ x, NormedAddCommGroup (E₁ x)]
  [∀ x, InnerProductSpace ℂ (E₁ x)] [FiberBundle W₁ E₁] [VectorBundle ℝ W₁ E₁]
  [VectorBundle ℂ W₁ E₁] [ContMDiffVectorBundle ∞ W₁ E₁ 𝓘(ℝ, CoordinateSpace n)]
  [ContinuousFiberNorm W₁ E₁]
  {W₂ : Type*} [NormedAddCommGroup W₂] [NormedSpace ℂ W₂] [FiniteDimensional ℂ W₂]
  {E₂ : M → Type*} [TopologicalSpace (TotalSpace W₂ E₂)] [∀ x, NormedAddCommGroup (E₂ x)]
  [∀ x, InnerProductSpace ℂ (E₂ x)] [FiberBundle W₂ E₂] [VectorBundle ℝ W₂ E₂]
  [VectorBundle ℂ W₂ E₂] [ContMDiffVectorBundle ∞ W₂ E₂ 𝓘(ℝ, CoordinateSpace n)]
  [ContinuousFiberNorm W₂ E₂]
  {κ₁ κ₂ ν₁ ν₂ : Type*} [Fintype κ₁] [Fintype κ₂] [Fintype ν₁] [Fintype ν₂]
  {e₁ : κ₁ → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he₁ : ∀ i, e₁ i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (φ₁ : ∀ i, 𝓓(⟨(e₁ i).target, (e₁ i).open_target⟩, ℝ)) (t₁ : κ₁ → Trivialization W₁ (π W₁ E₁))
  [∀ i, MemTrivializationAtlas (t₁ i)] (ρ₁ : κ₁ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯)
  (hρ₁ : ∀ i, tsupport (ρ₁ i) ⊆ (t₁ i).baseSet) (b₁ : Module.Basis ν₁ ℂ W₁)
  (hφ₁ : ∀ x, ∑ i, (e₁ i).cutoffPullback (he₁ i) (φ₁ i) 1 x = 1)
  (hρ₁φ₁ : ∀ i, ∀ y ∈ tsupport (φ₁ i), ρ₁ i ((e₁ i).symm y) = 1)
  {e₂ : κ₂ → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he₂ : ∀ j, e₂ j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (φ₂ : ∀ j, 𝓓(⟨(e₂ j).target, (e₂ j).open_target⟩, ℝ)) (t₂ : κ₂ → Trivialization W₂ (π W₂ E₂))
  [∀ j, MemTrivializationAtlas (t₂ j)] (ρ₂ : κ₂ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯)
  (hρ₂ : ∀ j, tsupport (ρ₂ j) ⊆ (t₂ j).baseSet) (b₂ : Module.Basis ν₂ ℂ W₂)
  (hφ₂ : ∀ x, ∑ j, (e₂ j).cutoffPullback (he₂ j) (φ₂ j) 1 x = 1)
  (hρ₂φ₂ : ∀ j, ∀ y ∈ tsupport (φ₂ j), ρ₂ j ((e₂ j).symm y) = 1)
  {c : γ → OpenPartialHomeomorph M (CoordinateSpace n)}
  (hc : ∀ i, c i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (θ ψ : ∀ i, 𝓓(⟨(c i).target, (c i).open_target⟩, ℝ))
  (s : γ → Trivialization W₁ (π W₁ E₁)) [∀ i, MemTrivializationAtlas (s i)]
  (ρ₃ : γ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hρ₃ : ∀ i, tsupport (ρ₃ i) ⊆ (s i).baseSet)
  (s' : γ → Trivialization W₂ (π W₂ E₂)) [∀ i, MemTrivializationAtlas (s' i)]
  (χ₃ : γ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hχ₃ : ∀ i, tsupport (χ₃ i) ⊆ (s' i).baseSet)
  {Λ : Opens ℂ} (hΛ : ∀ τ : ℝ, τ ≤ 0 → (τ : ℂ) ∈ Λ) {m σ : ℝ} (hσ : σ < 1)
  (hm : m - 2 * σ + 2 < 0) (B : γ → ParameterSymbol n Λ W₁ W₂ m)
  (K : γ → Compacts (CoordinateSpace n))
  (hBK : ∀ i, ∀ x ∉ K i, ∀ ξ z, (B i).coefficient ((x, ξ), z) = 0)

include hBK in
/-- *Balakrishnan's formula for chart quantizations between Hermitian bundles on $`L^2`.* Let $`B_i`
be parameter-dependent symbols of order {lean}`m` with values in {lean}`W₁ →L[ℂ] W₂`, for the model
fibres {lean}`W₁`, {lean}`W₂` of Hermitian bundles {lean}`E₁`, {lean}`E₂`, on a set {lean}`Λ` of
spectral parameters containing the closed negative real axis, vanishing at the positions outside
compact sets $`K_i`, and let $`\sigma < 1` with $`m - 2 \sigma + 2 < 0`. Read from $`L^2(E_1, \mu)`
to $`L^2(E_2, \mu)`, the chart quantization of their Balakrishnan integrals $`B_{\sigma}(B_i)`
({name}`TauCeti.ParameterSymbol.balakrishnanIntegral`), symbols of order $`m - 2 \sigma + 2`, is the
Balakrishnan integral of the chart quantizations $`G(-t)` of the symbols $`B_i(-t)`:

$`\operatorname{Op}_\chi(B_\sigma(B)) = \frac{\sin(\pi \sigma)}{\pi} \int_0^\infty t^{-\sigma} G(-t) \, dt`,

a Bochner integral of bounded operators $`L^2(E_1, \mu) \to L^2(E_2, \mu)`. This is the bundle form
of
{name (scope := "TauCeti.Analysis.Pseudodifferential.Manifold.ResolventParametrix.NegativePower")}`TauCeti.chartSobolevToLp_comp_chartSobolevQuantization_balakrishnanIntegral`,
and the $`L^2` reading of
{name}`TauCeti.comp_sectionChartSobolevQuantization_balakrishnanIntegral_comp`. -/
theorem sectionChartSobolevToLpSection_comp_sectionChartSobolevQuantization_balakrishnanIntegral :
    sectionChartSobolevToLpSection μ he₂ φ₂ t₂ ρ₂ hρ₂ b₂ hμ hφ₂ hρ₂φ₂
        (by linarith : (0 : ℝ) ≤ 0 - (m - 2 * σ + 2)) ∘L
        sectionChartSobolevQuantization he₁ φ₁ t₁ ρ₁ hρ₁ b₁ he₂ φ₂ t₂ ρ₂ hρ₂ b₂ hc θ ψ s ρ₃ hρ₃ s'
          χ₃ hχ₃ (fun i ↦ (B i).balakrishnanIntegral hΛ hσ hm)
          (fun i ↦ (B i).hasCompactSpatialSupport_balakrishnanIntegral hΛ hσ hm (K i).isCompact
            (hBK i)) 0 ∘L
        ((sectionChartSobolevSpaceZeroEquivLpSection μ he₁ φ₁ t₁ ρ₁ hρ₁ b₁ hμ hφ₁ hρ₁φ₁).symm :
          LpSection ℂ W₁ E₁ 2 μ →L[ℂ] _) =
      (Real.sin (Real.pi * σ) / Real.pi) • ∫ τ in Ioi (0 : ℝ), τ ^ (-σ) •
        (sectionChartSobolevToLpSection μ he₂ φ₂ t₂ ρ₂ hρ₂ b₂ hμ hφ₂ hρ₂φ₂
            (by linarith : (0 : ℝ) ≤ 0 - m) ∘L
          sectionChartSobolevQuantization he₁ φ₁ t₁ ρ₁ hρ₁ b₁ he₂ φ₂ t₂ ρ₂ hρ₂ b₂ hc θ ψ s ρ₃ hρ₃
            s' χ₃ hχ₃ (fun i ↦ (B i).toSymbol (-(τ : ℂ)))
            (fun i ↦ (B i).hasCompactSpatialSupport_toSymbol _ (K i).isCompact
              fun x hx ξ ↦ hBK i x hx ξ _) 0 ∘L
          ((sectionChartSobolevSpaceZeroEquivLpSection μ he₁ φ₁ t₁ ρ₁ hρ₁ b₁ hμ hφ₁ hρ₁φ₁).symm :
            LpSection ℂ W₁ E₁ 2 μ →L[ℂ] _)) := by
  -- Both sides are read at the common order `m' = (m - 2 σ + 2) / 2`, where the operators
  -- `Op(Bᵢ(-t))` are integrable against `t ^ (-σ)`.
  set m' := (m - 2 * σ + 2) / 2 with hm'def
  have hm' : m - 2 * σ + 2 < m' := by linarith
  have h0 : (0 : ℝ) ≤ 0 - m' := by linarith
  have hT {s₁ s₂ : ℝ} (h₁ : 0 ≤ s₁) (h : s₁ ≤ s₂) :
      sectionChartSobolevToLpSection μ he₂ φ₂ t₂ ρ₂ hρ₂ b₂ hμ hφ₂ hρ₂φ₂ h₁ ∘L
          sectionChartSobolevInclusion he₂ φ₂ t₂ ρ₂ hρ₂ b₂ h =
        sectionChartSobolevToLpSection μ he₂ φ₂ t₂ ρ₂ hρ₂ b₂ hμ hφ₂ hρ₂φ₂ (h₁.trans h) :=
    ContinuousLinearMap.ext fun x ↦ sectionChartSobolevToLpSection_sectionChartSobolevInclusion
      he₂ φ₂ t₂ ρ₂ hρ₂ b₂ hμ hφ₂ hρ₂φ₂ h₁ h x
  have hKt (τ : ℝ) (i : γ) := (B i).hasCompactSpatialSupport_toSymbol (-(τ : ℂ)) (K i).isCompact
    fun x hx ξ ↦ hBK i x hx ξ _
  have hKσ (i : γ) :=
    (B i).hasCompactSpatialSupport_balakrishnanIntegral hΛ hσ hm (K i).isCompact (hBK i)
  -- Raising the orders of the symbols to `m'` composes the quantizations with inclusions.
  have hL := sectionChartSobolevInclusion_comp_sectionChartSobolevQuantization he₁ φ₁ t₁ ρ₁ hρ₁ b₁
    he₂ φ₂ t₂ ρ₂ hρ₂ b₂ hc θ ψ s ρ₃ hρ₃ s' χ₃ hχ₃ hm'.le _ hKσ (fun i ↦ (hKσ i).inclusion hm'.le) 0
  have hR (τ : ℝ) := sectionChartSobolevInclusion_comp_sectionChartSobolevQuantization he₁ φ₁ t₁ ρ₁
    hρ₁ b₁ he₂ φ₂ t₂ ρ₂ hρ₂ b₂ hc θ ψ s ρ₃ hρ₃ s' χ₃ hχ₃ (m' := m') (by linarith) _ (hKt τ)
    (fun i ↦ (hKt τ i).inclusion (by linarith)) 0
  rw [← ContinuousLinearMap.comp_assoc, ← hT h0 (sub_le_sub_left hm'.le 0),
    ContinuousLinearMap.comp_assoc (sectionChartSobolevToLpSection _ _ _ _ _ _ _ _ _ _ _), hL,
    ContinuousLinearMap.comp_assoc,
    comp_sectionChartSobolevQuantization_balakrishnanIntegral_comp he₁ φ₁ t₁ ρ₁ hρ₁ b₁ he₂ φ₂ t₂ ρ₂
      hρ₂ b₂ hc θ ψ s ρ₃ hρ₃ s' χ₃ hχ₃ hΛ hσ hm B hm' (by linarith) K hBK 0]
  congr 2
  funext τ
  rw [← ContinuousLinearMap.comp_assoc, ← hR τ, ← ContinuousLinearMap.comp_assoc, hT,
    ContinuousLinearMap.comp_assoc]

end Balakrishnan

section Difference

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {E : M → Type*} [TopologicalSpace (TotalSpace W E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℂ (E x)] [FiberBundle W E] [VectorBundle ℝ W E] [VectorBundle ℂ W E]
  [ContMDiffVectorBundle ∞ W E 𝓘(ℝ, CoordinateSpace n)] [ContinuousFiberNorm W E]
  {ν : Type*} [Fintype ν] {e₁ : κ → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he₁ : ∀ i, e₁ i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (φ₁ : ∀ i, 𝓓(⟨(e₁ i).target, (e₁ i).open_target⟩, ℝ)) (t₁ : κ → Trivialization W (π W E))
  [∀ i, MemTrivializationAtlas (t₁ i)] (ρ₁ : κ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯)
  (hρ₁ : ∀ i, tsupport (ρ₁ i) ⊆ (t₁ i).baseSet) (b₁ : Module.Basis ν ℂ W)
  (hφ₁ : ∀ x, ∑ i, (e₁ i).cutoffPullback (he₁ i) (φ₁ i) 1 x = 1)
  (hρ₁φ₁ : ∀ i, ∀ y ∈ tsupport (φ₁ i), ρ₁ i ((e₁ i).symm y) = 1)
  {c : γ → OpenPartialHomeomorph M (CoordinateSpace n)}
  (hc : ∀ i, c i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (θ ψ : ∀ i, 𝓓(⟨(c i).target, (c i).open_target⟩, ℝ))
  (s s' : γ → Trivialization W (π W E)) [∀ i, MemTrivializationAtlas (s i)]
  [∀ i, MemTrivializationAtlas (s' i)] (ρ₂ χ₂ : γ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯)
  (hρ₂ : ∀ i, tsupport (ρ₂ i) ⊆ (s i).baseSet) (hχ₂ : ∀ i, tsupport (χ₂ i) ⊆ (s' i).baseSet)

/-- Read in $`L^2(E, \mu)`, the chart quantization of symbols $`T_i` of order $`\kappa \le 0` whose
coefficients are those of $`T_{1i} - T_{2i}`, for symbols $`T_{1i}` of order $`a \le \kappa` and
$`T_{2i}` of order $`d \le \kappa`, is the chart quantization of the $`T_{1i}` minus that of the
$`T_{2i}`, the latter with values in $`H^r(E)` for $`0 \le r \le -d`. -/
theorem sectionChartSobolevToLpSection_comp_sectionChartSobolevQuantization_eq_sub
    {κ a d r : ℝ} (hκ : κ ≤ 0) (ha : a ≤ κ) (hd : d ≤ κ) (hr0 : 0 ≤ r) (hr : r ≤ 0 - d)
    {T : γ → Symbol n W W κ} {T₁ : γ → Symbol n W W a} {T₂ : γ → Symbol n W W d}
    (hT : ∀ i, (T i).HasCompactSpatialSupport) (hT₁ : ∀ i, (T₁ i).HasCompactSpatialSupport)
    (hT₂ : ∀ i, (T₂ i).HasCompactSpatialSupport)
    (hT₁₂ : ∀ i p, (T i).coefficient p = (T₁ i).coefficient p - (T₂ i).coefficient p) :
    sectionChartSobolevToLpSection μ he₁ φ₁ t₁ ρ₁ hρ₁ b₁ hμ hφ₁ hρ₁φ₁
        (by linarith : (0 : ℝ) ≤ 0 - κ) ∘L
        sectionChartSobolevQuantization he₁ φ₁ t₁ ρ₁ hρ₁ b₁ he₁ φ₁ t₁ ρ₁ hρ₁ b₁ hc θ ψ s ρ₂ hρ₂ s'
          χ₂ hχ₂ T hT 0 ∘L
        ((sectionChartSobolevSpaceZeroEquivLpSection μ he₁ φ₁ t₁ ρ₁ hρ₁ b₁ hμ hφ₁ hρ₁φ₁).symm :
          LpSection ℂ W E 2 μ →L[ℂ] _) =
      sectionChartSobolevToLpSection μ he₁ φ₁ t₁ ρ₁ hρ₁ b₁ hμ hφ₁ hρ₁φ₁
          (by linarith : (0 : ℝ) ≤ 0 - a) ∘L
          sectionChartSobolevQuantization he₁ φ₁ t₁ ρ₁ hρ₁ b₁ he₁ φ₁ t₁ ρ₁ hρ₁ b₁ hc θ ψ s ρ₂ hρ₂
            s' χ₂ hχ₂ T₁ hT₁ 0 ∘L
          ((sectionChartSobolevSpaceZeroEquivLpSection μ he₁ φ₁ t₁ ρ₁ hρ₁ b₁ hμ hφ₁ hρ₁φ₁).symm :
            LpSection ℂ W E 2 μ →L[ℂ] _) -
        sectionChartSobolevToLpSection μ he₁ φ₁ t₁ ρ₁ hρ₁ b₁ hμ hφ₁ hρ₁φ₁ hr0 ∘L
          (sectionChartSobolevInclusion he₁ φ₁ t₁ ρ₁ hρ₁ b₁ hr ∘L
            sectionChartSobolevQuantization he₁ φ₁ t₁ ρ₁ hρ₁ b₁ he₁ φ₁ t₁ ρ₁ hρ₁ b₁ hc θ ψ s ρ₂ hρ₂
              s' χ₂ hχ₂ T₂ hT₂ 0 ∘L
            ((sectionChartSobolevSpaceZeroEquivLpSection μ he₁ φ₁ t₁ ρ₁ hρ₁ b₁ hμ hφ₁ hρ₁φ₁).symm :
              LpSection ℂ W E 2 μ →L[ℂ] _)) := by
  -- Raise the orders of the `T₁ᵢ` and `T₂ᵢ` to `κ`, and split the quantization of their difference.
  have hsplit : sectionChartSobolevQuantization he₁ φ₁ t₁ ρ₁ hρ₁ b₁ he₁ φ₁ t₁ ρ₁ hρ₁ b₁ hc θ ψ s ρ₂
      hρ₂ s' χ₂ hχ₂ T hT 0 =
      sectionChartSobolevInclusion he₁ φ₁ t₁ ρ₁ hρ₁ b₁ (sub_le_sub_left ha 0) ∘L
          sectionChartSobolevQuantization he₁ φ₁ t₁ ρ₁ hρ₁ b₁ he₁ φ₁ t₁ ρ₁ hρ₁ b₁ hc θ ψ s ρ₂ hρ₂
            s' χ₂ hχ₂ T₁ hT₁ 0 -
        sectionChartSobolevInclusion he₁ φ₁ t₁ ρ₁ hρ₁ b₁ (sub_le_sub_left hd 0) ∘L
          sectionChartSobolevQuantization he₁ φ₁ t₁ ρ₁ hρ₁ b₁ he₁ φ₁ t₁ ρ₁ hρ₁ b₁ hc θ ψ s ρ₂ hρ₂
            s' χ₂ hχ₂ T₂ hT₂ 0 := by
    rw [sectionChartSobolevInclusion_comp_sectionChartSobolevQuantization he₁ φ₁ t₁ ρ₁ hρ₁ b₁ he₁
        φ₁ t₁ ρ₁ hρ₁ b₁ hc θ ψ s ρ₂ hρ₂ s' χ₂ hχ₂ ha _ hT₁ fun i ↦ (hT₁ i).inclusion ha,
      sectionChartSobolevInclusion_comp_sectionChartSobolevQuantization he₁ φ₁ t₁ ρ₁ hρ₁ b₁ he₁
        φ₁ t₁ ρ₁ hρ₁ b₁ hc θ ψ s ρ₂ hρ₂ s' χ₂ hχ₂ hd _ hT₂ fun i ↦ (hT₂ i).inclusion hd,
      ← sectionChartSobolevQuantization_sub he₁ φ₁ t₁ ρ₁ hρ₁ b₁ he₁ φ₁ t₁ ρ₁ hρ₁ b₁ hc θ ψ s ρ₂ hρ₂
        s' χ₂ hχ₂ _ _ _ _ fun i ↦ ((hT₁ i).inclusion ha).sub ((hT₂ i).inclusion hd)]
    congr 1
    exact funext fun i ↦ Symbol.ext (funext fun p ↦ by
      simp only [hT₁₂ i p, Symbol.coefficient_sub, Symbol.coefficient_inclusion, Pi.sub_apply])
  rw [hsplit]
  refine ContinuousLinearMap.ext fun x ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, sub_apply, map_sub,
    sectionChartSobolevToLpSection_sectionChartSobolevInclusion]

end Difference

-- The Hermitian metric of `ℂ ⊗ V` from `g`, the real structures `NormedSpace.complexToReal` on its
-- fibres and model fibre with the real and smooth vector bundle structures for them, and the
-- continuity of its fibre norm, installed in the statements and proofs below (see the module
-- docstring on the real structure of `ℂ ⊗ V`).
local macro "withComplexifiedMetric " F:term:max V:term:max n:term:max g:term:max " in "
    t:term : term =>
  `(letI : ∀ x, NormedAddCommGroup (ℂ ⊗[ℝ] $V x) := ($g).complexificationNormedAddCommGroup
    letI : ∀ x, InnerProductSpace ℂ (ℂ ⊗[ℝ] $V x) := ($g).complexificationInnerProductSpace
    letI : ∀ x, Module ℝ (ℂ ⊗[ℝ] $V x) := fun _ ↦ NormedSpace.complexToReal.toModule
    letI : NormedSpace ℝ (Complexification $F) := NormedSpace.complexToReal
    letI : VectorBundle ℝ (Complexification $F) (fun x ↦ ℂ ⊗[ℝ] $V x) :=
      instVectorBundleRealComplexification $F $V
    letI : ContMDiffVectorBundle ∞ (Complexification $F) (fun x ↦ ℂ ⊗[ℝ] $V x)
        𝓘(ℝ, CoordinateSpace $n) :=
      instContMDiffVectorBundleComplexification
    haveI := ($g).continuousFiberNorm_complexification
    $t)

/-- The realization of the complexification of `P` in `L²(ℂ ⊗ V, μ)`, with domain `H²(M; ℂ ⊗ V)`
read through the chart and frame data `e₀`, `φ₀`, `t₀`, `ρ₀` and the complexified basis `b_ℂ`. -/
local notation "𝒜" => sectionChartSobolevRealization hμ he₀ φ₀ t₀ ρ₀ hρ₀ b.complexification hφ₀
  hρ₀φ₀ he₀ φ₀ t₀ ρ₀ hρ₀ b.complexification hφ₀ hρ₀φ₀ (ContMDiffSection.complexifyLinearMap P.val)
  (zero_le_two : (0 : ℝ) ≤ 2)

open ParameterSymbol in
/-- *Negative powers from Seeley's resolvent parametrix on a vector bundle.* Let {lean}`P` be a real
differential operator of order at most $`2` on the sections of {lean}`V` whose geometric principal
symbol is a negative scalar at every nonzero covector, and let the charts, frames and cutoffs be as
in Seeley's parametrix on the Sobolev scale of $`\mathbb{C} \otimes V` (in the namespace TauCeti,
{name}`exists_sectionChartSobolevExtension_comp_sectionChartSobolevQuantization_sub_smul_eq_add`).
Give the fibres of $`\mathbb{C} \otimes V` the Hermitian metric of the complexification of a smooth
Riemannian metric {lean}`g` on {lean}`V`, let {lean}`μ` be a finite measure with a smooth positive
density, and suppose that the realization $`A` of the complexification of {lean}`P` in
$`L^2(\mathbb{C} \otimes V, \mu)` with domain $`H^2(M; \mathbb{C} \otimes V)` is self-adjoint,
strictly positive and has compact resolvent. Let $`0 < \sigma < 1`. Then on an open set $`\Lambda`
of spectral parameters containing the closed negative real axis the local Seeley parametrices are
defined, and for all $`s \ge 0` and $`N > 2 s`, with
$`G(z) : H^0(M; \mathbb{C} \otimes V) \to H^2(M; \mathbb{C} \otimes V)` the chart quantization of
the symbols $`Q_i(z)` of their first $`N` terms, read in $`L^2(\mathbb{C} \otimes V, \mu)`, there is
a bounded operator $`S : L^2(\mathbb{C} \otimes V, \mu) \to H^{2 s}(M; \mathbb{C} \otimes V)` with

$`A^{-\sigma} = \frac{\sin(\pi \sigma)}{\pi} \int_0^\infty t^{-\sigma} G(-t) \, dt - S`.

The local operators of Laplace type whose parametrices are used, and the set $`\Lambda`, are the
same for all $`s` and $`N`. This is the bundle form of
{name (scope := "TauCeti.Analysis.Pseudodifferential.Manifold.ResolventParametrix.NegativePower")}`TauCeti.exists_negPow_chartSobolevRealization_eq_integral_chartSobolevQuantization_sub`.
-/
theorem exists_negPow_sectionChartSobolevRealization_eq_integral_sectionChartSobolevQuantization_sub
    (hP : ∀ (y : M) (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace n) y →L[ℝ] ℝ), ζ ≠ 0 →
      ∃ q : ℝ, q < 0 ∧ sectionPrincipalSymbol 𝓘(ℝ, CoordinateSpace n)
        BoundarylessManifold.isInteriorPoint P ζ = q • LinearMap.id)
    {φ ψ θ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}
    (hφ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (φ i) 1 x = 1)
    (hφψ : ∀ i, ∀ᶠ x in 𝓝ˢ (tsupport (φ i)), ψ i x = 1)
    (hθψ : ∀ i, ∀ x ∈ tsupport (ψ i), θ i x = 1)
    (hρθ : ∀ i, ∀ y ∈ tsupport (θ i), ρ i ((e i).symm y) = 1) {σ : ℝ≥0} (hσ : 0 < σ)
    (hσ1 : σ < 1) :
    withComplexifiedMetric F V n g in
    ∀ (hA : IsSelfAdjoint 𝒜) (h : (𝒜).HasCompactResolvent)
      (_ : ∀ u : (𝒜).domain, 0 ≤ RCLike.re (inner ℂ (𝒜 u) (u : LpSection ℂ (Complexification F)
        (fun x ↦ ℂ ⊗[ℝ] V x) 2 μ)))
      (_ : (𝒜).ker = ⊥),
    ∃ μ' : ℝ, 0 < μ' ∧ ∃ (k' : γ → (Fin n → ℕ) ⊕ Fin n → ℕ)
      (s' : γ → Finset ((Fin n → ℕ) ⊕ Fin n)) (v' : ∀ i α, Fin (k' i α) → CoordinateSpace n)
      (b' : γ → (Fin n → ℕ) ⊕ Fin n → CoordinateSpace n → (ι → ℂ) →L[ℂ] (ι → ℂ))
      (hb' : ∀ i, ∀ α ∈ s' i, ContDiff ℝ ∞ (b' i α)) (hk' : ∀ i, ∀ α ∈ s' i, k' i α ≤ 2)
      (q : γ → CoordinateSpace n × CoordinateSpace n → ℝ),
      (∀ i x ξ, μ' * ‖ξ‖ ^ 2 ≤ q i (x, ξ)) ∧
      (∀ i x ξ, differentialSymbol {α ∈ s' i | k' i α = 2} (v' i) (b' i) (x, ξ) =
        (q i (x, ξ) : ℂ) • ContinuousLinearMap.id ℂ (ι → ℂ)) ∧
      (∀ i, ∀ᶠ x in 𝓝ˢ (tsupport (ψ i)), ∀ ξ, differentialSymbol (s' i) (v' i) (b' i) (x, ξ) =
        (ClassicalSymbol.ofDifferentialOperatorMatrix fun j l ↦
          (e i).sectionChartCompressionDifferentialOperators (he i) (t i) (ht i) (t i) (ht i)
            (θ i) (θ i) (LinearMap.toContinuousLinearMap (b.coord j)) (b l) 2 P
          ).toSymbol.coefficient (x, ξ)) ∧
      ∃ (Λ : Opens ℂ) (_ : ∀ τ : ℝ, 0 ≤ τ → -(τ : ℂ) ∈ Λ)
        (he' : ∀ i, (cutoffExpansion (Λ := Λ) (s' i) (v' i) (b' i) (hb' i) (hk' i) 0).IsElliptic),
        ∀ (s : ℝ≥0) {N : ℕ}, (s : ℝ) * 2 < N →
        ∃ (Q : ℂ → γ → Symbol n (ι → ℂ) (ι → ℂ) (0 + -2))
          (hQ : ∀ z i, (Q z i).HasCompactSpatialSupport),
        (∀ z i, Q z i = ((ofSpatial (fun x ↦ ψ i x • ContinuousLinearMap.id ℂ (ι → ℂ))
          ((ψ i).contDiff.smul contDiff_const)).comp (expansionRightParametrix
            (cutoffExpansion (s' i) (v' i) (b' i) (hb' i) (hk' i)) (he' i) N)).toSymbol z) ∧
        ∃ S : LpSection ℂ (Complexification F) (fun x ↦ ℂ ⊗[ℝ] V x) 2 μ →L[ℂ]
            sectionChartSobolevSpace he₀ φ₀ t₀ ρ₀ hρ₀ b.complexification (s * 2),
          (𝒜).negPow hA h σ =
            (Real.sin (Real.pi * σ) / Real.pi) • (∫ τ in Ioi (0 : ℝ), τ ^ (-(σ : ℝ)) •
              (sectionChartSobolevToLpSection μ he₀ φ₀ t₀ ρ₀ hρ₀ b.complexification hμ hφ₀
                  hρ₀φ₀ (by norm_num : (0 : ℝ) ≤ 0 - (0 + -2)) ∘L
                sectionChartSobolevQuantization he₀ φ₀ t₀ ρ₀ hρ₀ b.complexification he₀ φ₀ t₀ ρ₀
                  hρ₀ b.complexification he θ φ (fun i ↦ (t i).complexification) ρ
                  (Trivialization.subset_baseSet_complexification t hρ)
                  (fun i ↦ (t i).complexification) ρ
                  (Trivialization.subset_baseSet_complexification t hρ)
                  (fun i ↦ (Q (-τ) i).map Φ) (fun i ↦ (hQ (-τ) i).map Φ) 0 ∘L
                ((sectionChartSobolevSpaceZeroEquivLpSection μ he₀ φ₀ t₀ ρ₀ hρ₀
                  b.complexification hμ hφ₀ hρ₀φ₀).symm :
                    LpSection ℂ (Complexification F) (fun x ↦ ℂ ⊗[ℝ] V x) 2 μ →L[ℂ] _))) -
              sectionChartSobolevToLpSection μ he₀ φ₀ t₀ ρ₀ hρ₀ b.complexification hμ hφ₀ hρ₀φ₀
                (by positivity) ∘L S := by
  intro hA h hpos hker
  have hP' := complexifyLinearMap_mem_sectionClassicalPseudodifferentialOperators P.property
  have hPe := isSectionClassicalElliptic_complexifyLinearMap_of_sectionPrincipalSymbol_eq_smul_id
    P.property fun y ζ hζ ↦ (hP y ζ hζ).imp fun _ hq ↦ ⟨hq.1.ne, hq.2⟩
  obtain ⟨μ', hμ', k', s', v', b', hb', hk', q, hq, hpq, heq, hR⟩ :=
    exists_sectionChartSobolevExtension_comp_sectionChartSobolevQuantization_sub_smul_eq_add b he₀
      hρ₀ he ht hρ hP hφ₀ hρ₀φ₀ hφ hφψ hθψ hρθ
  -- The half plane `Re z < r₀` contains the closed negative real axis.
  set r₀ : ℝ := min (1 / 8) (μ' / 4)
  have hr₀ : 0 < r₀ := lt_min (by norm_num) (by positivity)
  set Λ : Opens ℂ := ⟨{z | z.re < r₀}, isOpen_lt Complex.continuous_re continuous_const⟩
  have hΛ (τ : ℝ) (hτ : 0 ≤ τ) : -(τ : ℂ) ∈ Λ := by
    simp only [Λ, Opens.mem_mk, mem_ofPred_eq, Complex.neg_re, Complex.ofReal_re]
    linarith
  obtain ⟨he', hR⟩ := hR (r₀ := r₀) (by linarith [min_le_left (1 / 8 : ℝ) (μ' / 4)])
    (by linarith [min_le_right (1 / 8 : ℝ) (μ' / 4)]) Λ fun z hz ↦ hz.le
  refine ⟨μ', hμ', k', s', v', b', hb', hk', q, hq, hpq, heq, Λ, hΛ, he', fun s N hsN ↦ ?_⟩
  obtain ⟨Q, hQ, T, hT, hQdef, hTb, hcont, hid⟩ :=
    hR (N := N) fun hN ↦ by simp only [hN, Nat.cast_zero] at hsN; linarith [s.coe_nonneg]
  refine ⟨Q, hQ, hQdef, ?_⟩
  obtain ⟨C, hC⟩ := hTb 0
  refine withComplexifiedMetric F V n g in ?_
  -- The parametrix lives on the real structure of the tensor products `ℂ ⊗[ℝ] V x`, which is
  -- definitionally the real structure `NormedSpace.complexToReal` installed above.
  refine IsSectionClassicalElliptic.exists_negPow_eq_integral_sub_of_sub_smul_eq_add hA h hpos ?_ ?_
    hker s hσ hσ1 (by norm_num : (2 : ℝ) ≤ 0 - (0 + -2)) (by norm_num)
    (by norm_num : (0 - -1 : ℝ) ≤ 0 - (0 + -2)) (by norm_num) (by linarith)
    (fun τ hτ ↦ hΛ τ hτ.le)
    (G := fun z ↦ sectionChartSobolevQuantization he₀ φ₀ t₀ ρ₀ hρ₀ b.complexification he₀ φ₀ t₀ ρ₀
      hρ₀ b.complexification he θ φ (fun i ↦ (t i).complexification) ρ
      (Trivialization.subset_baseSet_complexification t hρ) (fun i ↦ (t i).complexification) ρ
      (Trivialization.subset_baseSet_complexification t hρ) (fun i ↦ (Q z i).map Φ)
      (fun i ↦ (hQ z i).map Φ) 0)
    (T := fun z ↦ sectionChartSobolevQuantization he₀ φ₀ t₀ ρ₀ hρ₀ b.complexification he₀ φ₀ t₀ ρ₀
      hρ₀ b.complexification he θ ψ (fun i ↦ (t i).complexification) ρ
      (Trivialization.subset_baseSet_complexification t hρ) (fun i ↦ (t i).complexification) ρ
      (Trivialization.subset_baseSet_complexification t hρ) (fun i ↦ (T z i).map Φ)
      (fun i ↦ (hT z i).map Φ) 0) (C := C) ?_ ?_ ?_
  · exact hP'
  · exact hPe
  · exact hid 0
  · exact hC
  · exact hcont 0

open ParameterSymbol in
/-- *The negative powers are chart quantizations of Seeley's symbol on a vector bundle.* Let
{lean}`P`, the charts, frames and cutoffs, the Hermitian metric of $`\mathbb{C} \otimes V` and the
realization $`A` be as in Balakrishnan's formula above (in the namespace TauCeti,
{name}`exists_negPow_sectionChartSobolevRealization_eq_integral_sectionChartSobolevQuantization_sub`),
so that $`A` is self-adjoint, strictly positive and has compact resolvent, and let
$`0 < \sigma < 1`. On an open set $`\Lambda` of spectral parameters containing the closed negative
real axis, chosen independently of $`s` and $`N`, let $`s \ge 0` and $`N > 2 s`, and let $`B_i` be
the parameter-dependent matrix symbols $`\psi_i B_{n,i}` of the first $`N` terms of the local Seeley
parametrices. Their Balakrishnan integrals
$`B_\sigma(B_i) = \frac{\sin(\pi \sigma)}{\pi} \int_0^\infty t^{-\sigma} B_i(-t) \, dt`
({name}`TauCeti.ParameterSymbol.balakrishnanIntegral`), Seeley's symbols of $`A^{-\sigma}` in the
charts, are symbols of order $`-2 \sigma`, and there is a bounded operator
$`S : L^2(\mathbb{C} \otimes V, \mu) \to H^{2 s}(M; \mathbb{C} \otimes V)` with

$`A^{-\sigma} = \operatorname{Op}_{\chi}(B_{\sigma}(B)) - S`,

where
$`\operatorname{Op}_\chi(B_\sigma(B)) : H^0(M; \mathbb{C} \otimes V) \to H^{2 \sigma}(M; \mathbb{C} \otimes V)`
is the chart quantization of these symbols, the matrices on $`\mathbb{C}^{\iota}` acting on the
model fibre through the coordinates along the complexified basis, read in
$`L^2(\mathbb{C} \otimes V, \mu)`. So $`A^{-\sigma}` is the chart quantization of Seeley's symbol up
to an operator gaining $`2 s` orders, for any $`s` once the parametrices have $`N > 2 s` terms. This
is the bundle form of
{name (scope := "TauCeti.Analysis.Pseudodifferential.Manifold.ResolventParametrix.NegativePower")}`TauCeti.exists_negPow_chartSobolevRealization_eq_chartSobolevQuantization_sub`.
-/
theorem exists_negPow_sectionChartSobolevRealization_eq_sectionChartSobolevQuantization_sub
    (hP : ∀ (y : M) (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace n) y →L[ℝ] ℝ), ζ ≠ 0 →
      ∃ q : ℝ, q < 0 ∧ sectionPrincipalSymbol 𝓘(ℝ, CoordinateSpace n)
        BoundarylessManifold.isInteriorPoint P ζ = q • LinearMap.id)
    {φ ψ θ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}
    (hφ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (φ i) 1 x = 1)
    (hφψ : ∀ i, ∀ᶠ x in 𝓝ˢ (tsupport (φ i)), ψ i x = 1)
    (hθψ : ∀ i, ∀ x ∈ tsupport (ψ i), θ i x = 1)
    (hρθ : ∀ i, ∀ y ∈ tsupport (θ i), ρ i ((e i).symm y) = 1) {σ : ℝ≥0} (hσ : 0 < σ)
    (hσ1 : σ < 1) :
    withComplexifiedMetric F V n g in
    ∀ (hA : IsSelfAdjoint 𝒜) (h : (𝒜).HasCompactResolvent)
      (_ : ∀ u : (𝒜).domain, 0 ≤ RCLike.re (inner ℂ (𝒜 u) (u : LpSection ℂ (Complexification F)
        (fun x ↦ ℂ ⊗[ℝ] V x) 2 μ)))
      (_ : (𝒜).ker = ⊥),
    ∃ μ' : ℝ, 0 < μ' ∧ ∃ (k' : γ → (Fin n → ℕ) ⊕ Fin n → ℕ)
      (s' : γ → Finset ((Fin n → ℕ) ⊕ Fin n)) (v' : ∀ i α, Fin (k' i α) → CoordinateSpace n)
      (b' : γ → (Fin n → ℕ) ⊕ Fin n → CoordinateSpace n → (ι → ℂ) →L[ℂ] (ι → ℂ))
      (hb' : ∀ i, ∀ α ∈ s' i, ContDiff ℝ ∞ (b' i α)) (hk' : ∀ i, ∀ α ∈ s' i, k' i α ≤ 2)
      (q : γ → CoordinateSpace n × CoordinateSpace n → ℝ),
      (∀ i x ξ, μ' * ‖ξ‖ ^ 2 ≤ q i (x, ξ)) ∧
      (∀ i x ξ, differentialSymbol {α ∈ s' i | k' i α = 2} (v' i) (b' i) (x, ξ) =
        (q i (x, ξ) : ℂ) • ContinuousLinearMap.id ℂ (ι → ℂ)) ∧
      (∀ i, ∀ᶠ x in 𝓝ˢ (tsupport (ψ i)), ∀ ξ, differentialSymbol (s' i) (v' i) (b' i) (x, ξ) =
        (ClassicalSymbol.ofDifferentialOperatorMatrix fun j l ↦
          (e i).sectionChartCompressionDifferentialOperators (he i) (t i) (ht i) (t i) (ht i)
            (θ i) (θ i) (LinearMap.toContinuousLinearMap (b.coord j)) (b l) 2 P
          ).toSymbol.coefficient (x, ξ)) ∧
      ∃ (Λ : Opens ℂ) (hΛ : ∀ τ : ℝ, τ ≤ 0 → (τ : ℂ) ∈ Λ)
        (he' : ∀ i, (cutoffExpansion (Λ := Λ) (s' i) (v' i) (b' i) (hb' i) (hk' i) 0).IsElliptic),
        ∀ (s : ℝ≥0) {N : ℕ}, (s : ℝ) * 2 < N →
        ∃ B : γ → ParameterSymbol n Λ (ι → ℂ) (ι → ℂ) (0 + -2),
        (∀ i, B i = (ofSpatial (fun x ↦ ψ i x • ContinuousLinearMap.id ℂ (ι → ℂ))
          ((ψ i).contDiff.smul contDiff_const)).comp (expansionRightParametrix
            (cutoffExpansion (s' i) (v' i) (b' i) (hb' i) (hk' i)) (he' i) N)) ∧
        ∃ (hB : ∀ i, (((B i).balakrishnanIntegral (σ := σ) hΛ (by exact_mod_cast hσ1)
            (by linarith [NNReal.coe_pos.2 hσ])).map Φ).HasCompactSpatialSupport)
          (S : LpSection ℂ (Complexification F) (fun x ↦ ℂ ⊗[ℝ] V x) 2 μ →L[ℂ]
            sectionChartSobolevSpace he₀ φ₀ t₀ ρ₀ hρ₀ b.complexification (s * 2)),
          (𝒜).negPow hA h σ =
            sectionChartSobolevToLpSection μ he₀ φ₀ t₀ ρ₀ hρ₀ b.complexification hμ hφ₀ hρ₀φ₀
                (by linarith [NNReal.coe_nonneg σ]) ∘L
              sectionChartSobolevQuantization he₀ φ₀ t₀ ρ₀ hρ₀ b.complexification he₀ φ₀ t₀ ρ₀
                hρ₀ b.complexification he θ φ (fun i ↦ (t i).complexification) ρ
                (Trivialization.subset_baseSet_complexification t hρ)
                (fun i ↦ (t i).complexification) ρ
                (Trivialization.subset_baseSet_complexification t hρ)
                (fun i ↦ ((B i).balakrishnanIntegral (σ := σ) hΛ (by exact_mod_cast hσ1)
                  (by linarith [NNReal.coe_pos.2 hσ])).map Φ) hB 0 ∘L
              ((sectionChartSobolevSpaceZeroEquivLpSection μ he₀ φ₀ t₀ ρ₀ hρ₀
                b.complexification hμ hφ₀ hρ₀φ₀).symm :
                  LpSection ℂ (Complexification F) (fun x ↦ ℂ ⊗[ℝ] V x) 2 μ →L[ℂ] _) -
            sectionChartSobolevToLpSection μ he₀ φ₀ t₀ ρ₀ hρ₀ b.complexification hμ hφ₀ hρ₀φ₀
              (by positivity) ∘L S := by
  intro hA h hpos hker
  obtain ⟨μ', hμ', k', s', v', b', hb', hk', q, hq, hpq, heq, Λ, hΛ, he', hR⟩ :=
    exists_negPow_sectionChartSobolevRealization_eq_integral_sectionChartSobolevQuantization_sub
      hμ b he₀ hρ₀ hφ₀ hρ₀φ₀ he ht hρ g hP hφ hφψ hθψ hρθ hσ hσ1 hA h hpos hker
  have hΛ' (τ : ℝ) (hτ : τ ≤ 0) : (τ : ℂ) ∈ Λ := by
    simpa using hΛ (-τ) (neg_nonneg.2 hτ)
  refine ⟨μ', hμ', k', s', v', b', hb', hk', q, hq, hpq, heq, Λ, hΛ', he', fun s N hsN ↦ ?_⟩
  obtain ⟨Q, hQ, hQB, S, hS⟩ := hR s hsN
  set B : γ → ParameterSymbol n Λ (ι → ℂ) (ι → ℂ) (0 + -2) := fun i ↦
    (ofSpatial (fun x ↦ ψ i x • ContinuousLinearMap.id ℂ (ι → ℂ))
      ((ψ i).contDiff.smul contDiff_const)).comp (expansionRightParametrix
        (cutoffExpansion (s' i) (v' i) (b' i) (hb' i) (hk' i)) (he' i) N)
  -- The symbols `Bᵢ` vanish at the positions outside the support of `ψᵢ`.
  set K : γ → Compacts (CoordinateSpace n) := fun i ↦
    ⟨tsupport (ψ i), (ψ i).hasCompactSupport.isCompact⟩
  have hBK (i : γ) (x : CoordinateSpace n) (hx : x ∉ K i) (ξ : CoordinateSpace n) (z : ℂ) :
      ((B i).map Φ).coefficient ((x, ξ), z) = 0 := by
    exact coefficient_map_eq_zero_of_coefficient_eq_zero _
      (coefficient_ofSpatial_smul_id_comp_eq_zero_of_notMem_tsupport (ψ i).contDiff _ hx ξ z)
  obtain rfl : Q = fun z i ↦ (B i).toSymbol z := funext₂ hQB
  have hσ1' : (σ : ℝ) < 1 := by exact_mod_cast hσ1
  have hm : (0 + -2 : ℝ) - 2 * σ + 2 < 0 := by linarith [NNReal.coe_pos.2 hσ]
  have hKσ (i : γ) := ((B i).map Φ).hasCompactSpatialSupport_balakrishnanIntegral hΛ' hσ1' hm
    (K i).isCompact (hBK i)
  refine ⟨B, fun i ↦ rfl, fun i ↦ by simpa only [balakrishnanIntegral_map] using hKσ i, S, ?_⟩
  refine withComplexifiedMetric F V n g in ?_
  -- The Balakrishnan integral and the evaluations commute with transporting the matrix symbols to
  -- `F_ℂ`.
  rw [hS, sub_left_inj]
  simp only [← balakrishnanIntegral_map, ← toSymbol_map]
  exact (sectionChartSobolevToLpSection_comp_sectionChartSobolevQuantization_balakrishnanIntegral
    hμ he₀ φ₀ t₀ ρ₀ hρ₀ b.complexification hφ₀ hρ₀φ₀ he₀ φ₀ t₀ ρ₀ hρ₀ b.complexification hφ₀
    hρ₀φ₀ he θ φ (fun i ↦ (t i).complexification) ρ
    (Trivialization.subset_baseSet_complexification t hρ) (fun i ↦ (t i).complexification) ρ
    (Trivialization.subset_baseSet_complexification t hρ) hΛ' hσ1' hm (fun i ↦ (B i).map Φ) K
    hBK).symm

open ParameterSymbol in
/-- *The negative powers are chart quantizations of classical symbols on a vector bundle.* Let
{lean}`P`, the charts, frames and cutoffs, the Hermitian metric of $`\mathbb{C} \otimes V` and the
realization $`A` be as in Balakrishnan's formula above (in the namespace TauCeti,
{name}`exists_negPow_sectionChartSobolevRealization_eq_integral_sectionChartSobolevQuantization_sub`),
so that $`A` is self-adjoint, strictly positive and has compact resolvent, and let
$`0 < \sigma < 1`. Then, with $`q_i` the principal symbol of {lean}`P` read in the chart $`e_i`,
there are classical matrix symbols $`c_i` of order $`-2 \sigma` on $`\mathbb{C}^{\iota}`, vanishing
at the positions outside the support of $`\psi_i`, with principal symbol
$`\psi_i(x) q_i(x, \xi)^{-\sigma} \cdot id` at every nonzero frequency, such that for every
$`s \ge 0` there is a bounded operator
$`S : L^2(\mathbb{C} \otimes V, \mu) \to H^{2 s}(M; \mathbb{C} \otimes V)` with

$`A^{-\sigma} = \operatorname{Op}_{\chi}(c) - S`,

where
$`\operatorname{Op}_\chi(c) : H^0(M; \mathbb{C} \otimes V) \to H^{2 \sigma}(M; \mathbb{C} \otimes V)`
is the chart quantization of the $`c_i`, the matrices on $`\mathbb{C}^{\iota}` acting on the model
fibre through the coordinates along the complexified basis, read in
$`L^2(\mathbb{C} \otimes V, \mu)`. The symbols $`c_i` do not depend on $`s`, so
$`A^{-\sigma} - \operatorname{Op}_{\chi}(c)` maps $`L^2(\mathbb{C} \otimes V, \mu)` into every
$`H^{2 s}(M; \mathbb{C} \otimes V)`. This refines
{name}`TauCeti.exists_negPow_sectionChartSobolevRealization_eq_sectionChartSobolevQuantization_sub`,
whose symbols are the Balakrishnan integrals of the truncated parametrices, and is the bundle form
of
{name (scope := "TauCeti.Analysis.Pseudodifferential.Manifold.ResolventParametrix.ClassicalPower")}`TauCeti.exists_negPow_chartSobolevRealization_eq_chartSobolevQuantization_classicalSymbol_sub`.
-/
theorem exists_negPow_sectionChartSobolevRealization_eq_quantization_classicalSymbol_sub
    (hP : ∀ (y : M) (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace n) y →L[ℝ] ℝ), ζ ≠ 0 →
      ∃ q : ℝ, q < 0 ∧ sectionPrincipalSymbol 𝓘(ℝ, CoordinateSpace n)
        BoundarylessManifold.isInteriorPoint P ζ = q • LinearMap.id)
    {φ ψ θ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}
    (hφ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (φ i) 1 x = 1)
    (hφψ : ∀ i, ∀ᶠ x in 𝓝ˢ (tsupport (φ i)), ψ i x = 1)
    (hθψ : ∀ i, ∀ x ∈ tsupport (ψ i), θ i x = 1)
    (hρθ : ∀ i, ∀ y ∈ tsupport (θ i), ρ i ((e i).symm y) = 1) {σ : ℝ≥0} (hσ : 0 < σ)
    (hσ1 : σ < 1) :
    withComplexifiedMetric F V n g in
    ∀ (hA : IsSelfAdjoint 𝒜) (h : (𝒜).HasCompactResolvent)
      (_ : ∀ u : (𝒜).domain, 0 ≤ RCLike.re (inner ℂ (𝒜 u) (u : LpSection ℂ (Complexification F)
        (fun x ↦ ℂ ⊗[ℝ] V x) 2 μ)))
      (_ : (𝒜).ker = ⊥),
    ∃ μ' : ℝ, 0 < μ' ∧ ∃ (k' : γ → (Fin n → ℕ) ⊕ Fin n → ℕ)
      (s' : γ → Finset ((Fin n → ℕ) ⊕ Fin n)) (v' : ∀ i α, Fin (k' i α) → CoordinateSpace n)
      (b' : γ → (Fin n → ℕ) ⊕ Fin n → CoordinateSpace n → (ι → ℂ) →L[ℂ] (ι → ℂ))
      (_ : ∀ i, ∀ α ∈ s' i, ContDiff ℝ ∞ (b' i α)) (_ : ∀ i, ∀ α ∈ s' i, k' i α ≤ 2)
      (q : γ → CoordinateSpace n × CoordinateSpace n → ℝ),
      (∀ i x ξ, μ' * ‖ξ‖ ^ 2 ≤ q i (x, ξ)) ∧
      (∀ i x ξ, differentialSymbol {α ∈ s' i | k' i α = 2} (v' i) (b' i) (x, ξ) =
        (q i (x, ξ) : ℂ) • ContinuousLinearMap.id ℂ (ι → ℂ)) ∧
      (∀ i, ∀ᶠ x in 𝓝ˢ (tsupport (ψ i)), ∀ ξ, differentialSymbol (s' i) (v' i) (b' i) (x, ξ) =
        (ClassicalSymbol.ofDifferentialOperatorMatrix fun j l ↦
          (e i).sectionChartCompressionDifferentialOperators (he i) (t i) (ht i) (t i) (ht i)
            (θ i) (θ i) (LinearMap.toContinuousLinearMap (b.coord j)) (b l) 2 P
          ).toSymbol.coefficient (x, ξ)) ∧
      ∃ (c : γ → ClassicalSymbol n (ι → ℂ) (ι → ℂ) (-2 - 2 * σ + 2))
        (hc : ∀ i, ((c i).toSymbol.map Φ).HasCompactSpatialSupport),
        (∀ i, ∀ x ∉ tsupport (ψ i), ∀ ξ, (c i).toSymbol.coefficient (x, ξ) = 0) ∧
        (∀ i x ξ, ξ ≠ 0 → (c i).principal.coefficient (x, ξ) =
          (ψ i x * q i (x, ξ) ^ (-(σ : ℝ))) • ContinuousLinearMap.id ℂ (ι → ℂ)) ∧
        ∀ s : ℝ≥0, ∃ S : LpSection ℂ (Complexification F) (fun x ↦ ℂ ⊗[ℝ] V x) 2 μ →L[ℂ]
            sectionChartSobolevSpace he₀ φ₀ t₀ ρ₀ hρ₀ b.complexification (s * 2),
          (𝒜).negPow hA h σ =
            sectionChartSobolevToLpSection μ he₀ φ₀ t₀ ρ₀ hρ₀ b.complexification hμ hφ₀ hρ₀φ₀
                (by linarith [NNReal.coe_nonneg σ]) ∘L
              sectionChartSobolevQuantization he₀ φ₀ t₀ ρ₀ hρ₀ b.complexification he₀ φ₀ t₀ ρ₀
                hρ₀ b.complexification he θ φ (fun i ↦ (t i).complexification) ρ
                (Trivialization.subset_baseSet_complexification t hρ)
                (fun i ↦ (t i).complexification) ρ
                (Trivialization.subset_baseSet_complexification t hρ)
                (fun i ↦ (c i).toSymbol.map Φ) hc 0 ∘L
              ((sectionChartSobolevSpaceZeroEquivLpSection μ he₀ φ₀ t₀ ρ₀ hρ₀
                b.complexification hμ hφ₀ hρ₀φ₀).symm :
                  LpSection ℂ (Complexification F) (fun x ↦ ℂ ⊗[ℝ] V x) 2 μ →L[ℂ] _) -
            sectionChartSobolevToLpSection μ he₀ φ₀ t₀ ρ₀ hρ₀ b.complexification hμ hφ₀ hρ₀φ₀
              (by positivity) ∘L S := by
  intro hA h hpos hker
  obtain ⟨μ', hμ', k', s', v', b', hb', hk', q, hq, hpq, heq, Λ, hΛ, he', hneg⟩ :=
    exists_negPow_sectionChartSobolevRealization_eq_sectionChartSobolevQuantization_sub
      hμ b he₀ hρ₀ hφ₀ hρ₀φ₀ he ht hρ g hP hφ hφψ hθψ hρθ hσ hσ1 hA h hpos hker
  have hσ0 : (0 : ℝ) < σ := hσ
  have hσ1' : (σ : ℝ) < 1 := by exact_mod_cast hσ1
  have hm : (0 + -2 : ℝ) - 2 * σ + 2 < 0 := by linarith
  -- In each chart, Seeley's classical symbol `cᵢ` of the power, which does not depend on `N`.
  choose c hprin hc0 hcR using fun i ↦
    exists_classicalSymbol_forall_balakrishnanIntegral_ofSpatial_comp_eq_sub (s' i) (v' i) (b' i)
      (hb' i) (hk' i) hΛ hσ1' (he' i)
      (fun x ξ hξ ↦ (mul_pos hμ' (pow_pos (norm_pos_iff.2 hξ) 2)).trans_le (hq i x ξ)) (hpq i)
      (ψ i).contDiff hm
  have hcs {k : ℝ} (i : γ) {a : Symbol n (ι → ℂ) (ι → ℂ) k}
      (ha : ∀ x ∉ tsupport (ψ i), ∀ ξ, a.coefficient (x, ξ) = 0) :
      (a.map Φ).HasCompactSpatialSupport :=
    (Symbol.hasCompactSpatialSupport_iff.2 ⟨_, (ψ i).hasCompactSupport.isCompact, ha⟩).map Φ
  have hc (i : γ) := hcs i fun x hx ξ ↦ hc0 i x (image_eq_zero_of_notMem_tsupport hx) ξ
  refine ⟨μ', hμ', k', s', v', b', hb', hk', q, hq, hpq, heq, c, hc,
    fun i x hx ξ ↦ hc0 i x (image_eq_zero_of_notMem_tsupport hx) ξ, hprin, fun s ↦ ?_⟩
  -- With `N > 2 s` terms, the remainders `Rᵢ` of the Balakrishnan integrals gain `2 s` orders.
  obtain ⟨N, hsN⟩ := exists_nat_gt ((s : ℝ) * 2)
  obtain ⟨B, hB, hBσ, S, hS⟩ := hneg s hsN
  choose R hR0 hcR using fun i ↦ hcR i N
  have hR (i : γ) := hcs i fun x hx ξ ↦ hR0 i x (image_eq_zero_of_notMem_tsupport hx) ξ
  have hNs : (s : ℝ) * 2 ≤ 0 - ((-2 - N : ℝ) - 2 * σ + 2) := by linarith
  have hca : (-2 - 2 * σ + 2 : ℝ) ≤ (0 + -2) - 2 * σ + 2 := by linarith
  have hRa : ((-2 - N : ℝ) - 2 * σ + 2) ≤ (0 + -2) - 2 * σ + 2 := by
    linarith [Nat.cast_nonneg (α := ℝ) N]
  refine withComplexifiedMetric F V n g in ?_
  refine ⟨sectionChartSobolevInclusion he₀ φ₀ t₀ ρ₀ hρ₀ b.complexification hNs ∘L
      sectionChartSobolevQuantization he₀ φ₀ t₀ ρ₀ hρ₀ b.complexification he₀ φ₀ t₀ ρ₀ hρ₀
        b.complexification he θ φ (fun i ↦ (t i).complexification) ρ
        (Trivialization.subset_baseSet_complexification t hρ) (fun i ↦ (t i).complexification) ρ
        (Trivialization.subset_baseSet_complexification t hρ) (fun i ↦ (R i).map Φ) hR 0 ∘L
      ((sectionChartSobolevSpaceZeroEquivLpSection μ he₀ φ₀ t₀ ρ₀ hρ₀ b.complexification hμ hφ₀
        hρ₀φ₀).symm : LpSection ℂ (Complexification F) (fun x ↦ ℂ ⊗[ℝ] V x) 2 μ →L[ℂ] _) + S, ?_⟩
  -- The Balakrishnan integrals of the `Bᵢ` are `cᵢ - Rᵢ`, so their quantization splits.
  rw [hS, sectionChartSobolevToLpSection_comp_sectionChartSobolevQuantization_eq_sub hμ he₀ φ₀ t₀
    ρ₀ hρ₀ b.complexification hφ₀ hρ₀φ₀ he θ φ (fun i ↦ (t i).complexification)
    (fun i ↦ (t i).complexification) ρ ρ (Trivialization.subset_baseSet_complexification t hρ)
    (Trivialization.subset_baseSet_complexification t hρ) (by linarith) hca hRa (by positivity) hNs
    hBσ hc hR fun i p ↦ by simp only [Symbol.coefficient_map, hB i, hcR i p, map_sub],
    ContinuousLinearMap.comp_add, sub_sub]

end TauCeti
