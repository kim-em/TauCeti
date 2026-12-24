/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.ResolventParametrix.WeakParameter.Basic
public import TauCeti.Analysis.Pseudodifferential.Symbol.WeakParameter.Expansion.OperatorParametrix
import scripts.DocRoles

set_option doc.verso true

/-!
# The weakly parametric parametrix of an expansion on a bundle, uniformly on a sector

Let $`E` be a smooth complex vector bundle over a manifold $`M` modelled on $`\mathbb{R}^n`, with
model fibre a finite-dimensional complex inner product space $`V`, and let
$`P : \Gamma(E) \to \Gamma(E)` be a classical pseudodifferential operator of order $`d`. The patched
weakly parametric parametrix of $`1 - r P`
({name}`TauCeti.sectionPatchedRightNormalizedResolventParametrix`) inverts, in each chart and frame,
the full chart symbol of $`P`, which need not be parameter-elliptic at low frequencies. So it is a
parametrix only for small reciprocal parameters $`r = 1 / \lambda`, that is for large spectral
parameters, and its remainder carries a factor $`r`
({name (full := TauCeti.exists_isParameterElliptic_sectionPatchedRightNormalizedResolventParametrix_sub_smul_sub_le)}`exists_isParameterElliptic_sectionPatchedRightNormalizedResolventParametrix_sub_smul_sub_le`
in the namespace TauCeti). Balakrishnan's formula for the negative powers of $`P` integrates the
resolvent over the whole negative real axis of spectral parameters. As in Seeley's construction,
this file inverts only a parameter-elliptic leading part $`p` of each chart symbol, and treats the
lower-order terms through the formal right parametrix of the expansion
$`1 - r (p + b_0 + b_1 + \cdots)`
({name}`TauCeti.WeakParameterSymbol.expansionRightNormalizedResolventParametrix`).

*In one chart and one frame*
({forward}`TauCeti.exists_expansionRightNormalizedResolventParametrix_chartCutoffSection_sub_smul_eq_add`).
Let $`e` be a chart whose source lies in the base set of a trivialization $`t` of $`E`, $`a` the
symbol of the compression $`u \mapsto \theta \cdot t (P (t^{-1} ((\theta u) \circ e))) \circ e^{-1}`
of $`P`, and $`\varphi`, $`\psi`, $`\psi_1`, $`\theta` cutoffs in the chart target with $`\psi = 1`
on the support of $`\varphi`, $`\psi_1 = 1` near that of $`\psi` and $`\theta = 1` on that of
$`\psi`. If over the support of $`\psi`

$`a = p + b_0 + \cdots + b_{K-2} + q`

with $`p` of order $`d` parameter-elliptic on an open set $`R` of reciprocal parameters, $`b_l` of
order $`d - (l + 1)` and $`q` of order $`d - \min(N, K)`, then the section
$`g = t^{-1} ((\theta w) \circ e)` of $`w = \psi_1 \cdot \operatorname{Op}(B_n(r)) u_\varphi`,
$`B_n` the truncated right parametrix of the expansion and
$`u_\varphi = \varphi \cdot t(u \circ e^{-1})` the reading of a smooth section $`u`, satisfies

$`\psi \cdot t((g - r P g) \circ e^{-1}) = u_\varphi + \operatorname{Op}(\psi \tau(r)) u_\varphi`

with symbols $`\tau(r)` of order {forward_lean}`-min N K` whose quantizations are bounded uniformly
on all of $`R`. The remainder carries no factor $`r`, by the Euclidean operator identity of the
expansion parametrix with a remainder bounded uniformly in the parameter (in the namespace
{name}`TauCeti.WeakParameterSymbol`,
{name (full := TauCeti.WeakParameterSymbol.exists_norm_quantizeSobolev_le_and_expansionRightNormalizedResolventParametrix_eq_add_unscaled)}`exists_norm_quantizeSobolev_le_and_expansionRightNormalizedResolventParametrix_eq_add_unscaled`).
When the principal symbol of $`P` is symmetric and positive definite for the fibre metric, the chart
symbol is such an expansion near any compact set of the chart, for every $`K`, with $`p`
parameter-elliptic on every sector $`\operatorname{Re} r \le \delta \|r\|`, $`\delta < 1`
({name}`TauCeti.exists_isHomogeneousAbove_isParameterElliptic_eq_add_sum_add_of_chartCutoffSection`),
although in a frame that is not orthonormal its principal symbol is positive only for the fibre
metric read in the frame, not for the inner product of $`V`.

*Over a compact base.* For finitely many charts $`e_i` with sources in the base sets of
trivializations $`t_i` and cutoffs $`\varphi_i` whose readings on $`M` add up to $`1`, the sum
$`G(r)` of the local parametrices of the expansions
({forward}`TauCeti.sectionPatchedExpansionRightNormalizedResolventParametrix`) satisfies

$`\|G(r) u - r P (G(r) u) - u\|_{H^{s + \min(N, K)}(M; E)} \le C \|u\|_{H^s(M; E)}`

for all $`r` in every $`R_i`, with no bound on $`r`, in the chart readings of any chart and frame
data of $`E` whose cutoffs add up to $`1`
({forward (full := TauCeti.exists_sectionPatchedExpansionRightNormalizedResolventParametrix_sub_smul_sub_le)}`exists_sectionPatchedExpansionRightNormalizedResolventParametrix_sub_smul_sub_le`
in the namespace TauCeti), and $`r G(r)` maps $`H^s(M; E)` to $`H^{s + d}(M; E)` uniformly in $`r`
({forward (full := TauCeti.exists_norm_smul_sectionPatchedExpansionRightNormalizedResolventParametrix_le)}`exists_norm_smul_sectionPatchedExpansionRightNormalizedResolventParametrix_le`
in the namespace TauCeti). The factor $`r` disappears because the truncated parametrices decay in
the parameter
({name}`TauCeti.WeakParameterSymbol.hasParameterDecay_expansionRightNormalizedResolventParametrix`):
$`r B_n(r)` is a weakly parametric symbol of frequency order $`-d`, which absorbs the factor $`r` in
front of $`P` in the terms away from the supports of the $`\psi_i`
({name}`TauCeti.exists_norm_sectionChartReading_sub_smul_sub_le_of_hasParameterDecay`).

For a positive elliptic $`P`, the chart symbols are expansions $`p_i + b_{i0} + b_{i1} + \cdots` to
every order, with $`p_i` parameter-elliptic on any sector and the $`b_{il}` their cut-off
homogeneous terms
({name}`TauCeti.exists_isHomogeneousAbove_isParameterElliptic_eq_add_sum_add_of_chartCutoffSection`).
So for every $`N \ge 1`, $`G(r)` with $`N` terms is a right parametrix of $`1 - r P` gaining $`N`
orders uniformly on any open subset of a sector $`\operatorname{Re} r \le \delta \|r\|`,
$`\delta < 1`, such as the open left half-plane
({forward (full := TauCeti.exists_sectionPatchedExpansionRightNormalizedResolventParametrix_sub_smul_sub_le_of_pos)}`exists_sectionPatchedExpansionRightNormalizedResolventParametrix_sub_smul_sub_le_of_pos`
in the namespace TauCeti).

## Main definitions

* {forward}`TauCeti.sectionPatchedExpansionRightNormalizedResolventParametrix`: the sum of the local
  parametrices of the expansions over finitely many charts and frames.

## Main results

* {forward}`TauCeti.exists_expansionRightNormalizedResolventParametrix_chartCutoffSection_sub_smul_eq_add`:
  the right parametrix of an expansion of $`1 - r P` in a chart and a frame, with a remainder free
  of the factor $`r`.
* {forward (full := TauCeti.exists_norm_smul_sectionPatchedExpansionRightNormalizedResolventParametrix_le)}`exists_norm_smul_sectionPatchedExpansionRightNormalizedResolventParametrix_le`
  (namespace TauCeti): $`r G(r)` gains $`d` orders uniformly in $`r`.
* {forward (full := TauCeti.exists_sectionPatchedExpansionRightNormalizedResolventParametrix_sub_smul_sub_le)}`exists_sectionPatchedExpansionRightNormalizedResolventParametrix_sub_smul_sub_le`
  (namespace TauCeti): over a finite atlas of a compact base, $`G(r)` is a right parametrix of
  $`1 - r P` whose remainder gains $`\min(N, K)` orders uniformly on the whole parameter sets.
* {forward (full := TauCeti.exists_sectionPatchedExpansionRightNormalizedResolventParametrix_sub_smul_sub_le_of_pos)}`exists_sectionPatchedExpansionRightNormalizedResolventParametrix_sub_smul_sub_le_of_pos`
  (namespace TauCeti): for a positive elliptic $`P`, right parametrices of $`1 - r P` gaining any
  prescribed number of orders uniformly on a sector.

## References

* R. T. Seeley, _Complex powers of an elliptic operator_, Proc. Sympos. Pure Math. 10 (1967),
  288–307.
* G. Grubb and R. T. Seeley, *Weakly parametric pseudodifferential operators and Atiyah–Patodi–
  Singer boundary problems*, Invent. Math. 121 (1995), 481–529, §1.
* M. A. Shubin, _Pseudodifferential Operators and Spectral Theory_, second edition, Springer
  (2001), Chapter II, §9 and §11.
-/

public section

noncomputable section

open Bundle Set Filter TopologicalSpace
open scoped ContDiff Manifold Topology Distributions SchwartzMap InnerProductSpace
  RealInnerProductSpace

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, IsScalarTower ℝ ℂ (E x)]
  [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] {d : ℝ}
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
  {e : OpenPartialHomeomorph M (CoordinateSpace n)}
  {t : Trivialization V (π V E)} [MemTrivializationAtlas t]

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [∀ x, IsScalarTower ℝ ℂ (E x)] in
/-- *The right parametrix of an expansion of $`1 - r P` in a chart and a frame, uniformly in the
parameter.* Let {lean}`e` be a chart of the maximal atlas whose source lies in the base set of a
trivialization {lean}`t` of {lean}`E`, in which the compression
$`u \mapsto \theta \cdot t (P (t^{-1} ((\theta u) \circ e))) \circ e^{-1}` of {lean}`P` is the
quantization of a symbol {lean}`a` of order {lean}`d`, and {lean}`φ`, {lean}`ψ`, {lean}`ψ₁` cutoffs
in its target with $`\psi = 1` on the support of {lean}`φ`, $`\psi_1 = 1` near the support of
{lean}`ψ` and $`\theta = 1` on the support of {lean}`ψ`. Let $`N, K \ge 1`, and suppose that over
the support of {lean}`ψ`

$`a = p + b_0 + \cdots + b_{K-2} + q`

with {lean}`p` of order {lean}`d` parameter-elliptic on an open set {lean}`R` of reciprocal
parameters, $`b_l` of order $`d - (l + 1)` and {lean}`q` of order {lean}`d - min N K`, as for the
homogeneous terms of {lean}`a` around a positive model {lean}`p` of its principal symbol.

Then there are symbols $`\tau(r)` of order {forward_lean}`-min N K` with
$`\operatorname{Op}(\psi \tau(r)) : H^s \to H^{s + \min N K}` bounded uniformly in $`r \in R`, such
that for every smooth section $`u` of {lean}`E`, with
$`u_\varphi = \varphi \cdot t(u \circ e^{-1})`, and the Schwartz function
$`w = \psi_1 \cdot \operatorname{Op}(B_n(r)) u_\varphi`, where $`B_n(r)` is the truncated right
parametrix of the expansion $`1 - r (p + b_0 + b_1 + \cdots)`
({name}`TauCeti.WeakParameterSymbol.expansionRightNormalizedResolventParametrix`), the section
$`g = t^{-1} ((\theta w) \circ e)` satisfies

$`\psi(y) t((g - r P g)(e^{-1}(y))) = u_\varphi(y) + \operatorname{Op}(\psi \tau(r)) u_\varphi(y)`

for every $`y`. Unlike
{name}`TauCeti.exists_isParameterElliptic_chartCutoffSection_sub_smul_eq_add`, the remainder carries
no factor $`r`, so the identity is uniform on all of {lean}`R`, which may contain arbitrarily large
$`r`, that is spectral parameters $`\lambda = 1 / r` near $`0`. Only {lean}`p` has to be
parameter-elliptic on {lean}`R`. -/
theorem exists_expansionRightNormalizedResolventParametrix_chartCutoffSection_sub_smul_eq_add
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M) (hE : e.source ⊆ t.baseSet)
    {φ ψ ψ₁ θ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} (hφψ : ∀ y ∈ tsupport φ, ψ y = 1)
    (hψψ₁ : ∀ᶠ y in 𝓝ˢ (tsupport ψ), ψ₁ y = 1) (hθψ : ∀ y ∈ tsupport ψ, θ y = 1)
    {a : Symbol n V V d}
    (ha : ∀ (u : 𝓢(CoordinateSpace n, V)) (y : CoordinateSpace n),
      quantizeSchwartzValue a.coefficient u y =
        θ y • t.continuousLinearMapAt ℂ (e.symm y) (P (t.chartCutoffSection he hE θ u) (e.symm y)))
    {R : Opens ℂ} {p : Symbol n V V d} (hp : p.IsParameterElliptic R)
    (b : (l : ℕ) → Symbol n V V (d - ((l + 1 : ℕ) : ℝ))) {N K : ℕ} (hN : N ≠ 0) (hK : K ≠ 0)
    {q : Symbol n V V (d - ((min N K : ℕ) : ℝ))}
    (hpa : ∀ y ∈ tsupport ψ, ∀ ξ, p.coefficient (y, ξ) +
      ∑ l ∈ Finset.range (K - 1), (b l).coefficient (y, ξ) + q.coefficient (y, ξ) =
        a.coefficient (y, ξ)) :
    ∃ τ : R → Symbol n V V (-((min N K : ℕ) : ℝ)),
      (∀ s : ℝ, ∃ C, ∀ r, ∀ hτ : ((Symbol.ofSpatial
        (fun x ↦ ψ x • ContinuousLinearMap.id ℂ V) (ψ.contDiff.smul contDiff_const)).comp
          (τ r)).HasCompactSpatialSupport, ‖Symbol.quantizeSobolev _ hτ s‖ ≤ C) ∧
      ∀ (r : R) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (w : 𝓢(CoordinateSpace n, V)),
        ⇑w = quantizeSchwartzValue (((WeakParameterSymbol.ofSymbol (Symbol.ofSpatial
          (fun x ↦ ψ₁ x • ContinuousLinearMap.id ℂ V) (ψ₁.contDiff.smul contDiff_const))).comp
            (WeakParameterSymbol.expansionRightNormalizedResolventParametrix p hp b N)).toSymbol
              r.property).coefficient (e.sectionCutoffPushforwardSchwartz he t φ
                ((e.symm_image_tsupport_subset_source φ).trans hE) u) →
        ∀ y : CoordinateSpace n, (ψ y : ℂ) • t.continuousLinearMapAt ℂ (e.symm y)
            ((t.chartCutoffSection he hE θ w - (r : ℂ) • P (t.chartCutoffSection he hE θ w))
              (e.symm y)) =
          e.sectionCutoffPushforwardSchwartz he t φ
              ((e.symm_image_tsupport_subset_source φ).trans hE) u y +
            quantizeSchwartzValue ((Symbol.ofSpatial
              (fun x ↦ ψ x • ContinuousLinearMap.id ℂ V) (ψ.contDiff.smul contDiff_const)).comp
                (τ r)).coefficient (e.sectionCutoffPushforwardSchwartz he t φ
                  ((e.symm_image_tsupport_subset_source φ).trans hE) u) y := by
  open WeakParameterSymbol in
  obtain ⟨τ, hτs, hτ⟩ :=
    exists_norm_quantizeSobolev_le_and_expansionRightNormalizedResolventParametrix_eq_add_unscaled
      hp b hN hK q ψ.contDiff ψ.hasCompactSupport ψ₁.contDiff ψ₁.hasCompactSupport hψψ₁
  -- The expansion `p + b₀ + ⋯ + b_{K-2} + q` as a single symbol of order `d`, equal to `a` over
  -- the support of `ψ`.
  set X : Symbol n V V d := p + ∑ l ∈ Finset.range (K - 1),
    Symbol.inclusion (sub_le_self d (Nat.cast_nonneg _)) (b l) +
      Symbol.inclusion (sub_le_self d (Nat.cast_nonneg _)) q
  have hX (z : CoordinateSpace n × CoordinateSpace n) : X.coefficient z = p.coefficient z +
      ∑ l ∈ Finset.range (K - 1), (b l).coefficient z + q.coefficient z := by
    simp [X, Symbol.coefficient_sum]
  exact ⟨τ, hτs, fun r u w hw y ↦ smul_continuousLinearMapAt_sub_smul_chartCutoffSection_apply_eq
    hφψ hθψ ha (p := X) (fun y hy ξ ↦ (hX _).trans (hpa y hy ξ)) r u w y
    (fun h ↦ by simp [h, Symbol.quantizeSchwartzValue_ofSpatial_comp])
    fun c hc ↦ hτ r (hc.trans (funext fun z ↦ by rw [hX])) _ w hw y⟩

/-- *The patched right parametrix of an expansion on a bundle.* Let $`e_i` be finitely many charts
whose sources lie in the base sets of trivializations $`t_i` of {lean}`E`, with cutoffs
$`\varphi_i`, $`\psi_{1i}` and $`\theta_i` in their targets, $`p_i` symbols of order {lean}`d` with
values in the operators on the model fibre {lean}`V`, parameter-elliptic on open sets $`R_i` of
reciprocal parameters, and $`b_{il}` symbols of orders $`d - (l + 1)`. For {lean}`r` in every
$`R_i`, the complex-linear operator $`G(r)` sends a smooth section $`u` of {lean}`E` to the sum over
$`i` of the sections $`t_i^{-1} ((\theta_i w_i) \circ e_i)`, extended by $`0`, of the Schwartz
functions
$`w_i = \psi_{1i} \cdot \operatorname{Op}(B_{n,i}(r)) (\varphi_i \cdot t_i(u \circ e_i^{-1}))`,
where $`B_{n,i}(r)` is the truncated right parametrix of the expansion
$`1 - r (p_i + b_{i0} + b_{i1} + \cdots)`
({name}`TauCeti.WeakParameterSymbol.expansionRightNormalizedResolventParametrix`). When the
$`p_i + b_{i0} + \cdots` are expansions of the chart symbols of $`P`, it is a right parametrix of
$`1 - r P` uniformly on the $`R_i`
({forward}`exists_sectionPatchedExpansionRightNormalizedResolventParametrix_sub_smul_sub_le` in the
namespace TauCeti). -/
def sectionPatchedExpansionRightNormalizedResolventParametrix {ι : Type*} [Fintype ι]
    {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {t : ι → Trivialization V (π V E)} [∀ i, MemTrivializationAtlas (t i)]
    (hE : ∀ i, (e i).source ⊆ (t i).baseSet) (φ ψ₁ θ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ))
    {R : ι → Opens ℂ} {p : ι → Symbol n V V d} (hp : ∀ i, (p i).IsParameterElliptic (R i))
    (b : ι → (l : ℕ) → Symbol n V V (d - ((l + 1 : ℕ) : ℝ))) (N : ℕ) (r : ℂ)
    (hr : ∀ i, r ∈ R i) :
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ :=
  sectionPatchedSymbolQuantization he hE φ θ
    (fun i ↦ ((WeakParameterSymbol.ofSymbol (Symbol.ofSpatial
      (fun x ↦ ψ₁ i x • ContinuousLinearMap.id ℂ V) ((ψ₁ i).contDiff.smul contDiff_const))).comp
        (WeakParameterSymbol.expansionRightNormalizedResolventParametrix (p i) (hp i) (b i)
          N)).toSymbol (hr i))
    fun i ↦ WeakParameterSymbol.hasCompactSpatialSupport_toSymbol_ofSymbol_ofSpatial_comp
      (ψ₁ i).contDiff (ψ₁ i).hasCompactSupport _ (hr i)

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [∀ x, IsScalarTower ℝ ℂ (E x)] in
/-- The patched parametrix of an expansion $`G(r) u` is the sum over the charts of the sections
$`t_i^{-1} ((\theta_i w_i) \circ e_i)` of the Schwartz functions
$`w_i = \psi_{1i} \cdot \operatorname{Op}(B_{n,i}(r)) (\varphi_i \cdot t_i(u \circ e_i^{-1}))`. -/
theorem sectionPatchedExpansionRightNormalizedResolventParametrix_eq_sum {ι : Type*} [Fintype ι]
    {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {t : ι → Trivialization V (π V E)} [∀ i, MemTrivializationAtlas (t i)]
    (hE : ∀ i, (e i).source ⊆ (t i).baseSet) (φ ψ₁ θ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ))
    {R : ι → Opens ℂ} {p : ι → Symbol n V V d} (hp : ∀ i, (p i).IsParameterElliptic (R i))
    (b : ι → (l : ℕ) → Symbol n V V (d - ((l + 1 : ℕ) : ℝ))) (N : ℕ) (r : ℂ)
    (hr : ∀ i, r ∈ R i) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)
    (w : ι → 𝓢(CoordinateSpace n, V))
    (hw : ∀ i, ⇑(w i) = quantizeSchwartzValue (((WeakParameterSymbol.ofSymbol (Symbol.ofSpatial
      (fun x ↦ ψ₁ i x • ContinuousLinearMap.id ℂ V) ((ψ₁ i).contDiff.smul contDiff_const))).comp
        (WeakParameterSymbol.expansionRightNormalizedResolventParametrix (p i) (hp i) (b i)
          N)).toSymbol (hr i)).coefficient ((e i).sectionCutoffPushforwardSchwartz (he i) (t i)
            (φ i) (((e i).symm_image_tsupport_subset_source (φ i)).trans (hE i)) u)) :
    sectionPatchedExpansionRightNormalizedResolventParametrix he hE φ ψ₁ θ hp b N r hr u =
      ∑ i, (t i).chartCutoffSection (he i) (hE i) (θ i) (w i) :=
  sectionPatchedSymbolQuantization_eq_sum he hE φ θ _ _ u w hw

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [∀ x, IsScalarTower ℝ ℂ (E x)] in
/-- The patched parametrix of an expansion $`G(r) u` is a sum over the charts of sections
$`t_i^{-1} ((\theta_i w_i) \circ e_i)` of some Schwartz functions $`w_i` with values
$`\psi_{1i} \cdot \operatorname{Op}(B_{n,i}(r)) (\varphi_i \cdot t_i(u \circ e_i^{-1}))`. -/
theorem exists_sectionPatchedExpansionRightNormalizedResolventParametrix_eq_sum {ι : Type*}
    [Fintype ι] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {t : ι → Trivialization V (π V E)} [∀ i, MemTrivializationAtlas (t i)]
    (hE : ∀ i, (e i).source ⊆ (t i).baseSet) (φ ψ₁ θ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ))
    {R : ι → Opens ℂ} {p : ι → Symbol n V V d} (hp : ∀ i, (p i).IsParameterElliptic (R i))
    (b : ι → (l : ℕ) → Symbol n V V (d - ((l + 1 : ℕ) : ℝ))) (N : ℕ) (r : ℂ)
    (hr : ∀ i, r ∈ R i) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    ∃ w : ι → 𝓢(CoordinateSpace n, V),
      (∀ i, ⇑(w i) = quantizeSchwartzValue (((WeakParameterSymbol.ofSymbol (Symbol.ofSpatial
        (fun x ↦ ψ₁ i x • ContinuousLinearMap.id ℂ V) ((ψ₁ i).contDiff.smul contDiff_const))).comp
          (WeakParameterSymbol.expansionRightNormalizedResolventParametrix (p i) (hp i) (b i)
            N)).toSymbol (hr i)).coefficient ((e i).sectionCutoffPushforwardSchwartz (he i) (t i)
              (φ i) (((e i).symm_image_tsupport_subset_source (φ i)).trans (hE i)) u)) ∧
      sectionPatchedExpansionRightNormalizedResolventParametrix he hE φ ψ₁ θ hp b N r hr u =
        ∑ i, (t i).chartCutoffSection (he i) (hE i) (θ i) (w i) :=
  exists_sectionPatchedSymbolQuantization_eq_sum he hE φ θ _ _ u

omit [∀ x, IsScalarTower ℝ ℂ (E x)] in
/-- *The patched parametrix of an expansion gains {lean}`d` orders after multiplication by $`r`.*
For every real {lean}`s`, the operators $`r G(r)`, $`G(r)` the patched parametrix of an expansion on
a bundle ({name}`TauCeti.sectionPatchedExpansionRightNormalizedResolventParametrix`), map
$`H^s(M; E)` to $`H^{s + d}(M; E)`, in the chart readings of any chart and frame data whose cutoffs
add up to $`1`, with norm bounded uniformly in all parameters $`r` in every $`R_i`. The truncated
parametrices decay in the parameter
({name}`TauCeti.WeakParameterSymbol.hasParameterDecay_expansionRightNormalizedResolventParametrix`),
so $`r \psi_{1i} B_{n,i}(r)` is a weakly parametric symbol of frequency order $`-d`. At
$`r = 1 / \lambda`, $`-r G(r)` is the corresponding parametrix of the resolvent
$`(P - \lambda)^{-1}`. -/
theorem exists_norm_smul_sectionPatchedExpansionRightNormalizedResolventParametrix_le
    {κ ν : Type*} [Fintype κ] [Fintype ν] {c : κ → OpenPartialHomeomorph M (CoordinateSpace n)}
    (hc : ∀ j, c j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (Φ : ∀ j, 𝓓(⟨(c j).target, (c j).open_target⟩, ℝ)) (s₀ : κ → Trivialization V (π V E))
    [∀ j, MemTrivializationAtlas (s₀ j)] (ρ₀ : κ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯)
    (hρ₀ : ∀ j, tsupport (ρ₀ j) ⊆ (s₀ j).baseSet) (b₀ : Module.Basis ν ℂ V)
    (hΦ : ∀ x, ∑ j, (c j).cutoffPullback (hc j) (Φ j) 1 x = 1)
    (hρΦ : ∀ j, ∀ y ∈ tsupport (Φ j), ρ₀ j ((c j).symm y) = 1) {ι : Type*} [Fintype ι]
    {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {t : ι → Trivialization V (π V E)} [∀ i, MemTrivializationAtlas (t i)]
    (hE : ∀ i, (e i).source ⊆ (t i).baseSet) (φ ψ₁ θ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ))
    {R : ι → Opens ℂ} {p : ι → Symbol n V V d} (hp : ∀ i, (p i).IsParameterElliptic (R i))
    (b : ι → (l : ℕ) → Symbol n V V (d - ((l + 1 : ℕ) : ℝ))) (N : ℕ) (s : ℝ) :
    ∃ C, ∀ (r : ℂ) (hr : ∀ i, r ∈ R i) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
      ‖sectionChartReading hc Φ s₀ ρ₀ hρ₀ b₀ (s + d)
          (r • sectionPatchedExpansionRightNormalizedResolventParametrix he hE φ ψ₁ θ hp b N r hr
            u)‖ ≤
        C * ‖sectionChartReading hc Φ s₀ ρ₀ hρ₀ b₀ s u‖ := by
  -- `r ψ₁ᵢ Bₙ,ᵢ(r)` is a weakly parametric symbol `Bᵢ(r)` of frequency order `-d`, vanishing
  -- outside the support of `ψ₁ᵢ`.
  choose B hB hBA using fun i ↦
    ((WeakParameterSymbol.hasParameterDecay_expansionRightNormalizedResolventParametrix
      (hp := hp i) (a := b i) N).comp_right (WeakParameterSymbol.ofSymbol (R := R i) (d := d)
        (Symbol.ofSpatial (fun x ↦ ψ₁ i x • ContinuousLinearMap.id ℂ V)
          ((ψ₁ i).contDiff.smul contDiff_const)))).exists_quantizeSchwartzValue_eq_smul
      (K := tsupport (ψ₁ i)) fun r x hx ξ ↦
        WeakParameterSymbol.coefficient_toSymbol_ofSymbol_ofSpatial_comp_eq_zero_of_notMem_tsupport
          (ψ₁ i).contDiff _ r.property hx ξ
  obtain ⟨C, hC⟩ := exists_norm_sectionChartReading_sum_chartCutoffSection_toSymbol_le
    (hρ₀ := hρ₀) (b₀ := b₀) hΦ hρΦ he hE φ θ B hB s
  refine ⟨C, fun r hr u ↦ ?_⟩
  obtain ⟨w, hw, hG⟩ :=
    exists_sectionPatchedExpansionRightNormalizedResolventParametrix_eq_sum he hE φ ψ₁ θ hp b N r
      hr u
  -- `r wᵢ` is the quantization of `Bᵢ(r)`.
  have h := hC r hr u (fun i ↦ r • w i) fun i ↦ funext fun y ↦ by
    rw [smul_apply, hw, hBA i ⟨r, hr i⟩, Pi.smul_apply]
  simp only [Trivialization.chartCutoffSection_smul, ← Finset.smul_sum] at h
  rwa [hG, show s + d = s - (0 + 0 - d) by ring]

omit [∀ x, IsScalarTower ℝ ℂ (E x)] in
/-- *The error of one local parametrix of an expansion on the bundle.* In the setting of
{name}`TauCeti.exists_expansionRightNormalizedResolventParametrix_chartCutoffSection_sub_smul_eq_add`,
with $`\psi = 1` near the support of {lean}`φ` and $`\theta = 1` on the support of {lean}`ψ₁`, the
error $`g - r P g - \varphi u` of the section $`g = t^{-1} ((\theta w) \circ e)` of
$`w = \psi_1 \cdot \operatorname{Op}(B_n(r)) (\varphi \cdot t(u \circ e^{-1}))` gains
{lean}`min N K` orders on {lean}`M`, uniformly in all $`r \in R`, in the chart readings of any chart
partition. -/
private theorem exists_norm_sectionChartReading_expansionRightNormalizedResolventParametrix_sub_le
    (hP : P ∈ sectionClassicalPseudodifferentialOperators d)
    {κ ν : Type*} [Fintype κ] [Fintype ν] {c : κ → OpenPartialHomeomorph M (CoordinateSpace n)}
    {hc : ∀ j, c j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
    {Φ : ∀ j, 𝓓(⟨(c j).target, (c j).open_target⟩, ℝ)} {s₀ : κ → Trivialization V (π V E)}
    [∀ j, MemTrivializationAtlas (s₀ j)] {ρ₀ : κ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
    {hρ₀ : ∀ j, tsupport (ρ₀ j) ⊆ (s₀ j).baseSet} {b₀ : Module.Basis ν ℂ V}
    (hΦ : ∀ x, ∑ j, (c j).cutoffPullback (hc j) (Φ j) 1 x = 1)
    (hρΦ : ∀ j, ∀ y ∈ tsupport (Φ j), ρ₀ j ((c j).symm y) = 1)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M) (hE : e.source ⊆ t.baseSet)
    {φ ψ ψ₁ θ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} (hφψ : ∀ᶠ y in 𝓝ˢ (tsupport φ), ψ y = 1)
    (hψψ₁ : ∀ᶠ y in 𝓝ˢ (tsupport ψ), ψ₁ y = 1) (hψ₁θ : ∀ y ∈ tsupport ψ₁, θ y = 1)
    {a : Symbol n V V d}
    (ha : ∀ (u : 𝓢(CoordinateSpace n, V)) (y : CoordinateSpace n),
      quantizeSchwartzValue a.coefficient u y =
        θ y • t.continuousLinearMapAt ℂ (e.symm y) (P (t.chartCutoffSection he hE θ u) (e.symm y)))
    {R : Opens ℂ} {p : Symbol n V V d} (hp : p.IsParameterElliptic R)
    (b : (l : ℕ) → Symbol n V V (d - ((l + 1 : ℕ) : ℝ))) {N K : ℕ} (hN : N ≠ 0) (hK : K ≠ 0)
    {q : Symbol n V V (d - ((min N K : ℕ) : ℝ))}
    (hpa : ∀ y ∈ tsupport ψ, ∀ ξ, p.coefficient (y, ξ) +
      ∑ l ∈ Finset.range (K - 1), (b l).coefficient (y, ξ) + q.coefficient (y, ξ) =
        a.coefficient (y, ξ))
    (s : ℝ) :
    ∃ C, ∀ (r : R) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (w : 𝓢(CoordinateSpace n, V)),
      ⇑w = quantizeSchwartzValue (((WeakParameterSymbol.ofSymbol (Symbol.ofSpatial
        (fun x ↦ ψ₁ x • ContinuousLinearMap.id ℂ V) (ψ₁.contDiff.smul contDiff_const))).comp
          (WeakParameterSymbol.expansionRightNormalizedResolventParametrix p hp b N)).toSymbol
            r.property).coefficient (e.sectionCutoffPushforwardSchwartz he t φ
              ((e.symm_image_tsupport_subset_source φ).trans hE) u) →
      ‖sectionChartReading hc Φ s₀ ρ₀ hρ₀ b₀ (s + ((min N K : ℕ) : ℝ))
          (t.chartCutoffSection he hE θ w - (r : ℂ) • P (t.chartCutoffSection he hE θ w) -
            e.complexCutoffPullback he φ 1 • u)‖ ≤
        C * ‖sectionChartReading hc Φ s₀ ρ₀ hρ₀ b₀ s u‖ := by
  -- `θ = 1` on the support of `ψ`, since `ψ₁ = 1` there.
  have hθψ : ∀ y ∈ tsupport ψ, θ y = 1 := fun y hy ↦
    hψ₁θ y (subset_tsupport _ (by simp [hψψ₁.self_of_nhdsSet y hy]))
  obtain ⟨τ, hτs, hid⟩ :=
    exists_expansionRightNormalizedResolventParametrix_chartCutoffSection_sub_smul_eq_add he hE
      (fun y hy ↦ hφψ.self_of_nhdsSet y hy) hψψ₁ hθψ ha hp b hN hK hpa
  set uφ := e.sectionCutoffPushforwardSchwartz he t φ
    ((e.symm_image_tsupport_subset_source φ).trans hE)
  set A := (WeakParameterSymbol.ofSymbol (Symbol.ofSpatial
    (fun x ↦ ψ₁ x • ContinuousLinearMap.id ℂ V) (ψ₁.contDiff.smul contDiff_const))).comp
      (WeakParameterSymbol.expansionRightNormalizedResolventParametrix p hp b N)
  -- The local parametrices `wA`, as Schwartz functions.
  set wA := fun (r : R) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) ↦
    ((WeakParameterSymbol.hasCompactSpatialSupport_toSymbol_ofSymbol_ofSpatial_comp
      ψ₁.contDiff ψ₁.hasCompactSupport
        (WeakParameterSymbol.expansionRightNormalizedResolventParametrix p hp b N)
        r.property).hasCompactSupport_quantizeSchwartzValue (uφ u)).toSchwartzMap
      (Symbol.contDiff_quantizeSchwartzValue _ _)
  have hwA (r : R) u : ⇑(wA r u) = _ := funext (HasCompactSupport.toSchwartzMap_toFun _ _)
  -- The identity in the chart, read on `M` with local remainders `T` gaining `min N K` orders.
  obtain ⟨T, hT, hidT⟩ :=
    exists_norm_sectionChartReading_le_and_complexCutoffPullback_one_smul_sub_smul_eq (hρ₀ := hρ₀)
      (b₀ := b₀) hΦ hρΦ he hE hθψ τ hτs (fun r u ↦ t.chartCutoffSection he hE θ (wA r u))
      (fun _ ↦ 1) (fun r u y ↦ by rw [one_smul]; exact hid r u (wA r u) (hwA r u) y) s
  obtain ⟨C, hC⟩ := exists_norm_sectionChartReading_sub_smul_sub_le_of_hasParameterDecay hP hΦ
    hρΦ he hE hφψ hψ₁θ A (fun r x hx ξ ↦
      WeakParameterSymbol.coefficient_toSymbol_ofSymbol_ofSpatial_comp_eq_zero_of_notMem_tsupport
        ψ₁.contDiff _ r.property hx ξ)
    ((WeakParameterSymbol.hasParameterDecay_expansionRightNormalizedResolventParametrix
      N).comp_right _) wA hwA T hT fun r u ↦ by simpa only [one_smul] using hidT r u
  refine ⟨C, fun r u w hw ↦ ?_⟩
  obtain rfl : w = wA r u := SchwartzMap.ext fun y ↦ by rw [hw, hwA]
  rw [show s + ((min N K : ℕ) : ℝ) = s - -((min N K : ℕ) : ℝ) by ring]
  exact hC r u

omit [∀ x, IsScalarTower ℝ ℂ (E x)] in
/-- *The patched right parametrix of an expansion inverts $`1 - r P` uniformly on a sector.* Let
$`P : \Gamma(E) \to \Gamma(E)` be a classical pseudodifferential operator of order {lean}`d`. Let
$`e_i` be finitely many charts whose sources lie in the base sets of trivializations $`t_i` of
{lean}`E`, $`\varphi_i` cutoffs in their targets whose readings $`\varphi_i \circ e_i` on {lean}`M`
add up to $`1`, which forces {lean}`M` to be compact, and $`\psi_i`, $`\psi_{1i}`, $`\theta_i`
cutoffs in the same charts with $`\psi_i = 1` near the support of $`\varphi_i`, $`\psi_{1i} = 1`
near that of $`\psi_i` and $`\theta_i = 1` on that of $`\psi_{1i}`. Let $`a_i` be a symbol whose
quantization is the compression
$`u \mapsto \theta_i \cdot t_i (P (t_i^{-1} ((\theta_i u) \circ e_i))) \circ e_i^{-1}` of {lean}`P`,
and suppose that over the support of $`\psi_i`

$`a_i = p_i + b_{i0} + \cdots + b_i,K-2 + q_i`

with $`p_i` of order {lean}`d` parameter-elliptic on an open set $`R_i` of reciprocal parameters,
$`b_{il}` of order $`d - (l + 1)` and $`q_i` of order {lean}`d - min N K`, for some $`N, K \ge 1`.
Then the patched parametrix $`G(r)` of the expansions
({name}`TauCeti.sectionPatchedExpansionRightNormalizedResolventParametrix`) is a right parametrix of
$`1 - r P` whose remainder gains {lean}`min N K` orders uniformly in the parameters: for the chart
readings of any chart and frame data whose cutoffs add up to $`1` and every real {lean}`s` there is
$`C` with

$`\|G(r) u - r P (G(r) u) - u\|_{H^{s + \min(N, K)}(M; E)} \le C \|u\|_{H^s(M; E)}`

for every smooth section $`u` and every $`r` in all the $`R_i`. Unlike
{name}`exists_isParameterElliptic_sectionPatchedRightNormalizedResolventParametrix_sub_smul_sub_le`,
no bound on $`r` is required: the $`R_i` may be any open sets in a sector
$`\operatorname{Re} r \le \delta \|r\|`, $`\delta < 1`, on which positive models of the chart
symbols are parameter-elliptic
({name}`TauCeti.exists_isHomogeneousAbove_isParameterElliptic_eq_add_sum_add_of_chartCutoffSection`),
such as the open left half-plane, so that the spectral parameters $`\lambda = 1 / r` range over the
whole negative real axis, as Balakrishnan's formula for the negative powers requires. -/
theorem exists_sectionPatchedExpansionRightNormalizedResolventParametrix_sub_smul_sub_le
    (hP : P ∈ sectionClassicalPseudodifferentialOperators d)
    {κ ν : Type*} [Fintype κ] [Fintype ν] {c : κ → OpenPartialHomeomorph M (CoordinateSpace n)}
    (hc : ∀ j, c j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (Φ : ∀ j, 𝓓(⟨(c j).target, (c j).open_target⟩, ℝ)) (s₀ : κ → Trivialization V (π V E))
    [∀ j, MemTrivializationAtlas (s₀ j)] (ρ₀ : κ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯)
    (hρ₀ : ∀ j, tsupport (ρ₀ j) ⊆ (s₀ j).baseSet) (b₀ : Module.Basis ν ℂ V)
    (hΦ : ∀ x, ∑ j, (c j).cutoffPullback (hc j) (Φ j) 1 x = 1)
    (hρΦ : ∀ j, ∀ y ∈ tsupport (Φ j), ρ₀ j ((c j).symm y) = 1)
    {ι : Type*} [Fintype ι] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {t : ι → Trivialization V (π V E)} [∀ i, MemTrivializationAtlas (t i)]
    (hE : ∀ i, (e i).source ⊆ (t i).baseSet)
    {φ ψ ψ₁ θ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}
    (hφ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (φ i) 1 x = 1)
    (hφψ : ∀ i, ∀ᶠ y in 𝓝ˢ (tsupport (φ i)), ψ i y = 1)
    (hψψ₁ : ∀ i, ∀ᶠ y in 𝓝ˢ (tsupport (ψ i)), ψ₁ i y = 1)
    (hψ₁θ : ∀ i, ∀ y ∈ tsupport (ψ₁ i), θ i y = 1) {a : ι → Symbol n V V d}
    (ha : ∀ i (u : 𝓢(CoordinateSpace n, V)) (y : CoordinateSpace n),
      quantizeSchwartzValue (a i).coefficient u y = θ i y • (t i).continuousLinearMapAt ℂ
        ((e i).symm y) (P ((t i).chartCutoffSection (he i) (hE i) (θ i) u) ((e i).symm y)))
    {R : ι → Opens ℂ} {p : ι → Symbol n V V d} (hp : ∀ i, (p i).IsParameterElliptic (R i))
    (b : ι → (l : ℕ) → Symbol n V V (d - ((l + 1 : ℕ) : ℝ))) {N K : ℕ} (hN : N ≠ 0)
    (hK : K ≠ 0) {q : ι → Symbol n V V (d - ((min N K : ℕ) : ℝ))}
    (hpa : ∀ i, ∀ y ∈ tsupport (ψ i), ∀ ξ, (p i).coefficient (y, ξ) +
      ∑ l ∈ Finset.range (K - 1), (b i l).coefficient (y, ξ) + (q i).coefficient (y, ξ) =
        (a i).coefficient (y, ξ))
    (s : ℝ) :
    ∃ C, ∀ (r : ℂ) (hr : ∀ i, r ∈ R i) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
      ‖sectionChartReading hc Φ s₀ ρ₀ hρ₀ b₀ (s + ((min N K : ℕ) : ℝ))
          (sectionPatchedExpansionRightNormalizedResolventParametrix he hE φ ψ₁ θ hp b N r hr u -
            r • P (sectionPatchedExpansionRightNormalizedResolventParametrix he hE φ ψ₁ θ hp b N
              r hr u) - u)‖ ≤
        C * ‖sectionChartReading hc Φ s₀ ρ₀ hρ₀ b₀ s u‖ := by
  choose C hC using fun i ↦
    exists_norm_sectionChartReading_expansionRightNormalizedResolventParametrix_sub_le hP
      (hρ₀ := hρ₀) (b₀ := b₀) hΦ hρΦ (he i) (hE i) (hφψ i) (hψψ₁ i) (hψ₁θ i) (ha i) (hp i) (b i) hN
      hK (hpa i) s
  refine ⟨∑ i, C i, fun r hr u ↦ ?_⟩
  obtain ⟨w, hw, hG⟩ :=
    exists_sectionPatchedExpansionRightNormalizedResolventParametrix_eq_sum he hE φ ψ₁ θ hp b N r
      hr u
  -- Sum the errors of the charts; the `φᵢ ∘ eᵢ` add up to `1`.
  rw [hG]
  exact norm_sectionChartReading_sum_sub_smul_sub_le hφ _ r u fun i ↦ hC i ⟨r, hr i⟩ u (w i) (hw i)

/-- *A resolvent parametrix of a positive elliptic operator on a bundle, uniformly on a sector and
to any order.* Let the fibres of {lean}`E` carry real inner products depending continuously on the
base point and invariant under multiplication by $`i`, and let $`P : \Gamma(E) \to \Gamma(E)` be a
classical pseudodifferential operator of order {lean}`d` whose principal symbol is symmetric for the
fibre metric and positive definite at every nonzero covector. Let $`e_i` be finitely many charts
whose sources lie in the base sets of trivializations $`t_i` of {lean}`E`, $`\varphi_i` cutoffs in
their targets whose readings $`\varphi_i \circ e_i` on {lean}`M` add up to $`1`, and $`\psi_i`,
$`\psi_{1i}`, $`\theta_i` cutoffs in the same charts with $`\psi_i = 1` near the support of
$`\varphi_i`, $`\psi_{1i} = 1` near that of $`\psi_i` and $`\theta_i = 1` on that of $`\psi_{1i}`.
Let {lean}`R` be an open set of reciprocal parameters in a sector
$`\operatorname{Re} r \le \delta \|r\|` with $`\delta < 1`.

Then there are symbols $`p_i` of order {lean}`d`, homogeneous of degree {lean}`d` above the radius
$`2` and parameter-elliptic on {lean}`R`, and symbols $`b_{il}` of orders $`d - (l + 1)`,
homogeneous of these degrees above the radius $`2`, with the following properties. Near the support
of $`\psi_i`, $`p_i` is the principal symbol of the symbol $`a_i` of the compression
$`u \mapsto \theta_i \cdot t_i (P (t_i^{-1} ((\theta_i u) \circ e_i))) \circ e_i^{-1}` of {lean}`P`
at the frequencies of norm at least $`2`, where also $`b_{il}` is the homogeneous term
$`a_{d - (l + 1)}` of $`a_i`, and for every $`K \ge 1`, $`a_i` is $`p_i + b_{i0} + \cdots + b_i,K-2`
plus a symbol of order $`d - K`. For every $`N \ge 1`, the patched parametrix $`G(r)` of these
expansions with $`N` terms
({name}`TauCeti.sectionPatchedExpansionRightNormalizedResolventParametrix`) is a right parametrix of
$`1 - r P` gaining $`N` orders uniformly on all of {lean}`R`: for the chart readings of any chart
and frame data whose cutoffs add up to $`1` and every real $`s` there is $`C` with

$`\|G(r) u - r P (G(r) u) - u\|_{H^{s + N}(M; E)} \le C \|u\|_{H^s(M; E)}`

for every smooth section $`u` and every $`r \in R`. Unlike
{name}`exists_isParameterElliptic_sectionPatchedRightNormalizedResolventParametrix_sub_smul_sub_le`,
the set {lean}`R` need not be bounded, so the spectral parameters $`\lambda = 1 / r` may approach
$`0`. -/
theorem exists_sectionPatchedExpansionRightNormalizedResolventParametrix_sub_smul_sub_le_of_pos
    [IsContinuousRiemannianBundle V E]
    (hI : ∀ x (u w : E x), ⟪Complex.I • u, Complex.I • w⟫_ℝ = ⟪u, w⟫_ℝ)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators d)
    (hsym : ∀ (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ),
      ((sectionClassicalPrincipalSymbol d P x ξ).restrictScalars ℝ).IsSymmetric)
    (hpos : ∀ (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ), ξ ≠ 0 →
      ∀ v : E x, v ≠ 0 → 0 < ⟪sectionClassicalPrincipalSymbol d P x ξ v, v⟫_ℝ)
    {κ ν : Type*} [Fintype κ] [Fintype ν] {c : κ → OpenPartialHomeomorph M (CoordinateSpace n)}
    (hc : ∀ j, c j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (Φ : ∀ j, 𝓓(⟨(c j).target, (c j).open_target⟩, ℝ)) (s₀ : κ → Trivialization V (π V E))
    [∀ j, MemTrivializationAtlas (s₀ j)] (ρ₀ : κ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯)
    (hρ₀ : ∀ j, tsupport (ρ₀ j) ⊆ (s₀ j).baseSet) (b₀ : Module.Basis ν ℂ V)
    (hΦ : ∀ x, ∑ j, (c j).cutoffPullback (hc j) (Φ j) 1 x = 1)
    (hρΦ : ∀ j, ∀ y ∈ tsupport (Φ j), ρ₀ j ((c j).symm y) = 1)
    {ι : Type*} [Fintype ι] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {t : ι → Trivialization V (π V E)} [∀ i, MemTrivializationAtlas (t i)]
    (hE : ∀ i, (e i).source ⊆ (t i).baseSet)
    {φ ψ ψ₁ θ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}
    (hφ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (φ i) 1 x = 1)
    (hφψ : ∀ i, ∀ᶠ y in 𝓝ˢ (tsupport (φ i)), ψ i y = 1)
    (hψψ₁ : ∀ i, ∀ᶠ y in 𝓝ˢ (tsupport (ψ i)), ψ₁ i y = 1)
    (hψ₁θ : ∀ i, ∀ y ∈ tsupport (ψ₁ i), θ i y = 1)
    {δ : ℝ} (hδ : δ < 1) {R : Opens ℂ} (hR : ∀ r ∈ R, r.re ≤ δ * ‖r‖) :
    ∃ (p : ι → Symbol n V V d) (hp : ∀ i, (p i).IsParameterElliptic R)
      (b : ι → (l : ℕ) → Symbol n V V (d - ((l + 1 : ℕ) : ℝ))),
      (∀ i, (p i).IsHomogeneousAbove d 2 ∧
        (∀ l, (b i l).IsHomogeneousAbove (d - ((l + 1 : ℕ) : ℝ)) 2) ∧
        ∃ a : ClassicalSymbol n V V d,
          (∀ (u : 𝓢(CoordinateSpace n, V)) (y : CoordinateSpace n),
            quantizeSchwartzValue a.toSymbol.coefficient u y = θ i y •
              (t i).continuousLinearMapAt ℂ ((e i).symm y)
                (P ((t i).chartCutoffSection (he i) (hE i) (θ i) u) ((e i).symm y))) ∧
          (∀ᶠ y in 𝓝ˢ (tsupport (ψ i)), ∀ ξ, 2 ≤ ‖ξ‖ →
            (p i).coefficient (y, ξ) = a.principal.coefficient (y, ξ)) ∧
          (∀ l y ξ, 2 ≤ ‖ξ‖ → (b i l).coefficient (y, ξ) = (a.term (l + 1)).coefficient (y, ξ)) ∧
          ∀ K : ℕ, K ≠ 0 → ∃ q : Symbol n V V (d - K), q.HasCompactSpatialSupport ∧
            ∀ᶠ y in 𝓝ˢ (tsupport (ψ i)), ∀ ξ, a.toSymbol.coefficient (y, ξ) =
              (p i).coefficient (y, ξ) + ∑ l ∈ Finset.range (K - 1), (b i l).coefficient (y, ξ) +
                q.coefficient (y, ξ)) ∧
      ∀ N : ℕ, N ≠ 0 → ∀ s : ℝ, ∃ C, ∀ (r : ℂ) (hr : r ∈ R)
        (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
        ‖sectionChartReading hc Φ s₀ ρ₀ hρ₀ b₀ (s + N)
          (sectionPatchedExpansionRightNormalizedResolventParametrix he hE φ ψ₁ θ hp b N r
              (fun _ ↦ hr) u -
            r • P (sectionPatchedExpansionRightNormalizedResolventParametrix he hE φ ψ₁ θ hp b N
              r (fun _ ↦ hr) u) - u)‖ ≤
          C * ‖sectionChartReading hc Φ s₀ ρ₀ hρ₀ b₀ s u‖ := by
  -- In each chart, the chart symbol is a positive model `pᵢ` plus its lower homogeneous terms
  -- `bᵢₗ`, up to any order.
  choose a ha using fun i ↦
    exists_quantizeSchwartzValue_eq_apply_chartCutoffSection (he i) (t i) (hE i) hP (t i) (hE i)
      (θ i) (θ i)
  choose p hpd hp hpσ b hbd hba hq using fun i ↦
    exists_isHomogeneousAbove_isParameterElliptic_eq_add_sum_add_of_chartCutoffSection hI hP
      (he i) (hE i) (hψψ₁ i) (hψ₁θ i) (fun y _ ξ ↦ hsym _ ξ) (fun y _ ξ hξ ↦ hpos _ ξ hξ) (ha i)
  have hpR (i : ι) : (p i).IsParameterElliptic R := hp i hδ hR
  refine ⟨p, hpR, b, fun i ↦ ⟨hpd i, hbd i, a i, ha i, hpσ i, hba i, hq i⟩, fun N hN s ↦ ?_⟩
  -- The expansions with `K = N` terms, so the remainder gains `min N N = N` orders.
  choose q _ hapq using fun i ↦ hq i N hN
  have hord : d - N ≤ d - ((min N N : ℕ) : ℝ) := by simp
  obtain ⟨C, hC⟩ := exists_sectionPatchedExpansionRightNormalizedResolventParametrix_sub_smul_sub_le
    hP hc Φ s₀ ρ₀ hρ₀ b₀ hΦ hρΦ he hE hφ hφψ hψψ₁ hψ₁θ ha hpR b hN hN
    (q := fun i ↦ Symbol.inclusion hord (q i))
    (fun i y hy ξ ↦ by rw [Symbol.coefficient_inclusion, (hapq i).self_of_nhdsSet y hy ξ]) s
  refine ⟨C, fun r hr u ↦ ?_⟩
  have h := hC r (fun _ ↦ hr) u
  rwa [min_self] at h

end TauCeti
