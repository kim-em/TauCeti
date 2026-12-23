/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.PrincipalSymbol
public import TauCeti.Analysis.Pseudodifferential.Symbol.WeakParameter.Expansion.OperatorParametrix
public import TauCeti.Analysis.Pseudodifferential.Manifold.Sobolev.Basic
public import TauCeti.Analysis.Pseudodifferential.Manifold.Sobolev.ChartQuantization.WeakParameter
public import TauCeti.Geometry.Manifold.DifferentialOperator.ChartCompression.Schwartz
import TauCeti.Analysis.Pseudodifferential.Manifold.Smoothing
import TauCeti.Analysis.Pseudodifferential.Pseudolocality
import TauCeti.Analysis.Pseudodifferential.Symbol.WeakParameter.Classical
import TauCeti.Geometry.Manifold.DifferentialOperator.ChartCompression.Cutoff
import TauCeti.Geometry.Manifold.MFDeriv.ModelChart
import scripts.DocRoles

set_option doc.verso true

/-!
# The weakly parametric resolvent parametrix of a positive elliptic operator

Let $`P` be a classical pseudodifferential operator of order $`d` on a manifold $`M` modelled on
$`\mathbb{R}^n` ({name}`TauCeti.classicalPseudodifferentialOperators`) whose principal symbol
$`\sigma_d(P)` is positive at every nonzero covector, as for a strictly positive self-adjoint
elliptic operator
({name (scope := "TauCeti.Analysis.Pseudodifferential.Manifold.Positivity")}`TauCeti.IsClassicalElliptic.classicalPrincipalSymbol_pos`).
Seeley's construction of the complex powers of $`P` approximates the normalized resolvent
$`(1 - r P)^{-1} = -\lambda (P - \lambda)^{-1}`, $`r = 1 / \lambda`, by parametrices built in the
weakly parametric calculus of Grubb and Seeley, whose remainders are controlled uniformly in the
spectral parameter. This file reads that construction in one chart, and patches the local
parametrices over a finite atlas of a compact manifold.

Let $`e` be a chart of the maximal atlas and $`\varphi`, $`\psi`, $`\psi_1`, $`\theta` cutoffs in
its target, with $`\psi = 1` on the support of $`\varphi`, $`\psi_1 = 1` near that of $`\psi` and
$`\theta = 1` on that of $`\psi_1`. Let $`a` be the symbol of the chart compression
$`u \mapsto \theta \cdot (P ((\theta u) \circ e)) \circ e^{-1}`. Its principal symbol is
$`\sigma_d(P)` read in the chart
({name}`TauCeti.coefficient_principal_eq_classicalPrincipalSymbol`), hence positive near the support
of $`\psi`. For a sector $`R` of reciprocal parameters, $`\operatorname{Re} r \le c \|r\|` with
$`c < 1`, there are then $`r_0 > 0` and a symbol $`p` of order $`d`, equal to $`a` near the support
of $`\psi`, which is parameter-elliptic on the parameters $`r \in R` with $`\|r\| < r_0`
({name}`TauCeti.ClassicalSymbol.exists_isParameterElliptic_inter_ball_eq_of_pos`). With $`B_n(r)`
the truncated right parametrix of $`1 - r p`
({name}`TauCeti.WeakParameterSymbol.rightNormalizedResolventParametrix`) and $`g` the pullback
through $`\theta` of $`\psi_1 \cdot \operatorname{Op}(B_n(r)) (\varphi \cdot (u \circ e^{-1}))`, for
every smooth $`u` on $`M`

$`\psi \cdot ((g - r P g) \circ e^{-1}) = \varphi \cdot (u \circ e^{-1}) + r \operatorname{Op}(\psi \tau(r)) (\varphi \cdot (u \circ e^{-1}))`

on the chart target, where the symbols $`\tau(r)` of order $`d - N` give operators
$`H^s \to H^{s + N - d}` bounded uniformly in $`r`
({forward}`TauCeti.exists_isParameterElliptic_rightNormalizedResolventParametrix_sub_smul_eq_add`).
Since $`r = 1 / \lambda`, the local parametrix thus inverts $`1 - r P` near the support of
$`\varphi`, up to an error of size $`O(\|\lambda\|^{-1})` from $`H^s` to $`H^{s + N - d}`, for all
large spectral parameters in the sector.

Unlike a differential operator, $`P` is not local, so the identity is stated after multiplication
by $`\psi`.

*On a compact manifold.* For finitely many charts $`e_i` with cutoffs $`\varphi_i` whose readings on
$`M` add up to $`1`, the sum $`G(r)` of the local parametrices $`g_i`
({forward}`TauCeti.patchedRightNormalizedResolventParametrix`) is a right parametrix of $`1 - r P`
whose remainder gains $`N - d` orders uniformly in the parameters $`r \in R` with $`\|r\| < r_{0i}`
for all $`i`: for every real $`s`,

$`\|G(r) u - r P (G(r) u) - u\|_{H^{s + N - d}(M)} \le C \|u\|_{H^s(M)}`

in the chart Sobolev norms ({name}`TauCeti.chartReading`)
({forward}`TauCeti.exists_isParameterElliptic_patchedRightNormalizedResolventParametrix_sub_smul_sub_le`).
The part of $`g_i - r P g_i` away from the support of $`\psi_i` is what the local identity leaves
out. Take a cutoff $`\chi` with $`\chi = 1` near the support of $`\varphi` and $`\psi = 1` near that
of $`\chi`, and split $`g = \chi g + (1 - \chi) g`. Then $`g - r P g - \varphi u` is

$`r \operatorname{Op}(\psi \tau(r)) \varphi u + (1 - \psi) (1 - \chi) g - r (1 - \psi) P (\chi g) - r (1 - \psi) P ((1 - \chi) g)`.

In the chart, $`(1 - \chi) g` is $`(1 - \chi) \theta \operatorname{Op}(B_n(r)) \varphi`, an operator
between cutoffs with disjoint supports, so it maps every $`H^s` into every $`H^t` uniformly in $`r`:
the weakly parametric symbols have seminorms bounded uniformly in $`r`, and between separated
cutoffs a quantization is that of a composition remainder of arbitrarily low order
({name}`TauCeti.Symbol.exists_norm_quantizeSobolev_sharpRemainder_smulLeft_ofSpatial_le`,
{name}`TauCeti.Symbol.quantizeSchwartzValue_sharpRemainder_smulLeft_ofSpatial`). The operator
$`(1 - \psi) P \chi` has order $`-\infty` by pseudolocality
({name}`TauCeti.mulLeft_comp_comp_mulLeft_mem_smoothingPseudodifferentialOperators`), and $`P`
itself loses only $`d` orders.

*Expansions, uniformly on a sector.* The parametrices above invert $`1 - r P` only for small $`r`,
that is for large spectral parameters $`\lambda = 1 / r`, since the full chart symbol need not be
parameter-elliptic at low frequencies, and their remainders carry a factor $`r`. Balakrishnan's
formula for the negative powers integrates over the whole negative real axis of spectral parameters.
As in Seeley's construction, one therefore inverts only a parameter-elliptic leading part $`p` of
the chart symbol and treats the lower-order terms through the formal parametrix of the expansion
$`1 - r (p + b_0 + b_1 + \cdots)`
({name}`TauCeti.WeakParameterSymbol.expansionRightNormalizedResolventParametrix`). If over the
support of $`\psi_i` the chart symbol is $`p_i + b_{i0} + \cdots + b_i,K-2 + q_i`, with $`p_i`
parameter-elliptic on $`R_i` and $`q_i` of order $`d - \min(N, K)`, then the patched parametrix
$`G(r)` of these expansions ({forward}`TauCeti.patchedExpansionRightNormalizedResolventParametrix`)
satisfies

$`\|G(r) u - r P (G(r) u) - u\|_{H^{s + \min(N, K)}(M)} \le C \|u\|_{H^s(M)}`

for all $`r` in every $`R_i`, with no bound on $`r`
({forward (full := TauCeti.exists_norm_chartReading_patchedExpansionRightNormalizedResolventParametrix_sub_smul_sub_le)}`exists_norm_chartReading_patchedExpansionRightNormalizedResolventParametrix_sub_smul_sub_le`
in the namespace TauCeti), and $`r G(r)` maps $`H^s(M)` to $`H^{s + d}(M)` uniformly in $`r`
({forward}`TauCeti.exists_norm_chartReading_smul_patchedExpansionRightNormalizedResolventParametrix_le`).
The factor $`r` disappears because the truncated parametrices decay in the parameter: $`r B_n(r)` is
a weakly parametric symbol of frequency order $`-d`, which absorbs the factor $`r` in front of $`P`
in the terms away from the support of $`\psi_i`.

When the principal symbol of $`P` is positive, such expansions exist in every chart, to any order,
on the whole sector: near the support of $`\psi` the chart symbol is
$`p + b_0 + \cdots + b_{k-2} + q` for every $`k \ge 1`, with $`p` homogeneous of degree $`d` above
the radius $`2`, parameter-elliptic on every sector $`\operatorname{Re} r \le c \|r\|`, $`c < 1`,
and equal there to the principal symbol of $`a` at large frequencies, the $`b_l` the lower
homogeneous terms of $`a` cut off at low frequencies, and $`q` of order $`d - k`
({forward (full := TauCeti.exists_isHomogeneousAbove_isParameterElliptic_eq_add_sum_add_of_complexChartCompression)}`exists_isHomogeneousAbove_isParameterElliptic_eq_add_sum_add_of_complexChartCompression`
in the namespace TauCeti). So for every $`K` the patched parametrix of the expansions truncated to
$`K` terms gains $`K` orders uniformly on any open subset of such a sector, such as the open left
half-plane
({forward}`TauCeti.exists_patchedExpansionRightNormalizedResolventParametrix_sub_smul_sub_le_of_pos`).

## Main results

* {forward}`TauCeti.exists_isHomogeneousAbove_isParameterElliptic_eq_add_sum_add_of_complexChartCompression`:
  in a chart, the symbol of an operator with positive principal symbol is a positive model,
  parameter-elliptic on every sector, plus its lower homogeneous terms, up to any order.
* {forward}`TauCeti.exists_isParameterElliptic_rightNormalizedResolventParametrix_sub_smul_eq_add`:
  the weakly parametric right parametrix of $`1 - r P` in one chart, for large spectral parameters
  in a sector.
* {forward}`TauCeti.patchedRightNormalizedResolventParametrix`: the sum of these local parametrices
  over finitely many charts.
* {forward}`TauCeti.exists_norm_chartReading_patchedRightNormalizedResolventParametrix_le`: the
  patched parametrix is bounded on every $`H^s(M)`, uniformly in $`r`.
* {forward}`TauCeti.exists_isParameterElliptic_patchedRightNormalizedResolventParametrix_sub_smul_sub_le`:
  over a finite atlas, the patched parametrix is a right parametrix of $`1 - r P` on a compact
  manifold, with remainder gaining $`N - d` orders uniformly in $`r`.
* {forward (full := TauCeti.exists_isHomogeneousAbove_isParameterElliptic_eq_add_sum_add_of_complexChartCompression)}`exists_isHomogeneousAbove_isParameterElliptic_eq_add_sum_add_of_complexChartCompression`
  in the namespace TauCeti: in one chart, the symbol of an operator with positive principal symbol
  is a positive model, parameter-elliptic on every sector, plus its lower homogeneous terms up to
  any order.
* {forward}`TauCeti.exists_expansionRightNormalizedResolventParametrix_sub_smul_eq_add`: the right
  parametrix of an expansion of $`1 - r P` in one chart, with a remainder free of the factor $`r`.
* {forward}`TauCeti.patchedExpansionRightNormalizedResolventParametrix`: the sum of these local
  parametrices over finitely many charts.
* {forward (full := TauCeti.exists_norm_chartReading_patchedExpansionRightNormalizedResolventParametrix_sub_smul_sub_le)}`exists_norm_chartReading_patchedExpansionRightNormalizedResolventParametrix_sub_smul_sub_le`
  in the namespace TauCeti: it is a right parametrix of $`1 - r P` whose remainder gains
  $`\min(N, K)` orders uniformly on the whole parameter sets.
* {forward}`TauCeti.exists_patchedExpansionRightNormalizedResolventParametrix_sub_smul_sub_le_of_pos`:
  for a positive principal symbol, right parametrices of $`1 - r P` gaining any number of orders
  uniformly on a sector.

## References

* R. T. Seeley, _Complex powers of an elliptic operator_, Proc. Sympos. Pure Math. 10 (1967),
  288–307.
* G. Grubb and R. T. Seeley, *Weakly parametric pseudodifferential operators and Atiyah–Patodi–
  Singer boundary problems*, Invent. Math. 121 (1995), 481–529, §1.
* M. A. Shubin, _Pseudodifferential Operators and Spectral Theory_, second edition, Springer
  (2001), Chapter II, §11.
-/

public section

noncomputable section

open Set Filter TopologicalSpace
open scoped ContDiff Manifold Topology Distributions SchwartzMap ComplexOrder

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] {d : ℝ}
  {P : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
    C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
  {e : OpenPartialHomeomorph M (CoordinateSpace n)}

/-- The symbol of a chart compression of an operator with positive principal symbol has a positive
principal symbol where both cutoffs are $`1`. -/
private theorem coefficient_principal_pos_of_classicalPrincipalSymbol_pos
    (hP : P ∈ classicalPseudodifferentialOperators d)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {θ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} {a : ClassicalSymbol n ℂ ℂ d}
    (ha : ∀ (u : 𝓢(CoordinateSpace n, ℂ)) (y : CoordinateSpace n),
      quantizeSchwartzValue a.toSymbol.coefficient u y =
        e.complexChartCompression he θ θ P (ContMDiffMap.ofContDiff u (u.smooth ⊤)) y)
    {y : CoordinateSpace n} (hy : y ∈ e.target) (hθ : θ y = 1)
    (hpos : ∀ ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) (e.symm y) →L[ℝ] ℝ,
      ξ ≠ 0 → 0 < classicalPrincipalSymbol d P (e.symm y) ξ)
    {η : CoordinateSpace n} (hη : η ≠ 0) :
    0 < a.principal.coefficient (y, η) 1 := by
  have hx : e.symm y ∈ e.source := e.map_target hy
  have h := coefficient_principal_eq_classicalPrincipalSymbol hP he θ θ ha hx η
  rw [e.right_inv hy, hθ] at h
  rw [h]
  simpa using hpos _ fun h0 ↦ hη <|
    (innerSL_comp_mvfderiv_eq_zero_iff (IsManifold.maximalAtlas_subset_of_le (by simp) he) hx).1 h0

/-- The symbol of the chart compression of an operator whose principal symbol is positive over the
support of {lean}`ψ₁`, with $`\psi_1 = 1` near the support of {lean}`ψ` and $`\theta = 1` on the
support of {lean}`ψ₁`, has a positive principal symbol over an open set containing the support of
{lean}`ψ`. -/
private theorem exists_isOpen_tsupport_subset_and_coefficient_principal_pos
    (hP : P ∈ classicalPseudodifferentialOperators d)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {ψ ψ₁ θ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} (hψψ₁ : ∀ᶠ y in 𝓝ˢ (tsupport ψ), ψ₁ y = 1)
    (hψ₁θ : ∀ y ∈ tsupport ψ₁, θ y = 1)
    (hpos : ∀ y ∈ tsupport ψ₁, ∀ ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) (e.symm y) →L[ℝ] ℝ,
      ξ ≠ 0 → 0 < classicalPrincipalSymbol d P (e.symm y) ξ)
    {a : ClassicalSymbol n ℂ ℂ d}
    (ha : ∀ (u : 𝓢(CoordinateSpace n, ℂ)) (y : CoordinateSpace n),
      quantizeSchwartzValue a.toSymbol.coefficient u y =
        e.complexChartCompression he θ θ P (ContMDiffMap.ofContDiff u (u.smooth ⊤)) y) :
    ∃ U : Set (CoordinateSpace n), IsOpen U ∧ tsupport ψ ⊆ U ∧
      ∀ y ∈ U, ∀ η, η ≠ 0 → 0 < a.principal.coefficient (y, η) 1 := by
  -- The open set where `ψ₁ = 1` contains the support of `ψ`.
  have hUψ₁ : ∀ y ∈ interior {y | ψ₁ y = 1}, y ∈ tsupport ψ₁ := fun y hy ↦
    subset_tsupport _ (by rw [Function.mem_support, interior_subset hy]; exact one_ne_zero)
  exact ⟨_, isOpen_interior,
    fun y hy ↦ mem_interior_iff_mem_nhds.2 (hψψ₁.filter_mono (nhds_le_nhdsSet hy)),
    fun y hy η hη ↦ coefficient_principal_pos_of_classicalPrincipalSymbol_pos hP he ha
      (ψ₁.tsupport_subset (hUψ₁ y hy)) (hψ₁θ y (hUψ₁ y hy)) (hpos y (hUψ₁ y hy)) hη⟩

/-- *A parameter-elliptic symbol agreeing with the chart symbol.* If the principal symbol of
{lean}`P` is positive over the support of {lean}`ψ₁`, with $`\psi_1 = 1` near the support of
{lean}`ψ` and $`\theta = 1` on the support of {lean}`ψ₁`, then the symbol {lean}`a` of the chart
compression of {lean}`P` by {lean}`θ` agrees near the support of {lean}`ψ` with a symbol which is
parameter-elliptic for large spectral parameters in a sector. -/
private theorem exists_isParameterElliptic_eq_chartSymbol
    (hP : P ∈ classicalPseudodifferentialOperators d)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {ψ ψ₁ θ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} (hψψ₁ : ∀ᶠ y in 𝓝ˢ (tsupport ψ), ψ₁ y = 1)
    (hψ₁θ : ∀ y ∈ tsupport ψ₁, θ y = 1)
    (hpos : ∀ y ∈ tsupport ψ₁, ∀ ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) (e.symm y) →L[ℝ] ℝ,
      ξ ≠ 0 → 0 < classicalPrincipalSymbol d P (e.symm y) ξ)
    {a : ClassicalSymbol n ℂ ℂ d}
    (ha : ∀ (u : 𝓢(CoordinateSpace n, ℂ)) (y : CoordinateSpace n),
      quantizeSchwartzValue a.toSymbol.coefficient u y =
        e.complexChartCompression he θ θ P (ContMDiffMap.ofContDiff u (u.smooth ⊤)) y)
    {c : ℝ} (hc : c < 1) {R : Set ℂ} (hR : ∀ r ∈ R, r.re ≤ c * ‖r‖) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∃ p : Symbol n ℂ ℂ d, p.IsParameterElliptic (R ∩ Metric.ball 0 r₀) ∧
      ∀ᶠ y in 𝓝ˢ (tsupport ψ), ∀ ξ, p.coefficient (y, ξ) = a.toSymbol.coefficient (y, ξ) := by
  obtain ⟨U, hU, hKU, hUa⟩ :=
    exists_isOpen_tsupport_subset_and_coefficient_principal_pos hP he hψψ₁ hψ₁θ hpos ha
  exact a.exists_isParameterElliptic_inter_ball_eq_of_pos ψ.hasCompactSupport.isCompact hU hKU hUa
    hc hR

/-- *The chart symbol of a positive operator as an expansion around a positive model.* Let {lean}`P`
be a classical pseudodifferential operator of order {lean}`d` whose principal symbol is positive at
the nonzero covectors over the support of {lean}`ψ₁`, with $`\psi_1 = 1` near the support of
{lean}`ψ` and $`\theta = 1` on the support of {lean}`ψ₁`, and let {lean}`a` be the symbol of the
chart compression of {lean}`P` by {lean}`θ`. Then there are a symbol $`p` of order {lean}`d`,
homogeneous of degree {lean}`d` above the radius $`2`, parameter-elliptic on every set of reciprocal
parameters in a sector $`\operatorname{Re} r \le c \|r\|` with $`c < 1`, and equal near the support
of {lean}`ψ` to the principal symbol of {lean}`a` at the frequencies of norm at least $`2`, and
symbols $`b_l` of orders $`d - (l + 1)`, homogeneous of these degrees above the radius $`2`, where
they are the homogeneous terms $`a_{d - (l + 1)}` of {lean}`a`, such that for every $`k \ge 1`

$`a = p + b_0 + \cdots + b_{k-2} + q`

near the support of {lean}`ψ`, for a symbol $`q` of order $`d - k` with compact spatial support.

These are the expansions whose parametrices invert $`1 - r P` uniformly on the whole sector
({forward}`TauCeti.exists_expansionRightNormalizedResolventParametrix_sub_smul_eq_add`), and whose
Balakrishnan integrals are classical
({name (scope := "TauCeti.Analysis.Pseudodifferential.Manifold.ResolventParametrix.WeakParameter.ClassicalPower")}`TauCeti.exists_classicalSymbol_forall_integral_comp_chartSobolevQuantization_comp_eq_sub`),
with remainders gaining any prescribed number of orders as $`k` grows. Unlike the full chart symbol
{lean}`a`, which need not be parameter-elliptic at low frequencies, only the leading part $`p` is
inverted. -/
theorem exists_isHomogeneousAbove_isParameterElliptic_eq_add_sum_add_of_complexChartCompression
    (hP : P ∈ classicalPseudodifferentialOperators d)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {ψ ψ₁ θ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} (hψψ₁ : ∀ᶠ y in 𝓝ˢ (tsupport ψ), ψ₁ y = 1)
    (hψ₁θ : ∀ y ∈ tsupport ψ₁, θ y = 1)
    (hpos : ∀ y ∈ tsupport ψ₁, ∀ ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) (e.symm y) →L[ℝ] ℝ,
      ξ ≠ 0 → 0 < classicalPrincipalSymbol d P (e.symm y) ξ)
    {a : ClassicalSymbol n ℂ ℂ d}
    (ha : ∀ (u : 𝓢(CoordinateSpace n, ℂ)) (y : CoordinateSpace n),
      quantizeSchwartzValue a.toSymbol.coefficient u y =
        e.complexChartCompression he θ θ P (ContMDiffMap.ofContDiff u (u.smooth ⊤)) y) :
    ∃ p : Symbol n ℂ ℂ d, p.IsHomogeneousAbove d 2 ∧
      (∀ {c : ℝ} {R : Set ℂ}, c < 1 → (∀ r ∈ R, r.re ≤ c * ‖r‖) → p.IsParameterElliptic R) ∧
      (∀ᶠ y in 𝓝ˢ (tsupport ψ), ∀ ξ, 2 ≤ ‖ξ‖ →
        p.coefficient (y, ξ) = a.principal.coefficient (y, ξ)) ∧
      ∃ b : (l : ℕ) → Symbol n ℂ ℂ (d - ((l + 1 : ℕ) : ℝ)),
        (∀ l, (b l).IsHomogeneousAbove (d - ((l + 1 : ℕ) : ℝ)) 2) ∧
        (∀ l y ξ, 2 ≤ ‖ξ‖ → (b l).coefficient (y, ξ) = (a.term (l + 1)).coefficient (y, ξ)) ∧
        ∀ k : ℕ, k ≠ 0 → ∃ q : Symbol n ℂ ℂ (d - k), q.HasCompactSpatialSupport ∧
          ∀ᶠ y in 𝓝ˢ (tsupport ψ), ∀ ξ, a.toSymbol.coefficient (y, ξ) =
            p.coefficient (y, ξ) + ∑ l ∈ Finset.range (k - 1), (b l).coefficient (y, ξ) +
              q.coefficient (y, ξ) := by
  obtain ⟨U, hU, hKU, hUa⟩ :=
    exists_isOpen_tsupport_subset_and_coefficient_principal_pos hP he hψψ₁ hψ₁θ hpos ha
  exact a.exists_isHomogeneousAbove_isParameterElliptic_eq_add_sum_add_of_pos
    ψ.hasCompactSupport.isCompact hU hKU hUa

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] in
/-- *A local parametrix identity, read on {lean}`M`.* Let {lean}`p` agree with the chart symbol
{lean}`a` of {lean}`P` over the support of {lean}`ψ`, where $`\theta = 1`, and let {lean}`B` be a
symbol vanishing at the positions where $`\psi_1 = 0`. If the quantization of the symbol $`1 - r p`
satisfies, at the point {lean}`y`,
$`\psi \cdot \operatorname{Op}(1 - r p) w = \psi \cdot (\varphi \cdot (u \circ e^{-1})) + T` for
$`w = \operatorname{Op}(B) (\varphi \cdot (u \circ e^{-1}))`, then the pullback $`g` of $`w` through
{lean}`θ` satisfies $`\psi(y) (g - r P g)(e^{-1} y) = \varphi(y) u(e^{-1} y) + T`. -/
private theorem smul_sub_smul_complexCutoffPullback_apply_eq
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {φ ψ ψ₁ θ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} (hφψ : ∀ y ∈ tsupport φ, ψ y = 1)
    (hθψ : ∀ y ∈ tsupport ψ, θ y = 1) {a : Symbol n ℂ ℂ d}
    (ha : ∀ (u : 𝓢(CoordinateSpace n, ℂ)) (y : CoordinateSpace n),
      quantizeSchwartzValue a.coefficient u y =
        e.complexChartCompression he θ θ P (ContMDiffMap.ofContDiff u (u.smooth ⊤)) y)
    {p : Symbol n ℂ ℂ d}
    (hpa : ∀ y ∈ tsupport ψ, ∀ ξ, p.coefficient (y, ξ) = a.coefficient (y, ξ))
    {m : ℝ} {B : Symbol n ℂ ℂ m} (hB : ∀ x, ψ₁ x = 0 → ∀ ξ, B.coefficient (x, ξ) = 0)
    (r : ℂ) (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) (y : CoordinateSpace n) {T : ℂ}
    (hT : ψ y = 0 → T = 0)
    (hid : ∀ {μ : ℝ} (b : Symbol n ℂ ℂ μ), b.coefficient = (fun q ↦ 1 - r • p.coefficient q) →
      ∀ w : 𝓢(CoordinateSpace n, ℂ),
        ⇑w = quantizeSchwartzValue B.coefficient (e.cutoffPushforwardSchwartz he φ u) →
        (ψ y : ℂ) • quantizeSchwartzValue b.coefficient w y =
          (ψ y : ℂ) • e.cutoffPushforwardSchwartz he φ u y + T) :
    (ψ y : ℂ) • (e.complexCutoffPullback he θ (ContMDiffMap.ofContDiff
        (quantizeSchwartzValue B.coefficient (e.cutoffPushforwardSchwartz he φ u))
        (Symbol.contDiff_quantizeSchwartzValue _ _)) -
      r • P (e.complexCutoffPullback he θ (ContMDiffMap.ofContDiff
        (quantizeSchwartzValue B.coefficient (e.cutoffPushforwardSchwartz he φ u))
        (Symbol.contDiff_quantizeSchwartzValue _ _)))) (e.symm y) =
      e.cutoffPushforwardSchwartz he φ u y + T := by
  set uφ := e.cutoffPushforwardSchwartz he φ u
  -- `Op(B) uφ` is supported in the support of `ψ₁`, hence a Schwartz function `w`.
  have hwc : HasCompactSupport (quantizeSchwartzValue B.coefficient uφ) :=
    ψ₁.hasCompactSupport.mono fun x hx h ↦ hx <| by
      rw [quantizeSchwartzValue_congr_left (b := (0 : ℂ) • B.coefficient)
        (fun ξ ↦ by simp [hB x h ξ]), quantizeSchwartzValue_smul_left, zero_smul]
  set w : 𝓢(CoordinateSpace n, ℂ) := hwc.toSchwartzMap (Symbol.contDiff_quantizeSchwartzValue B uφ)
  have hw : ⇑w = quantizeSchwartzValue B.coefficient uφ :=
    funext (HasCompactSupport.toSchwartzMap_toFun _ _)
  obtain ⟨b, hb, hOpb⟩ := p.exists_coefficient_eq_one_sub_smul r
  have hψuφ : (ψ y : ℂ) • uφ y = uφ y := by
    rw [OpenPartialHomeomorph.cutoffPushforwardSchwartz_apply]
    by_cases hφy : φ y = 0
    · simp [hφy]
    · simp [hφψ y (subset_tsupport _ hφy)]
  simp only [ContMDiffMap.coe_sub, Pi.sub_apply, ContMDiffMap.complex_smul_apply, smul_eq_mul]
  by_cases hψy : ψ y = 0
  · -- Outside the support of `ψ` both sides vanish, since `ψ = 1` on the support of `φ`.
    have hφy : φ y = 0 := by
      by_contra h
      exact one_ne_zero ((hφψ y (subset_tsupport _ h)).symm.trans hψy)
    simp [hψy, hT hψy, uφ, hφy]
  have hy : y ∈ tsupport ψ := subset_tsupport _ hψy
  have hyt : y ∈ e.target := ψ.tsupport_subset hy
  -- On the chart, `g = w ∘ e` and `P g = Op(a) w = Op(p) w`, since `p = a` at `y`.
  have hg : ContMDiffMap.ofContDiff (quantizeSchwartzValue B.coefficient uφ)
      (Symbol.contDiff_quantizeSchwartzValue _ _) = ContMDiffMap.ofContDiff w (w.smooth ⊤) := by
    ext x
    simp [hw]
  have hgy : e.complexCutoffPullback he θ (ContMDiffMap.ofContDiff w (w.smooth ⊤)) (e.symm y) =
      w y := by
    rw [e.complexCutoffPullback_apply_of_mem he θ _ (e.map_target hyt), e.right_inv hyt, hθψ y hy]
    simp
  have hPg : P (e.complexCutoffPullback he θ (ContMDiffMap.ofContDiff w (w.smooth ⊤)))
      (e.symm y) = quantizeSchwartzValue p.coefficient w y := by
    rw [quantizeSchwartzValue_congr_left (hpa y hy) w, ha w y, e.complexChartCompression_apply he,
      hθψ y hy, one_smul]
  rw [hg, hgy, hPg]
  have := hid b hb w hw
  rw [hOpb, hψuφ] at this
  simpa [smul_eq_mul, mul_sub] using this

/-- *The weakly parametric right parametrix of $`1 - r P` in a chart.* Let {lean}`P` be a classical
pseudodifferential operator of order {lean}`d` on {lean}`M`, {lean}`e` a chart of the maximal atlas
and {lean}`φ`, {lean}`ψ`, {lean}`ψ₁`, {lean}`θ` cutoffs in its target with $`\psi = 1` on the
support of {lean}`φ`, $`\psi_1 = 1` near the support of {lean}`ψ` and $`\theta = 1` on the support
of {lean}`ψ₁`, and suppose that the principal symbol of {lean}`P` is positive at the nonzero
covectors over the support of {lean}`ψ₁`. Let {lean}`R` be an open set of reciprocal parameters in a
sector $`\operatorname{Re} r \le c \|r\|` with $`c < 1`, and $`N \ge 1`.

Then the chart compression of {lean}`P` by {lean}`θ` is the quantization of a classical symbol $`a`,
and there are $`r_0 > 0`, a symbol $`p` of order {lean}`d` equal to $`a` near the support of
{lean}`ψ` and parameter-elliptic on the parameters $`r \in R` with $`\|r\| < r_0`, and symbols
$`\tau(r)` of order $`d - N` with $`\operatorname{Op}(\psi \tau(r)) : H^s \to H^{s + N - d}` bounded
uniformly in $`r`, such that for every smooth $`u` on {lean}`M`, with $`g` the pullback through
{lean}`θ` of $`\psi_1 \cdot \operatorname{Op}(B_n(r)) (\varphi \cdot (u \circ e^{-1}))`, $`B_n(r)`
the truncated right parametrix of $`1 - r p`,

$`\psi(y) (g - r P g)(e^{-1} y) = \varphi(y) u(e^{-1} y) + r \operatorname{Op}(\psi \tau(r)) (\varphi \cdot (u \circ e^{-1})) (y)`

for every $`y`. -/
theorem exists_isParameterElliptic_rightNormalizedResolventParametrix_sub_smul_eq_add
    (hP : P ∈ classicalPseudodifferentialOperators d)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {φ ψ ψ₁ θ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} (hφψ : ∀ y ∈ tsupport φ, ψ y = 1)
    (hψψ₁ : ∀ᶠ y in 𝓝ˢ (tsupport ψ), ψ₁ y = 1) (hψ₁θ : ∀ y ∈ tsupport ψ₁, θ y = 1)
    (hpos : ∀ y ∈ tsupport ψ₁, ∀ ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) (e.symm y) →L[ℝ] ℝ,
      ξ ≠ 0 → 0 < classicalPrincipalSymbol d P (e.symm y) ξ)
    {c : ℝ} (hc : c < 1) {R : Opens ℂ} (hR : ∀ r ∈ R, r.re ≤ c * ‖r‖) {N : ℕ} (hN : N ≠ 0) :
    ∃ a : ClassicalSymbol n ℂ ℂ d,
      (∀ (u : 𝓢(CoordinateSpace n, ℂ)) (y : CoordinateSpace n),
        quantizeSchwartzValue a.toSymbol.coefficient u y =
          e.complexChartCompression he θ θ P (ContMDiffMap.ofContDiff u (u.smooth ⊤)) y) ∧
      ∃ (r₀ : ℝ) (_ : 0 < r₀) (p : Symbol n ℂ ℂ d)
        (hp : p.IsParameterElliptic (R ⊓ ⟨Metric.ball 0 r₀, Metric.isOpen_ball⟩ : Opens ℂ))
        (τ : (R ⊓ ⟨Metric.ball 0 r₀, Metric.isOpen_ball⟩ : Opens ℂ) → Symbol n ℂ ℂ (d - N)),
        (∀ᶠ y in 𝓝ˢ (tsupport ψ), ∀ ξ, p.coefficient (y, ξ) = a.toSymbol.coefficient (y, ξ)) ∧
        (∀ s : ℝ, ∃ C, ∀ r, ∀ hτ : ((Symbol.ofSpatial
          (fun x ↦ ψ x • ContinuousLinearMap.id ℂ ℂ) (ψ.contDiff.smul contDiff_const)).comp
            (τ r)).HasCompactSpatialSupport, ‖Symbol.quantizeSobolev _ hτ s‖ ≤ C) ∧
        ∀ (r : (R ⊓ ⟨Metric.ball 0 r₀, Metric.isOpen_ball⟩ : Opens ℂ))
          (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) (y : CoordinateSpace n),
          (ψ y : ℂ) • (e.complexCutoffPullback he θ (ContMDiffMap.ofContDiff
              (quantizeSchwartzValue (((WeakParameterSymbol.ofSymbol (Symbol.ofSpatial
                (fun x ↦ ψ₁ x • ContinuousLinearMap.id ℂ ℂ) (ψ₁.contDiff.smul contDiff_const))).comp
                  (WeakParameterSymbol.rightNormalizedResolventParametrix p hp N)).toSymbol
                    r.property).coefficient (e.cutoffPushforwardSchwartz he φ u))
              (Symbol.contDiff_quantizeSchwartzValue _ _)) -
            (r : ℂ) • P (e.complexCutoffPullback he θ (ContMDiffMap.ofContDiff
              (quantizeSchwartzValue (((WeakParameterSymbol.ofSymbol (Symbol.ofSpatial
                (fun x ↦ ψ₁ x • ContinuousLinearMap.id ℂ ℂ) (ψ₁.contDiff.smul contDiff_const))).comp
                  (WeakParameterSymbol.rightNormalizedResolventParametrix p hp N)).toSymbol
                    r.property).coefficient (e.cutoffPushforwardSchwartz he φ u))
              (Symbol.contDiff_quantizeSchwartzValue _ _)))) (e.symm y) =
            e.cutoffPushforwardSchwartz he φ u y + (r : ℂ) • quantizeSchwartzValue
              ((Symbol.ofSpatial (fun x ↦ ψ x • ContinuousLinearMap.id ℂ ℂ)
                (ψ.contDiff.smul contDiff_const)).comp (τ r)).coefficient
              (e.cutoffPushforwardSchwartz he φ u) y := by
  obtain ⟨a, ha⟩ := (mem_classicalPseudodifferentialOperators_iff.1 hP).2 e he θ θ
  have hθψ : ∀ y ∈ tsupport ψ, θ y = 1 := fun y hy ↦ hψ₁θ y <| subset_tsupport _ <| by
    rw [Function.mem_support, hψψ₁.self_of_nhdsSet y hy]
    exact one_ne_zero
  obtain ⟨r₀, hr₀, p, hp, hpa⟩ :=
    exists_isParameterElliptic_eq_chartSymbol hP he hψψ₁ hψ₁θ hpos ha hc hR
  set R' : Opens ℂ := R ⊓ ⟨Metric.ball 0 r₀, Metric.isOpen_ball⟩ with hR'
  have hp' : p.IsParameterElliptic R' := by
    rwa [hR', Opens.coe_inf, Opens.coe_mk]
  -- The local parametrix identity of the weakly parametric calculus, read on `M`.
  obtain ⟨τ, hτs, hτ⟩ :=
    WeakParameterSymbol.exists_norm_quantizeSobolev_le_and_rightNormalizedResolventParametrix_eq_add
      hp' hN ψ.contDiff ψ.hasCompactSupport ψ₁.contDiff ψ₁.hasCompactSupport hψψ₁
  refine ⟨a, ha, r₀, hr₀, p, hp', τ, hpa, hτs, fun r u y ↦
    smul_sub_smul_complexCutoffPullback_apply_eq (ψ₁ := ψ₁) he hφψ hθψ ha
      (fun y hy ↦ hpa.self_of_nhdsSet y hy) (fun x hx ξ ↦ by
        simp [WeakParameterSymbol.toSymbol_comp, WeakParameterSymbol.toSymbol_ofSymbol, hx]) r u y
      (T := (r : ℂ) • _) (fun h ↦ by simp [h, Symbol.quantizeSchwartzValue_ofSpatial_comp])
      fun b hb w hw ↦ hτ r hb _ w hw y⟩

/-! ### The parametrix on a compact manifold -/

section Patching

variable {κ : Type*} [Fintype κ] {c : κ → OpenPartialHomeomorph M (CoordinateSpace n)}
  {hc : ∀ j, c j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {Φ : ∀ j, 𝓓(⟨(c j).target, (c j).open_target⟩, ℝ)}

omit [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] in
/-- Uniform bounds in the chart Sobolev norms compose with a bounded operator. -/
private theorem exists_norm_chartReading_comp_le {X : Type*}
    {Q : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    {f : X → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯} {s t t' : ℝ}
    (hQ : ∃ C, ∀ v, ‖chartReading hc Φ t (Q v)‖ ≤ C * ‖chartReading hc Φ t' v‖)
    (hf : ∃ C, ∀ x u, ‖chartReading hc Φ t' (f x u)‖ ≤ C * ‖chartReading hc Φ s u‖) :
    ∃ C, ∀ x u, ‖chartReading hc Φ t (Q (f x u))‖ ≤ C * ‖chartReading hc Φ s u‖ := by
  obtain ⟨C, hC⟩ := hQ
  obtain ⟨C', hC'⟩ := hf
  refine ⟨|C| * C', fun x u ↦ (hC _).trans ?_⟩
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)).trans
    (mul_le_mul_of_nonneg_left (hC' x u) (abs_nonneg _))

/-- Uniform bounds survive the combination $`r f_1 + f_2 - r f_3 - r f_4` for bounded scalars
{lean}`r`. -/
private theorem exists_norm_smul_add_sub_smul_sub_smul_le {X Y F : Type*}
    [SeminormedAddCommGroup F] [NormedSpace ℂ F] {ρ : ℝ} {r : X → ℂ} (hr : ∀ x, ‖r x‖ ≤ ρ)
    {ν : Y → ℝ} (hν : ∀ y, 0 ≤ ν y) {f₁ f₂ f₃ f₄ : X → Y → F}
    (h₁ : ∃ C, ∀ x y, ‖f₁ x y‖ ≤ C * ν y) (h₂ : ∃ C, ∀ x y, ‖f₂ x y‖ ≤ C * ν y)
    (h₃ : ∃ C, ∀ x y, ‖f₃ x y‖ ≤ C * ν y) (h₄ : ∃ C, ∀ x y, ‖f₄ x y‖ ≤ C * ν y) :
    ∃ C, ∀ x y, ‖r x • f₁ x y + f₂ x y - r x • f₃ x y - r x • f₄ x y‖ ≤ C * ν y := by
  obtain ⟨C₁, h₁⟩ := h₁
  obtain ⟨C₂, h₂⟩ := h₂
  obtain ⟨C₃, h₃⟩ := h₃
  obtain ⟨C₄, h₄⟩ := h₄
  refine ⟨|ρ| * |C₁| + |C₂| + |ρ| * |C₃| + |ρ| * |C₄|, fun x y ↦ ?_⟩
  have habs (C : ℝ) {f : F} (hf : ‖f‖ ≤ C * ν y) : ‖f‖ ≤ |C| * ν y :=
    hf.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (hν y))
  have hsmul (C : ℝ) {f : F} (hf : ‖f‖ ≤ C * ν y) : ‖r x • f‖ ≤ |ρ| * |C| * ν y := by
    rw [norm_smul, mul_assoc]
    exact mul_le_mul ((hr x).trans (le_abs_self ρ)) (habs C hf) (norm_nonneg _) (abs_nonneg _)
  have := add_le_add (add_le_add (add_le_add (hsmul _ (h₁ x y)) (habs _ (h₂ x y)))
    (hsmul _ (h₃ x y))) (hsmul _ (h₄ x y))
  calc _ ≤ ‖r x • f₁ x y‖ + ‖f₂ x y‖ + ‖r x • f₃ x y‖ + ‖r x • f₄ x y‖ :=
        (norm_sub_le _ _).trans (add_le_add_left ((norm_sub_le _ _).trans
          (add_le_add_left (norm_add_le _ _) _)) _)
    _ ≤ _ := by linarith

omit [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] in
/-- *The error of a local parametrix, decomposed.* If on {lean}`M` the function {lean}`G` satisfies
$`\psi (G - r P G) = \varphi u + c T`, and $`\psi = 1` on the support of $`\chi`
($`\chi \psi = \chi`), then
$`G - r P G - \varphi u = c T + (1 - \psi) (1 - \chi) G - r (1 - \psi) P (\chi G) - r (1 - \psi) P ((1 - \chi) G)`.
-/
private theorem sub_smul_sub_eq
    {G T ψ' χ' φ' u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯} {r c : ℂ}
    (ha : ∀ x, ψ' x * (G - r • P G) x = φ' x * u x + c * T x) (hc : χ' * ψ' = χ') :
    G - r • P G - φ' * u = c • T + (1 - ψ') * ((1 - χ') * G) - r • ((1 - ψ') * P (χ' * G)) -
      r • ((1 - ψ') * P ((1 - χ') * G)) := by
  have hd : P G = P (χ' * G) + P ((1 - χ') * G) := by
    rw [← map_add]
    congr 1
    ring
  ext x
  have hax := ha x
  have hdx := congrArg (fun f ↦ f x) hd
  have hcx := congrArg (fun f ↦ f x) hc
  simp only [ContMDiffMap.coe_sub, ContMDiffMap.coe_add, ContMDiffMap.coe_mul,
    ContMDiffMap.complex_smul_apply, ContMDiffMap.coe_one, Pi.sub_apply, Pi.add_apply,
    Pi.mul_apply, Pi.one_apply] at hax hdx hcx ⊢
  linear_combination hax - r * (1 - ψ' x) * hdx - G x * hcx

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] in
/-- *The local parametrix identity, read on all of {lean}`M`.* If in the chart
$`\psi (G - r P G) \circ e^{-1} = \varphi (u \circ e^{-1}) + c \operatorname{Op}(\psi T) (\varphi (u \circ e^{-1}))`,
and $`\theta = 1` on the support of {lean}`ψ`, then on {lean}`M`, with functions on the chart pulled
back through {lean}`θ`,
$`\psi (G - r P G) = \varphi u + c \operatorname{Op}(\psi T) (\varphi (u \circ e^{-1}))`. -/
private theorem complexCutoffPullback_one_mul_sub_smul_apply
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {φ ψ θ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} (hθψ : ∀ y ∈ tsupport ψ, θ y = 1)
    {G u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯} {r c : ℂ} {m' : ℝ}
    {T : Symbol n ℂ ℂ m'}
    (hid : ∀ y, (ψ y : ℂ) • (G - r • P G) (e.symm y) = e.cutoffPushforwardSchwartz he φ u y +
      c • quantizeSchwartzValue ((Symbol.ofSpatial (fun x ↦ ψ x • ContinuousLinearMap.id ℂ ℂ)
        (ψ.contDiff.smul contDiff_const)).comp T).coefficient
        (e.cutoffPushforwardSchwartz he φ u) y)
    (x : M) :
    e.complexCutoffPullback he ψ 1 x * (G - r • P G) x = e.complexCutoffPullback he φ 1 x * u x +
      c * e.complexCutoffPullback he θ (ContMDiffMap.ofContDiff (quantizeSchwartzValue
        ((Symbol.ofSpatial (fun x ↦ ψ x • ContinuousLinearMap.id ℂ ℂ)
          (ψ.contDiff.smul contDiff_const)).comp T).coefficient
        (e.cutoffPushforwardSchwartz he φ u)) (Symbol.contDiff_quantizeSchwartzValue _ _)) x := by
  by_cases hx : x ∈ e.source
  · have h := hid (e x)
    rw [e.left_inv hx, e.cutoffPushforwardSchwartz_apply_eq_of_mem he φ u hx] at h
    rw [OpenPartialHomeomorph.complexCutoffPullback_one_apply,
      OpenPartialHomeomorph.cutoffPullback_one_apply_of_mem he _ hx,
      OpenPartialHomeomorph.complexCutoffPullback_one_apply, ← smul_eq_mul,
      OpenPartialHomeomorph.complexCutoffPullback_apply_of_mem he _ _ hx]
    -- Where `ψ ≠ 0`, `θ = 1`; where `ψ = 0`, the quantization of `ψ T` vanishes.
    by_cases hψx : ψ (e x) = 0
    · simp_all [Symbol.quantizeSchwartzValue_ofSpatial_comp]
    · simp only [hθψ _ (subset_tsupport _ hψx), ContMDiffMap.coe_ofContDiff, one_smul]
      exact_mod_cast h
  · simp [OpenPartialHomeomorph.complexCutoffPullback_apply_of_notMem he _ _ hx]

/-- *The part of a local parametrix away from its input is uniformly smoothing.* Let $`g(r) u` be
the pullback through {lean}`θ` of $`\operatorname{Op}(A(r)) (\varphi \cdot (u \circ e^{-1}))` for a
weakly parameter-dependent symbol {lean}`A` vanishing outside the support of {lean}`ψ₁`, where
$`\theta = 1`, and let $`\chi = 1` near the support of {lean}`φ`. Then $`(1 - \chi) g(r)` maps every
$`H^s(M)` into every $`H^t(M)`, uniformly in $`r`: in the chart it is
$`(1 - \chi) \theta \operatorname{Op}(A(r)) \chi_2 \varphi` for a cutoff $`\chi_2 = 1` on the
support of {lean}`φ`, between separated cutoffs
({name}`TauCeti.Symbol.exists_norm_quantizeSobolev_sharpRemainder_smulLeft_ofSpatial_le`). -/
private theorem exists_norm_chartReading_one_sub_mul_le
    (hΦ : ∀ x, ∑ j, (c j).cutoffPullback (hc j) (Φ j) 1 x = 1)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {φ χ ψ₁ θ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} (hχφ : ∀ᶠ y in 𝓝ˢ (tsupport φ), χ y = 1)
    (hψ₁θ : ∀ y ∈ tsupport ψ₁, θ y = 1) {R : Opens ℂ} {m : ℝ}
    (A : WeakParameterSymbol n R ℂ ℂ d m)
    (hA : ∀ (r : R) (x : CoordinateSpace n), x ∉ tsupport ψ₁ → ∀ ξ,
      (A.toSymbol r.property).coefficient (x, ξ) = 0) (s t : ℝ) :
    ∃ C, ∀ (r : R) (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯),
      ‖chartReading hc Φ t ((1 - e.complexCutoffPullback he χ 1) *
        e.complexCutoffPullback he θ (ContMDiffMap.ofContDiff
          (quantizeSchwartzValue (A.toSymbol r.property).coefficient
            (e.cutoffPushforwardSchwartz he φ u)) (Symbol.contDiff_quantizeSchwartzValue _ _)))‖ ≤
        C * ‖chartReading hc Φ s u‖ := by
  obtain ⟨κs, χ₂s, hκc, hχ₂c, hκχ₂, hκs, hχ₂φ⟩ :=
    TestFunction.exists_disjoint_tsupport_schwartzMap (θ := θ) hχφ
  set K : ℕ := ⌈t - s + m⌉₊
  have hb := Symbol.hasCompactSpatialSupport_ofSpatial_smul_id (V := ℂ) hχ₂c
  -- In the chart, `(1 - χ) θ Op(A(r)) = Op(R_K(κ A(r), χ₂))` on the inputs `φ (u ∘ e⁻¹)`.
  have hS (r : R) (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
      (1 - e.complexCutoffPullback he χ 1) * e.complexCutoffPullback he θ
        (ContMDiffMap.ofContDiff (quantizeSchwartzValue (A.toSymbol r.property).coefficient
          (e.cutoffPushforwardSchwartz he φ u)) (Symbol.contDiff_quantizeSchwartzValue _ _)) =
      e.complexCutoffPullback he θ (ContMDiffMap.ofContDiff (quantizeSchwartzValue
        ((Symbol.smulLeft (κs.smooth ⊤) (A.toSymbol r.property)).sharpRemainder _ hb K).coefficient
        (e.cutoffPushforwardSchwartz he φ u)) (Symbol.contDiff_quantizeSchwartzValue _ _)) := by
    ext x
    by_cases hx : x ∈ e.source
    · simp only [ContMDiffMap.coe_mul, ContMDiffMap.coe_sub, ContMDiffMap.coe_one, Pi.mul_apply,
        Pi.sub_apply, Pi.one_apply, ContMDiffMap.coe_ofContDiff,
        OpenPartialHomeomorph.complexCutoffPullback_apply_of_mem he _ _ hx]
      rw [Symbol.quantizeSchwartzValue_sharpRemainder_smulLeft_ofSpatial _ hχ₂c hκχ₂ K
        (fun y ↦ ?_), hκs]
      · -- Outside the support of `ψ₁` the quantization of `A(r)` vanishes; on it `θ = 1`.
        by_cases hy : e x ∈ tsupport ψ₁
        · simp only [hψ₁θ _ hy, one_smul, Complex.real_smul, mul_one]
          push_cast
          ring
        · rw [quantizeSchwartzValue_congr_left
            (b := (0 : ℂ) • (A.toSymbol r.property).coefficient)
            (fun ξ ↦ by rw [Pi.smul_apply, zero_smul, hA r _ hy ξ]),
            quantizeSchwartzValue_smul_left]
          simp
      · rw [OpenPartialHomeomorph.cutoffPushforwardSchwartz_apply]
        by_cases hφy : φ y = 0
        · simp [hφy]
        · rw [hχ₂φ y (subset_tsupport _ hφy), one_smul]
    · simp [OpenPartialHomeomorph.complexCutoffPullback_apply_of_notMem he _ _ hx]
  obtain ⟨B, hB⟩ := Symbol.exists_norm_quantizeSobolev_sharpRemainder_smulLeft_ofSpatial_le
    (a := fun r : R ↦ A.toSymbol r.property) (fun L α β ↦ A.bddAbove_seminorm_toSymbol L α β)
    hκc hχ₂c hκχ₂ K s
  choose hRc hRb using hB
  obtain ⟨D, hD0, hD⟩ := exists_norm_chartReading_complexCutoffPullback_quantizeSchwartzValue_le
    hc hΦ he φ θ (m := m + 0 - K) s
  -- The remainder gains `K - m ≥ t - s` orders; lower the order with the identity.
  obtain ⟨C₀, hC₀⟩ := exists_norm_chartReading_apply_le (c' := c) (hc' := hc) (φ := Φ) (t := t)
    (s := s - (m + 0 - K)) id_mem_classicalPseudodifferentialOperators hΦ
    (by linarith [Nat.le_ceil (t - s + m)])
  simp_rw [hS]
  exact exists_norm_chartReading_comp_le (Q := LinearMap.id) ⟨C₀, by simpa using hC₀⟩
    ⟨D * B, fun r u ↦ (hD _ (hRc r) u).trans (by
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hRb r) (norm_nonneg _)) hD0)⟩

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] in
/-- *The local remainder, read on {lean}`M`.* If the quantizations of the symbols $`\psi \tau(r)` of
order {lean}`m'` are bounded $`H^s \to H^{s - m'}` uniformly in $`r`, so are the operators
$`u \mapsto (\theta \cdot \operatorname{Op}(\psi \tau(r)) (\varphi \cdot (u \circ e^{-1}))) \circ e`
in the chart Sobolev norms of {lean}`M`. -/
private theorem exists_norm_chartReading_complexCutoffPullback_ofSpatial_comp_le
    (hΦ : ∀ x, ∑ j, (c j).cutoffPullback (hc j) (Φ j) 1 x = 1)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (φ θ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) {ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} {X : Type*}
    {m' : ℝ} (τ : X → Symbol n ℂ ℂ m')
    (hτ : ∀ s : ℝ, ∃ C, ∀ r, ∀ hτ : ((Symbol.ofSpatial
      (fun x ↦ ψ x • ContinuousLinearMap.id ℂ ℂ) (ψ.contDiff.smul contDiff_const)).comp
        (τ r)).HasCompactSpatialSupport, ‖Symbol.quantizeSobolev _ hτ s‖ ≤ C) (s : ℝ) :
    ∃ C, ∀ r (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯),
      ‖chartReading hc Φ (s - m') (e.complexCutoffPullback he θ
        (ContMDiffMap.ofContDiff (quantizeSchwartzValue ((Symbol.ofSpatial
          (fun x ↦ ψ x • ContinuousLinearMap.id ℂ ℂ) (ψ.contDiff.smul contDiff_const)).comp
            (τ r)).coefficient (e.cutoffPushforwardSchwartz he φ u))
          (Symbol.contDiff_quantizeSchwartzValue _ _)))‖ ≤ C * ‖chartReading hc Φ s u‖ := by
  obtain ⟨B, hB⟩ := hτ s
  obtain ⟨D, hD0, hD⟩ := exists_norm_chartReading_complexCutoffPullback_quantizeSchwartzValue_le
    hc hΦ he φ θ (m := 0 + m') s
  refine ⟨D * B, fun r u ↦ ?_⟩
  have hψτ : ((Symbol.ofSpatial (fun x ↦ ψ x • ContinuousLinearMap.id ℂ ℂ)
      (ψ.contDiff.smul contDiff_const)).comp (τ r)).HasCompactSpatialSupport :=
    Symbol.hasCompactSpatialSupport_iff.2 ⟨_, ψ.hasCompactSupport.isCompact,
      fun x hx ξ ↦ by simp [image_eq_zero_of_notMem_tsupport hx]⟩
  have h := (hD _ hψτ u).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hB r hψτ) hD0) (norm_nonneg _))
  rwa [← sub_sub, sub_zero] at h

/-- *The error of one local parametrix on {lean}`M`, with a bounded coefficient.* Let $`g(r) u` and
$`h(r) u` be the pullbacks through {lean}`θ` of
$`\operatorname{Op}(A(r)) (\varphi \cdot (u \circ e^{-1}))` and
$`\operatorname{Op}(B(r)) (\varphi \cdot (u \circ e^{-1}))` for weakly parameter-dependent symbols
{lean}`A` and {lean}`B` of frequency orders {lean}`m` and {lean}`m₂` vanishing outside the support
of {lean}`ψ₁`, where $`\theta = 1`, with $`r g(r) = w(r) h(r)` for a bounded coefficient {lean}`w`.
Suppose that near the support of {lean}`φ`, where $`\psi = 1`, $`g(r)` inverts $`1 - r P` up to
$`w(r) \operatorname{Op}(\psi \tau(r))` with $`\tau(r)` of order {lean}`m'`. Then on all of
{lean}`M`, for every $`r \in R`,

$`g(r) u - r P (g(r) u) = (\varphi \circ e) u + E(r) u`

with $`E(r)` gaining $`-m'` orders uniformly in $`r`. Away from the support of {lean}`ψ`, $`g(r)`
only contributes through its part away from the support of {lean}`φ`, which is uniformly smoothing,
and through $`(1 - \psi) P \chi`, which has order $`-\infty` for a cutoff $`\chi` between {lean}`φ`
and {lean}`ψ`; there the factor $`r` is traded for $`w(r)` by passing from {lean}`g` to {lean}`h`.
-/
private theorem exists_norm_chartReading_sub_smul_sub_le_of_smul_eq
    (hP : P ∈ classicalPseudodifferentialOperators d)
    (hΦ : ∀ x, ∑ j, (c j).cutoffPullback (hc j) (Φ j) 1 x = 1)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {φ ψ ψ₁ θ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} (hφψ : ∀ᶠ y in 𝓝ˢ (tsupport φ), ψ y = 1)
    (hθψ : ∀ y ∈ tsupport ψ, θ y = 1) (hψ₁θ : ∀ y ∈ tsupport ψ₁, θ y = 1)
    {R : Opens ℂ} {m m₂ : ℝ} (A : WeakParameterSymbol n R ℂ ℂ d m)
    (B : WeakParameterSymbol n R ℂ ℂ d m₂)
    (hA : ∀ (r : R) (x : CoordinateSpace n), x ∉ tsupport ψ₁ → ∀ ξ,
      (A.toSymbol r.property).coefficient (x, ξ) = 0)
    (hB : ∀ (r : R) (x : CoordinateSpace n), x ∉ tsupport ψ₁ → ∀ ξ,
      (B.toSymbol r.property).coefficient (x, ξ) = 0)
    (g h : R → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯)
    (hg : ∀ r u, g r u = e.complexCutoffPullback he θ (ContMDiffMap.ofContDiff
      (quantizeSchwartzValue (A.toSymbol r.property).coefficient
        (e.cutoffPushforwardSchwartz he φ u)) (Symbol.contDiff_quantizeSchwartzValue _ _)))
    (hh : ∀ r u, h r u = e.complexCutoffPullback he θ (ContMDiffMap.ofContDiff
      (quantizeSchwartzValue (B.toSymbol r.property).coefficient
        (e.cutoffPushforwardSchwartz he φ u)) (Symbol.contDiff_quantizeSchwartzValue _ _)))
    {ρ : ℝ} {w : R → ℂ} (hw : ∀ r, ‖w r‖ ≤ ρ) (hgh : ∀ (r : R) u, (r : ℂ) • g r u = w r • h r u)
    {m' : ℝ} (τ : R → Symbol n ℂ ℂ m')
    (hτ : ∀ s : ℝ, ∃ C, ∀ r, ∀ hτ : ((Symbol.ofSpatial
      (fun x ↦ ψ x • ContinuousLinearMap.id ℂ ℂ) (ψ.contDiff.smul contDiff_const)).comp
        (τ r)).HasCompactSpatialSupport, ‖Symbol.quantizeSobolev _ hτ s‖ ≤ C)
    (hid : ∀ (r : R) (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) (y : CoordinateSpace n),
      (ψ y : ℂ) • (g r u - (r : ℂ) • P (g r u)) (e.symm y) =
        e.cutoffPushforwardSchwartz he φ u y + w r • quantizeSchwartzValue
          ((Symbol.ofSpatial (fun x ↦ ψ x • ContinuousLinearMap.id ℂ ℂ)
            (ψ.contDiff.smul contDiff_const)).comp (τ r)).coefficient
          (e.cutoffPushforwardSchwartz he φ u) y)
    (s : ℝ) :
    ∃ C, ∀ (r : R) (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯),
      ‖chartReading hc Φ (s - m')
          (g r u - (r : ℂ) • P (g r u) - e.complexCutoffPullback he φ 1 * u)‖ ≤
        C * ‖chartReading hc Φ s u‖ := by
  -- A cutoff `χ` with `χ = 1` near the support of `φ` and `ψ = 1` near the support of `χ`.
  obtain ⟨χ, hχφ, hχψ, hψχ⟩ := e.exists_complexCutoffPullback_mul_eq_and_disjoint he hφψ
  set ψ' := e.complexCutoffPullback he ψ 1
  set χ' := e.complexCutoffPullback he χ 1
  -- `(1 - χ) g` and `(1 - χ) h` are uniformly smoothing, and `h` loses `m₂` orders.
  have hS (t : ℝ) : ∃ C, ∀ (r : R) u,
      ‖chartReading hc Φ t ((1 - χ') * g r u)‖ ≤ C * ‖chartReading hc Φ s u‖ := by
    simpa only [← hg] using exists_norm_chartReading_one_sub_mul_le hΦ he hχφ hψ₁θ A hA s t
  have hS' (t : ℝ) : ∃ C, ∀ (r : R) u,
      ‖chartReading hc Φ t ((1 - χ') * h r u)‖ ≤ C * ‖chartReading hc Φ s u‖ := by
    simpa only [← hh] using exists_norm_chartReading_one_sub_mul_le hΦ he hχφ hψ₁θ B hB s t
  have hh' : ∃ C, ∀ (r : R) u,
      ‖chartReading hc Φ (s - m₂) (h r u)‖ ≤ C * ‖chartReading hc Φ s u‖ := by
    simpa only [← hh] using exists_norm_chartReading_complexCutoffPullback_toSymbol_le hΦ he φ θ B s
  -- The error is `w Op(ψ τ) + (1 - ψ) (1 - χ) g - w (1 - ψ) P χ h - w (1 - ψ) P (1 - χ) h`,
  -- with `(1 - ψ) P χ` of order `-∞`.
  obtain ⟨C, hC⟩ := exists_norm_smul_add_sub_smul_sub_smul_le hw
    (fun _ ↦ norm_nonneg (chartReading hc Φ s _))
    (exists_norm_chartReading_complexCutoffPullback_ofSpatial_comp_le hΦ he φ θ τ hτ s)
    (exists_norm_chartReading_comp_le (Q := LinearMap.mulLeft ℂ (1 - ψ'))
      (exists_norm_chartReading_apply_le (c' := c) (hc' := hc) (φ := Φ)
        (mulLeft_mem_classicalPseudodifferentialOperators _) hΦ (sub_zero _).ge) (hS _))
    (exists_norm_chartReading_comp_le
      (Q := LinearMap.mulLeft ℂ (1 - ψ') ∘ₗ P ∘ₗ LinearMap.mulLeft ℂ χ')
      (exists_norm_chartReading_apply_le (c' := c) (hc' := hc) (φ := Φ) (t := s - m')
        (smoothingPseudodifferentialOperators_le_classicalPseudodifferentialOperators
          (s - m₂ - (s - m'))
          (mulLeft_comp_comp_mulLeft_mem_smoothingPseudodifferentialOperators hP hψχ))
        hΦ (by linarith)) hh')
    (exists_norm_chartReading_comp_le (Q := LinearMap.mulLeft ℂ (1 - ψ') ∘ₗ P)
      (exists_norm_chartReading_apply_le (c' := c) (hc' := hc) (φ := Φ) (t := s - m')
        (s := s - m' + d) (mulLeft_comp_mem_classicalPseudodifferentialOperators hP _) hΦ
        (by linarith))
      (hS' _))
  refine ⟨C, fun r u ↦ ?_⟩
  -- The factor `r` in front of `P` becomes `w(r)` when `g` is replaced by `h`.
  have hQ (χ'' : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
      (r : ℂ) • ((1 - ψ') * P (χ'' * g r u)) = w r • ((1 - ψ') * P (χ'' * h r u)) := by
    simpa only [mul_smul_comm, map_smul] using
      congrArg (fun v ↦ (1 - ψ') * P (χ'' * v)) (hgh r u)
  rw [sub_smul_sub_eq (complexCutoffPullback_one_mul_sub_smul_apply he hθψ (hid r u)) hχψ, hQ, hQ]
  simpa only [map_sub, map_add, map_smul, LinearMap.comp_apply, LinearMap.mulLeft_apply]
    using hC r u

/-- *The error of one local parametrix on {lean}`M`.* Let $`g(r) u` be the pullback through
{lean}`θ` of $`\operatorname{Op}(A(r)) (\varphi \cdot (u \circ e^{-1}))` for a weakly
parameter-dependent symbol {lean}`A` of frequency order {lean}`m` vanishing outside the support of
{lean}`ψ₁`, where $`\theta = 1`, and suppose that near the support of {lean}`φ`, where $`\psi = 1`,
it inverts $`1 - r P` up to $`r \operatorname{Op}(\psi \tau(r))` with $`\tau(r)` of order $`d - N`.
Then on all of {lean}`M`, for $`r` in a bounded set,

$`g(r) u - r P (g(r) u) = (\varphi \circ e) u + E(r) u`

with $`E(r)` gaining $`N - d` orders uniformly in $`r`. This is
{name}`exists_norm_chartReading_sub_smul_sub_le_of_smul_eq` with the coefficient $`r` and $`h = g`.
-/
private theorem exists_norm_chartReading_sub_smul_sub_le
    (hP : P ∈ classicalPseudodifferentialOperators d)
    (hΦ : ∀ x, ∑ j, (c j).cutoffPullback (hc j) (Φ j) 1 x = 1)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {φ ψ ψ₁ θ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} (hφψ : ∀ᶠ y in 𝓝ˢ (tsupport φ), ψ y = 1)
    (hθψ : ∀ y ∈ tsupport ψ, θ y = 1) (hψ₁θ : ∀ y ∈ tsupport ψ₁, θ y = 1)
    {R : Opens ℂ} {ρ : ℝ} (hR : ∀ r ∈ R, ‖r‖ ≤ ρ) {m : ℝ} (A : WeakParameterSymbol n R ℂ ℂ d m)
    (hA : ∀ (r : R) (x : CoordinateSpace n), x ∉ tsupport ψ₁ → ∀ ξ,
      (A.toSymbol r.property).coefficient (x, ξ) = 0)
    (g : R → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯)
    (hg : ∀ r u, g r u = e.complexCutoffPullback he θ (ContMDiffMap.ofContDiff
      (quantizeSchwartzValue (A.toSymbol r.property).coefficient
        (e.cutoffPushforwardSchwartz he φ u)) (Symbol.contDiff_quantizeSchwartzValue _ _)))
    {N : ℕ} (τ : R → Symbol n ℂ ℂ (d - N))
    (hτ : ∀ s : ℝ, ∃ C, ∀ r, ∀ hτ : ((Symbol.ofSpatial
      (fun x ↦ ψ x • ContinuousLinearMap.id ℂ ℂ) (ψ.contDiff.smul contDiff_const)).comp
        (τ r)).HasCompactSpatialSupport, ‖Symbol.quantizeSobolev _ hτ s‖ ≤ C)
    (hid : ∀ (r : R) (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) (y : CoordinateSpace n),
      (ψ y : ℂ) • (g r u - (r : ℂ) • P (g r u)) (e.symm y) =
        e.cutoffPushforwardSchwartz he φ u y + (r : ℂ) • quantizeSchwartzValue
          ((Symbol.ofSpatial (fun x ↦ ψ x • ContinuousLinearMap.id ℂ ℂ)
            (ψ.contDiff.smul contDiff_const)).comp (τ r)).coefficient
          (e.cutoffPushforwardSchwartz he φ u) y)
    (s : ℝ) :
    ∃ C, ∀ (r : R) (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯),
      ‖chartReading hc Φ (s + N - d)
          (g r u - (r : ℂ) • P (g r u) - e.complexCutoffPullback he φ 1 * u)‖ ≤
        C * ‖chartReading hc Φ s u‖ := by
  rw [← sub_sub_eq_add_sub]
  exact exists_norm_chartReading_sub_smul_sub_le_of_smul_eq hP hΦ he hφψ hθψ hψ₁θ A A hA hA g g
    hg hg (w := fun r : R ↦ (r : ℂ)) (fun r ↦ hR r r.property) (fun _ _ ↦ rfl) τ hτ hid s

/-- *The error of one local parametrix on {lean}`M`, uniformly on an unbounded parameter set.* Let
$`g(r) u` be the pullback through {lean}`θ` of
$`\operatorname{Op}(A(r)) (\varphi \cdot (u \circ e^{-1}))` for a weakly parameter-dependent symbol
{lean}`A` of frequency order {lean}`m` which vanishes outside the support of {lean}`ψ₁`, where
$`\theta = 1`, and decays in the parameter. Suppose that near the support of {lean}`φ`, where
$`\psi = 1`, it inverts $`1 - r P` up to $`\operatorname{Op}(\psi \tau(r))`, with $`\tau(r)` of
order {lean}`m'` and no factor $`r`. Then on all of {lean}`M`, for every $`r \in R`,

$`g(r) u - r P (g(r) u) = (\varphi \circ e) u + E(r) u`

with $`E(r)` gaining $`-m'` orders uniformly in $`r`. This is
{name}`exists_norm_chartReading_sub_smul_sub_le` without a bound on $`r`: the decay of {lean}`A`
makes $`r g(r)` the pullback of the quantization of a weakly parametric symbol of order $`m - d`,
which absorbs the factor $`r` of the terms away from the support of {lean}`ψ`. -/
private theorem exists_norm_chartReading_sub_smul_sub_le_of_hasParameterDecay
    (hP : P ∈ classicalPseudodifferentialOperators d)
    (hΦ : ∀ x, ∑ j, (c j).cutoffPullback (hc j) (Φ j) 1 x = 1)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {φ ψ ψ₁ θ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} (hφψ : ∀ᶠ y in 𝓝ˢ (tsupport φ), ψ y = 1)
    (hθψ : ∀ y ∈ tsupport ψ, θ y = 1) (hψ₁θ : ∀ y ∈ tsupport ψ₁, θ y = 1)
    {R : Opens ℂ} {m : ℝ} (A : WeakParameterSymbol n R ℂ ℂ d m)
    (hA : ∀ (r : R) (x : CoordinateSpace n), x ∉ tsupport ψ₁ → ∀ ξ,
      (A.toSymbol r.property).coefficient (x, ξ) = 0) (hAd : A.HasParameterDecay)
    (g : R → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯)
    (hg : ∀ r u, g r u = e.complexCutoffPullback he θ (ContMDiffMap.ofContDiff
      (quantizeSchwartzValue (A.toSymbol r.property).coefficient
        (e.cutoffPushforwardSchwartz he φ u)) (Symbol.contDiff_quantizeSchwartzValue _ _)))
    {m' : ℝ} (τ : R → Symbol n ℂ ℂ m')
    (hτ : ∀ s : ℝ, ∃ C, ∀ r, ∀ hτ : ((Symbol.ofSpatial
      (fun x ↦ ψ x • ContinuousLinearMap.id ℂ ℂ) (ψ.contDiff.smul contDiff_const)).comp
        (τ r)).HasCompactSpatialSupport, ‖Symbol.quantizeSobolev _ hτ s‖ ≤ C)
    (hid : ∀ (r : R) (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) (y : CoordinateSpace n),
      (ψ y : ℂ) • (g r u - (r : ℂ) • P (g r u)) (e.symm y) =
        e.cutoffPushforwardSchwartz he φ u y + quantizeSchwartzValue
          ((Symbol.ofSpatial (fun x ↦ ψ x • ContinuousLinearMap.id ℂ ℂ)
            (ψ.contDiff.smul contDiff_const)).comp (τ r)).coefficient
          (e.cutoffPushforwardSchwartz he φ u) y)
    (s : ℝ) :
    ∃ C, ∀ (r : R) (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯),
      ‖chartReading hc Φ (s - m')
          (g r u - (r : ℂ) • P (g r u) - e.complexCutoffPullback he φ 1 * u)‖ ≤
        C * ‖chartReading hc Φ s u‖ := by
  -- `r g(r)` is the pullback of the quantization of a symbol `B(r)` of order `m - d`, which
  -- vanishes outside the support of `ψ₁` as `A` does; the coefficient is then `1`.
  obtain ⟨B, hBA, hB⟩ := exists_smul_complexCutoffPullback_eq_of_hasParameterDecay he φ θ hAd
  exact exists_norm_chartReading_sub_smul_sub_le_of_smul_eq hP hΦ he hφψ hθψ hψ₁θ A B hA
    (fun r x hx ξ ↦ by rw [hBA, Pi.smul_apply, hA r x hx ξ, smul_zero]) g
    (fun r u ↦ (r : ℂ) • g r u) hg (fun r u ↦ by rw [hg, hB]) (w := fun _ ↦ 1)
    (fun _ ↦ norm_one.le) (fun _ _ ↦ (one_smul _ _).symm) τ hτ
    (fun r u y ↦ by rw [one_smul]; exact hid r u y) s

end Patching

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] in
/-- The error $`\sum_i G_i - r P (\sum_i G_i) - u` of a sum of local parametrices is the sum of the
local errors $`G_i - r P G_i - (\varphi_i \circ e_i) u`, when the $`\varphi_i \circ e_i` add up to
$`1`.
-/
private theorem norm_chartReading_sum_sub_smul_sum_sub_le {ι : Type*} [Fintype ι]
    {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {φ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}
    (hφ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (φ i) 1 x = 1)
    (G : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) (r : ℂ)
    (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) (t : ℝ) :
    ‖chartReading he φ t (∑ i, G i - r • P (∑ i, G i) - u)‖ ≤
      ∑ i, ‖chartReading he φ t
        (G i - r • P (G i) - (e i).complexCutoffPullback (he i) (φ i) 1 * u)‖ := by
  have h : ∑ i, G i - r • P (∑ i, G i) - u =
      ∑ i, (G i - r • P (G i) - (e i).complexCutoffPullback (he i) (φ i) 1 * u) := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, sum_complexCutoffPullback_one_eq_one he φ hφ,
      one_mul, Finset.sum_sub_distrib, map_sum, Finset.smul_sum]
  rw [h, map_sum]
  exact norm_sum_le _ _

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] in
/-- *The patched weakly parametric resolvent parametrix.* Let $`\varphi_i`, $`\psi_{1i}` and
$`\theta_i` be cutoffs in finitely many charts $`e_i`, and $`p_i` symbols of order {lean}`d`
parameter-elliptic on open sets $`R_i` of reciprocal parameters. For {lean}`r` in every $`R_i`, the
complex-linear operator $`G(r)` sends a smooth function $`u` on {lean}`M` to the sum over $`i` of
the pullbacks through $`\theta_i` of
$`\psi_{1i} \cdot \operatorname{Op}(B_{n,i}(r)) (\varphi_i \cdot (u \circ e_i^{-1}))`, where
$`B_{n,i}(r)` is the truncated right parametrix of $`1 - r p_i`
({name}`TauCeti.WeakParameterSymbol.rightNormalizedResolventParametrix`). For the cutoffs and
symbols of
{forward}`TauCeti.exists_isParameterElliptic_patchedRightNormalizedResolventParametrix_sub_smul_sub_le`
it is a right parametrix of $`1 - r P`. -/
def patchedRightNormalizedResolventParametrix {ι : Type*} [Fintype ι]
    {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (φ ψ₁ θ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)) {R : ι → Opens ℂ}
    {p : ι → Symbol n ℂ ℂ d} (hp : ∀ i, (p i).IsParameterElliptic (R i)) (N : ℕ) (r : ℂ)
    (hr : ∀ i, r ∈ R i) :
    C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ :=
  patchedSymbolQuantization he φ θ fun i ↦ ((WeakParameterSymbol.ofSymbol (Symbol.ofSpatial
    (fun x ↦ ψ₁ i x • ContinuousLinearMap.id ℂ ℂ) ((ψ₁ i).contDiff.smul contDiff_const))).comp
      (WeakParameterSymbol.rightNormalizedResolventParametrix (p i) (hp i) N)).toSymbol (hr i)

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] in
/-- The patched parametrix is the patched quantization of the symbols $`\psi_{1i} B_{n,i}`. -/
theorem patchedRightNormalizedResolventParametrix_def {ι : Type*} [Fintype ι]
    {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (φ ψ₁ θ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)) {R : ι → Opens ℂ}
    {p : ι → Symbol n ℂ ℂ d} (hp : ∀ i, (p i).IsParameterElliptic (R i)) (N : ℕ) (r : ℂ)
    (hr : ∀ i, r ∈ R i) :
    patchedRightNormalizedResolventParametrix he φ ψ₁ θ hp N r hr =
      patchedSymbolQuantization he φ θ fun i ↦ ((WeakParameterSymbol.ofSymbol
        (Symbol.ofSpatial (fun x ↦ ψ₁ i x • ContinuousLinearMap.id ℂ ℂ)
          ((ψ₁ i).contDiff.smul contDiff_const))).comp
            (WeakParameterSymbol.rightNormalizedResolventParametrix (p i) (hp i) N)).toSymbol
              (hr i) :=
  (rfl)

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] in
/-- The patched parametrix $`G(r) u` is the sum over the charts of the pullbacks through $`\theta_i`
of $`\psi_{1i} \cdot \operatorname{Op}(B_{n,i}(r)) (\varphi_i \cdot (u \circ e_i^{-1}))`. -/
@[simp]
theorem patchedRightNormalizedResolventParametrix_apply {ι : Type*} [Fintype ι]
    {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (φ ψ₁ θ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)) {R : ι → Opens ℂ}
    {p : ι → Symbol n ℂ ℂ d} (hp : ∀ i, (p i).IsParameterElliptic (R i)) (N : ℕ) (r : ℂ)
    (hr : ∀ i, r ∈ R i) (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    patchedRightNormalizedResolventParametrix he φ ψ₁ θ hp N r hr u =
      ∑ i, (e i).complexCutoffPullback (he i) (θ i) (ContMDiffMap.ofContDiff
        (quantizeSchwartzValue (((WeakParameterSymbol.ofSymbol (Symbol.ofSpatial
          (fun x ↦ ψ₁ i x • ContinuousLinearMap.id ℂ ℂ) ((ψ₁ i).contDiff.smul contDiff_const))).comp
            (WeakParameterSymbol.rightNormalizedResolventParametrix (p i) (hp i) N)).toSymbol
              (hr i)).coefficient ((e i).cutoffPushforwardSchwartz (he i) (φ i) u))
        (Symbol.contDiff_quantizeSchwartzValue _ _)) := by
  rw [patchedRightNormalizedResolventParametrix_def, patchedSymbolQuantization_apply]

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] in
/-- *The patched parametrix is bounded uniformly in the parameter.* For every real {lean}`s` the
operators $`G(r)` of {name}`TauCeti.patchedRightNormalizedResolventParametrix` are bounded on
$`H^s(M)`, in the chart Sobolev norms of any finite atlas, uniformly in the parameters $`r` in every
$`R_i`: the truncated parametrices $`B_{n,i}(r)` are weakly parametric of frequency order $`0`. -/
theorem exists_norm_chartReading_patchedRightNormalizedResolventParametrix_le
    {κ : Type*} [Fintype κ] {c : κ → OpenPartialHomeomorph M (CoordinateSpace n)}
    (hc : ∀ j, c j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {Φ : ∀ j, 𝓓(⟨(c j).target, (c j).open_target⟩, ℝ)}
    (hΦ : ∀ x, ∑ j, (c j).cutoffPullback (hc j) (Φ j) 1 x = 1) {ι : Type*} [Fintype ι]
    {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (φ ψ₁ θ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)) {R : ι → Opens ℂ}
    {p : ι → Symbol n ℂ ℂ d} (hp : ∀ i, (p i).IsParameterElliptic (R i)) (N : ℕ) (s : ℝ) :
    ∃ C, ∀ (r : ℂ) (hr : ∀ i, r ∈ R i) (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯),
      ‖chartReading hc Φ s (patchedRightNormalizedResolventParametrix he φ ψ₁ θ hp N r hr u)‖ ≤
        C * ‖chartReading hc Φ s u‖ := by
  obtain ⟨C, hC⟩ := exists_norm_chartReading_patchedSymbolQuantization_toSymbol_le hc hΦ he φ θ
    (fun i ↦ (WeakParameterSymbol.ofSymbol (R := R i) (d := d) (Symbol.ofSpatial
      (fun x ↦ ψ₁ i x • ContinuousLinearMap.id ℂ ℂ) ((ψ₁ i).contDiff.smul contDiff_const))).comp
        (WeakParameterSymbol.rightNormalizedResolventParametrix (p i) (hp i) N)) s
  refine ⟨C, fun r hr u ↦ ?_⟩
  have h := hC r hr u
  rwa [← sub_sub, sub_zero, sub_zero, ← patchedRightNormalizedResolventParametrix_def] at h

/-- *The weakly parametric resolvent parametrix of a positive elliptic operator on a compact
manifold.* Let {lean}`P` be a classical pseudodifferential operator of order {lean}`d` on {lean}`M`
whose principal symbol is positive at every nonzero covector. Let $`\varphi_i` be finitely many
cutoffs in charts $`e_i` whose readings $`\varphi_i \circ e_i` on {lean}`M` add up to $`1`, which
forces {lean}`M` to be compact, and $`\psi_i`, $`\psi_{1i}`, $`\theta_i` cutoffs in the same charts
with $`\psi_i = 1` near the support of $`\varphi_i`, $`\psi_{1i} = 1` near that of $`\psi_i` and
$`\theta_i = 1` on that of $`\psi_{1i}`. Let {lean}`R` be an open set of reciprocal parameters in a
sector $`\operatorname{Re} r \le c \|r\|` with $`c < 1`, and $`N \ge 1`.

Then there are radii $`r_{0i} > 0` and symbols $`p_i` of order {lean}`d`, equal near the support of
$`\psi_i` to the symbol of the chart compression of {lean}`P` by $`\theta_i` and parameter-elliptic
on the parameters $`r \in R` with $`\|r\| < r_{0i}`, such that the sum $`G(r)` of the local
parametrices of
{name}`TauCeti.exists_isParameterElliptic_rightNormalizedResolventParametrix_sub_smul_eq_add`, the
pullbacks through $`\theta_i` of
$`\psi_{1i} \cdot \operatorname{Op}(B_{n,i}(r)) (\varphi_i \cdot (u \circ e_i^{-1}))`
({name}`TauCeti.patchedRightNormalizedResolventParametrix`), is a right parametrix of $`1 - r P`
whose remainder gains $`N - d` orders uniformly in $`r`: for every real $`s` there is $`C` with

$`\|G(r) u - r P (G(r) u) - u\|_{H^{s + N - d}(M)} \le C \|u\|_{H^s(M)}`

for every smooth $`u` and every $`r \in R` with $`\|r\| < r_{0i}` for all $`i`, in the chart Sobolev
norms defined by the $`\varphi_i`. Since $`r = 1 / \lambda`, this is the right parametrix of the
resolvent $`(P - \lambda)^{-1} = -r (1 - r P)^{-1}` for all large spectral parameters $`\lambda` in
a sector. -/
theorem exists_isParameterElliptic_patchedRightNormalizedResolventParametrix_sub_smul_sub_le
    (hP : P ∈ classicalPseudodifferentialOperators d)
    (hpos : ∀ (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ), ξ ≠ 0 →
      0 < classicalPrincipalSymbol d P x ξ)
    {ι : Type*} [Fintype ι] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {φ ψ ψ₁ θ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}
    (hφ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (φ i) 1 x = 1)
    (hφψ : ∀ i, ∀ᶠ y in 𝓝ˢ (tsupport (φ i)), ψ i y = 1)
    (hψψ₁ : ∀ i, ∀ᶠ y in 𝓝ˢ (tsupport (ψ i)), ψ₁ i y = 1)
    (hψ₁θ : ∀ i, ∀ y ∈ tsupport (ψ₁ i), θ i y = 1)
    {c : ℝ} (hc : c < 1) {R : Opens ℂ} (hR : ∀ r ∈ R, r.re ≤ c * ‖r‖) {N : ℕ} (hN : N ≠ 0) :
    ∃ (r₀ : ι → ℝ) (_ : ∀ i, 0 < r₀ i) (p : ι → Symbol n ℂ ℂ d)
      (hp : ∀ i, (p i).IsParameterElliptic
        (R ⊓ ⟨Metric.ball 0 (r₀ i), Metric.isOpen_ball⟩ : Opens ℂ)),
      (∀ i, ∃ a : ClassicalSymbol n ℂ ℂ d,
        (∀ (u : 𝓢(CoordinateSpace n, ℂ)) (y : CoordinateSpace n),
          quantizeSchwartzValue a.toSymbol.coefficient u y = (e i).complexChartCompression (he i)
            (θ i) (θ i) P (ContMDiffMap.ofContDiff u (u.smooth ⊤)) y) ∧
        ∀ᶠ y in 𝓝ˢ (tsupport (ψ i)), ∀ ξ,
          (p i).coefficient (y, ξ) = a.toSymbol.coefficient (y, ξ)) ∧
      ∀ s : ℝ, ∃ C, ∀ (r : ℂ)
        (hr : ∀ i, r ∈ (R ⊓ ⟨Metric.ball 0 (r₀ i), Metric.isOpen_ball⟩ : Opens ℂ))
        (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯),
        ‖chartReading he φ (s + N - d)
          (patchedRightNormalizedResolventParametrix he φ ψ₁ θ hp N r hr u -
            r • P (patchedRightNormalizedResolventParametrix he φ ψ₁ θ hp N r hr u) - u)‖ ≤
          C * ‖chartReading he φ s u‖ := by
  choose a ha r₀ hr₀ p hp τ hpa hτs hid using fun i ↦
    exists_isParameterElliptic_rightNormalizedResolventParametrix_sub_smul_eq_add hP (he i)
      (fun y hy ↦ (hφψ i).self_of_nhdsSet y hy) (hψψ₁ i) (hψ₁θ i)
      (fun y _ ξ hξ ↦ hpos _ ξ hξ) hc hR hN
  refine ⟨r₀, hr₀, p, hp, fun i ↦ ⟨a i, ha i, hpa i⟩, fun s ↦ ?_⟩
  -- `θᵢ = 1` on the support of `ψᵢ`, since `ψ₁ᵢ = 1` there.
  have hθψ (i : ι) : ∀ y ∈ tsupport (ψ i), θ i y = 1 := fun y hy ↦ hψ₁θ i y <|
    subset_tsupport _ <| by
      rw [Function.mem_support, (hψψ₁ i).self_of_nhdsSet y hy]
      exact one_ne_zero
  choose C hC using fun i ↦ exists_norm_chartReading_sub_smul_sub_le hP hφ (he i) (hφψ i)
    (hθψ i) (hψ₁θ i) (R := R ⊓ ⟨Metric.ball 0 (r₀ i), Metric.isOpen_ball⟩)
    (fun r hr ↦ (mem_ball_zero_iff.1 hr.2).le) _
    (fun r x hx ξ ↦
      WeakParameterSymbol.coefficient_toSymbol_ofSymbol_ofSpatial_comp_eq_zero_of_notMem_tsupport
        (ψ₁ i).contDiff _ r.property hx ξ)
    _ (fun _ _ ↦ rfl) (τ i) (hτs i) (hid i) s
  refine ⟨∑ i, C i, fun r hr u ↦ ?_⟩
  -- Sum the errors of the charts; the `φᵢ ∘ eᵢ` add up to `1`.
  rw [patchedRightNormalizedResolventParametrix_apply]
  refine (norm_chartReading_sum_sub_smul_sum_sub_le he hφ _ r u _).trans ?_
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ ↦ hC i ⟨r, hr i⟩ u

/-! ### The parametrix of an expansion, uniformly on a sector -/

section Expansion

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] in
/-- *The right parametrix of an expansion of $`1 - r P` in a chart, uniformly in the parameter.* Let
{lean}`e` be a chart of the maximal atlas in which the compression of {lean}`P` by {lean}`θ` is the
quantization of a symbol {lean}`a` of order {lean}`d`, and {lean}`φ`, {lean}`ψ`, {lean}`ψ₁` cutoffs
in its target with $`\psi = 1` on the support of {lean}`φ`, $`\psi_1 = 1` near the support of
{lean}`ψ` and $`\theta = 1` on the support of {lean}`ψ`. Let $`N, K \ge 1`, and suppose that over
the support of {lean}`ψ`

$`a = p + b_0 + \cdots + b_{K-2} + q`

with {lean}`p` of order {lean}`d` parameter-elliptic on an open set {lean}`R` of reciprocal
parameters, $`b_l` of order $`d - (l + 1)` and {lean}`q` of order {lean}`d - min N K`, as for the
homogeneous terms of a classical symbol.

Then there are symbols $`\tau(r)` of order {forward_lean}`-min N K` with
$`\operatorname{Op}(\psi \tau(r)) : H^s \to H^{s + \min N K}` bounded uniformly in $`r \in R`, such
that for every smooth $`u` on {lean}`M`, with $`g` the pullback through {lean}`θ` of
$`\psi_1 \cdot \operatorname{Op}(B_n(r)) (\varphi \cdot (u \circ e^{-1}))`, where $`B_n(r)` is the
truncated right parametrix of the expansion $`1 - r (p + b_0 + b_1 + \cdots)`
({name}`TauCeti.WeakParameterSymbol.expansionRightNormalizedResolventParametrix`),

$`\psi(y) (g - r P g)(e^{-1} y) = \varphi(y) u(e^{-1} y) + \operatorname{Op}(\psi \tau(r)) (\varphi \cdot (u \circ e^{-1})) (y)`

for every $`y`. Unlike
{name}`TauCeti.exists_isParameterElliptic_rightNormalizedResolventParametrix_sub_smul_eq_add`, the
remainder carries no factor $`r`, so the identity is uniform on all of {lean}`R`, which may contain
arbitrarily large $`r`, that is spectral parameters $`\lambda = 1 / r` near $`0`. Only {lean}`p` has
to be parameter-elliptic on {lean}`R`. -/
theorem exists_expansionRightNormalizedResolventParametrix_sub_smul_eq_add
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {φ ψ ψ₁ θ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} (hφψ : ∀ y ∈ tsupport φ, ψ y = 1)
    (hψψ₁ : ∀ᶠ y in 𝓝ˢ (tsupport ψ), ψ₁ y = 1) (hθψ : ∀ y ∈ tsupport ψ, θ y = 1)
    {a : Symbol n ℂ ℂ d}
    (ha : ∀ (u : 𝓢(CoordinateSpace n, ℂ)) (y : CoordinateSpace n),
      quantizeSchwartzValue a.coefficient u y =
        e.complexChartCompression he θ θ P (ContMDiffMap.ofContDiff u (u.smooth ⊤)) y)
    {R : Opens ℂ} {p : Symbol n ℂ ℂ d} (hp : p.IsParameterElliptic R)
    (b : (l : ℕ) → Symbol n ℂ ℂ (d - ((l + 1 : ℕ) : ℝ))) {N K : ℕ} (hN : N ≠ 0) (hK : K ≠ 0)
    {q : Symbol n ℂ ℂ (d - ((min N K : ℕ) : ℝ))}
    (hpa : ∀ y ∈ tsupport ψ, ∀ ξ, p.coefficient (y, ξ) +
      ∑ l ∈ Finset.range (K - 1), (b l).coefficient (y, ξ) + q.coefficient (y, ξ) =
        a.coefficient (y, ξ)) :
    ∃ τ : R → Symbol n ℂ ℂ (-((min N K : ℕ) : ℝ)),
      (∀ s : ℝ, ∃ C, ∀ r, ∀ hτ : ((Symbol.ofSpatial
        (fun x ↦ ψ x • ContinuousLinearMap.id ℂ ℂ) (ψ.contDiff.smul contDiff_const)).comp
          (τ r)).HasCompactSpatialSupport, ‖Symbol.quantizeSobolev _ hτ s‖ ≤ C) ∧
      ∀ (r : R) (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) (y : CoordinateSpace n),
        (ψ y : ℂ) • (e.complexCutoffPullback he θ (ContMDiffMap.ofContDiff
            (quantizeSchwartzValue (((WeakParameterSymbol.ofSymbol (Symbol.ofSpatial
              (fun x ↦ ψ₁ x • ContinuousLinearMap.id ℂ ℂ) (ψ₁.contDiff.smul contDiff_const))).comp
                (WeakParameterSymbol.expansionRightNormalizedResolventParametrix p hp b N)).toSymbol
                  r.property).coefficient (e.cutoffPushforwardSchwartz he φ u))
            (Symbol.contDiff_quantizeSchwartzValue _ _)) -
          (r : ℂ) • P (e.complexCutoffPullback he θ (ContMDiffMap.ofContDiff
            (quantizeSchwartzValue (((WeakParameterSymbol.ofSymbol (Symbol.ofSpatial
              (fun x ↦ ψ₁ x • ContinuousLinearMap.id ℂ ℂ) (ψ₁.contDiff.smul contDiff_const))).comp
                (WeakParameterSymbol.expansionRightNormalizedResolventParametrix p hp b N)).toSymbol
                  r.property).coefficient (e.cutoffPushforwardSchwartz he φ u))
            (Symbol.contDiff_quantizeSchwartzValue _ _)))) (e.symm y) =
          e.cutoffPushforwardSchwartz he φ u y + quantizeSchwartzValue
            ((Symbol.ofSpatial (fun x ↦ ψ x • ContinuousLinearMap.id ℂ ℂ)
              (ψ.contDiff.smul contDiff_const)).comp (τ r)).coefficient
            (e.cutoffPushforwardSchwartz he φ u) y := by
  open WeakParameterSymbol in
  obtain ⟨τ, hτs, hτ⟩ :=
    exists_norm_quantizeSobolev_le_and_expansionRightNormalizedResolventParametrix_eq_add_unscaled
      hp b hN hK q ψ.contDiff ψ.hasCompactSupport ψ₁.contDiff ψ₁.hasCompactSupport hψψ₁
  -- The expansion `p + b₀ + ⋯ + b_{K-2} + q` as a single symbol of order `d`, equal to `a` over
  -- the support of `ψ`.
  set X : Symbol n ℂ ℂ d := p + ∑ l ∈ Finset.range (K - 1),
    Symbol.inclusion (sub_le_self d (Nat.cast_nonneg _)) (b l) +
      Symbol.inclusion (sub_le_self d (Nat.cast_nonneg _)) q
  have hX (z : CoordinateSpace n × CoordinateSpace n) : X.coefficient z = p.coefficient z +
      ∑ l ∈ Finset.range (K - 1), (b l).coefficient z + q.coefficient z := by
    simp [X, Symbol.coefficient_sum]
  exact ⟨τ, hτs, fun r u y ↦ smul_sub_smul_complexCutoffPullback_apply_eq (ψ₁ := ψ₁) he hφψ hθψ ha
    (p := X) (fun y hy ξ ↦ (hX _).trans (hpa y hy ξ)) (fun x hx ξ ↦ by
      simp [WeakParameterSymbol.toSymbol_comp, WeakParameterSymbol.toSymbol_ofSymbol, hx]) r u y
    (fun h ↦ by simp [h, Symbol.quantizeSchwartzValue_ofSpatial_comp])
    fun c hc w hw ↦ hτ r (hc.trans (funext fun z ↦ by rw [hX])) _ w hw y⟩

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] in
/-- *The patched right parametrix of an expansion.* Let $`\varphi_i`, $`\psi_{1i}` and $`\theta_i`
be cutoffs in finitely many charts $`e_i`, $`p_i` symbols of order {lean}`d` parameter-elliptic on
open sets $`R_i` of reciprocal parameters, and $`b_{il}` symbols of orders $`d - (l + 1)`. For
{lean}`r` in every $`R_i`, the complex-linear operator $`G(r)` sends a smooth function $`u` on
{lean}`M` to the sum over $`i` of the pullbacks through $`\theta_i` of
$`\psi_{1i} \cdot \operatorname{Op}(B_{n,i}(r)) (\varphi_i \cdot (u \circ e_i^{-1}))`, where
$`B_{n,i}(r)` is the truncated right parametrix of the expansion
$`1 - r (p_i + b_{i0} + b_{i1} + \cdots)`
({name}`TauCeti.WeakParameterSymbol.expansionRightNormalizedResolventParametrix`). When the
$`p_i + b_{i0} + \cdots` are expansions of the chart symbols of $`P`, it is a right parametrix of
$`1 - r P` uniformly on the $`R_i`
({forward}`exists_norm_chartReading_patchedExpansionRightNormalizedResolventParametrix_sub_smul_sub_le`
in the namespace TauCeti). -/
def patchedExpansionRightNormalizedResolventParametrix {ι : Type*} [Fintype ι]
    {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (φ ψ₁ θ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)) {R : ι → Opens ℂ}
    {p : ι → Symbol n ℂ ℂ d} (hp : ∀ i, (p i).IsParameterElliptic (R i))
    (b : ι → (l : ℕ) → Symbol n ℂ ℂ (d - ((l + 1 : ℕ) : ℝ))) (N : ℕ) (r : ℂ)
    (hr : ∀ i, r ∈ R i) :
    C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ :=
  patchedSymbolQuantization he φ θ fun i ↦ ((WeakParameterSymbol.ofSymbol (Symbol.ofSpatial
    (fun x ↦ ψ₁ i x • ContinuousLinearMap.id ℂ ℂ) ((ψ₁ i).contDiff.smul contDiff_const))).comp
      (WeakParameterSymbol.expansionRightNormalizedResolventParametrix (p i) (hp i) (b i)
        N)).toSymbol (hr i)

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] in
/-- The patched parametrix of an expansion is the patched quantization of the symbols
$`\psi_{1i} B_{n,i}`. -/
theorem patchedExpansionRightNormalizedResolventParametrix_def {ι : Type*} [Fintype ι]
    {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (φ ψ₁ θ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)) {R : ι → Opens ℂ}
    {p : ι → Symbol n ℂ ℂ d} (hp : ∀ i, (p i).IsParameterElliptic (R i))
    (b : ι → (l : ℕ) → Symbol n ℂ ℂ (d - ((l + 1 : ℕ) : ℝ))) (N : ℕ) (r : ℂ)
    (hr : ∀ i, r ∈ R i) :
    patchedExpansionRightNormalizedResolventParametrix he φ ψ₁ θ hp b N r hr =
      patchedSymbolQuantization he φ θ fun i ↦ ((WeakParameterSymbol.ofSymbol
        (Symbol.ofSpatial (fun x ↦ ψ₁ i x • ContinuousLinearMap.id ℂ ℂ)
          ((ψ₁ i).contDiff.smul contDiff_const))).comp
            (WeakParameterSymbol.expansionRightNormalizedResolventParametrix (p i) (hp i) (b i)
              N)).toSymbol (hr i) :=
  (rfl)

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] in
/-- The patched parametrix of an expansion $`G(r) u` is the sum over the charts of the pullbacks
through $`\theta_i` of
$`\psi_{1i} \cdot \operatorname{Op}(B_{n,i}(r)) (\varphi_i \cdot (u \circ e_i^{-1}))`. -/
@[simp]
theorem patchedExpansionRightNormalizedResolventParametrix_apply {ι : Type*} [Fintype ι]
    {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (φ ψ₁ θ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)) {R : ι → Opens ℂ}
    {p : ι → Symbol n ℂ ℂ d} (hp : ∀ i, (p i).IsParameterElliptic (R i))
    (b : ι → (l : ℕ) → Symbol n ℂ ℂ (d - ((l + 1 : ℕ) : ℝ))) (N : ℕ) (r : ℂ)
    (hr : ∀ i, r ∈ R i) (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    patchedExpansionRightNormalizedResolventParametrix he φ ψ₁ θ hp b N r hr u =
      ∑ i, (e i).complexCutoffPullback (he i) (θ i) (ContMDiffMap.ofContDiff
        (quantizeSchwartzValue (((WeakParameterSymbol.ofSymbol (Symbol.ofSpatial
          (fun x ↦ ψ₁ i x • ContinuousLinearMap.id ℂ ℂ) ((ψ₁ i).contDiff.smul contDiff_const))).comp
            (WeakParameterSymbol.expansionRightNormalizedResolventParametrix (p i) (hp i) (b i)
              N)).toSymbol (hr i)).coefficient ((e i).cutoffPushforwardSchwartz (he i) (φ i) u))
        (Symbol.contDiff_quantizeSchwartzValue _ _)) := by
  rw [patchedExpansionRightNormalizedResolventParametrix_def, patchedSymbolQuantization_apply]

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] in
/-- *The patched parametrix of a one-term expansion.* Without lower-order terms, the patched
parametrix of the expansions $`1 - r (p_i + 0 + 0 + \cdots)` is the patched parametrix
({name}`TauCeti.patchedRightNormalizedResolventParametrix`) of the $`1 - r p_i`. -/
@[simp]
theorem patchedExpansionRightNormalizedResolventParametrix_zero_right {ι : Type*} [Fintype ι]
    {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (φ ψ₁ θ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)) {R : ι → Opens ℂ}
    {p : ι → Symbol n ℂ ℂ d} (hp : ∀ i, (p i).IsParameterElliptic (R i)) (N : ℕ) (r : ℂ)
    (hr : ∀ i, r ∈ R i) :
    patchedExpansionRightNormalizedResolventParametrix he φ ψ₁ θ hp (fun _ _ ↦ 0) N r hr =
      patchedRightNormalizedResolventParametrix he φ ψ₁ θ hp N r hr := by
  simp only [patchedExpansionRightNormalizedResolventParametrix_def,
    patchedRightNormalizedResolventParametrix_def,
    WeakParameterSymbol.expansionRightNormalizedResolventParametrix_zero_right]

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] in
/-- *The patched parametrix of an expansion gains {lean}`d` orders after multiplication by $`r`.*
For every real {lean}`s`, the operators $`r G(r)`, $`G(r)` the patched parametrix of an expansion
({name}`TauCeti.patchedExpansionRightNormalizedResolventParametrix`), map $`H^s(M)` to
$`H^{s + d}(M)`, in the chart Sobolev norms of any finite atlas, with norm bounded uniformly in all
parameters $`r` in every $`R_i`. The truncated parametrices decay in the parameter
({name}`TauCeti.WeakParameterSymbol.hasParameterDecay_expansionRightNormalizedResolventParametrix`),
so $`r \psi_{1i} B_{n,i}(r)` is a weakly parametric symbol of frequency order $`-d`. At
$`r = 1 / \lambda`, $`-r G(r)` is the corresponding parametrix of the resolvent
$`(P - \lambda)^{-1}`. -/
theorem exists_norm_chartReading_smul_patchedExpansionRightNormalizedResolventParametrix_le
    {κ : Type*} [Fintype κ] {c : κ → OpenPartialHomeomorph M (CoordinateSpace n)}
    (hc : ∀ j, c j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {Φ : ∀ j, 𝓓(⟨(c j).target, (c j).open_target⟩, ℝ)}
    (hΦ : ∀ x, ∑ j, (c j).cutoffPullback (hc j) (Φ j) 1 x = 1) {ι : Type*} [Fintype ι]
    {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (φ ψ₁ θ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)) {R : ι → Opens ℂ}
    {p : ι → Symbol n ℂ ℂ d} (hp : ∀ i, (p i).IsParameterElliptic (R i))
    (b : ι → (l : ℕ) → Symbol n ℂ ℂ (d - ((l + 1 : ℕ) : ℝ))) (N : ℕ) (s : ℝ) :
    ∃ C, ∀ (r : ℂ) (hr : ∀ i, r ∈ R i) (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯),
      ‖chartReading hc Φ (s + d)
          (r • patchedExpansionRightNormalizedResolventParametrix he φ ψ₁ θ hp b N r hr u)‖ ≤
        C * ‖chartReading hc Φ s u‖ := by
  -- `r ψ₁ᵢ Bₙ,ᵢ(r)` is a weakly parametric symbol `Bᵢ(r)` of frequency order `-d`.
  choose B _ hB using fun i ↦ exists_smul_complexCutoffPullback_eq_of_hasParameterDecay (he i)
    (φ i) (θ i) ((WeakParameterSymbol.hasParameterDecay_expansionRightNormalizedResolventParametrix
      (hp := hp i) (a := b i) N).comp_right (WeakParameterSymbol.ofSymbol (R := R i) (d := d)
        (Symbol.ofSpatial (fun x ↦ ψ₁ i x • ContinuousLinearMap.id ℂ ℂ)
          ((ψ₁ i).contDiff.smul contDiff_const))))
  obtain ⟨C, hC⟩ := exists_norm_chartReading_patchedSymbolQuantization_toSymbol_le hc hΦ he φ θ B s
  refine ⟨C, fun r hr u ↦ ?_⟩
  have hG : r • patchedExpansionRightNormalizedResolventParametrix he φ ψ₁ θ hp b N r hr u =
      patchedSymbolQuantization he φ θ (fun i ↦ (B i).toSymbol (hr i)) u := by
    rw [patchedExpansionRightNormalizedResolventParametrix_apply, patchedSymbolQuantization_apply,
      Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ hB i ⟨r, hr i⟩ u
  have h := hC r hr u
  rwa [sub_sub_eq_add_sub, ← sub_sub, sub_zero, sub_zero, ← hG] at h

/-- *The patched right parametrix of an expansion inverts $`1 - r P` uniformly on a sector.* Let
{lean}`P` be a classical pseudodifferential operator of order {lean}`d` on {lean}`M`. Let
$`\varphi_i` be finitely many cutoffs in charts $`e_i` whose readings $`\varphi_i \circ e_i` on
{lean}`M` add up to $`1`, and $`\psi_i`, $`\psi_{1i}`, $`\theta_i` cutoffs in the same charts with
$`\psi_i = 1` near the support of $`\varphi_i`, $`\psi_{1i} = 1` near that of $`\psi_i` and
$`\theta_i = 1` on that of $`\psi_{1i}`. Let $`a_i` be a symbol whose quantization is the chart
compression of {lean}`P` by $`\theta_i`, and suppose that over the support of $`\psi_i`

$`a_i = p_i + b_{i0} + \cdots + b_i,K-2 + q_i`

with $`p_i` of order {lean}`d` parameter-elliptic on an open set $`R_i` of reciprocal parameters,
$`b_{il}` of order $`d - (l + 1)` and $`q_i` of order {lean}`d - min N K`, for some $`N, K \ge 1`.
Then the patched parametrix $`G(r)` of the expansions
({name}`TauCeti.patchedExpansionRightNormalizedResolventParametrix`) is a right parametrix of
$`1 - r P` whose remainder gains {lean}`min N K` orders uniformly in the parameters: for every real
{lean}`s` there is $`C` with

$`\|G(r) u - r P (G(r) u) - u\|_{H^{s + \min(N, K)}(M)} \le C \|u\|_{H^s(M)}`

for every smooth $`u` and every $`r` in all the $`R_i`, in the chart Sobolev norms defined by the
$`\varphi_i`. Unlike
{name}`TauCeti.exists_isParameterElliptic_patchedRightNormalizedResolventParametrix_sub_smul_sub_le`,
no bound on $`r` is required: the $`R_i` may be any open sets in a sector
$`\operatorname{Re} r \le c \|r\|`, $`c < 1`, on which a positive model of the principal symbol is
parameter-elliptic
({name}`TauCeti.ClassicalSymbol.exists_isHomogeneousAbove_isParameterElliptic_eq_add`), such as the
open left half-plane, so that the spectral parameters $`\lambda = 1 / r` range over the whole
negative real axis, as Balakrishnan's formula for the negative powers requires. -/
theorem exists_norm_chartReading_patchedExpansionRightNormalizedResolventParametrix_sub_smul_sub_le
    (hP : P ∈ classicalPseudodifferentialOperators d)
    {ι : Type*} [Fintype ι] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {φ ψ ψ₁ θ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}
    (hφ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (φ i) 1 x = 1)
    (hφψ : ∀ i, ∀ᶠ y in 𝓝ˢ (tsupport (φ i)), ψ i y = 1)
    (hψψ₁ : ∀ i, ∀ᶠ y in 𝓝ˢ (tsupport (ψ i)), ψ₁ i y = 1)
    (hψ₁θ : ∀ i, ∀ y ∈ tsupport (ψ₁ i), θ i y = 1) {a : ι → Symbol n ℂ ℂ d}
    (ha : ∀ i (u : 𝓢(CoordinateSpace n, ℂ)) (y : CoordinateSpace n),
      quantizeSchwartzValue (a i).coefficient u y = (e i).complexChartCompression (he i)
        (θ i) (θ i) P (ContMDiffMap.ofContDiff u (u.smooth ⊤)) y)
    {R : ι → Opens ℂ} {p : ι → Symbol n ℂ ℂ d} (hp : ∀ i, (p i).IsParameterElliptic (R i))
    (b : ι → (l : ℕ) → Symbol n ℂ ℂ (d - ((l + 1 : ℕ) : ℝ))) {N K : ℕ} (hN : N ≠ 0)
    (hK : K ≠ 0) {q : ι → Symbol n ℂ ℂ (d - ((min N K : ℕ) : ℝ))}
    (hpa : ∀ i, ∀ y ∈ tsupport (ψ i), ∀ ξ, (p i).coefficient (y, ξ) +
      ∑ l ∈ Finset.range (K - 1), (b i l).coefficient (y, ξ) + (q i).coefficient (y, ξ) =
        (a i).coefficient (y, ξ))
    (s : ℝ) :
    ∃ C, ∀ (r : ℂ) (hr : ∀ i, r ∈ R i) (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯),
      ‖chartReading he φ (s + ((min N K : ℕ) : ℝ))
          (patchedExpansionRightNormalizedResolventParametrix he φ ψ₁ θ hp b N r hr u -
            r • P (patchedExpansionRightNormalizedResolventParametrix he φ ψ₁ θ hp b N r hr u) -
              u)‖ ≤
        C * ‖chartReading he φ s u‖ := by
  -- `θᵢ = 1` on the support of `ψᵢ`, since `ψ₁ᵢ = 1` there.
  have hθψ (i : ι) : ∀ y ∈ tsupport (ψ i), θ i y = 1 := fun y hy ↦ hψ₁θ i y <|
    subset_tsupport _ <| by
      rw [Function.mem_support, (hψψ₁ i).self_of_nhdsSet y hy]
      exact one_ne_zero
  choose τ hτs hid using fun i ↦ exists_expansionRightNormalizedResolventParametrix_sub_smul_eq_add
    (he i) (fun y hy ↦ (hφψ i).self_of_nhdsSet y hy) (hψψ₁ i) (hθψ i) (ha i) (hp i) (b i) hN hK
    (hpa i)
  choose C hC using fun i ↦ exists_norm_chartReading_sub_smul_sub_le_of_hasParameterDecay hP hφ
    (he i) (hφψ i) (hθψ i) (hψ₁θ i) ((WeakParameterSymbol.ofSymbol (Symbol.ofSpatial
      (fun x ↦ ψ₁ i x • ContinuousLinearMap.id ℂ ℂ) ((ψ₁ i).contDiff.smul contDiff_const))).comp
        (WeakParameterSymbol.expansionRightNormalizedResolventParametrix (p i) (hp i) (b i) N))
    (fun r x hx ξ ↦
      WeakParameterSymbol.coefficient_toSymbol_ofSymbol_ofSpatial_comp_eq_zero_of_notMem_tsupport
        (ψ₁ i).contDiff _ r.property hx ξ)
    ((WeakParameterSymbol.hasParameterDecay_expansionRightNormalizedResolventParametrix
      N).comp_right _) _ (fun _ _ ↦ rfl) (τ i) (hτs i) (hid i) s
  refine ⟨∑ i, C i, fun r hr u ↦ ?_⟩
  -- Sum the errors of the charts; the `φᵢ ∘ eᵢ` add up to `1`.
  rw [patchedExpansionRightNormalizedResolventParametrix_apply]
  refine (norm_chartReading_sum_sub_smul_sum_sub_le he hφ _ r u _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have h := hC i ⟨r, hr i⟩ u
  rwa [sub_neg_eq_add] at h

/-- *A resolvent parametrix of a positive elliptic operator, uniformly on a sector and to any
order.* Let {lean}`P` be a classical pseudodifferential operator of order {lean}`d` on {lean}`M`
whose principal symbol is positive at every nonzero covector. Let $`\varphi_i` be finitely many
cutoffs in charts $`e_i` whose readings $`\varphi_i \circ e_i` on {lean}`M` add up to $`1`, and
$`\psi_i`, $`\psi_{1i}`, $`\theta_i` cutoffs in the same charts with $`\psi_i = 1` near the support
of $`\varphi_i`, $`\psi_{1i} = 1` near that of $`\psi_i` and $`\theta_i = 1` on that of
$`\psi_{1i}`. Let {lean}`R` be an open set of reciprocal parameters in a sector
$`\operatorname{Re} r \le c \|r\|` with $`c < 1`.

Then there are symbols $`p_i` of order {lean}`d`, homogeneous of degree {lean}`d` above the radius
$`2` and parameter-elliptic on {lean}`R`, and symbols $`b_{il}` of orders $`d - (l + 1)`,
homogeneous of these degrees above the radius $`2`, with the following properties. Near the support
of $`\psi_i`, the symbol $`a_i` of the chart compression of {lean}`P` by $`\theta_i` is, for every
$`K \ge 1`, the expansion $`p_i + b_{i0} + \cdots + b_i,K-2` plus a symbol of order $`d - K`, where
$`p_i` is the principal symbol of $`a_i` and $`b_{il}` its homogeneous term of degree $`d - (l + 1)`
at the frequencies of norm at least $`2`. For every $`K \ge 1`, the patched parametrix $`G_K(r)` of
these expansions truncated to $`K` terms
({name}`TauCeti.patchedExpansionRightNormalizedResolventParametrix`) is a right parametrix of
$`1 - r P` gaining $`K` orders uniformly on all of {lean}`R`: for every real $`s` there is $`C` with

$`\|G_K(r) u - r P (G_K(r) u) - u\|_{H^{s + K}(M)} \le C \|u\|_{H^s(M)}`

for every smooth $`u` and every $`r \in R`, in the chart Sobolev norms defined by the $`\varphi_i`.
Unlike
{name}`TauCeti.exists_isParameterElliptic_patchedRightNormalizedResolventParametrix_sub_smul_sub_le`,
the set {lean}`R` need not be bounded, so the spectral parameters $`\lambda = 1 / r` may approach
$`0`; for instance {lean}`R` may be the open left half-plane, whose reciprocals $`\lambda = 1 / r`
again form the open left half-plane, which contains the whole negative real axis. -/
theorem exists_patchedExpansionRightNormalizedResolventParametrix_sub_smul_sub_le_of_pos
    (hP : P ∈ classicalPseudodifferentialOperators d)
    (hpos : ∀ (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ), ξ ≠ 0 →
      0 < classicalPrincipalSymbol d P x ξ)
    {ι : Type*} [Fintype ι] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {φ ψ ψ₁ θ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}
    (hφ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (φ i) 1 x = 1)
    (hφψ : ∀ i, ∀ᶠ y in 𝓝ˢ (tsupport (φ i)), ψ i y = 1)
    (hψψ₁ : ∀ i, ∀ᶠ y in 𝓝ˢ (tsupport (ψ i)), ψ₁ i y = 1)
    (hψ₁θ : ∀ i, ∀ y ∈ tsupport (ψ₁ i), θ i y = 1)
    {c : ℝ} (hc : c < 1) {R : Opens ℂ} (hR : ∀ r ∈ R, r.re ≤ c * ‖r‖) :
    ∃ (p : ι → Symbol n ℂ ℂ d) (hp : ∀ i, (p i).IsParameterElliptic R)
      (b : ι → (l : ℕ) → Symbol n ℂ ℂ (d - ((l + 1 : ℕ) : ℝ))),
      (∀ i, (p i).IsHomogeneousAbove d 2) ∧
      (∀ i l, (b i l).IsHomogeneousAbove (d - ((l + 1 : ℕ) : ℝ)) 2) ∧
      (∀ i, ∃ a : ClassicalSymbol n ℂ ℂ d,
        (∀ (u : 𝓢(CoordinateSpace n, ℂ)) (y : CoordinateSpace n),
          quantizeSchwartzValue a.toSymbol.coefficient u y = (e i).complexChartCompression (he i)
            (θ i) (θ i) P (ContMDiffMap.ofContDiff u (u.smooth ⊤)) y) ∧
        (∀ᶠ y in 𝓝ˢ (tsupport (ψ i)), ∀ ξ, 2 ≤ ‖ξ‖ →
          (p i).coefficient (y, ξ) = a.principal.coefficient (y, ξ)) ∧
        (∀ l y ξ, 2 ≤ ‖ξ‖ → (b i l).coefficient (y, ξ) = (a.term (l + 1)).coefficient (y, ξ)) ∧
        ∀ K : ℕ, K ≠ 0 → ∃ q : Symbol n ℂ ℂ (d - K), q.HasCompactSpatialSupport ∧
          ∀ᶠ y in 𝓝ˢ (tsupport (ψ i)), ∀ ξ, a.toSymbol.coefficient (y, ξ) =
            (p i).coefficient (y, ξ) + ∑ l ∈ Finset.range (K - 1), (b i l).coefficient (y, ξ) +
              q.coefficient (y, ξ)) ∧
      ∀ K : ℕ, K ≠ 0 → ∀ s : ℝ, ∃ C, ∀ (r : ℂ) (hr : r ∈ R)
        (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯),
        ‖chartReading he φ (s + K)
          (patchedExpansionRightNormalizedResolventParametrix he φ ψ₁ θ hp b K r (fun _ ↦ hr) u -
            r • P (patchedExpansionRightNormalizedResolventParametrix he φ ψ₁ θ hp b K r
              (fun _ ↦ hr) u) - u)‖ ≤
          C * ‖chartReading he φ s u‖ := by
  -- In each chart, the chart symbol is an expansion around a positive model `pᵢ`.
  choose a ha using fun i ↦ (mem_classicalPseudodifferentialOperators_iff.1 hP).2 (e i) (he i)
    (θ i) (θ i)
  choose p hph hp hpσ b hbh hba hexp using fun i ↦
    exists_isHomogeneousAbove_isParameterElliptic_eq_add_sum_add_of_complexChartCompression hP
      (he i) (hψψ₁ i) (hψ₁θ i) (fun y _ ξ hξ ↦ hpos _ ξ hξ) (ha i)
  have hpR (i : ι) : (p i).IsParameterElliptic R := hp i hc hR
  refine ⟨p, hpR, b, hph, hbh, fun i ↦ ⟨a i, ha i, hpσ i, hba i, hexp i⟩, fun K hK s ↦ ?_⟩
  -- The expansions with `K` terms and `N = K`, so that the remainder gains `min K K = K` orders.
  choose q _ hapq using fun i ↦ hexp i K hK
  have hord : d - (K : ℝ) ≤ d - ((min K K : ℕ) : ℝ) := by simp
  obtain ⟨C, hC⟩ :=
    exists_norm_chartReading_patchedExpansionRightNormalizedResolventParametrix_sub_smul_sub_le hP
      he hφ hφψ hψψ₁ hψ₁θ (a := fun i ↦ (a i).toSymbol) ha hpR b hK hK
      (q := fun i ↦ Symbol.inclusion hord (q i))
      (fun i y hy ξ ↦ by simp [Symbol.coefficient_inclusion, (hapq i).self_of_nhdsSet y hy ξ]) s
  refine ⟨C, fun r hr u ↦ ?_⟩
  have h := hC r (fun _ ↦ hr) u
  rwa [min_self] at h

end Expansion

end TauCeti
