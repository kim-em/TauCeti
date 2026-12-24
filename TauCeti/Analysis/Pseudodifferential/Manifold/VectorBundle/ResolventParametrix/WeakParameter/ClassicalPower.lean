/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.ChartQuantization.Balakrishnan
public import TauCeti.Analysis.Pseudodifferential.Symbol.WeakParameter.Expansion.NegativePower
import scripts.DocRoles

set_option doc.verso true

/-!
# Balakrishnan integrals of chart quantizations of expansion parametrices on a bundle

Let $`E` be a smooth complex vector bundle over a manifold $`M` modelled on $`\mathbb{R}^n`, with
model fibre a finite-dimensional complex inner product space $`V`, and with Sobolev spaces
$`H^r(M; E)` read through chart and frame data ({name}`TauCeti.sectionChartSobolevSpace`). Seeley's
construction of the negative powers $`A^{-\sigma}`, $`0 < \sigma < 1`, of a strictly positive
elliptic operator $`A` of order $`d` on the sections of $`E` integrates parametrices of the
normalized resolvent $`(1 - r A)^{-1}`, $`r = 1 / \lambda`, along the negative real axis by
Balakrishnan's formula
$`A^{-\sigma} = \frac{\sin(\pi \sigma)}{\pi} \int_0^\infty t^{-\sigma - 1} \, t (A + t)^{-1} \, dt`.
To invert $`1 - r A` on the whole axis, the symbol of $`A` in each chart $`c_i` and frame is
expanded as $`p_i + a_{i0} + a_{i1} + \cdots` around a leading part $`p_i` with values in the
operators on $`V`, parameter-elliptic on a set $`R_i` of reciprocal parameters containing the open
negative real axis, with $`p_i` homogeneous of degree $`d` and $`a_{il}` homogeneous of degree
$`d - (l + 1)` above a radius $`\varrho_i`. Let $`B_{N,i}` be the truncation to $`N` terms of the
formal right parametrix of $`1 - r (p_i + a_{i0} + a_{i1} + \cdots)`
({name}`TauCeti.WeakParameterSymbol.expansionRightNormalizedResolventParametrix`) and $`\psi_{1i}` a
cutoff in the chart. This file treats the chart quantization between the bundles
({name}`TauCeti.sectionChartSobolevQuantization`) of the symbols $`\psi_{1i} B_{N,i}(r)`, written
$`\operatorname{Op}(\psi_1 B_n(r))`, on the Sobolev scale. These are the symbols of the patched
parametrix of an expansion on a bundle
({name (scope := "TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.ResolventParametrix.WeakParameter.Expansion")}`TauCeti.sectionPatchedExpansionRightNormalizedResolventParametrix`);
identifying that patched parametrix with $`\operatorname{Op}(\psi_1 B_n(r))` on smooth sections is
not done here.

This file shows that the Balakrishnan integral of these chart quantizations is, for every $`N`, the
chart quantization between the bundles of classical symbols $`q_i` of order $`-d \sigma` that do not
depend on $`N`, up to the chart quantization of symbols $`g_{N,i}` of order $`-N - d \sigma`:

$`\frac{\sin(\pi \sigma)}{\pi} \int_0^\infty t^{-\sigma - 1} P \operatorname{Op}(\psi_1 B_N(-t^{-1})) Q \, dt = P (\operatorname{Op}(q) - \operatorname{Op}(g_N)) Q`

as a Bochner integral of operators, for fixed bounded operators $`P` and $`Q` on both sides
({forward}`TauCeti.exists_classicalSymbol_forall_integral_comp_sectionChartSobolevQuantization_comp_eq_sub`).
The classical symbols $`q_i` vanish where $`\psi_{1i} = 0` and have principal symbol $`\psi_{1i}(x)`
times the Balakrishnan integral of the normalized resolvent $`(1 - r p_i)^{-1}`, which is
$`p_i(x, \xi)^{-\sigma}` where $`p_i(x, \xi)` is strictly positive
({name}`TauCeti.WeakParameterSymbol.coefficient_balakrishnanIntegral_normalizedResolvent`). Since
the $`q_i` serve every $`N`, the integral differs from one fixed classical operator of order
$`-d \sigma` between the sections of $`E` by operators gaining any prescribed number of orders, once
$`N` is large.

In each chart this is the classicality of the Balakrishnan integrals of the truncated parametrices
cut off in the position, for symbols with values in the operators on $`V`
({name (full := TauCeti.WeakParameterSymbol.exists_classicalSymbol_forall_balakrishnanIntegral_ofSpatial_comp_eq_sub_expansionRight)}`exists_classicalSymbol_forall_balakrishnanIntegral_ofSpatial_comp_eq_sub_expansionRight`
in the namespace {name}`TauCeti.WeakParameterSymbol`), moved through the chart quantization between
the bundles as in
{name}`TauCeti.WeakParameterSymbol.comp_sectionChartSobolevQuantization_balakrishnanIntegral_comp`;
the parameter sets $`R_i` may differ from chart to chart. It is the bundle form of the same
statement for operators on functions
({name (scope := "TauCeti.Analysis.Pseudodifferential.Manifold.ResolventParametrix.WeakParameter.ClassicalPower")}`TauCeti.exists_classicalSymbol_forall_integral_comp_chartSobolevQuantization_comp_eq_sub`),
and the counterpart for the weakly parametric calculus, suited to operators of any order $`d`, of
the description of the negative powers of operators of Laplace type on bundles by the strongly
parametric calculus
({name (scope := "TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.ResolventParametrix.NegativePower")}`TauCeti.exists_negPow_sectionChartSobolevRealization_eq_quantization_classicalSymbol_sub`).

## Main results

* {forward}`TauCeti.exists_classicalSymbol_forall_integral_comp_sectionChartSobolevQuantization_comp_eq_sub`:
  the Balakrishnan integral of the chart quantizations between the bundles of the truncated
  expansion parametrices is, for every $`N`, the chart quantization of fixed classical symbols of
  order $`-d \sigma` minus that of symbols of order $`-N - d \sigma`.

## References

* R. T. Seeley, _Complex powers of an elliptic operator_, Proc. Sympos. Pure Math. 10 (1967),
  288–307.
* G. Grubb and R. T. Seeley, *Weakly parametric pseudodifferential operators and Atiyah–Patodi–
  Singer boundary problems*, Invent. Math. 121 (1995), 481–529, §1.
* M. A. Shubin, _Pseudodifferential Operators and Spectral Theory_, Chapter II, §§10–11.
* A. V. Balakrishnan, *Fractional powers of closed operators and the semigroups generated by
  them*, Pacific J. Math. 10 (1960), 419–437.
-/

public section

noncomputable section

open Bundle Set TopologicalSpace MeasureTheory
open scoped ContDiff Manifold Distributions BesselPotentialSpace

namespace TauCeti

open WeakParameterSymbol

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle V E]
  [VectorBundle ℝ V E] [VectorBundle ℂ V E] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {ι κ ν μ γ : Type*} [Fintype ι] [Fintype κ] [Fintype ν] [Fintype μ] [Fintype γ]
  {e : κ → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)) (t : κ → Trivialization V (π V E))
  [∀ i, MemTrivializationAtlas (t i)] (ρ : κ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯)
  (hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet) (b : Module.Basis ι ℂ V)
  {e' : ν → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he' : ∀ j, e' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (φ : ∀ j, 𝓓(⟨(e' j).target, (e' j).open_target⟩, ℝ)) (t' : ν → Trivialization V (π V E))
  [∀ j, MemTrivializationAtlas (t' j)] (χ : ν → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯)
  (hχ : ∀ j, tsupport (χ j) ⊆ (t' j).baseSet) (b' : Module.Basis μ ℂ V)
  {c : γ → OpenPartialHomeomorph M (CoordinateSpace n)}
  (hc : ∀ i, c i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (θ ψ₀ ψ₁ : ∀ i, 𝓓(⟨(c i).target, (c i).open_target⟩, ℝ))
  (s : γ → Trivialization V (π V E)) [∀ i, MemTrivializationAtlas (s i)]
  (ρ₀ : γ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hρ₀ : ∀ i, tsupport (ρ₀ i) ⊆ (s i).baseSet)
  (s' : γ → Trivialization V (π V E)) [∀ i, MemTrivializationAtlas (s' i)]
  (χ₀ : γ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hχ₀ : ∀ i, tsupport (χ₀ i) ⊆ (s' i).baseSet)
  {R : γ → Opens ℂ} {d σ : ℝ} (hR : ∀ i, ∀ τ : ℝ, τ < 0 → (τ : ℂ) ∈ R i) (hσ0 : 0 < σ)
  (hσ1 : σ < 1) {p : γ → Symbol n V V d} (hp : ∀ i, (p i).IsParameterElliptic (R i))
  (a : γ → (l : ℕ) → Symbol n V V (d - ((l + 1 : ℕ) : ℝ)))

/-- *Balakrishnan integrals of chart quantizations of expansion parametrices on a bundle are
classical.* Let the Sobolev spaces $`H^r(M; E)` be read through chart and frame data
({name}`TauCeti.sectionChartSobolevSpace`), possibly different on the source and on the target. Let
$`c_i` be finitely many charts with cutoffs $`\theta_i`, $`\psi_{0i}` and $`\psi_{1i}`,
trivializations $`s_i`, $`s'_i` of {lean}`E` and cutoffs $`\rho_{0i}`, $`\chi_{0i}` supported in
their base sets, defining the chart quantization between the bundles
({name}`TauCeti.sectionChartSobolevQuantization`). In each chart let $`p_i` be a symbol of order
{lean}`d` with values in the operators on {lean}`V`, parameter-elliptic on a set $`R_i` of
reciprocal parameters containing the open negative real axis and homogeneous of degree {lean}`d`
above a radius $`\varrho_i`, and $`a_{il}` symbols homogeneous of degree $`d - (l + 1)` above
$`\varrho_i`. Let $`0 < \sigma < 1`, and let $`B_{N,i}` be the truncation to $`N` terms of the
formal right parametrix of $`1 - r (p_i + a_{i0} + a_{i1} + \cdots)`
({name}`TauCeti.WeakParameterSymbol.expansionRightNormalizedResolventParametrix`).

Then there are classical symbols $`q_i` of order $`-d \sigma`, vanishing at the positions outside
the support of $`\psi_{1i}`, whose principal symbol at nonzero frequencies of norm at least
$`\varrho_i` is $`\psi_{1i}(x)` times the Balakrishnan integral of the normalized resolvent of
$`p_i`, such that for every $`N` there are symbols $`g_{N,i}` of order $`-N - d \sigma`, vanishing
at the positions outside the support of $`\psi_{1i}`, with the following property. For every
$`m' > 0` with $`-d \le m'`, every Sobolev order $`r` and all bounded operators
$`P : H^{r - m'}(M; E) \to G` and $`Q : G' \to H^r(M; E)`,

$`\frac{\sin(\pi \sigma)}{\pi} \int_0^\infty t^{-\sigma - 1} P \operatorname{Op}(\psi_1 B_N(-t^{-1})) Q \, dt = P (\operatorname{Op}(q) - \operatorname{Op}(g_N)) Q`.

Here $`\operatorname{Op}(\psi_1 B_N(-t^{-1})) : H^r(M; E) \to H^{r - m'}(M; E)`, while
$`\operatorname{Op}(q) : H^r(M; E) \to H^{r + d \sigma}(M; E)` and
$`\operatorname{Op}(g_N) : H^r(M; E) \to H^{r + N + d \sigma}(M; E)` are followed by the inclusions
into $`H^{r - m'}(M; E)`. The integral is a Bochner integral of operators $`G' \to G`. -/
theorem exists_classicalSymbol_forall_integral_comp_sectionChartSobolevQuantization_comp_eq_sub
    {ϱ : γ → ℝ} (hpd : ∀ i, (p i).IsHomogeneousAbove d (ϱ i))
    (had : ∀ i l, (a i l).IsHomogeneousAbove (d - ((l + 1 : ℕ) : ℝ)) (ϱ i)) :
    ∃ (q : γ → ClassicalSymbol n V V (0 - d * σ))
      (hq : ∀ i, (q i).toSymbol.HasCompactSpatialSupport),
      (∀ i x ξ, ϱ i ≤ ‖ξ‖ → ξ ≠ 0 → (q i).principal.coefficient (x, ξ) = ψ₁ i x •
        (balakrishnanIntegral (hR i) hσ0 hσ1
          (hasParameterDecay_normalizedResolvent (hp i))).coefficient (x, ξ)) ∧
      (∀ i, ∀ x ∉ tsupport (ψ₁ i), ∀ ξ, (q i).toSymbol.coefficient (x, ξ) = 0) ∧
      ∀ N : ℕ, ∃ (g : γ → Symbol n V V (-N - d * σ)) (hg : ∀ i, (g i).HasCompactSpatialSupport),
        (∀ i, ∀ x ∉ tsupport (ψ₁ i), ∀ ξ, (g i).coefficient (x, ξ) = 0) ∧
        ∀ {m' : ℝ} (hm' : 0 < m') (hmd : -d ≤ m') (r : ℝ)
          {G G' : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
          [NormedAddCommGroup G'] [NormedSpace ℂ G']
          (P : sectionChartSobolevSpace he' φ t' χ hχ b' (r - m') →L[ℂ] G)
          (Q : G' →L[ℂ] sectionChartSobolevSpace he ψ t ρ hρ b r),
          (Real.sin (Real.pi * σ) / Real.pi) • ∫ τ in Ioi (0 : ℝ), τ ^ (-σ - 1) •
            (P ∘L sectionChartSobolevQuantization he ψ t ρ hρ b he' φ t' χ hχ b' hc θ ψ₀ s ρ₀ hρ₀
              s' χ₀ hχ₀
              (fun i ↦ Symbol.inclusion (by linarith : (0 + 0 : ℝ) ≤ m')
                (((ofSymbol (Symbol.ofSpatial (fun x ↦ ψ₁ i x • ContinuousLinearMap.id ℂ V)
                  ((ψ₁ i).contDiff.smul contDiff_const))).comp
                    (expansionRightNormalizedResolventParametrix (p i) (hp i) (a i) N)).eval
                      (-(τ : ℂ)⁻¹)))
              (fun i ↦ (hasCompactSpatialSupport_eval _ (ψ₁ i).hasCompactSupport.isCompact
                (fun _ hx ξ r ↦ coefficient_ofSymbol_ofSpatial_comp_eq_zero_of_notMem_tsupport
                  (ψ₁ i).contDiff _ hx ξ r) _).inclusion (by linarith)) r ∘L Q) =
          P ∘L (sectionChartSobolevInclusion he' φ t' χ hχ b'
                (by nlinarith : r - m' ≤ r - (0 - d * σ)) ∘L
              sectionChartSobolevQuantization he ψ t ρ hρ b he' φ t' χ hχ b' hc θ ψ₀ s ρ₀ hρ₀ s'
                χ₀ hχ₀ (fun i ↦ (q i).toSymbol) hq r -
            sectionChartSobolevInclusion he' φ t' χ hχ b'
                (by nlinarith [(N.cast_nonneg : (0 : ℝ) ≤ N)] : r - m' ≤ r - (-N - d * σ)) ∘L
              sectionChartSobolevQuantization he ψ t ρ hρ b he' φ t' χ hχ b' hc θ ψ₀ s ρ₀ hρ₀ s'
                χ₀ hχ₀ g hg r) ∘L Q := by
  -- In each chart, the classical symbol `qᵢ` of the Balakrishnan integral, independent of `N`.
  choose q hprin hq0 hqg using fun i ↦
    exists_classicalSymbol_forall_balakrishnanIntegral_ofSpatial_comp_eq_sub_expansionRight
      (hR i) hσ0 hσ1 (hp i) (a := a i) (hpd i) (had i) (ψ₁ i).contDiff
  -- Symbols vanishing outside the support of `ψ₁ᵢ` have compact spatial support.
  have hK {k : ℝ} (i : γ) {B : Symbol n V V k}
      (hB : ∀ x ∉ tsupport (ψ₁ i), ∀ ξ, B.coefficient (x, ξ) = 0) : B.HasCompactSpatialSupport :=
    Symbol.hasCompactSpatialSupport_iff.2 ⟨_, (ψ₁ i).hasCompactSupport.isCompact, hB⟩
  have hq0' (i : γ) : ∀ x ∉ tsupport (ψ₁ i), ∀ ξ, (q i).toSymbol.coefficient (x, ξ) = 0 :=
    fun x hx ξ ↦ hq0 i x (image_eq_zero_of_notMem_tsupport hx) ξ
  refine ⟨q, fun i ↦ hK i (hq0' i), hprin, hq0', fun N ↦ ?_⟩
  choose g hg0 hcoef using fun i ↦ hqg i N
  have hg0' (i : γ) : ∀ x ∉ tsupport (ψ₁ i), ∀ ξ, (g i).coefficient (x, ξ) = 0 :=
    fun x hx ξ ↦ hg0 i x (image_eq_zero_of_notMem_tsupport hx) ξ
  refine ⟨g, fun i ↦ hK i (hg0' i), hg0', fun {m'} hm' hmd r G G' _ _ _ _ _ P Q ↦ ?_⟩
  have hqm : 0 - d * σ ≤ m' := by nlinarith
  have hgm : -N - d * σ ≤ m' := by nlinarith [(N.cast_nonneg : (0 : ℝ) ≤ N)]
  -- On the right, the quantizations of `qᵢ` and `gₙ,ᵢ` followed by the inclusions are those of
  -- the symbols viewed with order `m'`, and their difference is that of `qᵢ - gₙ,ᵢ`.
  have hqg' (i : γ) : (Symbol.inclusion hqm (q i).toSymbol -
      Symbol.inclusion hgm (g i)).HasCompactSpatialSupport :=
    ((hK i (hq0' i)).inclusion hqm).sub ((hK i (hg0' i)).inclusion hgm)
  rw [sectionChartSobolevInclusion_comp_sectionChartSobolevQuantization he ψ t ρ hρ b he' φ t' χ
      hχ b' hc θ ψ₀ s ρ₀ hρ₀ s' χ₀ hχ₀ hqm _ _ fun i ↦ (hK i (hq0' i)).inclusion hqm,
    sectionChartSobolevInclusion_comp_sectionChartSobolevQuantization he ψ t ρ hρ b he' φ t' χ
      hχ b' hc θ ψ₀ s ρ₀ hρ₀ s' χ₀ hχ₀ hgm _ _ fun i ↦ (hK i (hg0' i)).inclusion hgm,
    ← sectionChartSobolevQuantization_sub he ψ t ρ hρ b he' φ t' χ hχ b' hc θ ψ₀ s ρ₀ hρ₀ s' χ₀
      hχ₀ _ _ _ _ hqg' r]
  -- The symbols `ψ₁ᵢ Bₙ,ᵢ` vanish outside the compact supports of the `ψ₁ᵢ`, and decay in the
  -- parameter.
  let K : γ → Compacts (CoordinateSpace n) := fun i ↦
    ⟨tsupport (ψ₁ i), (ψ₁ i).hasCompactSupport.isCompact⟩
  have hBK (i : γ) : ∀ x ∉ K i, ∀ ξ r, ((ofSymbol (Symbol.ofSpatial
      (fun x ↦ ψ₁ i x • ContinuousLinearMap.id ℂ V) ((ψ₁ i).contDiff.smul contDiff_const))).comp
        (expansionRightNormalizedResolventParametrix (p i) (hp i) (a i) N)).coefficient
          (x, ξ) r = 0 := fun _ hx ξ r ↦
    coefficient_ofSymbol_ofSpatial_comp_eq_zero_of_notMem_tsupport (ψ₁ i).contDiff _ hx ξ r
  have hdecay (i : γ) := HasParameterDecay.comp_right (ofSymbol (Symbol.ofSpatial
      (fun x ↦ ψ₁ i x • ContinuousLinearMap.id ℂ V) ((ψ₁ i).contDiff.smul contDiff_const)))
    (hasParameterDecay_expansionRightNormalizedResolventParametrix (hp := hp i) (a := a i) N)
  have hm0 : (0 + 0 : ℝ) < m' := by linarith
  have hmd0 : (0 + 0 : ℝ) - d ≤ m' := by linarith
  -- Move the integral through the chart quantization between the bundles.
  refine (WeakParameterSymbol.comp_sectionChartSobolevQuantization_balakrishnanIntegral_comp he ψ t
    ρ hρ b he' φ t' χ hχ b' hc θ ψ₀ s ρ₀ hρ₀ s' χ₀ hχ₀ hR hσ0 hσ1 hdecay hm0 hmd0 K hBK r P
    Q).symm.trans ?_
  -- In each chart, the Balakrishnan integral of `ψ₁ᵢ Bₙ,ᵢ` is `qᵢ - gₙ,ᵢ`.
  congr 3
  exact funext fun i ↦ Symbol.ext (funext fun z ↦ by
    simp only [Symbol.coefficient_inclusion, Symbol.coefficient_sub, Pi.sub_apply, hcoef i])

end TauCeti
