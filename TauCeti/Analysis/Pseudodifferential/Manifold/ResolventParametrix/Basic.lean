/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.Basic
public import TauCeti.Analysis.Pseudodifferential.Symbol.ChartCompression
public import TauCeti.Analysis.Pseudodifferential.Symbol.Parameter.SeeleyParametrix
public import TauCeti.Geometry.Manifold.DifferentialOperator.ChartCompression.Schwartz
public import TauCeti.Geometry.Manifold.Sobolev.Completion
import TauCeti.Analysis.Pseudodifferential.HomogeneousSymbol.LowerBound
import TauCeti.Analysis.Pseudodifferential.Manifold.Sobolev.Basic
import TauCeti.Geometry.Manifold.MFDeriv.ModelChart
import scripts.DocRoles

set_option doc.verso true

/-!
# Right parametrices of a strongly elliptic operator minus a spectral parameter on a manifold

Let $`D` be a real differential operator of order at most $`2` on a manifold $`M` modelled on
$`\mathbb{R}^n`, in Grothendieck's sense, whose geometric principal symbol is negative definite:
$`\sigma(D)(\xi) < 0` for every nonzero covector $`\xi`. Operators of Laplace type,
$`\sigma(D)(\xi) = -c \|\xi\|^2` for a Riemannian metric and $`c > 0`
({name (scope := "TauCeti.Geometry.Manifold.DifferentialOperator.LaplaceType.Basic")}`TauCeti.IsLaplaceType`),
are the main example. Write $`P` for the complexification of $`D`. Seeley's construction of the
complex powers of $`P` integrates an approximation of the resolvent $`(P - z)^{-1}` along a contour
of spectral parameters, so it needs a right parametrix of $`P - z` whose remainder is bounded
uniformly in $`z`. This file builds it from the local right parametrices of
{name}`TauCeti.ParameterSymbol` in the charts of $`M`.

*In one chart* ({forward}`TauCeti.exists_complexifyLinearMap_rightParametrix_sub_smul_eq_add`). Let
$`e` be a chart of the maximal atlas and $`\varphi`, $`\psi`, $`\theta` cutoffs in its target, with
$`\psi = 1` near the support of $`\varphi` and $`\theta = 1` on that of $`\psi`. In the chart, $`D`
reads as the quantization of the symbol $`p` of its chart compression by $`\theta`
({name}`TauCeti.ClassicalSymbol.ofDifferentialOperator`), a polynomial of degree $`2` in the
frequency. Its principal part is positive definite near the support of $`\psi`, uniformly by
compactness, so for every $`c < 1` and $`N \ge 1` there is $`R` such that on every open set
$`\Lambda` of spectral parameters with $`\operatorname{Re} z \le c \|z\|` and $`R \le \|z\|` there
are a symbol $`a` elliptic with parameter, equal to $`p - z` near the support of $`\psi`, and
symbols $`T(z)` of order $`-N` vanishing outside the support of $`\psi`, with seminorms bounded
uniformly in $`z \in \Lambda`, such that for every smooth $`u` on $`M`

$`(P - z) ((\psi \cdot \operatorname{Op}(B_n(z)) (\varphi \cdot (u \circ e^{-1}))) \circ e) = (\varphi \circ e) u + (\operatorname{Op}(T(z)) (\psi \cdot (u \circ e^{-1}))) \circ e`,

where $`B_n(z)` is the truncated right parametrix of $`a`
({name}`TauCeti.ParameterSymbol.rightParametrix`) and functions on the chart target are pulled back
through $`\theta` and extended by $`0` ({name}`OpenPartialHomeomorph.complexCutoffPullback`).

*On a compact manifold*
({forward}`TauCeti.exists_complexifyLinearMap_sum_rightParametrix_sub_smul_eq_add`). For finitely
many charts $`e_i` and cutoffs $`\varphi_i` whose readings $`\varphi_i \circ e_i` on $`M` add up to
$`1`, the sum over $`i` of these local parametrices is a right parametrix of $`P - z`:

$`(P - z) \left(\sum_i (\psi_i \cdot \operatorname{Op}(B_{n,i}(z)) (\varphi_i \cdot (u \circ e_i^{-1}))) \circ e_i\right)`
$`= u + \sum_i (\operatorname{Op}(T_i(z)) (\psi_i \cdot (u \circ e_i^{-1}))) \circ e_i` (functions
on the chart targets pulled back through cutoffs $`\theta_i` as above),

and the remainder gains $`N` orders uniformly in $`z`: for every real $`r` there is $`C` with
$`\left\|\sum_i (\operatorname{Op}(T_i(z)) (\psi_i \cdot (u \circ e_i^{-1}))) \circ e_i\right\|_{H^{r + N}(M)} \le C \|u\|_{H^r(M)}`
for all $`z \in \Lambda` and all smooth $`u`, in the norms of the chart readings through the
$`\varphi_i` ({name}`TauCeti.chartReading`). Taking $`-1 < c < 1` and $`\Lambda` an open set of such
parameters containing the ray $`\{-t : t \ge R\}`, for $`z = -t` this is the smooth-function form of
the identity $`(A + t) B(t) = 1 + R(t)` through which approximate resolvents compute the negative
powers of a strictly positive elliptic operator
({name (scope := "TauCeti.Analysis.Pseudodifferential.Manifold.Power.Basic")}`TauCeti.IsClassicalElliptic.exists_negPow_chartSobolevRealization_eq_integral_sub`),
but only for large $`t`.

*Down to $`z = 0`.* Balakrishnan's integral runs over all $`t > 0`, and the symbol of $`P - z` is
not elliptic with parameter at $`(\xi, z) = (0, 0)`. Seeley's parametrix
({name}`TauCeti.ParameterSymbol.expansionRightParametrix` of
{name}`TauCeti.ParameterSymbol.cutoffExpansion`) avoids this by correcting the leading symbol near
the origin, but it is built for an operator of Laplace type at every position of $`\mathbb{R}^n`. In
each chart the reading of $`D` is replaced by an operator $`P'` of Laplace type on all of
$`\mathbb{R}^n` with the same symbol near the support of $`\psi`, its blend with the flat Laplacian
({name}`TauCeti.ParameterSymbol.exists_differentialSymbol_eq_smul_of_laplaceType`). Seeley's
parametrix of $`P' - z` then gives the same identities, in one chart
({forward}`TauCeti.exists_complexifyLinearMap_expansionRightParametrix_sub_smul_eq_add`) and on a
compact manifold
({forward}`TauCeti.exists_complexifyLinearMap_sum_expansionRightParametrix_sub_smul_eq_add`), on
every open set $`\Lambda` of spectral parameters in a half plane $`\operatorname{Re} z \le r_0`, for
some $`r_0 > 0` depending on $`D`. Such a $`\Lambda` can be a neighbourhood of the closed negative
real axis, so $`B(t)` is defined and the remainder gains $`N` orders uniformly in all $`t \ge 0`,
$`t = 0` included. The extension of $`B(t)` and of the remainder $`R(t)` to bounded operators on the
Sobolev scale, and the resulting description of $`A^{-\sigma}` by Balakrishnan's integral, are
{name (scope := "TauCeti.Analysis.Pseudodifferential.Manifold.ResolventParametrix.NegativePower")}`TauCeti.exists_chartSobolevExtension_comp_chartSobolevQuantization_sub_smul_eq_add`
and
{name (scope := "TauCeti.Analysis.Pseudodifferential.Manifold.ResolventParametrix.NegativePower")}`TauCeti.exists_negPow_chartSobolevRealization_eq_integral_chartSobolevQuantization_sub`
({module -checked}`TauCeti.Analysis.Pseudodifferential.Manifold.ResolventParametrix.NegativePower`).

## Main results

* {forward}`TauCeti.exists_complexifyLinearMap_rightParametrix_sub_smul_eq_add`: the right
  parametrix of $`P - z` in one chart $`e`. For cutoffs $`\varphi`, $`\psi`, $`\theta` in the chart
  with $`\psi = 1` near the support of $`\varphi`, $`\theta = 1` on that of $`\psi` and
  $`\sigma(D) < 0` over the support of $`\psi`, and for $`c < 1` and $`N \ge 1`, there is $`R` such
  that on every open set $`\Lambda` of parameters with $`\operatorname{Re} z \le c \|z\|` and
  $`R \le \|z\|` there are a symbol $`a` elliptic with parameter, equal to $`p - z` near the support
  of $`\psi`, and symbols $`T(z)` of order $`-N` vanishing outside the support of $`\psi`, with
  seminorms and Sobolev operator norms bounded uniformly in $`z \in \Lambda`, such that
  $`(P - z) ((\psi \cdot \operatorname{Op}(B_n(z)) (\varphi \cdot (u \circ e^{-1}))) \circ e) = (\varphi \circ e) u + (\operatorname{Op}(T(z)) (\psi \cdot (u \circ e^{-1}))) \circ e`
  for every smooth $`u`, where $`B_n(z)` is the truncated right parametrix of $`a`.
* {forward}`TauCeti.exists_complexifyLinearMap_sum_rightParametrix_sub_smul_eq_add`: the right
  parametrix of $`P - z` on a compact manifold, with remainder bounded $`H^r(M) \to H^{r + N}(M)`
  uniformly in $`z`.
* {forward}`TauCeti.exists_complexifyLinearMap_expansionRightParametrix_sub_smul_eq_add`,
  {forward}`TauCeti.exists_complexifyLinearMap_sum_expansionRightParametrix_sub_smul_eq_add`:
  Seeley's resolvent parametrix of $`P - z`, in one chart and on a compact manifold, with remainders
  bounded uniformly in $`z` on a neighbourhood of the closed negative real axis, $`z = 0` included.

## References

* R. T. Seeley, _Complex powers of an elliptic operator_, Proc. Sympos. Pure Math. 10 (1967),
  288–307.
* M. A. Shubin, _Pseudodifferential Operators and Spectral Theory_, second edition, Springer
  (2001), Chapter II, §9 and §11.
-/

public section

noncomputable section

open Filter Finset Set TopologicalSpace OpenPartialHomeomorph
open scoped ContDiff Manifold Topology Distributions SchwartzMap LineDeriv

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  {D : differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯
    C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯ 2}
  {e : OpenPartialHomeomorph M (CoordinateSpace n)}

/-! ### The principal part in a chart -/

section Principal

variable (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (θ : 𝓓(⟨e.target, e.open_target⟩, ℝ))

/-- The principal symbol of the chart compression of {lean}`D` by {lean}`θ` at a point of the chart
target is the real number $`-\theta(x)^2 \sigma(D)(\xi \circ de)` times the identity, read here as
the real part of its value on $`1`. -/
private theorem coefficient_principal_ofDifferentialOperator_eq_re_smul {x : CoordinateSpace n}
    (hx : x ∈ e.target) {ξ : CoordinateSpace n} (hξ : ξ ≠ 0) :
    (ClassicalSymbol.ofDifferentialOperator ℂ
        (e.chartCompressionDifferentialOperators he θ θ 2 D)).principal.coefficient (x, ξ) =
      ((((ClassicalSymbol.ofDifferentialOperator ℂ
        (e.chartCompressionDifferentialOperators he θ θ 2 D)).principal.coefficient (x, ξ)
          1).re : ℝ) : ℂ) • ContinuousLinearMap.id ℂ ℂ := by
  refine ContinuousLinearMap.ext_ring ?_
  rw [ClassicalSymbol.coefficient_principal_ofDifferentialOperator_chartCompression he θ θ D hx hξ]
  simp [Complex.I_sq]

/-- At a point of the chart target where $`\theta = 1`, the real part above is
$`-\sigma(D)(\xi \circ de)`, which is positive for a negative definite principal symbol. -/
private theorem re_coefficient_principal_ofDifferentialOperator_pos {x : CoordinateSpace n}
    (hD : ∀ ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) (e.symm x) →L[ℝ] ℝ, ξ ≠ 0 →
      smoothPrincipalSymbol 𝓘(ℝ, CoordinateSpace n) BoundarylessManifold.isInteriorPoint D ξ < 0)
    (hx : x ∈ e.target) (hθx : θ x = 1) {ξ : CoordinateSpace n} (hξ : ξ ≠ 0) :
    0 < ((ClassicalSymbol.ofDifferentialOperator ℂ
      (e.chartCompressionDifferentialOperators he θ θ 2 D)).principal.coefficient (x, ξ) 1).re := by
  rw [ClassicalSymbol.coefficient_principal_ofDifferentialOperator_chartCompression he θ θ D hx hξ]
  have he₁ : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) 1 M :=
    IsManifold.maximalAtlas_subset_of_le (by simp) he
  -- The covector `⟪ξ, ·⟫ ∘ de` at `e⁻¹ x` is nonzero, since `de` is invertible there.
  have hcov := (innerSL_comp_mvfderiv_eq_zero_iff he₁ (e.map_target hx)).not.2 hξ
  simp only [hθx, one_mul, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.id_apply, smul_eq_mul, mul_one, Complex.I_sq, neg_one_mul, Complex.neg_re,
    Complex.ofReal_re]
  exact neg_pos.2 (hD _ hcov)

/-- *A uniform lower bound for the principal symbol near a compact set.* If $`\theta = 1` on a
compact set {lean}`K` and $`\sigma(D)` is negative definite at the points $`e^{-1} x`, $`x \in K`,
there are an open set $`U \supseteq K` in the chart target and $`\mu > 0` such that the real number
$`-\theta(x)^2 \sigma(D)(\xi \circ de)`, read from the principal symbol of the chart compression of
{lean}`D` by {lean}`θ`, is at least $`\mu \|\xi\|^2` at every $`x \in U`
({name}`TauCeti.HomogeneousSymbol.exists_isOpen_mul_le_of_pos`). -/
private theorem exists_isOpen_mul_le_re_coefficient_principal {K : Set (CoordinateSpace n)}
    (hK : IsCompact K) (hKθ : ∀ x ∈ K, θ x = 1)
    (hD : ∀ x ∈ K, ∀ ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) (e.symm x) →L[ℝ] ℝ, ξ ≠ 0 →
      smoothPrincipalSymbol 𝓘(ℝ, CoordinateSpace n) BoundarylessManifold.isInteriorPoint D ξ < 0) :
    ∃ U : Set (CoordinateSpace n), IsOpen U ∧ K ⊆ U ∧ U ⊆ e.target ∧ ∃ μ : ℝ, 0 < μ ∧
      ∀ x ∈ U, ∀ ξ, ξ ≠ 0 → μ * ‖ξ‖ ^ 2 ≤ ((ClassicalSymbol.ofDifferentialOperator ℂ
        (e.chartCompressionDifferentialOperators he θ θ 2 D)).principal.coefficient (x, ξ)
          1).re := by
  have hKt : K ⊆ e.target := fun x hx ↦
    θ.tsupport_subset (subset_tsupport _ (by simp [hKθ x hx]))
  obtain ⟨U, hU, hKU, μ, hμ, hμU⟩ := (ClassicalSymbol.ofDifferentialOperator ℂ
    (e.chartCompressionDifferentialOperators he θ θ 2 D)).principal.exists_isOpen_mul_le_of_pos
      (Complex.reCLM.comp ((ContinuousLinearMap.apply ℂ ℂ (1 : ℂ)).restrictScalars ℝ)) hK
      fun x hx ξ hξ ↦ re_coefficient_principal_ofDifferentialOperator_pos he θ (hD x hx) (hKt hx)
        (hKθ x hx) hξ
  refine ⟨U ∩ e.target, hU.inter e.open_target, subset_inter hKU hKt, inter_subset_right, μ,
    hμ, fun x hx ξ hξ ↦ ?_⟩
  simpa using hμU x hx.1 ξ hξ

/-- *The principal part of {lean}`D` in a chart is uniformly positive definite near a compact set.*
Write the symbol of the chart compression of {lean}`D` by {lean}`θ` as the differential symbol of
the coordinate expression $`\sum_{|\alpha| \le 2} c_\alpha \partial^\alpha`
({name}`TauCeti.ClassicalSymbol.ofDifferentialOperator_eq_ofDifferentialSymbol`). If $`\theta = 1`
on a compact set {lean}`K` and $`\sigma(D)` is negative definite at the points $`e^{-1} x`,
$`x \in K`, there are an open set $`U \supseteq K` and $`\mu > 0` such that at every $`x \in U` the
symbol of the summands of order $`2` is $`q \cdot id` for a real $`q \ge \mu \|\xi\|^2`. This is the
hypothesis of the local right parametrix of an operator of Laplace type minus a spectral parameter
({name}`TauCeti.ParameterSymbol.exists_quantizeSchwartzValue_rightParametrix_eq_add_of_laplaceType`).
-/
private theorem exists_isOpen_differentialSymbol_eq_smul_chartCompression
    {K : Set (CoordinateSpace n)} (hK : IsCompact K) (hKθ : ∀ x ∈ K, θ x = 1)
    (hD : ∀ x ∈ K, ∀ ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) (e.symm x) →L[ℝ] ℝ, ξ ≠ 0 →
      smoothPrincipalSymbol 𝓘(ℝ, CoordinateSpace n) BoundarylessManifold.isInteriorPoint D ξ < 0) :
    ∃ U : Set (CoordinateSpace n), IsOpen U ∧ K ⊆ U ∧ ∃ μ : ℝ, 0 < μ ∧ ∀ x ∈ U, ∀ ξ,
      ∃ q : ℝ, μ * ‖ξ‖ ^ 2 ≤ q ∧
        differentialSymbol {α ∈ ClassicalSymbol.coordinateIndices n 2 | ∑ i, α i = 2}
          ClassicalSymbol.coordinateWord (ClassicalSymbol.coordinateCoeffMap ℂ
            (e.chartCompressionDifferentialOperators he θ θ 2 D)) (x, ξ) =
          (q : ℂ) • ContinuousLinearMap.id ℂ ℂ := by
  obtain ⟨U, hU, hKU, hUt, μ, hμ, hμU⟩ :=
    exists_isOpen_mul_le_re_coefficient_principal he θ hK hKθ hD
  refine ⟨U, hU, hKU, μ, hμ, fun x hx ξ ↦ ?_⟩
  rcases eq_or_ne ξ 0 with rfl | hξ
  · -- At `ξ = 0` the summands of order `2` vanish.
    refine ⟨0, by simp, ?_⟩
    have h0 := differentialSymbol_smul_snd
      {α ∈ ClassicalSymbol.coordinateIndices n 2 | ∑ i, α i = 2} ClassicalSymbol.coordinateWord
      (ClassicalSymbol.coordinateCoeffMap ℂ (e.chartCompressionDifferentialOperators he θ θ 2 D))
      (d := 2) (fun α hα ↦ (mem_filter.1 hα).2) x 0 0
    rw [Complex.ofReal_zero, zero_smul ℂ (ContinuousLinearMap.id ℂ ℂ)]
    simpa using h0
  -- Elsewhere they make up the principal symbol.
  rw [← ClassicalSymbol.coefficient_principal_ofDifferentialOperator_eq_differentialSymbol _ hξ]
  exact ⟨_, hμU x hx ξ hξ, coefficient_principal_ofDifferentialOperator_eq_re_smul he θ (hUt hx) hξ⟩

end Principal

/-! ### The right parametrix in one chart -/

/-- *Pulling a local identity back to {lean}`M`.* Let {lean}`w` be a Schwartz function supported in
the support of {lean}`ψ`, and suppose that in the chart
$`(P - z) w = \varphi \cdot (u \circ e^{-1}) + r` as functions on $`\mathbb{R}^n`, with $`P` read
through the symbol of its chart compression by {lean}`θ`. Since $`\psi = 1` on the support of
{lean}`φ` and $`\theta = 1` on that of {lean}`ψ`, pulling back through {lean}`θ` gives
$`(P - z) ((\theta w) \circ e) = (\varphi \circ e) u + (\theta r) \circ e` on {lean}`M`. -/
private theorem complexifyLinearMap_complexCutoffPullback_sub_smul_eq_add
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {φ ψ θ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} (hψφ : ∀ x ∈ tsupport φ, ψ x = 1)
    (hθψ : ∀ x ∈ tsupport ψ, θ x = 1) {w : 𝓢(CoordinateSpace n, ℂ)}
    (hwψ : tsupport w ⊆ tsupport ψ) {z : ℂ} {r : CoordinateSpace n → ℂ} (hr : ContDiff ℝ ∞ r)
    {u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hloc : ∀ x, quantizeSchwartzValue (ClassicalSymbol.ofDifferentialOperator ℂ
      (e.chartCompressionDifferentialOperators he θ θ 2 D)).toSymbol.coefficient w x - z • w x =
        e.cutoffPushforwardSchwartz he φ u x + r x) :
    ContMDiffMap.complexifyLinearMap D.val
        (e.complexCutoffPullback he θ (ContMDiffMap.ofContDiff w (w.smooth ⊤))) -
      z • e.complexCutoffPullback he θ (ContMDiffMap.ofContDiff w (w.smooth ⊤)) =
        e.complexCutoffPullback he φ 1 * u +
          e.complexCutoffPullback he θ (ContMDiffMap.ofContDiff r hr) := by
  rw [complexifyLinearMap_complexCutoffPullback_eq_quantizeSchwartzValue he D
    fun y hy ↦ hθψ y (hwψ hy)]
  ext p
  by_cases hp : p ∈ e.source
  · simp only [ContMDiffMap.coe_sub, ContMDiffMap.coe_add, ContMDiffMap.coe_mul,
      ContMDiffMap.complex_smul_apply, Pi.sub_apply, Pi.add_apply, Pi.mul_apply,
      complexCutoffPullback_apply_of_mem he _ _ hp, ContMDiffMap.coe_ofContDiff,
      ContMDiffMap.coe_one, Pi.one_apply]
    rw [mul_smul_comm, ← smul_eq_mul z, ← smul_sub, hloc (e p), smul_add]
    congr 1
    -- `θ · φ · (u ∘ e⁻¹) = φ · (u ∘ e⁻¹)`, since `θ = 1` on the support of `φ`.
    simp only [cutoffPushforwardSchwartz_apply, e.left_inv hp, smul_smul]
    by_cases hφp : φ (e p) = 0
    · simp [hφp]
    · have hpψ : e p ∈ tsupport ψ := subset_tsupport _ fun h ↦ by
        simp [hψφ _ (subset_tsupport _ hφp)] at h
      rw [hθψ _ hpψ, one_mul, Complex.real_smul, smul_one_mul, Complex.real_smul]
  · simp [complexCutoffPullback_apply_of_notMem he _ _ hp]

/-- *A local parametrix identity in a chart, pulled back to {lean}`M`.* Let {lean}`B` be a
parameter-dependent symbol, $`z \in \Lambda`, and {lean}`φ`, {lean}`ψ`, {lean}`θ` cutoffs in the
chart target with $`\psi = 1` near the support of {lean}`φ` and $`\theta = 1` on that of {lean}`ψ`.
Suppose that for every Schwartz function {lean}`u` on $`\mathbb{R}^n` the function
$`w = \psi \cdot \operatorname{Op}(B(z)) (\varphi \cdot u)` satisfies
$`(P - z) w = \varphi \cdot u + \operatorname{Op}(T) u`, with $`P` read through the coordinate
expression of its chart compression by {lean}`θ`. Then for every smooth {lean}`u` on {lean}`M`, with
$`g` the pullback through {lean}`θ` of
$`\psi \cdot \operatorname{Op}(B(z)) (\varphi \cdot (u \circ e^{-1}))`,

$`P g - z g = (\varphi \circ e) u + (\theta \cdot \operatorname{Op}(T) (\psi \cdot (u \circ e^{-1}))) \circ e`.
-/
private theorem complexifyLinearMap_complexCutoffPullback_quantizeSchwartzValue_sub_smul_eq_add
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {φ ψ θ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} (hφψ : ∀ᶠ x in 𝓝ˢ (tsupport φ), ψ x = 1)
    (hθψ : ∀ x ∈ tsupport ψ, θ x = 1) {Λ : Opens ℂ} {m m' : ℝ} (B : ParameterSymbol n Λ ℂ ℂ m)
    (T : Symbol n ℂ ℂ m') {z : ℂ} (hz : z ∈ Λ)
    (hT : ∀ u f w : 𝓢(CoordinateSpace n, ℂ), (∀ x, f x = φ x • u x) →
      ⇑w = quantizeSchwartzValue (((ParameterSymbol.ofSpatial
        (fun x ↦ ψ x • ContinuousLinearMap.id ℂ ℂ) (ψ.contDiff.smul contDiff_const)).comp
          B).toSymbol z).coefficient f →
      ∀ x, ∑ α ∈ ClassicalSymbol.coordinateIndices n 2, ClassicalSymbol.coordinateCoeffMap ℂ
          (e.chartCompressionDifferentialOperators he θ θ 2 D) α x
            (∂^{ClassicalSymbol.coordinateWord α} w x) - z • w x =
        f x + quantizeSchwartzValue T.coefficient u x)
    (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    ContMDiffMap.complexifyLinearMap D.val (e.complexCutoffPullback he θ
        (ContMDiffMap.ofContDiff (quantizeSchwartzValue
          (((ParameterSymbol.ofSpatial (fun x ↦ ψ x • ContinuousLinearMap.id ℂ ℂ)
            (ψ.contDiff.smul contDiff_const)).comp B).toSymbol z).coefficient
              (e.cutoffPushforwardSchwartz he φ u))
          (Symbol.contDiff_quantizeSchwartzValue _ _))) -
      z • e.complexCutoffPullback he θ (ContMDiffMap.ofContDiff (quantizeSchwartzValue
          (((ParameterSymbol.ofSpatial (fun x ↦ ψ x • ContinuousLinearMap.id ℂ ℂ)
            (ψ.contDiff.smul contDiff_const)).comp B).toSymbol z).coefficient
              (e.cutoffPushforwardSchwartz he φ u))
          (Symbol.contDiff_quantizeSchwartzValue _ _)) =
      e.complexCutoffPullback he φ 1 * u + e.complexCutoffPullback he θ
        (ContMDiffMap.ofContDiff (quantizeSchwartzValue T.coefficient
          (e.cutoffPushforwardSchwartz he ψ u)) (Symbol.contDiff_quantizeSchwartzValue _ _)) := by
  have hψφ : ∀ x ∈ tsupport φ, ψ x = 1 := fun x hx ↦ hφψ.self_of_nhdsSet x hx
  -- The output `w = ψ · Op(B(z)) f` of the local parametrix, as a Schwartz function.
  set f := e.cutoffPushforwardSchwartz he φ u
  set Q := ((ParameterSymbol.ofSpatial (fun x ↦ ψ x • ContinuousLinearMap.id ℂ ℂ)
    (ψ.contDiff.smul contDiff_const)).comp B).toSymbol z
  have hQ : Q.HasCompactSpatialSupport :=
    ParameterSymbol.hasCompactSpatialSupport_toSymbol _ z ψ.hasCompactSupport.isCompact
      fun y hy ξ ↦ by simp [hz, image_eq_zero_of_notMem_tsupport hy]
  set w := (hQ.hasCompactSupport_quantizeSchwartzValue f).toSchwartzMap
    (Q.contDiff_quantizeSchwartzValue f)
  have hw : ⇑w = quantizeSchwartzValue Q.coefficient f :=
    funext fun y ↦ HasCompactSupport.toSchwartzMap_toFun _ _ y
  have hwψ : tsupport w ⊆ tsupport ψ :=
    ParameterSymbol.tsupport_subset_of_eq_quantizeSchwartzValue_ofSpatial_comp ψ.contDiff _ z hw
  have hgw : ContMDiffMap.ofContDiff (quantizeSchwartzValue Q.coefficient f)
      (Symbol.contDiff_quantizeSchwartzValue _ _) = ContMDiffMap.ofContDiff w (w.smooth ⊤) := by
    ext y
    simp [hw]
  -- The local identity `(P - z) w = f + Op(T) (ψ · (u ∘ e⁻¹))` in the chart.
  have hloc := hT (e.cutoffPushforwardSchwartz he ψ u) f w (fun y ↦ by
    simp only [f, cutoffPushforwardSchwartz_apply, smul_smul]
    by_cases hy : φ y = 0
    · simp [hy]
    · rw [hψφ y (subset_tsupport _ hy), mul_one]) hw
  rw [hgw]
  exact complexifyLinearMap_complexCutoffPullback_sub_smul_eq_add he hψφ hθψ hwψ _ fun x ↦ by
    rw [ClassicalSymbol.quantizeSchwartzValue_ofDifferentialOperator_eq_sum, hloc x]

/-- *The right parametrix of $`P - z` in a chart.* Let {lean}`D` be a real differential operator of
order at most $`2` on {lean}`M` and $`P` its complexification. Let {lean}`e` be a chart and
{lean}`φ`, {lean}`ψ`, {lean}`θ` cutoffs in its target, with $`\psi = 1` near the support of
{lean}`φ` and $`\theta = 1` on the support of {lean}`ψ`, such that the geometric principal symbol of
{lean}`D` is negative definite at the points of $`e^{-1}(\operatorname{supp}(\psi))`, and let
$`c < 1` and $`N \ge 1`. There is $`R` such that on every open set $`\Lambda` of spectral parameters
with $`\operatorname{Re} z \le c \|z\|` and $`R \le \|z\|` there are a symbol $`a` elliptic with
parameter, equal near the support of {lean}`ψ` to $`p - z` for the symbol $`p` of the chart
compression of {lean}`D` by {lean}`θ`, and symbols $`T(z)` of order $`-N`, vanishing outside the
support of {lean}`ψ`, with seminorms and operator norms $`H^r \to H^{r + N}` bounded uniformly in
$`z \in \Lambda`, such that for every $`z \in \Lambda` and every smooth $`u` on {lean}`M`, with $`g`
the pullback through {lean}`θ` of
$`\psi \cdot \operatorname{Op}(B_n(z)) (\varphi \cdot (u \circ e^{-1}))`,

$`P g - z g = (\varphi \circ e) u + (\theta \cdot \operatorname{Op}(T(z)) (\psi \cdot (u \circ e^{-1}))) \circ e`,

where $`B_n(z)` is the truncated right parametrix of $`a`
({name}`TauCeti.ParameterSymbol.rightParametrix`) and functions on the chart target are pulled back
through {lean}`θ` and extended by $`0`. -/
theorem exists_complexifyLinearMap_rightParametrix_sub_smul_eq_add
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {φ ψ θ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} (hφψ : ∀ᶠ x in 𝓝ˢ (tsupport φ), ψ x = 1)
    (hθψ : ∀ x ∈ tsupport ψ, θ x = 1)
    (hD : ∀ x ∈ tsupport ψ, ∀ ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) (e.symm x) →L[ℝ] ℝ,
      ξ ≠ 0 → smoothPrincipalSymbol 𝓘(ℝ, CoordinateSpace n) BoundarylessManifold.isInteriorPoint D
        ξ < 0)
    {c : ℝ} (hc : c < 1) {N : ℕ} (hN : N ≠ 0) :
    ∃ R : ℝ, ∀ Λ : Opens ℂ, (∀ z ∈ Λ, z.re ≤ c * ‖z‖ ∧ R ≤ ‖z‖) →
      ∃ (a : ParameterSymbol n Λ ℂ ℂ 2) (ha : a.IsElliptic) (T : ℂ → Symbol n ℂ ℂ (-N)),
        (∀ᶠ x in 𝓝ˢ (tsupport ψ), ∀ ξ, ∀ z ∈ Λ, a.coefficient ((x, ξ), z) =
          (ClassicalSymbol.ofDifferentialOperator ℂ
            (e.chartCompressionDifferentialOperators he θ θ 2 D)).toSymbol.coefficient (x, ξ) -
              z • ContinuousLinearMap.id ℂ ℂ) ∧
        (∀ z ∈ Λ, ∀ x ∉ tsupport ψ, ∀ ξ, (T z).coefficient (x, ξ) = 0) ∧
        (∀ K α β, BddAbove (Set.range fun z : Λ ↦ Symbol.seminorm K α β (T z))) ∧
        (∀ r : ℝ, ∃ C, ∀ z ∈ Λ, ∀ hT : (T z).HasCompactSpatialSupport,
          ‖(T z).quantizeSobolev hT r‖ ≤ C) ∧
        ∀ z ∈ Λ, ∀ u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯,
          ContMDiffMap.complexifyLinearMap D.val (e.complexCutoffPullback he θ
            (ContMDiffMap.ofContDiff (quantizeSchwartzValue
              (((ParameterSymbol.ofSpatial (fun x ↦ ψ x • ContinuousLinearMap.id ℂ ℂ)
                (ψ.contDiff.smul contDiff_const)).comp (a.rightParametrix ha N)).toSymbol
                  z).coefficient (e.cutoffPushforwardSchwartz he φ u))
              (Symbol.contDiff_quantizeSchwartzValue _ _))) -
            z • e.complexCutoffPullback he θ
              (ContMDiffMap.ofContDiff (quantizeSchwartzValue
                (((ParameterSymbol.ofSpatial (fun x ↦ ψ x • ContinuousLinearMap.id ℂ ℂ)
                  (ψ.contDiff.smul contDiff_const)).comp (a.rightParametrix ha N)).toSymbol
                    z).coefficient (e.cutoffPushforwardSchwartz he φ u))
                (Symbol.contDiff_quantizeSchwartzValue _ _)) =
            e.complexCutoffPullback he φ 1 * u + e.complexCutoffPullback he θ
              (ContMDiffMap.ofContDiff (quantizeSchwartzValue (T z).coefficient
                (e.cutoffPushforwardSchwartz he ψ u))
              (Symbol.contDiff_quantizeSchwartzValue _ _)) := by
  obtain ⟨U, hU, hψU, μ, hμ, hprin⟩ := exists_isOpen_differentialSymbol_eq_smul_chartCompression
    he θ ψ.hasCompactSupport.isCompact hθψ hD
  obtain ⟨R, hR⟩ :=
    ParameterSymbol.exists_norm_quantizeSobolev_le_and_rightParametrix_eq_add_of_laplaceType
      (ClassicalSymbol.coordinateIndices n 2) ClassicalSymbol.coordinateWord
      (ClassicalSymbol.coordinateCoeffMap ℂ (e.chartCompressionDifferentialOperators he θ θ 2 D))
      (fun α _ ↦ ClassicalSymbol.contDiff_coordinateCoeffMap ℂ _ α)
      (fun α hα ↦ (ClassicalSymbol.mem_coordinateIndices (α := α)).1 hα) hU hμ hc hprin
      φ.contDiff φ.hasCompactSupport ψ.contDiff ψ.hasCompactSupport hψU hφψ hN
  refine ⟨R, fun Λ hΛ ↦ ?_⟩
  obtain ⟨a, ha, T, haeq, hTψ, hTb, hTs, hT⟩ := hR Λ hΛ
  refine ⟨a, ha, T, ?_, hTψ, hTb, hTs, fun z hz u ↦
    complexifyLinearMap_complexCutoffPullback_quantizeSchwartzValue_sub_smul_eq_add he hφψ hθψ _
      (T z) hz (hT z hz) u⟩
  filter_upwards [haeq] with x hx ξ z hz
  rw [hx ξ z hz, ClassicalSymbol.coefficient_toSymbol_ofDifferentialOperator_eq_differentialSymbol]

/-! ### The right parametrix on a compact manifold -/

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] in
/-- *The remainders of local parametrices, summed over charts.* Let $`\varphi_i` be cutoffs in
charts $`e_i` whose readings $`\varphi_i \circ e_i` add up to $`1`, and $`T_i(z)` symbols of order
$`-N` vanishing outside the supports of cutoffs $`\psi_i`, with operator norms $`H^r \to H^{r + N}`
bounded uniformly in $`z \in \Lambda`. Then the sum over $`i` of the pullbacks through cutoffs
$`\theta_i` of $`\operatorname{Op}(T_i(z)) (\psi_i \cdot (u \circ e_i^{-1}))` gains {lean}`N` orders
uniformly in $`z \in \Lambda`, in the chart Sobolev norms defined by the $`\varphi_i`. -/
private theorem exists_norm_chartReading_sum_complexCutoffPullback_quantizeSchwartzValue_le
    {ι : Type*} [Fintype ι] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {φ ψ θ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}
    (hφ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (φ i) 1 x = 1) {Λ : Opens ℂ} {N : ℕ}
    (T : ι → ℂ → Symbol n ℂ ℂ (-N))
    (hTψ : ∀ i, ∀ z ∈ Λ, ∀ x ∉ tsupport (ψ i), ∀ ξ, (T i z).coefficient (x, ξ) = 0)
    (hTs : ∀ i, ∀ r : ℝ, ∃ C, ∀ z ∈ Λ, ∀ hT : (T i z).HasCompactSpatialSupport,
      ‖(T i z).quantizeSobolev hT r‖ ≤ C) (r : ℝ) :
    ∃ C, ∀ z ∈ Λ, ∀ u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯,
      ‖chartReading he φ (r + N) (∑ i, (e i).complexCutoffPullback (he i) (θ i)
        (ContMDiffMap.ofContDiff (quantizeSchwartzValue (T i z).coefficient
          ((e i).cutoffPushforwardSchwartz (he i) (ψ i) u))
          (Symbol.contDiff_quantizeSchwartzValue _ _)))‖ ≤ C * ‖chartReading he φ r u‖ := by
  -- Sum the chart bounds, with the uniform bounds on `‖Op(Tᵢ(z))‖`.
  choose C hC0 hC using fun i ↦
    exists_norm_chartReading_complexCutoffPullback_quantizeSchwartzValue_le he hφ (he i) (ψ i)
      (θ i) (m := -N) r
  choose B hB using fun i ↦ hTs i r
  refine ⟨∑ i, C i * |B i|, fun z hz u ↦ ?_⟩
  have hTc (i : ι) : (T i z).HasCompactSpatialSupport :=
    Symbol.hasCompactSpatialSupport_iff.2 ⟨_, (ψ i).hasCompactSupport.isCompact, hTψ i z hz⟩
  rw [map_sum, sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ ↦ ?_)
  have hCi := hC i (T i z) (hTc i) u
  conv at hCi => lhs; rw [sub_neg_eq_add]
  refine hCi.trans ?_
  gcongr
  · exact hC0 i
  · exact (hB i z hz (hTc i)).trans (le_abs_self _)

/-- *The right parametrix of $`P - z` on a compact manifold.* Let {lean}`D` be a real differential
operator of order at most $`2` on {lean}`M` whose geometric principal symbol is negative definite,
and $`P` its complexification. Let $`\varphi_i` be finitely many cutoffs in charts $`e_i` whose
readings $`\varphi_i \circ e_i` on {lean}`M` add up to $`1`, which forces {lean}`M` to be compact,
and let $`\psi_i`, $`\theta_i` be cutoffs in the same charts with $`\psi_i = 1` near the support of
$`\varphi_i` and $`\theta_i = 1` on the support of $`\psi_i`. For $`c < 1` and $`N \ge 1` there is
$`R` such that on every open set $`\Lambda` of spectral parameters with
$`\operatorname{Re} z \le c \|z\|` and $`R \le \|z\|` the local right parametrices of
{name}`TauCeti.exists_complexifyLinearMap_rightParametrix_sub_smul_eq_add` add up to a right
parametrix of $`P - z`: with $`g_i` the pullback through $`\theta_i` of
$`\psi_i \cdot \operatorname{Op}(B_{n,i}(z)) (\varphi_i \cdot (u \circ e_i^{-1}))`,

$`(P - z) \left(\sum_i g_i\right) = u + \sum_i (\theta_i \cdot \operatorname{Op}(T_i(z)) (\psi_i \cdot (u \circ e_i^{-1}))) \circ e_i`

for every $`z \in \Lambda` and every smooth $`u`. The remainder gains {lean}`N` orders uniformly in
$`z`: for every real $`r` there is $`C` with
$`\left\|\sum_i (\theta_i \cdot \operatorname{Op}(T_i(z)) (\psi_i \cdot (u \circ e_i^{-1}))) \circ e_i\right\| \le C \|u\|`
for all $`z \in \Lambda` and all smooth $`u`, in the chart Sobolev norms of orders $`r + N` and $`r`
defined by the $`\varphi_i`. -/
theorem exists_complexifyLinearMap_sum_rightParametrix_sub_smul_eq_add
    (hD : ∀ (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ), ξ ≠ 0 →
      smoothPrincipalSymbol 𝓘(ℝ, CoordinateSpace n) BoundarylessManifold.isInteriorPoint D ξ < 0)
    {ι : Type*} [Fintype ι] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {φ ψ θ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}
    (hφ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (φ i) 1 x = 1)
    (hφψ : ∀ i, ∀ᶠ x in 𝓝ˢ (tsupport (φ i)), ψ i x = 1)
    (hθψ : ∀ i, ∀ x ∈ tsupport (ψ i), θ i x = 1) {c : ℝ} (hc : c < 1) {N : ℕ}
    (hN : N ≠ 0) :
    ∃ R : ℝ, ∀ Λ : Opens ℂ, (∀ z ∈ Λ, z.re ≤ c * ‖z‖ ∧ R ≤ ‖z‖) →
      ∃ (a : ι → ParameterSymbol n Λ ℂ ℂ 2) (ha : ∀ i, (a i).IsElliptic)
        (T : ι → ℂ → Symbol n ℂ ℂ (-N)),
        (∀ i, ∀ᶠ x in 𝓝ˢ (tsupport (ψ i)), ∀ ξ, ∀ z ∈ Λ, (a i).coefficient ((x, ξ), z) =
          (ClassicalSymbol.ofDifferentialOperator ℂ ((e i).chartCompressionDifferentialOperators
            (he i) (θ i) (θ i) 2 D)).toSymbol.coefficient (x, ξ) - z • ContinuousLinearMap.id ℂ ℂ) ∧
        (∀ i, ∀ z ∈ Λ, ∀ x ∉ tsupport (ψ i), ∀ ξ, (T i z).coefficient (x, ξ) = 0) ∧
        (∀ i K α β, BddAbove (Set.range fun z : Λ ↦ Symbol.seminorm K α β (T i z))) ∧
        (∀ r : ℝ, ∃ C, ∀ z ∈ Λ, ∀ u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯,
          ‖chartReading he φ (r + N) (∑ i, (e i).complexCutoffPullback (he i) (θ i)
            (ContMDiffMap.ofContDiff (quantizeSchwartzValue (T i z).coefficient
              ((e i).cutoffPushforwardSchwartz (he i) (ψ i) u))
              (Symbol.contDiff_quantizeSchwartzValue _ _)))‖ ≤ C * ‖chartReading he φ r u‖) ∧
        ∀ z ∈ Λ, ∀ u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯,
          ContMDiffMap.complexifyLinearMap D.val (∑ i, (e i).complexCutoffPullback (he i) (θ i)
            (ContMDiffMap.ofContDiff (quantizeSchwartzValue
              (((ParameterSymbol.ofSpatial (fun x ↦ ψ i x • ContinuousLinearMap.id ℂ ℂ)
                ((ψ i).contDiff.smul contDiff_const)).comp
                  ((a i).rightParametrix (ha i) N)).toSymbol z).coefficient
                ((e i).cutoffPushforwardSchwartz (he i) (φ i) u))
              (Symbol.contDiff_quantizeSchwartzValue _ _))) -
            z • ∑ i, (e i).complexCutoffPullback (he i) (θ i)
              (ContMDiffMap.ofContDiff (quantizeSchwartzValue
                (((ParameterSymbol.ofSpatial (fun x ↦ ψ i x • ContinuousLinearMap.id ℂ ℂ)
                  ((ψ i).contDiff.smul contDiff_const)).comp
                    ((a i).rightParametrix (ha i) N)).toSymbol z).coefficient
                  ((e i).cutoffPushforwardSchwartz (he i) (φ i) u))
                (Symbol.contDiff_quantizeSchwartzValue _ _)) =
            u + ∑ i, (e i).complexCutoffPullback (he i) (θ i)
              (ContMDiffMap.ofContDiff (quantizeSchwartzValue (T i z).coefficient
                ((e i).cutoffPushforwardSchwartz (he i) (ψ i) u))
                (Symbol.contDiff_quantizeSchwartzValue _ _)) := by
  choose R hR using fun i ↦ exists_complexifyLinearMap_rightParametrix_sub_smul_eq_add (he i)
    (hφψ i) (hθψ i) (fun x _ ↦ hD _) hc hN
  refine ⟨∑ i, |R i|, fun Λ hΛ ↦ ?_⟩
  have hRi (i : ι) : ∀ z ∈ Λ, z.re ≤ c * ‖z‖ ∧ R i ≤ ‖z‖ := fun z hz ↦
    ⟨(hΛ z hz).1, ((le_abs_self _).trans (single_le_sum (fun j _ ↦ abs_nonneg (R j))
      (mem_univ i))).trans (hΛ z hz).2⟩
  choose a ha T haeq hTψ hTb hTs hT using fun i ↦ hR i Λ (hRi i)
  refine ⟨a, ha, T, haeq, hTψ, hTb,
    exists_norm_chartReading_sum_complexCutoffPullback_quantizeSchwartzValue_le he hφ T hTψ hTs,
    fun z hz u ↦ ?_⟩
  -- Sum the identities of the charts; the `φᵢ ∘ eᵢ` add up to `1`.
  have hsum := sum_complexCutoffPullback_one_eq_one he φ hφ
  rw [map_sum, smul_sum, ← sum_sub_distrib]
  simp_rw [hT _ z hz u]
  rw [sum_add_distrib, ← sum_mul, hsum, one_mul]

/-! ### Seeley's resolvent parametrix, uniformly down to $`z = 0` -/

open ParameterSymbol in
/-- *Seeley's resolvent parametrix of $`P - z` in a chart.* Let {lean}`D` be a real differential
operator of order at most $`2` on {lean}`M` and $`P` its complexification. Let {lean}`e` be a chart
and {lean}`φ`, {lean}`ψ`, {lean}`θ` cutoffs in its target, with $`\psi = 1` near the support of
{lean}`φ` and $`\theta = 1` on the support of {lean}`ψ`, such that the geometric principal symbol of
{lean}`D` is negative definite at the points of $`e^{-1}(\operatorname{supp}(\psi))`. Then there are
$`\mu > 0` and a differential operator
$`P' = \sum_{\alpha \in s'} b'_\alpha(x) \partial^{v'_\alpha}` of order at most $`2` on
$`\mathbb{R}^n`, of Laplace type at every position with principal symbol $`q(x, \xi) \cdot id`,
$`q(x, \xi) \ge \mu \|\xi\|^2`, whose symbol near the support of {lean}`ψ` is the symbol $`p` of the
chart compression of {lean}`D` by {lean}`θ`, with the following property. On every open set
$`\Lambda` of spectral parameters in a half plane $`\operatorname{Re} z \le r_0` with $`8 r_0 \le 1`
and $`4 r_0 \le \mu`, which for $`r_0 > 0` is a neighbourhood of the closed negative real axis, the
leading term of the cut-off expansion of $`P' - z` is elliptic with parameter, and for every
$`N \ge 1` there are symbols $`T(z)` of order $`-N`, vanishing outside the support of {lean}`ψ`,
with seminorms and operator norms $`H^r \to H^{r + N}` bounded uniformly in $`z \in \Lambda`, such
that for every $`z \in \Lambda` and every smooth $`u` on {lean}`M`, with $`g` the pullback through
{lean}`θ` of $`\psi \cdot \operatorname{Op}(B_n(z)) (\varphi \cdot (u \circ e^{-1}))`,

$`P g - z g = (\varphi \circ e) u + (\theta \cdot \operatorname{Op}(T(z)) (\psi \cdot (u \circ e^{-1}))) \circ e`,

where $`B_n(z)` is the sum of the first $`N` terms of Seeley's parametrix of $`P' - z`
({name}`TauCeti.ParameterSymbol.expansionRightParametrix` of
{name}`TauCeti.ParameterSymbol.cutoffExpansion`). Unlike
{name}`TauCeti.exists_complexifyLinearMap_rightParametrix_sub_smul_eq_add`, which needs $`\|z\|`
large, this holds uniformly down to $`z = 0`. -/
theorem exists_complexifyLinearMap_expansionRightParametrix_sub_smul_eq_add
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {φ ψ θ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} (hφψ : ∀ᶠ x in 𝓝ˢ (tsupport φ), ψ x = 1)
    (hθψ : ∀ x ∈ tsupport ψ, θ x = 1)
    (hD : ∀ x ∈ tsupport ψ, ∀ ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) (e.symm x) →L[ℝ] ℝ,
      ξ ≠ 0 → smoothPrincipalSymbol 𝓘(ℝ, CoordinateSpace n) BoundarylessManifold.isInteriorPoint D
        ξ < 0) :
    ∃ μ : ℝ, 0 < μ ∧ ∃ (k' : (Fin n → ℕ) ⊕ Fin n → ℕ) (s' : Finset ((Fin n → ℕ) ⊕ Fin n))
      (v' : ∀ α, Fin (k' α) → CoordinateSpace n)
      (b' : (Fin n → ℕ) ⊕ Fin n → CoordinateSpace n → ℂ →L[ℂ] ℂ)
      (hb' : ∀ α ∈ s', ContDiff ℝ ∞ (b' α)) (hk' : ∀ α ∈ s', k' α ≤ 2)
      (q : CoordinateSpace n × CoordinateSpace n → ℝ),
      (∀ x ξ, μ * ‖ξ‖ ^ 2 ≤ q (x, ξ)) ∧
      (∀ x ξ, differentialSymbol {α ∈ s' | k' α = 2} v' b' (x, ξ) =
        (q (x, ξ) : ℂ) • ContinuousLinearMap.id ℂ ℂ) ∧
      (∀ᶠ x in 𝓝ˢ (tsupport ψ), ∀ ξ, differentialSymbol s' v' b' (x, ξ) =
        (ClassicalSymbol.ofDifferentialOperator ℂ
          (e.chartCompressionDifferentialOperators he θ θ 2 D)).toSymbol.coefficient (x, ξ)) ∧
      ∀ {r₀ : ℝ}, 8 * r₀ ≤ 1 → 4 * r₀ ≤ μ → ∀ Λ : Opens ℂ, (∀ z ∈ Λ, z.re ≤ r₀) →
        ∃ he' : (ParameterSymbol.cutoffExpansion (Λ := Λ) s' v' b' hb' hk' 0).IsElliptic,
          ∀ {N : ℕ}, N ≠ 0 → ∃ T : ℂ → Symbol n ℂ ℂ (-N),
          (∀ z ∈ Λ, ∀ x ∉ tsupport ψ, ∀ ξ, (T z).coefficient (x, ξ) = 0) ∧
          (∀ K α β, BddAbove (Set.range fun z : Λ ↦ Symbol.seminorm K α β (T z))) ∧
          (∀ r : ℝ, ∃ C, ∀ z ∈ Λ, ∀ hT : (T z).HasCompactSpatialSupport,
            ‖(T z).quantizeSobolev hT r‖ ≤ C) ∧
          ∀ z ∈ Λ, ∀ u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯,
            ContMDiffMap.complexifyLinearMap D.val (e.complexCutoffPullback he θ
              (ContMDiffMap.ofContDiff (quantizeSchwartzValue
                (((ParameterSymbol.ofSpatial (fun x ↦ ψ x • ContinuousLinearMap.id ℂ ℂ)
                  (ψ.contDiff.smul contDiff_const)).comp (ParameterSymbol.expansionRightParametrix
                    (ParameterSymbol.cutoffExpansion s' v' b' hb' hk') he' N)).toSymbol
                      z).coefficient (e.cutoffPushforwardSchwartz he φ u))
                (Symbol.contDiff_quantizeSchwartzValue _ _))) -
              z • e.complexCutoffPullback he θ (ContMDiffMap.ofContDiff (quantizeSchwartzValue
                (((ParameterSymbol.ofSpatial (fun x ↦ ψ x • ContinuousLinearMap.id ℂ ℂ)
                  (ψ.contDiff.smul contDiff_const)).comp (ParameterSymbol.expansionRightParametrix
                    (ParameterSymbol.cutoffExpansion s' v' b' hb' hk') he' N)).toSymbol
                      z).coefficient (e.cutoffPushforwardSchwartz he φ u))
                (Symbol.contDiff_quantizeSchwartzValue _ _)) =
            e.complexCutoffPullback he φ 1 * u + e.complexCutoffPullback he θ
              (ContMDiffMap.ofContDiff (quantizeSchwartzValue (T z).coefficient
                (e.cutoffPushforwardSchwartz he ψ u))
              (Symbol.contDiff_quantizeSchwartzValue _ _)) := by
  obtain ⟨U, hU, hψU, μ, hμ, hprin⟩ := exists_isOpen_differentialSymbol_eq_smul_chartCompression
    he θ ψ.hasCompactSupport.isCompact hθψ hD
  obtain ⟨k', s', v', b', hb', hk', q, hq, hpq, heq, hR⟩ :=
    exists_norm_quantizeSobolev_le_and_expansionRightParametrix_eq_add_of_laplaceType
      (ClassicalSymbol.coordinateIndices n 2) ClassicalSymbol.coordinateWord
      (ClassicalSymbol.coordinateCoeffMap ℂ (e.chartCompressionDifferentialOperators he θ θ 2 D))
      (fun α _ ↦ ClassicalSymbol.contDiff_coordinateCoeffMap ℂ _ α)
      (fun α hα ↦ (ClassicalSymbol.mem_coordinateIndices (α := α)).1 hα) hU hμ hprin
      φ.contDiff φ.hasCompactSupport ψ.contDiff ψ.hasCompactSupport hψU hφψ
  refine ⟨min μ 1, lt_min hμ one_pos, k', s', v', b', hb', hk', q, hq, hpq, ?_,
    fun h₁ h₂ Λ hΛ ↦ ?_⟩
  · filter_upwards [heq] with x hx ξ
    rw [hx, ClassicalSymbol.coefficient_toSymbol_ofDifferentialOperator_eq_differentialSymbol]
  obtain ⟨he', hR⟩ := hR h₁ h₂ Λ hΛ
  refine ⟨he', fun {N} hN ↦ ?_⟩
  obtain ⟨T, hTψ, hTb, hTs, hT⟩ := hR hN
  exact ⟨T, hTψ, hTb, hTs, fun z hz u ↦
    complexifyLinearMap_complexCutoffPullback_quantizeSchwartzValue_sub_smul_eq_add he hφψ hθψ _
      (T z) hz (hT z hz) u⟩

/-- *Seeley's resolvent parametrix of $`P - z` on a compact manifold.* Let {lean}`D` be a real
differential operator of order at most $`2` on {lean}`M` whose geometric principal symbol is
negative definite, and $`P` its complexification. Let $`\varphi_i` be finitely many cutoffs in
charts $`e_i` whose readings $`\varphi_i \circ e_i` on {lean}`M` add up to $`1`, which forces
{lean}`M` to be compact, and let $`\psi_i`, $`\theta_i` be cutoffs in the same charts with
$`\psi_i = 1` near the support of $`\varphi_i` and $`\theta_i = 1` on the support of $`\psi_i`. Then
there are $`\mu > 0` and, in each chart, the operator $`P'_i` of Laplace type of
{name}`TauCeti.exists_complexifyLinearMap_expansionRightParametrix_sub_smul_eq_add`, with principal
symbol at least $`\mu \|\xi\|^2`, such that on every open set $`\Lambda` of spectral parameters in a
half plane $`\operatorname{Re} z \le r_0` with $`8 r_0 \le 1` and $`4 r_0 \le \mu`, for every
$`N \ge 1`, the local Seeley parametrices add up to a right parametrix of $`P - z`: with $`g_i` the
pullback through $`\theta_i` of
$`\psi_i \cdot \operatorname{Op}(B_{n,i}(z)) (\varphi_i \cdot (u \circ e_i^{-1}))`, $`B_{n,i}(z)`
the sum of the first $`N` terms of Seeley's parametrix of $`P'_i - z`,

$`(P - z) \left(\sum_i g_i\right) = u + \sum_i (\theta_i \cdot \operatorname{Op}(T_i(z)) (\psi_i \cdot (u \circ e_i^{-1}))) \circ e_i`

for every $`z \in \Lambda` and every smooth $`u`. The remainder gains $`N` orders uniformly in
$`z \in \Lambda`: for every real $`r` there is $`C` with
$`\left\|\sum_i (\theta_i \cdot \operatorname{Op}(T_i(z)) (\psi_i \cdot (u \circ e_i^{-1}))) \circ e_i\right\| \le C \|u\|`
for all $`z \in \Lambda` and all smooth $`u`, in the chart Sobolev norms of orders $`r + N` and $`r`
defined by the $`\varphi_i`. For $`r_0 > 0` the set $`\Lambda` can be a neighbourhood of the closed
negative real axis, $`z = 0` included, the path of Balakrishnan's integral for the negative powers
$`P^{-\sigma}`, $`0 < \sigma < 1`. -/
theorem exists_complexifyLinearMap_sum_expansionRightParametrix_sub_smul_eq_add
    (hD : ∀ (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ), ξ ≠ 0 →
      smoothPrincipalSymbol 𝓘(ℝ, CoordinateSpace n) BoundarylessManifold.isInteriorPoint D ξ < 0)
    {ι : Type*} [Fintype ι] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {φ ψ θ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}
    (hφ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (φ i) 1 x = 1)
    (hφψ : ∀ i, ∀ᶠ x in 𝓝ˢ (tsupport (φ i)), ψ i x = 1)
    (hθψ : ∀ i, ∀ x ∈ tsupport (ψ i), θ i x = 1) :
    ∃ μ : ℝ, 0 < μ ∧ ∃ (k' : ι → (Fin n → ℕ) ⊕ Fin n → ℕ)
      (s' : ι → Finset ((Fin n → ℕ) ⊕ Fin n)) (v' : ∀ i α, Fin (k' i α) → CoordinateSpace n)
      (b' : ι → (Fin n → ℕ) ⊕ Fin n → CoordinateSpace n → ℂ →L[ℂ] ℂ)
      (hb' : ∀ i, ∀ α ∈ s' i, ContDiff ℝ ∞ (b' i α)) (hk' : ∀ i, ∀ α ∈ s' i, k' i α ≤ 2)
      (q : ι → CoordinateSpace n × CoordinateSpace n → ℝ),
      (∀ i x ξ, μ * ‖ξ‖ ^ 2 ≤ q i (x, ξ)) ∧
      (∀ i x ξ, differentialSymbol {α ∈ s' i | k' i α = 2} (v' i) (b' i) (x, ξ) =
        (q i (x, ξ) : ℂ) • ContinuousLinearMap.id ℂ ℂ) ∧
      (∀ i, ∀ᶠ x in 𝓝ˢ (tsupport (ψ i)), ∀ ξ, differentialSymbol (s' i) (v' i) (b' i) (x, ξ) =
        (ClassicalSymbol.ofDifferentialOperator ℂ ((e i).chartCompressionDifferentialOperators
          (he i) (θ i) (θ i) 2 D)).toSymbol.coefficient (x, ξ)) ∧
      ∀ {r₀ : ℝ}, 8 * r₀ ≤ 1 → 4 * r₀ ≤ μ → ∀ Λ : Opens ℂ, (∀ z ∈ Λ, z.re ≤ r₀) →
        ∃ he' : ∀ i, (ParameterSymbol.cutoffExpansion (Λ := Λ) (s' i) (v' i) (b' i) (hb' i)
            (hk' i) 0).IsElliptic, ∀ {N : ℕ}, N ≠ 0 →
          ∃ T : ι → ℂ → Symbol n ℂ ℂ (-N),
          (∀ i, ∀ z ∈ Λ, ∀ x ∉ tsupport (ψ i), ∀ ξ, (T i z).coefficient (x, ξ) = 0) ∧
          (∀ i K α β, BddAbove (Set.range fun z : Λ ↦ Symbol.seminorm K α β (T i z))) ∧
          (∀ r : ℝ, ∃ C, ∀ z ∈ Λ, ∀ u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯,
            ‖chartReading he φ (r + N) (∑ i, (e i).complexCutoffPullback (he i) (θ i)
              (ContMDiffMap.ofContDiff (quantizeSchwartzValue (T i z).coefficient
                ((e i).cutoffPushforwardSchwartz (he i) (ψ i) u))
                (Symbol.contDiff_quantizeSchwartzValue _ _)))‖ ≤ C * ‖chartReading he φ r u‖) ∧
          ∀ z ∈ Λ, ∀ u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯,
            ContMDiffMap.complexifyLinearMap D.val (∑ i, (e i).complexCutoffPullback (he i) (θ i)
              (ContMDiffMap.ofContDiff (quantizeSchwartzValue
                (((ParameterSymbol.ofSpatial (fun x ↦ ψ i x • ContinuousLinearMap.id ℂ ℂ)
                  ((ψ i).contDiff.smul contDiff_const)).comp
                    (ParameterSymbol.expansionRightParametrix (ParameterSymbol.cutoffExpansion
                      (s' i) (v' i) (b' i) (hb' i) (hk' i)) (he' i) N)).toSymbol z).coefficient
                  ((e i).cutoffPushforwardSchwartz (he i) (φ i) u))
                (Symbol.contDiff_quantizeSchwartzValue _ _))) -
              z • ∑ i, (e i).complexCutoffPullback (he i) (θ i)
                (ContMDiffMap.ofContDiff (quantizeSchwartzValue
                  (((ParameterSymbol.ofSpatial (fun x ↦ ψ i x • ContinuousLinearMap.id ℂ ℂ)
                    ((ψ i).contDiff.smul contDiff_const)).comp
                      (ParameterSymbol.expansionRightParametrix (ParameterSymbol.cutoffExpansion
                        (s' i) (v' i) (b' i) (hb' i) (hk' i)) (he' i) N)).toSymbol z).coefficient
                    ((e i).cutoffPushforwardSchwartz (he i) (φ i) u))
                  (Symbol.contDiff_quantizeSchwartzValue _ _)) =
              u + ∑ i, (e i).complexCutoffPullback (he i) (θ i)
                (ContMDiffMap.ofContDiff (quantizeSchwartzValue (T i z).coefficient
                  ((e i).cutoffPushforwardSchwartz (he i) (ψ i) u))
                  (Symbol.contDiff_quantizeSchwartzValue _ _)) := by
  choose μ hμ k' s' v' b' hb' hk' q hq hpq heq hR using fun i ↦
    exists_complexifyLinearMap_expansionRightParametrix_sub_smul_eq_add (he i) (hφψ i) (hθψ i)
      (fun x _ ↦ hD _)
  -- A common lower bound `μ₀ = (1 + ∑ᵢ μᵢ⁻¹)⁻¹` of the constants of the charts.
  have hsum : 0 ≤ ∑ i, (μ i)⁻¹ := sum_nonneg fun i _ ↦ (inv_pos.2 (hμ i)).le
  have hle (i : ι) : (1 + ∑ i, (μ i)⁻¹)⁻¹ ≤ μ i := inv_le_of_inv_le₀ (hμ i) <| by
    linarith [single_le_sum (f := fun i ↦ (μ i)⁻¹) (fun j _ ↦ (inv_pos.2 (hμ j)).le) (mem_univ i)]
  refine ⟨(1 + ∑ i, (μ i)⁻¹)⁻¹, inv_pos.2 (by linarith), k', s', v', b', hb', hk', q,
    fun i x ξ ↦ (mul_le_mul_of_nonneg_right (hle i) (sq_nonneg _)).trans (hq i x ξ), hpq, heq,
    fun h₁ h₂ Λ hΛ ↦ ?_⟩
  choose he' hR using fun i ↦ hR i h₁ (h₂.trans (hle i)) Λ hΛ
  refine ⟨he', fun {N} hN ↦ ?_⟩
  choose T hTψ hTb hTs hT using fun i ↦ hR i hN
  refine ⟨T, hTψ, hTb,
    exists_norm_chartReading_sum_complexCutoffPullback_quantizeSchwartzValue_le he hφ T hTψ hTs,
    fun z hz u ↦ ?_⟩
  -- Sum the identities of the charts; the `φᵢ ∘ eᵢ` add up to `1`.
  have hsum := sum_complexCutoffPullback_one_eq_one he φ hφ
  rw [map_sum, smul_sum, ← sum_sub_distrib]
  simp_rw [hT _ z hz u]
  rw [sum_add_distrib, ← sum_mul, hsum, one_mul]

end TauCeti
