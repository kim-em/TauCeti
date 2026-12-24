/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.PrincipalSymbol.ChartQuantization
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Rpow
public import TauCeti.Analysis.Pseudodifferential.Symbol.WeakParameter.Balakrishnan
import TauCeti.Analysis.InnerProductSpace.Positive.Basic
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.Basic
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Symbol.Quantization
import TauCeti.Geometry.Manifold.MFDeriv.ModelChart.Frequency
import scripts.DocRoles

set_option doc.verso true

/-!
# The principal symbol of Seeley's chart description of a fractional power on a bundle

Let $`E` be a smooth complex vector bundle over a manifold $`M` modelled on $`\mathbb{R}^n`, whose
fibres carry Hermitian inner products, and let $`P : \Gamma(E) \to \Gamma(E)` be a classical
pseudodifferential operator of order $`d`. Seeley's construction of the negative powers
$`A^{-\sigma}`, $`0 < \sigma < 1`, of a strictly positive realization $`A` of $`P` describes them,
modulo smoothing operators, as a finite sum of chart quantizations
$`\sum_i \theta_i \operatorname{Op}(c_i) \varphi_i` between the bundles
({name}`OpenPartialHomeomorph.sectionChartQuantization`), in charts $`e_i` and frames $`t_i` of
$`E`, with cutoffs $`\varphi_i` whose readings on $`M` add up to $`1`. There the chart symbol $`a_i`
of $`P`, the symbol of the compression
$`u \mapsto \theta_i \cdot t_i (P (t_i^{-1} ((\theta_i u) \circ e_i))) \circ e_i^{-1}`, is written
$`a_i = p_i + q_i` around a leading part $`p_i`, homogeneous of degree $`d` above a radius
$`\varrho_i` and parameter-elliptic on a set $`R_i` of reciprocal parameters containing the open
negative real axis, with $`q_i` of lower order, and the classical symbols $`c_i` of order
$`-d \sigma` produced by the Balakrishnan integrals of the chart parametrices
({name (scope := "TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.ResolventParametrix.WeakParameter.ClassicalPower")}`TauCeti.exists_classicalSymbol_forall_integral_comp_sectionChartSobolevQuantization_comp_eq_sub`)
have, at frequencies of norm at least $`\varrho_i`, the principal symbol
$`\psi_{1i}(x) B_{\sigma}(p_i)(x, \xi)`. Here $`B_{\sigma}(p_i)` is the Balakrishnan integral of the
normalized resolvent $`(1 - r p_i)^{-1}` ({name}`TauCeti.WeakParameterSymbol.balakrishnanIntegral`)
and $`\psi_{1i}` is a cutoff equal to $`1` over the support of $`\varphi_i`.

This file computes the principal symbol of such a sum. Suppose that over the support of $`\varphi_i`
the cutoff $`\theta_i` is $`1`, $`a_i = p_i + q_i`, and the principal symbol of $`c_i` is
$`B_{\sigma}(p_i)` at frequencies of norm at least $`\varrho_i`. Where the principal symbol
$`\sigma_d(P)(x, \xi)` is a positive and injective endomorphism of the fibre $`E_x`, the sum then
has principal symbol $`\sigma_d(P)(x, \xi)^{-\sigma}` at $`\xi`, the real power of the continuous
functional calculus of $`E_x` ({name}`TauCeti.sectionSymbolRpow`)
({forward}`TauCeti.sectionClassicalPrincipalSymbol_sum_sectionChartQuantization_eq_sectionSymbolRpow_neg`).

The frames $`t_i` need not be orthonormal, so the leading part $`p_i(e_i x, \eta)`, which reads
$`\sigma_d(P)(x, \xi)` in the frame, $`p_i(e_i x, \eta) = t_i \sigma_d(P)(x, \xi) t_i^{-1}`, is in
general not self-adjoint on the model fibre. The Balakrishnan integral of its normalized resolvent
is still the reading $`t_i \sigma_d(P)(x, \xi)^{-\sigma} t_i^{-1}` of the power
({name (full := TauCeti.WeakParameterSymbol.coefficient_balakrishnanIntegral_normalizedResolvent_eq_conjContinuousAlgEquiv_rpow)}`coefficient_balakrishnanIntegral_normalizedResolvent_eq_conjContinuousAlgEquiv_rpow`
in the namespace {name}`TauCeti.WeakParameterSymbol`), and the chart principal symbols read back
through the frames all give $`\sigma_d(P)(x, \xi)^{-\sigma}`
({name}`TauCeti.sectionClassicalPrincipalSymbol_sum_sectionChartQuantization_of_forall_eq`). That
the leading part reads $`\sigma_d(P)` comes from the description of the principal symbol of $`P` by
its chart symbols ({name}`TauCeti.coefficient_principal_apply_eq_sectionClassicalPrincipalSymbol`),
since $`q_i` has lower order and $`p_i` is homogeneous at large frequencies.

This is the counterpart, for a positive non-scalar principal symbol and the fractional exponents
$`-\sigma`, $`0 < \sigma < 1`, of the principal symbol of Seeley's chart description of the powers
of an operator of Laplace type
({name (scope := "TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.ResolventParametrix.PrincipalSymbol")}`TauCeti.sectionClassicalPrincipalSymbol_sum_sectionChartQuantization_eq_neg_rpow_smul`),
whose principal symbol is a scalar. It supplies, for each $`0 < \sigma < 1`, the principal symbol of
the operator describing $`A^{-\sigma}` once $`A^{-\sigma}` agrees with such a sum modulo smoothing
operators, which is the hypothesis of the passage from the fractional powers to all real powers
({name (scope := "TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Power.Classical")}`TauCeti.sectionClassicalPrincipalSymbol_eq_sectionSymbolRpow_neg_of_negPow_of_forall_lt_one`).

## Main results

* {forward}`TauCeti.sectionClassicalPrincipalSymbol_sum_sectionChartQuantization_eq_sectionSymbolRpow_neg`:
  the chart quantization $`\sum_i \theta_i \operatorname{Op}(c_i) \varphi_i` of Seeley's symbols has
  principal symbol $`\sigma_d(P)(x, \xi)^{-\sigma}`.

## References

* R. T. Seeley, _Complex powers of an elliptic operator_, Proc. Sympos. Pure Math. 10 (1967),
  288–307.
* M. A. Shubin, _Pseudodifferential Operators and Spectral Theory_, second edition, Springer
  (2001), Chapter II, §§10–11.
-/

public section

noncomputable section

open Bundle Set Filter TopologicalSpace
open scoped ContDiff Manifold Distributions SchwartzMap

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℂ (E x)] [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] {d : ℝ}
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}

/-! ### One chart -/

section Chart

variable {e : OpenPartialHomeomorph M (CoordinateSpace n)}
  {he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {t : Trivialization V (π V E)} [MemTrivializationAtlas t] {hE : e.source ⊆ t.baseSet}
  {θ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} {a : Symbol n V V d}
  (ha : ∀ (u : 𝓢(CoordinateSpace n, V)) (y : CoordinateSpace n),
    quantizeSchwartzValue a.coefficient u y =
      θ y • t.continuousLinearMapAt ℂ (e.symm y) (P (t.chartCutoffSection he hE θ u) (e.symm y)))
  {p : Symbol n V V d} {ϱ : ℝ} (hpd : p.IsHomogeneousAbove d ϱ)

include ha hpd in
/-- *The leading part of a chart symbol reads the principal symbol in the frame.* Let {lean}`a` be
the symbol of the compression
$`u \mapsto \theta \cdot t (P (t^{-1} ((\theta u) \circ e))) \circ e^{-1}` of {lean}`P` in the chart
{lean}`e` and the frame {lean}`t`, and suppose that at the position {lean}`e x`, where
$`\theta = 1`, $`a = p + q` with {lean}`p` homogeneous of degree {lean}`d` above the radius
{lean}`ϱ` and {lean}`q` of lower order. At a nonzero frequency $`\eta` of norm at least {lean}`ϱ`,
dual to the covector $`\xi \in T^*_x M`, $`p(e x, \eta) = t_x \sigma_d(P)(x, \xi) t_x^{-1}`. -/
private theorem coefficient_apply_eq_continuousLinearMapAt_sectionClassicalPrincipalSymbol
    (hP : P ∈ sectionClassicalPseudodifferentialOperators d) {k : ℝ} (hk : k < d)
    {q : Symbol n V V k} {x : M} (hx : x ∈ e.source) (hθx : θ (e x) = 1)
    (hpa : ∀ η, p.coefficient (e x, η) + q.coefficient (e x, η) = a.coefficient (e x, η))
    (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ)
    (hϱ : ϱ ≤ ‖(InnerProductSpace.toDual ℝ (CoordinateSpace n)).symm
      (ξ.comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) e x).inverse)‖)
    (hη : (InnerProductSpace.toDual ℝ (CoordinateSpace n)).symm
      (ξ.comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) e x).inverse) ≠ 0) (v : V) :
    p.coefficient (e x, (InnerProductSpace.toDual ℝ (CoordinateSpace n)).symm
        (ξ.comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) e x).inverse)) v =
      t.continuousLinearMapAt ℂ x (sectionClassicalPrincipalSymbol d P x ξ (t.symm x v)) := by
  set η := (InnerProductSpace.toDual ℝ (CoordinateSpace n)).symm
    (ξ.comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) e x).inverse)
  -- The classical chart symbol `a'` of `P`, whose full symbol is `a`.
  obtain ⟨a', ha'⟩ := exists_quantizeSchwartzValue_eq_apply_chartCutoffSection he t hE hP t hE θ θ
  have hcoef : a'.toSymbol.coefficient = a.coefficient :=
    Symbol.coefficient_eq_of_forall_quantizeSchwartzValue_eq fun u _ ↦
      funext fun y ↦ (ha' u y).trans (ha u y).symm
  -- At `e x`, `a = p + q` with `q` of lower order, so `a'` and the classical symbol `p` have the
  -- same principal symbol there, which is `p` itself at frequencies of norm at least `ϱ`.
  set p' := ClassicalSymbol.ofIsHomogeneousAbove p ⟨ϱ, hpd⟩
  have hprin := ClassicalSymbol.coefficient_principal_eq_of_forall_coefficient_eq_add (a := a')
    (b := p') (t := q) hk (x := e x) (fun η' ↦ by simp [p', hcoef, ← hpa η']) η
  rw [p'.coefficient_principal_of_isHomogeneousAbove (by simpa [p'] using hpd) hϱ hη,
    ClassicalSymbol.toSymbol_ofIsHomogeneousAbove] at hprin
  -- The principal symbol of `a'` is `σ_d(P)` read in the frame, since `θ = 1` at `e x`.
  have h := coefficient_principal_apply_eq_sectionClassicalPrincipalSymbol hP hE ha' hx η v
  rw [hθx, mul_one, Complex.ofReal_one, one_smul, innerSL_toDual_symm_comp_inverse_mvfderiv
    (IsManifold.maximalAtlas_subset_of_le (by simp) he) hx ξ] at h
  rw [← hprin, h]

open WeakParameterSymbol in
include ha hpd in
/-- *A chart symbol of Seeley's description at the principal level.* In the setting of
{name}`coefficient_apply_eq_continuousLinearMapAt_sectionClassicalPrincipalSymbol`, let {lean}`p` be
moreover parameter-elliptic on a set {lean}`R` of reciprocal parameters containing the open negative
real axis, and let {lean}`c` be a classical symbol whose principal symbol at the position
{lean}`e x` and at nonzero frequencies of norm at least {lean}`ϱ` is the Balakrishnan integral of
the normalized resolvent $`(1 - r p)^{-1}`. If $`\sigma_d(P)(x, \xi)` is positive and injective,
then the principal symbol of {lean}`c` at the frequency $`\eta` of {lean}`ξ`, read back through the
frame and weighted by $`\theta(e x) = 1`, is $`\sigma_d(P)(x, \xi)^{-\sigma}`. -/
private theorem smul_symm_coefficient_principal_apply_eq_sectionSymbolRpow
    (hP : P ∈ sectionClassicalPseudodifferentialOperators d) {R : Opens ℂ}
    (hRneg : ∀ τ : ℝ, τ < 0 → (τ : ℂ) ∈ R) (hp : p.IsParameterElliptic R)
    {σ : ℝ} (hσ : 0 < σ) (hσ1 : σ < 1) {m' : ℝ} {c : ClassicalSymbol n V V m'} {k : ℝ}
    (hk : k < d) {q : Symbol n V V k} {x : M} (hx : x ∈ e.source) (hθx : θ (e x) = 1)
    (hcp : ∀ η, ϱ ≤ ‖η‖ → η ≠ 0 → c.principal.coefficient (e x, η) =
      (balakrishnanIntegral hRneg hσ hσ1 (hasParameterDecay_normalizedResolvent hp)).coefficient
        (e x, η))
    (hpa : ∀ η, p.coefficient (e x, η) + q.coefficient (e x, η) = a.coefficient (e x, η))
    (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ)
    (hϱ : ϱ ≤ ‖(InnerProductSpace.toDual ℝ (CoordinateSpace n)).symm
      (ξ.comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) e x).inverse)‖)
    (hη : (InnerProductSpace.toDual ℝ (CoordinateSpace n)).symm
      (ξ.comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) e x).inverse) ≠ 0)
    (hPξ : (sectionClassicalPrincipalSymbol d P x ξ).IsPositive)
    (hPinj : Function.Injective (sectionClassicalPrincipalSymbol d P x ξ)) (u : E x) :
    (θ (e x) : ℂ) • t.symm x (c.principal.coefficient (e x,
        (InnerProductSpace.toDual ℝ (CoordinateSpace n)).symm
          (ξ.comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) e x).inverse))
        (t.continuousLinearMapAt ℂ x u)) =
      sectionSymbolRpow V (sectionClassicalPrincipalSymbol d P) (-σ) x ξ u := by
  have := VectorBundle.finiteDimensional ℂ V E x
  have hxt : x ∈ t.baseSet := hE hx
  have hξ : ξ ≠ 0 := by
    rintro rfl
    simp at hη
  -- `σ_d(P)(x, ξ)` is a strictly positive operator `A` on `E_x`, and `p(e x, η) = tₓ A tₓ⁻¹`.
  set A := LinearMap.toContinuousLinearMap (sectionClassicalPrincipalSymbol d P x ξ)
  have hA : IsStrictlyPositive A :=
    LinearMap.isStrictlyPositive_toContinuousLinearMap_iff.mpr ⟨hPξ, hPinj⟩
  set T := t.continuousLinearEquivAt ℂ x hxt
  have hpA : p.coefficient (e x, (InnerProductSpace.toDual ℝ (CoordinateSpace n)).symm
      (ξ.comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) e x).inverse)) = T.conjContinuousAlgEquiv A := by
    ext1 v
    rw [coefficient_apply_eq_continuousLinearMapAt_sectionClassicalPrincipalSymbol ha hpd hP hk hx
      hθx hpa ξ hϱ hη v, ContinuousLinearEquiv.conjContinuousAlgEquiv_apply_apply]
    simp [T, A, hxt]
  -- The Balakrishnan integral of the normalized resolvent of `tₓ A tₓ⁻¹` is `tₓ A ^ (-σ) tₓ⁻¹`.
  rw [hcp _ hϱ hη,
    coefficient_balakrishnanIntegral_normalizedResolvent_eq_conjContinuousAlgEquiv_rpow hRneg hσ
      hσ1 T hp hA hpA, hθx, Complex.ofReal_one, one_smul, sectionSymbolRpow_of_ne_zero _ hξ]
  simp [T, A, hxt]

end Chart

/-! ### Sums over finitely many charts -/

open scoped ComplexOrder in
/-- *The principal symbol of Seeley's chart description of a fractional power.* Let {lean}`P` be a
classical pseudodifferential operator of order {lean}`d` on the sections of {lean}`E`, $`e_i`
finitely many charts whose sources lie in the base sets of trivializations $`t_i` of {lean}`E`, and
$`\varphi_i` cutoffs in these charts whose readings on {lean}`M` add up to $`1`. Let $`a_i` be the
symbol of the compression
$`u \mapsto \theta_i \cdot t_i (P (t_i^{-1} ((\theta_i u) \circ e_i))) \circ e_i^{-1}` of {lean}`P`,
and suppose that over the support of $`\varphi_i`, where the cutoff $`\theta_i` is $`1`,
$`a_i = p_i + q_i` with $`q_i` of order less than {lean}`d`, where $`p_i` is homogeneous of degree
{lean}`d` above a radius $`\varrho_i` and parameter-elliptic on a set $`R_i` of reciprocal
parameters containing the open negative real axis. Let $`0 < \sigma < 1`, and let $`c_i` be
classical symbols of order $`-d \sigma` whose principal symbols over the support of $`\varphi_i`, at
nonzero frequencies of norm at least $`\varrho_i`, are the Balakrishnan integral of the normalized
resolvent $`(1 - r p_i)^{-1}`.

Then at every covector $`\xi \in T^*_x M` at which $`\sigma_d(P)(x, \xi)` is a positive and
injective endomorphism of $`E_x`, the sum $`\sum_i \theta_i \operatorname{Op}(c_i) \varphi_i` of the
chart quantizations of the $`c_i` has principal symbol $`\sigma_d(P)(x, \xi)^{-\sigma}` of order
$`-d \sigma`, the real power of the continuous functional calculus of the fibre $`E_x`. This is the
counterpart, for a positive non-scalar principal symbol and fractional exponents $`-\sigma`, of the
Laplace-type theorem
{name (scope := "TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.ResolventParametrix.PrincipalSymbol")}`TauCeti.sectionClassicalPrincipalSymbol_sum_sectionChartQuantization_eq_neg_rpow_smul`.
-/
theorem sectionClassicalPrincipalSymbol_sum_sectionChartQuantization_eq_sectionSymbolRpow_neg
    (hP : P ∈ sectionClassicalPseudodifferentialOperators d) {ι : Type*} [Fintype ι]
    {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {t : ι → Trivialization V (π V E)} [∀ i, MemTrivializationAtlas (t i)]
    (hE : ∀ i, (e i).source ⊆ (t i).baseSet)
    {φ θ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}
    (hφ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (φ i) 1 x = 1)
    (hφθ : ∀ i, ∀ y ∈ tsupport (φ i), θ i y = 1)
    {a : ι → Symbol n V V d}
    (ha : ∀ i (u : 𝓢(CoordinateSpace n, V)) (y : CoordinateSpace n),
      quantizeSchwartzValue (a i).coefficient u y = θ i y • (t i).continuousLinearMapAt ℂ
        ((e i).symm y) (P ((t i).chartCutoffSection (he i) (hE i) (θ i) u) ((e i).symm y)))
    {R : ι → Opens ℂ} (hRneg : ∀ i, ∀ τ : ℝ, τ < 0 → (τ : ℂ) ∈ R i) {p : ι → Symbol n V V d}
    (hp : ∀ i, (p i).IsParameterElliptic (R i)) {ϱ : ι → ℝ}
    (hpd : ∀ i, (p i).IsHomogeneousAbove d (ϱ i))
    (hpa : ∀ i, ∃ k < d, ∃ q : Symbol n V V k, ∀ y ∈ tsupport (φ i), ∀ η,
      (p i).coefficient (y, η) + q.coefficient (y, η) = (a i).coefficient (y, η))
    {σ : ℝ} (hσ : 0 < σ) (hσ1 : σ < 1) {m' : ℝ} (hm' : m' = -(d * σ))
    {c : ι → ClassicalSymbol n V V m'}
    (hcp : ∀ i, ∀ y ∈ tsupport (φ i), ∀ η, ϱ i ≤ ‖η‖ → η ≠ 0 →
      (c i).principal.coefficient (y, η) = (WeakParameterSymbol.balakrishnanIntegral (hRneg i) hσ
        hσ1 (WeakParameterSymbol.hasParameterDecay_normalizedResolvent (hp i))).coefficient (y, η))
    {x : M} {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ}
    (hPξ : (sectionClassicalPrincipalSymbol d P x ξ).IsPositive)
    (hPinj : Function.Injective (sectionClassicalPrincipalSymbol d P x ξ)) :
    sectionClassicalPrincipalSymbol m' (∑ i, (e i).sectionChartQuantization (he i) (t i) (t i)
        (θ i) (φ i) (((e i).symm_image_tsupport_subset_source (θ i)).trans (hE i))
        (((e i).symm_image_tsupport_subset_source (φ i)).trans (hE i)) (c i)) x ξ =
      sectionSymbolRpow V (sectionClassicalPrincipalSymbol d P) (-σ) x ξ := by
  subst hm'
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp [sectionClassicalPrincipalSymbol_zero_covector]
  -- Scale `ξ` by `τ > 0` so that its frequencies in all charts at `x` exceed every radius `ϱᵢ`;
  -- both sides are homogeneous of degree `-d σ` in `ξ`.
  obtain ⟨τ, hτ, hτR⟩ := exists_pos_forall_lt_norm_toDual_symm_comp_inverse_mvfderiv_smul
    (fun i ↦ IsManifold.maximalAtlas_subset_of_le (by simp) (he i)) hξ (∑ i, |ϱ i|)
  -- `σ_d(P)(x, τ ξ) = τ ^ d σ_d(P)(x, ξ)` is again positive and injective.
  have hτd : 0 < τ ^ d := Real.rpow_pos_of_pos hτ d
  have hPτ := sectionClassicalPrincipalSymbol_smul_covector (P := P) (m := d) x ξ hτ
  have hPτpos : (sectionClassicalPrincipalSymbol d P x (τ • ξ)).IsPositive := by
    rw [hPτ]
    exact hPξ.smul_of_nonneg (Complex.zero_le_real.2 hτd.le)
  have hPτinj : Function.Injective (sectionClassicalPrincipalSymbol d P x (τ • ξ)) := by
    rw [hPτ, LinearMap.coe_smul]
    exact (smul_right_injective (E x) (Complex.ofReal_ne_zero.2 hτd.ne')).comp hPinj
  -- In every chart at `x` where `φᵢ` does not vanish, the weighted chart principal symbol of `cᵢ`
  -- at the frequency of `τ ξ` is `σ_d(P)(x, τ ξ) ^ (-σ)`.
  choose k hk q hq using hpa
  have h := sectionClassicalPrincipalSymbol_sum_sectionChartQuantization_of_forall_eq he t t
    (fun i ↦ ((e i).symm_image_tsupport_subset_source (θ i)).trans (hE i))
    (fun i ↦ ((e i).symm_image_tsupport_subset_source (φ i)).trans (hE i)) hφ c (x := x)
    (ξ := τ • ξ) fun i hx hφx u ↦ by
      have hxφ : e i x ∈ tsupport (φ i) := subset_tsupport _ hφx
      have hϱR : |ϱ i| < _ := (Finset.single_le_sum (fun j _ ↦ abs_nonneg (ϱ j))
        (Finset.mem_univ i)).trans_lt (hτR i hx)
      exact smul_symm_coefficient_principal_apply_eq_sectionSymbolRpow (ha i) (hpd i) hP
        (hRneg i) (hp i) hσ hσ1 (hk i) hx (hφθ i _ hxφ) (hcp i _ hxφ) (hq i _ hxφ) (τ • ξ)
        ((le_abs_self _).trans hϱR.le) (norm_pos_iff.1 ((abs_nonneg _).trans_lt hϱR)) hPτpos
        hPτinj u
  rw [sectionClassicalPrincipalSymbol_smul_covector x ξ hτ,
    sectionSymbolRpow_smul_covector
      sectionClassicalPrincipalSymbol_mem_sectionHomogeneousCotangentSymbols _ x ξ hτ, mul_neg] at h
  exact smul_right_injective _ (Complex.ofReal_ne_zero.2 (Real.rpow_pos_of_pos hτ _).ne') h

end TauCeti
