/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LeastSquares.Basic
public import TauCeti.Statistics.LinearModel.Aitken
import TauCeti.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.InnerProductSpace.LeastSquares.Estimable
import TauCeti.Analysis.InnerProductSpace.Projection.CompAdjoint
import TauCeti.Probability.Moments.Covariance.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The Gauss–Markov theorem

Let $`Y = \mu + \varepsilon`, where $`\varepsilon` is white noise of variance $`\sigma^2` in a real
inner product space $`F`: it has mean zero and covariance operator $`\sigma^2` times the identity,
with no independence and no law assumed. Let $`L` be a subspace containing the mean $`\mu`, and
$`P_L` the orthogonal projection onto it. The linear estimators $`\langle b, Y \rangle` that are
unbiased for $`\langle a, \mu \rangle` are those with $`b - a \in L^\perp`, and the least-squares
estimator $`\langle a, P_L Y \rangle = \langle P_L a, Y \rangle` is one of them. The Gauss–Markov
theorem, here in the form of an identity, says that the variance of $`\langle b, Y \rangle` is that
of the least-squares estimator plus $`\sigma^2 \|b - P_L a\|^2`. It is the white-noise case of
Aitken's theorem.

For a linear map $`B` agreeing with $`A` on $`L`, between finite-dimensional spaces, the same holds
for covariance operators: that of $`B Y` is that of $`A P_L Y` plus $`\sigma^2 C C^\dagger` with
$`C = B - A P_L`, and the two are equal exactly when $`\sigma = 0` or $`B = A P_L`.

For a design $`X`, a real-linear map from $`E` to $`F` between finite-dimensional spaces, of any
rank, and $`Y = X \beta + \varepsilon`, a functional $`\langle c, \beta \rangle` of the parameter
has an unbiased affine estimator exactly when it is estimable, $`c = X^\dagger b` for some $`b`. Its
value $`\langle c, bh \rangle` at any least-squares solution $`bh` is then the best linear unbiased
estimator, and for $`c = X^\dagger a`, $`c' = X^\dagger a'` the covariance of
$`\langle c, bh \rangle` and $`\langle c', bh \rangle` is $`\sigma^2 \langle P a, P a' \rangle`,
where $`P` is the projection onto the range of $`X`. When $`X^\dagger X` is invertible,
$`bh - \beta` is centred with covariance operator $`\sigma^2 (X^\dagger X)^{-1}`. The least-squares
solution only needs to be one almost surely.

## Main results

* {forward}`TauCeti.IsCenteredWithCovariance.variance_inner_eq_variance_inner_starProjection_add`:
  the Gauss–Markov identity, with the inequality
  {forward (full := TauCeti.IsCenteredWithCovariance.variance_inner_starProjection_le)}`variance_inner_starProjection_le`
  and the equality case
  {forward (full := TauCeti.IsCenteredWithCovariance.variance_inner_eq_variance_inner_starProjection_iff)}`variance_inner_eq_variance_inner_starProjection_iff`.
* {forward}`TauCeti.IsCenteredWithCovariance.comp_of_eqOn`: the operator form, with the equality
  case {forward}`TauCeti.IsCenteredWithCovariance.comp_iff_of_eqOn`.
* {forward}`TauCeti.IsCenteredWithCovariance.exists_forall_integral_inner_add_const_eq_iff`: only
  estimable functionals have unbiased affine estimators.
* {forward}`TauCeti.IsCenteredWithCovariance.variance_inner_eq_variance_inner_isLeastSquares_add`:
  the Gauss–Markov identity for a design.
* {forward}`TauCeti.IsCenteredWithCovariance.covariance_inner_adjoint_isLeastSquares`: covariances
  of least-squares estimators.
* {forward}`TauCeti.IsCenteredWithCovariance.isLeastSquares_sub`: the covariance operator of the
  least-squares solution.

## References

* D. Chua, _Part IB Statistics_, notes on the Cambridge lectures of D. Spiegelhalter, Lent 2015,
  §§3.1–3.2, for a design of full column rank.
* C. R. Shalizi, _The Truth About Linear Regression_, draft of 20 October 2025, §21.3.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace InnerProductSpace

namespace TauCeti.IsCenteredWithCovariance

variable {Ω F : Type*} [MeasurableSpace Ω] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {P : Measure Ω} {ε : Ω → F} {σ : ℝ}

/-! ### The Gauss–Markov theorem for a subspace -/

section Subspace

variable [IsProbabilityMeasure P] {L : Submodule ℝ F} [L.HasOrthogonalProjection] {a b : F}

/-- *The Gauss–Markov theorem.* Let $`Y = \mu + \varepsilon` with {lean}`ε` white noise of variance
$`\sigma^2`. If {lean}`b - a ∈ Lᗮ`, so that $`\langle b, Y \rangle` is unbiased for {lean}`⟪a, μ⟫`
on {lean}`L`, then the variance of $`\langle b, Y \rangle` is the variance of the least-squares
estimator $`\langle P_L a, Y \rangle` plus $`\sigma^2 \|b - P_L a\|^2`. -/
theorem variance_inner_eq_variance_inner_starProjection_add
    (h : IsCenteredWithCovariance ε (σ ^ 2 • LinearMap.id) P) (hb : b - a ∈ Lᗮ) (μ : F) :
    Var[fun ω ↦ ⟪b, μ + ε ω⟫; P] =
      Var[fun ω ↦ ⟪L.starProjection a, μ + ε ω⟫; P] + σ ^ 2 * ‖b - L.starProjection a‖ ^ 2 := by
  have hb' : b - L.starProjection a ∈ Lᗮ := by
    simpa using Lᗮ.add_mem hb (L.sub_starProjection_mem_orthogonal a)
  have hS : (σ ^ 2 • LinearMap.id : F →ₗ[ℝ] F) (L.starProjection a) ∈ L :=
    L.smul_mem _ (L.starProjection_apply_mem a)
  rw [h.variance_inner_eq_add_of_apply_mem hS hb' μ, LinearMap.smul_apply, LinearMap.id_apply,
    real_inner_smul_right, real_inner_self_eq_norm_sq]

/-- *The Gauss–Markov inequality.* For white noise, the least-squares estimator
$`\langle P_L a, Y \rangle` has the least variance among the linear estimators
$`\langle b, Y \rangle` that are unbiased for {lean}`⟪a, μ⟫` on {lean}`L`. -/
theorem variance_inner_starProjection_le
    (h : IsCenteredWithCovariance ε (σ ^ 2 • LinearMap.id) P) (hb : b - a ∈ Lᗮ) (μ : F) :
    Var[fun ω ↦ ⟪L.starProjection a, μ + ε ω⟫; P] ≤ Var[fun ω ↦ ⟪b, μ + ε ω⟫; P] := by
  rw [h.variance_inner_eq_variance_inner_starProjection_add hb μ, le_add_iff_nonneg_right]
  positivity

/-- *The equality case of the Gauss–Markov theorem.* For white noise of variance $`\sigma^2`, a
linear estimator $`\langle b, Y \rangle` that is unbiased for {lean}`⟪a, μ⟫` on {lean}`L` has the
variance of the least-squares estimator exactly when $`\sigma = 0` or $`b = P_L a`. -/
theorem variance_inner_eq_variance_inner_starProjection_iff
    (h : IsCenteredWithCovariance ε (σ ^ 2 • LinearMap.id) P) (hb : b - a ∈ Lᗮ) (μ : F) :
    Var[fun ω ↦ ⟪b, μ + ε ω⟫; P] = Var[fun ω ↦ ⟪L.starProjection a, μ + ε ω⟫; P] ↔
      σ = 0 ∨ b = L.starProjection a := by
  rw [h.variance_inner_eq_variance_inner_starProjection_add hb μ, add_eq_left, mul_eq_zero]
  simp [sub_eq_zero]

end Subspace

/-! ### The operator form -/

/-- *The operator form of the Gauss–Markov theorem.* Let {lean}`ε` be white noise of variance
$`\sigma^2`, and let the linear maps {lean}`A` and {lean}`B` agree on the subspace {lean}`L`. The
covariance operator of $`B \varepsilon` is that of $`A P_L \varepsilon`, which is
$`\sigma^2 (A P_L) (A P_L)^\dagger`, plus the positive semidefinite operator
$`\sigma^2 (B - A P_L) (B - A P_L)^\dagger`. -/
theorem comp_of_eqOn {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]
    (h : IsCenteredWithCovariance ε (σ ^ 2 • LinearMap.id) P) {A B : F →ₗ[ℝ] G}
    {L : Submodule ℝ F} (hAB : Set.EqOn B A L) :
    IsCenteredWithCovariance (fun ω ↦ B (ε ω))
      (σ ^ 2 • ((A ∘ₗ L.starProjection.toLinearMap) ∘ₗ
          (A ∘ₗ L.starProjection.toLinearMap).adjoint) +
        σ ^ 2 • ((B - A ∘ₗ L.starProjection.toLinearMap) ∘ₗ
          (B - A ∘ₗ L.starProjection.toLinearMap).adjoint)) P := by
  have hB := h.comp B
  rwa [LinearMap.smul_comp, LinearMap.id_comp, LinearMap.comp_smul, hAB.comp_adjoint_eq_add,
    smul_add] at hB

/-- *The equality case of the operator form.* Let {lean}`ε` be white noise of variance $`\sigma^2`,
and let the linear maps {lean}`A` and {lean}`B` agree on the subspace {lean}`L`. Then
$`B \varepsilon` has the covariance operator $`\sigma^2 (A P_L) (A P_L)^\dagger` of
$`A P_L \varepsilon` exactly when $`\sigma = 0` or $`B = A P_L`. -/
theorem comp_iff_of_eqOn {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]
    (h : IsCenteredWithCovariance ε (σ ^ 2 • LinearMap.id) P) {A B : F →ₗ[ℝ] G}
    {L : Submodule ℝ F} (hAB : Set.EqOn B A L) :
    IsCenteredWithCovariance (fun ω ↦ B (ε ω))
        (σ ^ 2 • ((A ∘ₗ L.starProjection.toLinearMap) ∘ₗ
          (A ∘ₗ L.starProjection.toLinearMap).adjoint)) P ↔
      σ = 0 ∨ B = A ∘ₗ L.starProjection.toLinearMap := by
  have hB := h.comp B
  rw [LinearMap.smul_comp, LinearMap.id_comp, LinearMap.comp_smul] at hB
  refine ⟨fun h' ↦ or_iff_not_imp_left.2 fun hσ ↦ ?_, ?_⟩
  · exact hAB.comp_adjoint_eq_iff.1 ((smul_right_inj (pow_ne_zero 2 hσ)).1 (hB.unique h'))
  · rintro (rfl | rfl)
    · simpa using hB
    · exact hB

/-! ### Linear models given by a design -/

section Design

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [FiniteDimensional ℝ F] {X : E →ₗ[ℝ] F} {β : E} {bh : Ω → E}

/-- *Only estimable functionals have unbiased affine estimators.* For a design {lean}`X` and a
centred error {lean}`ε`, some affine function of $`Y = X \beta + \varepsilon` has mean
$`\langle c, \beta \rangle` for every parameter $`\beta` exactly when {lean}`c` lies in the range of
the adjoint of {lean}`X`. -/
theorem exists_forall_integral_inner_add_const_eq_iff [IsProbabilityMeasure P] {S : F →ₗ[ℝ] F}
    (h : IsCenteredWithCovariance ε S P) {c : E} :
    (∃ (b : F) (t : ℝ), ∀ β, ∫ ω, (⟪b, X β + ε ω⟫ + t) ∂P = ⟪c, β⟫) ↔ c ∈ X.adjoint.range := by
  simp_rw [h.integral_inner_add_add_const, X.mem_range_adjoint_iff_exists_inner_apply_eq c]
  constructor
  · rintro ⟨b, t, H⟩
    have ht : t = 0 := by simpa using H 0
    exact ⟨b, fun β ↦ by simpa [ht] using H β⟩
  · rintro ⟨b, H⟩
    exact ⟨b, 0, fun β ↦ by rw [add_zero, H]⟩

/-- *The least-squares estimator is unbiased.* If {lean}`bh` is almost surely a least-squares
solution for the observation $`Y = X \beta + \varepsilon`, with {lean}`ε` centred, then the mean of
the estimable functional $`\langle X^\dagger a, bh \rangle` is
$`\langle X^\dagger a, \beta \rangle`. The covariance operator of the errors is arbitrary. -/
theorem integral_inner_adjoint_isLeastSquares [IsProbabilityMeasure P] {S : F →ₗ[ℝ] F}
    (h : IsCenteredWithCovariance ε S P) (hbh : ∀ᵐ ω ∂P, X.IsLeastSquares (X β + ε ω) (bh ω))
    (a : F) : ∫ ω, ⟪X.adjoint a, bh ω⟫ ∂P = ⟪X.adjoint a, β⟫ := by
  rw [integral_congr_ae (hbh.mono fun ω hω ↦ hω.inner_adjoint_eq_inner_starProjection a),
    h.integral_inner_add, Submodule.inner_starProjection_left_eq_right,
    X.range.starProjection_eq_self_iff.2 ⟨β, rfl⟩, LinearMap.adjoint_inner_left]

/-- *The Gauss–Markov theorem for a design.* Let $`Y = X \beta + \varepsilon` with {lean}`ε` white
noise of variance $`\sigma^2` and a design {lean}`X` of any rank, and let {lean}`bh` be almost
surely a least-squares solution for $`Y`. The linear estimators that are unbiased for an estimable
functional $`\langle c, \beta \rangle` are the $`\langle b, Y \rangle` with $`X^\dagger b = c`, and
the variance of each is that of the least-squares estimator $`\langle c, bh \rangle` plus
$`\sigma^2 \|b - P b\|^2`, where {lean}`P` is the projection onto the range of {lean}`X`. -/
theorem variance_inner_eq_variance_inner_isLeastSquares_add [IsProbabilityMeasure P]
    (h : IsCenteredWithCovariance ε (σ ^ 2 • LinearMap.id) P)
    (hbh : ∀ᵐ ω ∂P, X.IsLeastSquares (X β + ε ω) (bh ω)) (b : F) :
    Var[fun ω ↦ ⟪b, X β + ε ω⟫; P] =
      Var[fun ω ↦ ⟪X.adjoint b, bh ω⟫; P] + σ ^ 2 * ‖b - X.range.starProjection b‖ ^ 2 := by
  rw [variance_congr (hbh.mono fun ω hω ↦ hω.inner_adjoint_eq_inner_starProjection b)]
  exact h.variance_inner_eq_variance_inner_starProjection_add (by simp) (X β)

/-- *Covariances of least-squares estimators.* Let $`Y = X \beta + \varepsilon` with {lean}`ε` white
noise of variance $`\sigma^2`, and let {lean}`bh` be almost surely a least-squares solution for
$`Y`. The covariance of the estimable functionals $`\langle X^\dagger a, bh \rangle` and
$`\langle X^\dagger a', bh \rangle` is $`\sigma^2 \langle P a, P a' \rangle`, where {lean}`P` is the
projection onto the range of {lean}`X`. -/
theorem covariance_inner_adjoint_isLeastSquares [IsProbabilityMeasure P]
    (h : IsCenteredWithCovariance ε (σ ^ 2 • LinearMap.id) P)
    (hbh : ∀ᵐ ω ∂P, X.IsLeastSquares (X β + ε ω) (bh ω)) (a a' : F) :
    cov[fun ω ↦ ⟪X.adjoint a, bh ω⟫, fun ω ↦ ⟪X.adjoint a', bh ω⟫; P] =
      σ ^ 2 * ⟪X.range.starProjection a, X.range.starProjection a'⟫ := by
  rw [TauCeti.covariance_congr_ae
      (hbh.mono fun ω hω ↦ hω.inner_adjoint_eq_inner_starProjection a)
      (hbh.mono fun ω hω ↦ hω.inner_adjoint_eq_inner_starProjection a'),
    h.covariance_inner_add, LinearMap.smul_apply, LinearMap.id_apply, real_inner_smul_right]

/-- *Covariances of least-squares estimators, by the normal equations.* Let
$`Y = X \beta + \varepsilon` with {lean}`ε` white noise of variance $`\sigma^2`, and let {lean}`bh`
be almost surely a least-squares solution for $`Y`. The covariance of the estimable functionals
$`\langle X^\dagger a, bh \rangle` and $`\langle X^\dagger a', bh \rangle` is
$`\sigma^2 \langle X^\dagger a, g \rangle` for every solution {lean}`g` of
{lean}`X.adjoint (X g) = X.adjoint a'`.
-/
theorem covariance_inner_adjoint_isLeastSquares_of_adjoint_apply_eq [IsProbabilityMeasure P]
    (h : IsCenteredWithCovariance ε (σ ^ 2 • LinearMap.id) P)
    (hbh : ∀ᵐ ω ∂P, X.IsLeastSquares (X β + ε ω) (bh ω)) (a : F) {a' : F} {g : E}
    (hg : X.adjoint (X g) = X.adjoint a') :
    cov[fun ω ↦ ⟪X.adjoint a, bh ω⟫, fun ω ↦ ⟪X.adjoint a', bh ω⟫; P] =
      σ ^ 2 * ⟪X.adjoint a, g⟫ := by
  rw [h.covariance_inner_adjoint_isLeastSquares hbh,
    ← LinearMap.isLeastSquares_iff_apply_eq_starProjection.1
      (LinearMap.isLeastSquares_iff_adjoint_apply.2 hg),
    Submodule.inner_starProjection_left_eq_right, X.range.starProjection_eq_self_iff.2 ⟨g, rfl⟩,
    LinearMap.adjoint_inner_left]

/-- *The covariance operator of the least-squares solution.* Let $`Y = X \beta + \varepsilon` with
{lean}`ε` white noise of variance $`\sigma^2`, let {lean}`bh` be almost surely a least-squares
solution for $`Y`, and let {lean}`T` be the inverse of $`X^\dagger X`, which exists exactly when
{lean}`X` is injective. Then $`bh - \beta` is centred with covariance operator $`\sigma^2 T`. When
{lean}`P` is a probability measure, {lean}`bh` is therefore unbiased for {lean}`β`. -/
theorem isLeastSquares_sub (h : IsCenteredWithCovariance ε (σ ^ 2 • LinearMap.id) P)
    (hbh : ∀ᵐ ω ∂P, X.IsLeastSquares (X β + ε ω) (bh ω)) {T : E →ₗ[ℝ] E}
    (hT : T ∘ₗ X.adjoint ∘ₗ X = LinearMap.id) :
    IsCenteredWithCovariance (fun ω ↦ bh ω - β) (σ ^ 2 • T) P := by
  -- The error of the least-squares solution is `T X† ε`.
  have hbh' : (fun ω ↦ (T ∘ₗ X.adjoint) (ε ω)) =ᵐ[P] fun ω ↦ bh ω - β := by
    filter_upwards [hbh] with ω hω
    have hn := LinearMap.isLeastSquares_iff_adjoint_apply.1 hω
    rw [map_add, ← sub_eq_iff_eq_add', ← map_sub, ← map_sub] at hn
    rw [LinearMap.comp_apply, ← hn]
    exact LinearMap.congr_fun hT _
  -- Its covariance operator is `σ² T X† X T†`, and `X† X T† = 1`.
  have hadj : X.adjoint ∘ₗ X ∘ₗ T.adjoint = LinearMap.id := by
    simpa [LinearMap.adjoint_comp, LinearMap.comp_assoc] using congrArg LinearMap.adjoint hT
  simpa [LinearMap.smul_comp, LinearMap.comp_smul, LinearMap.comp_assoc, hadj] using
    (h.comp (T ∘ₗ X.adjoint)).congr_ae hbh'

end Design

end TauCeti.IsCenteredWithCovariance
