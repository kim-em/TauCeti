/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Moments.SecondOrder
import TauCeti.Analysis.InnerProductSpace.Positive.OrthogonalTranslate
import TauCeti.MeasureTheory.Function.L2Space.RealQuadratic
import scripts.DocRoles

set_option doc.verso true

/-!
# Aitken's theorem: best linear unbiased estimation with correlated errors

Let $`Y = \mu + \varepsilon`, where the error $`\varepsilon` has mean zero and covariance operator
$`S` in a real inner product space $`F`, and the mean $`\mu` lies in a subspace $`L`. The functional
$`\langle a, \mu \rangle` of the mean is estimated by an affine function $`\langle b, Y \rangle + t`
of the observation. This is unbiased for every $`\mu \in L` exactly when $`t = 0` and
$`b - a \in L^\perp`, so the unbiased affine estimators are the $`\langle b, Y \rangle` with $`b` in
the translate $`a + L^\perp`.

Aitken's theorem says that, when $`F` is finite-dimensional, this translate contains a vector $`b_0`
with $`S b_0 \in L`, and that the variance of every unbiased $`\langle b, Y \rangle` exceeds that of
$`\langle b_0, Y \rangle` by $`\langle b - b_0, S(b - b_0) \rangle`. The covariance operator may be
singular. So $`\langle b_0, Y \rangle` is a best linear unbiased estimator: it has least variance
among the unbiased affine estimators. When $`L` has an orthogonal projection, for instance when $`F`
is finite-dimensional, an unbiased linear estimator $`\langle b, Y \rangle` has least variance
exactly when $`S b \in L`, and the least-squares estimators $`\langle P_L a, Y \rangle` all have
least variance exactly when $`S` maps $`L` into itself. It does so for compound-symmetric errors,
with equal variances and equal correlations, and the line of constant vectors. Two unbiased linear
estimators of least variance agree almost surely.

## Main results

* {forward}`TauCeti.IsCenteredWithCovariance.forall_integral_inner_add_add_const_eq_iff`: the
  unbiased affine estimators, using the mean
  {name}`TauCeti.IsCenteredWithCovariance.integral_inner_add_add_const` of an affine estimator.
* {forward}`TauCeti.IsCenteredWithCovariance.exists_forall_variance_inner_eq_add`: Aitken's theorem.
* {forward}`TauCeti.IsCenteredWithCovariance.forall_variance_inner_le_iff_apply_mem`: the criterion
  for least variance.
* {forward}`TauCeti.IsCenteredWithCovariance.inner_ae_eq_inner_of_apply_mem`: almost sure
  uniqueness.
* {forward}`TauCeti.IsCenteredWithCovariance.forall_variance_inner_starProjection_le_iff`: when
  least squares is best.

The coefficient vector $`b_0` is unique when the kernel of $`S` meets $`L^\perp` only in zero, for
instance when $`S` is injective, by
{name}`LinearMap.IsPositive.existsUnique_sub_mem_orthogonal_apply_mem`.

## References

* A. C. Aitken, _On least squares and linear combination of observations_, Proceedings of the
  Royal Society of Edinburgh 55 (1935), 42–48.
* C. R. Shalizi, _The Truth About Linear Regression_, draft of 20 October 2025, §21.3,
  eqs. (21.19)–(21.26), for an invertible covariance matrix and a design of full column rank.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace TauCeti.IsCenteredWithCovariance

variable {Ω F : Type*} [MeasurableSpace Ω] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {P : Measure Ω} [IsProbabilityMeasure P] {ε : Ω → F} {S : F →ₗ[ℝ] F} {L : Submodule ℝ F}

/-! ### Unbiased estimators -/

/-- *The unbiased affine estimators.* For a centred error {lean}`ε` and a subspace {lean}`L`, the
affine function $`\langle b, Y \rangle + t` of the observation $`Y = \mu + \varepsilon` has mean
$`\langle a, \mu \rangle` for every $`\mu \in L` exactly when $`t = 0` and {lean}`b - a ∈ Lᗮ`. -/
theorem forall_integral_inner_add_add_const_eq_iff (h : IsCenteredWithCovariance ε S P)
    {a b : F} {t : ℝ} :
    (∀ μ ∈ L, ∫ ω, (⟪b, μ + ε ω⟫ + t) ∂P = ⟪a, μ⟫) ↔ t = 0 ∧ b - a ∈ Lᗮ := by
  simp_rw [h.integral_inner_add_add_const, Submodule.mem_orthogonal', inner_sub_left, sub_eq_zero]
  refine ⟨fun H ↦ ?_, fun ⟨ht, H⟩ μ hμ ↦ by rw [ht, add_zero, H μ hμ]⟩
  have ht : t = 0 := by simpa using H 0 L.zero_mem
  exact ⟨ht, fun μ hμ ↦ by simpa [ht] using H μ hμ⟩

/-! ### Aitken's theorem -/

/-- If {lean}`S b₀ ∈ L`, then the variance of $`\langle b, Y \rangle`, for any {lean}`b` with
{lean}`b - b₀ ∈ Lᗮ`, is the variance of $`\langle b_0, Y \rangle` plus {lean}`⟪b - b₀, S (b - b₀)⟫`,
where $`Y = \mu + \varepsilon` and {lean}`S` is the covariance operator of {lean}`ε`. -/
theorem variance_inner_eq_add_of_apply_mem (h : IsCenteredWithCovariance ε S P) {b₀ b : F}
    (hb₀ : S b₀ ∈ L) (hb : b - b₀ ∈ Lᗮ) (μ : F) :
    Var[fun ω ↦ ⟪b, μ + ε ω⟫; P] =
      Var[fun ω ↦ ⟪b₀, μ + ε ω⟫; P] + ⟪b - b₀, S (b - b₀)⟫ := by
  rw [h.variance_inner_add, h.variance_inner_add,
    h.isSymmetric.inner_apply_self_eq_add_of_sub_mem_orthogonal hb₀ hb]

/-- *Aitken's theorem.* Let {lean}`ε` be a centred error with covariance operator {lean}`S`,
possibly singular, in a finite-dimensional space, let {lean}`L` be a subspace and {lean}`a`,
{lean}`μ` vectors, and put $`Y = \mu + \varepsilon`. There is a $`b_0` with $`b_0 - a \in L^\perp`
and $`S b_0 \in L` such that the variance of $`\langle b, Y \rangle`, for every $`b` with
$`b - a \in L^\perp`, is the variance of $`\langle b_0, Y \rangle` plus
$`\langle b - b_0, S(b - b_0) \rangle`. -/
theorem exists_forall_variance_inner_eq_add [FiniteDimensional ℝ F]
    (h : IsCenteredWithCovariance ε S P) (L : Submodule ℝ F) (a μ : F) :
    ∃ b₀, b₀ - a ∈ Lᗮ ∧ S b₀ ∈ L ∧ ∀ b, b - a ∈ Lᗮ →
      Var[fun ω ↦ ⟪b, μ + ε ω⟫; P] =
        Var[fun ω ↦ ⟪b₀, μ + ε ω⟫; P] + ⟪b - b₀, S (b - b₀)⟫ := by
  obtain ⟨b₀, ha, hb₀⟩ := h.isPositive.exists_sub_mem_orthogonal_apply_mem L a
  exact ⟨b₀, ha, hb₀, fun b hb ↦
    h.variance_inner_eq_add_of_apply_mem hb₀ (by simpa using Lᗮ.sub_mem hb ha) μ⟩

/-- *The criterion for least variance.* Let $`Y = \mu + \varepsilon`, where {lean}`ε` is centred
with covariance operator {lean}`S`, and let {lean}`L` be a subspace with an orthogonal projection,
for instance any subspace of a finite-dimensional space. The estimator $`\langle b, Y \rangle` has
least variance among the $`\langle b', Y \rangle` with $`b' - b \in L^\perp`, which are the linear
estimators with the same mean as $`\langle b, Y \rangle` for every mean vector in {lean}`L`, exactly
when {lean}`S b ∈ L`. -/
theorem forall_variance_inner_le_iff_apply_mem [L.HasOrthogonalProjection]
    (h : IsCenteredWithCovariance ε S P) {b : F} (μ : F) :
    (∀ b', b' - b ∈ Lᗮ → Var[fun ω ↦ ⟪b, μ + ε ω⟫; P] ≤ Var[fun ω ↦ ⟪b', μ + ε ω⟫; P]) ↔
      S b ∈ L := by
  constructor
  · intro H
    -- For `v ∈ Lᗮ`, testing `b + t • v` shows that `t = 0` minimises the second moment of
    -- `⟪b, ε⟫ + t ⟪v, ε⟫`, so `⟪b, ε⟫` and `⟪v, ε⟫` are orthogonal in `L²`.
    rw [← L.orthogonal_orthogonal, Submodule.mem_orthogonal']
    intro v hv
    rw [h.isSymmetric, ← h.integral_inner_mul_inner]
    refine (h.memLp_inner b).integral_mul_eq_zero_of_forall_integral_sq_le (h.memLp_inner v)
      fun t ↦ ?_
    have hle := H (b + t • v) (by simpa using Lᗮ.smul_mem t hv)
    rw [h.variance_inner_add, h.variance_inner_add, h.inner_apply_self, h.inner_apply_self] at hle
    simpa only [inner_add_left, real_inner_smul_left] using hle
  · intro hb b' hb'
    rw [h.variance_inner_eq_add_of_apply_mem hb hb' μ, le_add_iff_nonneg_right]
    exact h.isPositive.inner_nonneg_right _

omit [IsProbabilityMeasure P] in
/-- *Almost sure uniqueness of the best linear unbiased estimator.* Let $`Y = \mu + \varepsilon`
with $`\mu \in L` and {lean}`ε` centred with covariance operator {lean}`S`. If {lean}`b - b' ∈ Lᗮ`
and both {lean}`S b` and {lean}`S b'` lie in {lean}`L`, then
$`\langle b, Y \rangle = \langle b', Y \rangle` almost surely. -/
theorem inner_ae_eq_inner_of_apply_mem (h : IsCenteredWithCovariance ε S P) {b b' μ : F}
    (hμ : μ ∈ L) (hb : S b ∈ L) (hb' : S b' ∈ L) (hbb' : b - b' ∈ Lᗮ) :
    (fun ω ↦ ⟪b, μ + ε ω⟫) =ᵐ[P] fun ω ↦ ⟪b', μ + ε ω⟫ := by
  -- The coordinate `⟪b - b', ε⟫` has second moment `⟪b - b', S (b - b')⟫ = 0`.
  have h0 : ∫ ω, ⟪b - b', ε ω⟫ ^ 2 ∂P = 0 := by
    rw [← h.inner_apply_self, map_sub, h.isPositive.apply_eq_of_sub_mem_orthogonal hb hb' hbb',
      sub_self, inner_zero_right]
  have hae := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
    (h.memLp_inner (b - b')).integrable_sq).1 h0
  filter_upwards [hae] with ω hω
  rw [← sub_eq_zero, ← inner_sub_left, inner_add_right,
    Submodule.inner_left_of_mem_orthogonal hμ hbb', zero_add]
  exact sq_eq_zero_iff.1 hω

/-- *When least squares is best.* Let $`Y = \mu + \varepsilon`, where {lean}`ε` is centred with
covariance operator {lean}`S`, and let {lean}`L` be a subspace with an orthogonal projection, for
instance any subspace of a finite-dimensional space. The least-squares estimator
$`\langle P_L a, Y \rangle` has least variance among the unbiased linear estimators
$`\langle b, Y \rangle`, $`b - a \in L^\perp`, for every $`a`, exactly when {lean}`S` maps {lean}`L`
into itself. -/
theorem forall_variance_inner_starProjection_le_iff [L.HasOrthogonalProjection]
    (h : IsCenteredWithCovariance ε S P) (μ : F) :
    (∀ a b, b - a ∈ Lᗮ → Var[fun ω ↦ ⟪L.starProjection a, μ + ε ω⟫; P] ≤
        Var[fun ω ↦ ⟪b, μ + ε ω⟫; P]) ↔ L ∈ Module.End.invtSubmodule S := by
  rw [Module.End.mem_invtSubmodule_iff_forall_mem_of_mem]
  constructor
  · intro H m hm
    refine (h.forall_variance_inner_le_iff_apply_mem μ).1 fun b hb ↦ ?_
    simpa [L.starProjection_eq_self_iff.2 hm] using H m b hb
  · intro H a b hb
    refine (h.forall_variance_inner_le_iff_apply_mem μ).2
      (H _ (L.starProjection_apply_mem a)) b ?_
    simpa using Lᗮ.add_mem hb (L.sub_starProjection_mem_orthogonal a)

end TauCeti.IsCenteredWithCovariance
