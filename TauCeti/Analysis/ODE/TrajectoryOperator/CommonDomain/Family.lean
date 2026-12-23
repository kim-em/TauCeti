/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.TrajectoryOperator.CommonDomain
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import TauCeti.Analysis.Normed.Operator.Basic
import TauCeti.MeasureTheory.Function.Lp.Norm
import scripts.DocRoles

set_option doc.verso true

/-!
# Estimates for the trajectory operator of a family over a common domain

Let $`\iota`, a continuous $`\mathbb{R}`-linear map from $`D` to $`H`, embed a Banach space $`D`
into a Hilbert space $`H`, and let $`A`, a map from $`\mathbb{R}` to the continuous
$`\mathbb{R}`-linear maps from $`D` to $`H`, be an essentially bounded, strongly measurable family
of operators, given as a class in $`L^\infty(\mathbb{R}, D \to_{L[\mathbb{R}]} H)`. For
instance $`A(s)` can be an unbounded operator on $`H`, such as $`J \partial_t + S(s, t)`
acting on paths $`t \mapsto \xi(t)` with $`D = H^1` and $`H = L^2`, which is bounded
only as a map from its domain $`D`. The operator $`u \mapsto (\iota \circ u)' + A(s) u(s)` from
$`L^2(\mathbb{R}, D) \cap W^{1,2}(\mathbb{R}, H)` to $`L^2(\mathbb{R}, H)` is
{name}`TauCeti.WeakDerivStep.familyDomainTrajectoryOperator` applied to ι and A
({module}`TauCeti.Analysis.ODE.TrajectoryOperator.CommonDomain`); a constant coefficient $`A_0`
gives the autonomous operator {name}`TauCeti.WeakDerivStep.domainTrajectoryOperator` applied to ι
and A₀.

On the whole line in $`L^2`, the autonomous operator of an invertible $`\iota`-symmetric $`A_0`
($`\langle A_0 x, \iota y\rangle = \langle \iota x, A_0 y\rangle`) is invertible with inverse of
norm at most $`M = \max \|A_0^{-1}\| 1`. Comparing with it gives the estimates for a coefficient
that is close to $`A_0`, without any symmetry of $`A(s)` itself:

* if $`\|A(s) - A_0\| \le \delta` for almost every $`s` in a set $`S` and the path $`u` vanishes off
  $`S`, then $`(1 - M \delta) \|u\| \le M \|(\iota \circ u)' + A u\|`
  ({forward}`TauCeti.WeakDerivStep.mul_norm_le_mul_norm_familyDomainTrajectoryOperator`);
* if $`M \|A - A_0\|_{L^\infty} < 1`, the operator is invertible, with inverse of norm at most
  $`M / (1 - M \|A - A_0\|_{L^\infty})`
  ({forward}`TauCeti.WeakDerivStep.isInvertible_familyDomainTrajectoryOperator_of_mul_norm_sub_lt`
  and {forward}`TauCeti.WeakDerivStep.norm_inverse_familyDomainTrajectoryOperator_le`);
* if $`A(s)` converges to an invertible $`\iota`-symmetric $`B` as $`s \to \infty`, there are $`C`
  and $`T` with $`\|u\| \le C \|(\iota \circ u)' + A u\|` for every path $`u` vanishing on
  $`(-\infty, T)`
  ({forward (full := TauCeti.WeakDerivStep.exists_forall_norm_le_mul_norm_familyDomainTrajectoryOperator_of_tendsto_atTop)}`exists_forall_norm_le_mul_norm_familyDomainTrajectoryOperator_of_tendsto_atTop`),
  and likewise at $`-\infty`;
* if $`A(s)` converges along a filter to an $`\iota`-symmetric $`A_0` for which only
  $`A_0 - c \iota` is invertible, paths supported where $`A` is near $`A_0` satisfy
  $`\|u\| \le C (\|(\iota \circ u)' + A u\| + |c| \|\iota \circ u\|)`
  ({forward (full := TauCeti.WeakDerivStep.exists_mem_forall_norm_le_mul_norm_familyDomainTrajectoryOperator_add_of_tendsto)}`exists_mem_forall_norm_le_mul_norm_familyDomainTrajectoryOperator_add_of_tendsto`);
  along $`\mathcal{N} s_0` this is the estimate near a time $`s_0` at which $`A(s_0)` need not be
  invertible.

The last two estimates are the control of the ends and of finite times in the Fredholm theory of
$`\partial_s + A(s)` for a family with invertible limits $`A\pm`; they are spliced into the
semi-Fredholm estimate in
{module -checked}`TauCeti.Analysis.ODE.TrajectoryOperator.CommonDomain.Localization`, where the
compactness of $`D \to H` enters.

## Main declarations

* {forward}`TauCeti.WeakDerivStep.mul_norm_le_mul_norm_familyDomainTrajectoryOperator`: the estimate
  for paths supported where the coefficient is close to $`A_0`.
* {forward}`TauCeti.WeakDerivStep.isInvertible_familyDomainTrajectoryOperator_of_mul_norm_sub_lt`:
  invertibility near an invertible symmetric constant.
* {forward (full := TauCeti.WeakDerivStep.exists_mem_forall_norm_le_mul_norm_familyDomainTrajectoryOperator_of_tendsto)}`exists_mem_forall_norm_le_mul_norm_familyDomainTrajectoryOperator_of_tendsto`:
  the estimate for paths supported where $`A` is near its limit along a filter, with the versions
  {forward (full := TauCeti.WeakDerivStep.exists_forall_norm_le_mul_norm_familyDomainTrajectoryOperator_of_tendsto_atTop)}`exists_forall_norm_le_mul_norm_familyDomainTrajectoryOperator_of_tendsto_atTop`
  and {name}`TauCeti.WeakDerivStep` at the two ends.
* {forward (full := TauCeti.WeakDerivStep.exists_mem_forall_norm_le_mul_norm_familyDomainTrajectoryOperator_add_of_tendsto)}`exists_mem_forall_norm_le_mul_norm_familyDomainTrajectoryOperator_add_of_tendsto`:
  the same for a limit that is invertible only after subtracting a multiple of $`\iota`.

## References

* J. Robbin and D. Salamon, _The spectral flow and the Maslov index_, Bull. London Math. Soc.
  *27* (1995), 1–33, §3.
* D. Salamon, _Lectures on Floer homology_, IAS/Park City Math. Ser. *7* (1999), Lecture 2.
-/

public section

noncomputable section

namespace TauCeti.WeakDerivStep

open Filter _root_.MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Topology

section Symmetric

local notation "μ₀" => (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))

variable {D H : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [CompleteSpace D]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {ι A₀ : D →L[ℝ] H}

omit [CompleteSpace D] in
/-- If $`\|A(s) - A_0\| \le \delta` for almost every $`s` in {lean}`S` and the path {lean}`u`
vanishes almost everywhere off {lean}`S`, the operators of {lean}`A` and of the constant {lean}`A₀`
differ on {lean}`u` by at most $`\delta \|u\|`. -/
private theorem norm_familyDomainTrajectoryOperator_sub_domainTrajectoryOperator_le
    {A : Lp (D →L[ℝ] H) ∞ μ₀} {S : Set ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hA : ∀ᵐ s ∂volume, s ∈ S → ‖A s - A₀‖ ≤ δ)
    {u : WeakDerivStep volume ⊤ 2 (ι.compLpL 2 μ₀)}
    (hu : ∀ᵐ s ∂volume, s ∉ S → prev (ι.compLpL 2 μ₀) u s = 0) :
    ‖familyDomainTrajectoryOperator ι A u - domainTrajectoryOperator ι A₀ u‖ ≤ δ * ‖u‖ := by
  refine (Lp.norm_le_mul_norm_of_ae_le_mul (g := prev (ι.compLpL 2 μ₀) u) ?_).trans
    (mul_le_mul_of_nonneg_left (norm_prev_le _ u) hδ)
  filter_upwards [familyDomainTrajectoryOperator_sub_domainTrajectoryOperator_ae ι A A₀ u,
    ae_restrict_of_ae hA, ae_restrict_of_ae hu] with s hM hAs hus
  rw [hM]
  by_cases hs : s ∈ S
  · exact ((A s - A₀).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hAs hs) (norm_nonneg _))
  · rw [hus hs]; simp

/-- *Estimate near an invertible symmetric constant.* Let {lean}`A₀` be invertible and
{lean}`ι`-symmetric, and put $`M = \max \|A_0^{-1}\| 1`. If $`\|A(s) - A_0\| \le \delta` for almost
every $`s` in {lean}`S` and the path {lean}`u` vanishes almost everywhere off {lean}`S`, then
$`(1 - M \delta) \|u\| \le M \|(\iota \circ u)' + A u\|` on $`L^2(\mathbb{R})`. -/
theorem mul_norm_le_mul_norm_familyDomainTrajectoryOperator
    (hSymm : ∀ x y : D, ⟪A₀ x, ι y⟫_ℝ = ⟪ι x, A₀ y⟫_ℝ) (hA₀ : A₀.IsInvertible)
    {A : Lp (D →L[ℝ] H) ∞ μ₀} {S : Set ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hA : ∀ᵐ s ∂volume, s ∈ S → ‖A s - A₀‖ ≤ δ)
    {u : WeakDerivStep volume ⊤ 2 (ι.compLpL 2 μ₀)}
    (hu : ∀ᵐ s ∂volume, s ∉ S → prev (ι.compLpL 2 μ₀) u s = 0) :
    (1 - max ‖A₀.inverse‖ 1 * δ) * ‖u‖ ≤
      max ‖A₀.inverse‖ 1 * ‖familyDomainTrajectoryOperator ι A u‖ := by
  set M := max ‖A₀.inverse‖ 1
  have h₀ :=
    norm_le_max_mul_norm_domainTrajectoryOperator hSymm hA₀.norm_le_norm_inverse_mul_norm u
  have hdiff :=
    norm_familyDomainTrajectoryOperator_sub_domainTrajectoryOperator_le (ι := ι) hδ hA hu
  have htri : ‖domainTrajectoryOperator ι A₀ u‖ ≤
      ‖familyDomainTrajectoryOperator ι A u‖ + δ * ‖u‖ := by
    have := norm_sub_le (familyDomainTrajectoryOperator ι A u)
      (familyDomainTrajectoryOperator ι A u - domainTrajectoryOperator ι A₀ u)
    rw [sub_sub_cancel] at this
    linarith
  nlinarith [mul_le_mul_of_nonneg_left htri (zero_le_one.trans (le_max_right ‖A₀.inverse‖ 1))]

/-- *Invertibility near an invertible symmetric constant.* If {lean}`A₀` is invertible and
{lean}`ι`-symmetric and $`\max(\|A_0^{-1}\|, 1) \, \|A - A_0\|_{L^\infty} < 1`, then
$`u \mapsto (\iota \circ u)' + A u` is invertible from
$`L^2(\mathbb{R}, D) \cap W^{1,2}(\mathbb{R}, H)` onto $`L^2(\mathbb{R}, H)`. -/
theorem isInvertible_familyDomainTrajectoryOperator_of_mul_norm_sub_lt
    (hSymm : ∀ x y : D, ⟪A₀ x, ι y⟫_ℝ = ⟪ι x, A₀ y⟫_ℝ) (hA₀ : A₀.IsInvertible)
    {A : Lp (D →L[ℝ] H) ∞ μ₀}
    (h : max ‖A₀.inverse‖ 1 * ‖A - (memLp_top_const (μ := μ₀) A₀).toLp _‖ < 1) :
    (familyDomainTrajectoryOperator (p := 2) ι A).IsInvertible := by
  have hle := norm_familyDomainTrajectoryOperator_sub_le (p := 2) ι A
    ((memLp_top_const (μ := μ₀) A₀).toLp _)
  rw [familyDomainTrajectoryOperator_toLp_const] at hle
  exact (isInvertible_domainTrajectoryOperator hSymm hA₀).of_mul_norm_sub_lt
    (norm_inverse_domainTrajectoryOperator_le hSymm hA₀)
    ((mul_le_mul_of_nonneg_left hle (zero_le_one.trans (le_max_right _ _))).trans_lt h)

/-- Under the hypotheses of
{name}`isInvertible_familyDomainTrajectoryOperator_of_mul_norm_sub_lt`, with
$`M = \max \|A_0^{-1}\| 1`, the inverse of $`u \mapsto (\iota \circ u)' + A u` has norm at most
$`M / (1 - M \|A - A_0\|_{L^\infty})`. -/
theorem norm_inverse_familyDomainTrajectoryOperator_le
    (hSymm : ∀ x y : D, ⟪A₀ x, ι y⟫_ℝ = ⟪ι x, A₀ y⟫_ℝ) (hA₀ : A₀.IsInvertible)
    {A : Lp (D →L[ℝ] H) ∞ μ₀}
    (h : max ‖A₀.inverse‖ 1 * ‖A - (memLp_top_const (μ := μ₀) A₀).toLp _‖ < 1) :
    ‖(familyDomainTrajectoryOperator (p := 2) ι A).inverse‖ ≤
      max ‖A₀.inverse‖ 1 /
        (1 - max ‖A₀.inverse‖ 1 * ‖A - (memLp_top_const (μ := μ₀) A₀).toLp _‖) := by
  have hle := norm_familyDomainTrajectoryOperator_sub_le (p := 2) ι A
    ((memLp_top_const (μ := μ₀) A₀).toLp _)
  rw [familyDomainTrajectoryOperator_toLp_const] at hle
  replace hle := mul_le_mul_of_nonneg_left hle (zero_le_one.trans (le_max_right ‖A₀.inverse‖ 1))
  refine ((isInvertible_domainTrajectoryOperator hSymm hA₀).norm_inverse_le_of_mul_norm_sub_lt
    (norm_inverse_domainTrajectoryOperator_le hSymm hA₀) (lt_of_le_of_lt hle h)).trans ?_
  exact div_le_div_of_nonneg_left (by positivity) (sub_pos.2 h) (by linarith)

/-- *The estimate along a filter.* If $`A(s)` converges along a filter {lean}`l` on $`\mathbb{R}` to
an invertible {lean}`ι`-symmetric operator {lean}`A₀`, there are a set $`S \in l` and a constant
$`C` with $`\|u\| \le C \|(\iota \circ u)' + A u\|` on $`L^2(\mathbb{R})` for every path $`u`
vanishing almost everywhere off $`S`. -/
theorem exists_mem_forall_norm_le_mul_norm_familyDomainTrajectoryOperator_of_tendsto
    (hSymm : ∀ x y : D, ⟪A₀ x, ι y⟫_ℝ = ⟪ι x, A₀ y⟫_ℝ) (hA₀ : A₀.IsInvertible)
    {A : ℝ → D →L[ℝ] H} {AL : Lp (D →L[ℝ] H) ∞ μ₀} (hAL : AL =ᵐ[μ₀] A) {l : Filter ℝ}
    (hA : Tendsto A l (𝓝 A₀)) :
    ∃ C : ℝ, ∃ S ∈ l, ∀ u : WeakDerivStep volume ⊤ 2 (ι.compLpL 2 μ₀),
      (∀ᵐ s ∂volume, s ∉ S → prev (ι.compLpL 2 μ₀) u s = 0) →
        ‖u‖ ≤ C * ‖familyDomainTrajectoryOperator ι AL u‖ := by
  set M := max ‖A₀.inverse‖ 1
  have hM : 0 < M := by positivity
  have hδ : 0 < (2 * M)⁻¹ := by positivity
  refine ⟨2 * M, {s | ‖A s - A₀‖ ≤ (2 * M)⁻¹},
    (hA.eventually (Metric.closedBall_mem_nhds A₀ hδ)).mono fun s hs ↦ by
      simpa [dist_eq_norm] using hs, fun u hu ↦ ?_⟩
  have hae : ae volume = ae μ₀ := by simp
  have hAs : ∀ᵐ s ∂volume, s ∈ {s | ‖A s - A₀‖ ≤ (2 * M)⁻¹} → ‖AL s - A₀‖ ≤ (2 * M)⁻¹ := by
    filter_upwards [hAL.filter_mono hae.le] with s hs h
    rwa [hs]
  have := mul_norm_le_mul_norm_familyDomainTrajectoryOperator hSymm hA₀ hδ.le hAs hu
  rw [show M * (2 * M)⁻¹ = 1 / 2 by field_simp] at this
  linarith

/-- *The estimate along a filter, for a limit that is invertible after a shift.* If $`A(s)`
converges along a filter {lean}`l` on $`\mathbb{R}` to an {lean}`ι`-symmetric operator {lean}`A₀`
for which $`A_0 - c \iota` is invertible, there are a set $`S \in l` and a constant $`C` with
$`\|u\| \le C (\|(\iota \circ u)' + A u\| + |c| \|\iota \circ u\|)` on $`L^2(\mathbb{R})` for every
path $`u` vanishing almost everywhere off $`S`. For $`c = 0` this is
{name}`exists_mem_forall_norm_le_mul_norm_familyDomainTrajectoryOperator_of_tendsto`; for
$`l = \mathcal{N} s_0` it is the local estimate near a time $`s_0` at which $`A(s_0)` need not be
invertible. -/
theorem exists_mem_forall_norm_le_mul_norm_familyDomainTrajectoryOperator_add_of_tendsto
    (hSymm : ∀ x y : D, ⟪A₀ x, ι y⟫_ℝ = ⟪ι x, A₀ y⟫_ℝ) {c : ℝ} (hc : (A₀ - c • ι).IsInvertible)
    {A : ℝ → D →L[ℝ] H} {AL : Lp (D →L[ℝ] H) ∞ μ₀} (hAL : AL =ᵐ[μ₀] A) {l : Filter ℝ}
    (hA : Tendsto A l (𝓝 A₀)) :
    ∃ C : ℝ, ∃ S ∈ l, ∀ u : WeakDerivStep volume ⊤ 2 (ι.compLpL 2 μ₀),
      (∀ᵐ s ∂volume, s ∉ S → prev (ι.compLpL 2 μ₀) u s = 0) →
        ‖u‖ ≤ C * (‖familyDomainTrajectoryOperator ι AL u‖ +
          |c| * ‖ι.compLpL 2 μ₀ (prev (ι.compLpL 2 μ₀) u)‖) := by
  set cι := (memLp_top_const (μ := μ₀) (c • ι)).toLp _
  have hSymm' (x y : D) : ⟪(A₀ - c • ι) x, ι y⟫_ℝ = ⟪ι x, (A₀ - c • ι) y⟫_ℝ := by
    simp only [sub_apply, smul_apply, inner_sub_left, inner_sub_right, inner_smul_left,
      inner_smul_right, hSymm x y, RCLike.conj_to_real]
  have hAL' : AL - cι =ᵐ[μ₀] fun s ↦ A s - c • ι := by
    filter_upwards [Lp.coeFn_sub AL cι, hAL, (memLp_top_const (μ := μ₀) (c • ι)).coeFn_toLp]
      with s h₁ h₂ h₃
    rw [h₁, Pi.sub_apply, h₂, h₃]
  obtain ⟨C, S, hS, hC⟩ :=
    exists_mem_forall_norm_le_mul_norm_familyDomainTrajectoryOperator_of_tendsto hSymm' hc hAL'
      (hA.sub_const (c • ι))
  refine ⟨|C|, S, hS, fun u hu ↦ (hC u hu).trans ?_⟩
  -- Shifting the coefficient by `c ι` subtracts `c (ι ∘ u)` from the operator.
  have hshift : familyDomainTrajectoryOperator ι (AL - cι) u =
      familyDomainTrajectoryOperator ι AL u - c • ι.compLpL 2 μ₀ (prev _ u) := by
    have h := congrArg (· u) (familyDomainTrajectoryOperator_sub (p := 2) ι AL (AL - cι))
    rw [sub_sub_cancel, Lp.operatorMultiplication_of_ae_eq_const
      (memLp_top_const (μ := μ₀) (c • ι)).coeFn_toLp, ContinuousLinearMap.smul_compLpL] at h
    simp only [sub_apply, ContinuousLinearMap.comp_apply, prevL_apply, smul_apply] at h
    rw [← h, sub_sub_cancel]
  rw [hshift]
  refine (mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _)).trans
    (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (abs_nonneg C))
  rw [norm_smul, Real.norm_eq_abs]

/-- *The estimate at $`+\infty`.* If $`A(s)` converges as $`s \to \infty` to an invertible
{lean}`ι`-symmetric operator {lean}`B`, there are $`C` and $`T` with
$`\|u\| \le C \|(\iota \circ u)' + A u\|` on $`L^2(\mathbb{R})` for every path $`u` vanishing almost
everywhere on $`(-\infty, T)`. -/
theorem exists_forall_norm_le_mul_norm_familyDomainTrajectoryOperator_of_tendsto_atTop
    {B : D →L[ℝ] H} (hSymm : ∀ x y : D, ⟪B x, ι y⟫_ℝ = ⟪ι x, B y⟫_ℝ)
    (hB : B.IsInvertible) {A : ℝ → D →L[ℝ] H} {AL : Lp (D →L[ℝ] H) ∞ μ₀} (hAL : AL =ᵐ[μ₀] A)
    (hA : Tendsto A atTop (𝓝 B)) :
    ∃ C T : ℝ, ∀ u : WeakDerivStep volume ⊤ 2 (ι.compLpL 2 μ₀),
      (∀ᵐ s ∂volume, s < T → prev (ι.compLpL 2 μ₀) u s = 0) →
        ‖u‖ ≤ C * ‖familyDomainTrajectoryOperator ι AL u‖ := by
  obtain ⟨C, S, hS, hC⟩ :=
    exists_mem_forall_norm_le_mul_norm_familyDomainTrajectoryOperator_of_tendsto hSymm hB hAL hA
  obtain ⟨T, hT⟩ := mem_atTop_sets.1 hS
  exact ⟨C, T, fun u hu ↦ hC u (hu.mono fun s hs hsS ↦
    hs (lt_of_not_ge fun h ↦ hsS (hT s h)))⟩

/-- *The estimate at $`-\infty`.* If $`A(s)` converges as $`s \to -\infty` to an invertible
{lean}`ι`-symmetric operator {lean}`B`, there are $`C` and $`T` with
$`\|u\| \le C \|(\iota \circ u)' + A u\|` on $`L^2(\mathbb{R})` for every path $`u` vanishing almost
everywhere on $`(T, \infty)`. -/
theorem exists_forall_norm_le_mul_norm_familyDomainTrajectoryOperator_of_tendsto_atBot
    {B : D →L[ℝ] H} (hSymm : ∀ x y : D, ⟪B x, ι y⟫_ℝ = ⟪ι x, B y⟫_ℝ)
    (hB : B.IsInvertible) {A : ℝ → D →L[ℝ] H} {AL : Lp (D →L[ℝ] H) ∞ μ₀} (hAL : AL =ᵐ[μ₀] A)
    (hA : Tendsto A atBot (𝓝 B)) :
    ∃ C T : ℝ, ∀ u : WeakDerivStep volume ⊤ 2 (ι.compLpL 2 μ₀),
      (∀ᵐ s ∂volume, T < s → prev (ι.compLpL 2 μ₀) u s = 0) →
        ‖u‖ ≤ C * ‖familyDomainTrajectoryOperator ι AL u‖ := by
  obtain ⟨C, S, hS, hC⟩ :=
    exists_mem_forall_norm_le_mul_norm_familyDomainTrajectoryOperator_of_tendsto hSymm hB hAL hA
  obtain ⟨T, hT⟩ := mem_atBot_sets.1 hS
  exact ⟨C, T, fun u hu ↦ hC u (hu.mono fun s hs hsS ↦
    hs (lt_of_not_ge fun h ↦ hsS (hT s h)))⟩

end Symmetric

end TauCeti.WeakDerivStep
