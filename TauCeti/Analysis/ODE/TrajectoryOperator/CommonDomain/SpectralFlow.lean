/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.EnergyEstimate.SpectralFlow
public import TauCeti.Analysis.ODE.TrajectoryOperator.CommonDomain.IndexLocalization
public import TauCeti.Analysis.ODE.TrajectoryOperator.CommonDomain.Prod
public import TauCeti.Analysis.Fredholm.Spectral.CommonDomain.Prod
import TauCeti.Analysis.Fredholm.Spectral.CommonDomain.Conjugation
import TauCeti.Analysis.Normed.Group.Basic
import TauCeti.Analysis.Normed.Operator.Spectrum
import TauCeti.Analysis.ODE.TrajectoryOperator.CommonDomain.Conjugation
import TauCeti.Analysis.ODE.TrajectoryOperator.CommonDomain.Identity
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import scripts.DocRoles

set_option doc.verso true

/-!
# The index of the trajectory operator over a common domain and the spectral flow

Let $`\iota : D \to H`, a continuous $`\mathbb{R}`-linear map, be a compact operator from a Banach
space into a Hilbert space, and let $`A` be a continuous path of $`\iota`-symmetric operators
$`D \to H` with invertible limits at $`\pm\infty`, which differs from its limit at $`\infty` on
every bounded interval by operators bounded through $`\iota`. Over the common domain $`D`, the
operator $`D_A u = (\iota \circ u)' + A u` from $`L^2(\mathbb{R}, D) \cap W^{1,2}(\mathbb{R}, H)` to
$`L^2(\mathbb{R}, H)` ({name}`TauCeti.WeakDerivStep.familyDomainTrajectoryOperator`) is then
Fredholm ({name}`TauCeti.WeakDerivStep.isFredholm_familyDomainTrajectoryOperator`). The index
formula of Robbin and Salamon identifies its index with the spectral flow
$`\operatorname{domainSpectralFlow}(\iota, A, a, b)` of $`A` over any interval $`[a, b]` outside
which $`A` is invertible. In the convention of the operator $`d/ds - A`, whose coefficient is $`-A`,
this is the formula $`\operatorname{ind}(\partial_s - A) = -\operatorname{SF}(A)` for the linearized
Floer operator. This file proves, for the paths whose crossings stay in a finite-dimensional block,
that the index is the spectral flow over $`[a, b]` for every $`a` far enough to the left and every
$`b` far enough to the right. The general formula, for every continuous path, is
{name (scope := "TauCeti.Analysis.ODE.TrajectoryOperator.CommonDomain.ContinuousPath")}`TauCeti.WeakDerivStep.index_familyDomainTrajectoryOperator_eq_domainSpectralFlow`,
in {module -checked}`TauCeti.Analysis.ODE.TrajectoryOperator.CommonDomain.ContinuousPath`.

* *Finite-dimensional paths.* For a continuous path of symmetric operators on a finite-dimensional
  real inner product space $`E` with invertible limits, the index of $`D_A` over the common domain
  $`E` is the spectral flow {name}`TauCeti.domainSpectralFlow` of $`1`, $`A`, $`a` and $`b` for all
  $`a` far enough to the left and $`b` far enough to the right
  ({forward (full := TauCeti.WeakDerivStep.eventually_index_familyDomainTrajectoryOperator_one_eq_domainSpectralFlow)}`eventually_index_familyDomainTrajectoryOperator_one_eq_domainSpectralFlow`
  in the namespace {name}`TauCeti.WeakDerivStep`). This combines the index formula for bounded paths
  in finite dimensions,
  {name}`TauCeti.WeakDerivStep.eventually_index_trajectoryOperator_eq_spectralFlow`, with the
  comparison {name}`TauCeti.WeakDerivStep.index_familyDomainTrajectoryOperator_one` of the two
  indices and the comparison {name}`TauCeti.domainSpectralFlow_one` of the two spectral flows.
* *Splitting off an invertible block.* Let $`A_1` be such a finite-dimensional path, and let $`A_2`
  be a continuous path of $`\iota`-symmetric operators $`D \to H` which is invertible at every time,
  with invertible limits, and which differs from its limit at $`\infty` on every bounded interval by
  operators bounded through $`\iota`. Over the common domain $`E \oplus D` embedded by
  $`1 \oplus \iota`, the index of $`D_{A_1 \oplus A_2}` is the spectral flow of $`A_1 \oplus A_2`
  from $`a` to $`b` for all $`a` far enough to the left and $`b` far enough to the right
  ({forward (full := TauCeti.WeakDerivStep.eventually_index_familyDomainTrajectoryOperator_withLpProdMap_eq_domainSpectralFlow)}`eventually_index_familyDomainTrajectoryOperator_withLpProdMap_eq_domainSpectralFlow`
  in the namespace {name}`TauCeti.WeakDerivStep`). Both the index and the spectral flow are additive
  under direct sums
  ({name}`TauCeti.WeakDerivStep.index_familyDomainTrajectoryOperator_withLpProdMap`,
  {name}`TauCeti.domainSpectralFlow_withLpProdMap`), the invertible block contributes to neither
  ({name}`TauCeti.WeakDerivStep.index_familyDomainTrajectoryOperator_eq_zero_of_forall_isInvertible`,
  {name}`TauCeti.domainSpectralFlow_eq_zero_of_forall_isInvertible`), and the finite-dimensional
  block is the previous case.
* *Changing the trivialization.* If an isomorphism $`W : D \simeq D'` and an isometry
  $`U : H \simeq K` intertwine $`\iota` and $`\iota' : D' \to K`, the formula for a path $`A`
  follows from the formula for the conjugated path $`U \circ A(s) \circ W^{-1}`
  ({forward (full := TauCeti.WeakDerivStep.eventually_index_familyDomainTrajectoryOperator_eq_domainSpectralFlow_of_comp_comp_symm)}`eventually_index_familyDomainTrajectoryOperator_eq_domainSpectralFlow_of_comp_comp_symm`
  in the namespace {name}`TauCeti.WeakDerivStep`), since both the index and the spectral flow are
  unchanged by the conjugation
  ({name}`TauCeti.WeakDerivStep.index_familyDomainTrajectoryOperator_comp_comp_symm`,
  {name}`TauCeti.domainSpectralFlow_comp_comp_symm`).

The block form is the local normal form of the index formula: near a crossing $`B_0`, the kernel of
$`B_0` is finite-dimensional, and splitting it off leaves a block on which the path stays
invertible.

## References

* J. Robbin and D. Salamon, _The spectral flow and the Maslov index_, Bull. London Math. Soc.
  *27* (1995), 1--33, §4.
-/

public section

namespace TauCeti.WeakDerivStep

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Topology

local notation "μ₀" => (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))

/-! ### Finite-dimensional paths -/

section FiniteDimensional

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {A : ℝ → E →L[ℝ] E}

/-- *The index is the spectral flow, on a finite-dimensional common domain.* Let {lean}`A` be a
continuous path of symmetric operators on a finite-dimensional real inner product space {lean}`E`,
with invertible limits at $`\pm\infty`. Over the common domain {lean}`E` embedded in itself by the
identity, for every $`a` far enough to the left and every $`b` far enough to the right, the index of
$`u \mapsto (1 \circ u)' + A u` from $`L^2(\mathbb{R}, E) \cap W^{1,2}(\mathbb{R}, E)` to
$`L^2(\mathbb{R}, E)` is the spectral flow {name}`TauCeti.domainSpectralFlow` of $`1`, $`A`, $`a`
and $`b`. -/
theorem eventually_index_familyDomainTrajectoryOperator_one_eq_domainSpectralFlow
    (hA : Continuous A) (hsym : ∀ s, (A s : E →ₗ[ℝ] E).IsSymmetric) {Bbot Btop : E →L[ℝ] E}
    (hBbot : Bbot.IsInvertible) (hBtop : Btop.IsInvertible) (hbot : Tendsto A atBot (𝓝 Bbot))
    (htop : Tendsto A atTop (𝓝 Btop)) (AL : Lp (E →L[ℝ] E) ∞ μ₀) (hAL : AL =ᵐ[μ₀] A) :
    ∀ᶠ ab in atBot ×ˢ atTop,
      (familyDomainTrajectoryOperator (p := 2) (1 : E →L[ℝ] E) AL).index =
        domainSpectralFlow 1 A ab.1 ab.2 := by
  -- Both limits are bounded below by `α = (‖Bbot⁻¹‖ + ‖Btop⁻¹‖ + 1)⁻¹`.
  have hle {B : E →L[ℝ] E} (hB : B.IsInvertible) (hle : ‖B.inverse‖ ≤ ‖Bbot.inverse‖ +
      ‖Btop.inverse‖) (v : E) : (‖Bbot.inverse‖ + ‖Btop.inverse‖ + 1)⁻¹ * ‖v‖ ≤ ‖B v‖ := by
    rw [inv_mul_le_iff₀ (by positivity)]
    exact (hB.norm_le_norm_inverse_mul_norm v).trans (by gcongr; linarith)
  filter_upwards [eventually_index_trajectoryOperator_eq_spectralFlow hA hsym (by positivity)
      (hle hBbot (le_add_of_nonneg_right (norm_nonneg _)))
      (hle hBtop (le_add_of_nonneg_left (norm_nonneg _))) hbot htop AL hAL,
    (eventually_le_atBot 0).prod_mk (eventually_ge_atTop 0)] with ⟨a, b⟩ hab ⟨ha, hb⟩
  rw [index_familyDomainTrajectoryOperator_one, hab,
    domainSpectralFlow_one (ha.trans hb) hA.continuousOn
      fun t _ ↦ ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.2 (hsym t)]

end FiniteDimensional

/-! ### Paths splitting off an invertible block -/

section Block

variable {E D H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [CompleteSpace D] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H] {ι : D →L[ℝ] H} {A₁ : ℝ → E →L[ℝ] E}
  {A₂ : ℝ → D →L[ℝ] H}

/-- *The index is the spectral flow, for paths whose crossings lie in a finite-dimensional block.*
Let $`\iota : D \to H` be a compact operator from a Banach space into a Hilbert space. Let
{lean}`A₁` be a continuous path of symmetric operators on a finite-dimensional real inner product
space {lean}`E`, and {lean}`A₂` a continuous path of {lean}`ι`-symmetric operators $`D \to H` which
is invertible at every time. Suppose that both have invertible limits at $`\pm\infty`, and that
{lean}`A₂` differs from its limit at $`\infty` on every bounded interval by operators bounded
through {lean}`ι`, as in {name}`TauCeti.WeakDerivStep.isFredholm_familyDomainTrajectoryOperator`.
Over the common domain $`E \oplus D` embedded by $`1 \oplus \iota`, for every $`a` far enough to the
left and every $`b` far enough to the right, the index of
$`u \mapsto ((1 \oplus \iota) \circ u)' + (A_1 \oplus A_2) u` is the spectral flow of
$`A_1 \oplus A_2` from $`a` to $`b`. -/
theorem eventually_index_familyDomainTrajectoryOperator_withLpProdMap_eq_domainSpectralFlow
    (hι : IsCompactOperator ι) (hA₁ : Continuous A₁) (hA₂ : Continuous A₂)
    (hsym₁ : ∀ s, (A₁ s : E →ₗ[ℝ] E).IsSymmetric)
    (hSymm₂ : ∀ s x y, ⟪A₂ s x, ι y⟫_ℝ = ⟪ι x, A₂ s y⟫_ℝ) (hInv₂ : ∀ s, (A₂ s).IsInvertible)
    {B₁bot B₁top : E →L[ℝ] E} {B₂bot B₂top : D →L[ℝ] H} (hB₁bot : B₁bot.IsInvertible)
    (hB₁top : B₁top.IsInvertible) (hB₂bot : B₂bot.IsInvertible) (hB₂top : B₂top.IsInvertible)
    (hbot₁ : Tendsto A₁ atBot (𝓝 B₁bot)) (htop₁ : Tendsto A₁ atTop (𝓝 B₁top))
    (hbot₂ : Tendsto A₂ atBot (𝓝 B₂bot)) (htop₂ : Tendsto A₂ atTop (𝓝 B₂top))
    (hc : ∀ T, ∃ c, ∀ᵐ s ∂volume, s ∈ Ioo (-T) T → ∀ x, ‖(A₂ s - B₂top) x‖ ≤ c * ‖ι x‖)
    (AL : Lp (WithLp 2 (E × D) →L[ℝ] WithLp 2 (E × H)) ∞ μ₀)
    (hAL : AL =ᵐ[μ₀] fun s ↦ (A₁ s).withLpProdMap 2 (A₂ s)) :
    ∀ᶠ ab in atBot ×ˢ atTop,
      (familyDomainTrajectoryOperator (p := 2) ((1 : E →L[ℝ] E).withLpProdMap 2 ι) AL).index =
        domainSpectralFlow ((1 : E →L[ℝ] E).withLpProdMap 2 ι)
          (fun s ↦ (A₁ s).withLpProdMap 2 (A₂ s)) ab.1 ab.2 := by
  -- The `L∞` classes of the two blocks.
  obtain ⟨C₁, hC₁⟩ := exists_forall_norm_le_of_tendsto hA₁ hbot₁ htop₁
  obtain ⟨C₂, hC₂⟩ := exists_forall_norm_le_of_tendsto hA₂ hbot₂ htop₂
  have hm₁ : MemLp A₁ ∞ μ₀ := memLp_top_of_bound hA₁.aestronglyMeasurable C₁ (.of_forall hC₁)
  have hm₂ : MemLp A₂ ∞ μ₀ := memLp_top_of_bound hA₂.aestronglyMeasurable C₂ (.of_forall hC₂)
  have hsplit : ∀ᵐ s ∂μ₀, AL s = (hm₁.toLp A₁ s).withLpProdMap 2 (hm₂.toLp A₂ s) := by
    filter_upwards [hAL, hm₁.coeFn_toLp, hm₂.coeFn_toLp] with s h h₁ h₂
    rw [h, h₁, h₂]
  -- The finite-dimensional block is Fredholm, and every large shift of it is invertible.
  have hι₁ : IsCompactOperator (1 : E →L[ℝ] E) :=
    (isCompactOperator_id_iff_finiteDimensional (𝕜 := ℝ)).2 inferInstance
  have hSymm₁ (s : ℝ) (x y : E) :
      ⟪A₁ s x, (1 : E →L[ℝ] E) y⟫_ℝ = ⟪(1 : E →L[ℝ] E) x, A₁ s y⟫_ℝ := by
    simpa using hsym₁ s x y
  have hF₁ : (familyDomainTrajectoryOperator (p := 2) (1 : E →L[ℝ] E) (hm₁.toLp A₁)).IsFredholm :=
    isFredholm_familyDomainTrajectoryOperator_of_forall_symm hι₁ hSymm₁ hB₁bot hB₁top
      hm₁.coeFn_toLp hbot₁ htop₁ fun _ ↦ ⟨C₁ + ‖B₁top‖, .of_forall fun s _ x ↦
        calc ‖(A₁ s - B₁top) x‖ ≤ ‖A₁ s - B₁top‖ * ‖x‖ := (A₁ s - B₁top).le_opNorm x
          _ ≤ (C₁ + ‖B₁top‖) * ‖x‖ := by
            gcongr
            exact (norm_sub_le _ _).trans (by gcongr; exact hC₁ s)⟩
  have h₀₁ (t : ℝ) : ∃ c₀ : ℝ, (c₀ • (1 : E →L[ℝ] E) - A₁ t).IsInvertible :=
    ⟨‖A₁ t‖ + 1, ContinuousLinearMap.isInvertible_smul_one_sub_of_norm_lt <| by
      rw [Real.norm_of_nonneg (by positivity)]
      linarith⟩
  -- The invertible block is Fredholm and contributes neither index nor spectral flow.
  have hF₂ := isFredholm_familyDomainTrajectoryOperator_of_forall_symm hι hSymm₂ hB₂bot hB₂top
    hm₂.coeFn_toLp hbot₂ htop₂ hc
  have hind₂ := index_familyDomainTrajectoryOperator_eq_zero_of_forall_isInvertible hι hA₂ hSymm₂
    hInv₂ hB₂bot hB₂top hm₂.coeFn_toLp hbot₂ htop₂ hc
  filter_upwards [eventually_index_familyDomainTrajectoryOperator_one_eq_domainSpectralFlow hA₁
      hsym₁ hB₁bot hB₁top hbot₁ htop₁ (hm₁.toLp A₁) hm₁.coeFn_toLp,
    (eventually_le_atBot 0).prod_mk (eventually_ge_atTop 0)] with ⟨a, b⟩ h₁ ⟨ha, hb⟩
  have hab : a ≤ b := ha.trans hb
  rw [index_familyDomainTrajectoryOperator_withLpProdMap 1 ι hsplit hF₁ hF₂, hind₂, add_zero, h₁,
    domainSpectralFlow_withLpProdMap hab hι₁ hι hA₁.continuousOn hA₂.continuousOn
      (fun t _ ↦ hSymm₁ t) (fun t _ ↦ hSymm₂ t) (fun t _ ↦ h₀₁ t)
      (fun t _ ↦ ⟨0, by simpa [ContinuousLinearMap.isInvertible_neg_iff] using hInv₂ t⟩),
    domainSpectralFlow_eq_zero_of_forall_isInvertible hι hab hA₂.continuousOn (fun t _ ↦ hSymm₂ t)
      fun t _ ↦ hInv₂ t, add_zero]

end Block

/-! ### Changing the trivialization -/

section Conjugation

variable {D H D' K : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H] [NormedAddCommGroup D'] [NormedSpace ℝ D']
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K] {ι : D →L[ℝ] H}
  {ι' : D' →L[ℝ] K}

/-- *Transport of the index formula along a change of trivialization.* If $`W : D \simeq D'` and the
isometry $`U : H \simeq K` intertwine {lean}`ι` and {lean}`ι'`, and the index formula holds for the
conjugated path $`U \circ A(s) \circ W^{-1}`, then it holds for {lean}`A`. -/
theorem eventually_index_familyDomainTrajectoryOperator_eq_domainSpectralFlow_of_comp_comp_symm
    (W : D ≃L[ℝ] D') (U : H ≃ₗᵢ[ℝ] K)
    (hUV : ι' ∘L (W : D →L[ℝ] D') = (U : H →L[ℝ] K) ∘L ι) {A : ℝ → D →L[ℝ] H}
    (AL : Lp (D →L[ℝ] H) ∞ μ₀) (hAL : AL =ᵐ[μ₀] A)
    (h : ∀ AL' : Lp (D' →L[ℝ] K) ∞ μ₀,
      AL' =ᵐ[μ₀] (fun s ↦ (U : H →L[ℝ] K) ∘L A s ∘L (W.symm : D' →L[ℝ] D)) →
        ∀ᶠ ab in atBot ×ˢ atTop, (familyDomainTrajectoryOperator (p := 2) ι' AL').index =
          domainSpectralFlow ι' (fun s ↦ (U : H →L[ℝ] K) ∘L A s ∘L (W.symm : D' →L[ℝ] D))
            ab.1 ab.2) :
    ∀ᶠ ab in atBot ×ˢ atTop, (familyDomainTrajectoryOperator (p := 2) ι AL).index =
      domainSpectralFlow ι A ab.1 ab.2 := by
  -- The `L∞` class of the conjugated path is the image of `AL` under `X ↦ U ∘ X ∘ W⁻¹`.
  set L := (ContinuousLinearMap.compL ℝ D' H K (U : H →L[ℝ] K)).comp
    ((ContinuousLinearMap.compL ℝ D' D H).flip (W.symm : D' →L[ℝ] D))
  have hL : L.compLpL ∞ μ₀ AL =ᵐ[μ₀]
      fun s ↦ (U : H →L[ℝ] K) ∘L A s ∘L (W.symm : D' →L[ℝ] D) := by
    filter_upwards [L.coeFn_compLpL AL, hAL] with s h₁ h₂
    rw [h₁, h₂]
    simp [L]
  filter_upwards [h _ hL] with ab hab
  rw [← index_familyDomainTrajectoryOperator_comp_comp_symm W U.toContinuousLinearEquiv hUV
    (by filter_upwards [hL, hAL] with s h₁ h₂; rw [h₁, h₂]), hab,
    domainSpectralFlow_comp_comp_symm (fun _ ↦ U) (fun _ ↦ W) fun _ _ ↦ hUV]

end Conjugation

end TauCeti.WeakDerivStep
