/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Topology.DiscreteSubset
public import TauCeti.Analysis.Analytic.Order
public import TauCeti.Analysis.Normed.Operator.Basic
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import scripts.DocRoles

set_option doc.verso true

/-!
# Unique continuation from a similarity factorization

The vector similarity principle (McDuff–Salamon, Theorem 2.3.5) writes a solution $`\xi` of a linear
Cauchy–Riemann equation near each of its zeros $`z_0` as $`\xi = \Phi \sigma`, with $`\Phi` a
continuous family of invertible real-linear maps and $`\sigma` holomorphic. This file derives the
consequences of that factorization shape alone, without reference to the equation:
{forward_lean}`TauCeti.HasSimilarityFactorizationAt ξ z₀` asks for such $`\Phi` and $`\sigma` near
$`z_0`, with $`\Phi` continuous at $`z_0` and invertible there and $`\sigma` complex analytic at
$`z_0`.

Since $`\Phi` is invertible near $`z_0` with locally bounded inverse, $`\|\xi\|` and $`\|\sigma\|`
are comparable near $`z_0` ({name}`TauCeti.isTheta_clm_apply_of_isUnit`, in
{module}`TauCeti.Analysis.Normed.Operator.Basic`), so $`\xi` inherits from $`\sigma` the zero
structure of a holomorphic function. For a continuous $`\xi` on an open preconnected
$`\Omega \subseteq \mathbb{C}` that admits a factorization at every zero in $`\Omega`:

* a solution vanishing on a nonempty open subset of $`\Omega`, or near one point, vanishes on
  $`\Omega` ({forward}`TauCeti.eqOn_zero_of_hasSimilarityFactorizationAt_of_eqOn_zero`,
  {forward}`TauCeti.eqOn_zero_of_hasSimilarityFactorizationAt_of_eventually_eq_zero`);
* a solution vanishing to infinite order at one point, $`\xi = O(\|z - z_0\|^n)` for every $`n`,
  vanishes on $`\Omega`
  ({forward}`TauCeti.eqOn_zero_of_hasSimilarityFactorizationAt_of_forall_isBigO`);
* otherwise the zeros are isolated
  ({forward}`TauCeti.eventually_ne_zero_of_hasSimilarityFactorizationAt`,
  {forward}`TauCeti.setOf_ne_zero_mem_codiscreteWithin_of_hasSimilarityFactorizationAt`) and each
  zero $`z_0` has a finite positive order $`m`, the analytic order of $`\sigma` at $`z_0` for any
  factorization, characterized by $`\|\xi(z)\| \asymp \|z - z_0\|^m`
  ({forward}`TauCeti.exists_analyticOrderAt_eq_of_hasSimilarityFactorizationAt`). That the order
  does not depend on the factorization is
  {forward}`TauCeti.analyticOrderAt_eq_of_eventually_eq_clm_apply`.

When the family $`\Psi` is complex-linear, the factorization $`\eta = \Psi \sigma` determines a
leading term: either $`\eta` vanishes near $`z_0`, or
$`\eta z = (z - z_0)^m \cdot c + o(\|z - z_0\|^m)` with $`c \ne 0`, where $`c` is $`\Psi z_0`
applied to the leading coefficient of $`\sigma`. Here $`\Psi z_0` need only be injective
({forward}`TauCeti.eventually_eq_zero_or_exists_isLittleO_sub_pow_smul_of_eventually_eq_clm_apply`).

A scalar power factorization $`f(w) = (w - z_0)^m v(w)` at a zero $`z_0`, with $`v` continuous and
nonzero at $`z_0`, is itself a similarity factorization with $`\Phi = v \cdot id` and
$`\sigma = (\cdot - z_0)^m`
({forward}`TauCeti.hasSimilarityFactorizationAt_of_eventually_eq_pow_mul`). Then $`m` is positive
({forward}`TauCeti.pos_of_eventually_eq_pow_mul`), $`\|f(w)\| \asymp \|w - z_0\|^m`
({forward}`TauCeti.isTheta_pow_of_eventually_eq_pow_mul`), and $`m` is the analytic order of the
holomorphic factor of every factorization of $`f` at $`z_0`
({forward}`TauCeti.analyticOrderAt_eq_of_eventually_eq_pow_mul`); the last two hold without assuming
$`f z_0 = 0`.

For example, a continuous invertible family preserves quadratic vanishing:
{forward}`TauCeti.isTheta_clm_apply_sq_smul` shows that $`\Phi z (z^2 \cdot v)` has an isolated zero
of order $`2` at $`0` for every $`\Phi` continuous and invertible at $`0` and $`v \ne 0`.

## References

* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, second edition,
  Section 2.3.
-/

public noncomputable section

open Asymptotics Filter Metric Set Topology

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
  {ξ σ σ' : ℂ → V} {Φ Φ' : ℂ → V →L[ℝ] V} {z₀ : ℂ} {Ω : Set ℂ}

section Local

/-- {lean}`ξ` factors near {lean}`z₀` as $`\Phi \sigma`, with $`\Phi` a family of real-linear maps
continuous at {lean}`z₀` and invertible there, and $`\sigma` complex analytic at {lean}`z₀`. This is
the local shape in which the vector similarity principle presents a solution of a linear
Cauchy–Riemann equation near a zero.
-/
def HasSimilarityFactorizationAt (ξ : ℂ → V) (z₀ : ℂ) : Prop :=
  ∃ (Φ : ℂ → V →L[ℝ] V) (σ : ℂ → V), ContinuousAt Φ z₀ ∧ IsUnit (Φ z₀) ∧
    AnalyticAt ℂ σ z₀ ∧ ∀ᶠ z in 𝓝 z₀, ξ z = Φ z (σ z)

omit [CompleteSpace V] in
/-- The local factorization unfolded into its defining data. -/
theorem hasSimilarityFactorizationAt_iff : HasSimilarityFactorizationAt ξ z₀ ↔
    ∃ (Φ : ℂ → V →L[ℝ] V) (σ : ℂ → V), ContinuousAt Φ z₀ ∧ IsUnit (Φ z₀) ∧
      AnalyticAt ℂ σ z₀ ∧ ∀ᶠ z in 𝓝 z₀, ξ z = Φ z (σ z) :=
  Iff.rfl

/-- The disc form of the factorization: $`\xi = \Phi \sigma` on a disc about {lean}`z₀`, with
{lean}`Φ` continuous on the disc and invertible at {lean}`z₀`, and {lean}`σ` complex differentiable
on the disc. -/
theorem HasSimilarityFactorizationAt.of_eqOn_ball {r : ℝ} (hr : 0 < r)
    (hΦ : ContinuousOn Φ (ball z₀ r)) (hΦ₀ : IsUnit (Φ z₀)) (hσ : DifferentiableOn ℂ σ (ball z₀ r))
    (hξ : EqOn ξ (fun z ↦ Φ z (σ z)) (ball z₀ r)) : HasSimilarityFactorizationAt ξ z₀ :=
  ⟨Φ, σ, hΦ.continuousAt (ball_mem_nhds z₀ hr), hΦ₀,
    hσ.analyticAt (ball_mem_nhds z₀ hr), eventually_of_mem (ball_mem_nhds z₀ hr) hξ⟩

omit [CompleteSpace V] in
/-- A family of real-linear maps continuous at {lean}`z₀` and invertible there carries a
factorization of {lean}`η` at {lean}`z₀` to one of {lean}`fun z ↦ Φ z (η z)`. This reduces
factorizations for a variable complex structure to the standard one. -/
theorem HasSimilarityFactorizationAt.clm_apply {η : ℂ → V} (h : HasSimilarityFactorizationAt η z₀)
    (hΦ : ContinuousAt Φ z₀) (hΦ₀ : IsUnit (Φ z₀)) :
    HasSimilarityFactorizationAt (fun z ↦ Φ z (η z)) z₀ := by
  obtain ⟨Φ', σ, hΦ', hΦ'₀, hσ, hη⟩ := h
  exact ⟨fun z ↦ Φ z ∘L Φ' z, σ, hΦ.clm_comp hΦ', hΦ₀.mul hΦ'₀, hσ,
    hη.mono fun z hz ↦ by simp [hz]⟩

omit [CompleteSpace V] in
/-- A function analytic at {lean}`z₀` factors there with $`\Phi = 1`. -/
theorem _root_.AnalyticAt.hasSimilarityFactorizationAt (hξ : AnalyticAt ℂ ξ z₀) :
    HasSimilarityFactorizationAt ξ z₀ :=
  ⟨fun _ ↦ 1, ξ, continuousAt_const, isUnit_one, hξ, by simp⟩

/-- A function factoring near {lean}`z₀` as $`\Phi \sigma`, with {lean}`Φ` continuous and invertible
at {lean}`z₀`, is comparable in size to {lean}`σ` near {lean}`z₀`. -/
theorem isTheta_of_eventually_eq_clm_apply (hΦ : ContinuousAt Φ z₀) (hΦ₀ : IsUnit (Φ z₀))
    (hξ : ∀ᶠ z in 𝓝 z₀, ξ z = Φ z (σ z)) : ξ =Θ[𝓝 z₀] σ :=
  EventuallyEq.trans_isTheta hξ (isTheta_clm_apply_of_isUnit hΦ hΦ₀)

/-- For a factorization $`\xi = \Phi \sigma` near {lean}`z₀`, the analytic order of {lean}`σ` at
{lean}`z₀` is {lean}`n` exactly when $`\|\xi z\|` is comparable to $`\|z - z_0\|^n` near {lean}`z₀`.
-/
theorem analyticOrderAt_eq_natCast_iff_isTheta_of_eventually_eq_clm_apply
    (hΦ : ContinuousAt Φ z₀) (hΦ₀ : IsUnit (Φ z₀)) (hσ : AnalyticAt ℂ σ z₀)
    (hξ : ∀ᶠ z in 𝓝 z₀, ξ z = Φ z (σ z)) {n : ℕ} :
    analyticOrderAt σ z₀ = n ↔ ξ =Θ[𝓝 z₀] fun z ↦ (z - z₀) ^ n := by
  have h := isTheta_of_eventually_eq_clm_apply hΦ hΦ₀ hξ
  rw [hσ.analyticOrderAt_eq_natCast_iff_isTheta]
  exact ⟨h.trans, h.symm.trans⟩

/-- For a factorization $`\xi = \Phi \sigma` near {lean}`z₀`, the analytic order of {lean}`σ` at
{lean}`z₀` is infinite exactly when {lean}`ξ` vanishes near {lean}`z₀`. -/
theorem analyticOrderAt_eq_top_iff_of_eventually_eq_clm_apply
    (hΦ : ContinuousAt Φ z₀) (hΦ₀ : IsUnit (Φ z₀)) (hξ : ∀ᶠ z in 𝓝 z₀, ξ z = Φ z (σ z)) :
    analyticOrderAt σ z₀ = ⊤ ↔ ∀ᶠ z in 𝓝 z₀, ξ z = 0 := by
  have h := isTheta_of_eventually_eq_clm_apply hΦ hΦ₀ hξ
  rw [analyticOrderAt_eq_top]
  exact ⟨fun hσ ↦ isBigO_zero_right_iff.1 (h.isBigO.trans_eventuallyEq hσ),
    fun hξ₀ ↦ isBigO_zero_right_iff.1 (h.isBigO_symm.trans_eventuallyEq hξ₀)⟩

/-- For a factorization $`\xi = \Phi \sigma` near {lean}`z₀`, the analytic order of {lean}`σ` at
{lean}`z₀` is infinite exactly when {lean}`ξ` vanishes to infinite order at {lean}`z₀`. -/
theorem analyticOrderAt_eq_top_iff_forall_isBigO_of_eventually_eq_clm_apply
    (hΦ : ContinuousAt Φ z₀) (hΦ₀ : IsUnit (Φ z₀)) (hσ : AnalyticAt ℂ σ z₀)
    (hξ : ∀ᶠ z in 𝓝 z₀, ξ z = Φ z (σ z)) :
    analyticOrderAt σ z₀ = ⊤ ↔ ∀ n : ℕ, ξ =O[𝓝 z₀] fun z ↦ (z - z₀) ^ n := by
  have h := isTheta_of_eventually_eq_clm_apply hΦ hΦ₀ hξ
  rw [hσ.analyticOrderAt_eq_top_iff_forall_isBigO]
  exact ⟨fun H n ↦ h.isBigO.trans (H n), fun H n ↦ h.isBigO_symm.trans (H n)⟩

/-- The analytic order of {lean}`σ` in a factorization $`\xi = \Phi \sigma` near {lean}`z₀` does not
depend on the factorization. -/
theorem analyticOrderAt_eq_of_eventually_eq_clm_apply
    (hΦ : ContinuousAt Φ z₀) (hΦ₀ : IsUnit (Φ z₀)) (hσ : AnalyticAt ℂ σ z₀)
    (hξ : ∀ᶠ z in 𝓝 z₀, ξ z = Φ z (σ z))
    (hΦ' : ContinuousAt Φ' z₀) (hΦ'₀ : IsUnit (Φ' z₀)) (hσ' : AnalyticAt ℂ σ' z₀)
    (hξ' : ∀ᶠ z in 𝓝 z₀, ξ z = Φ' z (σ' z)) :
    analyticOrderAt σ z₀ = analyticOrderAt σ' z₀ := by
  refine hσ.analyticOrderAt_eq_of_isTheta hσ' ?_
  exact (isTheta_of_eventually_eq_clm_apply hΦ hΦ₀ hξ).symm.trans
    (isTheta_of_eventually_eq_clm_apply hΦ' hΦ'₀ hξ')

omit [CompleteSpace V] in
/-- *Leading term of a complex-linear factorization.* Let $`\eta = \Psi \sigma` near {lean}`z₀`,
with {lean}`Ψ` a family of complex-linear maps, continuous at {lean}`z₀` and injective there, and
{lean}`σ` analytic at {lean}`z₀`. Then either {lean}`η` vanishes near {lean}`z₀`, or there are $`m`
and $`c \ne 0` with $`\eta z = (z - z_0)^m \cdot c + o(\|z - z_0\|^m)`: the leading term is
{lean}`Ψ z₀` applied to the leading coefficient of {lean}`σ`. -/
theorem eventually_eq_zero_or_exists_isLittleO_sub_pow_smul_of_eventually_eq_clm_apply
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] {η : ℂ → W} {Ψ : ℂ → V →L[ℂ] W}
    (hΨ : ContinuousAt Ψ z₀) (hΨ₀ : Function.Injective (Ψ z₀)) (hσ : AnalyticAt ℂ σ z₀)
    (hη : ∀ᶠ z in 𝓝 z₀, η z = Ψ z (σ z)) :
    (∀ᶠ z in 𝓝 z₀, η z = 0) ∨ ∃ (m : ℕ) (c : W), c ≠ 0 ∧
      (fun z ↦ η z - (z - z₀) ^ m • c) =o[𝓝 z₀] fun z ↦ ‖z - z₀‖ ^ m := by
  by_cases h : ∀ᶠ z in 𝓝 z₀, σ z = 0
  · refine .inl ?_
    filter_upwards [h, hη] with z hz hzη
    rw [hzη, hz, map_zero]
  obtain ⟨m, g, hg, hg₀, hσg⟩ := hσ.exists_eventuallyEq_pow_smul_ne_zero_iff.2 h
  refine .inr ⟨m, Ψ z₀ (g z₀), fun h0 ↦ hg₀ (hΨ₀ (h0.trans (map_zero _).symm)), ?_⟩
  -- near `z₀`, `η z - (z - z₀) ^ m • c = (z - z₀) ^ m • (Ψ z (g z) - c)`, and the last factor
  -- tends to `0`
  have hlim : Tendsto (fun z ↦ Ψ z (g z) - Ψ z₀ (g z₀)) (𝓝 z₀) (𝓝 0) :=
    tendsto_sub_nhds_zero_iff.2 (hΨ.clm_apply hg.continuousAt)
  refine IsLittleO.of_bound fun ε hε ↦ ?_
  filter_upwards [hη, hσg, hlim.eventually (closedBall_mem_nhds 0 hε)] with z hzη hzσ hzε
  rw [dist_zero_right] at hzε
  rw [hzη, hzσ, map_smul, ← smul_sub, norm_smul, norm_pow, Real.norm_of_nonneg (by positivity),
    mul_comm ε]
  gcongr

/-- A scalar power factorization $`f(w) = (w - z_0)^m v(w)` near {lean}`z₀`, with {lean}`v`
continuous and nonzero at {lean}`z₀`, is a similarity factorization of {lean}`f` at {lean}`z₀`. -/
theorem hasSimilarityFactorizationAt_of_eventually_eq_pow_mul {f : ℂ → ℂ} {m : ℕ} {v : ℂ → ℂ}
    (hv : ContinuousAt v z₀) (hv₀ : v z₀ ≠ 0) (hfv : ∀ᶠ w in 𝓝 z₀, f w = (w - z₀) ^ m * v w) :
    HasSimilarityFactorizationAt f z₀ := by
  refine hasSimilarityFactorizationAt_iff.2 ⟨fun w ↦ v w • ContinuousLinearMap.id ℝ ℂ,
    fun w ↦ (w - z₀) ^ m, hv.smul continuousAt_const,
    ContinuousLinearMap.isUnit_smul_id_of_ne_zero hv₀, by fun_prop, ?_⟩
  filter_upwards [hfv] with w hw
  simp [hw, mul_comm]

/-- A power factorization $`f(w) = (w - z_0)^m v(w)` near {lean}`z₀`, with {lean}`v` continuous and
nonzero at {lean}`z₀`, makes $`\|f w\|` comparable to $`\|w - z_0\|^m` near {lean}`z₀`. -/
theorem isTheta_pow_of_eventually_eq_pow_mul {f : ℂ → ℂ} {m : ℕ} {v : ℂ → ℂ}
    (hv : ContinuousAt v z₀) (hv₀ : v z₀ ≠ 0) (hfv : ∀ᶠ w in 𝓝 z₀, f w = (w - z₀) ^ m * v w) :
    f =Θ[𝓝 z₀] fun w ↦ (w - z₀) ^ m :=
  EventuallyEq.trans_isTheta hfv <| by
    simpa using (isTheta_refl (fun w ↦ (w - z₀) ^ m) (𝓝 z₀)).mul (hv.isTheta (F := ℂ) hv₀)

/-- The exponent of a power factorization $`f(w) = (w - z_0)^m v(w)` at a zero {lean}`z₀` of
{lean}`f`, with {lean}`v z₀ ≠ 0`, is positive. -/
theorem pos_of_eventually_eq_pow_mul {f : ℂ → ℂ} (hf₀ : f z₀ = 0) {m : ℕ} {v : ℂ → ℂ}
    (hv₀ : v z₀ ≠ 0) (hfv : ∀ᶠ w in 𝓝 z₀, f w = (w - z₀) ^ m * v w) : 0 < m :=
  Nat.pos_of_ne_zero fun h0 ↦ hv₀ <| by simpa [h0, hf₀] using hfv.self_of_nhds.symm

/-- *Orders of zeros* from a power factorization. If $`f : \mathbb{C} \to \mathbb{C}` has a power
factorization $`f(w) = (w - z_0)^m v(w)` near {lean}`z₀`, with {lean}`v` continuous and nonzero at
{lean}`z₀`, such as the one of
{name (scope := "TauCeti.Analysis.Complex.Wirtinger.Similarity.Basic")}`TauCeti.exists_contDiffAt_pow_mul_of_conjWirtingerDeriv_apply_one_eq_mul`
for a solution of $`\bar\partial f = a f` not vanishing near {lean}`z₀`, then {lean}`m` is the
analytic order at {lean}`z₀` of the holomorphic factor {lean}`σ` of every similarity factorization
$`f = \Phi \sigma` near {lean}`z₀`. -/
theorem analyticOrderAt_eq_of_eventually_eq_pow_mul {f : ℂ → ℂ} {m : ℕ} {v : ℂ → ℂ}
    (hv : ContinuousAt v z₀) (hv₀ : v z₀ ≠ 0) (hfv : ∀ᶠ w in 𝓝 z₀, f w = (w - z₀) ^ m * v w)
    {Φ : ℂ → ℂ →L[ℝ] ℂ} {σ : ℂ → ℂ} (hΦ : ContinuousAt Φ z₀) (hΦ₀ : IsUnit (Φ z₀))
    (hσ : AnalyticAt ℂ σ z₀) (hfΦ : ∀ᶠ w in 𝓝 z₀, f w = Φ w (σ w)) :
    analyticOrderAt σ z₀ = m :=
  (analyticOrderAt_eq_natCast_iff_isTheta_of_eventually_eq_clm_apply hΦ hΦ₀ hσ hfΦ).2
    (isTheta_pow_of_eventually_eq_pow_mul hv hv₀ hfv)

/-- A function factoring at {lean}`z₀` either vanishes near {lean}`z₀` or has no zeros in a
punctured neighbourhood of {lean}`z₀`. -/
theorem HasSimilarityFactorizationAt.eventually_eq_zero_or_eventually_ne_zero
    (h : HasSimilarityFactorizationAt ξ z₀) :
    (∀ᶠ z in 𝓝 z₀, ξ z = 0) ∨ ∀ᶠ z in 𝓝[≠] z₀, ξ z ≠ 0 := by
  obtain ⟨Φ, σ, hΦ, hΦ₀, hσ, hξ⟩ := h
  refine hσ.eventually_eq_zero_or_eventually_ne_zero.imp
    (fun hσ₀ ↦ (analyticOrderAt_eq_top_iff_of_eventually_eq_clm_apply hΦ hΦ₀ hξ).1
      (analyticOrderAt_eq_top.2 hσ₀)) fun hσ₀ ↦ ?_
  filter_upwards [hσ₀, nhdsWithin_le_nhds hξ,
    nhdsWithin_le_nhds (hΦ.eventually (Units.isOpen.mem_nhds hΦ₀))] with z hz hzξ hzΦ
  rw [hzξ]
  exact fun h0 ↦ hz ((injective_iff_map_eq_zero _).1
    ((ContinuousLinearMap.isUnit_iff_bijective.1 hzΦ).1) _ h0)

end Local

section Global

/-- At every point of {lean}`Ω`, a continuous function factoring at each of its zeros in {lean}`Ω`
either vanishes near the point or has no zeros in a punctured neighbourhood of it. -/
theorem eventually_eq_zero_or_eventually_ne_zero_of_hasSimilarityFactorizationAt
    (hΩ : IsOpen Ω) (hξ : ContinuousOn ξ Ω)
    (hfac : ∀ z ∈ Ω, ξ z = 0 → HasSimilarityFactorizationAt ξ z) {z₀ : ℂ} (hz₀ : z₀ ∈ Ω) :
    (∀ᶠ z in 𝓝 z₀, ξ z = 0) ∨ ∀ᶠ z in 𝓝[≠] z₀, ξ z ≠ 0 := by
  by_cases h0 : ξ z₀ = 0
  · exact (hfac z₀ hz₀ h0).eventually_eq_zero_or_eventually_ne_zero
  · exact .inr (nhdsWithin_le_nhds
      ((hξ.continuousAt (hΩ.mem_nhds hz₀)).eventually_ne h0))

/-- *Unique continuation.* On an open preconnected {lean}`Ω`, a continuous function factoring at
each of its zeros in {lean}`Ω` and vanishing near one point of {lean}`Ω` vanishes on {lean}`Ω`. -/
theorem eqOn_zero_of_hasSimilarityFactorizationAt_of_eventually_eq_zero
    (hΩ : IsOpen Ω) (hΩc : IsPreconnected Ω) (hξ : ContinuousOn ξ Ω)
    (hfac : ∀ z ∈ Ω, ξ z = 0 → HasSimilarityFactorizationAt ξ z) {z₀ : ℂ} (hz₀ : z₀ ∈ Ω)
    (h₀ : ∀ᶠ z in 𝓝 z₀, ξ z = 0) : EqOn ξ 0 Ω := by
  -- the points near which `ξ` vanishes and the points of `Ω` near which it does not are open
  let u : Set ℂ := {z | ∀ᶠ w in 𝓝 z, ξ w = 0}
  let v : Set ℂ := {z | z ∈ Ω ∧ ¬ ∀ᶠ w in 𝓝 z, ξ w = 0}
  have hu : IsOpen u := isOpen_setOfPred_eventually_nhds
  have hv : IsOpen v := by
    refine isOpen_iff_mem_nhds.2 fun z ⟨hz, hnot⟩ ↦ ?_
    have hne := (eventually_eq_zero_or_eventually_ne_zero_of_hasSimilarityFactorizationAt
      hΩ hξ hfac hz).resolve_left hnot
    filter_upwards [hΩ.mem_nhds hz, eventually_nhdsWithin_iff.1 hne] with w hw hwne
    refine ⟨hw, fun hw₀ ↦ ?_⟩
    rcases eq_or_ne w z with rfl | hwz
    · exact hnot hw₀
    · exact hwne hwz hw₀.self_of_nhds
  have hsub : Ω ⊆ u := hΩc.subset_left_of_subset_union hu hv
    (disjoint_left.2 fun _ hzu hzv ↦ hzv.2 hzu)
    (fun z hz ↦ (em (z ∈ u)).imp_right fun h ↦ ⟨hz, h⟩) ⟨z₀, hz₀, h₀⟩
  exact fun z hz ↦ (hsub hz).self_of_nhds

/-- *Unique continuation.* On an open preconnected {lean}`Ω`, a continuous function factoring at
each of its zeros in {lean}`Ω` and vanishing on a nonempty open subset of {lean}`Ω` vanishes on
{lean}`Ω`. -/
theorem eqOn_zero_of_hasSimilarityFactorizationAt_of_eqOn_zero
    (hΩ : IsOpen Ω) (hΩc : IsPreconnected Ω) (hξ : ContinuousOn ξ Ω)
    (hfac : ∀ z ∈ Ω, ξ z = 0 → HasSimilarityFactorizationAt ξ z) {U : Set ℂ} (hU : IsOpen U)
    (hUne : U.Nonempty) (hUΩ : U ⊆ Ω) (h₀ : EqOn ξ 0 U) : EqOn ξ 0 Ω := by
  obtain ⟨z₀, hz₀⟩ := hUne
  exact eqOn_zero_of_hasSimilarityFactorizationAt_of_eventually_eq_zero hΩ hΩc hξ hfac
    (hUΩ hz₀) (eventually_of_mem (hU.mem_nhds hz₀) h₀)

/-- *Unique continuation from a zero of infinite order.* On an open preconnected {lean}`Ω`, a
continuous function factoring at each of its zeros in {lean}`Ω` and satisfying
$`\xi = O(\|z - z_0\|^n)` near one point $`z_0 \in \Omega` for every $`n` vanishes on {lean}`Ω`. -/
theorem eqOn_zero_of_hasSimilarityFactorizationAt_of_forall_isBigO
    (hΩ : IsOpen Ω) (hΩc : IsPreconnected Ω) (hξ : ContinuousOn ξ Ω)
    (hfac : ∀ z ∈ Ω, ξ z = 0 → HasSimilarityFactorizationAt ξ z) {z₀ : ℂ} (hz₀ : z₀ ∈ Ω)
    (h₀ : ∀ n : ℕ, ξ =O[𝓝 z₀] fun z ↦ (z - z₀) ^ n) : EqOn ξ 0 Ω := by
  have hξ₀ : ξ z₀ = 0 := by
    obtain ⟨c, hc⟩ := (h₀ 1).bound
    simpa using hc.self_of_nhds
  obtain ⟨Φ, σ, hΦ, hΦ₀, hσ, hfz⟩ := hfac z₀ hz₀ hξ₀
  exact eqOn_zero_of_hasSimilarityFactorizationAt_of_eventually_eq_zero hΩ hΩc hξ hfac hz₀
    ((analyticOrderAt_eq_top_iff_of_eventually_eq_clm_apply hΦ hΦ₀ hfz).1
      ((analyticOrderAt_eq_top_iff_forall_isBigO_of_eventually_eq_clm_apply hΦ hΦ₀ hσ hfz).2 h₀))

/-- *Isolated zeros.* On an open preconnected {lean}`Ω`, a continuous function factoring at each of
its zeros in {lean}`Ω` and not identically zero on {lean}`Ω` has no zeros in a punctured
neighbourhood of any point of {lean}`Ω`. -/
theorem eventually_ne_zero_of_hasSimilarityFactorizationAt
    (hΩ : IsOpen Ω) (hΩc : IsPreconnected Ω) (hξ : ContinuousOn ξ Ω)
    (hfac : ∀ z ∈ Ω, ξ z = 0 → HasSimilarityFactorizationAt ξ z) (hne : ∃ z ∈ Ω, ξ z ≠ 0)
    {z₀ : ℂ} (hz₀ : z₀ ∈ Ω) : ∀ᶠ z in 𝓝[≠] z₀, ξ z ≠ 0 := by
  refine (eventually_eq_zero_or_eventually_ne_zero_of_hasSimilarityFactorizationAt hΩ hξ hfac
    hz₀).resolve_left fun h₀ ↦ ?_
  obtain ⟨z, hz, hξz⟩ := hne
  exact hξz (eqOn_zero_of_hasSimilarityFactorizationAt_of_eventually_eq_zero hΩ hΩc hξ hfac
    hz₀ h₀ hz)

/-- *Isolated zeros.* On an open preconnected {lean}`Ω`, the zeros of a continuous function
factoring at each of its zeros in {lean}`Ω` and not identically zero on {lean}`Ω` form a discrete
subset of {lean}`Ω`: their complement is codiscrete within {lean}`Ω`. -/
theorem setOf_ne_zero_mem_codiscreteWithin_of_hasSimilarityFactorizationAt
    (hΩ : IsOpen Ω) (hΩc : IsPreconnected Ω) (hξ : ContinuousOn ξ Ω)
    (hfac : ∀ z ∈ Ω, ξ z = 0 → HasSimilarityFactorizationAt ξ z) (hne : ∃ z ∈ Ω, ξ z ≠ 0) :
    {z | ξ z ≠ 0} ∈ codiscreteWithin Ω := by
  refine mem_codiscreteWithin.2 fun z₀ hz₀ ↦ ?_
  rw [disjoint_principal_right]
  filter_upwards [eventually_ne_zero_of_hasSimilarityFactorizationAt hΩ hΩc hξ hfac hne hz₀]
    with z hz hmem
  exact hmem.2 hz

/-- *Positive orders.* On an open preconnected {lean}`Ω`, let {lean}`ξ` be continuous, factoring at
each of its zeros in {lean}`Ω`, and not identically zero on {lean}`Ω`. At a zero $`z_0 \in \Omega`,
every factorization $`\xi = \Phi \sigma` has $`\sigma` of the same finite positive analytic order
$`m`, and $`\|\xi z\|` is comparable to $`\|z - z_0\|^m` near {lean}`z₀`. -/
theorem exists_analyticOrderAt_eq_of_hasSimilarityFactorizationAt
    (hΩ : IsOpen Ω) (hΩc : IsPreconnected Ω) (hξ : ContinuousOn ξ Ω)
    (hfac : ∀ z ∈ Ω, ξ z = 0 → HasSimilarityFactorizationAt ξ z) (hne : ∃ z ∈ Ω, ξ z ≠ 0)
    (hz₀ : z₀ ∈ Ω) (hξ₀ : ξ z₀ = 0) :
    ∃ m : ℕ, 0 < m ∧ (ξ =Θ[𝓝 z₀] fun z ↦ (z - z₀) ^ m) ∧
      ∀ (Φ : ℂ → V →L[ℝ] V) (σ : ℂ → V), ContinuousAt Φ z₀ → IsUnit (Φ z₀) →
        AnalyticAt ℂ σ z₀ → (∀ᶠ z in 𝓝 z₀, ξ z = Φ z (σ z)) → analyticOrderAt σ z₀ = m := by
  obtain ⟨Φ, σ, hΦ, hΦ₀, hσ, hfz⟩ := hfac z₀ hz₀ hξ₀
  have htop : analyticOrderAt σ z₀ ≠ ⊤ := fun htop ↦ by
    obtain ⟨z, hz, hξz⟩ := hne
    exact hξz (eqOn_zero_of_hasSimilarityFactorizationAt_of_eventually_eq_zero hΩ hΩc hξ hfac
      hz₀ ((analyticOrderAt_eq_top_iff_of_eventually_eq_clm_apply hΦ hΦ₀ hfz).1 htop) hz)
  have hm := Nat.cast_analyticOrderNatAt htop
  refine ⟨analyticOrderNatAt σ z₀, ?_,
    (analyticOrderAt_eq_natCast_iff_isTheta_of_eventually_eq_clm_apply hΦ hΦ₀ hσ hfz).1 hm.symm,
    fun Φ' σ' hΦ' hΦ'₀ hσ' hfz' ↦
      (analyticOrderAt_eq_of_eventually_eq_clm_apply hΦ' hΦ'₀ hσ' hfz' hΦ hΦ₀ hσ hfz).trans
        hm.symm⟩
  -- `σ` vanishes at `z₀` because `Φ z₀` is injective
  have hσ₀ : σ z₀ = 0 := (injective_iff_map_eq_zero _).1
    (ContinuousLinearMap.isUnit_iff_bijective.1 hΦ₀).1 _ (hfz.self_of_nhds ▸ hξ₀)
  refine Nat.pos_of_ne_zero fun h0 ↦ ?_
  rw [h0, Nat.cast_zero] at hm
  exact (hσ.analyticOrderAt_ne_zero.2 hσ₀) hm.symm

/-- *Positive orders through a change of frame.* On an open preconnected {lean}`Ω`, let {lean}`η`
take values in a real normed space {lean}`W`, and let {lean}`e : W ≃L[ℝ] V` be such that
$`e \circ \eta` is continuous on {lean}`Ω` and factors at each of its zeros in {lean}`Ω`. If
{lean}`η` is not identically zero on {lean}`Ω`, then each zero $`z_0 \in \Omega` of {lean}`η` has a
finite positive order $`m`: $`\|\eta z\|` is comparable to $`\|z - z_0\|^m`. -/
theorem exists_isTheta_pow_of_continuousLinearEquiv_of_hasSimilarityFactorizationAt
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] (e : W ≃L[ℝ] V) {η : ℂ → W}
    (hΩ : IsOpen Ω) (hΩc : IsPreconnected Ω) (hη : ContinuousOn (fun z ↦ e (η z)) Ω)
    (hfac : ∀ z ∈ Ω, e (η z) = 0 → HasSimilarityFactorizationAt (fun z ↦ e (η z)) z)
    (hne : ∃ z ∈ Ω, η z ≠ 0) (hz₀ : z₀ ∈ Ω) (hη₀ : η z₀ = 0) :
    ∃ m : ℕ, 0 < m ∧ η =Θ[𝓝 z₀] fun z ↦ (z - z₀) ^ m := by
  obtain ⟨m, hm, hθ, -⟩ := exists_analyticOrderAt_eq_of_hasSimilarityFactorizationAt hΩ hΩc hη
    hfac (by simpa using hne) hz₀ (by simp [hη₀])
  exact ⟨m, hm, IsTheta.trans ⟨e.isBigO_comp_rev _ _, e.isBigO_comp _ _⟩ hθ⟩

end Global

/-- *Example.* For $`v \ne 0` and any family {lean}`Φ` continuous and invertible at $`0`, the
function $`z \mapsto \Phi z (z^2 \cdot v)` has an isolated zero at $`0`, comparable in size to
$`\|z\|^2`, and the holomorphic factor $`z \mapsto z^2 \cdot v` has order $`2` there. -/
theorem isTheta_clm_apply_sq_smul {v : V} (hv : v ≠ 0) (hΦ : ContinuousAt Φ 0)
    (hΦ₀ : IsUnit (Φ 0)) :
    analyticOrderAt (fun z : ℂ ↦ z ^ 2 • v) 0 = 2 ∧
      ((fun z ↦ Φ z (z ^ 2 • v)) =Θ[𝓝 0] fun z : ℂ ↦ z ^ 2) ∧
      ∀ᶠ z in 𝓝[≠] (0 : ℂ), Φ z (z ^ 2 • v) ≠ 0 := by
  have hσ : AnalyticAt ℂ (fun z : ℂ ↦ z ^ 2 • v) 0 := by fun_prop
  have hord : analyticOrderAt (fun z : ℂ ↦ z ^ 2 • v) 0 = 2 := by
    exact_mod_cast (hσ.analyticOrderAt_eq_natCast (n := 2)).2
      ⟨fun _ ↦ v, analyticAt_const, hv, by simp⟩
  refine ⟨hord, by simpa using (analyticOrderAt_eq_natCast_iff_isTheta_of_eventually_eq_clm_apply
    (ξ := fun z ↦ Φ z (z ^ 2 • v)) hΦ hΦ₀ hσ (by simp) (n := 2)).1 hord, ?_⟩
  refine (HasSimilarityFactorizationAt.eventually_eq_zero_or_eventually_ne_zero
    ⟨Φ, _, hΦ, hΦ₀, hσ, Eventually.of_forall fun _ ↦ rfl⟩).resolve_left fun h ↦ ?_
  have := (analyticOrderAt_eq_top_iff_of_eventually_eq_clm_apply hΦ hΦ₀
    (Eventually.of_forall fun _ ↦ rfl)).2 h
  rw [hord] at this
  exact ENat.natCast_ne_top 2 this

end TauCeti
