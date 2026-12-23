/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import TauCeti.Analysis.Calculus.Deriv.Mul
import TauCeti.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Coercive
import TauCeti.LinearAlgebra.BilinearForm.ConstrainedPositivity
import scripts.DocRoles

set_option doc.verso true

/-!
# Bound states of abstract Hamiltonian equations: the action and the second variation

This file treats the variational half of the abstract orbital stability theorem of Grillakis, Shatah
and Strauss, in the setting of Ohta. A real normed space $`X` (the energy space) maps continuously
into a real inner product space $`H` by $`\iota`, the charge is
$`\mathcal{Q} u = \|\iota u\|^2 / 2`, and for an energy $`\mathcal{E} : X \to \mathbb{R}` the action
at frequency $`\omega` is $`\mathcal{S}_{\omega} = \mathcal{E} - \omega \mathcal{Q}`. A bound state
at frequency $`\omega` is a critical point $`\varphi \omega` of $`\mathcal{S}_{\omega}`; for the
equation $`u' = J \mathcal{E}'(u)` it gives the solution $`e^{\omega t J} (\varphi \omega)`. Along a
differentiable branch $`\omega \mapsto \varphi \omega` of bound states, the function
$`\mathfrak{a}(\omega) = \mathcal{S}_{\omega}(\varphi(\omega))` decides stability through the sign
of $`\mathfrak{a}''`.

* {forward}`TauCeti.hasDerivAt_sub_mul_comp_of_hasFDerivAt_eq_zero`: along a branch of critical
  points of $`\mathcal{E} - \omega \mathcal{Q}`, for any $`\mathcal{Q}` continuous along the branch,
  the derivative of $`\mathfrak{a}` is $`-\mathcal{Q}(\varphi(\omega))`.
* {forward}`TauCeti.hasDerivAt_deriv_sub_mul_comp_of_hasFDerivAt_eq_zero`: along a branch of
  critical points, for any charge $`\mathcal{Q}`, the second derivative of $`\mathfrak{a}` is
  $`-(\mathcal{Q} \circ \varphi)'`.
* {forward}`TauCeti.hasDerivAt_deriv_sub_mul_half_norm_sq`: for the charge $`\|\iota u\|^2 / 2`, the
  second derivative of $`\mathfrak{a}` is
  $`-\langle \iota(\varphi(\omega)), \iota \varphi' \rangle`, where $`\varphi'` is the derivative of
  the branch.
* {forward}`TauCeti.apply_eq_inner_add_mul_inner_of_hasFDerivAt`: differentiating the critical point
  equation along the branch gives
  $`\mathcal{S}_{\omega}''(\varphi(\omega))\, \varphi' = \langle \iota(\varphi(\omega)), \iota \cdot \rangle`.
* {forward}`LinearMap.BilinForm.apply_self_pos_of_inner_eq_zero`: if the second variation $`S` has a
  direction $`\chi` with $`S \chi = \mu \langle \iota \chi, \iota \cdot \rangle`, $`\mu \ne 0`, is
  positive on the nonzero vectors orthogonal in $`H` to $`\chi` and to a vector $`\psi` (for
  $`\psi = J(\varphi(\omega))` the generator of the phase symmetry), and if
  $`S \varphi' = \langle \iota(\varphi(\omega)), \iota \cdot \rangle` with
  $`\langle \iota(\varphi(\omega)), \iota \varphi' \rangle < 0`, then $`S` is positive on the
  nonzero vectors orthogonal in $`H` to $`\varphi \omega` and $`\psi`. This is the constrained
  positivity lemma {name}`LinearMap.BilinForm.apply_self_eq_zero_iff_mem_ker_of_apply_self_neg`
  applied on the orthogonal complement of $`\psi`, with $`e = \chi` and $`h = \varphi'`.
* {forward}`TauCeti.exists_pos_mul_norm_sq_le_apply_self_of_inner_eq_zero`: if moreover $`X` is
  reflexive and $`S` satisfies Ohta's semicontinuity assumption (B3), then $`S` is coercive on those
  vectors.

The condition $`\langle \iota(\varphi(\omega)), \iota \varphi' \rangle < 0` is
$`\mathfrak{a}''(\omega) > 0`, the Grillakis–Shatah–Strauss condition for stability. The coercivity
is the estimate from which the stability theorem follows by a Taylor expansion of
$`\mathcal{S}_{\omega}` around the orbit of $`\varphi \omega`.

## References

* M. Ohta, _Instability of bound states for abstract nonlinear Schrödinger equations_,
  J. Funct. Anal. 261 (2011), 90–110, §2 and (7.2).
* M. Grillakis, J. Shatah, W. Strauss, *Stability theory of solitary waves in the presence of
  symmetry, I*, J. Funct. Anal. 74 (1987), 160–197, Theorems 3.3–3.5.
-/

public section

open Filter Function NormedSpace Topology
open scoped RealInnerProductSpace

namespace TauCeti

variable {X H : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H]

/-! ### The action along a branch of bound states -/

/-- *The derivative of the action along a branch of critical points.* If {lean}`φ ω` is a critical
point of $`\mathcal{E} - \omega \mathcal{Q}`, {lean}`φ` is differentiable at {lean}`ω` and
{lean}`fun ν ↦ 𝓠 (φ ν)` is continuous at {lean}`ω`, then {lean}`fun ν ↦ 𝓔 (φ ν) - ν * 𝓠 (φ ν)` has
derivative {lean}`-𝓠 (φ ω)` at {lean}`ω`. -/
theorem hasDerivAt_sub_mul_comp_of_hasFDerivAt_eq_zero {𝓔 𝓠 : X → ℝ} {φ : ℝ → X} {φ' : X}
    {ω : ℝ} (hcrit : HasFDerivAt (fun u ↦ 𝓔 u - ω * 𝓠 u) (0 : X →L[ℝ] ℝ) (φ ω))
    (hφ : HasDerivAt φ φ' ω) (h𝓠 : ContinuousAt (fun ν ↦ 𝓠 (φ ν)) ω) :
    HasDerivAt (fun ν ↦ 𝓔 (φ ν) - ν * 𝓠 (φ ν)) (-𝓠 (φ ω)) ω := by
  -- Split `𝓔 (φ ν) - ν 𝓠 (φ ν)` as `(𝓔 - ω 𝓠) (φ ν) - (ν - ω) 𝓠 (φ ν)`. The first term is
  -- stationary at `ω`, and the second is a product whose factor `ν - ω` vanishes at `ω`, so it
  -- needs only continuity of `𝓠 ∘ φ`.
  have h₁ := hcrit.comp_hasDerivAt ω hφ
  have h₂ : HasDerivAt (fun ν ↦ (ν - ω) * 𝓠 (φ ν)) (𝓠 (φ ω)) ω := by
    simpa using ((hasDerivAt_id ω).sub_const ω).smul_of_eq_zero h𝓠 (sub_self ω)
  convert HasDerivAt.sub h₁ h₂ using 1
  · ext ν
    simp only [Pi.sub_apply, comp_apply]
    ring
  · simp

/-- *The second derivative of the action along a branch of bound states.* Let $`\varphi \nu` be a
critical point of $`\mathcal{E} - \nu \mathcal{Q}`, {lean}`φ` be differentiable at $`\nu` and
{lean}`fun ν ↦ 𝓠 (φ ν)` be continuous at $`\nu`, for every $`\nu` near {lean}`ω`, and let
{lean}`fun ν ↦ 𝓠 (φ ν)` have derivative {lean}`q'` at {lean}`ω`. Then the derivative of
$`\mathfrak{a}(\nu) = \mathcal{E}(\varphi(\nu)) - \nu \mathcal{Q}(\varphi(\nu))` has derivative
$`-q'` at {lean}`ω`. -/
theorem hasDerivAt_deriv_sub_mul_comp_of_hasFDerivAt_eq_zero {𝓔 𝓠 : X → ℝ} {φ : ℝ → X}
    {q' ω : ℝ} (hcrit : ∀ᶠ ν in 𝓝 ω, HasFDerivAt (fun u ↦ 𝓔 u - ν * 𝓠 u) (0 : X →L[ℝ] ℝ) (φ ν) ∧
      DifferentiableAt ℝ φ ν ∧ ContinuousAt (fun ν ↦ 𝓠 (φ ν)) ν)
    (h𝓠 : HasDerivAt (fun ν ↦ 𝓠 (φ ν)) q' ω) :
    HasDerivAt (deriv fun ν ↦ 𝓔 (φ ν) - ν * 𝓠 (φ ν)) (-q') ω := by
  have hderiv : (deriv fun ν ↦ 𝓔 (φ ν) - ν * 𝓠 (φ ν)) =ᶠ[𝓝 ω] fun ν ↦ -𝓠 (φ ν) := by
    filter_upwards [hcrit] with ν ⟨hν, hφν, h𝓠ν⟩
    exact (hasDerivAt_sub_mul_comp_of_hasFDerivAt_eq_zero hν hφν.hasDerivAt h𝓠ν).deriv
  exact h𝓠.neg.congr_of_eventuallyEq hderiv

/-- *The second derivative of the action for the charge $`\|\iota \cdot\|^2 / 2`.* Let
$`\varphi \nu` be a critical point of $`\mathcal{E} - \nu \|\iota \cdot\|^2 / 2` and {lean}`φ` be
differentiable at $`\nu`, for every $`\nu` near {lean}`ω`, and let {lean}`φ` have derivative
{lean}`φ'` at {lean}`ω`. Then the derivative of
$`\mathfrak{a} \nu = \mathcal{E} (\varphi \nu) - \nu \|\iota (\varphi \nu)\|^2 / 2` has derivative
{lean}`-⟪ι (φ ω), ι φ'⟫` at {lean}`ω`. -/
theorem hasDerivAt_deriv_sub_mul_half_norm_sq {𝓔 : X → ℝ} {ι : X →L[ℝ] H} {φ : ℝ → X} {φ' : X}
    {ω : ℝ} (hcrit : ∀ᶠ ν in 𝓝 ω, HasFDerivAt (fun u ↦ 𝓔 u - ν * (‖ι u‖ ^ 2 / 2))
      (0 : X →L[ℝ] ℝ) (φ ν) ∧ DifferentiableAt ℝ φ ν)
    (hφ : HasDerivAt φ φ' ω) :
    HasDerivAt (deriv fun ν ↦ 𝓔 (φ ν) - ν * (‖ι (φ ν)‖ ^ 2 / 2)) (-⟪ι (φ ω), ι φ'⟫) ω := by
  have hq : HasDerivAt (fun ν ↦ ‖ι (φ ν)‖ ^ 2 / 2) ⟪ι (φ ω), ι φ'⟫ ω := by
    have h := (HasDerivAt.norm_sq (ι.hasFDerivAt.comp_hasDerivAt ω hφ)).div_const 2
    rwa [mul_div_cancel_left₀ _ two_ne_zero] at h
  refine hasDerivAt_deriv_sub_mul_comp_of_hasFDerivAt_eq_zero (𝓠 := fun u ↦ ‖ι u‖ ^ 2 / 2) ?_ hq
  filter_upwards [hcrit] with ν ⟨hν, hφν⟩
  exact ⟨hν, hφν, ((ι.continuous.continuousAt.comp hφν.continuousAt).norm.pow 2).div_const 2⟩

/-- *Differentiating the bound-state equation.* Let {lean}`𝓔` have derivative $`\mathcal{E}' u` at
every $`u` near {lean}`φ ω`, and let {lean}`𝓔'` have derivative {lean}`𝓔''` at {lean}`φ ω`. If
$`\varphi \nu` is a critical point of $`\mathcal{E} - \nu \|\iota \cdot\|^2 / 2` for every $`\nu`
near {lean}`ω` and {lean}`φ` has derivative {lean}`φ'` at {lean}`ω`, then
{lean}`𝓔'' φ' p = ⟪ι (φ ω), ι p⟫ + ω * ⟪ι φ', ι p⟫` for every {lean}`p`. Equivalently, the second
variation $`\mathcal{E}'' - \omega \langle \iota \cdot, \iota \cdot \rangle` of the action at
{lean}`φ ω` maps {lean}`φ'` to $`\langle \iota(\varphi(\omega)), \iota \cdot \rangle`. -/
theorem apply_eq_inner_add_mul_inner_of_hasFDerivAt {𝓔 : X → ℝ} {𝓔' : X → X →L[ℝ] ℝ}
    {𝓔'' : X →L[ℝ] X →L[ℝ] ℝ} {ι : X →L[ℝ] H} {φ : ℝ → X} {φ' : X} {ω : ℝ}
    (h𝓔 : ∀ᶠ u in 𝓝 (φ ω), HasFDerivAt 𝓔 (𝓔' u) u) (h𝓔' : HasFDerivAt 𝓔' 𝓔'' (φ ω))
    (hcrit : ∀ᶠ ν in 𝓝 ω, HasFDerivAt (fun u ↦ 𝓔 u - ν * (‖ι u‖ ^ 2 / 2)) (0 : X →L[ℝ] ℝ) (φ ν))
    (hφ : HasDerivAt φ φ' ω) (p : X) :
    𝓔'' φ' p = ⟪ι (φ ω), ι p⟫ + ω * ⟪ι φ', ι p⟫ := by
  set L := (innerSL ℝ).bilinearComp ι ι
  -- Near `ω`, the critical point equation reads `𝓔' (φ ν) = ν • L (φ ν)`.
  have heq : (fun ν ↦ 𝓔' (φ ν)) =ᶠ[𝓝 ω] fun ν ↦ ν • L (φ ν) := by
    filter_upwards [hcrit, hφ.continuousAt.eventually h𝓔] with ν hν hν'
    have h := hν'.sub ((ι.hasFDerivAt_norm_sq_div_two (φ ν)).const_mul ν)
    exact sub_eq_zero.mp (h.unique hν)
  have h₁ := (h𝓔'.comp_hasDerivAt ω hφ).congr_of_eventuallyEq heq.symm
  have h₂ := (hasDerivAt_id ω).fun_smul (L.hasFDerivAt.comp_hasDerivAt ω hφ)
  have h := congr($(h₁.unique h₂) p)
  simpa [L, add_comm] using h

/-! ### Positivity and coercivity of the second variation -/

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
/-- *Positivity of the second variation under the charge and phase constraints.* Let {lean}`S` be a
symmetric bilinear form on {lean}`X`, and let {lean}`χ`, {lean}`ψ`, {lean}`φ`, {lean}`φ'` satisfy:

* $`S \chi = \mu \langle \iota \chi, \iota \cdot \rangle` with $`\mu \ne 0`, and
  {lean}`⟪ι χ, ι ψ⟫ = 0`;
* $`S(q, q) > 0` for every nonzero $`q` orthogonal in {lean}`H` to {lean}`χ` and {lean}`ψ`;
* $`S \varphi' = \langle \iota \varphi, \iota \cdot \rangle`, {lean}`⟪ι ψ, ι φ'⟫ = 0` and
  {lean}`⟪ι φ, ι φ'⟫ < 0`.

Then {lean}`S p p > 0` for every nonzero {lean}`p` orthogonal in {lean}`H` to {lean}`φ` and
{lean}`ψ`. For the second variation {lean}`S` of the action at a bound state {lean}`φ` on a branch
with derivative {lean}`φ'`, and $`\psi = J \varphi`, the hypotheses follow from Ohta's assumptions
(B1) and (B2a), from $`S(J \varphi) = 0`, which is the infinitesimal phase invariance, and from
$`\mathfrak{a}'' > 0`; the identity for {lean}`S φ'` is
{name}`TauCeti.apply_eq_inner_add_mul_inner_of_hasFDerivAt`. -/
theorem _root_.LinearMap.BilinForm.apply_self_pos_of_inner_eq_zero [AddCommGroup X] [Module ℝ X]
    {S : LinearMap.BilinForm ℝ X}
    (hS : S.IsSymm)
    {ι : X →ₗ[ℝ] H} {χ ψ φ φ' p : X} {μ : ℝ} (hμ : μ ≠ 0) (hχ : ∀ q, S χ q = μ * ⟪ι χ, ι q⟫)
    (hχψ : ⟪ι χ, ι ψ⟫ = 0)
    (hpos : ∀ q, q ≠ 0 → ⟪ι χ, ι q⟫ = 0 → ⟪ι ψ, ι q⟫ = 0 → 0 < S q q)
    (hφ' : ∀ q, S φ' q = ⟪ι φ, ι q⟫) (hψφ' : ⟪ι ψ, ι φ'⟫ = 0) (hneg : ⟪ι φ, ι φ'⟫ < 0)
    (hp : p ≠ 0) (hpφ : ⟪ι φ, ι p⟫ = 0) (hpψ : ⟪ι ψ, ι p⟫ = 0) :
    0 < S p p := by
  -- Apply the constrained positivity lemma to `S` on `W = {q | ⟪ι ψ, ι q⟫ = 0}`, with `e = χ`
  -- and `h = φ'`.
  set W := LinearMap.ker ((innerₛₗ ℝ (ι ψ)).comp ι)
  have hW (q : X) : q ∈ W ↔ ⟪ι ψ, ι q⟫ = 0 := by simp [W]
  have hχ0 (q : X) : S χ q = 0 ↔ ⟪ι χ, ι q⟫ = 0 := by
    rw [hχ, mul_eq_zero, or_iff_right hμ]
  let e : W := ⟨χ, (hW χ).2 (real_inner_comm (ι χ) (ι ψ) ▸ hχψ)⟩
  let h : W := ⟨φ', (hW φ').2 hψφ'⟩
  let f : W := ⟨p, (hW p).2 hpψ⟩
  have hB := hS.restrict W
  have hposW (q : W) (hq : S.restrict W e q = 0) : 0 ≤ S.restrict W q q := by
    rcases eq_or_ne (q : X) 0 with hq0 | hq0
    · simp [hq0]
    · exact (hpos q hq0 ((hχ0 q).1 hq) ((hW q).1 q.property)).le
  have hh : S.restrict W h h < 0 := by simpa [h, hφ'] using hneg
  have hf : S.restrict W h f = 0 := by simpa [h, f, hφ'] using hpφ
  have hnonneg := LinearMap.BilinForm.apply_self_nonneg_of_apply_eq_zero hB hposW hh.le
    (fun hk ↦ hh.ne (by simp [LinearMap.mem_ker.mp hk])) hf
  refine hnonneg.lt_of_ne' fun h0 ↦ ?_
  -- A null vector `f` of `S` on `W` is in the radical, so `S f χ = 0`, and `f` is orthogonal
  -- to `χ`; then `S f f > 0`.
  have hker := (LinearMap.BilinForm.apply_self_eq_zero_iff_mem_ker_of_apply_self_neg hB hposW hh
    hf).1 h0
  have hfe : S p χ = 0 := congr($(LinearMap.mem_ker.mp hker) e)
  rw [hS.eq] at hfe
  exact (hpos p hp ((hχ0 p).1 hfe) hpψ).ne' h0

/-- *Coercivity of the second variation at a stable bound state.* Let {lean}`X` be reflexive, and
let {lean}`S` be a bounded symmetric bilinear form on {lean}`X` satisfying the hypotheses of
{name}`LinearMap.BilinForm.apply_self_pos_of_inner_eq_zero` and Ohta's assumption (B3), needed only
along sequences orthogonal in {lean}`H` to {lean}`φ` and {lean}`ψ`: $`p \mapsto S p p` is weakly
sequentially lower semicontinuous, and $`\liminf(S, u(n), u(n)) > 0` for every sequence of unit
vectors tending weakly to $`0`. Then there is $`c > 0` with $`c \|p\|^2 \le S p p` for every $`p`
orthogonal in {lean}`H` to {lean}`φ` and {lean}`ψ`. -/
theorem exists_pos_mul_norm_sq_le_apply_self_of_inner_eq_zero
    (hX : Surjective (inclusionInDoubleDual ℝ X)) {S : X →L[ℝ] X →L[ℝ] ℝ}
    (hS : ∀ p q, S p q = S q p) {ι : X →L[ℝ] H} {χ ψ φ φ' : X} {μ : ℝ} (hμ : μ ≠ 0)
    (hχ : ∀ q, S χ q = μ * ⟪ι χ, ι q⟫) (hχψ : ⟪ι χ, ι ψ⟫ = 0)
    (hpos : ∀ q, q ≠ 0 → ⟪ι χ, ι q⟫ = 0 → ⟪ι ψ, ι q⟫ = 0 → 0 < S q q)
    (hφ' : ∀ q, S φ' q = ⟪ι φ, ι q⟫) (hψφ' : ⟪ι ψ, ι φ'⟫ = 0) (hneg : ⟪ι φ, ι φ'⟫ < 0)
    (hlsc : ∀ (u : ℕ → X) (p : X), (∀ n, ⟪ι φ, ι (u n)⟫ = 0 ∧ ⟪ι ψ, ι (u n)⟫ = 0) →
      Tendsto (fun n ↦ toWeakSpace ℝ X (u n)) atTop (𝓝 (toWeakSpace ℝ X p)) →
        S p p ≤ liminf (fun n ↦ S (u n) (u n)) atTop)
    (hnull : ∀ u : ℕ → X, (∀ n, ⟪ι φ, ι (u n)⟫ = 0 ∧ ⟪ι ψ, ι (u n)⟫ = 0) → (∀ n, ‖u n‖ = 1) →
      Tendsto (fun n ↦ toWeakSpace ℝ X (u n)) atTop (𝓝 0) →
        0 < liminf (fun n ↦ S (u n) (u n)) atTop) :
    ∃ c > 0, ∀ p, ⟪ι φ, ι p⟫ = 0 → ⟪ι ψ, ι p⟫ = 0 → c * ‖p‖ ^ 2 ≤ S p p := by
  set V := ((innerSL ℝ (ι φ)).comp ι).ker ⊓ ((innerSL ℝ (ι ψ)).comp ι).ker
  have hV (p : X) : p ∈ V ↔ ⟪ι φ, ι p⟫ = 0 ∧ ⟪ι ψ, ι p⟫ = 0 := by simp [V]
  have hVc : IsClosed (V : Set X) :=
    (ContinuousLinearMap.isClosed_ker _).inter (ContinuousLinearMap.isClosed_ker _)
  have hSsymm : LinearMap.BilinForm.IsSymm (ContinuousLinearMap.toLinearMap₁₂ S) :=
    ⟨fun p q ↦ by simpa using hS p q⟩
  obtain ⟨c, hc, hcV⟩ := exists_pos_mul_norm_sq_le_apply_self hX hVc
    (fun p hp hp0 ↦ by
      simpa using LinearMap.BilinForm.apply_self_pos_of_inner_eq_zero
        (S := ContinuousLinearMap.toLinearMap₁₂ S) hSsymm (ι := (ι : X →ₗ[ℝ] H)) hμ
        (by simpa using hχ) hχψ (by simpa using hpos) (by simpa using hφ') hψφ' hneg hp0
        ((hV p).1 hp).1 ((hV p).1 hp).2)
    (fun u p hu ↦ hlsc u p fun n ↦ (hV _).1 (hu n)) (fun u hu ↦ hnull u fun n ↦ (hV _).1 (hu n))
  exact ⟨c, hc, fun p hpφ hpψ ↦ hcV p ((hV p).2 ⟨hpφ, hpψ⟩)⟩

end TauCeti
