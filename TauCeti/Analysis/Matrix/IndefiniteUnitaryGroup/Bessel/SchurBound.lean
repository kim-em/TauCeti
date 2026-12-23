/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.ContinuousMap.Basic
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.BesselFunction
public import TauCeti.MeasureTheory.Group.Convolution.IdempotentKernel.QuotientSchurBound
import Mathlib.MeasureTheory.Group.Integral
import TauCeti.MeasureTheory.Group.Convolution.RightRegularIntegral
import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.SecondCountable
import scripts.DocRoles

set_option doc.verso true

/-!
# Schur bounds for Bessel functions

Let $`G` be a group with a measure $`\mu` and a second measure $`\mu_q`, standing for the measure of
a quotient read on a fundamental domain. A function $`W : G \to E` satisfies *Schur's inequality*
with constant $`D` ($`\operatorname{SchurLe}(\mu, \mu_q, W, D)`) if, for every integrable $`\varphi`
on $`G`,
$`\int^{-} \left\|\int \varphi(y) W(\gamma y)\, d\mu(y)\right\|^2 d\mu_q(\gamma) \le D \cdot \int^{-} |\varphi|^2\, d\mu`,
with lower Lebesgue integrals outside. The inner Bochner integral is $`0` at every $`\gamma` where
$`y \mapsto \varphi(y) \cdot W(\gamma y)` is not $`\mu`-integrable, and the predicate does not make
$`\gamma \mapsto \int \varphi(y) W(\gamma y)\, d\mu(y)` measurable.

On the unitary group $`G` of the split form of $`\operatorname{diag}(1_{\kappa}, -N)`, a function
$`W` has a *Schur bound* $`(B, D)` for the type $`\pi` ({forward}`TauCeti.HasSchurBound`) if it is
the first member $`V([])` of a family $`V(w)` of continuous Bessel functions of type $`\pi`, indexed
by words $`w` in pairs of basis indices, such that the derivative of $`V(w)` along a curve with
logarithmic derivative $`X` is $`\sum X(a, c) \cdot V((a, c) :: w)`, and every $`V(w)` with
$`|w| \le 2 (\varrho + 1)^2` satisfies Schur's inequality with constant $`B^{2 |w|} \cdot D`. Only
the words of length at most $`2 (\varrho + 1)^2` carry bounds; a derivative of $`W` along a right
translation in the direction $`X` is a combination of the $`V(w)` with coefficients the entries of
$`X`, so its bound also involves those coefficients.

## Main definitions

* $`\operatorname{SchurLe}(\mu, \mu_q, W, D)`: Schur's inequality with constant $`D`.
* $`\operatorname{HasSchurBound}(\varrho, N, \mu, \mu_q, \pi, W, B, D)`: $`W` has the Schur bound
  $`(B, D)`.

## Main results

* {forward}`TauCeti.SchurLe.mono`: Schur's inequality persists for a larger constant.
* {forward}`TauCeti.HasSchurBound.isBesselFunction`, {forward}`TauCeti.HasSchurBound.continuous`: a
  function with a Schur bound is a continuous Bessel function.
* {forward}`TauCeti.HasSchurBound.schurLe`: it satisfies Schur's inequality with constant $`D`.
* {forward}`TauCeti.HasSchurBound.mono`: a Schur bound $`(B, D)` is a Schur bound $`(B', D')` for
  $`|B| \le |B'|` and $`D \le D'`.
* {forward}`TauCeti.schurLe_def`, {forward}`TauCeti.hasSchurBound_def`: the defining formulas.
* {forward}`TauCeti.schurLe_zero`, {forward}`TauCeti.hasSchurBound_zero`: the zero function
  satisfies both.
* {forward}`TauCeti.IsBesselFunction.hasSchurBound_of_isIdempotentKernel`: a Bessel function
  reproduced by an idempotent kernel $`\psi`, equipped with integrable right-derivative kernels
  $`X(w)` whose $`L^2` norms are controlled by $`B^{2 |w|} \cdot \|\psi 1\|`, has the Schur bound
  $`\left(B, \|\psi(1)\|^{-1} \cdot \int^{-} \|F\|_e^2\, \partial(\operatorname{cutoffMeasure}(\nu, \mu))\right)`.

## Implementation notes

The source fixes the quotient measure of $`U \backslash G`; here it is any measure $`\mu_q`, so that
the cutoff measures $`\operatorname{cutoffMeasure}(\nu, \mu)` used for Bessel functions in
{name (scope := "TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.Orthonormality")}`TauCeti.IsBesselFunction.integral_inner_basis_mul_inner_eq_ite`
can be used. {forward}`TauCeti.SchurLe` involves no Bessel structure and is stated for any group, as
the hypothesis of a Schur bound.

## References

* Adapted from the source's Schur inequality predicate and the source's real-place Schur bound
  predicate in [grh/src/New/Spanning/Bessel/Basic.lean][Basic] ([Basic][short-proof]) and the
  source's lemma giving a Schur bound from a convolution identity in
  [grh/src/New/Spanning/Bessel/SchurBound.lean][SchurBound] ([SchurBound][short-proof-schur]) of
  lsernau/grh-lean (Apache 2.0, Copyright 2026 Anthropic, PBC). There the values lie in
  $`\mathbb{C}^I`, $`N = 1`, the quotient measure is fixed, the idempotent kernel is the
  discrete-series kernel $`\operatorname{deg} \cdot c_{\lambda}`, and the type takes values in
  unitary matrices; here the values lie in any complex normed (or inner product) space, $`\mu`,
  $`\mu_q`, $`\psi`, and the derivative kernels $`X` are parameters, and the type takes values in
  linear isometries.

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Bessel/Basic.lean
[short-proof-schur]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Bessel/SchurBound.lean

[Basic]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Bessel/Basic.lean
[SchurBound]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Bessel/SchurBound.lean
-/

public section

open Matrix MeasureTheory
open scoped ENNReal

namespace TauCeti

section SchurLe

variable {G E : Type*} [Group G] [MeasurableSpace G] [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- *Schur's inequality* with constant {lean}`D`: for every {lean}`μ`-integrable $`\varphi` on
{lean}`G`, the lower Lebesgue integral
$`\int^{-} \left\|\int \varphi(y) W(\gamma y)\, d\mu(y)\right\|^2 d\mu_q(\gamma)` is at most
$`D \cdot \int^{-} |\varphi|^2\, d\mu`. The inner Bochner integral is $`0` at every $`\gamma` where
$`y \mapsto \varphi(y) \cdot W(\gamma y)` is not {lean}`μ`-integrable, and the predicate does not
make $`\gamma \mapsto \int \varphi(y) W(\gamma y)\, d\mu(y)` measurable. If {lean}`E` is not
complete, every Bochner integral in {lean}`E` is $`0` and the inequality holds for every {lean}`W`.
-/
def SchurLe (μ μq : Measure G) (W : G → E) (D : ℝ≥0∞) : Prop :=
  ∀ φ : G → ℂ, Integrable φ μ →
    ∫⁻ γ, ‖∫ y, φ y • W (γ * y) ∂μ‖ₑ ^ 2 ∂μq ≤ D * ∫⁻ y, ‖φ y‖ₑ ^ 2 ∂μ

variable {μ μq : Measure G} {W : G → E} {D D' : ℝ≥0∞}

/-- The defining formula of {name}`TauCeti.SchurLe`. -/
theorem schurLe_def : SchurLe μ μq W D ↔ ∀ φ : G → ℂ, Integrable φ μ →
    ∫⁻ γ, ‖∫ y, φ y • W (γ * y) ∂μ‖ₑ ^ 2 ∂μq ≤ D * ∫⁻ y, ‖φ y‖ₑ ^ 2 ∂μ :=
  Iff.rfl

/-- Schur's inequality persists for a larger constant. -/
theorem SchurLe.mono (h : SchurLe μ μq W D) (hD : D ≤ D') : SchurLe μ μq W D' :=
  fun φ hφ ↦ (h φ hφ).trans (by gcongr)

/-- The zero function satisfies Schur's inequality with every constant. -/
@[simp]
theorem schurLe_zero : SchurLe μ μq (0 : G → E) D := fun φ _ ↦ by simp

end SchurLe

section HasSchurBound

variable {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ] {N : ℂ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

variable (ϱ N) in
/-- {lean}`W` has the *Schur bound* $`(B, D)` for the type {lean}`π`: there is a family $`V(w)` of
continuous functions, $`w` a word in pairs of basis indices, with $`V([]) = W`, such that for every
word $`w`
* $`V(w)` is a Bessel function of type {lean}`π`;
* along every curve $`\gamma` with $`\gamma'(t) = \gamma(t) X`, the derivative of
  $`V w \circ \gamma` at $`t` is $`\sum_a \sum_c X(a, c) \cdot V((a, c) :: w)(\gamma(t))`;
* if $`|w| \le 2 (\varrho + 1)^2`, then $`V(w)` satisfies Schur's inequality with constant
  $`B^{2 |w|} \cdot D`.
-/
def HasSchurBound [MeasurableSpace (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N)))]
    (μ μq : Measure (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N))))
    (π : unitaryGroup κ ℂ →* (E ≃ₗᵢ[ℂ] E))
    (W : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N)) → E) (B : ℝ) (D : ℝ≥0∞) : Prop :=
  ∃ V : List (BesselIndex ϱ κ × BesselIndex ϱ κ) →
      C(unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N)), E),
    W = V [] ∧
    ∀ w : List (BesselIndex ϱ κ × BesselIndex ϱ κ),
      IsBesselFunction ϱ N π (V w) ∧
      (∀ (γ : ℝ → unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N)))
        (X : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) (t : ℝ),
        HasDerivAt (fun s ↦ ((γ s : GL (BesselIndex ϱ κ) ℂ) :
            Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ))
          (((γ t : GL (BesselIndex ϱ κ) ℂ) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) * X) t →
        HasDerivAt (V w ∘ γ) (∑ a, ∑ c, X a c • V ((a, c) :: w) (γ t)) t) ∧
      (w.length ≤ 2 * (ϱ + 1) ^ 2 →
        SchurLe μ μq (V w) (ENNReal.ofReal (B ^ (2 * w.length)) * D))

variable [MeasurableSpace (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N)))]
  {μ μq : Measure (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N)))}
  {π : unitaryGroup κ ℂ →* (E ≃ₗᵢ[ℂ] E)}
  {W : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N)) → E} {B B' : ℝ} {D D' : ℝ≥0∞}

/-- The defining formula of {name}`TauCeti.HasSchurBound`. -/
theorem hasSchurBound_def : HasSchurBound ϱ N μ μq π W B D ↔
    ∃ V : List (BesselIndex ϱ κ × BesselIndex ϱ κ) →
        C(unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N)), E),
      W = V [] ∧
      ∀ w : List (BesselIndex ϱ κ × BesselIndex ϱ κ),
        IsBesselFunction ϱ N π (V w) ∧
        (∀ (γ : ℝ → unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N)))
          (X : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) (t : ℝ),
          HasDerivAt (fun s ↦ ((γ s : GL (BesselIndex ϱ κ) ℂ) :
              Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ))
            (((γ t : GL (BesselIndex ϱ κ) ℂ) :
              Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) * X) t →
          HasDerivAt (V w ∘ γ) (∑ a, ∑ c, X a c • V ((a, c) :: w) (γ t)) t) ∧
        (w.length ≤ 2 * (ϱ + 1) ^ 2 →
          SchurLe μ μq (V w) (ENNReal.ofReal (B ^ (2 * w.length)) * D)) :=
  Iff.rfl

/-- The zero function has every Schur bound: take the zero family. -/
@[simp]
theorem hasSchurBound_zero :
    HasSchurBound ϱ N μ μq π (0 : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N)) → E) B D :=
  ⟨fun _ ↦ 0, rfl, fun _ ↦ ⟨IsBesselFunction.zero, fun _ _ _ _ ↦ by simp, fun _ ↦ schurLe_zero⟩⟩

namespace HasSchurBound

/-- A function with a Schur bound is a Bessel function. -/
@[grind →]
theorem isBesselFunction (h : HasSchurBound ϱ N μ μq π W B D) : IsBesselFunction ϱ N π W := by
  obtain ⟨V, rfl, hV⟩ := h
  exact (hV []).1

/-- A function with a Schur bound is continuous. -/
@[grind →]
theorem continuous (h : HasSchurBound ϱ N μ μq π W B D) : Continuous W := by
  obtain ⟨V, rfl, -⟩ := h
  exact (V []).continuous

/-- A function with a Schur bound $`(B, D)` satisfies Schur's inequality with constant {lean}`D`. -/
@[grind →]
theorem schurLe (h : HasSchurBound ϱ N μ μq π W B D) : SchurLe μ μq W D := by
  obtain ⟨V, rfl, hV⟩ := h
  simpa using (hV []).2.2 (Nat.zero_le _)

/-- A Schur bound $`(B, D)` is also a Schur bound $`(B', D')` for $`|B| \le |B'|` and $`D \le D'`.
-/
theorem mono (h : HasSchurBound ϱ N μ μq π W B D) (hB : |B| ≤ |B'|) (hD : D ≤ D') :
    HasSchurBound ϱ N μ μq π W B' D' := by
  obtain ⟨V, hW, hV⟩ := h
  refine ⟨V, hW, fun w ↦ ⟨(hV w).1, (hV w).2.1, fun hw ↦ ((hV w).2.2 hw).mono ?_⟩⟩
  -- the exponent is even, so `B ^ (2 |w|) = |B| ^ (2 |w|)`, and likewise for `B'`
  rw [← (even_two_mul w.length).pow_abs B, ← (even_two_mul w.length).pow_abs B']
  gcongr

end HasSchurBound

/-- *Schur's bound for a Bessel function fixed by an idempotent kernel.* Let {lean}`ψ` be an
idempotent kernel for a left- and inversion-invariant locally finite inner-regular measure {lean}`μ`
on $`G = U(\operatorname{splitGram}(\varrho, \operatorname{middleGram}(N)))`, and let {lean}`ν` be
an s-finite inversion-invariant measure on
$`\operatorname{besselU}(\varrho, \operatorname{middleGram}(N))` with an orbit cutoff. Let {lean}`F`
be a Bessel function of type {lean}`π` into a complex inner product space {lean}`E`, integrable for
{lean}`ν.cutoffMeasure μ` and reproduced by {lean}`ψ`. Given integrable kernels $`X(w)` with
$`X [] = \psi`, $`\psi \star X(w) = X(w)`,
$`\left(\int \|X(w)\|^2\, \partial\mu\right) / \|\psi(1)\| \le B^{2 \cdot \operatorname{length}(w)}`
for $`\operatorname{length}(w) \le 2 (\varrho + 1)^2`, and whose right convolutions with {lean}`F`
satisfy the right-derivative chain rule, {lean}`F` has the Schur bound
$`\left(B, \|\psi(1)\|^{-1} \cdot \int^{-} \|F\|_e^2\, \partial(\operatorname{cutoffMeasure}(\nu, \mu))\right)`.
-/
theorem IsBesselFunction.hasSchurBound_of_isIdempotentKernel
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [BorelSpace (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N)))]
    [MeasurableSpace (besselU ϱ (middleGram (κ := κ) N))]
    [MeasurableInv (besselU ϱ (middleGram (κ := κ) N))]
    [MeasurableSMul₂ (besselU ϱ (middleGram (κ := κ) N))
      (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N)))]
    {ν : Measure (besselU ϱ (middleGram (κ := κ) N))} [SFinite ν] [ν.IsInvInvariant]
    [HasOrbitCutoff ν (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N)))]
    {μ : Measure (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N)))}
    [μ.IsMulLeftInvariant] [μ.IsInvInvariant] [IsLocallyFiniteMeasure μ]
    [μ.InnerRegularCompactLTTop]
    {π : unitaryGroup κ ℂ →* (E ≃ₗᵢ[ℂ] E)}
    {F : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N)) → E}
    (hF : IsBesselFunction ϱ N π F) (hFν : Integrable F (ν.cutoffMeasure μ))
    {ψ : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N)) → ℂ}
    (hψ : IsIdempotentKernel ψ μ)
    (hFψ : ∀ y, ∫ a, ψ a⁻¹ • F (y * a) ∂μ = F y)
    {X : List (BesselIndex ϱ κ × BesselIndex ϱ κ) →
      unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N)) → ℂ}
    (hX_nil : X [] = ψ) (hX_int : ∀ w, Integrable (X w) μ)
    (hX_conv : ∀ w, w.length ≤ 2 * (ϱ + 1) ^ 2 → ∀ y, ∫ a, X w a⁻¹ * ψ (y * a) ∂μ = X w y)
    {B : ℝ}
    (hX_norm : ∀ w, w.length ≤ 2 * (ϱ + 1) ^ 2 →
      (∫ g, ‖X w g‖ ^ 2 ∂μ) / ‖ψ 1‖ ≤ B ^ (2 * w.length))
    (hX_deriv : ∀ (w : List (BesselIndex ϱ κ × BesselIndex ϱ κ))
      (γ : ℝ → unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N)))
      (Z : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) (t : ℝ),
      HasDerivAt (fun s ↦ ((γ s : GL (BesselIndex ϱ κ) ℂ) :
          Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ))
        (((γ t : GL (BesselIndex ϱ κ) ℂ) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) * Z) t →
      HasDerivAt ((fun y ↦ ∫ a, X w a⁻¹ • F (y * a) ∂μ) ∘ γ)
        (∑ a, ∑ c, Z a c • ∫ u, X ((a, c) :: w) u⁻¹ • F (γ t * u) ∂μ) t) :
    HasSchurBound ϱ N μ (ν.cutoffMeasure μ) π F B
      (ENNReal.ofReal ‖ψ 1‖⁻¹ * ∫⁻ y, ‖F y‖ₑ ^ 2 ∂ν.cutoffMeasure μ) := by
  by_cases hE : CompleteSpace E
  swap
  · have hF0 : F = 0 := funext fun y ↦ (hFψ y).symm.trans (integral_of_not_completeSpace hE)
    rw [hF0]
    exact hasSchurBound_zero
  obtain ⟨C, hC⟩ := hF.exists_norm_le
  have hFtop : MemLp F ∞ μ :=
    memLp_top_of_bound hF.stronglyMeasurable.aestronglyMeasurable C (Filter.Eventually.of_forall hC)
  refine ⟨fun w ↦ ⟨fun y ↦ ∫ a, X w a⁻¹ • F (y * a) ∂μ,
      continuous_integral_smul_apply_mul (hX_int w).comp_inv hFtop⟩,
    funext fun y ↦ by simp [hX_nil, hFψ],
    fun w ↦ ⟨hF.integral_smul_apply_mul (hX_int w).comp_inv, hX_deriv w, fun hw φ hφ ↦ ?_⟩⟩
  have hle := hψ.lintegral_cutoffMeasure_eNorm_sq_le (ρ := ν)
    (c := fun n ↦ (besselPhase n : ℂ)) (fun n ↦ Circle.norm_coe _)
    hF.stronglyMeasurable hFν hF.apply_smul hC hFψ (hX_int w) (hX_conv w hw) hφ
  exact hle.trans (by gcongr; exact hX_norm w hw)

end HasSchurBound

end TauCeti
