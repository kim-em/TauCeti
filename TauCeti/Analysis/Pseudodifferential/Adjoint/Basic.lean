/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import TauCeti.Analysis.InnerProductSpace.Adjoint
public import TauCeti.Analysis.Pseudodifferential.RightQuantization
import TauCeti.Analysis.Pseudodifferential.OutputSupport.Basic
import TauCeti.Analysis.Distribution.TestFunction.Inner
import TauCeti.Analysis.Fourier.Adjoint
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Basic
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Peetre
import TauCeti.MeasureTheory.Function.L2Space
import scripts.DocRoles

set_option doc.verso true

/-!
# The adjoint of a quantization

Let $`a` be a symbol of order $`m` on $`\mathbb{R}^n` ({name}`TauCeti.Symbol` applied to $`n`, $`V`,
$`W` and $`m`) whose estimates hold uniformly in the position ({name}`TauCeti.Symbol.IsUniform`),
with values in operators between complex Hilbert spaces $`V` and $`W`. Its left quantization
$`\operatorname{Op}(a) u (x) = \int \exp(2\pi i \langle \zeta, x\rangle) a(x, 2\pi\zeta) (\mathcal{F} u(\zeta)) \, d\zeta`
({name}`TauCeti.quantizeSchwartzValue`) has a formal adjoint on Schwartz space: the right
quantization $`\operatorname{Op}_R(a^\dagger)` of the pointwise adjoint $`a(y, \xi)^\dagger`
({name}`TauCeti.Symbol.quantizeRightUniformCLM`), with

$`\int \langle \operatorname{Op}(a) u, v\rangle = \int \langle u, \operatorname{Op}_R(a^\dagger) v\rangle`

for all Schwartz functions $`u` and $`v`. If $`a` has moreover compact spatial support, the formal
adjoint is again a left quantization: for the adjoint symbol

$`a^*(y, \xi) = \left(\int \exp(2\pi i \langle \theta, y\rangle) \hat{a}(\theta, \xi - 2\pi\theta) \, d\theta\right)^\dagger`,

where $`\hat{a}(\theta, \xi)` is the Fourier transform of the position slice $`x \mapsto a(x, \xi)`
and $`\dagger` is the Hilbert space adjoint,
$`\int \langle \operatorname{Op}(a) u, v\rangle = \int \langle u, \operatorname{Op}(a^*) v\rangle`
for all Schwartz functions $`u` and $`v`. In angular frequency the formula reads
$`a^*(y, \xi) = (2\pi)^{-n} \int \exp(-i \langle y, \eta\rangle) \hat{a}(\eta / 2\pi, \xi - \eta)^\dagger \, d\eta`.
The adjoint symbol has order $`m`, with estimates uniform in the position, but in general not
compact spatial support.

## Main declarations

* {forward}`TauCeti.Symbol.adjoint` of $`a` and ha: the adjoint symbol $`a^*`, a symbol of order
  $`m`, with its formula {forward}`TauCeti.Symbol.coefficient_adjoint`.
* {forward}`TauCeti.Symbol.isUniform_adjoint`: $`a^*` satisfies the symbol estimates uniformly in
  the position.
* {forward}`TauCeti.Symbol.spatialDeriv_adjoint`, {forward}`TauCeti.Symbol.frequencyDeriv_adjoint`:
  derivatives commute with taking adjoint symbols, $`\partial (a^*) = (\partial a)^*`.
* {forward}`TauCeti.Symbol.adjoint_add`, {forward}`TauCeti.Symbol.adjoint_smul`,
  {forward}`TauCeti.Symbol.adjoint_sub`: the adjoint symbol is conjugate-linear,
  $`(a + b)^* = a^* + b^*` and $`(c \bullet a)^* = \operatorname{conj}(c) \bullet a^*`.
* {forward}`TauCeti.Symbol.integral_inner_quantizeUniformCLM`: for a uniform symbol $`a`,
  $`\operatorname{Op}_R(a^\dagger)` is the formal adjoint of $`\operatorname{Op}(a)`, and dually
  {forward}`TauCeti.Symbol.integral_inner_quantizeRightUniformCLM`: $`\operatorname{Op}(c^\dagger)`
  is the formal adjoint of $`\operatorname{Op}_R(c)`.
* {forward}`TauCeti.Symbol.integral_inner_quantizeSchwartzValue_adjoint`: the quantization of $`a^*`
  is the formal adjoint of the quantization of $`a`, and
  {forward}`TauCeti.Symbol.coefficient_eq_adjoint_of_forall_integral_inner_eq`: $`a^*` is the only
  symbol, of any order, with this property.
* {forward}`TauCeti.Symbol.quantizeUniformCLM_adjoint`: as an operator on Schwartz space, the
  quantization of $`a^*` is the right quantization of the pointwise adjoint $`a(x, \xi)^\dagger`.
* {forward}`TauCeti.Symbol.HasCompactSpatialSupport.exists_norm_fourier_slice_sub_smul_le`: the
  decay of $`\hat{a}(\theta, \xi - s\theta)` in $`\theta`, uniformly for bounded shifts $`s`, with
  the continuity, integrability and growth bound of the integrand
  $`\exp(2\pi i \langle \theta, x\rangle) \hat{a}(\theta, \xi - s\theta)`
  ({forward (full := TauCeti.Symbol.HasCompactSpatialSupport.continuous_fourierChar_smul_fourier_slice_sub_smul)}`HasCompactSpatialSupport.continuous_fourierChar_smul_fourier_slice_sub_smul`,
  {forward (full := TauCeti.Symbol.HasCompactSpatialSupport.integrable_fourierChar_smul_fourier_slice_sub_smul)}`HasCompactSpatialSupport.integrable_fourierChar_smul_fourier_slice_sub_smul`,
  {forward (full := TauCeti.Symbol.HasCompactSpatialSupport.exists_norm_integral_fourierChar_smul_fourier_slice_sub_smul_le)}`HasCompactSpatialSupport.exists_norm_integral_fourierChar_smul_fourier_slice_sub_smul_le`).
  For the symbols vanishing outside a fixed compact set $`K`, the constants of these bounds are
  finite sums of seminorms of $`a` on $`K`
  ({forward}`TauCeti.Symbol.exists_norm_fourier_slice_sub_smul_le_sum_seminorm`,
  {forward}`TauCeti.Symbol.exists_norm_integral_fourierChar_smul_fourier_slice_sub_smul_le_sum_seminorm`),
  which makes the adjoint symbol continuous in $`a`.

The asymptotic expansion
$`a^* \sim \sum_\alpha \frac{1}{\alpha!} \partial_\xi^\alpha D_x^\alpha a^\dagger` of the adjoint
symbol is in {module -checked}`TauCeti.Analysis.Pseudodifferential.Adjoint.Expansion`, and the
adjoint of a classical symbol in
{module -checked}`TauCeti.Analysis.Pseudodifferential.Adjoint.Classical`.

## Construction

The adjoint symbol is the left symbol {name}`TauCeti.Symbol.ofRight` of the right quantization of
the pointwise adjoint $`a(y, \xi)^\dagger`. The Fourier transform of $`x \mapsto a(x, \xi)^\dagger`
at $`\theta` is $`\hat{a}(-\theta, \xi)^\dagger`, so the formula for $`a^*` follows from that of
{name (full := TauCeti.Symbol.ofRight)}`ofRight` by the substitution $`\theta \mapsto -\theta`. The
order, the uniform estimates and the derivative rules are those of
{name (full := TauCeti.Symbol.ofRight)}`ofRight`.

For a uniform symbol both sides of the adjoint identity equal the absolutely convergent double
integral
$`\iint \exp(-2\pi i \langle x, \zeta\rangle) \langle a(x, 2\pi\zeta) \hat{u}(\zeta), v(x)\rangle \, d\zeta \, dx`.
For the left side this is the formula for $`\operatorname{Op}(a) u (x)`. For the right side,
Plancherel's theorem gives
$`\int \langle u, \operatorname{Op}_R(a^\dagger) v\rangle = \int \langle \hat{u}, \mathcal{F}(\operatorname{Op}_R(a^\dagger) v)\rangle`,
and the Fourier transform of $`\operatorname{Op}_R(a^\dagger) v` at $`\zeta` is
$`\int \exp(-2\pi i \langle x, \zeta\rangle) a(x, 2\pi\zeta)^\dagger v(x) \, dx`
({name}`TauCeti.Symbol.fourier_quantizeRightUniformCLM`). The integrand is bounded by
$`C \|v(x)\| \langle 2\pi\zeta\rangle^m \|\hat{u}(\zeta)\|`, so Fubini's theorem applies. For a
symbol with compact spatial support, $`\operatorname{Op}(a^*) = \operatorname{Op}_R(a^\dagger)` on
Schwartz space ({name}`TauCeti.Symbol.quantizeRightUniformCLM_eq_quantizeUniformCLM_ofRight`), which
gives the adjoint identity for $`a^*`.

## References

* M. Taylor, _Pseudodifferential Operators: Four Lectures at MSRI_ (2008), Lecture I, (2.3).
* L. Hörmander, _The Analysis of Linear Partial Differential Operators III_, Theorem 18.1.7.
-/

public section

noncomputable section

open MeasureTheory Real FourierTransform
open TopologicalSpace (Compacts)
open scoped SchwartzMap RealInnerProductSpace ContDiff

namespace TauCeti

namespace Symbol

variable {n : ℕ} {m : ℝ}

/-! ### Fourier transforms of the position slices -/

section Slice

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W]
  [NormedSpace ℂ W] {a : Symbol n V W m}

/-- The decay of $`\hat{a}(\theta, \xi - s\theta)` for shifts $`|s| \le R`, from the decay
$`(1 + \|\eta\|)^{n + 1 + \lceil |m| \rceil_+} \|\hat{a}(\eta, \xi)\| \le C_0 \langle\xi\rangle^m`
of the Fourier transform of the position slices. The decay of {forward_lean}`â` in its first
variable absorbs the growth of Peetre's inequality in the shift $`s\theta`. -/
private theorem norm_fourier_slice_sub_smul_le_of_decay {C₀ R : ℝ}
    (hdecay : ∀ η ξ : CoordinateSpace n, (1 + ‖η‖) ^ (n + 1 + ⌈|m|⌉₊) *
      ‖𝓕 (fun x ↦ a.coefficient (x, ξ)) η‖ ≤ C₀ * (1 + ‖ξ‖ ^ 2) ^ (m / 2))
    (hC₀ : 0 ≤ C₀) {s : ℝ} (hs : |s| ≤ R) (θ ξ : CoordinateSpace n) :
    ‖𝓕 (fun x ↦ a.coefficient (x, ξ - s • θ)) θ‖ ≤
      C₀ * 2 ^ (|m| / 2) * max R 1 ^ |m| *
        ((1 + ‖θ‖) ^ (-((n : ℝ) + 1)) * (1 + ‖ξ‖ ^ 2) ^ (m / 2)) := by
  set c := max R 1
  have hc : 1 ≤ c := le_max_right R 1
  set k := ⌈|m|⌉₊
  set t := 1 + ‖θ‖
  have ht : 0 < t := by positivity
  have h1 : 1 ≤ t := le_add_of_nonneg_right (norm_nonneg θ)
  -- Peetre's inequality for the shift by `sθ`, whose size is at most that of `cθ`.
  have hpeetre := one_add_norm_sq_rpow_le_mul_sub m (ξ - s • θ) ξ
  rw [sub_sub_cancel_left, norm_neg] at hpeetre
  have hshift : (1 + ‖s • θ‖ ^ 2) ^ (|m| / 2) ≤ (1 + ‖c • θ‖ ^ 2) ^ (|m| / 2) := by
    gcongr
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg (zero_le_one.trans hc)]
    gcongr
    exact hs.trans (le_max_left R 1)
  have hscale := one_add_norm_smul_sq_rpow_le hc |m| θ
  rw [abs_abs] at hscale
  -- The bracket `⟨θ⟩ ^ |m|` is at most `(1 + ‖θ‖) ^ k`.
  have hbr : (1 + ‖θ‖ ^ 2) ^ (|m| / 2) ≤ t ^ k := by
    calc (1 + ‖θ‖ ^ 2) ^ (|m| / 2) ≤ t ^ |m| :=
          one_add_norm_sq_rpow_le_one_add_norm_rpow θ (abs_nonneg m)
      _ ≤ t ^ (k : ℝ) := Real.rpow_le_rpow_of_exponent_le h1 (Nat.le_ceil _)
      _ = t ^ k := Real.rpow_natCast t k
  have hF := hdecay θ (ξ - s • θ)
  have hpow : t ^ (-((n : ℝ) + 1)) * t ^ (n + 1 + k) = t ^ k := by
    rw [← Real.rpow_natCast, ← Real.rpow_add ht, ← Real.rpow_natCast]
    push_cast
    ring_nf
  have hkey : t ^ (n + 1 + k) * ‖𝓕 (fun x ↦ a.coefficient (x, ξ - s • θ)) θ‖ ≤
      t ^ (n + 1 + k) * (C₀ * 2 ^ (|m| / 2) * c ^ |m| *
        (t ^ (-((n : ℝ) + 1)) * (1 + ‖ξ‖ ^ 2) ^ (m / 2))) := by
    refine hF.trans ?_
    calc C₀ * (1 + ‖ξ - s • θ‖ ^ 2) ^ (m / 2)
        ≤ C₀ * (2 ^ (|m| / 2) * (c ^ |m| * t ^ k) * (1 + ‖ξ‖ ^ 2) ^ (m / 2)) := by
          gcongr
          refine hpeetre.trans ?_
          gcongr
          exact hshift.trans (hscale.trans (by gcongr))
      _ = C₀ * 2 ^ (|m| / 2) * c ^ |m| *
            ((t ^ (-((n : ℝ) + 1)) * t ^ (n + 1 + k)) * (1 + ‖ξ‖ ^ 2) ^ (m / 2)) := by
          rw [hpow]
          ring
      _ = _ := by ring
  exact le_of_mul_le_mul_left hkey (by positivity)

/-- The decay of $`\hat{a}(\theta, \xi - s\theta)` for bounded shifts: for a symbol of order
{lean}`m` with compact spatial support and every {lean}`R`,
$`\|\hat{a}(\theta, \xi - s\theta)\| \le C (1 + \|\theta\|)^{-(n + 1)} \langle\xi\rangle^m` for all
$`|s| \le R`, which is integrable in $`\theta`. The adjoint symbol uses the shift $`s = 2\pi`. -/
theorem HasCompactSpatialSupport.exists_norm_fourier_slice_sub_smul_le
    (ha : a.HasCompactSpatialSupport) (R : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ s : ℝ, |s| ≤ R → ∀ θ ξ : CoordinateSpace n,
      ‖𝓕 (fun x ↦ a.coefficient (x, ξ - s • θ)) θ‖ ≤
        C * ((1 + ‖θ‖) ^ (-((n : ℝ) + 1)) * (1 + ‖ξ‖ ^ 2) ^ (m / 2)) := by
  obtain ⟨C₀, hC₀, hdecay⟩ := ha.exists_one_add_norm_pow_mul_norm_fourier_le (n + 1 + ⌈|m|⌉₊)
  exact ⟨_, by positivity, fun s hs ↦ norm_fourier_slice_sub_smul_le_of_decay hdecay hC₀ hs⟩

/-- *The decay of $`\hat{a}(\theta, \xi - s\theta)` with seminorm constants.* For a compact set
{lean}`K` and every {lean}`R` there are finitely many words $`\alpha` and a constant $`C` such that
every symbol $`a` of order {lean}`m` vanishing at positions outside {lean}`K` satisfies
$`\|\hat{a}(\theta, \xi - s\theta)\| \le C \left(\sum_\alpha p_{K,\alpha,[]}(a)\right) (1 + \|\theta\|)^{-(n + 1)} \langle\xi\rangle^m`
for all $`|s| \le R`. -/
theorem exists_norm_fourier_slice_sub_smul_le_sum_seminorm (K : Compacts (CoordinateSpace n))
    (R : ℝ) :
    ∃ (t : Finset (List (Fin n))) (C : ℝ), 0 ≤ C ∧ ∀ a : Symbol n V W m,
      (∀ x ∉ K, ∀ ξ, a.coefficient (x, ξ) = 0) → ∀ s : ℝ, |s| ≤ R → ∀ θ ξ : CoordinateSpace n,
        ‖𝓕 (fun x ↦ a.coefficient (x, ξ - s • θ)) θ‖ ≤
          C * (∑ α ∈ t, Symbol.seminorm K α [] a) *
            ((1 + ‖θ‖) ^ (-((n : ℝ) + 1)) * (1 + ‖ξ‖ ^ 2) ^ (m / 2)) := by
  obtain ⟨t, C, hC0, hC⟩ := exists_one_add_norm_pow_mul_norm_fourier_le_sum_seminorm (V := V)
    (W := W) (m := m) K (n + 1 + ⌈|m|⌉₊)
  refine ⟨t, C * 2 ^ (|m| / 2) * max R 1 ^ |m|, by positivity, fun a haK s hs θ ξ ↦ ?_⟩
  refine (norm_fourier_slice_sub_smul_le_of_decay (hC a haK)
    (mul_nonneg hC0 (Finset.sum_nonneg fun α _ ↦ apply_nonneg _ _)) hs θ ξ).trans_eq ?_
  ring

/-- The Fourier transform $`\hat{a}(g(t), h(t))` of a position slice is continuous along continuous
maps {lean}`g`, {lean}`h` into the dual position variable and the frequency. -/
private theorem HasCompactSpatialSupport.continuous_fourier_slice_comp
    (ha : a.HasCompactSpatialSupport) {X : Type*} [TopologicalSpace X]
    {g h : X → CoordinateSpace n} (hg : Continuous g) (hh : Continuous h) :
    Continuous fun t ↦ 𝓕 (fun x ↦ a.coefficient (x, h t)) (g t) :=
  (ha.continuous_fourier_slice.comp (hg.prodMk hh) :)


/-- The integrand $`\exp(2\pi i \langle \theta, x\rangle) \hat{a}(\theta, \xi - s\theta)` of the
adjoint symbol, with the frequency shift $`2\pi\theta` scaled to $`s\theta`, is continuous in
$`\theta`. -/
theorem HasCompactSpatialSupport.continuous_fourierChar_smul_fourier_slice_sub_smul
    (ha : a.HasCompactSpatialSupport) (s : ℝ) (x ξ : CoordinateSpace n) :
    Continuous fun θ : CoordinateSpace n ↦
      (𝐞 ⟪θ, x⟫ : ℂ) • 𝓕 (fun y ↦ a.coefficient (y, ξ - s • θ)) θ := by
  have h₁ : Continuous fun θ : CoordinateSpace n ↦ (𝐞 ⟪θ, x⟫ : ℂ) :=
    (Real.continuous_fourierChar.comp (continuous_id.inner continuous_const)).subtypeVal
  have h₂ : Continuous fun θ : CoordinateSpace n ↦
      𝓕 (fun y ↦ a.coefficient (y, ξ - s • θ)) θ := by
    exact ha.continuous_fourier_slice_comp continuous_id (by fun_prop)
  exact h₁.smul h₂

/-- The integrand $`\exp(2\pi i \langle \theta, x\rangle) \hat{a}(\theta, \xi - s\theta)` of the
adjoint symbol, with the frequency shift $`2\pi\theta` scaled to $`s\theta`, is integrable in
$`\theta`. -/
theorem HasCompactSpatialSupport.integrable_fourierChar_smul_fourier_slice_sub_smul
    (ha : a.HasCompactSpatialSupport) (s : ℝ) (x ξ : CoordinateSpace n) :
    Integrable fun θ : CoordinateSpace n ↦
      (𝐞 ⟪θ, x⟫ : ℂ) • 𝓕 (fun y ↦ a.coefficient (y, ξ - s • θ)) θ := by
  simpa only [neg_smul, ← sub_eq_add_neg] using
    ha.integrable_fourierChar_smul_fourier_slice_add_smul (-s) x ξ

/-- A bound $`C (1 + \|\theta\|)^{-(n + 1)} \langle\xi\rangle^m` on
$`\hat{a}(\theta, \xi - s\theta)` integrates to the bound $`C I \langle\xi\rangle^m` on
$`\int \exp(2\pi i \langle \theta, x\rangle) \hat{a}(\theta, \xi - s\theta) \, d\theta`, with $`I`
the integral of the weight. -/
private theorem norm_integral_fourierChar_smul_fourier_slice_sub_smul_le {C s : ℝ}
    {x ξ : CoordinateSpace n} (hC : ∀ θ, ‖𝓕 (fun x ↦ a.coefficient (x, ξ - s • θ)) θ‖ ≤
      C * ((1 + ‖θ‖) ^ (-((n : ℝ) + 1)) * (1 + ‖ξ‖ ^ 2) ^ (m / 2))) :
    ‖∫ θ, (𝐞 ⟪θ, x⟫ : ℂ) • 𝓕 (fun y ↦ a.coefficient (y, ξ - s • θ)) θ‖ ≤
      C * (∫ θ : CoordinateSpace n, (1 + ‖θ‖) ^ (-((n : ℝ) + 1))) * (1 + ‖ξ‖ ^ 2) ^ (m / 2) := by
  refine (norm_integral_le_of_norm_le ((integrable_one_add_norm_rpow_neg_add_one.mul_const
    ((1 + ‖ξ‖ ^ 2) ^ (m / 2))).const_mul C) (.of_forall fun θ ↦ ?_)).trans_eq ?_
  · rw [norm_smul, Circle.norm_coe, one_mul]
    exact hC θ
  · rw [integral_const_mul, integral_mul_const]
    ring

/-- The integral
$`\int \exp(2\pi i \langle \theta, x\rangle) \hat{a}(\theta, \xi - s\theta) \, d\theta`, whose
adjoint is the adjoint symbol for $`s = 2\pi`, grows at most like $`\langle\xi\rangle^m`, uniformly
in the position and in the shifts $`|s| \le R`. -/
theorem HasCompactSpatialSupport.exists_norm_integral_fourierChar_smul_fourier_slice_sub_smul_le
    (ha : a.HasCompactSpatialSupport) (R : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ s : ℝ, |s| ≤ R → ∀ x ξ : CoordinateSpace n,
      ‖∫ θ, (𝐞 ⟪θ, x⟫ : ℂ) • 𝓕 (fun y ↦ a.coefficient (y, ξ - s • θ)) θ‖ ≤
        C * (1 + ‖ξ‖ ^ 2) ^ (m / 2) := by
  obtain ⟨C, hC0, hC⟩ := ha.exists_norm_fourier_slice_sub_smul_le R
  exact ⟨_, mul_nonneg hC0 (integral_nonneg fun θ ↦ by positivity), fun s hs x ξ ↦
    norm_integral_fourierChar_smul_fourier_slice_sub_smul_le fun θ ↦ hC s hs θ ξ⟩

/-- *The growth of
$`\int \exp(2\pi i \langle \theta, x\rangle) \hat{a}(\theta, \xi - s\theta) \, d\theta` with
seminorm constants.* For a compact set {lean}`K` and every {lean}`R` there are finitely many words
$`\alpha` and a constant $`C` such that every symbol $`a` of order {lean}`m` vanishing at positions
outside {lean}`K` satisfies
$`\left\|\int \exp(2\pi i \langle \theta, x\rangle) \hat{a}(\theta, \xi - s\theta) \, d\theta\right\| \le C \left(\sum_\alpha p_{K,\alpha,[]}(a)\right) \langle\xi\rangle^m`
for all positions $`x` and all $`|s| \le R`. -/
theorem exists_norm_integral_fourierChar_smul_fourier_slice_sub_smul_le_sum_seminorm
    (K : Compacts (CoordinateSpace n)) (R : ℝ) :
    ∃ (t : Finset (List (Fin n))) (C : ℝ), 0 ≤ C ∧ ∀ a : Symbol n V W m,
      (∀ x ∉ K, ∀ ξ, a.coefficient (x, ξ) = 0) → ∀ s : ℝ, |s| ≤ R → ∀ x ξ : CoordinateSpace n,
        ‖∫ θ, (𝐞 ⟪θ, x⟫ : ℂ) • 𝓕 (fun y ↦ a.coefficient (y, ξ - s • θ)) θ‖ ≤
          C * (∑ α ∈ t, Symbol.seminorm K α [] a) * (1 + ‖ξ‖ ^ 2) ^ (m / 2) := by
  obtain ⟨t, C, hC0, hC⟩ := exists_norm_fourier_slice_sub_smul_le_sum_seminorm (V := V) (W := W)
    (m := m) K R
  set I := ∫ θ : CoordinateSpace n, (1 + ‖θ‖) ^ (-((n : ℝ) + 1))
  refine ⟨t, C * I, mul_nonneg hC0 (integral_nonneg fun θ ↦ by positivity),
    fun a haK s hs x ξ ↦ ?_⟩
  refine (norm_integral_fourierChar_smul_fourier_slice_sub_smul_le fun θ ↦
    hC a haK s hs θ ξ).trans_eq ?_
  ring

end Slice

/-! ### The adjoint symbol and the adjoint identity -/

section Adjoint

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

open ContinuousLinearMap (adjointRealCLM adjointRealCLM_apply)

/-- *The adjoint symbol.* For a symbol {lean}`a` of order {lean}`m` with compact spatial support,
the symbol
$`a^*(y, \xi) = \left(\int \exp(2\pi i \langle \theta, y\rangle) \hat{a}(\theta, \xi - 2\pi\theta) \, d\theta\right)^\dagger`
of order {lean}`m`, where $`\hat{a}(\theta, \xi)` is the Fourier transform of the position slice
$`x \mapsto a(x, \xi)` at $`\theta` ({forward}`TauCeti.Symbol.coefficient_adjoint`). It is the left
symbol {name}`TauCeti.Symbol.ofRight` of the right quantization of the pointwise adjoint
$`a(y, \xi)^\dagger`. Its quantization is the formal adjoint of the quantization of {lean}`a`
({forward}`TauCeti.Symbol.integral_inner_quantizeSchwartzValue_adjoint`). -/
def adjoint (a : Symbol n V W m) (ha : a.HasCompactSpatialSupport) : Symbol n W V m :=
  (a.map adjointRealCLM).ofRight (ha.map _)

theorem coefficient_adjoint (a : Symbol n V W m) (ha : a.HasCompactSpatialSupport)
    (y ξ : CoordinateSpace n) :
    (adjoint a ha).coefficient (y, ξ) = ContinuousLinearMap.adjoint
      (∫ θ, (𝐞 ⟪θ, y⟫ : ℂ) • 𝓕 (fun x ↦ a.coefficient (x, ξ - (2 * π) • θ)) θ) := by
  rw [adjoint, coefficient_ofRight, ← ContinuousLinearMap.integral_adjoint,
    ← integral_neg_eq_self]
  refine integral_congr_ae (.of_forall fun θ ↦ ?_)
  simp only [coefficient_map, adjointRealCLM_apply, Real.fourier_adjoint, map_smulₛₗ,
    ← Circle.coe_inv_eq_conj, ← AddChar.map_neg_eq_inv, inner_neg_left, neg_neg, smul_neg,
    ← sub_eq_add_neg]

variable {a : Symbol n V W m}

/-- The adjoint symbol satisfies its estimates uniformly in the position, although it need not
have compact spatial support. -/
@[simp]
theorem isUniform_adjoint (a : Symbol n V W m) (ha : a.HasCompactSpatialSupport) :
    (adjoint a ha).IsUniform :=
  isUniform_ofRight _

/-- As an operator on Schwartz space, the quantization of the adjoint symbol $`a^*` is the right
quantization {name}`TauCeti.Symbol.quantizeRightUniformCLM` of the pointwise adjoint
$`a(x, \xi)^\dagger`. -/
theorem quantizeUniformCLM_adjoint (a : Symbol n V W m) (ha : a.HasCompactSpatialSupport) :
    quantizeUniformCLM (adjoint a ha) (isUniform_adjoint a ha) =
      quantizeRightUniformCLM (a.map adjointRealCLM) (ha.isUniform.map _) :=
  (quantizeRightUniformCLM_eq_quantizeUniformCLM_ofRight (ha.map _)).symm

/-- A position derivative of the adjoint symbol is the adjoint symbol of the position
derivative: $`\partial_{y_j} a^* = (\partial_{x_j} a)^*`. -/
@[simp]
theorem spatialDeriv_adjoint (a : Symbol n V W m) (ha : a.HasCompactSpatialSupport)
    (j : Fin n) :
    spatialDeriv j (adjoint a ha) = adjoint (spatialDeriv j a) (ha.spatialDeriv j) := by
  rw [adjoint, adjoint, spatialDeriv_ofRight]
  congr 1
  exact spatialDeriv_map _ a j

/-- A frequency derivative of the adjoint symbol is the adjoint symbol of the frequency
derivative: $`\partial_{\xi_j} a^* = (\partial_{\xi_j} a)^*`. -/
@[simp]
theorem frequencyDeriv_adjoint (a : Symbol n V W m) (ha : a.HasCompactSpatialSupport)
    (j : Fin n) :
    frequencyDeriv j (adjoint a ha) = adjoint (frequencyDeriv j a) (ha.frequencyDeriv j) := by
  rw [adjoint, adjoint, frequencyDeriv_ofRight]
  congr 1
  exact frequencyDeriv_map _ a j

/-- The adjoint symbol is additive: $`(a + b)^* = a^* + b^*`. -/
@[simp]
theorem adjoint_add (a b : Symbol n V W m) (ha : a.HasCompactSpatialSupport)
    (hb : b.HasCompactSpatialSupport) :
    adjoint (a + b) (ha.add hb) = adjoint a ha + adjoint b hb := by
  ext1
  funext ⟨y, ξ⟩
  rw [coefficient_add, Pi.add_apply, coefficient_adjoint, coefficient_adjoint, coefficient_adjoint]
  simp_rw [ha.fourier_slice_add hb, smul_add]
  rw [integral_add (ha.integrable_fourierChar_smul_fourier_slice_sub_smul _ y ξ)
    (hb.integrable_fourierChar_smul_fourier_slice_sub_smul _ y ξ), map_add]

/-- The adjoint symbol is conjugate-linear: $`(c \bullet a)^* = \operatorname{conj}(c) \bullet a^*`.
-/
@[simp]
theorem adjoint_smul (c : ℂ) (a : Symbol n V W m) (ha : a.HasCompactSpatialSupport) :
    adjoint (c • a) (ha.smul c) = (starRingEnd ℂ) c • adjoint a ha := by
  ext1
  funext ⟨y, ξ⟩
  rw [coefficient_smul, Pi.smul_apply, coefficient_adjoint, coefficient_adjoint]
  simp_rw [ha.fourier_slice_smul, smul_comm _ c]
  rw [integral_smul, LinearIsometryEquiv.map_smulₛₗ]

/-- The adjoint symbol of a difference is the difference of the adjoint symbols. -/
@[simp]
theorem adjoint_sub (a b : Symbol n V W m) (ha : a.HasCompactSpatialSupport)
    (hb : b.HasCompactSpatialSupport) :
    adjoint (a - b) (ha.sub hb) = adjoint a ha - adjoint b hb := by
  rw [eq_sub_iff_add_eq, ← adjoint_add]
  congr 1
  exact sub_add_cancel a b

/-! ### The adjoint identity -/

/-- The integrand
$`\exp(-2\pi i \langle x, \zeta\rangle) \langle a(x, 2\pi\zeta) \hat{u}(\zeta), v(x)\rangle` of the
double integral to which both sides of the adjoint identity reduce. -/
private def pairingIntegrand (a : Symbol n V W m) (u : 𝓢(CoordinateSpace n, V))
    (v : 𝓢(CoordinateSpace n, W)) (x ζ : CoordinateSpace n) : ℂ :=
  (𝐞 (-⟪x, ζ⟫) : ℂ) * inner ℂ (a.coefficient (x, (2 * π) • ζ) (𝓕 u ζ)) (v x)

omit [CompleteSpace V] [CompleteSpace W] in
/-- The double integrand is integrable: it is bounded by
$`C \|v(x)\| \langle 2\pi\zeta\rangle^m \|\hat{u}(\zeta)\|`. -/
private lemma integrable_pairingIntegrand {a : Symbol n V W m} (ha : a.IsUniform)
    (u : 𝓢(CoordinateSpace n, V)) (v : 𝓢(CoordinateSpace n, W)) :
    Integrable (fun q : CoordinateSpace n × CoordinateSpace n ↦ pairingIntegrand a u v q.1 q.2)
      (volume.prod volume) := by
  obtain ⟨C, -, hC⟩ := ha.exists_bound_coefficient
  have hcont : Continuous fun q : CoordinateSpace n × CoordinateSpace n ↦
      pairingIntegrand a u v q.1 q.2 := by
    have h₁ : Continuous fun q : CoordinateSpace n × CoordinateSpace n ↦ (𝐞 (-⟪q.1, q.2⟫) : ℂ) :=
      (Real.continuous_fourierChar.comp (by fun_prop)).subtypeVal
    have h₂ : Continuous fun q : CoordinateSpace n × CoordinateSpace n ↦
        a.coefficient (q.1, (2 * π) • q.2) :=
      a.contDiff_coefficient.continuous.comp (by fun_prop)
    exact h₁.mul ((h₂.clm_apply ((𝓕 u).continuous.comp continuous_snd)).inner
      (v.continuous.comp continuous_fst))
  refine ((v.integrable.norm.mul_prod
    ((𝓕 u).integrable_one_add_norm_smul_sq_rpow_mul_norm (2 * π) m)).const_mul C).mono'
    hcont.aestronglyMeasurable (.of_forall fun q ↦ ?_)
  obtain ⟨x, ζ⟩ := q
  simp only [pairingIntegrand, norm_mul, Circle.norm_coe, one_mul]
  calc ‖inner ℂ (a.coefficient (x, (2 * π) • ζ) (𝓕 u ζ)) (v x)‖
      ≤ ‖a.coefficient (x, (2 * π) • ζ)‖ * ‖𝓕 u ζ‖ * ‖v x‖ :=
        (norm_inner_le_norm _ _).trans (by gcongr; exact ContinuousLinearMap.le_opNorm _ _)
    _ ≤ C * (1 + ‖(2 * π) • ζ‖ ^ 2) ^ (m / 2) * ‖𝓕 u ζ‖ * ‖v x‖ := by gcongr; exact hC _ _
    _ = C * (‖v x‖ * ((1 + ‖(2 * π) • ζ‖ ^ 2) ^ (m / 2) * ‖𝓕 u ζ‖)) := by ring

omit [CompleteSpace V] in
/-- The pairing $`\langle \operatorname{Op}(a) u (x), v(x)\rangle` as an integral over the
frequency. -/
private lemma inner_quantizeUniformCLM {a : Symbol n V W m} (ha : a.IsUniform)
    (u : 𝓢(CoordinateSpace n, V)) (v : 𝓢(CoordinateSpace n, W)) (x : CoordinateSpace n) :
    inner ℂ (quantizeUniformCLM a ha u x) (v x) = ∫ ζ, pairingIntegrand a u v x ζ := by
  obtain ⟨C, -, hC⟩ := ha.exists_bound_coefficient
  rw [quantizeUniformCLM_apply, quantizeSchwartzValue_def, ← integral_inner_left
    (integrable_quantizeSchwartzValue_integrand
      (a.continuous_coefficient_slice x).aestronglyMeasurable (hC x) (𝓕 u))]
  refine integral_congr_ae (.of_forall fun ζ ↦ ?_)
  simp only [pairingIntegrand]
  rw [Circle.smul_def, inner_smul_left, ← Circle.coe_inv_eq_conj,
    ← AddChar.map_neg_eq_inv, real_inner_comm]

/-- The pairing
$`\langle \hat{u}(\zeta), \mathcal{F}(\operatorname{Op}_R(a^\dagger) v)(\zeta)\rangle` as an
integral over the position. -/
private lemma inner_fourier_quantizeRightUniformCLM {a : Symbol n V W m} (ha : a.IsUniform)
    (u : 𝓢(CoordinateSpace n, V)) (v : 𝓢(CoordinateSpace n, W)) (ζ : CoordinateSpace n) :
    inner ℂ (𝓕 u ζ) (𝓕 (quantizeRightUniformCLM (a.map adjointRealCLM) (ha.map _) v) ζ) =
      ∫ x, pairingIntegrand a u v x ζ := by
  rw [fourier_quantizeRightUniformCLM, Real.fourier_eq,
    ← integral_inner ((Real.fourierIntegral_convergent_iff ζ).2
      ((ha.map _).integrable_coefficient_apply v _))]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp only [pairingIntegrand]
  rw [Circle.smul_def, inner_smul_right, coefficient_map, adjointRealCLM_apply,
    ContinuousLinearMap.adjoint_inner_right]

/-- *The formal adjoint of a uniform quantization.* For a symbol {lean}`a` of order {lean}`m` whose
estimates are uniform in the position, with values in operators between complex Hilbert spaces, the
right quantization of the pointwise adjoint $`a(y, \xi)^\dagger` is the formal adjoint of the
quantization of {lean}`a`:
$`\int \langle \operatorname{Op}(a) u, v\rangle = \int \langle u, \operatorname{Op}_R(a^\dagger) v\rangle`
for all Schwartz functions {lean}`u` and {lean}`v`.
-/
theorem integral_inner_quantizeUniformCLM (a : Symbol n V W m) (ha : a.IsUniform)
    (u : 𝓢(CoordinateSpace n, V)) (v : 𝓢(CoordinateSpace n, W)) :
    ∫ x, inner ℂ (quantizeUniformCLM a ha u x) (v x) =
      ∫ x, inner ℂ (u x) (quantizeRightUniformCLM (a.map adjointRealCLM) (ha.map _) v x) := by
  rw [← SchwartzMap.integral_inner_fourier_fourier u]
  simp_rw [inner_quantizeUniformCLM ha u v, inner_fourier_quantizeRightUniformCLM ha u v]
  exact integral_integral_swap (integrable_pairingIntegrand ha u v)

/-- *The formal adjoint of a uniform right quantization.* For a symbol {lean}`c` whose estimates are
uniform in the position, with values in operators between complex Hilbert spaces, the quantization
of the pointwise adjoint $`c(x, \xi)^\dagger` is the formal adjoint of the right quantization of
{lean}`c`:
$`\int \langle \operatorname{Op}_R(c) u, v\rangle = \int \langle u, \operatorname{Op}(c^\dagger) v\rangle`
for all Schwartz functions {lean}`u` and {lean}`v`. -/
theorem integral_inner_quantizeRightUniformCLM (c : Symbol n V W m) (hc : c.IsUniform)
    (u : 𝓢(CoordinateSpace n, V)) (v : 𝓢(CoordinateSpace n, W)) :
    ∫ x, inner ℂ (quantizeRightUniformCLM c hc u x) (v x) =
      ∫ x, inner ℂ (u x) (quantizeUniformCLM (c.map adjointRealCLM) (hc.map _) v x) := by
  have hcc : (c.map adjointRealCLM).map adjointRealCLM = c :=
    Symbol.ext (funext fun p ↦ by simp [adjointRealCLM_apply])
  have key := integral_inner_quantizeUniformCLM (c.map adjointRealCLM) (hc.map _) v u
  simp only [hcc] at key
  calc ∫ x, inner ℂ (quantizeRightUniformCLM c hc u x) (v x)
      = ∫ x, (starRingEnd ℂ) (inner ℂ (v x) (quantizeRightUniformCLM c hc u x)) := by
        simp_rw [inner_conj_symm]
    _ = (starRingEnd ℂ) (∫ x, inner ℂ (quantizeUniformCLM (c.map adjointRealCLM) (hc.map _) v x)
          (u x)) := by
        rw [integral_conj, key]
    _ = _ := by
        rw [← integral_conj]
        simp_rw [inner_conj_symm]

/-- *The adjoint of a quantization.* For a symbol {lean}`a` of order {lean}`m` with compact spatial
support, with values in operators between complex Hilbert spaces, the quantization of the adjoint
symbol $`a^*` is the formal adjoint of the quantization of {lean}`a`:
$`\int \langle \operatorname{Op}(a) u, v\rangle = \int \langle u, \operatorname{Op}(a^*) v\rangle`
for all Schwartz functions {lean}`u` and {lean}`v`. -/
theorem integral_inner_quantizeSchwartzValue_adjoint (a : Symbol n V W m)
    (ha : a.HasCompactSpatialSupport) (u : 𝓢(CoordinateSpace n, V))
    (v : 𝓢(CoordinateSpace n, W)) :
    ∫ x, inner ℂ (quantizeSchwartzValue a.coefficient u x) (v x) =
      ∫ x, inner ℂ (u x) (quantizeSchwartzValue (adjoint a ha).coefficient v x) := by
  have h := integral_inner_quantizeUniformCLM a ha.isUniform u v
  rw [← quantizeUniformCLM_adjoint a ha] at h
  simpa only [quantizeUniformCLM_apply] using h

/-- *Uniqueness of the adjoint symbol.* A symbol {lean}`b`, of any order, whose quantization is the
formal adjoint of the quantization of {lean}`a` on compactly supported Schwartz functions,
$`\int \langle \operatorname{Op}(a) u, v\rangle = \int \langle u, \operatorname{Op}(b) v\rangle`,
has the coefficient of the adjoint symbol $`a^*`. -/
theorem coefficient_eq_adjoint_of_forall_integral_inner_eq (ha : a.HasCompactSpatialSupport)
    {m' : ℝ} {b : Symbol n W V m'}
    (h : ∀ (u : 𝓢(CoordinateSpace n, V)) (v : 𝓢(CoordinateSpace n, W)), HasCompactSupport u →
      HasCompactSupport v →
        ∫ x, inner ℂ (quantizeSchwartzValue a.coefficient u x) (v x) =
          ∫ x, inner ℂ (u x) (quantizeSchwartzValue b.coefficient v x)) :
    b.coefficient = (adjoint a ha).coefficient := by
  refine coefficient_eq_of_forall_quantizeSchwartzValue_eq fun v hv ↦
    eq_of_forall_integral_inner_eq_of_continuous (𝕜 := ℂ) (μ := volume)
      (b.contDiff_quantizeSchwartzValue v).continuous
      ((adjoint a ha).contDiff_quantizeSchwartzValue v).continuous fun u ↦ ?_
  have hu := u.hasCompactSupport
  simpa only [HasCompactSupport.toSchwartzMap_toFun] using
    (h (hu.toSchwartzMap u.contDiff) v hu hv).symm.trans
      (integral_inner_quantizeSchwartzValue_adjoint a ha _ v)

end Adjoint

end Symbol

end TauCeti
