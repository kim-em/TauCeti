/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.TateZeta.Continuation
public import TauCeti.NumberTheory.LocalField.TateZeta.Eigendistribution
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.NumberTheory.LocalField.Unramified.Character
import TauCeti.RingTheory.Valuation.ValuativeRel.ResidueCard
import scripts.DocRoles

set_option doc.verso true

/-!
# The normalized zeta distributions $`z_0(s, \omega)` over a nonarchimedean local field

Let $`K` be a nonarchimedean local field with residue field of cardinality $`q`, $`\nu` a Haar
measure on $`K^x`, $`\omega : K^x \to \mathbb{C}^x` a quasi-character of exponent $`r` and
$`\omega_s = |\cdot|^s`. The zeta distribution $`z(s, \omega) : f \mapsto z(s, \omega; f)` on the
test functions $`S(K)` ({name}`TauCeti.TateZeta.localZetaFunctional`) is only defined on the
half-plane $`\operatorname{re} s + r > 0`. Following Kudla, this file constructs for *every*
$`s \in \mathbb{C}` a nonzero $`\omega \omega_s`-eigendistribution $`z_0(s, \omega)`, depending
holomorphically on $`s`, which is $`L(s, \omega)^{-1} z(s, \omega)` on the half-plane:

* the *regularized zeta distribution* $`R_s(f) = z(s, \omega; f - f(0) 1_{\mathcal{O}})`
  ({forward}`TauCeti.TateZeta.regularizedZetaFunctional`). As $`f - f(0) 1_{\mathcal{O}}` vanishes
  near $`0` and far out, the integral converges absolutely for every $`s` and is a Laurent
  polynomial in $`q^{-s}`. It agrees with $`z(s, \omega)` on test functions vanishing at $`0`, and
  $`z(s, \omega) = R_s + z(s, \omega; 1_{\mathcal{O}}) \delta_0` on the half-plane. For
  $`\omega = 1` and $`s = 0` it is Kudla's lift
  $`\lambda_0(f) = \int (f - f(0) 1_{\mathcal{O}}) \, d^{\times}x` (3.12) of the multiplicative Haar
  measure: it is invariant under $`\mathcal{O}[K]^x`, and translating by a uniformizer $`\varpi`
  changes it by $`-\nu(\mathcal{O}[K]^x) \delta_0` (3.13). In particular the Haar measure
  $`d^{\times}x` on $`K^x` is the restriction of no $`K^x`-invariant distribution on $`S(K)`
  ({forward}`TauCeti.TateZeta.exists_apply_extendByZeroUnits_ne_integral`), since the indicator of
  $`\mathcal{O}[K]^x` is the difference of $`1_{\mathcal{O}}` and its translate by $`\varpi`.
* the *normalized zeta distribution* $`z_0(s, \omega)`
  ({forward}`TauCeti.TateZeta.normalizedZetaFunctional`). For ramified $`\omega` (nontrivial on
  $`\mathcal{O}[K]^x`) it is $`R_s`, which is then already an eigendistribution and equals
  $`z(s, \omega)` on the half-plane, where $`z(s, \omega; 1_{\mathcal{O}}) = 0`: the local
  $`L`-factor is $`1` (3.16). For unramified $`\omega` it is Kudla's (3.5)
  $`z_0(s, \omega)(f) = z(s, \omega; f - f(\varpi^{-1} \cdot))`, the regularized distribution of the
  difference $`f - f(\varpi^{-1} \cdot)`, which vanishes near $`0`; equivalently
  $`z_0(s, \omega) = (1 - \omega(\varpi) q^{-s}) R_s + \nu(\mathcal{O}[K]^x) \delta_0`, which does
  not depend on $`\varpi`. On the half-plane $`z(s, \omega) = L(s, \omega) z_0(s, \omega)` with
  $`L(s, \omega) = (1 - \omega(\varpi) q^{-s})^{-1}` (3.6), and
  $`z_0(s, \omega)(1_{\mathcal{O}}) = \nu(\mathcal{O}[K]^x)` for every $`s` (3.8).

Consequently $`z_0(s, \omega)` is a nonzero element of $`S'(\omega \omega_s)` for every $`s`, and
every quasi-character $`\omega` has a nonzero eigendistribution $`z_0(0, \omega) \in S'(\omega)`. At
the poles of $`L(s, \omega)`, where $`\omega \omega_s = 1`, it is $`\nu(\mathcal{O}[K]^x) \delta_0`.

## Main definitions

* {forward}`TauCeti.TateZeta.indicatorInteger` K: the test function $`1_{\mathcal{O}}`.
* {forward}`TauCeti.TateZeta.regularizedZetaFunctional` ν ω s: the distribution
  $`f \mapsto z(s, \omega; f - f(0) 1_{\mathcal{O}})`.
* {forward}`TauCeti.TateZeta.normalizedZetaFunctional` ν ω s: Kudla's normalized zeta distribution
  $`z_0(s, \omega)`.

## Main results

* {forward}`TauCeti.TateZeta.localZetaFunctional_eq_regularizedZetaFunctional_add`:
  $`z(s, \omega) = R_s + z(s, \omega; 1_{\mathcal{O}}) \delta_0` on $`\operatorname{re} s + r > 0`.
* {forward}`TauCeti.TateZeta.regularizedZetaFunctional_compactlySupportedRep`: the translation law
  $`R_s(f(a^{-1} \cdot)) = \omega(a) |a|^s R_s(f) + f(0) R_s(1_{\mathcal{O}}(a^{-1} \cdot))` of the
  regularized distribution.
* {forward}`TauCeti.TateZeta.regularizedZetaFunctional_compactlySupportedRep_of_mem_unitFiltration_zero`,
  {forward}`TauCeti.TateZeta.regularizedZetaFunctional_compactlySupportedRep_of_isUniformizer`: its
  special cases (3.13) under units and uniformizers.
* {forward}`TauCeti.TateZeta.exists_apply_extendByZeroUnits_ne_integral`: no invariant distribution
  restricts to the Haar measure on $`K^x`.
* {forward}`TauCeti.TateZeta.normalizedZetaFunctional_of_unramified`,
  {forward}`TauCeti.TateZeta.normalizedZetaFunctional_apply_of_unramified`,
  {forward}`TauCeti.TateZeta.normalizedZetaFunctional_of_ramified`: the two descriptions of
  $`z_0(s, \omega)`.
* {forward}`TauCeti.TateZeta.normalizedZetaFunctional_mem_eigendistributions`:
  $`z_0(s, \omega) \in S'(\omega \omega_s)`.
* {forward}`TauCeti.TateZeta.differentiable_normalizedZetaFunctional_apply`:
  $`s \mapsto z_0(s, \omega)(f)` is entire.
* {forward}`TauCeti.TateZeta.smul_localZetaFunctional_eq_normalizedZetaFunctional_of_unramified`,
  {forward}`TauCeti.TateZeta.localZetaFunctional_eq_normalizedZetaFunctional_of_ramified`:
  $`z(s, \omega) = L(s, \omega) z_0(s, \omega)` on the half-plane of convergence.
* {forward}`TauCeti.TateZeta.normalizedZetaFunctional_indicatorInteger_of_unramified`:
  $`z_0(s, \omega)(1_{\mathcal{O}}) = \nu(\mathcal{O}[K]^x)`.
* {forward}`TauCeti.TateZeta.normalizedZetaFunctional_ne_zero`,
  {forward}`TauCeti.TateZeta.eigendistributions_ne_bot`: $`z_0(s, \omega) \ne 0`, so
  $`S'(\omega) \ne 0` for every quasi-character $`\omega`.
* {forward}`TauCeti.TateZeta.normalizedZetaFunctional_eq_smul_evalₗ_zero`:
  $`z_0(s, \omega) = \nu(\mathcal{O}[K]^x) \delta_0` when $`\omega \omega_s = 1`.

## References

* S. S. Kudla, _Tate's thesis_, in J. Bernstein and S. Gelbart, eds., *An Introduction to the
  Langlands Program*, §3, pp. 115–119, (3.5)–(3.17).
-/

public section
noncomputable section

open MeasureTheory Complex ValuativeRel Set Filter Topology LocallyConstant

namespace TauCeti.TateZeta

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K]

/-- The local zeta integral `z(s, ω; f)` for `ν` and the normalized absolute value. -/
local notation "𝔷[" ν "]" => localZetaIntegral ν (fun x ↦ (normalizedAbsoluteValue _ x : ℝ))

/-! ### The test function $`1_{\mathcal{O}}` -/

variable (K) in
/-- The indicator $`1_{\mathcal{O}}` of the ring of integers, as a test function in $`S(K)`. -/
def indicatorInteger : compactlySupported ℂ K ℂ :=
  ⟨⟨(𝒪[K] : Set K).indicator 1, isLocallyConstant_indicator_integer K⟩,
    mem_compactlySupported.2 (hasCompactSupport_indicator_integer K)⟩

omit [MeasurableSpace K] [BorelSpace K] in
@[simp]
theorem coe_indicatorInteger :
    ⇑(indicatorInteger K : LocallyConstant K ℂ) = (𝒪[K] : Set K).indicator 1 :=
  (rfl)

omit [MeasurableSpace K] [BorelSpace K] in
/-- Translating $`1_{\mathcal{O}}` by a unit of $`\mathcal{O}[K]` leaves it unchanged. -/
theorem compactlySupportedRep_indicatorInteger_of_mem_unitFiltration_zero {u : Kˣ}
    (hu : u ∈ unitFiltration K 0) :
    compactlySupportedRep ℂ Kˣ K ℂ u (indicatorInteger K) = indicatorInteger K := by
  refine compactlySupported.ext fun x ↦ ?_
  rw [coe_compactlySupportedRep_units, coe_indicatorInteger]
  exact indicator_integer_mul_of_mem_unitFiltration_zero (inv_mem hu) x

omit [MeasurableSpace K] [BorelSpace K] in
/-- $`f - f(a^{-1} \cdot)` vanishes at $`0`. -/
private theorem sub_compactlySupportedRep_apply_zero (a : Kˣ) (f : compactlySupported ℂ K ℂ) :
    ((f - compactlySupportedRep ℂ Kˣ K ℂ a f : compactlySupported ℂ K ℂ) :
      LocallyConstant K ℂ) 0 = 0 := by
  simp only [Submodule.coe_sub, FunLike.coe_sub, Pi.sub_apply,
    compactlySupportedRep_apply_coe, smul_zero, sub_self]

/-! ### The regularized zeta distribution -/

variable (ν : Measure Kˣ) [ν.IsHaarMeasure] (ω : Kˣ →ₜ* ℂˣ) (s : ℂ)

omit [MeasurableSpace K] [BorelSpace K] in
/-- $`f - f(0) 1_{\mathcal{O}}` is continuous and vanishes on all but finitely many valuation
shells. -/
private theorem continuous_sub_indicator_and_exists_forall_valuationShell
    (f : compactlySupported ℂ K ℂ) :
    Continuous (fun x ↦ (f : LocallyConstant K ℂ) x -
        (f : LocallyConstant K ℂ) 0 * (𝒪[K] : Set K).indicator 1 x) ∧
      ∃ a b : ℤ, ∀ n, n < a ∨ b ≤ n → ∀ x ∈ valuationShell K n,
        (f : LocallyConstant K ℂ) x - (f : LocallyConstant K ℂ) 0 *
          (𝒪[K] : Set K).indicator 1 x = 0 :=
  ⟨(f : LocallyConstant K ℂ).continuous.sub
      (continuous_const.mul (continuous_indicator_integer K)),
    exists_forall_valuationShell_sub_indicator_eq_zero
      (f : LocallyConstant K ℂ).isLocallyConstant (mem_compactlySupported.1 f.property)⟩

/-- The integrand of $`z(s, \omega; f - f(0) 1_{\mathcal{O}})` is integrable for every {lean}`s`. -/
private theorem integrable_sub_indicator (f : compactlySupported ℂ K ℂ) :
    Integrable (fun x : Kˣ ↦ ((f : LocallyConstant K ℂ) x - (f : LocallyConstant K ℂ) 0 *
      (𝒪[K] : Set K).indicator 1 (x : K)) * (ω x : ℂ) *
        ((normalizedAbsoluteValue K x : ℝ) : ℂ) ^ s) ν := by
  obtain ⟨hc, a, b, hab⟩ := continuous_sub_indicator_and_exists_forall_valuationShell f
  exact integrable_of_forall_valuationShell ν ω hc hab s

/-- *The regularized zeta distribution* $`R_s : f \mapsto z(s, \omega; f - f(0) 1_{\mathcal{O}})` on
$`S(K)`. Since $`f - f(0) 1_{\mathcal{O}}` vanishes near $`0`, the integral converges absolutely for
every $`s \in \mathbb{C}`. For $`\omega = 1` and $`s = 0` it is Kudla's lift $`\lambda_0` of the
Haar measure on $`K^x`. -/
def regularizedZetaFunctional : Module.Dual ℂ (compactlySupported ℂ K ℂ) where
  toFun f := 𝔷[ν] ω (fun x ↦ (f : LocallyConstant K ℂ) x -
    (f : LocallyConstant K ℂ) 0 * (𝒪[K] : Set K).indicator 1 x) s
  map_add' f g := by
    rw [← localZetaIntegral_add ν _ ω (integrable_sub_indicator ν ω s f)
      (integrable_sub_indicator ν ω s g)]
    congr 1
    ext x
    simp only [Submodule.coe_add, FunLike.coe_add, Pi.add_apply]
    ring
  map_smul' c f := by
    rw [RingHom.id_apply, smul_eq_mul, ← localZetaIntegral_const_mul]
    congr 1
    ext x
    simp only [Submodule.coe_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    ring

theorem regularizedZetaFunctional_apply (f : compactlySupported ℂ K ℂ) :
    regularizedZetaFunctional ν ω s f = 𝔷[ν] ω (fun x ↦ (f : LocallyConstant K ℂ) x -
      (f : LocallyConstant K ℂ) 0 * (𝒪[K] : Set K).indicator 1 x) s :=
  (rfl)

/-- On a test function vanishing at $`0`, the regularized distribution is the zeta integral. -/
theorem regularizedZetaFunctional_apply_of_apply_zero {f : compactlySupported ℂ K ℂ}
    (hf : (f : LocallyConstant K ℂ) 0 = 0) :
    regularizedZetaFunctional ν ω s f = 𝔷[ν] ω (f : LocallyConstant K ℂ) s := by
  rw [regularizedZetaFunctional_apply]
  simp [hf]

/-- On the extension by zero of a test function on $`K^x`, the regularized distribution is the zeta
integral: $`R_s` restricts to $`\omega(x) |x|^s \, d^{\times}x` on $`C_c^{\infty}(K^x)`. -/
theorem regularizedZetaFunctional_apply_extendByZeroUnits (f : compactlySupported ℂ Kˣ ℂ) :
    regularizedZetaFunctional ν ω s (extendByZeroUnits ℂ K ℂ f) =
      ∫ x, (f : LocallyConstant Kˣ ℂ) x * (ω x : ℂ) *
        ((normalizedAbsoluteValue K x : ℝ) : ℂ) ^ s ∂ν := by
  rw [regularizedZetaFunctional_apply_of_apply_zero _ _ _
    (extendByZeroUnits_apply_of_not_isUnit f not_isUnit_zero), localZetaIntegral_def]
  simp only [extendByZeroUnits_apply_val]

/-- $`R_s` vanishes on $`1_{\mathcal{O}}`. -/
@[simp]
theorem regularizedZetaFunctional_indicatorInteger :
    regularizedZetaFunctional ν ω s (indicatorInteger K) = 0 := by
  rw [regularizedZetaFunctional_apply, coe_indicatorInteger]
  simp only [Set.indicator_of_mem (zero_mem 𝒪[K]), Pi.one_apply, one_mul, sub_self]
  simp [localZetaIntegral_def]

/-- $`s \mapsto R_s(f)` is entire: it is a Laurent polynomial in $`q^{-s}`. -/
theorem differentiable_regularizedZetaFunctional_apply (f : compactlySupported ℂ K ℂ) :
    Differentiable ℂ fun s ↦ regularizedZetaFunctional ν ω s f := by
  obtain ⟨hc, a, b, hab⟩ := continuous_sub_indicator_and_exists_forall_valuationShell f
  exact differentiable_localZetaIntegral_of_forall_valuationShell ν ω hc hab

/-- *The zeta distribution in terms of the regularized one.* On the half-plane
{forward_lean}`re s + r > 0` of absolute convergence,
$`z(s, \omega) = R_s + z(s, \omega; 1_{\mathcal{O}}) \delta_0`. -/
theorem localZetaFunctional_eq_regularizedZetaFunctional_add {s : ℂ}
    (hs : 0 < s.re + characterExponent K ω) :
    localZetaFunctional ν ω hs = regularizedZetaFunctional ν ω s +
      𝔷[ν] ω ((𝒪[K] : Set K).indicator 1) s • compactlySupported.evalₗ ℂ ℂ (0 : K) := by
  ext f
  have hfg : ⇑(f : LocallyConstant K ℂ) = (fun x ↦ (f : LocallyConstant K ℂ) x -
      (f : LocallyConstant K ℂ) 0 * (𝒪[K] : Set K).indicator 1 x) +
        fun x ↦ (f : LocallyConstant K ℂ) 0 * (𝒪[K] : Set K).indicator 1 x := by
    ext x
    simp
  rw [localZetaFunctional_apply, hfg, localZetaIntegral_add ν _ ω
    (integrable_sub_indicator ν ω s f) (localZetaIntegral_convergent ν ω
      (continuous_const.mul (continuous_indicator_integer K))
      (hasCompactSupport_indicator_integer K).mul_left hs), localZetaIntegral_const_mul,
    LinearMap.add_apply, LinearMap.smul_apply, regularizedZetaFunctional_apply,
    compactlySupported.evalₗ_apply, smul_eq_mul, mul_comm]

/-- On test functions vanishing at $`0`, the regularized distribution is an
$`\omega \omega_s`-eigenvector: $`R_s(f(a^{-1} \cdot)) = \omega(a) |a|^s R_s(f)`. -/
theorem regularizedZetaFunctional_compactlySupportedRep_of_apply_zero (a : Kˣ)
    {f : compactlySupported ℂ K ℂ} (hf : (f : LocallyConstant K ℂ) 0 = 0) :
    regularizedZetaFunctional ν ω s (compactlySupportedRep ℂ Kˣ K ℂ a f) =
      ((ω * normalizedAbsCpowCharacter K s) a : ℂ) * regularizedZetaFunctional ν ω s f := by
  have hf' : (compactlySupportedRep ℂ Kˣ K ℂ a f : LocallyConstant K ℂ) 0 = 0 := by
    rw [compactlySupportedRep_apply_coe, smul_zero]
    exact hf
  rw [regularizedZetaFunctional_apply_of_apply_zero _ _ _ hf',
    regularizedZetaFunctional_apply_of_apply_zero _ _ _ hf, coe_compactlySupportedRep_units,
    localZetaIntegral_comp_inv_mul]

/-- *The translation law of $`R_s`.* Translating a test function {lean}`f` by $`a \in K^x`
multiplies $`R_s(f)` by $`\omega(a) |a|^s`, up to the defect
$`f(0) R_s(1_{\mathcal{O}}(a^{-1} \cdot))`. -/
theorem regularizedZetaFunctional_compactlySupportedRep (a : Kˣ) (f : compactlySupported ℂ K ℂ) :
    regularizedZetaFunctional ν ω s (compactlySupportedRep ℂ Kˣ K ℂ a f) =
      ((ω * normalizedAbsCpowCharacter K s) a : ℂ) * regularizedZetaFunctional ν ω s f +
        (f : LocallyConstant K ℂ) 0 * regularizedZetaFunctional ν ω s
          (compactlySupportedRep ℂ Kˣ K ℂ a (indicatorInteger K)) := by
  set k := f - (f : LocallyConstant K ℂ) 0 • indicatorInteger K
  have hk : (k : LocallyConstant K ℂ) 0 = 0 := by
    simp only [k, Submodule.coe_sub, Submodule.coe_smul, FunLike.coe_sub,
      FunLike.coe_smul, Pi.sub_apply, Pi.smul_apply, coe_indicatorInteger,
      Set.indicator_of_mem (zero_mem 𝒪[K]), Pi.one_apply, smul_eq_mul, mul_one, sub_self]
  have hf : f = k + (f : LocallyConstant K ℂ) 0 • indicatorInteger K := by
    rw [sub_add_cancel]
  have hRf : regularizedZetaFunctional ν ω s f = regularizedZetaFunctional ν ω s k := by
    conv_lhs => rw [hf]
    rw [map_add, map_smul, regularizedZetaFunctional_indicatorInteger, smul_zero, add_zero]
  conv_lhs => rw [hf]
  rw [map_add, map_smul, map_add, map_smul,
    regularizedZetaFunctional_compactlySupportedRep_of_apply_zero _ _ _ a hk, smul_eq_mul, hRf]

/-- *$`R_s` under units.* Translating by $`u \in \mathcal{O}[K]^x` multiplies $`R_s` by
$`\omega(u)`: for $`\omega = 1` the lift $`\lambda_0` is $`\mathcal{O}[K]^x`-invariant. -/
theorem regularizedZetaFunctional_compactlySupportedRep_of_mem_unitFiltration_zero {u : Kˣ}
    (hu : u ∈ unitFiltration K 0) (f : compactlySupported ℂ K ℂ) :
    regularizedZetaFunctional ν ω s (compactlySupportedRep ℂ Kˣ K ℂ u f) =
      ω u * regularizedZetaFunctional ν ω s f := by
  rw [regularizedZetaFunctional_compactlySupportedRep,
    compactlySupportedRep_indicatorInteger_of_mem_unitFiltration_zero hu,
    regularizedZetaFunctional_indicatorInteger, mul_zero, add_zero]
  simp [coe_normalizedAbsCpowCharacter_apply, normalizedAbsoluteValue_of_mem_unitFiltration_zero hu]

/-- $`R_s(1_{\mathcal{O}}(\varpi^{-1} \cdot)) = -\int_{\mathcal{O}[K]^x} \omega \, d\nu` for a
uniformizer {lean}`ϖ`. -/
private theorem regularizedZetaFunctional_compactlySupportedRep_indicatorInteger_of_isUniformizer
    {ϖ : Kˣ} (hϖ : IsUniformizer K ϖ) :
    regularizedZetaFunctional ν ω s (compactlySupportedRep ℂ Kˣ K ℂ ϖ (indicatorInteger K)) =
      -∫ x in (unitFiltration K 0 : Set Kˣ), (ω x : ℂ) ∂ν := by
  rw [regularizedZetaFunctional_apply, localZetaIntegral_def, ← integral_neg,
    ← integral_indicator (isOpen_unitFiltration 0).measurableSet]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [coe_compactlySupportedRep_units, mul_zero, coe_indicatorInteger,
    Set.indicator_of_mem (zero_mem 𝒪[K]), Pi.one_apply, one_mul]
  rw [← neg_sub, indicator_integer_sub_indicator_integer_inv_mul hϖ]
  by_cases hx : x ∈ unitFiltration K 0
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, Pi.one_apply,
      normalizedAbsoluteValue_of_mem_unitFiltration_zero hx]
    simp
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]
    simp

/-- *Kudla's (3.13).* For unramified {lean}`ω` and a uniformizer {lean}`ϖ`, translating by {lean}`ϖ`
gives $`R_s(f(\varpi^{-1} \cdot)) = \omega(\varpi) q^{-s} R_s(f) - \nu(\mathcal{O}[K]^x) f(0)`. For
$`\omega = 1` and $`s = 0` this is
$`r'(\varpi) \lambda_0 = \lambda_0 - \nu(\mathcal{O}[K]^x) \delta_0`: the lift $`\lambda_0` of the
Haar measure is not invariant. -/
theorem regularizedZetaFunctional_compactlySupportedRep_of_isUniformizer
    {ω : Kˣ →ₜ* ℂˣ} (hω : unitFiltration K 0 ≤ ω.ker) {ϖ : Kˣ} (hϖ : IsUniformizer K ϖ)
    (f : compactlySupported ℂ K ℂ) :
    regularizedZetaFunctional ν ω s (compactlySupportedRep ℂ Kˣ K ℂ ϖ f) =
      ω ϖ * (Nat.card 𝓀[K] : ℂ) ^ (-s) * regularizedZetaFunctional ν ω s f -
        ν.real (unitFiltration K 0 : Set Kˣ) * (f : LocallyConstant K ℂ) 0 := by
  have h1 (x : Kˣ) (hx : x ∈ (unitFiltration K 0 : Set Kˣ)) : (ω x : ℂ) = 1 := by
    have hωx : ω x = 1 := MonoidHom.mem_ker.1 (hω hx)
    rw [hωx, Units.val_one]
  rw [regularizedZetaFunctional_compactlySupportedRep,
    regularizedZetaFunctional_compactlySupportedRep_indicatorInteger_of_isUniformizer _ _ _ hϖ,
    setIntegral_congr_fun (isOpen_unitFiltration 0).measurableSet h1, setIntegral_const,
    mul_apply, Units.val_mul,
    coe_normalizedAbsCpowCharacter_apply_of_isUniformizer s hϖ, Complex.real_smul, mul_one]
  ring

/-- For ramified {lean}`ω`, $`R_s` vanishes on every translate of $`1_{\mathcal{O}}`. -/
private theorem regularizedZetaFunctional_compactlySupportedRep_indicatorInteger_of_ramified
    {ω : Kˣ →ₜ* ℂˣ} (hω : ¬ unitFiltration K 0 ≤ ω.ker) (a : Kˣ) :
    regularizedZetaFunctional ν ω s
      (compactlySupportedRep ℂ Kˣ K ℂ a (indicatorInteger K)) = 0 := by
  rw [regularizedZetaFunctional_apply]
  refine localZetaIntegral_eq_zero_of_ramified ν hω (fun v hv x ↦ ?_) s
  -- The integrand `1_𝒪(a⁻¹ x) - 1_𝒪(x)` is invariant under `𝒪[K]ˣ`.
  simp only [coe_compactlySupportedRep_units, coe_indicatorInteger, mul_left_comm _ (v : K),
    indicator_integer_mul_of_mem_unitFiltration_zero hv]

/-- *The ramified translation law.* For ramified {lean}`ω`, $`R_s` is an
$`\omega \omega_s`-eigendistribution. -/
theorem regularizedZetaFunctional_mem_eigendistributions_of_ramified
    {ω : Kˣ →ₜ* ℂˣ} (hω : ¬ unitFiltration K 0 ≤ ω.ker) :
    regularizedZetaFunctional ν ω s ∈
      eigendistributions ((ω * normalizedAbsCpowCharacter K s : Kˣ →ₜ* ℂˣ) : Kˣ →* ℂˣ) := by
  refine mem_eigendistributions_iff.2 fun a f ↦ ?_
  rw [regularizedZetaFunctional_compactlySupportedRep,
    regularizedZetaFunctional_compactlySupportedRep_indicatorInteger_of_ramified ν s hω, mul_zero,
    add_zero, MonoidHom.coe_ofClass]

/-! ### The Haar measure on $`K^x` does not extend to an invariant distribution -/

/-- *$`d^{\times}x` has no invariant extension.* No $`K^x`-invariant distribution {lean}`T` on
$`S(K)` restricts to the Haar measure {lean}`ν` on $`C_c^{\infty}(K^x)`: {lean}`T` vanishes on the
extension by zero of the indicator of $`\mathcal{O}[K]^x`, which is
$`1_{\mathcal{O}} - 1_{\mathcal{O}}(\varpi^{-1} \cdot)`, while $`\nu(\mathcal{O}[K]^x) > 0`. -/
theorem exists_apply_extendByZeroUnits_ne_integral {T : Module.Dual ℂ (compactlySupported ℂ K ℂ)}
    (hT : T ∈ eigendistributions (1 : Kˣ →* ℂˣ)) :
    ∃ f : compactlySupported ℂ Kˣ ℂ,
      T (extendByZeroUnits ℂ K ℂ f) ≠ ∫ x, (f : LocallyConstant Kˣ ℂ) x ∂ν := by
  obtain ⟨ϖ, hϖ⟩ := exists_isUniformizer K
  set U : TopologicalSpace.CompactOpens Kˣ :=
    ⟨⟨unitFiltration K 0, isCompact_unitFiltration 0⟩, isOpen_unitFiltration 0⟩
  have hU1 : ⇑(compactOpenIndicator U (1 : ℂ)) = (unitFiltration K 0 : Set Kˣ).indicator 1 := by
    simp only [U, coe_compactOpenIndicator, TopologicalSpace.CompactOpens.coe_mk,
      TopologicalSpace.Compacts.coe_mk, Pi.one_def]
  refine ⟨⟨compactOpenIndicator U (1 : ℂ), compactOpenIndicator_mem_compactlySupported U 1⟩, ?_⟩
  have hext : extendByZeroUnits ℂ K ℂ
      ⟨compactOpenIndicator U (1 : ℂ), compactOpenIndicator_mem_compactlySupported U 1⟩ =
      indicatorInteger K - compactlySupportedRep ℂ Kˣ K ℂ ϖ (indicatorInteger K) := by
    refine compactlySupported.ext fun x ↦ ?_
    rcases eq_or_ne x 0 with rfl | hx
    · rw [extendByZeroUnits_apply_of_not_isUnit _ not_isUnit_zero]
      exact (sub_compactlySupportedRep_apply_zero ϖ (indicatorInteger K)).symm
    · lift x to Kˣ using isUnit_iff_ne_zero.2 hx
      rw [extendByZeroUnits_apply_val]
      simp only [Submodule.coe_sub, FunLike.coe_sub, Pi.sub_apply,
        coe_compactlySupportedRep_units, coe_indicatorInteger]
      rw [indicator_integer_sub_indicator_integer_inv_mul hϖ]
      exact congrFun hU1 x
  rw [hext, map_sub, (mem_eigendistributions_iff.1 hT) ϖ, MonoidHom.one_apply, Units.val_one,
    one_mul, sub_self]
  have hU : ∫ x, (compactOpenIndicator U (1 : ℂ)) x ∂ν =
      ν.real (unitFiltration K 0 : Set Kˣ) := by
    rw [hU1, integral_indicator (isOpen_unitFiltration 0).measurableSet]
    simp [Complex.real_smul]
  rw [hU]
  exact fun h ↦ (measureReal_unitFiltration_pos ν 0).ne' (ofReal_eq_zero.1 h.symm)

/-! ### The normalized zeta distribution -/

/-- *Kudla's normalized zeta distribution* $`z_0(s, \omega)`, for every $`s \in \mathbb{C}`. For
ramified {lean}`ω` it is the regularized distribution
$`R_s : f \mapsto z(s, \omega; f - f(0) 1_{\mathcal{O}})`; for unramified {lean}`ω` it is Kudla's
(3.5) $`f \mapsto z(s, \omega; f - f(\varpi^{-1} \cdot))`, computed with a chosen uniformizer
$`\varpi`, on which it does not depend
({forward}`TauCeti.TateZeta.normalizedZetaFunctional_apply_of_unramified`). On the half-plane of
convergence it is $`L(s, \omega)^{-1} z(s, \omega)`. -/
def normalizedZetaFunctional : Module.Dual ℂ (compactlySupported ℂ K ℂ) :=
  open Classical in
  if unitFiltration K 0 ≤ ω.ker then
    regularizedZetaFunctional ν ω s ∘ₗ
      (LinearMap.id - compactlySupportedRep ℂ Kˣ K ℂ (exists_isUniformizer K).choose)
  else regularizedZetaFunctional ν ω s

variable {ω}

/-- *Ramified $`z_0`.* For ramified {lean}`ω`, $`z_0(s, \omega) = R_s`. -/
theorem normalizedZetaFunctional_of_ramified (hω : ¬ unitFiltration K 0 ≤ ω.ker) :
    normalizedZetaFunctional ν ω s = regularizedZetaFunctional ν ω s := by
  simp only [normalizedZetaFunctional, hω, ↓reduceIte]

/-- The unramified branch of $`z_0(s, \omega)`, unfolded at the chosen uniformizer $`\varpi_0`:
$`z_0(s, \omega) f = R_s (f - f(\varpi_0^{-1} \cdot))`. -/
private theorem normalizedZetaFunctional_apply_of_unramified_choose
    (hω : unitFiltration K 0 ≤ ω.ker) (f : compactlySupported ℂ K ℂ) :
    normalizedZetaFunctional ν ω s f = regularizedZetaFunctional ν ω s
      (f - compactlySupportedRep ℂ Kˣ K ℂ (exists_isUniformizer K).choose f) := by
  simp only [normalizedZetaFunctional, hω, ↓reduceIte, LinearMap.comp_apply, LinearMap.sub_apply,
    LinearMap.id_apply]

/-- *Unramified $`z_0`.* For unramified {lean}`ω` and any uniformizer {lean}`ϖ`,
$`z_0(s, \omega) = (1 - \omega(\varpi) q^{-s}) R_s + \nu(\mathcal{O}[K]^x) \delta_0`. -/
theorem normalizedZetaFunctional_of_unramified (hω : unitFiltration K 0 ≤ ω.ker) {ϖ : Kˣ}
    (hϖ : IsUniformizer K ϖ) :
    normalizedZetaFunctional ν ω s =
      (1 - ω ϖ * (Nat.card 𝓀[K] : ℂ) ^ (-s)) • regularizedZetaFunctional ν ω s +
        (ν.real (unitFiltration K 0 : Set Kˣ) : ℂ) • compactlySupported.evalₗ ℂ ℂ (0 : K) := by
  set ϖ₀ := (exists_isUniformizer K).choose
  have hϖ₀ : IsUniformizer K ϖ₀ := (exists_isUniformizer K).choose_spec
  -- An unramified character takes the same value at all uniformizers.
  have hωϖ : ω ϖ₀ = ω ϖ := by
    exact (apply_eq_unramifiedCharacter_of_isUniformizer (δ := ω.toMonoidHom)
      (fun u hu ↦ MonoidHom.mem_ker.1 (hω ((mem_unitFiltration_zero u).2 hu))) hϖ ϖ₀).trans
      (unramifiedCharacter_apply_of_isUniformizer _ hϖ₀)
  ext f
  rw [normalizedZetaFunctional_apply_of_unramified_choose ν s hω, map_sub,
    regularizedZetaFunctional_compactlySupportedRep_of_isUniformizer ν s hω hϖ₀, hωϖ]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, compactlySupported.evalₗ_apply,
    smul_eq_mul]
  ring

/-- *Kudla's (3.5).* For unramified {lean}`ω` and any uniformizer {lean}`ϖ`,
$`z_0(s, \omega)(f) = z(s, \omega; f - f(\varpi^{-1} \cdot))`: the integrand vanishes near $`0`. -/
theorem normalizedZetaFunctional_apply_of_unramified (hω : unitFiltration K 0 ≤ ω.ker)
    {ϖ : Kˣ} (hϖ : IsUniformizer K ϖ) (f : compactlySupported ℂ K ℂ) :
    normalizedZetaFunctional ν ω s f = 𝔷[ν] ω (fun x ↦ (f : LocallyConstant K ℂ) x -
      (f : LocallyConstant K ℂ) ((ϖ⁻¹ : Kˣ) * x)) s := by
  have hfun : ⇑((f - compactlySupportedRep ℂ Kˣ K ℂ ϖ f : compactlySupported ℂ K ℂ) :
      LocallyConstant K ℂ) = fun x ↦ (f : LocallyConstant K ℂ) x -
        (f : LocallyConstant K ℂ) ((ϖ⁻¹ : Kˣ) * x) := by
    ext x
    rw [Submodule.coe_sub, FunLike.coe_sub, Pi.sub_apply, coe_compactlySupportedRep_units]
  rw [← hfun, ← regularizedZetaFunctional_apply_of_apply_zero ν ω s
    (sub_compactlySupportedRep_apply_zero ϖ f), map_sub,
    regularizedZetaFunctional_compactlySupportedRep_of_isUniformizer ν s hω hϖ,
    normalizedZetaFunctional_of_unramified ν s hω hϖ]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, compactlySupported.evalₗ_apply,
    smul_eq_mul]
  ring

/-- *$`z_0(s, \omega)` is an $`\omega \omega_s`-eigendistribution* for every $`s \in \mathbb{C}`. -/
theorem normalizedZetaFunctional_mem_eigendistributions (ω : Kˣ →ₜ* ℂˣ) :
    normalizedZetaFunctional ν ω s ∈
      eigendistributions ((ω * normalizedAbsCpowCharacter K s : Kˣ →ₜ* ℂˣ) : Kˣ →* ℂˣ) := by
  by_cases hω : unitFiltration K 0 ≤ ω.ker
  · refine mem_eigendistributions_iff.2 fun a f ↦ ?_
    set ϖ₀ := (exists_isUniformizer K).choose
    -- `f ↦ f - f(ϖ₀⁻¹ ·)` commutes with translation and lands in the test functions vanishing
    -- at `0`, on which `R_s` is an eigenvector.
    have hcomm : compactlySupportedRep ℂ Kˣ K ℂ ϖ₀ (compactlySupportedRep ℂ Kˣ K ℂ a f) =
        compactlySupportedRep ℂ Kˣ K ℂ a (compactlySupportedRep ℂ Kˣ K ℂ ϖ₀ f) :=
      compactlySupported.ext fun x ↦ by
        simp only [compactlySupportedRep_apply_coe, smul_smul, mul_comm a⁻¹]
    rw [normalizedZetaFunctional_apply_of_unramified_choose ν s hω,
      normalizedZetaFunctional_apply_of_unramified_choose ν s hω, hcomm, ← map_sub,
      regularizedZetaFunctional_compactlySupportedRep_of_apply_zero ν ω s a
        (sub_compactlySupportedRep_apply_zero ϖ₀ f), MonoidHom.coe_ofClass]
  · rw [normalizedZetaFunctional_of_ramified ν s hω]
    exact regularizedZetaFunctional_mem_eigendistributions_of_ramified ν s hω

/-- *$`z_0` is holomorphic*: $`s \mapsto z_0(s, \omega)(f)` is entire, for every test function
{lean}`f`. -/
theorem differentiable_normalizedZetaFunctional_apply (ω : Kˣ →ₜ* ℂˣ)
    (f : compactlySupported ℂ K ℂ) :
    Differentiable ℂ fun s ↦ normalizedZetaFunctional ν ω s f := by
  by_cases hω : unitFiltration K 0 ≤ ω.ker
  · obtain ⟨ϖ, hϖ⟩ := exists_isUniformizer K
    simp_rw [normalizedZetaFunctional_of_unramified ν _ hω hϖ]
    have hq : (Nat.card 𝓀[K] : ℂ) ≠ 0 := natCard_residueField_ne_zero K
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    exact (((differentiable_const _).sub ((differentiable_neg.const_cpow (Or.inl hq)).const_mul
      _)).mul (differentiable_regularizedZetaFunctional_apply ν ω f)).add_const _
  · simp_rw [normalizedZetaFunctional_of_ramified ν _ hω]
    exact differentiable_regularizedZetaFunctional_apply ν ω f

/-- *Ramified local theory (3.16).* For ramified {lean}`ω` and {forward_lean}`re s + r > 0`,
$`z(s, \omega) = z_0(s, \omega)`: the local $`L`-factor is $`1`. -/
theorem localZetaFunctional_eq_normalizedZetaFunctional_of_ramified
    (hω : ¬ unitFiltration K 0 ≤ ω.ker) {s : ℂ} (hs : 0 < s.re + characterExponent K ω) :
    localZetaFunctional ν ω hs = normalizedZetaFunctional ν ω s := by
  rw [localZetaFunctional_eq_regularizedZetaFunctional_add,
    localZetaIntegral_indicator_integer_of_ramified ν hω, zero_smul, add_zero,
    normalizedZetaFunctional_of_ramified ν s hω]

/-- *Unramified local theory (3.6).* For unramified {lean}`ω`, a uniformizer {lean}`ϖ` and
{forward_lean}`re s + r > 0`, $`(1 - \omega(\varpi) q^{-s}) z(s, \omega) = z_0(s, \omega)`, that is
$`z(s, \omega) = L(s, \omega) z_0(s, \omega)`. -/
theorem smul_localZetaFunctional_eq_normalizedZetaFunctional_of_unramified
    (hω : unitFiltration K 0 ≤ ω.ker) {ϖ : Kˣ} (hϖ : IsUniformizer K ϖ) {s : ℂ}
    (hs : 0 < s.re + characterExponent K ω) :
    (1 - ω ϖ * (Nat.card 𝓀[K] : ℂ) ^ (-s)) • localZetaFunctional ν ω hs =
      normalizedZetaFunctional ν ω s := by
  have hX := one_sub_apply_mul_natCard_cpow_ne_zero hϖ hs
  rw [localZetaFunctional_eq_regularizedZetaFunctional_add,
    localZetaIntegral_indicator_integer_of_unramified ν hω hϖ hs,
    normalizedZetaFunctional_of_unramified ν s hω hϖ, smul_add, smul_smul, mul_left_comm,
    mul_inv_cancel₀ hX, mul_one]

/-- *Kudla's (3.8).* For unramified {lean}`ω`,
$`z_0(s, \omega)(1_{\mathcal{O}}) = \nu(\mathcal{O}[K]^x)` for every {lean}`s`; with the Haar
measure {lean}`TauCeti.unitsHaar K` this is $`1`. -/
theorem normalizedZetaFunctional_indicatorInteger_of_unramified
    (hω : unitFiltration K 0 ≤ ω.ker) :
    normalizedZetaFunctional ν ω s (indicatorInteger K) = ν.real (unitFiltration K 0 : Set Kˣ) := by
  obtain ⟨ϖ, hϖ⟩ := exists_isUniformizer K
  rw [normalizedZetaFunctional_of_unramified ν s hω hϖ]
  simp [regularizedZetaFunctional_indicatorInteger, coe_indicatorInteger]

/-- *$`z_0(s, \omega)` is nonzero* for every $`s \in \mathbb{C}`: it takes the value
$`\nu(\mathcal{O}[K]^x)` at $`1_{\mathcal{O}}` for unramified {lean}`ω`, and the value
$`\nu(U(K, c(\omega)))` at Tate's test vector for ramified {lean}`ω`. -/
theorem normalizedZetaFunctional_ne_zero (ω : Kˣ →ₜ* ℂˣ) : normalizedZetaFunctional ν ω s ≠ 0 := by
  intro h
  by_cases hω : unitFiltration K 0 ≤ ω.ker
  · have := normalizedZetaFunctional_indicatorInteger_of_unramified ν s hω
    rw [h, LinearMap.zero_apply] at this
    exact (measureReal_unitFiltration_pos ν 0).ne' (ofReal_eq_zero.1 this.symm)
  · have := LinearMap.congr_fun h (gammaTestVector ω)
    rw [normalizedZetaFunctional_of_ramified ν s hω, regularizedZetaFunctional_apply_of_apply_zero
      ν ω s (gammaTestVector_apply_zero ω), coe_gammaTestVector, LinearMap.zero_apply] at this
    exact (measureReal_unitFiltration_pos ν _).ne' (ofReal_eq_zero.1
      ((localZetaIntegral_gammaTestFunction ω ν s).symm.trans this))

/-- *Every quasi-character has a nonzero eigendistribution*: $`z_0(0, \omega)` is a nonzero element
of $`S'(\omega)`. -/
theorem eigendistributions_ne_bot (ω : Kˣ →ₜ* ℂˣ) :
    eigendistributions (G₀ := K) (ω : Kˣ →* ℂˣ) ≠ ⊥ := by
  have hz := normalizedZetaFunctional_mem_eigendistributions (unitsHaar K) 0 ω
  have h1 : ω * normalizedAbsCpowCharacter K 0 = ω := by
    ext x
    simp
  rw [h1] at hz
  exact fun h ↦ normalizedZetaFunctional_ne_zero (unitsHaar K) 0 ω
    ((Submodule.eq_bot_iff _).1 h _ hz)

/-- *$`z_0` at the poles of $`L(s, \omega)`.* If $`\omega \omega_s = 1`, then
$`z_0(s, \omega) = \nu(\mathcal{O}[K]^x) \delta_0`; for instance $`z_0(0, 1) = \delta_0` with the
Haar measure {lean}`TauCeti.unitsHaar K`. -/
theorem normalizedZetaFunctional_eq_smul_evalₗ_zero
    (h : ω * normalizedAbsCpowCharacter K s = 1) :
    normalizedZetaFunctional ν ω s =
      (ν.real (unitFiltration K 0 : Set Kˣ) : ℂ) • compactlySupported.evalₗ ℂ ℂ (0 : K) := by
  have hωx (x : Kˣ) : (ω x : ℂ) * (normalizedAbsCpowCharacter K s x : ℂ) = 1 := by
    simpa using congr((($h : Kˣ →ₜ* ℂˣ) x : ℂ))
  have hω : unitFiltration K 0 ≤ ω.ker := fun u hu ↦ MonoidHom.mem_ker.2 <| Units.ext <| by
    simpa [coe_normalizedAbsCpowCharacter_apply,
      normalizedAbsoluteValue_of_mem_unitFiltration_zero hu]
      using hωx u
  obtain ⟨ϖ, hϖ⟩ := exists_isUniformizer K
  have h1 := hωx ϖ
  rw [coe_normalizedAbsCpowCharacter_apply_of_isUniformizer s hϖ] at h1
  rw [normalizedZetaFunctional_of_unramified ν s hω hϖ, h1, sub_self, zero_smul, zero_add]

end TauCeti.TateZeta
