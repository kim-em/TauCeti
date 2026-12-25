/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.TateZeta.FunctionalEquation
public import TauCeti.RepresentationTheory.Intertwining
public import TauCeti.RepresentationTheory.LinearCharacter.Eigenspace
public import TauCeti.RepresentationTheory.Smooth.CompactSupport.Dirac
public import TauCeti.RepresentationTheory.Smooth.CompactSupport.Units
import TauCeti.RepresentationTheory.Dual
import scripts.DocRoles

set_option doc.verso true

/-!
# The spaces $`S'(\omega)` of $`\omega`-eigendistributions

Let $`F` be a nonarchimedean local field, $`S(F) = C_c^{\infty}(F, \mathbb{C})` its Schwartz–Bruhat
space of locally constant compactly supported functions and $`S(F)'` its algebraic dual, the space
of distributions. The group $`F^x` acts on $`S(F)` by $`r(a) f(x) = f(x a)`, and on distributions by
$`\langle r'(a) T, f\rangle = \langle T, r(a^{-1}) f\rangle`. For a quasi-character
$`\omega : F^x \to \mathbb{C}^x`, the space of *$`\omega`-eigendistributions* is

$`S'(\omega) = \{T \in S(F)' \mid r'(a) T = \omega(a) T \text{ for all } a \in F^x\}`,

that is $`T(f(a^{-1} \cdot)) = \omega(a) T(f)`
({forward}`TauCeti.TateZeta.mem_eigendistributions_iff`). These spaces carry Tate's thesis in
Kudla's distributional form: Tate's zeta integral $`z(s, \omega)` is an element of
$`S'(\omega \omega_s)`, and Kudla's local uniqueness theorem $`\dim S'(\omega) = 1` is what makes
the local gamma factor independent of the test function.

Restricting a distribution to the test functions with compact support in $`F^x`, the extensions by
zero $`C_c^{\infty}(F^x) \subset S(F)` ({name}`TauCeti.extendByZeroUnits`), gives Kudla's left exact
sequence (3.2)

$`0 \to S'(\omega)_0 \to S'(\omega) \to C_c^{\infty}(F^x)'(\omega)`,

where $`S'(\omega)_0` consists of the eigendistributions supported at $`0`, those vanishing on
$`C_c^{\infty}(F^x)` ({forward}`TauCeti.TateZeta.exact_restrictUnits`). The distributions supported
at $`0` are the multiples of $`\delta_0 : f \mapsto f(0)`, which is $`F^x`-invariant, so
$`S'(\omega)_0 = \mathbb{C} \delta_0` for the trivial character and $`S'(\omega)_0 = 0` for every
other $`\omega`.

These statements only use the multiplicative structure and the topology: they are proved for a
Hausdorff topological group with zero $`G_0` with continuous multiplication and open units, such as
any topological field, acted on by $`G_0^x` through {name}`TauCeti.compactlySupportedRep`, whose
translation $`(a \cdot f)(x) = f(a^{-1} x)` is $`r(a^{-1})`. In this convention $`S'(\omega)` is the
$`\omega^{-1}`-eigenspace of the contragredient representation. The zeta distribution is constructed
for a nonarchimedean local field.

## Main definitions

* {forward}`TauCeti.TateZeta.eigendistributions` applied to ω: the space $`S'(\omega)`.
* {forward}`TauCeti.TateZeta.eigendistributionsSupportedAtZero` applied to ω: the space
  $`S'(\omega)_0` of $`\omega`-eigendistributions vanishing on $`C_c^{\infty}(G_0^x)`.
* {forward}`TauCeti.TateZeta.restrictUnits` applied to ω: restriction
  $`S'(\omega) \to C_c^{\infty}(G_0^x)'(\omega)`.
* {forward}`TauCeti.TateZeta.localZetaFunctional` applied to ν, ω and hs: for a nonarchimedean local
  field $`K` and $`\operatorname{re}(s) + r > 0` ($`r` the exponent of $`\omega`), the zeta
  distribution $`f \mapsto z(s, \omega; f)` on $`S(K)`.
* {forward}`TauCeti.TateZeta.gammaTestVector` applied to ω: Tate's test vector, the indicator of
  $`U(K, c(\omega))`, as a test function in $`S(K)`.

## Main results

* {forward}`TauCeti.TateZeta.mem_eigendistributions_iff`: $`T \in S'(\omega)` iff
  $`T(f(a^{-1} \cdot)) = \omega(a) T(f)`.
* {forward}`TauCeti.TateZeta.ker_restrictUnits`, {forward}`TauCeti.TateZeta.exact_restrictUnits`:
  the left exact sequence $`0 \to S'(\omega)_0 \to S'(\omega) \to C_c^{\infty}(G_0^x)'(\omega)`.
* {forward}`TauCeti.TateZeta.evalₗ_zero_mem_eigendistributions_one`: $`\delta_0 \in S'(1)`;
  {forward}`TauCeti.TateZeta.evalₗ_zero_mem_eigendistributions_iff`: when $`\delta_0 \ne 0`,
  $`\delta_0 \in S'(\omega)` exactly for $`\omega = 1`, and
  {forward}`TauCeti.TateZeta.evalₗ_zero_mem_eigendistributions_iff_of_totallyDisconnected`: the same
  with no hypothesis when $`G_0` is an l-space.
* {forward}`TauCeti.TateZeta.eigendistributionsSupportedAtZero_one`:
  $`S'(1)_0 = \mathbb{C} \delta_0`;
  {forward}`TauCeti.TateZeta.eigendistributionsSupportedAtZero_eq_bot`: $`S'(\omega)_0 = 0` for
  $`\omega \ne 1`, so restriction to $`G_0^x` is injective on $`S'(\omega)`
  ({forward}`TauCeti.TateZeta.ker_restrictUnits_of_ne_one`).
* {forward}`TauCeti.TateZeta.localZetaFunctional_mem_eigendistributions`:
  $`z(s, \omega) \in S'(\omega \omega_s)`, where $`\omega_s = |\cdot|^s`;
  {forward}`TauCeti.TateZeta.localZetaFunctional_ne_zero`: $`z(s, \omega) \ne 0`.

## References

* S. S. Kudla, _Tate's thesis_, in J. Bernstein and S. Gelbart, eds., *An Introduction to the
  Langlands Program*, §3, pp. 112–115, (3.1)–(3.4).
* J. Tate, _Fourier analysis in number fields and Hecke's zeta-functions_, in J. W. S. Cassels and
  A. Fröhlich, eds., _Algebraic Number Theory_, §2.4.
-/

public section

noncomputable section

open LocallyConstant Representation MeasureTheory

namespace TauCeti.TateZeta

section Eigendistribution

variable {G₀ : Type*} [GroupWithZero G₀] [TopologicalSpace G₀] [ContinuousMul G₀]

/-- *The space $`S'(\omega)` of {lean}`ω`-eigendistributions*: the distributions $`T` on
$`C_c^{\infty}(G_0, \mathbb{C})` with $`T(f(a^{-1} \cdot)) = \omega(a) T(f)` for every
$`a \in G_0^x`, that is $`r'(a) T = \omega(a) T` for the action $`r(a) f = f(\cdot a)` of Tate's
thesis. As $`G_0^x` acts on test functions by $`(a \cdot f)(x) = f(a^{-1} x)`, it is the
$`\omega^{-1}`-eigenspace of the contragredient representation. -/
def eigendistributions (ω : G₀ˣ →* ℂˣ) :
    Submodule ℂ (Module.Dual ℂ (compactlySupported ℂ G₀ ℂ)) :=
  (compactlySupportedRep ℂ G₀ˣ G₀ ℂ).dual.charEigenspace ω⁻¹

/-- Translating a test function by a unit {lean}`a` gives $`x \mapsto f(a^{-1} x)`. -/
theorem coe_compactlySupportedRep_units (a : G₀ˣ) (f : compactlySupported ℂ G₀ ℂ) :
    ⇑(compactlySupportedRep ℂ G₀ˣ G₀ ℂ a f : LocallyConstant G₀ ℂ) =
      fun x => (f : LocallyConstant G₀ ℂ) ((a⁻¹ : G₀ˣ) * x) := by
  ext x
  rw [compactlySupportedRep_apply_coe, Units.smul_def, smul_eq_mul]

/-- A distribution {lean}`T` is an {lean}`ω`-eigendistribution exactly when
$`T(f(a^{-1} \cdot)) = \omega(a) T(f)` for every $`a` and every test function $`f`. -/
theorem mem_eigendistributions_iff {ω : G₀ˣ →* ℂˣ}
    {T : Module.Dual ℂ (compactlySupported ℂ G₀ ℂ)} :
    T ∈ eigendistributions ω ↔
      ∀ (a : G₀ˣ) (f : compactlySupported ℂ G₀ ℂ),
        T (compactlySupportedRep ℂ G₀ˣ G₀ ℂ a f) = ω a * T f := by
  rw [eigendistributions, mem_charEigenspace_iff]
  refine ⟨fun h a f => ?_, fun h a => LinearMap.ext fun f => ?_⟩
  · have := LinearMap.congr_fun (h a⁻¹) f
    simpa [Module.Dual.transpose_apply] using this
  · simp [Module.Dual.transpose_apply, h]

/-- *$`\delta_0` is invariant*: evaluation at $`0` is an eigendistribution for the trivial
character. -/
theorem evalₗ_zero_mem_eigendistributions_one :
    compactlySupported.evalₗ ℂ ℂ (0 : G₀) ∈ eigendistributions (1 : G₀ˣ →* ℂˣ) :=
  mem_eigendistributions_iff.2 fun a f => by simp

/-- Evaluation at $`0`, when it is nonzero, is an {lean}`ω`-eigendistribution only for the trivial
character {lean}`ω`. -/
theorem evalₗ_zero_mem_eigendistributions_iff (h : compactlySupported.evalₗ ℂ ℂ (0 : G₀) ≠ 0)
    {ω : G₀ˣ →* ℂˣ} : compactlySupported.evalₗ ℂ ℂ (0 : G₀) ∈ eigendistributions ω ↔ ω = 1 := by
  refine ⟨fun hω => ?_, fun hω => hω ▸ evalₗ_zero_mem_eigendistributions_one⟩
  obtain ⟨f, hf⟩ := DFunLike.ne_iff.1 h
  rw [LinearMap.zero_apply, compactlySupported.evalₗ_apply] at hf
  refine MonoidHom.ext fun a => Units.ext ?_
  have := mem_eigendistributions_iff.1 hω a f
  simp only [compactlySupported.evalₗ_apply, compactlySupportedRep_apply_coe, smul_zero] at this
  simpa using mul_right_cancel₀ hf (this.symm.trans (one_mul _).symm)

/-- *$`\delta_0 \in S'(\omega)` exactly for the trivial character*, when {lean}`G₀` is an l-space:
there $`\delta_0` is surjective, hence nonzero. -/
theorem evalₗ_zero_mem_eigendistributions_iff_of_totallyDisconnected [T2Space G₀]
    [WeaklyLocallyCompactSpace G₀] [TotallyDisconnectedSpace G₀] {ω : G₀ˣ →* ℂˣ} :
    compactlySupported.evalₗ ℂ ℂ (0 : G₀) ∈ eigendistributions ω ↔ ω = 1 := by
  rw [eigendistributions, evalₗ_mem_charEigenspace_dual_compactlySupportedRep_iff
    fun a => smul_zero a]
  exact inv_eq_one (a := ω)

variable [IsOpenUnits G₀] [T2Space G₀]

/-- *The space $`S'(\omega)_0` of {lean}`ω`-eigendistributions supported at $`0`*: those vanishing
on every test function with compact support in $`G_0^x`, extended by zero. -/
def eigendistributionsSupportedAtZero (ω : G₀ˣ →* ℂˣ) :
    Submodule ℂ (Module.Dual ℂ (compactlySupported ℂ G₀ ℂ)) :=
  eigendistributions ω ⊓ (LinearMap.range (extendByZeroUnits ℂ G₀ ℂ).toLinearMap).dualAnnihilator

/-- A distribution lies in $`S'(\omega)_0` exactly when it is an {lean}`ω`-eigendistribution
vanishing on every extension by zero from $`G_0^x`. -/
theorem mem_eigendistributionsSupportedAtZero_iff {ω : G₀ˣ →* ℂˣ}
    {T : Module.Dual ℂ (compactlySupported ℂ G₀ ℂ)} :
    T ∈ eigendistributionsSupportedAtZero ω ↔
      T ∈ eigendistributions ω ∧ ∀ f, T (extendByZeroUnits ℂ G₀ ℂ f) = 0 := by
  simp only [eigendistributionsSupportedAtZero, Submodule.mem_inf, Submodule.mem_dualAnnihilator,
    LinearMap.mem_range, forall_exists_index, forall_apply_eq_imp_iff,
    IntertwiningMap.coe_toLinearMap]

/-- $`S'(\omega)_0` is contained in $`S'(\omega)`. -/
theorem eigendistributionsSupportedAtZero_le (ω : G₀ˣ →* ℂˣ) :
    eigendistributionsSupportedAtZero ω ≤ eigendistributions ω :=
  inf_le_left

/-- *Restriction to $`G_0^x`*: an {lean}`ω`-eigendistribution on $`C_c^{\infty}(G_0, \mathbb{C})`
restricts, along extension by zero, to an {lean}`ω`-eigendistribution on
$`C_c^{\infty}(G_0^x, \mathbb{C})`. -/
def restrictUnits (ω : G₀ˣ →* ℂˣ) :
    eigendistributions ω →ₗ[ℂ] (compactlySupportedRep ℂ G₀ˣ G₀ˣ ℂ).dual.charEigenspace ω⁻¹ :=
  (extendByZeroUnits ℂ G₀ ℂ).dualMap.charEigenspaceMap ω⁻¹

/-- The restriction of {lean}`T` evaluates a test function on $`G_0^x` at its extension by zero. -/
@[simp]
theorem restrictUnits_apply_apply (ω : G₀ˣ →* ℂˣ) (T : eigendistributions ω)
    (f : compactlySupported ℂ G₀ˣ ℂ) :
    (restrictUnits ω T : Module.Dual ℂ (compactlySupported ℂ G₀ˣ ℂ)) f =
      (T : Module.Dual ℂ (compactlySupported ℂ G₀ ℂ)) (extendByZeroUnits ℂ G₀ ℂ f) := by
  -- `S′(ω)` is by definition the `ω⁻¹`-eigenspace on which `charEigenspaceMap` acts.
  have h := IntertwiningMap.coe_charEigenspaceMap_apply ω⁻¹ (extendByZeroUnits ℂ G₀ ℂ).dualMap T
  exact (LinearMap.congr_fun h f).trans (IntertwiningMap.dualMap_apply_apply _ _ _)

/-- The kernel of restriction to $`G_0^x` is $`S'(\omega)_0`. -/
theorem ker_restrictUnits (ω : G₀ˣ →* ℂˣ) :
    LinearMap.ker (restrictUnits ω) =
      (eigendistributionsSupportedAtZero ω).comap (eigendistributions ω).subtype := by
  ext T
  simp only [LinearMap.mem_ker, Submodule.mem_comap, Submodule.subtype_apply,
    mem_eigendistributionsSupportedAtZero_iff, T.property, true_and]
  rw [Subtype.ext_iff, Submodule.coe_zero, LinearMap.ext_iff]
  simp

/-- *Kudla's left exact sequence (3.2)*:
$`0 \to S'(\omega)_0 \to S'(\omega) \to C_c^{\infty}(G_0^x)'(\omega)` is exact at $`S'(\omega)`; the
first map, an inclusion, is injective. -/
theorem exact_restrictUnits (ω : G₀ˣ →* ℂˣ) :
    Function.Exact (Submodule.inclusion (eigendistributionsSupportedAtZero_le ω))
      (restrictUnits ω) := by
  rw [LinearMap.exact_iff, ker_restrictUnits, Submodule.range_inclusion]

/-- *The invariant distributions supported at $`0`* form the line $`S'(1)_0 = \mathbb{C} \delta_0`.
-/
theorem eigendistributionsSupportedAtZero_one :
    eigendistributionsSupportedAtZero (1 : G₀ˣ →* ℂˣ) =
      ℂ ∙ compactlySupported.evalₗ ℂ ℂ (0 : G₀) := by
  rw [eigendistributionsSupportedAtZero, dualAnnihilator_range_extendByZeroUnits, inf_eq_right,
    Submodule.span_singleton_le_iff_mem]
  exact evalₗ_zero_mem_eigendistributions_one

/-- *No eigendistribution for a nontrivial character is supported at $`0`*: $`S'(\omega)_0 = 0` for
$`\omega \ne 1`, since the distributions supported at $`0` are the multiples of the invariant
$`\delta_0`. -/
theorem eigendistributionsSupportedAtZero_eq_bot {ω : G₀ˣ →* ℂˣ} (hω : ω ≠ 1) :
    eigendistributionsSupportedAtZero ω = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun T hT => ?_
  rw [eigendistributionsSupportedAtZero, dualAnnihilator_range_extendByZeroUnits] at hT
  obtain ⟨hTω, c, rfl⟩ := And.imp_right Submodule.mem_span_singleton.1 hT
  by_cases hc : c = 0
  · rw [hc, zero_smul]
  by_cases h0 : compactlySupported.evalₗ ℂ ℂ (0 : G₀) = 0
  · rw [h0, smul_zero]
  have := Submodule.smul_mem _ c⁻¹ hTω
  rw [smul_smul, inv_mul_cancel₀ hc, one_smul, evalₗ_zero_mem_eigendistributions_iff h0] at this
  exact absurd this hω

/-- *Restriction to $`G_0^x` is injective on $`S'(\omega)` for $`\omega \ne 1`*, as
$`S'(\omega)_0 = 0`. -/
theorem ker_restrictUnits_of_ne_one {ω : G₀ˣ →* ℂˣ} (hω : ω ≠ 1) :
    LinearMap.ker (restrictUnits ω) = ⊥ := by
  rw [ker_restrictUnits, eigendistributionsSupportedAtZero_eq_bot hω, Submodule.comap_bot,
    Submodule.ker_subtype]

end Eigendistribution

/-! ### The zeta distribution -/

section Zeta

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K]

local notation "𝔷[" ν "]" => localZetaIntegral ν (fun x ↦ (normalizedAbsoluteValue _ x : ℝ))

/-- *The zeta distribution* $`z(s, \omega) : f \mapsto z(s, \omega; f)` on the test functions
$`S(K)` of a nonarchimedean local field, for {lean}`s` in the half-plane
$`\operatorname{re}(s) + r > 0` of absolute convergence, where $`r` is the exponent of the
quasi-character {lean}`ω`. -/
def localZetaFunctional (ν : Measure Kˣ) [ν.IsHaarMeasure] (ω : Kˣ →ₜ* ℂˣ) {s : ℂ}
    (hs : 0 < s.re + characterExponent K ω) : Module.Dual ℂ (compactlySupported ℂ K ℂ) where
  toFun f := 𝔷[ν] ω (f : LocallyConstant K ℂ) s
  map_add' f g := by
    rw [Submodule.coe_add, FunLike.coe_add]
    exact localZetaIntegral_add ν _ ω
      (localZetaIntegral_convergent ν ω (f : LocallyConstant K ℂ).continuous
        (mem_compactlySupported.1 f.property) hs)
      (localZetaIntegral_convergent ν ω (g : LocallyConstant K ℂ).continuous
        (mem_compactlySupported.1 g.property) hs)
  map_smul' c f := localZetaIntegral_const_mul ν _ ω c (f : LocallyConstant K ℂ) s

@[simp]
theorem localZetaFunctional_apply (ν : Measure Kˣ) [ν.IsHaarMeasure] (ω : Kˣ →ₜ* ℂˣ) {s : ℂ}
    (hs : 0 < s.re + characterExponent K ω) (f : compactlySupported ℂ K ℂ) :
    localZetaFunctional ν ω hs f = 𝔷[ν] ω (f : LocallyConstant K ℂ) s :=
  (rfl)

/-- *The zeta distribution is an eigendistribution*: $`z(s, \omega) \in S'(\omega \omega_s)`, where
$`\omega_s(x) = |x|^s`. -/
theorem localZetaFunctional_mem_eigendistributions (ν : Measure Kˣ) [ν.IsHaarMeasure]
    (ω : Kˣ →ₜ* ℂˣ) {s : ℂ} (hs : 0 < s.re + characterExponent K ω) :
    localZetaFunctional ν ω hs ∈
      eigendistributions ((ω * normalizedAbsCpowCharacter K s : Kˣ →ₜ* ℂˣ) : Kˣ →* ℂˣ) := by
  refine mem_eigendistributions_iff.2 fun a f => ?_
  rw [localZetaFunctional_apply, localZetaFunctional_apply, coe_compactlySupportedRep_units,
    localZetaIntegral_comp_inv_mul, MonoidHom.coe_ofClass]

omit [MeasurableSpace K] [BorelSpace K] in
/-- Tate's test vector {lean}`TauCeti.TateZeta.gammaTestFunction ω`, the indicator of
$`U(K, c(\omega))`, as a test function in $`S(K)`. -/
def gammaTestVector (ω : Kˣ →ₜ* ℂˣ) : compactlySupported ℂ K ℂ :=
  ⟨⟨gammaTestFunction ω, isLocallyConstant_gammaTestFunction ω⟩,
    mem_compactlySupported.2 (hasCompactSupport_gammaTestFunction ω)⟩

omit [MeasurableSpace K] [BorelSpace K] in
@[simp]
theorem coe_gammaTestVector (ω : Kˣ →ₜ* ℂˣ) :
    ⇑(gammaTestVector ω : LocallyConstant K ℂ) = gammaTestFunction ω :=
  (rfl)

omit [MeasurableSpace K] [BorelSpace K] in
/-- Tate's test vector vanishes at $`0`: it is supported on units. -/
@[simp]
theorem gammaTestVector_apply_zero (ω : Kˣ →ₜ* ℂˣ) :
    (gammaTestVector ω : LocallyConstant K ℂ) 0 = 0 := by
  rw [coe_gammaTestVector, gammaTestFunction_def, Set.indicator_of_notMem]
  rintro ⟨u, -, hu⟩
  exact u.ne_zero hu

/-- *The zeta distribution is nonzero*: it takes the value $`\nu(U(K, c(\omega))) \ne 0` on Tate's
test vector, the indicator of the unit subgroup on which {lean}`ω` is trivial. -/
theorem localZetaFunctional_ne_zero (ν : Measure Kˣ) [ν.IsHaarMeasure] (ω : Kˣ →ₜ* ℂˣ) {s : ℂ}
    (hs : 0 < s.re + characterExponent K ω) : localZetaFunctional ν ω hs ≠ 0 := by
  intro h
  have := LinearMap.congr_fun h (gammaTestVector ω)
  rw [localZetaFunctional_apply, coe_gammaTestVector, LinearMap.zero_apply] at this
  exact (measureReal_unitFiltration_pos ν _).ne' (Complex.ofReal_eq_zero.1
    ((localZetaIntegral_gammaTestFunction ω ν s).symm.trans this))

end Zeta

end TauCeti.TateZeta
