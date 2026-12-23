/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Algebra.Character.ApproximateUnit
public import TauCeti.Analysis.Normed.Algebra.GroupAlgebra.Basic
public import TauCeti.MeasureTheory.Group.Convolution.Kernel
public import TauCeti.Topology.ApproximateUnit
import scripts.DocRoles

set_option doc.verso true

/-!
# Chosen approximate identities and characters of $`L^1(G)`

Let $`G` be a locally compact group equipped with a regular left Haar measure $`\mu` (without
assuming σ-compactness or second countability) and let $`\mathbb{k}` be an {name}`RCLike` scalar
field ($`\mathbb{R}` or $`\mathbb{C}`). Using the shrinking continuous peak kernels
$`\operatorname{approximateIdentity}_{\mu}(U)` indexed by open neighborhoods $`U`, an element of
{name}`TopologicalSpace.OpenNhdsOf` at $`1 \in G` along {name}`Filter.atBot`, this file constructs
the chosen net approximate identity
{forward (full := TauCeti.L1GroupAlgebra.approximateIdentity)}`L1GroupAlgebra.approximateIdentity` 𝕜
μ on {name}`TauCeti.L1GroupAlgebra` 𝕜 μ:

* *Regularity and unit norm ($`L^1 \cap L^2`):* Each
  $`\operatorname{approximateIdentity}(\mathbb{k}, \mu, U)` is represented almost everywhere by the
  continuous compactly supported function
  $`x \mapsto (\operatorname{approximateIdentity}_{\mu}(U)(x) : \mathbb{k})`, hence belongs to
  $`L^p(G, \mu; \mathbb{k})` for every $`p : \mathbb{R}\ge0\infty` (in particular to
  $`L^1 \cap L^2`,
  {forward (full := TauCeti.L1GroupAlgebra.memLp_ofConv_approximateIdentity)}`L1GroupAlgebra.memLp_ofConv_approximateIdentity`),
  has $`L^1` norm $`1` and Haar integral $`1`, and vanishes almost everywhere outside $`U`.
* *Two-sided $`L^1` net convergence:* Along {name (full := Filter.atBot)}`atBot` on
  {name (full := TopologicalSpace.OpenNhdsOf)}`OpenNhdsOf` $`(1 : G)`, both
  $`\operatorname{approximateIdentity}(\mathbb{k}, \mu, U) \cdot f` and
  $`f \cdot \operatorname{approximateIdentity}(\mathbb{k}, \mu, U)` converge to $`f` in norm
  ({forward (full := TauCeti.L1GroupAlgebra.tendsto_approximateIdentity_mul)}`L1GroupAlgebra.tendsto_approximateIdentity_mul`,
  {forward (full := TauCeti.L1GroupAlgebra.tendsto_mul_approximateIdentity)}`L1GroupAlgebra.tendsto_mul_approximateIdentity`),
  making the image of {name}`Filter.atBot` under {name}`Filter.map` by
  $`\operatorname{approximateIdentity}(\mathbb{k}, \mu)` a norm-one {name}`Filter.IsApproximateUnit`
  ({forward (full := TauCeti.L1GroupAlgebra.isApproximateUnit_map_approximateIdentity)}`L1GroupAlgebra.isApproximateUnit_map_approximateIdentity`).
  Consequently, both left and right multiplication on
  {name (full := TauCeti.L1GroupAlgebra)}`L1GroupAlgebra` 𝕜 μ are faithful ({name}`FaithfulSMul`).
* *Explicit right-hand convolution and modular-character formulas:* Right convolution with
  $`\operatorname{approximateIdentity}(\mathbb{k}, \mu, U)` equals the Bochner integral
  $`\int \operatorname{approximateIdentity}_{\mu}(U)(z) \cdot \operatorname{rightTranslation}(\mathbb{k}, \mu, z^{-1}, f) \, d\mu(z)`
  ({forward (full := TauCeti.L1GroupAlgebra.mul_approximateIdentity_eq_integral_rightTranslation)}`L1GroupAlgebra.mul_approximateIdentity_eq_integral_rightTranslation`)
  and, when $`G` is Hausdorff, is represented pointwise $`\mu`-almost everywhere by
  $`x \mapsto \int \bigl(\operatorname{modularCharacter}(z) \cdot \operatorname{approximateIdentity}_{\mu}(U)(z)\bigr) \cdot \operatorname{ofConv}(f)(x z^{-1}) \, d\mu(z)`
  ({forward (full := TauCeti.L1GroupAlgebra.ofConv_mul_approximateIdentity_ae_eq)}`L1GroupAlgebra.ofConv_mul_approximateIdentity_ae_eq`),
  whose scalar weight integrates to $`1` in the {name (full := Filter.atBot)}`atBot` limit
  ({name}`MeasureTheory.Measure.tendsto_integral_modularCharacter_mul_approximateIdentity`).
* *Characters of $`L^1(G)`:* Every algebraic character $`\chi`, a non-unital $`\mathbb{k}`-algebra
  homomorphism from {name}`TauCeti.L1GroupAlgebra` $`\mathbb{k}` $`\mu` to $`\mathbb{k}`, is
  automatically continuous and contractive
  ({forward}`TauCeti.L1GroupAlgebra.NonUnitalAlgHom.instContinuousLinearMapClass`), and every
  nonzero character satisfies $`\chi(\operatorname{approximateIdentity}(\mathbb{k}, \mu, U)) \to 1`
  along {name (full := Filter.atBot)}`atBot` and has operator norm $`\|\chi\| = 1` (as an element of
  the strong dual)
  ({forward (full := TauCeti.L1GroupAlgebra.tendsto_character_approximateIdentity)}`L1GroupAlgebra.tendsto_character_approximateIdentity`,
  {forward (full := TauCeti.L1GroupAlgebra.norm_toStrongDual_eq_one_of_ne_zero)}`L1GroupAlgebra.norm_toStrongDual_eq_one_of_ne_zero`).
  Haar integration
  {forward (full := TauCeti.L1GroupAlgebra.integralNonUnitalAlgHom)}`L1GroupAlgebra.integralNonUnitalAlgHom`
  𝕜 μ provides an explicit nonzero character of norm $`1`.

## References

* G. B. Folland, _A Course in Abstract Harmonic Analysis_, 2nd ed., CRC Press (2016), §2.5.
* E. Hewitt and K. A. Ross, _Abstract Harmonic Analysis_, Vol. I, 2nd ed., Springer (1979), §20
  and §23.
* H. G. Dales, _Banach Algebras and Automatic Continuity_, Clarendon Press (2000), §3.3.
-/

public section

noncomputable section

open Filter MeasureTheory MeasureTheory.Measure Topology TopologicalSpace
open scoped ENNReal

namespace TauCeti.L1GroupAlgebra

section Haar

variable {G 𝕜 : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {μ : Measure G} [μ.IsHaarMeasure] [RCLike 𝕜]

variable (𝕜 μ) in
/-- *Chosen net approximate identity* on {lean}`L1GroupAlgebra 𝕜 μ`, indexed by open neighborhoods
{lean}`U : OpenNhdsOf (1 : G)` ordered by inclusion along {name}`atBot`, obtained by coercing the
nonnegative compactly supported continuous kernel {lean}`μ.approximateIdentity U` into {lean}`𝕜`. -/
def approximateIdentity (U : OpenNhdsOf (1 : G)) : L1GroupAlgebra 𝕜 μ :=
  toConv ((RCLike.ofRealCLM : ℝ →L[ℝ] 𝕜).compLp (μ.approximateIdentityLp U))

@[simp]
theorem ofConv_approximateIdentity (U : OpenNhdsOf (1 : G)) :
    (approximateIdentity 𝕜 μ U).ofConv =
      (RCLike.ofRealCLM : ℝ →L[ℝ] 𝕜).compLp (μ.approximateIdentityLp U) :=
  (rfl)

/-- {lean}`approximateIdentity 𝕜 μ U` agrees {lean}`μ`-almost everywhere with the continuous
compactly supported kernel
$`x \mapsto (\operatorname{approximateIdentity}_{\mu}(U)(x) : \mathbb{k})`. -/
theorem coeFn_ofConv_approximateIdentity (U : OpenNhdsOf (1 : G)) :
    (approximateIdentity 𝕜 μ U).ofConv =ᵐ[μ] fun x ↦ (μ.approximateIdentity U x : 𝕜) := by
  filter_upwards [(RCLike.ofRealCLM : ℝ →L[ℝ] 𝕜).coeFn_compLp (μ.approximateIdentityLp U),
    μ.coeFn_approximateIdentityLp U] with x hx₁ hx₂
  rw [ofConv_approximateIdentity, hx₁, hx₂, RCLike.ofRealCLM_apply]

/-- Every kernel {lean}`(approximateIdentity 𝕜 μ U).ofConv` belongs to $`L^p(G, \mu; \mathbb{k})`
for all $`p : \mathbb{R}\ge0\infty` — in particular for $`p = 1` and $`p = 2` ($`L^1 \cap L^2`). -/
theorem memLp_ofConv_approximateIdentity (U : OpenNhdsOf (1 : G)) (p : ℝ≥0∞) :
    MemLp (approximateIdentity 𝕜 μ U).ofConv p μ :=
  (μ.memLp_ofReal_approximateIdentity (𝕜 := 𝕜) U p).ae_eq
    (coeFn_ofConv_approximateIdentity (𝕜 := 𝕜) (μ := μ) U).symm

/-- Each element of the chosen approximate identity has Haar integral $`1`. -/
theorem integral_approximateIdentity (U : OpenNhdsOf (1 : G)) :
    ∫ x, (approximateIdentity 𝕜 μ U).ofConv x ∂μ = 1 := by
  simp

/-- {lean}`integralCLM 𝕜 μ` evaluates to $`1` on each element of the chosen approximate identity. -/
theorem integralCLM_approximateIdentity (U : OpenNhdsOf (1 : G)) :
    integralCLM 𝕜 μ (approximateIdentity 𝕜 μ U) = 1 := by
  simp

/-- Each element of the chosen approximate identity has $`L^1` norm $`1`. -/
@[simp]
theorem norm_approximateIdentity (U : OpenNhdsOf (1 : G)) :
    ‖approximateIdentity 𝕜 μ U‖ = 1 := by
  rw [norm_eq_integral_norm]
  refine (integral_congr_ae ?_).trans (μ.integral_approximateIdentity U)
  filter_upwards [coeFn_ofConv_approximateIdentity (𝕜 := 𝕜) (μ := μ) U] with x hx
  have hnonneg : 0 ≤ μ.approximateIdentity U x :=
    CompactlySupportedContinuousMap.le_def.1 (μ.approximateIdentity_nonneg U) x
  rw [hx, RCLike.norm_ofReal, abs_of_nonneg hnonneg]

/-- Every element of the chosen approximate identity is nonzero. -/
theorem approximateIdentity_ne_zero (U : OpenNhdsOf (1 : G)) :
    approximateIdentity 𝕜 μ U ≠ 0 := by
  intro h
  have hnorm := congrArg norm h
  simp only [norm_approximateIdentity, norm_zero, one_ne_zero] at hnorm

/-- {lean}`L1GroupAlgebra 𝕜 μ` is nontrivial whenever {lean}`μ` is a left Haar measure and {lean}`𝕜`
is {name}`RCLike`. -/
instance instNontrivial : Nontrivial (L1GroupAlgebra 𝕜 μ) :=
  ⟨⟨approximateIdentity 𝕜 μ ⊤, 0, approximateIdentity_ne_zero ⊤⟩⟩

/-- Each kernel {lean}`(approximateIdentity 𝕜 μ U).ofConv` vanishes {lean}`μ`-almost everywhere
outside {lean}`U`. -/
theorem ofConv_approximateIdentity_ae_eq_zero (U : OpenNhdsOf (1 : G)) :
    ∀ᵐ x ∂μ, x ∉ U → (approximateIdentity 𝕜 μ U).ofConv x = 0 := by
  filter_upwards [coeFn_ofConv_approximateIdentity (𝕜 := 𝕜) (μ := μ) U,
    μ.coeFn_approximateIdentityLp U, μ.approximateIdentityLp_ae_eq_zero U] with x hx₁ hx₂ hxU hnotU
  rw [hx₁, ← hx₂, hxU hnotU, RCLike.ofReal_zero]

/-- Along {name}`atBot`, the chosen approximate identity eventually vanishes almost everywhere
outside every neighborhood of $`1 : G`. -/
theorem eventually_ofConv_approximateIdentity_ae_eq_zero {S : Set G} (hS : S ∈ 𝓝 (1 : G)) :
    ∀ᶠ U : OpenNhdsOf (1 : G) in atBot,
      ∀ᵐ x ∂μ, x ∉ S → (approximateIdentity 𝕜 μ U).ofConv x = 0 := by
  obtain ⟨V, -, hV⟩ := OpenNhdsOf.basis_nhds.mem_iff.1 hS
  filter_upwards [eventually_le_atBot V] with U hU
  filter_upwards [ofConv_approximateIdentity_ae_eq_zero (𝕜 := 𝕜) (μ := μ) U] with x hx hxS
  exact hx fun hxU ↦ hxS (hV (hU hxU))

end Haar

section LeftApproximateIdentity

variable {G 𝕜 : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {μ : Measure G} [μ.IsHaarMeasure] [μ.InnerRegularCompactLTTop] [RCLike 𝕜]

/-- Convolving on the left with {lean}`approximateIdentity 𝕜 μ U` acts on $`L^1` via the real kernel
{lean}`μ.approximateIdentityLp U`. -/
theorem ofConv_approximateIdentity_mul (U : OpenNhdsOf (1 : G)) (f : L1GroupAlgebra 𝕜 μ) :
    (approximateIdentity 𝕜 μ U * f).ofConv =
      Lp.convolutionL μ 1 ENNReal.one_ne_top (μ.approximateIdentityLp U) f.ofConv :=
  Lp.convolutionL_ofRealCLM_compLp_left (μ.approximateIdentityLp U) f.ofConv

/-- {lean}`integralNonUnitalAlgHom 𝕜 μ` evaluates to $`1` on each element of the chosen approximate
identity. -/
theorem integralNonUnitalAlgHom_approximateIdentity (U : OpenNhdsOf (1 : G)) :
    integralNonUnitalAlgHom 𝕜 μ (approximateIdentity 𝕜 μ U) = 1 := by
  simp

/-- *Left approximate identity convergence* on {lean}`L1GroupAlgebra 𝕜 μ` along {name}`atBot`. -/
theorem tendsto_approximateIdentity_mul (f : L1GroupAlgebra 𝕜 μ) :
    Tendsto (fun U ↦ approximateIdentity 𝕜 μ U * f) atBot (𝓝 f) := by
  have h := (continuous_toConv (𝕜 := 𝕜) (μ := μ).tendsto f.ofConv).comp
    (μ.tendsto_approximateIdentityLp_convolutionL ENNReal.one_ne_top f.ofConv)
  rw [toConv_ofConv] at h
  refine h.congr fun U ↦ ?_
  rw [Function.comp_apply, ← ofConv_approximateIdentity_mul, toConv_ofConv]

end LeftApproximateIdentity

section RegularHaar

variable {G 𝕜 : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular] [RCLike 𝕜]

/-! ### Explicit right-hand convolution and modular-character formulas -/

/-- At the {name}`Lp` level, convolving {lean}`f` on the right with
{lean}`approximateIdentity 𝕜 μ U` is the Bochner integral of weighted right translates
$`R_{z^{-1}}` {lean}`f.ofConv` against {lean}`μ.approximateIdentity U`. -/
theorem ofConv_mul_approximateIdentity (f : L1GroupAlgebra 𝕜 μ) (U : OpenNhdsOf (1 : G)) :
    (f * approximateIdentity 𝕜 μ U).ofConv =
      ∫ z, μ.approximateIdentity U z • Lp.rightTranslation μ 1 𝕜 z⁻¹ f.ofConv ∂μ := by
  rw [ofConv_mul, ofConv_approximateIdentity,
    Lp.convolutionL_ofRealCLM_compLp_right_eq_integral_smul_rightTranslation_inv]
  refine integral_congr_ae ?_
  filter_upwards [μ.coeFn_approximateIdentityLp U] with z hz
  rw [hz]

/-- *Right convolution with the chosen approximate identity as a Bochner integral* of weighted
right translates in {lean}`L1GroupAlgebra 𝕜 μ`. -/
theorem mul_approximateIdentity_eq_integral_rightTranslation (f : L1GroupAlgebra 𝕜 μ)
    (U : OpenNhdsOf (1 : G)) :
    f * approximateIdentity 𝕜 μ U =
      ∫ z, μ.approximateIdentity U z • rightTranslation 𝕜 μ z⁻¹ f ∂μ := by
  apply ofConv_injective
  have hcomm := (linearIsometryEquiv ℝ 𝕜 μ).toContinuousLinearEquiv.integral_comp_comm
    (μ := μ) fun z ↦ μ.approximateIdentity U z • rightTranslation 𝕜 μ z⁻¹ f
  simp only [LinearIsometryEquiv.coe_toContinuousLinearEquiv, map_smul, linearIsometryEquiv_apply,
    ofConv_rightTranslation] at hcomm
  rw [ofConv_mul_approximateIdentity, hcomm]

/-- *Pointwise right-hand modular-character formula* for {lean}`f * approximateIdentity 𝕜 μ U` on a
locally compact Hausdorff group: at {lean}`μ`-almost every $`x : G`, it integrates
$`\operatorname{ofConv}(f)(x z^{-1})` against the modularly weighted kernel
{lean}`fun z : G ↦ (Measure.modularCharacter z : ℝ) * μ.approximateIdentity U z`. -/
theorem ofConv_mul_approximateIdentity_ae_eq [T2Space G] (f : L1GroupAlgebra 𝕜 μ)
    (U : OpenNhdsOf (1 : G)) :
    (f * approximateIdentity 𝕜 μ U).ofConv =ᵐ[μ] fun x ↦
      ∫ z, ((modularCharacter z : ℝ) * μ.approximateIdentity U z) • f.ofConv (x * z⁻¹) ∂μ := by
  filter_upwards [ofConv_mul_ae_eq_modularCharacter f (approximateIdentity 𝕜 μ U)] with x hx
  refine hx.trans (integral_congr_ae ?_)
  filter_upwards [coeFn_ofConv_approximateIdentity (𝕜 := 𝕜) (μ := μ) U] with z hz
  rw [hz, mul_comm (f.ofConv (x * z⁻¹)), ← smul_eq_mul, ← RCLike.algebraMap_eq_ofReal,
    algebraMap_smul, smul_smul]

/-! ### Two-sided net convergence, adjoint kernels, and {name}`Filter.IsApproximateUnit` -/

/-- *Right approximate identity convergence* on {lean}`L1GroupAlgebra 𝕜 μ` along {name}`atBot`. -/
theorem tendsto_mul_approximateIdentity (f : L1GroupAlgebra 𝕜 μ) :
    Tendsto (fun U ↦ f * approximateIdentity 𝕜 μ U) atBot (𝓝 f) := by
  have h := (continuous_toConv (𝕜 := 𝕜) (μ := μ).tendsto f.ofConv).comp
    (μ.tendsto_convolutionL_ofRealCLM_compLp_approximateIdentityLp f.ofConv)
  rw [toConv_ofConv] at h
  exact h

/-- Pointwise formula for the modular adjoint {lean}`star (approximateIdentity 𝕜 μ U)`. -/
theorem coeFn_ofConv_star_approximateIdentity (U : OpenNhdsOf (1 : G)) :
    (star (approximateIdentity 𝕜 μ U)).ofConv =ᵐ[μ]
      fun x ↦ (((modularCharacter x : ℝ) * μ.approximateIdentity U x⁻¹ : ℝ) : 𝕜) := by
  filter_upwards [coeFn_ofConv_star (approximateIdentity 𝕜 μ U),
    (quasiMeasurePreserving_inv_of_regular μ).ae
      (coeFn_ofConv_approximateIdentity (𝕜 := 𝕜) (μ := μ) U)] with x h₁ h₂
  rw [h₁, h₂, RCLike.star_def, RCLike.conj_ofReal, RCLike.ofReal_mul,
    ← RCLike.algebraMap_eq_ofReal (K := 𝕜), ← algebraMap_smul 𝕜, RCLike.algebraMap_eq_ofReal,
    smul_eq_mul]

/-- Each modular adjoint {lean}`star (approximateIdentity 𝕜 μ U)` has Haar integral $`1`. -/
theorem integral_star_approximateIdentity (U : OpenNhdsOf (1 : G)) :
    ∫ x, (star (approximateIdentity 𝕜 μ U)).ofConv x ∂μ = 1 := by
  rw [integral_star, integral_approximateIdentity, star_one]

/-- The modular adjoints
$`\operatorname{star}(\operatorname{approximateIdentity}(\mathbb{k}, \mu, U))` also form a left
approximate identity along {name}`atBot`. -/
theorem tendsto_star_approximateIdentity_mul (f : L1GroupAlgebra 𝕜 μ) :
    Tendsto (fun U ↦ star (approximateIdentity 𝕜 μ U) * f) atBot (𝓝 f) := by
  have h := (continuous_star.tendsto (star f)).comp (tendsto_mul_approximateIdentity (star f))
  rw [star_star] at h
  refine h.congr fun U ↦ ?_
  rw [Function.comp_apply, star_mul, star_star]

/-- The modular adjoints
$`\operatorname{star}(\operatorname{approximateIdentity}(\mathbb{k}, \mu, U))` also form a right
approximate identity along {name}`atBot`. -/
theorem tendsto_mul_star_approximateIdentity (f : L1GroupAlgebra 𝕜 μ) :
    Tendsto (fun U ↦ f * star (approximateIdentity 𝕜 μ U)) atBot (𝓝 f) := by
  have h := (continuous_star.tendsto (star f)).comp (tendsto_approximateIdentity_mul (star f))
  rw [star_star] at h
  refine h.congr fun U ↦ ?_
  rw [Function.comp_apply, star_mul, star_star]

/-- The image filter {lean}`Filter.map (approximateIdentity 𝕜 μ) atBot` is a two-sided approximate
unit on {lean}`L1GroupAlgebra 𝕜 μ`. -/
theorem isApproximateUnit_map_approximateIdentity :
    (Filter.map (approximateIdentity 𝕜 μ) atBot).IsApproximateUnit where
  tendsto_mul_left f := tendsto_map'_iff.2 (tendsto_mul_approximateIdentity f)
  tendsto_mul_right f := tendsto_map'_iff.2 (tendsto_approximateIdentity_mul f)
  neBot := Filter.map_neBot

/-- Every element along {lean}`Filter.map (approximateIdentity 𝕜 μ) atBot` has $`L^1` norm $`1`. -/
theorem eventually_norm_eq_one_map_approximateIdentity :
    ∀ᶠ u in Filter.map (approximateIdentity 𝕜 μ) atBot, ‖u‖ = 1 :=
  eventually_map.2 (.of_forall norm_approximateIdentity)

/-- {lean}`L1GroupAlgebra 𝕜 μ` admits a two-sided approximate unit consisting entirely of norm-one
elements. -/
theorem exists_isApproximateUnit_norm_eq_one :
    ∃ l : Filter (L1GroupAlgebra 𝕜 μ), l.IsApproximateUnit ∧ ∀ᶠ u in l, ‖u‖ = 1 :=
  ⟨Filter.map (approximateIdentity 𝕜 μ) atBot, isApproximateUnit_map_approximateIdentity,
    eventually_norm_eq_one_map_approximateIdentity⟩

/-- Left multiplication on {lean}`L1GroupAlgebra 𝕜 μ` is faithful ($`f \cdot h = g \cdot h` for all
$`h` implies $`f = g`), as required to identify double centralizers with multipliers. -/
instance instFaithfulSMul : FaithfulSMul (L1GroupAlgebra 𝕜 μ) (L1GroupAlgebra 𝕜 μ) :=
  have := (isApproximateUnit_map_approximateIdentity (𝕜 := 𝕜) (μ := μ)).neBot
  faithfulSMul_of_tendsto_mul_left
    (isApproximateUnit_map_approximateIdentity (𝕜 := 𝕜) (μ := μ)).tendsto_mul_left

/-- Right multiplication on {lean}`L1GroupAlgebra 𝕜 μ` is faithful ($`h \cdot f = h \cdot g` for all
$`h` implies $`f = g`). -/
instance instFaithfulSMulMulOpposite :
    FaithfulSMul (L1GroupAlgebra 𝕜 μ)ᵐᵒᵖ (L1GroupAlgebra 𝕜 μ) :=
  have := (isApproximateUnit_map_approximateIdentity (𝕜 := 𝕜) (μ := μ)).neBot
  faithfulSMul_mulOpposite_of_tendsto_mul_right
    (isApproximateUnit_map_approximateIdentity (𝕜 := 𝕜) (μ := μ)).tendsto_mul_right

/-! ### Characters of {name (full := TauCeti.L1GroupAlgebra)}`L1GroupAlgebra` 𝕜 μ -/

/-- Every nonzero algebraic character {lean}`χ : L1GroupAlgebra 𝕜 μ →ₙₐ[𝕜] 𝕜` tends to $`1` along
the chosen approximate identity. -/
theorem tendsto_character_approximateIdentity {χ : L1GroupAlgebra 𝕜 μ →ₙₐ[𝕜] 𝕜} (hχ : χ ≠ 0) :
    Tendsto (fun U ↦ χ (approximateIdentity 𝕜 μ U)) atBot (𝓝 1) :=
  tendsto_map'_iff.1 <|
    NonUnitalAlgHom.tendsto_one_of_isApproximateUnit isApproximateUnit_map_approximateIdentity hχ

/-- *Every nonzero algebraic character of $`L^1(G)` is bounded of operator norm $`1`.* No continuity
is assumed on {lean}`χ`. -/
theorem norm_toStrongDual_eq_one_of_ne_zero {χ : L1GroupAlgebra 𝕜 μ →ₙₐ[𝕜] 𝕜} (hχ : χ ≠ 0) :
    ‖χ.toStrongDual‖ = 1 :=
  NonUnitalAlgHom.norm_toStrongDual_eq_one_of_isApproximateUnit
    isApproximateUnit_map_approximateIdentity hχ
    (eventually_norm_eq_one_map_approximateIdentity.mono fun _ hu ↦ hu.le)

@[simp]
theorem toStrongDual_integralNonUnitalAlgHom :
    (integralNonUnitalAlgHom 𝕜 μ).toStrongDual = integralCLM 𝕜 μ := by
  ext f
  rw [NonUnitalAlgHom.coe_toStrongDual, integralNonUnitalAlgHom_apply,
    integralCLM_apply]

/-- Haar integration is a nonzero character on {lean}`L1GroupAlgebra 𝕜 μ`. -/
theorem integralNonUnitalAlgHom_ne_zero : integralNonUnitalAlgHom 𝕜 μ ≠ 0 := by
  intro h
  have h1 : integralNonUnitalAlgHom 𝕜 μ (approximateIdentity 𝕜 μ ⊤) = 0 := by simp [h]
  rw [integralNonUnitalAlgHom_approximateIdentity] at h1
  exact one_ne_zero h1

/-- Haar integration on {lean}`L1GroupAlgebra 𝕜 μ` has operator norm $`1`. -/
@[simp]
theorem norm_integralCLM : ‖integralCLM 𝕜 μ‖ = 1 := by
  rw [← toStrongDual_integralNonUnitalAlgHom]
  exact norm_toStrongDual_eq_one_of_ne_zero integralNonUnitalAlgHom_ne_zero

end RegularHaar

end TauCeti.L1GroupAlgebra
