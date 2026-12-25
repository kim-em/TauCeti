/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Mathlib.MeasureTheory.Group.Integral
public import TauCeti.MeasureTheory.Function.Lp.BoundedContinuous
public import TauCeti.MeasureTheory.Function.Lp.CastMeasure
public import TauCeti.MeasureTheory.Function.Lp.Indicator
import scripts.DocRoles

set_option doc.verso true

/-!
# Left translation on $`L^p` of a group

Let $`\mu` be a left-invariant measure on a group $`G`. Left translation of functions,

```
(L_g f)(x) = f (g⁻¹ * x),        L_g L_h = L_(g * h),
```

preserves $`L^p` classes and norms, so it gives {forward}`MeasureTheory.Lp.leftTranslation`
$`\mu\ p\ \Bbbk`, a group homomorphism from $`G` to the $`\Bbbk`-linear isometry equivalences
of $`\operatorname{Lp}(E, p, \mu)`. It is the action of {name}`DomMulAct.mk` $`g^{-1}` from
Mathlib's {name}`DomMulAct` action on {name}`MeasureTheory.Lp`, reindexed so that it is a left
action of $`G` itself. For $`p < \infty` and a locally finite measure that is
inner regular for compact sets, such as a regular Haar measure, Mathlib's continuity of that action
makes left translation strongly continuous.

For real-valued functions, left translation is an order automorphism, preserves integrals and
fixes the constant class one of $`L^\infty`. The class of the left translate of a bounded continuous
function is the left translate of its class, so {name}`BoundedContinuousFunction.toLpTop` is
equivariant. These are the translation-invariance properties needed to compare invariant means
on bounded uniformly continuous functions with invariant means on $`L^\infty` of a Haar measure.

## Main definitions

* {forward}`MeasureTheory.Lp.leftTranslation` $`\mu\ p\ \Bbbk`: left translation $`g \mapsto L_g`
  on $`\operatorname{Lp}(E, p, \mu)`, as a group homomorphism to linear isometry equivalences.

## Main results

* {forward}`MeasureTheory.Lp.coeFn_leftTranslation`: $`L_g f` is almost everywhere
  $`x \mapsto f(g^{-1} x)`.
* {forward}`MeasureTheory.Lp.leftTranslation_le_leftTranslation_iff`: left translation is an order
  automorphism of real $`L^p`.
* {forward}`MeasureTheory.Lp.leftTranslation_one`: it fixes the constant class one in $`L^\infty`.
* {forward}`MeasureTheory.Lp.leftTranslation_linftyIndicator`: it takes the indicator class of $`s`
  in $`L^\infty` to that of $`g \cdot s`.
* {forward}`MeasureTheory.Lp.integral_leftTranslation`: left translation preserves integrals.
* {forward}`MeasureTheory.Lp.leftTranslation_star`: left translation commutes with pointwise
  {name}`star`.
* {forward}`MeasureTheory.Lp.castLpₗᵢ_leftTranslation`: transporting along an equality of measures
  commutes with left translation.
* {forward}`MeasureTheory.Lp.continuous_leftTranslation_apply`: for $`p < \infty`,
  $`g \mapsto L_g f` is continuous.
* {forward}`MeasureTheory.Lp.tendsto_leftTranslation_apply_nhds_one`: for $`p < \infty`,
  $`L_g f \to f` as $`g \to 1`.
* {forward}`MeasureTheory.MemLp.tendsto_eLpNorm_comp_mul_left_sub`: for $`1 \le p < \infty`, the
  left translation increments $`\|f(g\,\cdot) - f\|_p` of an $`L^p` function tend to $`0` as
  $`g \to 1`.
* {forward}`MeasureTheory.Integrable.tendsto_integral_norm_comp_inv_mul_sub`: the case $`p = 1`, as
  $`\int \|f(g^{-1}\,\cdot) - f\| \to 0` as $`g \to 1` for an integrable function.
* {forward}`MeasureTheory.Lp.leftTranslation_toLpTop`: the class in $`L^\infty` of a bounded
  continuous function commutes with left translation.
-/

public section

noncomputable section

open Filter
open scoped ENNReal BoundedContinuousFunction

namespace MeasureTheory.Lp

variable {G E : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G] (μ : Measure G)
  [μ.IsMulLeftInvariant] [NormedAddCommGroup E] (p : ℝ≥0∞) [Fact (1 ≤ p)]
  (𝕜 : Type*) [NormedRing 𝕜] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]

/-- Left translation $`g \mapsto L_g` on {lean}`Lp E p μ` for a left-invariant measure {lean}`μ`,
where $`(L_g(f))(x) = f(g^{-1} \cdot x)`, as a group homomorphism to linear isometry equivalences.
-/
def leftTranslation : G →* (Lp E p μ ≃ₗᵢ[𝕜] Lp E p μ) where
  toFun g :=
    { toLinearEquiv := DistribMulAction.toLinearEquiv 𝕜 (Lp E p μ) (DomMulAct.mk g⁻¹)
      norm_map' := DomMulAct.norm_smul_Lp _ }
  map_one' := by
    ext f : 1
    simp [DomMulAct.mk_one]
  map_mul' g h := by
    ext f : 1
    simp only [mul_inv_rev, DomMulAct.mk_mul, DomMulAct.mk_inv, LinearIsometryEquiv.coe_mk,
      DistribMulAction.toLinearEquiv_apply, LinearIsometryEquiv.coe_mul, Function.comp_apply,
      smul_smul]

variable {μ p 𝕜}

/-- Left translation by {lean}`g` is the {name}`DomMulAct` action of $`g^{-1}`. -/
theorem leftTranslation_apply (g : G) (f : Lp E p μ) :
    leftTranslation μ p 𝕜 g f = DomMulAct.mk g⁻¹ • f :=
  (rfl)

/-- The left translate $`L_g f` is almost everywhere the function $`x \mapsto f(g^{-1} x)`. -/
theorem coeFn_leftTranslation (g : G) (f : Lp E p μ) :
    leftTranslation μ p 𝕜 g f =ᵐ[μ] fun x => f (g⁻¹ * x) := by
  rw [leftTranslation_apply]
  exact DomMulAct.smul_Lp_ae_eq _ f

/-- The inverse of left translation by {lean}`g` is left translation by $`g^{-1}`. -/
@[simp]
theorem leftTranslation_symm (g : G) :
    (leftTranslation μ p 𝕜 g).symm = leftTranslation μ p 𝕜 (E := E) g⁻¹ := by
  rw [map_inv, LinearIsometryEquiv.inv_def]

/-- Left translation is monotone on real $`L^p`. -/
theorem leftTranslation_mono (g : G) {f f' : Lp ℝ p μ} (h : f ≤ f') :
    leftTranslation μ p ℝ g f ≤ leftTranslation μ p ℝ g f' := by
  rw [← coeFn_le] at h ⊢
  filter_upwards [coeFn_leftTranslation (𝕜 := ℝ) g f, coeFn_leftTranslation (𝕜 := ℝ) g f',
    (measurePreserving_mul_left μ g⁻¹).quasiMeasurePreserving.ae h] with x hx hx' hle
  exact hx ▸ hx' ▸ hle

/-- Left translation is an order automorphism of real $`L^p`. -/
@[simp]
theorem leftTranslation_le_leftTranslation_iff {g : G} {f f' : Lp ℝ p μ} :
    leftTranslation μ p ℝ g f ≤ leftTranslation μ p ℝ g f' ↔ f ≤ f' := by
  refine ⟨fun h => ?_, leftTranslation_mono g⟩
  simpa [← leftTranslation_symm] using leftTranslation_mono (μ := μ) g⁻¹ h

/-- Left translation fixes the constant class one of $`L^\infty`. -/
@[simp]
theorem leftTranslation_one (g : G) : leftTranslation μ ∞ ℝ g (1 : Lp ℝ ∞ μ) = 1 := by
  refine ext ?_
  filter_upwards [coeFn_leftTranslation (𝕜 := ℝ) g (1 : Lp ℝ ∞ μ), coeFn_one (E := ℝ) (μ := μ),
    (measurePreserving_mul_left μ g⁻¹).quasiMeasurePreserving.ae (coeFn_one (E := ℝ) (μ := μ))]
    with x hx h1 h1'
  rw [hx, h1, h1', Pi.one_apply, Pi.one_apply]

/-- Left translation preserves the integral of an $`L^p` class, since {lean}`μ` is left invariant.
-/
@[simp]
theorem integral_leftTranslation [NormedSpace ℝ E] (g : G) (f : Lp E p μ) :
    ∫ x, leftTranslation μ p 𝕜 g f x ∂μ = ∫ x, f x ∂μ := by
  rw [integral_congr_ae (coeFn_leftTranslation g f), integral_mul_left_eq_self]

/-- Left translation commutes with pointwise {name}`star` on $`L^p`. -/
theorem leftTranslation_star [StarAddMonoid E] [NormedStarGroup E] (g : G) (f : Lp E p μ) :
    leftTranslation μ p 𝕜 g (star f) = star (leftTranslation μ p 𝕜 g f) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_leftTranslation (𝕜 := 𝕜) g (star f),
    (measurePreserving_mul_left μ g⁻¹).quasiMeasurePreserving.ae (coeFn_star f),
    coeFn_star (leftTranslation μ p 𝕜 g f),
    coeFn_leftTranslation (𝕜 := 𝕜) g f] with x h₁ h₂ h₃ h₄
  rw [h₁, h₂, Pi.star_apply, h₃, Pi.star_apply, h₄]

/-- Transporting along an equality of measures commutes with left translation on $`L^p`. -/
theorem castLpₗᵢ_leftTranslation {ν : Measure G} [ν.IsMulLeftInvariant] (heq : μ = ν) (g : G)
    (f : Lp E p μ) :
    TauCeti.castLpₗᵢ (𝕜 := 𝕜) heq (leftTranslation μ p 𝕜 g f) =
      leftTranslation ν p 𝕜 g (TauCeti.castLpₗᵢ (𝕜 := 𝕜) heq f) := by
  subst heq
  simp

/-- The class in $`L^\infty` of the left translate $`x \mapsto f(g^{-1} x)` of a bounded continuous
function is the left translate of its class. -/
theorem leftTranslation_toLpTop [TopologicalSpace G] [IsTopologicalGroup G] [BorelSpace G]
    [SecondCountableTopologyEither G E] (g : G) (f : G →ᵇ E) :
    leftTranslation μ ∞ 𝕜 g (BoundedContinuousFunction.toLpTop μ 𝕜 f) =
      BoundedContinuousFunction.toLpTop μ 𝕜 (f.compContinuous (ContinuousMap.mulLeft g⁻¹)) := by
  refine ext ?_
  filter_upwards [coeFn_leftTranslation (𝕜 := 𝕜) g (BoundedContinuousFunction.toLpTop μ 𝕜 f),
    BoundedContinuousFunction.coeFn_toLpTop μ (𝕜 := 𝕜)
      (f.compContinuous (ContinuousMap.mulLeft g⁻¹)),
    (measurePreserving_mul_left μ g⁻¹).quasiMeasurePreserving.ae
      (BoundedContinuousFunction.coeFn_toLpTop μ (𝕜 := 𝕜) f)] with x hx hc hf
  simp [hx, hc, hf]

/-- For $`p < \infty`, left translation on $`L^p` is strongly continuous: $`g \mapsto L_g f` is
continuous for every {lean}`f`, when {lean}`μ` is locally finite and inner regular for compact sets,
as a regular Haar measure is. -/
theorem continuous_leftTranslation_apply [TopologicalSpace G] [IsTopologicalGroup G]
    [BorelSpace G] [IsLocallyFiniteMeasure μ] [μ.InnerRegularCompactLTTop] (hp : p ≠ ∞)
    (f : Lp E p μ) : Continuous fun g ↦ leftTranslation μ p 𝕜 g f := by
  have : Fact (p ≠ ∞) := ⟨hp⟩
  simp_rw [leftTranslation_apply]
  exact (DomMulAct.continuous_mk.comp continuous_inv).smul continuous_const

open Topology in
/-- For $`p < \infty`, the left translates $`L_g f` tend to {lean}`f` in $`L^p` as $`g \to 1`. -/
theorem tendsto_leftTranslation_apply_nhds_one [TopologicalSpace G] [IsTopologicalGroup G]
    [BorelSpace G] [IsLocallyFiniteMeasure μ] [μ.InnerRegularCompactLTTop] (hp : p ≠ ∞)
    (f : Lp E p μ) : Tendsto (fun g : G => leftTranslation μ p 𝕜 g f) (𝓝 1) (𝓝 f) := by
  simpa only [map_one, LinearIsometryEquiv.coe_one, id_eq]
    using (continuous_leftTranslation_apply (𝕜 := 𝕜) hp f).tendsto 1

open Topology in
/-- The left translates of an $`L^p` function converge to it in $`L^p` for $`1 \le p < \infty`:
$`\|f(g\,\cdot) - f\|_p \to 0` as $`g \to 1`, for a left-invariant measure that is locally finite
and inner regular for compact sets, such as a regular left Haar measure. The counterpart for right
translates is
{name (scope := "TauCeti.MeasureTheory.Function.Lp.RightTranslation")}`MeasureTheory.MemLp.tendsto_eLpNorm_comp_mul_right_sub_of_regular`.
-/
theorem _root_.MeasureTheory.MemLp.tendsto_eLpNorm_comp_mul_left_sub [TopologicalSpace G]
    [IsTopologicalGroup G] [BorelSpace G] [IsLocallyFiniteMeasure μ] [μ.InnerRegularCompactLTTop]
    {f : G → E} (hf : MemLp f p μ) (hp : p ≠ ∞) :
    Tendsto (fun g => eLpNorm (fun x => f (g * x) - f x) p μ) (𝓝 1) (𝓝 0) := by
  have : Fact (p ≠ ∞) := ⟨hp⟩
  -- `Lp.leftTranslation` acts by isometries linear over a ring of scalars; `ℤ` acts on any `E`.
  let : IsBoundedSMul ℤ E := .of_norm_smul_le norm_zsmul_le
  have hinv : Tendsto (fun g : G => g⁻¹) (𝓝 1) (𝓝 1) := by
    simpa using (continuous_inv (G := G)).tendsto 1
  -- `f (g * ·)` represents the left translate `L_{g⁻¹} f`, which tends to `f` as `g → 1`.
  refine ((tendsto_Lp_iff_tendsto_eLpNorm _ f hf).1
    ((tendsto_leftTranslation_apply_nhds_one (𝕜 := ℤ) hp (hf.toLp f)).comp hinv)).congr
    fun g => eLpNorm_congr_ae ?_
  filter_upwards [coeFn_leftTranslation (𝕜 := ℤ) g⁻¹ (hf.toLp f),
    (measurePreserving_mul_left μ g).quasiMeasurePreserving.ae hf.coeFn_toLp] with x h₁ h₂
  simp only [Pi.sub_apply, Function.comp_apply]
  rw [h₁, inv_inv, h₂]

open Topology in
/-- *Continuity of left translation in $`L^1`*: the left translates of an integrable function
converge to it, $`\int \|f(g^{-1}\,\cdot) - f\| \to 0` as $`g \to 1`, for a left-invariant measure
that is locally finite and inner regular for compact sets, such as a regular left Haar measure. -/
theorem _root_.MeasureTheory.Integrable.tendsto_integral_norm_comp_inv_mul_sub
    [TopologicalSpace G] [IsTopologicalGroup G] [BorelSpace G] [IsLocallyFiniteMeasure μ]
    [μ.InnerRegularCompactLTTop] {f : G → E} (hf : Integrable f μ) :
    Tendsto (fun g => ∫ x, ‖f (g⁻¹ * x) - f x‖ ∂μ) (𝓝 1) (𝓝 0) := by
  have hinv : Tendsto (fun g : G => g⁻¹) (𝓝 1) (𝓝 1) := by
    simpa using (continuous_inv (G := G)).tendsto 1
  have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    (((memLp_one_iff_integrable.2 hf).tendsto_eLpNorm_comp_mul_left_sub
      ENNReal.one_ne_top).comp hinv)
  rw [ENNReal.toReal_zero] at h
  refine h.congr fun g => ?_
  have hm : AEStronglyMeasurable (fun x => f (g⁻¹ * x) - f x) μ :=
    ((hf.comp_mul_left g⁻¹).sub hf).aestronglyMeasurable
  simp only [Function.comp_apply]
  rw [eLpNorm_one_eq_lintegral_eNorm hm, ← integral_norm_eq_lintegral_eNorm hm]

end MeasureTheory.Lp

namespace MeasureTheory.Lp

open TauCeti
open scoped Pointwise

/-- Left translation by {lean}`g` of the indicator of {lean}`s` in $`L^\infty` is the indicator of
$`g \cdot s`. -/
@[simp]
theorem leftTranslation_linftyIndicator {G E 𝕜 : Type*} [Group G]
    [MeasurableSpace G] [MeasurableMul G] {ν : Measure G} [ν.IsMulLeftInvariant]
    [NormedAddCommGroup E] [One E] [NormedRing 𝕜] [Module 𝕜 E] [IsBoundedSMul 𝕜 E] (g : G)
    {s : Set G} (hs : MeasurableSet s) :
    Lp.leftTranslation ν ∞ 𝕜 g (linftyIndicator ν E s hs) =
      linftyIndicator ν E (g • s) (hs.const_smul g) := by
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_leftTranslation (𝕜 := 𝕜) g (linftyIndicator ν E s hs),
    (measurePreserving_mul_left ν g⁻¹).quasiMeasurePreserving.ae
      (coeFn_linftyIndicator (R := E) hs),
    coeFn_linftyIndicator (μ := ν) (R := E) (hs.const_smul g)] with x h h' hg
  rw [h, h', hg]
  by_cases hx : g⁻¹ * x ∈ s <;> simp [hx, Set.mem_smul_set_iff_inv_smul_mem]

end MeasureTheory.Lp
