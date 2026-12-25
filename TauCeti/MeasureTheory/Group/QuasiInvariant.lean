/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Action
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import TauCeti.MeasureTheory.Measure.WithDensity
import scripts.DocRoles

set_option doc.verso true

/-!
# Quasi-invariant measures and the Radon–Nikodym cocycle

Let a group $`G` act measurably on a measurable space $`X`. A measure $`\mu` on $`X` is
*quasi-invariant with density* $`\rho : G \to X \to \mathbb{R}\ge0\infty` when every translate of
$`\mu` has density $`\rho g` with respect to $`\mu`:

the image of $`\mu` under $`x \mapsto g \cdot x` is $`\mu` with density $`\rho(g)`.

This is the setting of multiplier representations $`(T(g) f)(x) = \alpha(g, x) f(g^{-1} \cdot x)` on
$`L^2(X, \mu)`: the change of variables $`x = g \cdot y` turns their unitarity into the condition
$`|\alpha(g, x)|^2 = \rho(g, x)`. The densities of a quasi-invariant measure are not arbitrary. For
σ-finite $`\mu` they form a cocycle almost everywhere,

$`\rho(gh, x) = \rho(g, x) \rho(h, g^{-1} \cdot x)` for $`\mu`-almost every $`x`

(Wawrzyńczyk, Proposition 1.7.2), the same identity as for multiplier cocycles. Consequently
$`\rho(1, \cdot) = 1` and $`0 < \rho(g, \cdot) < \infty` almost everywhere, and $`\mu` and its
translates are mutually absolutely continuous. Conversely, a σ-finite measure whose translates are
all absolutely continuous with respect to it is quasi-invariant, with the Radon–Nikodym derivatives
as densities, and these densities are unique almost everywhere.

## Main definitions

* {forward_lean}`MeasureTheory.Measure.IsQuasiInvariantWith μ ρ`: the image of $`\mu` under
  $`x \mapsto g \cdot x` is $`\mu` with density $`\rho(g)` for every $`g`.

## Main results

* {forward}`MeasureTheory.Measure.IsQuasiInvariantWith.cocycle`: the *Radon–Nikodym cocycle*
  identity $`\rho(gh, x) = \rho(g, x) \rho(h, g^{-1} \cdot x)` almost everywhere.
* {forward}`MeasureTheory.Measure.IsQuasiInvariantWith.ae_eq_one`,
  {forward}`MeasureTheory.Measure.IsQuasiInvariantWith.ae_pos`,
  {forward}`MeasureTheory.Measure.IsQuasiInvariantWith.ae_lt_top`: $`\rho(1, \cdot) = 1` and
  $`0 < \rho(g, \cdot) < \infty` almost everywhere.
* {forward}`MeasureTheory.Measure.IsQuasiInvariantWith.quasiMeasurePreserving_smul`,
  {forward}`MeasureTheory.Measure.IsQuasiInvariantWith.absolutelyContinuous_map_smul`: $`\mu` and
  $`\operatorname{map}(g \cdot \cdot, \mu)` are mutually absolutely continuous.
* {forward}`MeasureTheory.Measure.IsQuasiInvariantWith.lintegral_comp_smul`: the change of variables
  $`\int^{-} f(g \cdot x)\, d\mu(x) = \int^{-} \rho(g, x) f(x)\, d\mu(x)`.
* {forward}`MeasureTheory.Measure.IsQuasiInvariantWith.integral_comp_smul`: the analogous change of
  variables for the Bochner integral.
* {forward}`MeasureTheory.Measure.IsQuasiInvariantWith.ae_eq_rnDeriv`: the density $`\rho g` is the
  Radon–Nikodym derivative of $`\operatorname{map}(g \cdot \cdot, \mu)` with respect to $`\mu`.
* {forward}`MeasureTheory.Measure.exists_isQuasiInvariantWith_iff`: a σ-finite measure is
  quasi-invariant with measurable densities exactly when every $`g \cdot \cdot` is
  quasi-measure-preserving.
* {forward}`MeasureTheory.Measure.isQuasiInvariantWith_one_iff`: the density $`1` describes exactly
  the invariant measures; for instance a left Haar measure of $`G` acting on itself.
* {forward}`MeasureTheory.Measure.isQuasiInvariantWith_withDensity`: an invariant measure weighted
  by an almost everywhere positive and finite $`w` is quasi-invariant with density
  $`w(g^{-1} \cdot x) / w(x)`.

## References

* A. Wawrzyńczyk, _Group Representations and Special Functions_, Reidel, 1984, §1.7,
  (1.7.1)–(1.7.3) and Propositions 1.7.1–1.7.2, pp. 85–86.
* N. Ja. Vilenkin and A. U. Klimyk, _Representation of Lie Groups and Special Functions_, Vol. 1,
  Kluwer, 1991, §1.2.6, pp. 62–64.

The predicate {forward (full := MeasureTheory.Measure.IsQuasiInvariantWith)}`IsQuasiInvariantWith`
and the statement of its cocycle identity follow the names and statements of lean-SFVK
({url}`https://github.com/bjbraams/lean-SFVK`, Apache-2.0),
[SFVKMathlib/MeasureTheory/Group/Multiplier.lean](https://github.com/bjbraams/lean-SFVK/blob/main/SFVKMathlib/MeasureTheory/Group/Multiplier.lean);
the proofs here are written independently.
-/

public section

open scoped ENNReal

namespace MeasureTheory.Measure

variable {G X : Type*} [MeasurableSpace X]

section SMul

variable [SMul G X] {μ : Measure X} {ρ ρ' : G → X → ℝ≥0∞}

/-- The measure {lean}`μ` is *quasi-invariant with density* {lean}`ρ`: every translate
$`\operatorname{map}(g \cdot \cdot, \mu)` of {lean}`μ` has density $`\rho g` with respect to
{lean}`μ`. -/
def IsQuasiInvariantWith (μ : Measure X) (ρ : G → X → ℝ≥0∞) : Prop :=
  ∀ g : G, μ.map (g • ·) = μ.withDensity (ρ g)

/-- Quasi-invariance with density {lean}`ρ`, unfolded: each translate
$`\operatorname{map}(g \cdot \cdot, \mu)` is {name}`MeasureTheory.Measure.withDensity` applied to
{lean}`μ` and {lean}`ρ` at $`g`. -/
theorem isQuasiInvariantWith_iff :
    μ.IsQuasiInvariantWith ρ ↔ ∀ g : G, μ.map (g • ·) = μ.withDensity (ρ g) :=
  Iff.rfl

/-- The translate of a quasi-invariant measure by {lean}`g` has density {lean}`ρ g`. -/
theorem IsQuasiInvariantWith.map_smul (hρ : μ.IsQuasiInvariantWith ρ) (g : G) :
    μ.map (g • ·) = μ.withDensity (ρ g) :=
  isQuasiInvariantWith_iff.1 hρ g

/-- Densities of a quasi-invariant measure may be changed on null sets. -/
theorem IsQuasiInvariantWith.congr (hρ : μ.IsQuasiInvariantWith ρ)
    (h : ∀ g, ρ g =ᵐ[μ] ρ' g) : μ.IsQuasiInvariantWith ρ' :=
  isQuasiInvariantWith_iff.2 fun g ↦ (hρ.map_smul g).trans (withDensity_congr_ae (h g))

/-- The densities of a quasi-invariant σ-finite measure are unique almost everywhere. -/
theorem IsQuasiInvariantWith.ae_eq [SigmaFinite μ] (hρ : μ.IsQuasiInvariantWith ρ)
    (hρ' : μ.IsQuasiInvariantWith ρ') {g : G} (hρm : AEMeasurable (ρ g) μ)
    (hρm' : AEMeasurable (ρ' g) μ) : ρ g =ᵐ[μ] ρ' g :=
  (withDensity_eq_iff_of_sigmaFinite hρm hρm').1 ((hρ.map_smul g).symm.trans (hρ'.map_smul g))

/-- The density {lean}`ρ g` is the Radon–Nikodym derivative of the translate
{lean}`Measure.map (g • ·) μ` with respect to {lean}`μ`. -/
theorem IsQuasiInvariantWith.ae_eq_rnDeriv [SigmaFinite μ] (hρ : μ.IsQuasiInvariantWith ρ)
    {g : G} (hρm : AEMeasurable (ρ g) μ) : ρ g =ᵐ[μ] (μ.map (g • ·)).rnDeriv μ := by
  rw [hρ.map_smul g]
  exact (rnDeriv_withDensity₀ μ hρm).symm

/-- The translates of a quasi-invariant measure are absolutely continuous with respect to it. -/
theorem IsQuasiInvariantWith.map_smul_absolutelyContinuous (hρ : μ.IsQuasiInvariantWith ρ)
    (g : G) : μ.map (g • ·) ≪ μ := by
  rw [hρ.map_smul g]
  exact withDensity_absolutelyContinuous μ (ρ g)

/-- For a quasi-invariant measure every translation $`g \cdot \cdot` is quasi-measure-preserving. -/
theorem IsQuasiInvariantWith.quasiMeasurePreserving_smul [MeasurableConstSMul G X]
    (hρ : μ.IsQuasiInvariantWith ρ) (g : G) : QuasiMeasurePreserving (g • ·) μ μ :=
  ⟨(measurable_const_smul g).aemeasurable, hρ.map_smul_absolutelyContinuous g⟩

/-- The measure of the preimage of a measurable set {lean}`s` under $`g \cdot \cdot` is the integral
of the density {lean}`ρ g` over {lean}`s`. -/
theorem IsQuasiInvariantWith.measure_preimage_smul [MeasurableConstSMul G X]
    (hρ : μ.IsQuasiInvariantWith ρ) (g : G) {s : Set X} (hs : MeasurableSet s) :
    μ ((g • ·) ⁻¹' s) = ∫⁻ x in s, ρ g x ∂μ := by
  rw [← withDensity_apply _ hs, ← hρ.map_smul g, map_apply (measurable_const_smul g) hs]

end SMul

section Group

variable [Group G] [MulAction G X] [MeasurableConstSMul G X] {μ : Measure X}
  {ρ : G → X → ℝ≥0∞}

/-- Translating the measure weighted by {lean}`ρ g` back by $`g^{-1}` recovers the original measure.
-/
theorem IsQuasiInvariantWith.map_withDensity_smul_inv (hρ : μ.IsQuasiInvariantWith ρ) (g : G) :
    (μ.withDensity (ρ g)).map (MeasurableEquiv.smul g⁻¹) = μ := by
  rw [← hρ.map_smul g, ← MeasurableEquiv.smul_apply, ← MeasurableEquiv.symm_smul,
    MeasurableEquiv.map_symm_map]

/-- *Change of variables* for a quasi-invariant measure:
$`\int^{-} f(g \cdot x)\, d\mu(x) = \int^{-} \rho(g, x) f(x)\, d\mu(x)`. -/
theorem IsQuasiInvariantWith.lintegral_comp_smul (hρ : μ.IsQuasiInvariantWith ρ) {g : G}
    (hρm : AEMeasurable (ρ g) μ) {f : X → ℝ≥0∞} (hf : AEMeasurable f μ) :
    ∫⁻ x, f (g • x) ∂μ = ∫⁻ x, ρ g x * f x ∂μ := by
  calc ∫⁻ x, f (g • x) ∂μ = ∫⁻ x, f x ∂μ.map (MeasurableEquiv.smul g) := by
        rw [lintegral_map_equiv]
        simp only [MeasurableEquiv.smul_apply]
    _ = ∫⁻ x, f x ∂μ.withDensity (ρ g) := by rw [MeasurableEquiv.smul_apply, hρ.map_smul g]
    _ = ∫⁻ x, ρ g x * f x ∂μ := lintegral_withDensity_eq_lintegral_mul₀ hρm hf

/-- *Change of variables* for the Bochner integral under a quasi-invariant measure:
$`\int f(g \cdot x)\, d\mu(x) = \int \operatorname{toReal}(\rho(g, x)) \cdot f(x)\, d\mu(x)`. -/
theorem IsQuasiInvariantWith.integral_comp_smul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (hρ : μ.IsQuasiInvariantWith ρ) {g : G}
    (hρm : AEMeasurable (ρ g) μ) (hρ_top : ∀ᵐ x ∂μ, ρ g x < ∞) (f : X → E) :
    ∫ x, f (g • x) ∂μ = ∫ x, (ρ g x).toReal • f x ∂μ := by
  have hmap := (MeasurableEquiv.smul g).measurableEmbedding.integral_map (μ := μ) f
  simp only [MeasurableEquiv.smul_apply] at hmap
  rw [← hmap, hρ.map_smul g, integral_withDensity_eq_integral_toReal_smul₀ hρm hρ_top]

/-- *Radon–Nikodym cocycle.* The densities of a quasi-invariant σ-finite measure satisfy
$`\rho(gh, x) = \rho(g, x) \rho(h, g^{-1} \cdot x)` for {lean}`μ`-almost every $`x`. -/
theorem IsQuasiInvariantWith.cocycle [SigmaFinite μ] (hρ : μ.IsQuasiInvariantWith ρ)
    (hρm : ∀ g, AEMeasurable (ρ g) μ) (g h : G) :
    ∀ᵐ x ∂μ, ρ (g * h) x = ρ g x * ρ h (g⁻¹ • x) := by
  have hm : AEMeasurable (fun x ↦ ρ h (g⁻¹ • x)) μ :=
    (hρm h).comp_quasiMeasurePreserving (hρ.quasiMeasurePreserving_smul g⁻¹)
  refine (withDensity_eq_iff_of_sigmaFinite (hρm _) ((hρm g).mul hm)).1 ?_
  -- Translate by `h` and then by `g`, moving the density `ρ h` along the second translation.
  calc μ.withDensity (ρ (g * h))
      = (μ.map (h • ·)).map (MeasurableEquiv.smul g) := by
        rw [← hρ.map_smul, map_map (MeasurableEquiv.smul g).measurable
          (measurable_const_smul h)]
        congr 1
        ext x
        simp [mul_smul]
    _ = (μ.withDensity (ρ g)).withDensity fun x ↦ ρ h (g⁻¹ • x) := by
        rw [hρ.map_smul h, MeasurableEquiv.map_withDensity, MeasurableEquiv.symm_smul]
        simp only [MeasurableEquiv.smul_apply]
        rw [hρ.map_smul g]
    _ = μ.withDensity fun x ↦ ρ g x * ρ h (g⁻¹ • x) := (withDensity_mul₀ (hρm g) hm).symm

omit [MeasurableConstSMul G X] in
/-- The density of the identity is $`1` almost everywhere. -/
theorem IsQuasiInvariantWith.ae_eq_one [SigmaFinite μ] (hρ : μ.IsQuasiInvariantWith ρ)
    (hρm : AEMeasurable (ρ 1) μ) : ρ 1 =ᵐ[μ] 1 := by
  refine (withDensity_eq_iff_of_sigmaFinite hρm measurable_one.aemeasurable).1 ?_
  rw [← hρ.map_smul, withDensity_one]
  simp

/-- The densities of {lean}`g` and $`g^{-1}` are reciprocal:
$`\rho(g, x) \rho(g^{-1}, g^{-1} \cdot x) = 1` almost everywhere. -/
theorem IsQuasiInvariantWith.ae_mul_inv_smul_eq_one [SigmaFinite μ]
    (hρ : μ.IsQuasiInvariantWith ρ) (hρm : ∀ g, AEMeasurable (ρ g) μ) (g : G) :
    ∀ᵐ x ∂μ, ρ g x * ρ g⁻¹ (g⁻¹ • x) = 1 := by
  filter_upwards [hρ.cocycle hρm g g⁻¹, hρ.ae_eq_one (hρm 1)] with x hx h₁
  rw [← hx, mul_inv_cancel, h₁, Pi.one_apply]

/-- The densities of a quasi-invariant σ-finite measure are positive almost everywhere. -/
theorem IsQuasiInvariantWith.ae_pos [SigmaFinite μ] (hρ : μ.IsQuasiInvariantWith ρ)
    (hρm : ∀ g, AEMeasurable (ρ g) μ) (g : G) : ∀ᵐ x ∂μ, 0 < ρ g x := by
  filter_upwards [hρ.ae_mul_inv_smul_eq_one hρm g] with x hx
  exact pos_iff_ne_zero.2 (left_ne_zero_of_mul_eq_one hx)

/-- The densities of a quasi-invariant σ-finite measure are finite almost everywhere. -/
theorem IsQuasiInvariantWith.ae_lt_top [SigmaFinite μ] (hρ : μ.IsQuasiInvariantWith ρ)
    (hρm : ∀ g, AEMeasurable (ρ g) μ) (g : G) : ∀ᵐ x ∂μ, ρ g x < ∞ := by
  filter_upwards [hρ.ae_mul_inv_smul_eq_one hρm g] with x hx
  refine lt_top_iff_ne_top.2 fun htop ↦ ?_
  rw [htop, ENNReal.top_mul (right_ne_zero_of_mul_eq_one hx)] at hx
  exact ENNReal.top_ne_one hx

/-- A quasi-invariant σ-finite measure is absolutely continuous with respect to each of its
translates; with
{name (full := MeasureTheory.Measure.IsQuasiInvariantWith.map_smul_absolutelyContinuous)}`map_smul_absolutelyContinuous`,
{lean}`μ` and {lean}`Measure.map (g • ·) μ` are mutually absolutely continuous. -/
theorem IsQuasiInvariantWith.absolutelyContinuous_map_smul [SigmaFinite μ]
    (hρ : μ.IsQuasiInvariantWith ρ) (hρm : ∀ g, AEMeasurable (ρ g) μ) (g : G) :
    μ ≪ μ.map (g • ·) := by
  rw [hρ.map_smul g]
  exact withDensity_absolutelyContinuous' (hρm g) ((hρ.ae_pos hρm g).mono fun _ hx ↦ hx.ne')

/-- A σ-finite measure whose translates are absolutely continuous with respect to it is
quasi-invariant, with the Radon–Nikodym derivatives as densities. -/
theorem isQuasiInvariantWith_rnDeriv [SigmaFinite μ] (h : ∀ g : G, μ.map (g • ·) ≪ μ) :
    μ.IsQuasiInvariantWith fun g : G ↦ (μ.map (g • ·)).rnDeriv μ :=
  isQuasiInvariantWith_iff.2 fun g ↦ by
    have : SigmaFinite (μ.map (g • ·)) := (MeasurableEquiv.smul g).sigmaFinite_map
    exact (withDensity_rnDeriv_eq _ _ (h g)).symm

/-- A σ-finite measure is quasi-invariant with measurable densities exactly when every
translation $`g \cdot \cdot` is quasi-measure-preserving. -/
theorem exists_isQuasiInvariantWith_iff [SigmaFinite μ] :
    (∃ ρ : G → X → ℝ≥0∞, (∀ g, Measurable (ρ g)) ∧ μ.IsQuasiInvariantWith ρ) ↔
      ∀ g : G, QuasiMeasurePreserving (g • ·) μ μ :=
  ⟨fun ⟨_, _, hρ⟩ ↦ hρ.quasiMeasurePreserving_smul, fun h ↦ ⟨_, fun _ ↦ measurable_rnDeriv _ _,
    isQuasiInvariantWith_rnDeriv fun g ↦ (h g).absolutelyContinuous⟩⟩

/-- The constant density $`1` describes exactly the invariant measures. -/
theorem isQuasiInvariantWith_one_iff :
    μ.IsQuasiInvariantWith (1 : G → X → ℝ≥0∞) ↔ SMulInvariantMeasure G X μ := by
  simp only [isQuasiInvariantWith_iff, Pi.one_apply, withDensity_one]
  exact ((smulInvariantMeasure_tfae G μ).out 1 6).symm

/-- An invariant measure is quasi-invariant with density $`1`. This applies to a left Haar measure
of a group acting on itself by left multiplication. -/
theorem isQuasiInvariantWith_one [SMulInvariantMeasure G X μ] :
    μ.IsQuasiInvariantWith (1 : G → X → ℝ≥0∞) :=
  isQuasiInvariantWith_one_iff.2 ‹_›

/-- *A reweighted invariant measure is quasi-invariant.* If {lean}`ν` is invariant and the weight
{lean}`w` is almost everywhere positive and finite, then {lean}`ν.withDensity w` is quasi-invariant
with density $`\rho(g, x) = w(g^{-1} \cdot x) / w(x)`. -/
theorem isQuasiInvariantWith_withDensity {ν : Measure X} [SMulInvariantMeasure G X ν]
    {w : X → ℝ≥0∞} (hw : AEMeasurable w ν) (hw₀ : ∀ᵐ x ∂ν, w x ≠ 0)
    (hw_top : ∀ᵐ x ∂ν, w x ≠ ∞) :
    (ν.withDensity w).IsQuasiInvariantWith fun (g : G) x ↦ w (g⁻¹ • x) / w x := by
  refine isQuasiInvariantWith_iff.2 fun g ↦ ?_
  -- Both sides are `ν` weighted by `x ↦ w (g⁻¹ • x)`: the left by invariance of `ν`, the right
  -- because the weights `w` and `w (g⁻¹ • ·) / w` multiply to it where `0 < w < ∞`.
  have hl : (ν.withDensity w).map (g • ·) = ν.withDensity fun x ↦ w (g⁻¹ • x) := by
    rw [← MeasurableEquiv.smul_apply, MeasurableEquiv.map_withDensity, MeasurableEquiv.symm_smul,
      MeasurableEquiv.smul_apply, MeasureTheory.map_smul]
    simp only [MeasurableEquiv.smul_apply]
  rw [hl]
  ext s hs
  rw [withDensity_apply _ hs, withDensity_apply _ hs, restrict_withDensity hs,
    lintegral_withDensity_eq_lintegral_mul_non_measurable₀ _ hw.restrict
      (ae_restrict_of_ae (hw_top.mono fun _ hx ↦ lt_top_iff_ne_top.2 hx))]
  refine lintegral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [hw₀, hw_top] with x hx₀ hx_top
  rw [Pi.mul_apply, mul_comm, ENNReal.div_mul_cancel hx₀ hx_top]

end Group

end MeasureTheory.Measure
