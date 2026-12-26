/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Continuous.LeftRegular.Basic
public import TauCeti.RepresentationTheory.Multiplier.Rep
import scripts.DocRoles

set_option doc.verso true

/-!
# Quasi-regular representations as multiplier representations

Let a group $`G` act on a σ-finite measure space $`(X, \mu)` whose translates have densities
$`\rho(g, \cdot)` with respect to $`\mu`, and let $`\rho` be a pointwise multiplier cocycle,
$`\rho(gh, x) = \rho(g, x) \rho(h, g^{-1} \cdot x)` and $`\rho(1, x) = 1`. The *quasi-regular
representation* of $`G` on $`L^2(X, \mu)` is

$`(\pi(g) f)(x) = \rho(g, x)^{1/2} f(g^{-1} \cdot x)`

(Wawrzyńczyk, §2.2 (2.2.12)–(2.2.13); Vilenkin–Klimyk, §2.1.6, Examples 1–2). It is the multiplier
representation {name}`TauCeti.multiplierRep` of the multiplier $`\sqrt{\rho}`, and the square root
makes it unitary. For an invariant measure one may take $`\rho = 1`. The resulting representation is
the pullback $`(\pi(g) f)(x) = f(g^{-1} \cdot x)`; for $`G` acting on itself with a left-invariant
measure it is the left regular representation {name}`MeasureTheory.Measure.leftRegular`. These two
statements need no σ-finiteness.

## Main definitions

* {forward}`TauCeti.quasiRegularCocycle` applied to 𝕜 and ρ: the multiplier $`\sqrt{\rho}`, with
  values in $`\mathbb{k} = \mathbb{R}` or $`\mathbb{C}`.

## Main results

* {forward}`TauCeti.isMultiplierCocycle_quasiRegularCocycle_iff`: $`\sqrt{\rho}` is a multiplier
  cocycle exactly when $`\rho` is.
* {forward}`TauCeti.multiplierRep_quasiRegular_spec`: the multiplier representation of
  $`\sqrt{\rho}` realizes the quasi-regular formula and is unitary.
* {forward}`TauCeti.multiplierRep_one_eq_lpKoopman` and
  {forward}`MeasureTheory.Measure.multiplierRep_one_eq_leftRegular` identify the representation of
  the constant multiplier $`1` with the pullback representation of a measure-preserving action and
  the left regular representation, respectively.

## References

* A. Wawrzyńczyk, _Group Representations and Special Functions_, Reidel, 1984, §2.2,
  (2.2.12)–(2.2.13) and Proposition 2.2.4, pp. 108–109.
* N. Ja. Vilenkin and A. U. Klimyk, _Representation of Lie Groups and Special Functions_, Vol. 1,
  Kluwer, 1991, §2.1.6, Examples 1–2, pp. 77–78.
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal NNReal

namespace TauCeti

variable {G X 𝕜 : Type*}

section Cocycle

variable [RCLike 𝕜] {ρ : G → X → ℝ≥0}

variable (𝕜) in
/-- The multiplier $`\rho(g, x)^{1/2}` of the quasi-regular representation. -/
def quasiRegularCocycle (ρ : G → X → ℝ≥0) (g : G) (x : X) : 𝕜 :=
  ((NNReal.sqrt (ρ g x) : ℝ) : 𝕜)

/-- The value of the multiplier of the quasi-regular representation. -/
theorem quasiRegularCocycle_apply (ρ : G → X → ℝ≥0) (g : G) (x : X) :
    quasiRegularCocycle 𝕜 ρ g x = ((NNReal.sqrt (ρ g x) : ℝ) : 𝕜) :=
  (rfl)

/-- For the constant density $`1` the multiplier of the quasi-regular representation is $`1`. -/
@[simp]
theorem quasiRegularCocycle_one : quasiRegularCocycle 𝕜 (1 : G → X → ℝ≥0) = 1 := by
  funext g x
  simp [quasiRegularCocycle_apply]

/-- The squared modulus of the multiplier of the quasi-regular representation is the density. -/
@[simp]
theorem enorm_quasiRegularCocycle_sq (ρ : G → X → ℝ≥0) (g : G) (x : X) :
    ‖quasiRegularCocycle 𝕜 ρ g x‖ₑ ^ 2 = ρ g x := by
  have h : ‖quasiRegularCocycle 𝕜 ρ g x‖₊ = NNReal.sqrt (ρ g x) := by
    ext
    simp [quasiRegularCocycle_apply]
  rw [eNorm_eq_nnNorm, h, ← ENNReal.coe_pow, NNReal.sq_sqrt]

/-- The multiplier $`\sqrt{\rho}` is a multiplier cocycle exactly when {lean}`ρ` is. -/
@[simp]
theorem isMultiplierCocycle_quasiRegularCocycle_iff [Group G] [MulAction G X] :
    IsMultiplierCocycle (quasiRegularCocycle 𝕜 ρ) ↔ IsMultiplierCocycle ρ := by
  have h1 (r : ℝ) : (r : 𝕜) = 1 ↔ r = 1 := by rw [← RCLike.ofReal_one, RCLike.ofReal_inj]
  simp only [isMultiplierCocycle_def, quasiRegularCocycle_apply, ← RCLike.ofReal_mul,
    ← NNReal.coe_mul, ← NNReal.sqrt_mul, RCLike.ofReal_inj, NNReal.coe_inj,
    NNReal.sqrt.injective.eq_iff, h1, NNReal.coe_eq_one, NNReal.sqrt_eq_one]

end Cocycle

/-- *The quasi-regular representation.* Let the translations be measurable, let {lean}`μ` be a
σ-finite measure quasi-invariant with a.e.-measurable finite densities {lean}`ρ`, and let {lean}`ρ`
be a multiplier cocycle. Then {lean}`multiplierRep μ (quasiRegularCocycle 𝕜 ρ)` realizes
$`(\pi(g) f)(x) = \rho(g, x)^{1/2} f(g^{-1} \cdot x)` on $`L^2(\mu)` and is unitary. -/
theorem multiplierRep_quasiRegular_spec [RCLike 𝕜] [Group G] [MulAction G X] [MeasurableSpace X]
    [MeasurableConstSMul G X] {μ : Measure X} [SigmaFinite μ] {ρ : G → X → ℝ≥0}
    (hρ₁ : IsMultiplierCocycle ρ) (hρm : ∀ g, AEMeasurable (ρ g) μ)
    (hρ : μ.IsQuasiInvariantWith fun g x ↦ (ρ g x : ℝ≥0∞)) :
    (∀ g f, (multiplierRep μ (quasiRegularCocycle 𝕜 ρ) g f : X → 𝕜) =ᵐ[μ]
        multiplierAction (quasiRegularCocycle 𝕜 ρ) g f) ∧
      (multiplierRep μ (quasiRegularCocycle 𝕜 ρ)).IsUnitary :=
  multiplierRep_spec (isMultiplierCocycle_quasiRegularCocycle_iff.2 hρ₁)
    (fun g ↦ RCLike.continuous_ofReal.measurable.comp_aemeasurable
      (measurable_coe_nnreal_real.comp_aemeasurable
        (NNReal.continuous_sqrt.measurable.comp_aemeasurable (hρm g)))) hρ
    fun g ↦ ae_of_all _ fun x ↦ enorm_quasiRegularCocycle_sq ρ g x

/-- For a measure-preserving action the multiplier representation of the constant multiplier $`1` is
the pullback representation $`(\pi(g) f)(x) = f(g^{-1} \cdot x)` on $`L^2(\mu)`. -/
theorem multiplierRep_one_eq_lpKoopman [NormedField 𝕜] [Group G] [MulAction G X]
    [MeasurableSpace X] {μ : Measure X} (hμ : ∀ g : G, MeasurePreserving (g • ·) μ μ) :
    multiplierRep μ (1 : G → X → 𝕜) = lpKoopman 𝕜 𝕜 2 μ hμ :=
  multiplierRep_eq fun g f ↦ (coeFn_lpKoopman g f).trans (.of_eq (by funext x; simp))

/-- *The left regular representation.* For a left-invariant measure on {lean}`G` acting on itself,
the multiplier representation of the constant multiplier $`1` is the left regular representation. -/
theorem _root_.MeasureTheory.Measure.multiplierRep_one_eq_leftRegular [NormedField 𝕜] [Group G]
    [MeasurableSpace G] [MeasurableMul G] (μ : Measure G) [μ.IsMulLeftInvariant] :
    multiplierRep μ (1 : G → G → 𝕜) = μ.leftRegular 𝕜 𝕜 2 := by
  rw [μ.leftRegular_eq_lpKoopman]
  exact multiplierRep_one_eq_lpKoopman _

end TauCeti
