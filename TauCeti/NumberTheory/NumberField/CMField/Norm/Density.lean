/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.SelfAdjointFiniteAdele.Basic
public import TauCeti.NumberTheory.NumberField.Global.Adeles.StandardFiniteAdeleHaar
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.NumberTheory.NumberField.Countable
import scripts.DocRoles

set_option doc.verso true

/-!
# The density of a function on the finite adeles at a norm

Let $`E` be a CM field with finite adeles $`\mathbb{A}_f`, standard finite character $`\psi_f`
({name}`TauCeti.GlobalNumberFields.finiteAdeleAddChar`) and self-adjoint finite adeles
$`\mathbb{A}_f^+`, carrying the Haar measure {name}`TauCeti.selfAdjointFiniteAdeleHaar` that gives
the dual lattice $`\{z \in \mathbb{A}_f^+ : \psi_f(z\hat{O}) = 1\}` measure one. For a finite type
$`\iota`, a function $`\Phi_0` on $`\mathbb{A}_f^{\iota}`, a measure $`\mu` on $`\mathbb{A}_f` and
$`\alpha \in \mathbb{A}_f`, the _density of $`\Phi_0` at the norm $`\alpha`_ is the iterated Fourier
integral

$`\delta(\Phi_0, \alpha) = \int_{z \in \mathbb{A}_f^+} \int_{x \in \mathbb{A}_f^{\iota}} \Phi_0(x) \cdot \psi_f(z (x \cdot x - \alpha) / 2) \, d\mu^{\iota}(x) \, dz`

({forward}`TauCeti.normDensity`), where $`x \cdot x = \sum_i \operatorname{star}(x(i)) \cdot x(i)`
is the standard hermitian norm. It is the finite-adelic integral that plays the part of the singular
series in Siegel's formula for the vectors of a given norm in a definite hermitian lattice (Siegel,
Weil).

The kernel depends on $`\alpha` only through its self-adjoint part, since $`\psi_f(z \beta) = 1` for
self-adjoint $`z` and $`\beta` with $`\operatorname{star}(\beta) = -\beta`. Heuristically, for
self-adjoint $`\alpha` and integrable data, Fourier inversion on $`\mathbb{A}_f^+`, with the Haar
measure dual to that of $`z`, identifies $`\delta(\Phi_0, \alpha)` with the density at $`\alpha` of
the push-forward of $`\Phi_0 \, d\mu^{\iota}` under the map $`x \mapsto x\cdot x` into
$`\mathbb{A}_f^+`. This interpretation is not formalised here.

The measure $`\mu` is a parameter: the density scales by $`c^{|\iota|}` when $`\mu` is scaled by
$`c` ({forward}`MeasureTheory.Measure.normDensity_smul_measure`). The standard density uses the
standard Haar measure {name}`TauCeti.GlobalNumberFields.standardFiniteAdeleHaar` of $`\mathbb{A}_f`,
for which {forward_lean}`Ô` has volume $`\operatorname{vol}(\hat{O}) = 2^{r_2}/\sqrt{|d_E|}` in each
coordinate; this is {forward}`TauCeti.standardNormDensity`. The integrals are Bochner integrals;
$`\delta` is the iterated integral, with no claim of absolute convergence of the double integral.

## Main declarations

* {forward}`TauCeti.normDensity`: the density $`\delta(\Phi_0, \alpha)` for a measure $`\mu` on
  $`\mathbb{A}_f`.
* {forward}`TauCeti.standardNormDensity`: the density $`\delta(\Phi_0, \alpha)` for the standard
  Haar measure of $`\mathbb{A}_f`, which is $`\operatorname{vol}(\hat{O})^{|\iota|}` times the
  density for the Haar measure giving {forward_lean}`Ô` volume one
  ({forward}`TauCeti.standardNormDensity_eq_volIntegralAdeles_pow_mul`).
* {forward}`MeasureTheory.Measure.normDensity_smul`: $`\delta` is homogeneous in $`\Phi_0`.
* {forward}`MeasureTheory.Measure.normDensity_smul_measure`: scaling $`\mu` by $`c` scales $`\delta`
  by $`c^{|\iota|}`.
* {forward}`MeasureTheory.Measure.conj_normDensity`: the complex conjugate of
  $`\delta(\Phi_0, \alpha)` is $`\delta(\operatorname{conj} \circ \Phi_0, \alpha)`; so
  $`\delta(\Phi_0, \alpha)` is real for real $`\Phi_0`
  ({forward}`MeasureTheory.Measure.im_normDensity_ofReal`).

## References

* C. L. Siegel, _Über die analytische Theorie der quadratischen Formen_, Ann. of Math. 36 (1935),
  527–606.
* A. Weil, _Sur la formule de Siegel dans la théorie des groupes classiques_, Acta Math. 113
  (1965), 1–87.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField NumberField.IsCMField
  MeasureTheory MeasureTheory.Measure TauCeti.GlobalNumberFields
open scoped NumberField.AdeleRing ComplexConjugate NNReal

namespace TauCeti

variable (E : Type*) [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]

/-- The *density of {lean}`Φ₀` at the norm {lean}`α`*: the iterated Fourier integral
$`\delta(\Phi_0, \alpha) = \int_{z \in \mathbb{A}_f^+} \int_{x \in \mathbb{A}_f^{\iota}} \Phi_0(x) \cdot \psi_f(z (x \cdot x - \alpha) / 2) \, d\mu^{\iota}(x) \, dz`,
where $`z` runs over the self-adjoint finite adeles of the CM field {lean}`E` with the Haar measure
{lean}`selfAdjointFiniteAdeleHaar E`, $`x` over $`\mathbb{A}_f^{\iota}` with the product measure of
{lean}`μ`, and $`x \cdot x = \operatorname{star}(x) \cdot_{v} x` (the dot product of
$`\operatorname{star}(x)` with $`x`) is the standard hermitian norm. -/
def normDensity (μ : Measure 𝔸ᶠ[E]) (Φ₀ : (ι → 𝔸ᶠ[E]) → ℂ) (α : 𝔸ᶠ[E]) : ℂ :=
  ∫ z, ∫ x, Φ₀ x * finiteAdeleAddChar E ((2 : E)⁻¹ • ((z : 𝔸ᶠ[E]) * (star x ⬝ᵥ x - α)))
    ∂Measure.pi (fun _ ↦ μ) ∂selfAdjointFiniteAdeleHaar E

/-- The *density of {lean}`Φ₀` at the norm {lean}`α`* for the standard Haar measure of the finite
adeles: the density {lean}`normDensity E (standardFiniteAdeleHaar E) Φ₀ α`, in which $`x` runs over
$`\mathbb{A}_f^{\iota}` with the Haar measure for which {forward_lean}`Ô` has volume
$`\operatorname{vol}(\hat{O}) = 2^{r_2}/\sqrt{|d_E|}` in each coordinate, and $`z` over the
self-adjoint finite adeles with the Haar measure giving the dual lattice volume one. -/
def standardNormDensity (Φ₀ : (ι → 𝔸ᶠ[E]) → ℂ) (α : 𝔸ᶠ[E]) : ℂ :=
  normDensity E (standardFiniteAdeleHaar E) Φ₀ α

/-- The standard density is {name}`normDensity` for the standard finite-adelic Haar measure. -/
theorem standardNormDensity_def (Φ₀ : (ι → 𝔸ᶠ[E]) → ℂ) (α : 𝔸ᶠ[E]) :
    standardNormDensity E Φ₀ α = normDensity E (standardFiniteAdeleHaar E) Φ₀ α :=
  (rfl)

end TauCeti

open TauCeti

namespace MeasureTheory.Measure

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]

/-- Unfolding {name}`normDensity` into its iterated integral. -/
theorem normDensity_def (μ : Measure 𝔸ᶠ[E]) (Φ₀ : (ι → 𝔸ᶠ[E]) → ℂ) (α : 𝔸ᶠ[E]) :
    normDensity E μ Φ₀ α =
      ∫ z, ∫ x, Φ₀ x * finiteAdeleAddChar E ((2 : E)⁻¹ • ((z : 𝔸ᶠ[E]) * (star x ⬝ᵥ x - α)))
        ∂Measure.pi (fun _ ↦ μ) ∂selfAdjointFiniteAdeleHaar E :=
  (rfl)

/-- The density of a constant multiple of {lean}`Φ₀` is the multiple of its density. -/
theorem normDensity_smul (μ : Measure 𝔸ᶠ[E]) (c : ℂ) (Φ₀ : (ι → 𝔸ᶠ[E]) → ℂ) (α : 𝔸ᶠ[E]) :
    normDensity E μ (c • Φ₀) α = c * normDensity E μ Φ₀ α := by
  simp only [normDensity_def, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]

/-- The density of the zero function vanishes. -/
@[simp]
theorem normDensity_zero (μ : Measure 𝔸ᶠ[E]) (α : 𝔸ᶠ[E]) :
    normDensity E μ (0 : (ι → 𝔸ᶠ[E]) → ℂ) α = 0 := by
  simpa using normDensity_smul μ 0 0 α

/-- Scaling the measure {lean}`μ` on $`\mathbb{A}_f` by {lean}`c` scales the density by
$`c^{|\iota|}`.
-/
theorem normDensity_smul_measure (μ : Measure 𝔸ᶠ[E]) [SigmaFinite μ] (c : ℝ≥0)
    (Φ₀ : (ι → 𝔸ᶠ[E]) → ℂ) (α : 𝔸ᶠ[E]) :
    normDensity E (c • μ) Φ₀ α = (c : ℂ) ^ Fintype.card ι * normDensity E μ Φ₀ α := by
  simp only [normDensity_def, Measure.pi_smul (fun _ : ι ↦ c) (fun _ ↦ μ),
    integral_smul_nnreal_measure, Finset.prod_const, Finset.card_univ, NNReal.smul_def,
    Complex.real_smul, NNReal.coe_pow, Complex.ofReal_pow, integral_const_mul]

/-- The density for the standard Haar measure of $`\mathbb{A}_f` is
$`\operatorname{vol}(\hat{O})^{|\iota|}` times the density for the Haar measure giving the integral
finite adeles {forward_lean}`Ô` volume one. -/
theorem _root_.TauCeti.standardNormDensity_eq_volIntegralAdeles_pow_mul
    (Φ₀ : (ι → 𝔸ᶠ[E]) → ℂ) (α : 𝔸ᶠ[E]) :
    standardNormDensity E Φ₀ α = (volIntegralAdeles E : ℂ) ^ Fintype.card ι *
      normDensity E (addHaarMeasure (integralAdelesPositiveCompacts (𝓞 E) E)) Φ₀ α := by
  rw [standardNormDensity, standardFiniteAdeleHaar_def]
  exact normDensity_smul_measure _ _ _ _

/-- The complex conjugate of the density of {lean}`Φ₀` is the density of the conjugate of
{lean}`Φ₀`: the conjugate of $`\psi_f(z(x\cdot x - \alpha) / 2)` is its value at $`-z`, and the Haar
measure of the self-adjoint finite adeles is invariant under $`z \mapsto -z`. -/
theorem conj_normDensity (μ : Measure 𝔸ᶠ[E]) (Φ₀ : (ι → 𝔸ᶠ[E]) → ℂ) (α : 𝔸ᶠ[E]) :
    conj (normDensity E μ Φ₀ α) = normDensity E μ (fun x ↦ conj (Φ₀ x)) α := by
  set π := Measure.pi fun _ : ι ↦ μ
  -- the inner integral of the density of `conj ∘ Φ₀`, as a function of `z`
  set G : selfAdjoint 𝔸ᶠ[E] → ℂ := fun z ↦ ∫ x, conj (Φ₀ x) *
    finiteAdeleAddChar E ((2 : E)⁻¹ • ((z : 𝔸ᶠ[E]) * (star x ⬝ᵥ x - α))) ∂π
  have hconj (z : selfAdjoint 𝔸ᶠ[E]) : conj (∫ x, Φ₀ x *
      finiteAdeleAddChar E ((2 : E)⁻¹ • ((z : 𝔸ᶠ[E]) * (star x ⬝ᵥ x - α))) ∂π) = G (-z) := by
    rw [← integral_conj]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [map_mul, ← Circle.coe_inv_eq_conj, ← AddChar.map_neg_eq_inv, NegMemClass.coe_neg,
      neg_mul, smul_neg]
  calc conj (normDensity E μ Φ₀ α) = ∫ z, G (-z) ∂selfAdjointFiniteAdeleHaar E := by
        rw [normDensity_def, ← integral_conj]
        exact integral_congr_ae (.of_forall hconj)
    _ = normDensity E μ (fun x ↦ conj (Φ₀ x)) α :=
        integral_neg_eq_self G (selfAdjointFiniteAdeleHaar E)

/-- The density of a real-valued function is real. -/
theorem im_normDensity_ofReal (μ : Measure 𝔸ᶠ[E]) (Φ₀ : (ι → 𝔸ᶠ[E]) → ℝ) (α : 𝔸ᶠ[E]) :
    (normDensity E μ (fun x ↦ (Φ₀ x : ℂ)) α).im = 0 := by
  rw [← Complex.conj_eq_iff_im, conj_normDensity]
  simp

end MeasureTheory.Measure
