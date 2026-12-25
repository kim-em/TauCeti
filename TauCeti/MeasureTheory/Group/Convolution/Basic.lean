/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.Prod
import scripts.DocRoles

set_option doc.verso true

/-!
# Convolution of scalar functions on a group

For functions $`f g : G \to \mathbb{k}` with values in $`\mathbb{R}` or $`\mathbb{C}` on a group
$`G` with a measure $`\mu`, the convolution is

$`(f \star_{\mu} g)(x) = \int f(y)\, g(y^{-1} x)\, d\mu(y)`.

It is the Bochner counterpart of Mathlib's {name}`MeasureTheory.mlconvolution`, which integrates
extended nonnegative functions with the lower Lebesgue integral. The group need not be commutative:
the factor $`g(y^{-1} \cdot x)` is evaluated at a left translate, so that convolving the indicator
of a set $`A` with $`g` integrates the left translates $`x \mapsto g(a^{-1} \cdot x)` over
$`a \in A`. Convolving with $`\mathbf{1}_A / \mu(A)` instead, for $`A` of positive finite measure,
averages them.

The kernel $`f` may be integrated against a measure $`\nu` other than the measure $`\mu` on the
group in which the convolution $`f \star_{\nu} g` is measured or integrated. The analytic lemmas
below only ask $`\mu` to be left invariant, so that they apply for instance to a kernel integrated
against the counting measure of a countable subgroup.

This is the convolution that the almost periodicity arguments of Croot and Sisask use on groups with
a measure invariant under left and right translation and under inversion, such as the counting
measure on a countable group or the Haar probability measure on a compact group. Young's
inequalities for it are in {module -checked}`TauCeti.Analysis.Convolution.Young`, and its comparison
with the convolutions of Mathlib in
{module -checked}`TauCeti.MeasureTheory.Group.Convolution.Comparison`.

## Main declarations

* {forward}`MeasureTheory.mconvolution`: the convolution $`f \star_{\mu} g`.
* {forward}`MeasureTheory.add_mconvolution_apply`, {forward}`MeasureTheory.mconvolution_add_apply`
  and their subtraction versions: additivity in each argument at a point where both integrands are
  integrable.
* {forward}`MeasureTheory.mconvolution_comp_mul_left`,
  {forward}`MeasureTheory.mconvolution_comp_mul_right`: convolution commutes with left translation
  of the first factor and with right translation of the second.
* {forward}`MeasureTheory.mconvolution_congr_ae`: almost everywhere equal factors have almost
  everywhere equal convolutions.
* {forward}`MeasureTheory.Integrable.mconvolution`: the convolution of integrable functions is
  integrable.
* {forward}`MeasureTheory.integral_mconvolution`:
  $`\int f \star_{\nu} g \, d\mu = \left(\int f \, d\nu\right) \left(\int g \, d\mu\right)` for a
  left-invariant $`\mu`, an s-finite $`\nu`, and integrable $`f` and $`g`.
* {forward}`MeasureTheory.integral_mconvolution_mul`: the transfer identity
  $`\int (f \star_{\nu} g)\, h \, d\mu = \int f\, (h \star_{\mu} g')\, d\nu`, where
  $`g' y = g y^{-1}`, for s-finite $`\mu` and $`\nu` and an integrand
  $`(x, y) \mapsto f(y)\, g(y^{-1} x)\, h(x)` integrable on $`G \times G`. Without this
  integrability the two iterated integrals can differ.

## References

* E. Croot and O. Sisask, _A probabilistic technique for finding almost-periods of convolutions_,
  Geom. Funct. Anal. 20 (2010), 1367–1396.
* T. Sanders, _On the Bogolyubov–Ruzsa lemma_, Anal. PDE 5 (2012), 627–655.
-/

public section

namespace MeasureTheory

open Measure

variable {G 𝕜 : Type*} {mG : MeasurableSpace G} [RCLike 𝕜]

section Def

variable [Mul G] [Inv G]

/-- The convolution of scalar functions on a group with respect to a measure {lean}`μ`:
$`(f \star_{\mu} g)(x) = \int f(y)\, g(y^{-1} x)\, d\mu(y)`. It is the Bochner counterpart of
{name}`MeasureTheory.mlconvolution`. -/
noncomputable def mconvolution (f g : G → 𝕜) (μ : Measure G) : G → 𝕜 :=
  fun x ↦ ∫ y, f y * g (y⁻¹ * x) ∂μ

/-- Scoped notation for the convolution {name}`MeasureTheory.mconvolution` of scalar functions on a
group with respect to a measure $`\mu`. -/
scoped[MeasureTheory] notation:67 f " ⋆ₘ[" μ:67 "] " g:66 => MeasureTheory.mconvolution f g μ

variable {f f' g g' : G → 𝕜} {μ : Measure G}

theorem mconvolution_def (x : G) : (f ⋆ₘ[μ] g) x = ∫ y, f y * g (y⁻¹ * x) ∂μ := (rfl)

@[simp]
theorem zero_mconvolution (g : G → 𝕜) (μ : Measure G) : (0 : G → 𝕜) ⋆ₘ[μ] g = 0 := by
  ext x
  simp [mconvolution_def]

@[simp]
theorem mconvolution_zero (f : G → 𝕜) (μ : Measure G) : f ⋆ₘ[μ] (0 : G → 𝕜) = 0 := by
  ext x
  simp [mconvolution_def]

@[simp]
theorem smul_mconvolution (c : 𝕜) (f g : G → 𝕜) (μ : Measure G) :
    (c • f) ⋆ₘ[μ] g = c • (f ⋆ₘ[μ] g) := by
  ext x
  simp [mconvolution_def, mul_assoc, integral_const_mul]

@[simp]
theorem mconvolution_smul (c : 𝕜) (f g : G → 𝕜) (μ : Measure G) :
    f ⋆ₘ[μ] (c • g) = c • (f ⋆ₘ[μ] g) := by
  ext x
  simp [mconvolution_def, mul_left_comm _ c, integral_const_mul]

@[simp]
theorem neg_mconvolution (f g : G → 𝕜) (μ : Measure G) : (-f) ⋆ₘ[μ] g = -(f ⋆ₘ[μ] g) := by
  ext x
  simp [mconvolution_def, integral_neg]

@[simp]
theorem mconvolution_neg (f g : G → 𝕜) (μ : Measure G) : f ⋆ₘ[μ] (-g) = -(f ⋆ₘ[μ] g) := by
  ext x
  simp [mconvolution_def, integral_neg]

/-- The convolution with a constant function is the constant $`(\int f) \cdot c`. -/
@[simp]
theorem mconvolution_const (f : G → 𝕜) (μ : Measure G) (c : 𝕜) :
    (f ⋆ₘ[μ] fun _ ↦ c) = fun _ ↦ (∫ y, f y ∂μ) * c := by
  ext x
  simp [mconvolution_def, integral_mul_const]

/-- Convolution is additive in the first factor at a point {lean}`x` where both integrands
{lean}`fun y ↦ f y * g (y⁻¹ * x)` and {lean}`fun y ↦ f' y * g (y⁻¹ * x)` are integrable. -/
theorem add_mconvolution_apply {x : G} (hf : Integrable (fun y ↦ f y * g (y⁻¹ * x)) μ)
    (hf' : Integrable (fun y ↦ f' y * g (y⁻¹ * x)) μ) :
    ((f + f') ⋆ₘ[μ] g) x = (f ⋆ₘ[μ] g) x + (f' ⋆ₘ[μ] g) x := by
  simp only [mconvolution_def, Pi.add_apply, add_mul, integral_add hf hf']

/-- Convolution is additive in the second factor at a point {lean}`x` where both integrands
{lean}`fun y ↦ f y * g (y⁻¹ * x)` and {lean}`fun y ↦ f y * g' (y⁻¹ * x)` are integrable. -/
theorem mconvolution_add_apply {x : G} (hg : Integrable (fun y ↦ f y * g (y⁻¹ * x)) μ)
    (hg' : Integrable (fun y ↦ f y * g' (y⁻¹ * x)) μ) :
    (f ⋆ₘ[μ] (g + g')) x = (f ⋆ₘ[μ] g) x + (f ⋆ₘ[μ] g') x := by
  simp only [mconvolution_def, Pi.add_apply, mul_add, integral_add hg hg']

/-- Convolution is subtractive in the first factor at a point {lean}`x` where both integrands
{lean}`fun y ↦ f y * g (y⁻¹ * x)` and {lean}`fun y ↦ f' y * g (y⁻¹ * x)` are integrable. -/
theorem sub_mconvolution_apply {x : G} (hf : Integrable (fun y ↦ f y * g (y⁻¹ * x)) μ)
    (hf' : Integrable (fun y ↦ f' y * g (y⁻¹ * x)) μ) :
    ((f - f') ⋆ₘ[μ] g) x = (f ⋆ₘ[μ] g) x - (f' ⋆ₘ[μ] g) x := by
  simp only [mconvolution_def, Pi.sub_apply, sub_mul, integral_sub hf hf']

/-- Convolution is subtractive in the second factor at a point {lean}`x` where both integrands
{lean}`fun y ↦ f y * g (y⁻¹ * x)` and {lean}`fun y ↦ f y * g' (y⁻¹ * x)` are integrable. -/
theorem mconvolution_sub_apply {x : G} (hg : Integrable (fun y ↦ f y * g (y⁻¹ * x)) μ)
    (hg' : Integrable (fun y ↦ f y * g' (y⁻¹ * x)) μ) :
    (f ⋆ₘ[μ] (g - g')) x = (f ⋆ₘ[μ] g) x - (f ⋆ₘ[μ] g') x := by
  simp only [mconvolution_def, Pi.sub_apply, mul_sub, integral_sub hg hg']

end Def

/-- Convolution commutes with right translation of the second factor:
{lean}`∀ y, (f ⋆ₘ[μ] g) (y * x) = (f ⋆ₘ[μ] (g ∘ (· * x))) y`. No invariance of {lean}`μ` is needed.
-/
theorem mconvolution_comp_mul_right [Semigroup G] [Inv G] {f g : G → 𝕜} {μ : Measure G} (x : G) :
    (fun y ↦ (f ⋆ₘ[μ] g) (y * x)) = f ⋆ₘ[μ] fun y ↦ g (y * x) := by
  ext y
  simp [mconvolution_def, mul_assoc]

section Group

variable [Group G] {f f' g g' h : G → 𝕜} {μ ν : Measure G}

/-- Convolution commutes with left translation of the first factor:
{lean}`∀ y, (f ⋆ₘ[μ] g) (x * y) = ((f ∘ (x * ·)) ⋆ₘ[μ] g) y` for a left-invariant measure. -/
theorem mconvolution_comp_mul_left [MeasurableMul G] [μ.IsMulLeftInvariant] (x : G) :
    (fun y ↦ (f ⋆ₘ[μ] g) (x * y)) = (fun y ↦ f (x * y)) ⋆ₘ[μ] g := by
  ext y
  simp only [mconvolution_def]
  rw [← integral_mul_left_eq_self (fun z ↦ f z * g (z⁻¹ * (x * y))) x]
  simp [mul_assoc]

variable [SFinite μ] [SFinite ν]

/-- *The transfer identity.* For the pairing $`(u, v) \mapsto \int u\, v`, the operator
{lean}`fun f : G → 𝕜 ↦ f ⋆ₘ[ν] g` is the transpose of $`h \mapsto h \star_{\mu} g'`, where
$`g' y = g y^{-1}`: $`\int (f \star_{\nu} g)\, h \, d\mu = \int f\, (h \star_{\mu} g')\, d\nu`,
whenever the integrand $`(x, y) \mapsto f(y)\, g(y^{-1} x)\, h(x)` is integrable on $`G \times G`.
This integrability is needed: on $`\mathbb{Z}` with the counting measure, for {lean}`f` and
{lean}`h` the indicator of $`\mathbb{N}` and $`g = \delta_0 - \delta_1`, the left side is $`1` and
the right side is $`0`. -/
theorem integral_mconvolution_mul
    (hfgh : Integrable (fun p : G × G ↦ f p.2 * g (p.2⁻¹ * p.1) * h p.1) (μ.prod ν)) :
    ∫ x, (f ⋆ₘ[ν] g) x * h x ∂μ = ∫ y, f y * (h ⋆ₘ[μ] fun z ↦ g z⁻¹) y ∂ν := by
  simp only [mconvolution_def, ← integral_mul_const, ← integral_const_mul]
  rw [integral_integral_swap hfgh]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [mul_inv_rev, inv_inv]
  ring

variable [MeasurableMul₂ G] [MeasurableInv G] [μ.IsMulLeftInvariant]

/-- The integrand {lean}`fun ((x, y) : G × G) ↦ f y * g (y⁻¹ * x)` of a convolution of almost
everywhere strongly measurable functions is almost everywhere strongly measurable on $`G \times G`.
-/
theorem AEStronglyMeasurable.mconvolution_integrand (hf : AEStronglyMeasurable f ν)
    (hg : AEStronglyMeasurable g μ) :
    AEStronglyMeasurable (fun p : G × G ↦ f p.2 * g (p.2⁻¹ * p.1)) (μ.prod ν) :=
  (hf.comp_quasiMeasurePreserving quasiMeasurePreserving_snd).mul
    (hg.comp_quasiMeasurePreserving (quasiMeasurePreserving_inv_mul_swap μ ν))

/-- The convolution of almost everywhere strongly measurable functions is almost everywhere
strongly measurable. -/
protected theorem AEStronglyMeasurable.mconvolution (hf : AEStronglyMeasurable f ν)
    (hg : AEStronglyMeasurable g μ) : AEStronglyMeasurable (f ⋆ₘ[ν] g) μ := by
  have h := (hf.mconvolution_integrand hg).integral_prod_right'
  simp only [← mconvolution_def] at h
  exact h

/-- Almost everywhere equal factors have almost everywhere equal convolutions. -/
theorem mconvolution_congr_ae (hf : f =ᵐ[ν] f') (hg : g =ᵐ[μ] g') :
    f ⋆ₘ[ν] g =ᵐ[μ] f' ⋆ₘ[ν] g' := by
  have h : ∀ᵐ p ∂μ.prod ν, f p.2 * g (p.2⁻¹ * p.1) = f' p.2 * g' (p.2⁻¹ * p.1) := by
    filter_upwards [quasiMeasurePreserving_snd.ae hf,
      (quasiMeasurePreserving_inv_mul_swap μ ν).ae hg] with p hfp hgp
    rw [hfp, hgp]
  filter_upwards [ae_ae_of_ae_prod h] with x hx
  simp only [mconvolution_def]
  exact integral_congr_ae hx

/-- The integrand {lean}`fun ((x, y) : G × G) ↦ f y * g (y⁻¹ * x)` of a convolution of integrable
functions is integrable on $`G \times G`: it is {lean}`fun ((y, z) : G × G) ↦ f y * g z` composed
with the measure-preserving shear $`(x, y) \mapsto (y, y^{-1} \cdot x)`. -/
theorem Integrable.mconvolution_integrand (hf : Integrable f ν) (hg : Integrable g μ) :
    Integrable (fun p : G × G ↦ f p.2 * g (p.2⁻¹ * p.1)) (μ.prod ν) :=
  (measurePreserving_prod_inv_mul_swap μ ν).integrable_comp_of_integrable (hf.mul_prod hg)

/-- The convolution of integrable functions is integrable. -/
protected theorem Integrable.mconvolution (hf : Integrable f ν) (hg : Integrable g μ) :
    Integrable (f ⋆ₘ[ν] g) μ := by
  have h := (hf.mconvolution_integrand hg).integral_prod_left
  simp only [← mconvolution_def] at h
  exact h

/-- The integrand of the transfer identity {name}`MeasureTheory.integral_mconvolution_mul` is
integrable when {lean}`f` and {lean}`g` are integrable and {lean}`h` is almost everywhere strongly
measurable and essentially bounded by {lean}`C`. -/
theorem Integrable.mconvolution_integrand_mul (hf : Integrable f ν) (hg : Integrable g μ)
    (hh : AEStronglyMeasurable h μ) {C : ℝ} (hC : ∀ᵐ x ∂μ, ‖h x‖ ≤ C) :
    Integrable (fun p : G × G ↦ f p.2 * g (p.2⁻¹ * p.1) * h p.1) (μ.prod ν) :=
  (hf.mconvolution_integrand hg).mul_bdd
    (hh.comp_quasiMeasurePreserving quasiMeasurePreserving_fst) (quasiMeasurePreserving_fst.ae hC)

/-- The integral of a convolution of integrable functions is the product of their integrals. -/
theorem integral_mconvolution (hf : Integrable f ν) (hg : Integrable g μ) :
    ∫ x, (f ⋆ₘ[ν] g) x ∂μ = (∫ y, f y ∂ν) * ∫ x, g x ∂μ := by
  have hshear := measurePreserving_prod_inv_mul_swap μ ν
  have hfg : AEStronglyMeasurable (fun p : G × G ↦ f p.1 * g p.2)
      ((μ.prod ν).map fun p ↦ (p.2, p.2⁻¹ * p.1)) := by
    rw [hshear.map_eq]
    exact (hf.mul_prod hg).aestronglyMeasurable
  simp only [mconvolution_def]
  rw [integral_integral (hf.mconvolution_integrand hg), ← integral_prod_mul, ← hshear.map_eq,
    integral_map hshear.aemeasurable hfg]

end Group

end MeasureTheory
