/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.Convolution.RightRegularIntegral
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Group.Integral
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Idempotent kernels

An *idempotent kernel* on a group $`G` with a measure $`\mu` is a continuous integrable
$`e : G \to \mathbb{C}` with $`e(g^{-1}) = \operatorname{conj}(e(g))`, $`e 1 \ne 0` and

$$`\int e(z) \, e((z x)^{-1} y) \, d\mu(z) = \frac{e(x^{-1})}{e(1)} \, e(y)`

for all $`x` and $`y`. The predicate is stated for an arbitrary measure $`\mu`, and so are its
consequences that only use the identity: taking $`x = 1` gives
$`\int e(z) e(z^{-1} y) \, d\mu(z) = e(y)`, and evaluating that at $`y = 1`, with
$`e(1^{-1}) = \operatorname{conj}(e(1))`, gives $`e(1) = \int \|e\|^2`, a positive real number.

The reading of the identity in the convolution algebra needs $`\mu` to be a left Haar measure. Then
$`(f \star g)(y) = \int f(z) g(z^{-1} y) \, d\mu(z)` is the associative convolution of
$`L^1(G, \mu)`, and $`(\delta_x \star g)(y) = g(x^{-1} y)` for the point mass $`\delta_x`, so the
identity reads $`e \star \delta_x \star e = (e(x^{-1}) / e(1)) \cdot e` and its case $`x = 1` reads
$`e \star e = e`: the compression by $`e` of every point mass is a multiple of $`e`, so that the
corner cut out by $`e` in the convolution algebra is spanned by $`e`, the defining property of a
minimal idempotent. For a measure that is not left invariant the integral
$`\int f(z) g(z^{-1} y) \, d\mu(z)` need not be associative in $`f` and $`g`, and the identity
carries no such meaning. Minimal idempotence is a statement about the convolution algebra, not about
the rank of the operator $`\rho(e)` of {name}`TauCeti.rightRegularIntegral`, which need not be one:
for a coefficient of an infinite-dimensional discrete series, $`\rho(e)` has infinite rank.

On the operator side, for a first-countable topological group $`G` with {name}`BorelSpace` $`G` and
{name}`MeasurableMul₂` $`G` and an s-finite left-invariant measure $`\mu`, $`\rho(e)` is idempotent
and $`\rho(e) R_x \rho(e) = (e x^{-1} / e 1) \cdot \rho(e)` for the right translations $`R_x`; both
laws go through {name}`TauCeti.rightRegularIntegral_rightRegularIntegral_apply`, which uses the left
invariance. The normalized coefficients
$`\operatorname{deg}_\pi \cdot \operatorname{conj}\langle \pi(g) v, v\rangle` of a unit vector $`v`
in an integrable discrete series representation $`\pi`, with a Haar measure $`\mu`, are the basic
examples.

## Main definitions

* {forward_lean (ns := TauCeti)}`IsIdempotentKernel e μ`: $`e` is an idempotent kernel.

## Main results

* {forward}`TauCeti.IsIdempotentKernel.integral_mul_inv_mul`:
  $`\int e(z) e(z^{-1} y) \, d\mu(z) = e(y)` for any $`\mu`, which is $`e \star e = e` when $`\mu`
  is a left Haar measure.
* {forward}`TauCeti.IsIdempotentKernel.isLocallyFiniteMeasure`: a left-invariant $`\mu` with an
  idempotent kernel is locally finite.
* {forward}`TauCeti.IsIdempotentKernel.star`: the complex conjugate of an idempotent kernel is one.
* {forward}`TauCeti.IsIdempotentKernel.const`: for a finite nonzero $`\mu`, the constant
  $`\mu(G)^{-1}` is one.
* {forward}`TauCeti.IsIdempotentKernel.comp_continuousMulEquiv`,
  {forward}`TauCeti.IsIdempotentKernel.comp_continuousMulEquiv_map`: an idempotent kernel
  transported along an isomorphism of topological groups with Borel σ-algebras is one.
* {forward}`TauCeti.IsIdempotentKernel.apply_one_eq_integral_norm_sq`,
  {forward}`TauCeti.IsIdempotentKernel.integral_norm_sq_pos`: $`e(1) = \int \|e\|^2 > 0`, for any
  $`\mu`.
* {forward}`TauCeti.IsIdempotentKernel.norm_apply_one_eq_integral_norm_sq`:
  $`\|e(1)\| = \int \|e\|^2`.
* {forward}`TauCeti.IsIdempotentKernel.norm_apply_le`: $`\|e y\| \le \|e 1\|`, for a left-invariant
  $`\mu`, so that an idempotent kernel is bounded.
* {forward}`TauCeti.IsIdempotentKernel.norm_le_of_convolution_eq`,
  {forward}`TauCeti.IsIdempotentKernel.continuous_of_convolution_eq`: an integrable $`x` with
  $`e \star x = x` is bounded, for a measure invariant under left translations and inversion, and
  continuous when moreover multiplication is separately continuous, open sets are measurable and
  $`G` is first countable.
* {forward}`TauCeti.IsIdempotentKernel.isIdempotentElem_rightRegularIntegral`: $`\rho(e)` is
  idempotent, for an s-finite left-invariant $`\mu`.
* {forward}`TauCeti.IsIdempotentKernel.rightRegularIntegral_compContinuous_mulRight_rightRegularIntegral`:
  $`\rho(e) R_x \rho(e) = (e x^{-1} / e 1) \cdot \rho(e)`, for an s-finite left-invariant $`\mu`.
* {forward}`TauCeti.IsIdempotentKernel.eq_div_mul_of_integral_mul_eq`: a bounded continuous function
  reproduced by $`e` from both sides is a multiple of $`t \mapsto e t^{-1}`.

## Provenance

The notion is that of the source's predicate New.IsIdempotentKernel (file
src/Lib/General/Measure/IdempotentKernel.lean) in grh-lean (https://github.com/lsernau/grh-lean,
Apache 2.0, Copyright 2026 Anthropic, PBC). The bounds
{forward}`TauCeti.IsIdempotentKernel.norm_apply_le`,
{forward}`TauCeti.IsIdempotentKernel.norm_le_of_convolution_eq`,
{forward}`TauCeti.IsIdempotentKernel.continuous_of_convolution_eq` and
{forward}`TauCeti.IsIdempotentKernel.eq_div_mul_of_integral_mul_eq` are adapted from
TauCetiProject/TauCeti#50184 by righi.
-/

public section

noncomputable section

open MeasureTheory Filter
open scoped BoundedContinuousFunction ComplexConjugate

namespace TauCeti

variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]

/-- An *idempotent kernel* on a group {lean}`G` with a measure {lean}`μ`: a continuous integrable
$`e : G \to \mathbb{C}` with $`e(g^{-1}) = \operatorname{conj}(e(g))`, {lean}`e 1 ≠ 0` and
{lean}`∀ x y : G, ∫ z, e z * e ((z * x)⁻¹ * y) ∂μ = e x⁻¹ / e 1 * e y` for all $`x` and $`y`. The
predicate is stated for an arbitrary measure {lean}`μ`. When {lean}`μ` is a left Haar measure, the
last identity reads $`e \star \delta_x \star e = (e(x^{-1}) / e(1)) \cdot e` in the convolution
algebra $`L^1(G, \mu)`, whose case $`x = 1` is $`e \star e = e`
({forward}`TauCeti.IsIdempotentKernel.integral_mul_inv_mul`): the compression by {lean}`e` of every
point mass is a multiple of {lean}`e`, so that {lean}`e` is a minimal idempotent of that algebra.
Without left invariance the convolution integral need not be associative and this reading is not
available. Minimal idempotence is not a statement about the rank of the operator
{name}`TauCeti.rightRegularIntegral` applied to {lean}`e` and {lean}`μ`. -/
structure IsIdempotentKernel (e : G → ℂ) (μ : Measure G) : Prop where
  /-- An idempotent kernel is continuous. -/
  continuous : Continuous e
  /-- An idempotent kernel is integrable. -/
  integrable : Integrable e μ
  /-- An idempotent kernel is hermitian: {lean}`e g⁻¹ = conj (e g)`. -/
  apply_inv (g : G) : e g⁻¹ = conj (e g)
  /-- An idempotent kernel does not vanish at $`1`. -/
  apply_one_ne_zero : e 1 ≠ 0
  /-- The identity {lean}`∫ z, e z * e ((z * x)⁻¹ * y) ∂μ = e x⁻¹ / e 1 * e y`; when {lean}`μ` is a
  left Haar measure it is the minimal idempotence
  $`e \star \delta_x \star e = (e(x^{-1}) / e(1)) \cdot e`. -/
  integral_mul_mul_inv_mul (x y : G) : ∫ z, e z * e ((z * x)⁻¹ * y) ∂μ = e x⁻¹ / e 1 * e y

namespace IsIdempotentKernel

variable {e : G → ℂ} {μ : Measure G}

/-- The case $`x = 1` of the defining identity of an idempotent kernel:
{lean}`∫ z, e z * e (z⁻¹ * y) ∂μ = e y`, for any measure {lean}`μ`. When {lean}`μ` is a left Haar
measure, this is *the idempotence $`e \star e = e` in the convolution algebra*. -/
@[simp]
theorem integral_mul_inv_mul (he : IsIdempotentKernel e μ) (y : G) :
    ∫ z, e z * e (z⁻¹ * y) ∂μ = e y := by
  simpa [div_self he.apply_one_ne_zero] using he.integral_mul_mul_inv_mul 1 y

/-- A left invariant measure with an idempotent kernel is locally finite. -/
theorem isLocallyFiniteMeasure [SeparatelyContinuousMul G] [MeasurableMul G]
    [μ.IsMulLeftInvariant] (he : IsIdempotentKernel e μ) : IsLocallyFiniteMeasure μ := by
  have h1 : 0 < ‖e 1‖ := norm_pos_iff.2 he.apply_one_ne_zero
  -- the open set where `‖e 1‖ / 2 < ‖e z‖` contains `1` and has finite measure
  exact isLocallyFiniteMeasure_of_smulInvariant G
    (isOpen_lt continuous_const he.continuous.norm) ⟨1, half_lt_self h1⟩
    (he.integrable.measure_norm_gt_lt_top (half_pos h1)).ne

/-- The complex conjugate $`\operatorname{conj}(e)` of an idempotent kernel {lean}`e` is an
idempotent kernel: it is again continuous, integrable and hermitian, with
$`\operatorname{conj}(e(1)) \ne 0`, and it satisfies the conjugate of the defining identity. -/
theorem star (he : IsIdempotentKernel e μ) : IsIdempotentKernel (star e) μ where
  continuous := he.continuous.star
  integrable := (starL' ℝ).integrable_comp_iff.2 he.integrable
  apply_inv g := by simp [he.apply_inv]
  apply_one_ne_zero := by simpa using he.apply_one_ne_zero
  integral_mul_mul_inv_mul x y := by
    simpa [← integral_conj] using congrArg conj (he.integral_mul_mul_inv_mul x y)

/-- For a finite nonzero measure {lean}`μ`, the constant $`\mu(G)^{-1}` is an idempotent kernel: its
convolution with itself is $`\mu(G) \cdot \mu(G)^{-2} = \mu(G)^{-1}`. -/
theorem const [IsFiniteMeasure μ] (hμ : μ ≠ 0) :
    IsIdempotentKernel (fun _ ↦ ((μ.real Set.univ)⁻¹ : ℂ)) μ := by
  have hne : (μ.real Set.univ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2
    (ENNReal.toReal_pos (Measure.measure_univ_ne_zero.2 hμ) (measure_ne_top μ _)).ne'
  refine
    { continuous := continuous_const
      integrable := integrable_const _
      apply_inv := fun _ ↦ by simp [Complex.conj_ofReal]
      apply_one_ne_zero := inv_ne_zero hne
      integral_mul_mul_inv_mul := fun _ _ ↦ ?_ }
  rw [integral_const, Complex.real_smul, div_self (inv_ne_zero hne)]
  linear_combination (μ.real Set.univ : ℂ)⁻¹ * inv_mul_cancel₀ hne

section Transport

variable [BorelSpace G] {H : Type*} [Group H] [TopologicalSpace H] [MeasurableSpace H]
  [BorelSpace H] {e : H → ℂ} {μ : Measure H}

/-- *An idempotent kernel transported along an isomorphism of topological groups*: for an idempotent
kernel {lean}`e` on {lean}`H` for {lean}`μ` and {lean}`φ : G ≃ₜ* H` between groups with Borel
σ-algebras carrying the measure {lean}`ν` on {lean}`G` to {lean}`μ`, $`e \circ \varphi` is an
idempotent kernel on {lean}`G` for {lean}`ν`. -/
theorem comp_continuousMulEquiv (he : IsIdempotentKernel e μ) (φ : G ≃ₜ* H) {ν : Measure G}
    (hφ : MeasurePreserving φ ν μ) : IsIdempotentKernel (fun g ↦ e (φ g)) ν where
  continuous := he.continuous.comp φ.continuous
  integrable := (hφ.integrable_comp_emb φ.toHomeomorph.measurableEmbedding).2 he.integrable
  apply_inv g := by simp [he.apply_inv]
  apply_one_ne_zero := by simpa using he.apply_one_ne_zero
  integral_mul_mul_inv_mul x y := by
    have h := he.integral_mul_mul_inv_mul (φ x) (φ y)
    rw [← hφ.integral_comp φ.toHomeomorph.measurableEmbedding] at h
    simpa using h

/-- *An idempotent kernel transported along an isomorphism of topological groups*, for the
transported measure: for an idempotent kernel {lean}`e` on {lean}`H` for {lean}`μ` and
{lean}`φ : G ≃ₜ* H` between groups with Borel σ-algebras, $`e \circ \varphi` is an idempotent kernel
on {lean}`G` for the measure {lean}`μ.map φ.symm`. -/
theorem comp_continuousMulEquiv_map (he : IsIdempotentKernel e μ) (φ : G ≃ₜ* H) :
    IsIdempotentKernel (fun g ↦ e (φ g)) (μ.map φ.symm) :=
  he.comp_continuousMulEquiv φ (φ.symm.toHomeomorph.toMeasurableEquiv.measurePreserving_symm μ)

end Transport

/-- The value of an idempotent kernel at $`1` is the square of its $`L^2` norm:
$`e(1) = \int \|e\|^2`. -/
theorem apply_one_eq_integral_norm_sq (he : IsIdempotentKernel e μ) :
    e 1 = ((∫ z, ‖e z‖ ^ 2 ∂μ : ℝ) : ℂ) := by
  rw [← integral_complex_ofReal, ← he.integral_mul_inv_mul 1]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp [he.apply_inv, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- The value of an idempotent kernel at $`1` is a positive real number: $`0 < \int \|e\|^2`. -/
theorem integral_norm_sq_pos (he : IsIdempotentKernel e μ) : 0 < ∫ z, ‖e z‖ ^ 2 ∂μ := by
  refine (integral_nonneg fun z => by positivity).lt_of_ne fun h => he.apply_one_ne_zero ?_
  rw [he.apply_one_eq_integral_norm_sq, ← h, Complex.ofReal_zero]

/-- An idempotent kernel is square integrable. -/
theorem memLp_two (he : IsIdempotentKernel e μ) : MemLp e 2 μ :=
  (memLp_two_iff_integrable_sq_norm he.integrable.aestronglyMeasurable).2 <|
    Integrable.of_integral_ne_zero he.integral_norm_sq_pos.ne'

/-- The norm of the value at $`1` of an idempotent kernel is $`\int \|e\|^2`. -/
theorem norm_apply_one_eq_integral_norm_sq (he : IsIdempotentKernel e μ) :
    ‖e 1‖ = ∫ z, ‖e z‖ ^ 2 ∂μ := by
  rw [he.apply_one_eq_integral_norm_sq, Complex.norm_real,
    Real.norm_of_nonneg he.integral_norm_sq_pos.le]

/-- The value at $`1` of an idempotent kernel is the positive real number {lean}`‖e 1‖`. -/
theorem ofReal_norm_apply_one (he : IsIdempotentKernel e μ) : ((‖e 1‖ : ℝ) : ℂ) = e 1 := by
  rw [he.norm_apply_one_eq_integral_norm_sq, he.apply_one_eq_integral_norm_sq]

/-- *An idempotent kernel is bounded by its value at $`1`*: {lean}`‖e y‖ ≤ ‖e 1‖`, for a
left-invariant measure {lean}`μ`. This is the bound $`|\langle \pi(g) v, v\rangle| \le \|v\|^2` for
a matrix coefficient.
-/
theorem norm_apply_le [MeasurableMul G] [μ.IsMulLeftInvariant]
    (he : IsIdempotentKernel e μ) (y : G) : ‖e y‖ ≤ ‖e 1‖ := by
  -- `e y = ∫ z, e z * e (z⁻¹ * y)`, and `z ↦ e (z⁻¹ * y) = conj (e (y⁻¹ * z))` has the same `L²`
  -- norm as `e`.
  have hconj : (fun z => e (z⁻¹ * y)) = fun z => conj (e (y⁻¹ * z)) := funext fun z => by
    rw [← he.apply_inv, mul_inv_rev, inv_inv]
  have hnorm (z : G) : ‖e (z⁻¹ * y)‖ = ‖e (y⁻¹ * z)‖ := by
    rw [congrFun hconj z, Complex.norm_conj]
  have hmem : MemLp (fun z => e (z⁻¹ * y)) 2 μ := by
    have h := he.memLp_two.comp_measurePreserving (measurePreserving_mul_left μ y⁻¹)
    rw [hconj]
    exact h.star
  have hA : 0 ≤ ∫ z, ‖e z‖ ^ (2 : ℝ) ∂μ := integral_nonneg fun _ => by positivity
  have htrans : ∫ z, ‖e (z⁻¹ * y)‖ ^ (2 : ℝ) ∂μ = ∫ z, ‖e z‖ ^ (2 : ℝ) ∂μ := by
    simp_rw [hnorm]
    exact integral_mul_left_eq_self (fun z => ‖e z‖ ^ (2 : ℝ)) y⁻¹
  calc ‖e y‖ = ‖∫ z, e z * e (z⁻¹ * y) ∂μ‖ := by rw [he.integral_mul_inv_mul]
    _ ≤ ∫ z, ‖e z‖ * ‖e (z⁻¹ * y)‖ ∂μ := by
      simpa only [norm_mul] using norm_integral_le_integral_norm fun z => e z * e (z⁻¹ * y)
    _ ≤ (∫ z, ‖e z‖ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) *
        (∫ z, ‖e (z⁻¹ * y)‖ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) :=
      integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two (by simpa using he.memLp_two)
        (by simpa using hmem)
    _ = ‖e 1‖ := by
      rw [htrans, ← Real.sqrt_eq_rpow, Real.mul_self_sqrt hA,
        he.norm_apply_one_eq_integral_norm_sq]
      simp only [Real.rpow_two]

/-- An idempotent kernel as a bounded continuous function, bounded by {lean}`‖e 1‖`. -/
def toBCF [MeasurableMul G] [μ.IsMulLeftInvariant] (he : IsIdempotentKernel e μ) : G →ᵇ ℂ :=
  .ofNormedAddCommGroup e he.continuous _ he.norm_apply_le

@[simp]
theorem coe_toBCF [MeasurableMul G] [μ.IsMulLeftInvariant] (he : IsIdempotentKernel e μ) :
    ⇑he.toBCF = e :=
  (rfl)

/-- The sup norm of an idempotent kernel is its value {lean}`‖e 1‖` at $`1`. -/
@[simp]
theorem norm_toBCF_eq [MeasurableMul G] [μ.IsMulLeftInvariant] (he : IsIdempotentKernel e μ) :
    ‖he.toBCF‖ = ‖e 1‖ :=
  le_antisymm (BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ (norm_nonneg _) _)
    (he.toBCF.norm_coe_le_norm 1)

section Reproduced

variable [MeasurableMul G] [MeasurableInv G] [μ.IsMulLeftInvariant] [μ.IsInvInvariant]
  {x : G → ℂ}

/-- An integrable function {lean}`x` with $`e \star x = x`, that is
{lean}`∫ a, x a⁻¹ * e (y * a) ∂μ = x y` for all {lean}`y`, is bounded:
{lean}`‖x y‖ ≤ ‖e 1‖ * ∫ a, ‖x a‖ ∂μ`. -/
theorem norm_le_of_convolution_eq (he : IsIdempotentKernel e μ) (hx : Integrable x μ)
    (hex : ∀ y, ∫ a, x a⁻¹ * e (y * a) ∂μ = x y) (y : G) :
    ‖x y‖ ≤ ‖e 1‖ * ∫ a, ‖x a‖ ∂μ := by
  have h := norm_integral_smul_le hx.comp_inv (Eventually.of_forall fun a =>
    he.toBCF.norm_coe_le_norm (y * a))
  simp only [smul_eq_mul, coe_toBCF, hex] at h
  rw [integral_inv_eq_self (fun a => ‖x a‖) μ] at h
  rw [mul_comm]
  exact h.trans (mul_le_mul_of_nonneg_left he.norm_toBCF_eq.le
    (integral_nonneg fun _ => norm_nonneg _))

/-- An integrable function {lean}`x` with $`e \star x = x` is
$`\rho(x \circ \operatorname{inv})(e)`, for the operator $`\rho` of
{name}`TauCeti.rightRegularIntegral`. -/
theorem coe_rightRegularIntegral_comp_inv_toBCF [SeparatelyContinuousMul G]
    [OpensMeasurableSpace G] [FirstCountableTopology G] (he : IsIdempotentKernel e μ)
    (hx : Integrable x μ) (hex : ∀ y, ∫ a, x a⁻¹ * e (y * a) ∂μ = x y) :
    ⇑(rightRegularIntegral (fun a => x a⁻¹) μ he.toBCF) = x := funext fun y => by
  rw [rightRegularIntegral_apply hx.comp_inv, coe_toBCF, hex]

/-- An integrable function {lean}`x` with $`e \star x = x` is continuous: it is
$`\rho(x \circ \operatorname{inv})(e)`, for the operator $`\rho` of
{name}`TauCeti.rightRegularIntegral`. Beyond the hypotheses of the boundedness statement
{name}`TauCeti.IsIdempotentKernel.norm_le_of_convolution_eq`, this needs separately continuous
multiplication, measurable open sets and a first countable {lean}`G`. -/
theorem continuous_of_convolution_eq [SeparatelyContinuousMul G] [OpensMeasurableSpace G]
    [FirstCountableTopology G] (he : IsIdempotentKernel e μ) (hx : Integrable x μ)
    (hex : ∀ y, ∫ a, x a⁻¹ * e (y * a) ∂μ = x y) : Continuous x := by
  exact he.coe_rightRegularIntegral_comp_inv_toBCF hx hex ▸ (rightRegularIntegral _ μ _).continuous

end Reproduced

variable [IsTopologicalGroup G] [FirstCountableTopology G] [BorelSpace G] [MeasurableMul₂ G]
  [μ.IsMulLeftInvariant] [SFinite μ]

/-- The operator $`\rho(e)` of an idempotent kernel is idempotent, for an s-finite left-invariant
measure {lean}`μ`. -/
theorem isIdempotentElem_rightRegularIntegral (he : IsIdempotentKernel e μ) :
    IsIdempotentElem (rightRegularIntegral e μ) :=
  TauCeti.isIdempotentElem_rightRegularIntegral (Eventually.of_forall he.integral_mul_inv_mul)

/-- *The sandwich law of an idempotent kernel*:
$`\rho(e) R_x \rho(e) = (e x^{-1} / e 1) \cdot \rho(e)` for the right translation
$`(R_x(F))(y) = F(y \cdot x)` and an s-finite left-invariant measure {lean}`μ`, the operator form of
$`e \star \delta_x \star e = (e(x^{-1}) / e(1)) \cdot e`. -/
theorem rightRegularIntegral_compContinuous_mulRight_rightRegularIntegral
    (he : IsIdempotentKernel e μ) (F : G →ᵇ ℂ) (x : G) :
    rightRegularIntegral e μ ((rightRegularIntegral e μ F).compContinuous
        (ContinuousMap.mulRight x)) = (e x⁻¹ / e 1) • rightRegularIntegral e μ F := by
  have he' : Integrable (fun g => e (x⁻¹ * g)) μ := he.integrable.comp_mul_left x⁻¹
  -- Right translation by `x` of `ρ(e) F` is `ρ` of the left translate `e (x⁻¹ * ·)`.
  have hR : (rightRegularIntegral e μ F).compContinuous (ContinuousMap.mulRight x) =
      rightRegularIntegral (fun g => e (x⁻¹ * g)) μ F := by
    ext y
    rw [BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mulRight,
      rightRegularIntegral_apply_mul he.integrable, rightRegularIntegral_apply he']
  ext y
  rw [hR, rightRegularIntegral_rightRegularIntegral_apply he.integrable he',
    smul_apply,
    rightRegularIntegral_apply he.integrable, smul_eq_mul, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun k => ?_)
  simp only [← mul_assoc, ← mul_inv_rev, he.integral_mul_mul_inv_mul]

/-- *The sandwich law on a function fixed by $`\rho(e)`*: if $`\rho(e) F = F`, then
{lean}`∫ g, e g * F (x * g * h) ∂μ = conj (e h) / e 1 * F x`. -/
theorem integral_mul_apply_mul_mul_eq (he : IsIdempotentKernel e μ) {F : G →ᵇ ℂ}
    (hF : rightRegularIntegral e μ F = F) (x h : G) :
    ∫ g, e g * F (x * g * h) ∂μ = conj (e h) / e 1 * F x := by
  have htranslate := congrFun (congrArg DFunLike.coe
    (he.rightRegularIntegral_compContinuous_mulRight_rightRegularIntegral F h)) x
  rw [hF] at htranslate
  simpa only [rightRegularIntegral_apply he.integrable,
    BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mulRight,
    smul_apply, smul_eq_mul, he.apply_inv] using htranslate

/-- A bounded continuous function {lean}`K` reproduced by {lean}`e` from the left and from the
right, {lean}`K t = ∫ s, e s * K (s * t) ∂μ` and {lean}`K t = ∫ s, e s * K (t * s) ∂μ`, is the
multiple {lean}`K t = e t⁻¹ / e 1 * K 1` of the reflected kernel $`t \mapsto e t^{-1}`. This is the
minimality of the idempotent {lean}`e`, read on functions reproduced by {lean}`e` on both sides; it
is the sandwich law
{name}`TauCeti.IsIdempotentKernel.rightRegularIntegral_compContinuous_mulRight_rightRegularIntegral`
evaluated at $`1`. -/
theorem eq_div_mul_of_integral_mul_eq (he : IsIdempotentKernel e μ) {K : G → ℂ}
    (hKc : Continuous K) {C : ℝ} (hKb : ∀ t, ‖K t‖ ≤ C) (hL : ∀ t, K t = ∫ s, e s * K (s * t) ∂μ)
    (hR : ∀ t, K t = ∫ s, e s * K (t * s) ∂μ) (t : G) : K t = e t⁻¹ / e 1 * K 1 := by
  set Kb : G →ᵇ ℂ := .ofNormedAddCommGroup K hKc C hKb
  have hρ : rightRegularIntegral e μ Kb = Kb := by
    ext y
    simp [rightRegularIntegral_apply he.integrable, Kb, ← hR]
  -- Reproduction from the left and the sandwich law at `x = 1`.
  rw [hL t, he.apply_inv]
  simpa only [Kb, BoundedContinuousFunction.coe_ofNormedAddCommGroup, one_mul] using
    he.integral_mul_apply_mul_mul_eq hρ 1 t

end IsIdempotentKernel

end TauCeti
