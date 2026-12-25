/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.QuadraticAlgebra.Int
public import Mathlib.Algebra.QuadraticAlgebra.NormDeterminant
public import Mathlib.RingTheory.Norm.Defs
public import TauCeti.NumberTheory.NumberField.Quadratic.ComplexEmbedding

import TauCeti.Algebra.QuadraticAlgebra.Basic
import TauCeti.Algebra.QuadraticAlgebra.Star
import scripts.DocRoles

set_option doc.verso true

/-!
# The two complex algebra maps of $`\mathbb{Q}[\sqrt{r}]` and the coordinate bound

For every rational $`r`, the quadratic algebra
$`\operatorname{QuadraticAlgebra}(\mathbb{Q}, r, 0) = \mathbb{Q}[\omega]/(\omega^2 - r)` has two
$`\mathbb{Q}`-algebra maps to $`\mathbb{C}`, $`\sigma_+` and $`\sigma_-`, sending the generator
$`\omega` to the two complex square roots $`\pm s` of $`r`, where
{forward_lean}`s = QuadraticAlgebra.sqrtRadicand r` is $`\sqrt{r}` for $`r \ge 0` and
$`\sqrt{-r} \cdot i` for $`r < 0`. Every $`\mathbb{Q}`-algebra map to $`\mathbb{C}` is one of them,
for every $`r`, since it sends $`\omega` to a square root of $`r`. The two maps are distinct exactly
when $`r \ne 0`, and they are injective exactly when $`r` is not a square in $`\mathbb{Q}`. Only in
that case is {forward_lean}`QuadraticAlgebra ℚ r 0` the quadratic field $`\mathbb{Q}(\sqrt{r})` and
are $`\sigma_+`, $`\sigma_-` its two complex embeddings.

The main result is the archimedean coordinate bound: for every $`\mathbb{Q}`-algebra map
{forward_lean}`σ : QuadraticAlgebra ℚ r 0 →ₐ[ℚ] ℂ` and every $`z = u + v\omega`,
$`\|\sigma z\| \le |u| + |v| \sqrt{|}r|`. It needs no nonsquare hypothesis, and specializes to the
presented order $`\mathbb{Z}[\sqrt{r}]` for an integer $`r` through the inclusion
{forward_lean}`QuadraticAlgebra ℤ r 0 → QuadraticAlgebra ℚ r 0`. Conversely the coordinates are
recovered from the two maps, with $`|u|` and $`|v| \sqrt{|}r|` bounded by the mean of
$`\|\sigma_+ z\|` and $`\|\sigma_- z\|`.

For $`r \le 0` the map $`\sigma_+` is the distinguished map
{name}`QuadraticAlgebra.complexEmbedding`, and $`\sigma_-` is its complex conjugate. For $`r \ge 0`
both take real values, and they are exchanged by the quadratic involution {name}`star`, which is
then not complex conjugation.

## Main definitions and results

* {forward_lean}`QuadraticAlgebra.sqrtRadicand r`: the complex square root of $`r` used for
  $`\sigma_+`.
* {forward_lean}`QuadraticAlgebra.sqrtEmbedding r`,
  {forward_lean}`QuadraticAlgebra.negSqrtEmbedding r`: the algebra maps
  $`\sigma_+ : \omega \mapsto s` and $`\sigma_- : \omega \mapsto -s`, which coincide at $`r = 0`.
* {forward}`QuadraticAlgebra.norm_embedding_le`: $`\|\sigma z\| \le |u| + |v| \sqrt{|}r|` for every
  $`\mathbb{Q}`-algebra map $`\sigma`.
* {forward}`QuadraticAlgebra.algHom_algebraMap_eq`,
  {forward}`QuadraticAlgebra.sqrtEmbedding_algebraMap_eq`,
  {forward}`QuadraticAlgebra.negSqrtEmbedding_algebraMap_eq`: coordinate formulas for $`\sigma`,
  $`\sigma_+`, and $`\sigma_-` on $`\mathbb{Z}[\sqrt{r}]`.
* {forward}`QuadraticAlgebra.norm_embedding_algebraMap_le`: the same bound on
  $`\mathbb{Z}[\sqrt{r}]`.
* {forward}`QuadraticAlgebra.algHom_eq_sqrtEmbedding_or_eq_negSqrtEmbedding`: every
  $`\mathbb{Q}`-algebra map to $`\mathbb{C}` is $`\sigma_+` or $`\sigma_-`.
* {forward}`QuadraticAlgebra.algHom_injective_iff`: such a map is injective exactly when $`r` is not
  a square.
* {forward}`QuadraticAlgebra.negSqrtEmbedding_eq_comp_starAlgEquiv`:
  $`\sigma_- = \sigma_+ \circ \operatorname{star}`.
* {forward}`QuadraticAlgebra.sqrtEmbedding_mul_negSqrtEmbedding`,
  {forward}`QuadraticAlgebra.sqrtEmbedding_add_negSqrtEmbedding`:
  $`\sigma_+(z) \cdot \sigma_-(z) = \operatorname{norm}(z)` and
  $`\sigma_+(z) + \sigma_-(z) = \operatorname{trace}(z)`; by
  {forward}`QuadraticAlgebra.sqrtEmbedding_mul_negSqrtEmbedding_eq_algebraNorm` the product is also
  the algebra norm {forward_lean}`Algebra.norm ℚ (z : QuadraticAlgebra ℚ r 0)`, which for nonsquare
  $`r` is the field norm of $`\mathbb{Q}(\sqrt{r})/\mathbb{Q}`.
* {forward}`QuadraticAlgebra.abs_re_le`, {forward}`QuadraticAlgebra.abs_im_le`: coordinate recovery
  bounds.
* {forward}`QuadraticAlgebra.sqrtEmbedding_ne_negSqrtEmbedding`: $`\sigma_+ \ne \sigma_-` for
  $`r \ne 0`.
* {forward}`QuadraticAlgebra.isReal_sqrtEmbedding`: for a nonsquare $`r \ge 0` the embedding
  $`\sigma_+` of the field $`\mathbb{Q}(\sqrt{r})` is real.
* {forward}`QuadraticAlgebra.forall_norm_sq_sqrtEmbedding_eq_norm_iff`:
  $`\|\sigma_+(z)\|^2 = \operatorname{norm}(z)` for every $`z` exactly when $`r \le 0`.
-/

public section

open Complex ComplexConjugate NumberField

namespace QuadraticAlgebra

/-- The complex square root of a rational number {lean}`r` used to map
{lean}`QuadraticAlgebra ℚ r 0` to $`\mathbb{C}`: $`\sqrt{r}` if $`r \ge 0` and $`\sqrt{-r} \cdot i`
if $`r < 0`. Both formulas give $`0` at $`r = 0`. -/
noncomputable def sqrtRadicand (r : ℚ) : ℂ :=
  if 0 ≤ r then (√(r : ℝ) : ℂ) else (√(-(r : ℝ)) : ℂ) * I

variable {r : ℚ}

theorem sqrtRadicand_of_nonneg (hr : 0 ≤ r) : sqrtRadicand r = (√(r : ℝ) : ℂ) := by
  simp [sqrtRadicand, hr]

theorem sqrtRadicand_of_nonpos (hr : r ≤ 0) : sqrtRadicand r = (√(-(r : ℝ)) : ℂ) * I := by
  rcases hr.lt_or_eq with hr | rfl
  · simp [sqrtRadicand, hr.not_ge]
  · simp [sqrtRadicand]

variable (r) in
@[simp] theorem sqrtRadicand_mul_self : sqrtRadicand r * sqrtRadicand r = r := by
  rcases le_total 0 r with hr | hr
  · rw [sqrtRadicand_of_nonneg hr, ← ofReal_mul, Real.mul_self_sqrt (by exact_mod_cast hr)]
    simp
  · rw [sqrtRadicand_of_nonpos hr, ← complexEmbedding_omega hr, ← map_mul,
      omega_mul_omega_eq_algebraMap]
    simp

variable (r) in
@[simp] theorem norm_sqrtRadicand : ‖sqrtRadicand r‖ = √|(r : ℝ)| := by
  rcases le_total 0 r with hr | hr
  · have hr' : (0 : ℝ) ≤ r := by exact_mod_cast hr
    rw [sqrtRadicand_of_nonneg hr, norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      abs_of_nonneg hr']
  · have hr' : (r : ℝ) ≤ 0 := by exact_mod_cast hr
    rw [sqrtRadicand_of_nonpos hr, norm_mul, norm_I, mul_one, norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), abs_of_nonpos hr']

@[simp] theorem sqrtRadicand_eq_zero_iff : sqrtRadicand r = 0 ↔ r = 0 := by
  rw [← norm_eq_zero, norm_sqrtRadicand, Real.sqrt_eq_zero (abs_nonneg _), abs_eq_zero,
    Rat.cast_eq_zero]

/-- For $`r \ge 0` the chosen square root is real. -/
@[simp] theorem im_sqrtRadicand (hr : 0 ≤ r) : (sqrtRadicand r).im = 0 := by
  simp [sqrtRadicand_of_nonneg hr]

/-- For $`r \le 0` the chosen square root is purely imaginary. -/
@[simp] theorem conj_sqrtRadicand (hr : r ≤ 0) : conj (sqrtRadicand r) = -sqrtRadicand r := by
  simp [sqrtRadicand_of_nonpos hr]

variable (r)

/-- The $`\mathbb{Q}`-algebra map $`\sigma_+` from {lean}`QuadraticAlgebra ℚ r 0` to $`\mathbb{C}`
sending $`\omega` to {lean}`sqrtRadicand r`. It is an embedding of the field $`\mathbb{Q}(\sqrt{r})`
when {lean}`r` is not a square. -/
noncomputable def sqrtEmbedding : QuadraticAlgebra ℚ r 0 →ₐ[ℚ] ℂ :=
  lift ⟨sqrtRadicand r, by simp [Rat.smul_def]⟩

/-- The $`\mathbb{Q}`-algebra map $`\sigma_-` from {lean}`QuadraticAlgebra ℚ r 0` to $`\mathbb{C}`
sending $`\omega` to {lean}`-sqrtRadicand r`. It is an embedding of the field
$`\mathbb{Q}(\sqrt{r})` when {lean}`r` is not a square, and equals $`\sigma_+` when $`r = 0`. -/
noncomputable def negSqrtEmbedding : QuadraticAlgebra ℚ r 0 →ₐ[ℚ] ℂ :=
  lift ⟨-sqrtRadicand r, by simp [Rat.smul_def]⟩

@[simp] theorem sqrtEmbedding_omega : sqrtEmbedding r ω = sqrtRadicand r := by
  simp [sqrtEmbedding]

@[simp] theorem negSqrtEmbedding_omega : negSqrtEmbedding r ω = -sqrtRadicand r := by
  simp [negSqrtEmbedding]

theorem sqrtEmbedding_apply (z : QuadraticAlgebra ℚ r 0) :
    sqrtEmbedding r z = z.re + z.im * sqrtRadicand r := by
  simp [sqrtEmbedding, Rat.smul_def]

theorem negSqrtEmbedding_apply (z : QuadraticAlgebra ℚ r 0) :
    negSqrtEmbedding r z = z.re - z.im * sqrtRadicand r := by
  simp [negSqrtEmbedding, Rat.smul_def, sub_eq_add_neg]

/-- *$`\sigma_- = \sigma_+ \circ \operatorname{star}`*, for every {lean}`r`. -/
theorem negSqrtEmbedding_eq_comp_starAlgEquiv :
    negSqrtEmbedding r = (sqrtEmbedding r).comp (starAlgEquiv : _ ≃ₐ[ℚ] _).toAlgHom :=
  algHom_ext (by simp)

theorem negSqrtEmbedding_apply_eq_sqrtEmbedding_star (z : QuadraticAlgebra ℚ r 0) :
    negSqrtEmbedding r z = sqrtEmbedding r (star z) := by
  rw [negSqrtEmbedding_eq_comp_starAlgEquiv]
  rfl

/-- *$`\sigma_+(z) \cdot \sigma_-(z) = \operatorname{norm}(z)`*, for every {lean}`r`. -/
theorem sqrtEmbedding_mul_negSqrtEmbedding (z : QuadraticAlgebra ℚ r 0) :
    sqrtEmbedding r z * negSqrtEmbedding r z = ((QuadraticAlgebra.norm z : ℚ) : ℂ) := by
  rw [negSqrtEmbedding_apply_eq_sqrtEmbedding_star, ← map_mul, ← algebraMap_norm_eq_mul_star,
    AlgHom.commutes, eq_ratCast]

/-- *$`\sigma_+ z \cdot \sigma_- z` is the algebra norm.* The product of the two maps is
{lean}`Algebra.norm ℚ z`, the determinant of multiplication by {lean}`z`, which for nonsquare
{lean}`r` is the norm of the field extension $`\mathbb{Q}(\sqrt{r})/\mathbb{Q}`. -/
theorem sqrtEmbedding_mul_negSqrtEmbedding_eq_algebraNorm (z : QuadraticAlgebra ℚ r 0) :
    sqrtEmbedding r z * negSqrtEmbedding r z = (Algebra.norm ℚ z : ℂ) := by
  have h : Algebra.norm ℚ z = QuadraticAlgebra.norm z := by
    rw [Algebra.norm_apply, ← det_toLinearMap_eq_norm]
    rfl
  rw [h, sqrtEmbedding_mul_negSqrtEmbedding]

/-- *$`\sigma_+(z) + \sigma_-(z) = \operatorname{trace}(z)`*, for every {lean}`r`. -/
theorem sqrtEmbedding_add_negSqrtEmbedding (z : QuadraticAlgebra ℚ r 0) :
    sqrtEmbedding r z + negSqrtEmbedding r z = ((QuadraticAlgebra.trace z : ℚ) : ℂ) := by
  rw [negSqrtEmbedding_apply_eq_sqrtEmbedding_star, ← map_add, ← algebraMap_trace_eq_add_star,
    AlgHom.commutes, eq_ratCast]

/-- Coordinate recovery for the first coordinate: $`u = (\sigma_+ z + \sigma_- z) / 2`. -/
theorem re_eq_sqrtEmbedding_add_negSqrtEmbedding (z : QuadraticAlgebra ℚ r 0) :
    (z.re : ℂ) = (sqrtEmbedding r z + negSqrtEmbedding r z) / 2 := by
  rw [sqrtEmbedding_apply, negSqrtEmbedding_apply]
  ring

/-- Coordinate recovery for the second coordinate: $`v s = (\sigma_+ z - \sigma_- z) / 2`. -/
theorem im_mul_sqrtRadicand_eq (z : QuadraticAlgebra ℚ r 0) :
    (z.im : ℂ) * sqrtRadicand r = (sqrtEmbedding r z - negSqrtEmbedding r z) / 2 := by
  rw [sqrtEmbedding_apply, negSqrtEmbedding_apply]
  ring

variable {r}

/-- Coordinate recovery for the second coordinate, for $`r \ne 0`:
$`v = (\sigma_+ z - \sigma_- z) / (2 s)`. -/
theorem im_eq_sqrtEmbedding_sub_negSqrtEmbedding (hr : r ≠ 0) (z : QuadraticAlgebra ℚ r 0) :
    (z.im : ℂ) = (sqrtEmbedding r z - negSqrtEmbedding r z) / (2 * sqrtRadicand r) := by
  have hs : sqrtRadicand r ≠ 0 := sqrtRadicand_eq_zero_iff.not.mpr hr
  rw [eq_div_iff (mul_ne_zero two_ne_zero hs), sqrtEmbedding_apply, negSqrtEmbedding_apply]
  ring

/-- The first coordinate is bounded by the mean of the two maps:
$`|u| \le (\|\sigma_+ z\| + \|\sigma_- z\|)/2`.
-/
theorem abs_re_le (z : QuadraticAlgebra ℚ r 0) :
    |(z.re : ℝ)| ≤ (‖sqrtEmbedding r z‖ + ‖negSqrtEmbedding r z‖) / 2 := by
  rw [← norm_ratCast, re_eq_sqrtEmbedding_add_negSqrtEmbedding, norm_div, Complex.norm_two]
  gcongr
  exact norm_add_le _ _

/-- The second coordinate, scaled by $`\sqrt{|}r|`, is bounded by the mean of the two maps:
$`|v| \sqrt{|}r| \le (\|\sigma_+ z\| + \|\sigma_- z\|)/2`. -/
theorem abs_im_mul_sqrt_le (z : QuadraticAlgebra ℚ r 0) :
    |(z.im : ℝ)| * √|(r : ℝ)| ≤ (‖sqrtEmbedding r z‖ + ‖negSqrtEmbedding r z‖) / 2 := by
  rw [← norm_ratCast, ← norm_sqrtRadicand r, ← norm_mul, im_mul_sqrtRadicand_eq, norm_div,
    Complex.norm_two]
  gcongr
  exact norm_sub_le _ _

/-- For $`r \ne 0`, the second coordinate is bounded by the two maps:
$`|v| \le (\|\sigma_+ z\| + \|\sigma_- z\|)/(2 \sqrt{|}r|)`. -/
theorem abs_im_le (hr : r ≠ 0) (z : QuadraticAlgebra ℚ r 0) :
    |(z.im : ℝ)| ≤ (‖sqrtEmbedding r z‖ + ‖negSqrtEmbedding r z‖) / (2 * √|(r : ℝ)|) := by
  rw [le_div_iff₀ (by positivity)]
  linarith [abs_im_mul_sqrt_le z]

/-- *Every $`\mathbb{Q}`-algebra map {lean}`QuadraticAlgebra ℚ r 0 → ℂ` is $`\sigma_+` or
$`\sigma_-`*, for every rational {lean}`r`: it sends $`\omega` to a square root of {lean}`r`. -/
theorem algHom_eq_sqrtEmbedding_or_eq_negSqrtEmbedding (σ : QuadraticAlgebra ℚ r 0 →ₐ[ℚ] ℂ) :
    σ = sqrtEmbedding r ∨ σ = negSqrtEmbedding r := by
  simpa only [negSqrtEmbedding_eq_comp_starAlgEquiv] using
    σ.eq_or_eq_comp_starAlgEquiv (sqrtEmbedding r)

/-- A $`\mathbb{Q}`-algebra map {lean}`QuadraticAlgebra ℚ r 0 → ℂ` sends $`\omega` to a complex
number of norm $`\sqrt{|}r|`. -/
theorem norm_apply_omega (σ : QuadraticAlgebra ℚ r 0 →ₐ[ℚ] ℂ) : ‖σ ω‖ = √|(r : ℝ)| := by
  rcases algHom_eq_sqrtEmbedding_or_eq_negSqrtEmbedding σ with rfl | rfl <;> simp

/-- *The coordinate bound for a complex algebra map.* For every $`\mathbb{Q}`-algebra map
{lean}`σ : QuadraticAlgebra ℚ r 0 → ℂ` and every $`z = u + v\omega`,
$`\|\sigma z\| \le |u| + |v| \sqrt{|}r|`. No nonsquare hypothesis is needed. -/
theorem norm_embedding_le (σ : QuadraticAlgebra ℚ r 0 →ₐ[ℚ] ℂ) (z : QuadraticAlgebra ℚ r 0) :
    ‖σ z‖ ≤ |(z.re : ℝ)| + |(z.im : ℝ)| * √|(r : ℝ)| := by
  rw [algHom_apply, eq_ratCast, Rat.smul_def, ← norm_ratCast, ← norm_ratCast,
    ← norm_apply_omega σ, ← norm_mul]
  exact norm_add_le _ _

/-- Coordinate evaluation of a $`\mathbb{Q}`-algebra map {lean}`QuadraticAlgebra ℚ r 0 →ₐ[ℚ] ℂ` on
the presented order $`\mathbb{Z}[\sqrt{r}]`. -/
theorem algHom_algebraMap_eq {r : ℤ} (σ : QuadraticAlgebra ℚ r 0 →ₐ[ℚ] ℂ)
    (z : QuadraticAlgebra ℤ r 0) :
    σ (algebraMap (QuadraticAlgebra ℤ r 0) (QuadraticAlgebra ℚ r ((0 : ℤ) : ℚ)) z) =
      (z.re : ℂ) + (z.im : ℂ) * σ ω := by
  rw [algHom_apply, eq_ratCast, Rat.smul_def,
    QuadraticAlgebra.Int.re_algebraMap (a := r) (b := 0),
    QuadraticAlgebra.Int.im_algebraMap (a := r) (b := 0)]
  simp only [Rat.cast_intCast]

/-- Coordinate evaluation of {name}`QuadraticAlgebra.sqrtEmbedding` on $`\mathbb{Z}[\sqrt{r}]`. -/
theorem sqrtEmbedding_algebraMap_eq (r : ℤ) (z : QuadraticAlgebra ℤ r 0) :
    sqrtEmbedding (r : ℚ)
        (algebraMap (QuadraticAlgebra ℤ r 0) (QuadraticAlgebra ℚ r ((0 : ℤ) : ℚ)) z) =
      (z.re : ℂ) + (z.im : ℂ) * sqrtRadicand r := by
  rw [algHom_algebraMap_eq, sqrtEmbedding_omega]

/-- Coordinate evaluation of {name}`QuadraticAlgebra.negSqrtEmbedding` on $`\mathbb{Z}[\sqrt{r}]`.
-/
theorem negSqrtEmbedding_algebraMap_eq (r : ℤ) (z : QuadraticAlgebra ℤ r 0) :
    negSqrtEmbedding (r : ℚ)
        (algebraMap (QuadraticAlgebra ℤ r 0) (QuadraticAlgebra ℚ r ((0 : ℤ) : ℚ)) z) =
      (z.re : ℂ) - (z.im : ℂ) * sqrtRadicand r := by
  rw [algHom_algebraMap_eq, negSqrtEmbedding_omega, mul_neg, ← sub_eq_add_neg]

/-- *The coordinate bound on $`\mathbb{Z}[\sqrt{r}]`.* For an integer {lean}`r`, every
$`\mathbb{Q}`-algebra map {lean}`σ : QuadraticAlgebra ℚ r 0 → ℂ` and every $`z = u + v\omega` in the
presented order {lean}`QuadraticAlgebra ℤ r 0`, $`\|\sigma z\| \le |u| + |v| \sqrt{|}r|`. -/
theorem norm_embedding_algebraMap_le {r : ℤ} (σ : QuadraticAlgebra ℚ r 0 →ₐ[ℚ] ℂ)
    (z : QuadraticAlgebra ℤ r 0) :
    ‖σ (algebraMap (QuadraticAlgebra ℤ r 0) (QuadraticAlgebra ℚ r ((0 : ℤ) : ℚ)) z)‖ ≤
      |(z.re : ℝ)| + |(z.im : ℝ)| * √|(r : ℝ)| := by
  have h : ‖σ (algebraMap (QuadraticAlgebra ℤ r 0) (QuadraticAlgebra ℚ r ((0 : ℤ) : ℚ)) z)‖ ≤
      |((z.re : ℚ) : ℝ)| + |((z.im : ℚ) : ℝ)| * √|((r : ℚ) : ℝ)| :=
    norm_embedding_le σ _
  simpa only [Rat.cast_intCast] using h

/-- *Injectivity of the algebra maps.* A $`\mathbb{Q}`-algebra map
{lean}`QuadraticAlgebra ℚ r 0 → ℂ` is injective exactly when {lean}`r` is not a square in
$`\mathbb{Q}`. For a square $`r = t^2` it sends $`\omega - t` or $`\omega + t` to $`0`. -/
theorem algHom_injective_iff (σ : QuadraticAlgebra ℚ r 0 →ₐ[ℚ] ℂ) :
    Function.Injective σ ↔ ¬ IsSquare r := by
  refine ⟨fun hσ ⟨t, ht⟩ => ?_, fun hr => ?_⟩
  · have h : σ ω * σ ω = (t : ℂ) * t := by
      rw [← map_mul, omega_mul_omega_eq_algebraMap]
      simp [ht]
    rcases mul_self_eq_mul_self_iff.mp h with h | h
    · have h0 : σ (ω - algebraMap ℚ _ t) = σ 0 := by simp [h]
      simpa [QuadraticAlgebra.ext_iff] using hσ h0
    · have h0 : σ (ω + algebraMap ℚ _ t) = σ 0 := by simp [h]
      simpa [QuadraticAlgebra.ext_iff] using hσ h0
  · have : Fact (¬ IsSquare r) := ⟨hr⟩
    exact σ.injective

theorem sqrtEmbedding_injective [Fact (¬ IsSquare r)] : Function.Injective (sqrtEmbedding r) :=
  (algHom_injective_iff _).mpr Fact.out

theorem negSqrtEmbedding_injective [Fact (¬ IsSquare r)] :
    Function.Injective (negSqrtEmbedding r) :=
  (algHom_injective_iff _).mpr Fact.out

/-- For $`r \ne 0`, the two algebra maps are distinct; at $`r = 0` they coincide. -/
theorem sqrtEmbedding_ne_negSqrtEmbedding (hr : r ≠ 0) :
    sqrtEmbedding r ≠ negSqrtEmbedding r := by
  intro h
  have h0 : sqrtRadicand r = -sqrtRadicand r := by
    simpa using AlgHom.congr_fun h ω
  exact sqrtRadicand_eq_zero_iff.not.mpr hr (CharZero.eq_neg_self_iff.mp h0)

/-! ### Comparison with complex conjugation and the distinguished algebra map -/

/-- For $`r \le 0`, $`\sigma_+` is the distinguished algebra map {name}`complexEmbedding`. -/
theorem sqrtEmbedding_eq_complexEmbedding (hr : r ≤ 0) :
    sqrtEmbedding r = complexEmbedding hr :=
  algHom_ext (by simp [sqrtRadicand_of_nonpos hr])

/-- For $`r \le 0`, $`\sigma_-` is the complex conjugate of $`\sigma_+`. -/
theorem negSqrtEmbedding_apply_eq_conj (hr : r ≤ 0) (z : QuadraticAlgebra ℚ r 0) :
    negSqrtEmbedding r z = conj (sqrtEmbedding r z) := by
  simp [sqrtEmbedding_apply, negSqrtEmbedding_apply, conj_sqrtRadicand hr, sub_eq_add_neg]

/-- For $`r \ge 0`, $`\sigma_+` takes real values. -/
@[simp] theorem im_sqrtEmbedding (hr : 0 ≤ r) (z : QuadraticAlgebra ℚ r 0) :
    (sqrtEmbedding r z).im = 0 := by
  simp [sqrtEmbedding_apply, im_sqrtRadicand hr]

/-- For $`r \ge 0`, $`\sigma_-` takes real values. -/
@[simp] theorem im_negSqrtEmbedding (hr : 0 ≤ r) (z : QuadraticAlgebra ℚ r 0) :
    (negSqrtEmbedding r z).im = 0 := by
  simp [negSqrtEmbedding_apply, im_sqrtRadicand hr]

/-- For a nonsquare $`r > 0`, $`\sigma_+` is a real embedding of the field $`\mathbb{Q}(\sqrt{r})`.
-/
theorem isReal_sqrtEmbedding [Fact (¬ IsSquare r)] (hr : 0 ≤ r) :
    ComplexEmbedding.IsReal (sqrtEmbedding r : QuadraticAlgebra ℚ r 0 →+* ℂ) :=
  ComplexEmbedding.isReal_iff.mpr <| RingHom.ext fun z =>
    conj_eq_iff_im.mpr (im_sqrtEmbedding hr z)

/-- For a nonsquare $`r > 0`, $`\sigma_-` is a real embedding of the field $`\mathbb{Q}(\sqrt{r})`.
-/
theorem isReal_negSqrtEmbedding [Fact (¬ IsSquare r)] (hr : 0 ≤ r) :
    ComplexEmbedding.IsReal (negSqrtEmbedding r : QuadraticAlgebra ℚ r 0 →+* ℂ) :=
  ComplexEmbedding.isReal_iff.mpr <| RingHom.ext fun z =>
    conj_eq_iff_im.mpr (im_negSqrtEmbedding hr z)

/-- *$`\|\sigma_+(z)\|^2 = \operatorname{norm}(z)` for every $`z` exactly when $`r \le 0`.* For
$`r \le 0` this is $`\|u + v\sqrt{-r}\, i\|^2 = u^2 - r v^2`; for $`r > 0`,
$`\|\sigma_+(\omega)\|^2 = r \ne -r = \operatorname{norm}(\omega)`. -/
theorem forall_norm_sq_sqrtEmbedding_eq_norm_iff :
    (∀ z : QuadraticAlgebra ℚ r 0, ‖sqrtEmbedding r z‖ ^ 2 = ((QuadraticAlgebra.norm z : ℚ) : ℝ)) ↔
      r ≤ 0 := by
  refine ⟨fun h => ?_, fun hr z => ?_⟩
  · have hω := h ω
    rw [sqrtEmbedding_omega, norm_sqrtRadicand, Real.sq_sqrt (abs_nonneg _)] at hω
    simpa [norm_def] using hω
  · have h1 := sqrtEmbedding_mul_negSqrtEmbedding r z
    rw [negSqrtEmbedding_apply_eq_conj hr, mul_conj] at h1
    rw [← normSq_eq_norm_sq]
    exact_mod_cast h1

end QuadraticAlgebra
