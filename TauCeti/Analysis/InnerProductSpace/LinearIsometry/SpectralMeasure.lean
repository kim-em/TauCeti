/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import TauCeti.Analysis.Bochner.Herglotz
public import TauCeti.Analysis.InnerProductSpace.LinearIsometry.Pow
public import TauCeti.Analysis.Normed.Operator.LinearIsometry.Eigenspace
public import TauCeti.Analysis.Normed.Operator.LinearIsometry.Pow
import TauCeti.Analysis.InnerProductSpace.MeanErgodic.Atoms
import TauCeti.MeasureTheory.Group.Circle
import scripts.DocRoles

set_option doc.verso true

/-!
# Spectral measures of a linear isometry

Let $`U` be a linear isometry of a complex inner product space $`H` and $`f : H`. The correlations
$`\langle U^m f, U^n f \rangle` depend only on $`n - m`, and the sequence
$`n \mapsto \langle f, U^n f \rangle`, extended to negative $`n` by
$`\langle U^{|n|} f, f \rangle = \operatorname{conj} \langle f, U^{|n|} f \rangle`, is positive
definite on $`\mathbb{Z}` ({forward}`LinearIsometry.isPositiveDefiniteSub_inner_pow_apply`). By
Herglotz's theorem it is the moment sequence of a finite measure on the unit circle, the _spectral
measure_ $`\sigma_f` of $`f` ({forward}`LinearIsometry.spectralMeasure`):

$`\langle f, U^n f \rangle = \int z^n \, d\sigma_f(z)` for $`n : \mathbb{N}`.

The spectral measure is the unique finite measure with these moments
({forward}`LinearIsometry.eq_spectralMeasure_iff`), so its properties follow by comparing moments:
it has total mass $`\|f\|^2`, it scales by $`|c|^2` when $`f` is scaled by $`c`, it is unchanged
when $`f` is replaced by $`U f`, it is preserved by isometries intertwining two isometries, and it
satisfies the parallelogram law $`\sigma_{f + g} + \sigma_{f - g} = 2 (\sigma_f + \sigma_g)`. For an
eigenvector $`U f = a f` it is the point mass $`\|f\|^2 \delta_a`, and in general on a Hilbert space
its mass at a point $`a` of the circle is the squared norm of the projection of $`f` onto the
eigenspace of $`U` for $`a`. For the Koopman isometry of a measure-preserving map these are the
spectral measures through which weak mixing and mixing are read off the spectrum.

## Main declarations

* {forward}`LinearIsometry.isPositiveDefiniteSub_inner_pow_apply`: the correlation sequence is
  positive definite.
* {forward}`LinearIsometry.spectralMeasure`: the spectral measure of a vector for a linear isometry.
* {forward}`LinearIsometry.integral_pow_spectralMeasure`,
  {forward}`LinearIsometry.integral_zpow_spectralMeasure`,
  {forward}`LinearIsometry.inner_pow_apply_pow_apply_eq_integral`: its moments.
* {forward}`LinearIsometry.eq_spectralMeasure_iff`: its characterization by the moments.
* {forward}`LinearIsometry.spectralMeasure_univ`: its total mass is $`\|f\|^2`, so it vanishes
  exactly when $`f = 0` ({forward}`LinearIsometry.spectralMeasure_eq_zero_iff`).
* {forward}`LinearIsometry.spectralMeasure_map`,
  {forward}`LinearIsometry.spectralMeasure_pow_apply`: invariance along the orbit of $`f`.
* {forward}`LinearIsometry.spectralMeasure_map_of_comp_eq_comp`: invariance under intertwining
  isometries.
* {forward}`LinearIsometry.spectralMeasure_add_of_forall_inner_pow_apply_eq_zero`: additivity on
  vectors with mutually orthogonal orbits.
* {forward}`LinearIsometry.spectralMeasure_add_add_spectralMeasure_sub`,
  {forward}`LinearIsometry.spectralMeasure_add_le`: the parallelogram law and the bound
  $`\sigma_{f + g} \le 2 (\sigma_f + \sigma_g)`.
* {forward}`LinearIsometry.spectralMeasure_eq_smul_dirac`: the spectral measure of an eigenvector.
* {forward}`LinearIsometry.norm_starProjection_eigenspace_sq_eq_measureReal_spectralMeasure_singleton`:
  the atoms of the spectral measure.

## References

* O. Sarig, _Lecture notes on ergodic theory_ (2023), §3.2, for the spectral measures of the
  Koopman operator.
* Y. Katznelson, _An Introduction to Harmonic Analysis_, 3rd ed., Cambridge University Press
  (2004), Chapter I, §7, for Herglotz's theorem.
-/

public section

open ComplexConjugate MeasureTheory Module.End
open scoped InnerProductSpace

namespace LinearIsometry

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (U : H →ₗᵢ[ℂ] H) (f : H)

/-- The correlation sequence of a vector {lean}`f` for a linear isometry {lean}`U`,
$`n \mapsto \langle f, U^n f \rangle` for $`n \ge 0` and $`n \mapsto \langle U^{|n|} f, f \rangle`
for $`n < 0`, is positive definite on $`\mathbb{Z}`. -/
theorem isPositiveDefiniteSub_inner_pow_apply :
    TauCeti.IsPositiveDefiniteSub fun n : ℤ ↦ ⟪(U ^ (-n).toNat) f, (U ^ n.toNat) f⟫_ℂ := by
  -- The quadratic form `∑ᵢ ∑ⱼ cᵢ conj(cⱼ) φ(vᵢ - vⱼ)` is the squared norm of
  -- `∑ᵢ cᵢ U^(vᵢ + K) f` for a large shift `K`.
  rw [TauCeti.isPositiveDefiniteSub_iff_forall_sum_nonneg]
  intro k c v
  -- Shift the points `v i` by `K` to nonnegative exponents `w i`.
  set K : ℤ := ∑ i, |v i|
  set w : Fin k → ℕ := fun i ↦ (v i + K).toNat
  have hw (i : Fin k) : (w i : ℤ) = v i + K := by
    refine Int.toNat_of_nonneg ?_
    have := Finset.single_le_sum (f := fun i ↦ |v i|) (fun i _ ↦ abs_nonneg _) (Finset.mem_univ i)
    have := neg_abs_le (v i)
    linarith
  have hcorr (i j : Fin k) :
      ⟪(U ^ (-(v i - v j)).toNat) f, (U ^ (v i - v j).toNat) f⟫_ℂ =
        ⟪(U ^ w j) f, (U ^ w i) f⟫_ℂ := by
    rw [U.inner_pow_apply_pow_apply_eq_toNat f f (w j) (w i), hw, hw, add_sub_add_right_eq_sub]
  -- The quadratic form is the squared norm of `∑ i, c i • U ^ w i f`.
  have hform : ∑ i, ∑ j, c i * conj (c j) * ⟪(U ^ w j) f, (U ^ w i) f⟫_ℂ =
      ⟪∑ j, c j • (U ^ w j) f, ∑ i, c i • (U ^ w i) f⟫_ℂ := by
    simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  simp only [hcorr, hform, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow]
  exact RCLike.ofReal_nonneg.2 (sq_nonneg _)

/-- The *spectral measure* $`\sigma_f` of a vector {lean}`f` for a linear isometry {lean}`U` of a
complex inner product space: the finite measure on the unit circle whose moments are the
correlations of {lean}`f`, $`\int z^n \, d\sigma_f(z) = \langle f, U^n f \rangle` for
$`n : \mathbb{N}` ({forward}`LinearIsometry.integral_pow_spectralMeasure`). It exists by Herglotz's
theorem and is unique ({forward}`LinearIsometry.eq_spectralMeasure_iff`). -/
noncomputable def spectralMeasure : Measure Circle :=
  (TauCeti.exists_isFiniteMeasure_integral_zpow_eq _
    (U.isPositiveDefiniteSub_inner_pow_apply f)).choose

instance isFiniteMeasure_spectralMeasure : IsFiniteMeasure (U.spectralMeasure f) :=
  (TauCeti.exists_isFiniteMeasure_integral_zpow_eq _
    (U.isPositiveDefiniteSub_inner_pow_apply f)).choose_spec.1

/-- The moments of the spectral measure of all integer orders: $`\int z^n \, d\sigma_f(z)` is
$`\langle f, U^n f \rangle` for $`n \ge 0` and $`\langle U^{|n|} f, f \rangle` for $`n < 0`. -/
theorem integral_zpow_spectralMeasure (n : ℤ) :
    ∫ z : Circle, (z : ℂ) ^ n ∂U.spectralMeasure f = ⟪(U ^ (-n).toNat) f, (U ^ n.toNat) f⟫_ℂ :=
  ((TauCeti.exists_isFiniteMeasure_integral_zpow_eq _
    (U.isPositiveDefiniteSub_inner_pow_apply f)).choose_spec.2 n).symm

/-- The moments of the spectral measure are the correlations:
$`\int z^n \, d\sigma_f(z) = \langle f, U^n f \rangle`. -/
@[simp]
theorem integral_pow_spectralMeasure (n : ℕ) :
    ∫ z : Circle, (z : ℂ) ^ n ∂U.spectralMeasure f = ⟪f, (U ^ n) f⟫_ℂ := by
  simpa using U.integral_zpow_spectralMeasure f n

/-- The correlations of the orbit of {lean}`f` are moments of its spectral measure:
$`\langle U^m f, U^n f \rangle = \int z^{n - m} \, d\sigma_f(z)`. -/
theorem inner_pow_apply_pow_apply_eq_integral (m n : ℕ) :
    ⟪(U ^ m) f, (U ^ n) f⟫_ℂ = ∫ z : Circle, (z : ℂ) ^ ((n : ℤ) - m) ∂U.spectralMeasure f := by
  rw [integral_zpow_spectralMeasure, U.inner_pow_apply_pow_apply_eq_toNat]

/-- The spectral measure is the unique finite measure on the circle whose moments are the
correlations $`\langle f, U^n f \rangle`, $`n : \mathbb{N}`. -/
theorem eq_spectralMeasure_iff {σ : Measure Circle} [IsFiniteMeasure σ] :
    σ = U.spectralMeasure f ↔ ∀ n : ℕ, ∫ z : Circle, (z : ℂ) ^ n ∂σ = ⟪f, (U ^ n) f⟫_ℂ :=
  ⟨by rintro rfl; simp, fun h ↦ Measure.ext_of_forall_integral_circle_pow_eq fun n ↦ by simp [h]⟩

/-- The total mass of the spectral measure of {lean}`f` is $`\|f\|^2`. -/
@[simp]
theorem measureReal_spectralMeasure_univ : (U.spectralMeasure f).real Set.univ = ‖f‖ ^ 2 := by
  have h := U.integral_pow_spectralMeasure f 0
  simp only [pow_zero, integral_const, Complex.real_smul, mul_one, LinearIsometry.coe_one, id_eq,
    inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow] at h
  exact RCLike.ofReal_injective h

/-- The total mass of the spectral measure of {lean}`f` is $`\|f\|^2`. -/
@[simp]
theorem spectralMeasure_univ : U.spectralMeasure f Set.univ = ‖f‖ₑ ^ 2 := by
  rw [← ofReal_measureReal (measure_ne_top _ _), measureReal_spectralMeasure_univ,
    ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- Scaling {lean}`f` by {lean}`c` scales its spectral measure by $`|c|^2`. -/
@[simp]
theorem spectralMeasure_smul (c : ℂ) :
    U.spectralMeasure (c • f) = ‖c‖₊ ^ 2 • U.spectralMeasure f := by
  refine ((U.eq_spectralMeasure_iff (c • f)).2 fun n ↦ ?_).symm
  rw [integral_smul_nnreal_measure, integral_pow_spectralMeasure]
  simp [inner_smul_left, inner_smul_right, ← mul_assoc, Complex.mul_conj', NNReal.smul_def]

/-- The spectral measure of the zero vector is zero. -/
@[simp]
theorem spectralMeasure_zero : U.spectralMeasure 0 = 0 :=
  ((U.eq_spectralMeasure_iff 0).2 fun n ↦ by simp).symm

/-- The spectral measure of {lean}`f` vanishes exactly when $`f = 0`. -/
@[simp]
theorem spectralMeasure_eq_zero_iff : U.spectralMeasure f = 0 ↔ f = 0 := by
  rw [← Measure.measure_univ_eq_zero, spectralMeasure_univ, pow_eq_zero_iff two_ne_zero,
    eNorm_eq_zero]

/-- The spectral measure of $`-f` is that of {lean}`f`. -/
@[simp]
theorem spectralMeasure_neg : U.spectralMeasure (-f) = U.spectralMeasure f := by
  simpa using U.spectralMeasure_smul f (-1)

/-- *Additivity on orthogonal orbits.* If the orbit of {lean}`g` is orthogonal to {lean}`f` and the
orbit of {lean}`f` is orthogonal to {lean}`g`, that is
$`\langle f, U^n g \rangle = \langle g, U^n f \rangle = 0` for all $`n`, then the spectral measure
of $`f + g` is $`\sigma_f + \sigma_g`. -/
theorem spectralMeasure_add_of_forall_inner_pow_apply_eq_zero {g : H}
    (hfg : ∀ n : ℕ, ⟪f, (U ^ n) g⟫_ℂ = 0) (hgf : ∀ n : ℕ, ⟪g, (U ^ n) f⟫_ℂ = 0) :
    U.spectralMeasure (f + g) = U.spectralMeasure f + U.spectralMeasure g := by
  refine ((U.eq_spectralMeasure_iff (f + g)).2 fun n ↦ ?_).symm
  rw [integral_add_measure (Measure.integrable_coe_pow _ n) (Measure.integrable_coe_pow _ n),
    integral_pow_spectralMeasure, integral_pow_spectralMeasure, map_add, inner_add_left,
    inner_add_right, inner_add_right, hfg, hgf]
  ring

/-- *The parallelogram law for spectral measures.*
$`\sigma_{f + g} + \sigma_{f - g} = 2 (\sigma_f + \sigma_g)`. -/
theorem spectralMeasure_add_add_spectralMeasure_sub (g : H) :
    U.spectralMeasure (f + g) + U.spectralMeasure (f - g) =
      2 • (U.spectralMeasure f + U.spectralMeasure g) := by
  refine Measure.ext_of_forall_integral_circle_pow_eq fun n ↦ ?_
  have hi (h : H) := Measure.integrable_coe_pow (U.spectralMeasure h) n
  rw [two_smul, integral_add_measure (hi _) (hi _),
    integral_add_measure ((hi _).add_measure (hi _)) ((hi _).add_measure (hi _)),
    integral_add_measure (hi _) (hi _)]
  simp only [integral_pow_spectralMeasure, map_add, map_sub, inner_add_left, inner_add_right,
    inner_sub_left, inner_sub_right]
  ring

/-- The spectral measure of a sum is at most twice the sum of the spectral measures:
$`\sigma_{f + g} \le 2 (\sigma_f + \sigma_g)`. -/
theorem spectralMeasure_add_le (g : H) :
    U.spectralMeasure (f + g) ≤ 2 • (U.spectralMeasure f + U.spectralMeasure g) :=
  (U.spectralMeasure_add_add_spectralMeasure_sub f g).le.trans' (Measure.le_add_right le_rfl)

/-- *Invariance under intertwining isometries.* If a linear isometry $`V : H \to K` intertwines
{lean}`U` with a linear isometry {lean}`U'` of {lean}`K`, that is $`V \circ U = U' \circ V`, then
the spectral measure of {lean}`V f` for {lean}`U'` is the spectral measure of {lean}`f` for
{lean}`U`. -/
theorem spectralMeasure_map_of_comp_eq_comp {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] {U' : K →ₗᵢ[ℂ] K} {V : H →ₗᵢ[ℂ] K} (hV : V.comp U = U'.comp V) :
    U'.spectralMeasure (V f) = U.spectralMeasure f := by
  have hsemi : Function.Semiconj V U U' := fun x ↦ by
    simpa [coe_comp] using DFunLike.congr_fun hV x
  refine ((U'.eq_spectralMeasure_iff (V f)).2 fun n ↦ ?_).symm
  rw [integral_pow_spectralMeasure, coe_pow, coe_pow, ← hsemi.iterate_right n f, inner_map_map]

/-- The spectral measure of {lean}`f` does not change when {lean}`f` is replaced by {lean}`U f`:
$`\sigma_{U f} = \sigma_f`. -/
@[simp]
theorem spectralMeasure_map : U.spectralMeasure (U f) = U.spectralMeasure f :=
  U.spectralMeasure_map_of_comp_eq_comp f rfl

/-- The spectral measure of {lean}`f` does not change along the orbit of {lean}`f`:
$`\sigma_{U^k f} = \sigma_f`. -/
@[simp]
theorem spectralMeasure_pow_apply (k : ℕ) : U.spectralMeasure ((U ^ k) f) = U.spectralMeasure f :=
  U.spectralMeasure_map_of_comp_eq_comp f (by rw [← mul_def, ← mul_def, pow_mul_comm'])

/-- The spectral measure of an eigenvector $`U f = a f` with eigenvalue {lean}`a` on the unit circle
is the point mass $`\|f\|^2 \delta_a`. -/
theorem spectralMeasure_eq_smul_dirac {a : Circle} (h : U f = (a : ℂ) • f) :
    U.spectralMeasure f = ‖f‖₊ ^ 2 • Measure.dirac a := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  have hv : HasEigenvector U.toLinearMap (a : ℂ) f := ⟨mem_eigenspace_iff.2 h, hf⟩
  refine ((U.eq_spectralMeasure_iff f).2 fun n ↦ ?_).symm
  rw [integral_smul_nnreal_measure, integral_dirac, ← coe_toLinearMap, toLinearMap_pow,
    hv.pow_apply]
  simp [inner_smul_right, inner_self_eq_norm_sq_to_K, NNReal.smul_def, mul_comm]

/-- The moments of the spectral measure, in terms of the powers of {lean}`U` as a continuous linear
endomorphism: $`\langle f, U^n f \rangle = \int z^n \, d\sigma_f(z)`. -/
theorem inner_toContinuousLinearMap_pow_apply_eq_integral (n : ℕ) :
    ⟪f, (U.toContinuousLinearMap ^ n) f⟫_ℂ = ∫ z : Circle, (z : ℂ) ^ n ∂U.spectralMeasure f := by
  rw [← toContinuousLinearMap_pow, coe_toContinuousLinearMap, integral_pow_spectralMeasure]

/-- *Atoms of the spectral measure.* On a complex Hilbert space, the mass of the spectral measure of
{lean}`f` at a point {lean}`a` of the circle is the squared norm of the orthogonal projection of
{lean}`f` onto the eigenspace of {lean}`U` for {lean}`a`. -/
theorem norm_starProjection_eigenspace_sq_eq_measureReal_spectralMeasure_singleton
    [CompleteSpace H] (a : Circle) :
    ‖(eigenspace U.toLinearMap a).starProjection f‖ ^ 2 = (U.spectralMeasure f).real {a} :=
  U.toContinuousLinearMap.norm_starProjection_eigenspace_sq_eq_measureReal_singleton
    U.norm_toContinuousLinearMap_le (U.inner_toContinuousLinearMap_pow_apply_eq_integral f) a

/-- On a complex Hilbert space, the spectral measure of {lean}`f` has no atom at a point {lean}`a`
of the circle if and only if {lean}`f` is orthogonal to the eigenspace of {lean}`U` for {lean}`a`.
-/
theorem spectralMeasure_singleton_eq_zero_iff [CompleteSpace H] (a : Circle) :
    U.spectralMeasure f {a} = 0 ↔ f ∈ (eigenspace U.toLinearMap a)ᗮ :=
  U.toContinuousLinearMap.measure_singleton_eq_zero_iff_mem_orthogonal_eigenspace
    U.norm_toContinuousLinearMap_le (U.inner_toContinuousLinearMap_pow_apply_eq_integral f) a

end LinearIsometry
