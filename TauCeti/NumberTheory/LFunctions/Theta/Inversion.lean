/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Theta.Gaussian
public import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.MulVolume
public import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.TraceDual
import scripts.DocRoles

set_option doc.verso true

/-!
# The theta inversion with one parameter per infinite place

For a parameter $`y` with one positive coordinate per infinite place, the archimedean Gaussian
$`\operatorname{archGaussian}(y, x) = \exp\left(-\pi \sum_w y(w) |x(w)|^2\right)` has Fourier
transform

$`\operatorname{mixedFourier}(K, \operatorname{archGaussian}(y)) = N(y)^{-1/2} \cdot \operatorname{archGaussian}(y^{-1})`,

where $`N(y) = \operatorname{archNorm}(y) = \prod_w y(w)^{\operatorname{mult}(w)}`
({forward (full := TauCeti.LFunctions.mixedFourier_archGaussian)}`mixedFourier_archGaussian`). At
$`y = 1` this is the self-duality of $`\exp(-\pi \|x\|^2)` in Mathlib's Euclidean model of the mixed
space
({forward (full := TauCeti.LFunctions.mixedFourier_archGaussian_one)}`mixedFourier_archGaussian_one`);
the general case follows from the coordinatewise substitution $`x \mapsto \sqrt{y} \cdot x`, whose
Jacobian is $`N(y)^{1/2}` because a complex coordinate is two real ones.

Poisson summation over a full lattice $`L` of the mixed space then gives the transformation law of
its theta series ({forward (full := TauCeti.LFunctions.latticeTheta_inv)}`latticeTheta_inv`),

$`\theta_L(y) = \operatorname{covol}(L)^{-1} N(y)^{-1/2} \theta_{L^\vee}(y^{-1})`,

against the Euclidean dual $`L^\vee = \operatorname{mixedDual}(K, L)`. This is Neukirch's (3.6) on
the imaginary axis, with one parameter per infinite place. It holds for every full lattice, not only
for ideal lattices, because the transformation law of the Mellin kernel of a partial zeta function
is stated for lattices whose dual is identified with an ideal lattice only afterwards.

At a constant parameter $`t` both statements specialize to the one-parameter Gaussian
$`\operatorname{mixedGaussian}(K, t)`, with $`N(y)^{-1/2} = t^{-[K : \mathbb{Q}] / 2}`
({forward (full := TauCeti.LFunctions.mixedFourier_mixedGaussian)}`mixedFourier_mixedGaussian` and
{forward (full := TauCeti.LFunctions.tsum_mixedGaussian_eq_tsum_mixedDual)}`tsum_mixedGaussian_eq_tsum_mixedDual`).
Over $`\mathbb{Q}` the latter is Jacobi's $`\theta(t) = t^{-1/2} \theta(1/t)`.

That identification moves a lattice by $`\operatorname{traceToEuclidean}(K)`, which multiplies the
absolute value at $`w` by $`\operatorname{mult}(w)`; on the theta series this multiplies the
parameter by $`(\operatorname{mult}(w)^2)_w`
({forward (full := TauCeti.LFunctions.latticeTheta_map_traceToEuclidean)}`latticeTheta_map_traceToEuclidean`).

## References

* J. Neukirch, _Algebraic Number Theory_, Chapter VII, §3 and §5.
-/

public section

noncomputable section

open Complex NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
  TauCeti.NumberField.mixedEmbedding
open scoped Real FourierTransform

namespace TauCeti.LFunctions

variable {K : Type*} [Field K] [NumberField K]

open scoped Classical in
/-- *Self-duality of the Gaussian at the constant parameter $`1`*: $`\exp(-\pi \|x\|^2)` is its own
Fourier transform for the Euclidean pairing {name}`mixedInner` and the measure
{name (full := MeasureTheory.MeasureSpace.volume)}`volume`. -/
@[simp]
theorem mixedFourier_archGaussian_one (ξ : mixedSpace K) :
    mixedFourier K (archGaussian 1) ξ = archGaussian 1 ξ := by
  have h (x : euclidean.mixedSpace K) :
      archGaussian 1 (euclidean.toMixed K x) = cexp (-π * ‖x‖ ^ 2) := by
    rw [archGaussian_one, mixedInner_toMixed, real_inner_self_eq_norm_sq]
    push_cast
    ring_nf
  obtain ⟨η, rfl⟩ := (euclidean.toMixed K).surjective ξ
  rw [mixedFourier_toMixed, h]
  simp_rw [h]
  rw [fourier_gaussian_innerProductSpace (by simpa using Real.pi_pos),
    div_self (by exact_mod_cast Real.pi_ne_zero), one_cpow, one_mul]
  congr 1
  field_simp

/-- *The Fourier transform of the archimedean Gaussian*,
$`\mathcal{F}(\operatorname{archGaussian}(y)) = N(y)^{-1/2} \cdot \operatorname{archGaussian}(y^{-1})`,
with $`N(y) = \operatorname{archNorm}(y)`. In {lean}`archNorm y = ∏ w, y w ^ mult w` a complex place
counts twice, as a complex coordinate is two real ones, even though the Gaussian itself counts a
complex coordinate once. -/
theorem mixedFourier_archGaussian (y : realSpace K) (hy : ∀ w, 0 < y w) (ξ : mixedSpace K) :
    mixedFourier K (archGaussian y) ξ =
      (((√(archNorm y))⁻¹ : ℝ) : ℂ) * archGaussian y⁻¹ ξ := by
  classical
  have hy' : ∀ w, 0 < y⁻¹ w := fun w ↦ inv_pos.mpr (hy w)
  set c : mixedSpace K := mixedSpaceOfRealSpace fun w ↦ √(y w)
  set c' : mixedSpace K := mixedSpaceOfRealSpace fun w ↦ √(y⁻¹ w)
  have hcc' : c * c' = 1 := by
    ext w <;> simp [c, c', mixedSpaceOfRealSpace_apply, (Real.sqrt_pos.mpr (hy _)).ne']
  have hc : mixedEmbedding.norm c = √(archNorm y) :=
    norm_mixedSpaceOfRealSpace_sqrt fun w ↦ (hy w).le
  -- Substitute `x ↦ c * x`: the pairing becomes `mixedInner (c * x) (c' * ξ)` since `c * c' = 1`,
  -- and the Gaussian becomes the Gaussian at the parameter `1`.
  have hint (x : mixedSpace K) : 𝐞 (-mixedInner K x ξ) • archGaussian y x =
      𝐞 (-mixedInner K (c * x) (c' * ξ)) • archGaussian 1 (c * x) := by
    rw [mixedInner_mixedSpaceOfRealSpace_mul, ← mul_assoc, hcc', one_mul,
      ← archGaussian_one_archGaussianDilation y hy, archGaussianDilation_apply]
  rw [mixedFourier_apply]
  simp_rw [hint]
  rw [integral_comp_mul_left (fun z ↦ 𝐞 (-mixedInner K z (c' * ξ)) • archGaussian 1 z) c,
    ← mixedFourier_apply, mixedFourier_archGaussian_one, ← archGaussianDilation_apply y⁻¹ hy',
    archGaussian_one_archGaussianDilation, hc, Complex.real_smul]

open scoped Classical in
/-- *The theta transformation with one parameter per infinite place*, Neukirch VII (3.6) on the
imaginary axis: for every full lattice {lean}`L` of the mixed space and every positive parameter
{lean}`y`, $`\theta_L(y) = \operatorname{covol}(L)^{-1} N(y)^{-1/2} \theta_{L^\vee}(y^{-1})`, the
dual being the Euclidean dual {name}`mixedDual`. -/
theorem latticeTheta_inv (L : Submodule ℤ (mixedSpace K)) [DiscreteTopology L] [IsZLattice ℝ L]
    (y : realSpace K) (hy : ∀ w, 0 < y w) :
    latticeTheta L y = (ZLattice.covolume L : ℂ)⁻¹ * (((√(archNorm y))⁻¹ : ℝ) : ℂ) *
      latticeTheta (mixedDual K L) y⁻¹ := by
  have hF : mixedFourier K (archGaussianSchwartz y hy) = mixedFourier K (archGaussian y) :=
    congrArg _ (funext (archGaussianSchwartz_apply y hy))
  have h := tsum_eq_tsum_mixedDual_mixedFourier K L (archGaussianSchwartz y hy) 0
  simp only [zero_add, archGaussianSchwartz_apply, hF, mixedFourier_archGaussian y hy,
    ← mixedInnerBilin_apply, map_zero, LinearMap.zero_apply, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero, mul_one] at h
  rw [latticeTheta_def, h, tsum_mul_left, mul_assoc, latticeTheta_def]

/-- {lean}`traceToEuclidean K` on the lattice variable multiplies the parameter of the archimedean
Gaussian by $`(\operatorname{mult}(w)^2)_w`. -/
theorem latticeTheta_map_traceToEuclidean (L : Submodule ℤ (mixedSpace K))
    (y : realSpace K) :
    latticeTheta (L.map ((traceToEuclidean K).toLinearMap.restrictScalars ℤ)) y =
      latticeTheta L ((fun w ↦ (mult w : ℝ) ^ 2) * y) := by
  let e := Submodule.equivMapOfInjective ((traceToEuclidean K).toLinearMap.restrictScalars ℤ)
    (traceToEuclidean K).injective L
  rw [latticeTheta_def, latticeTheta_def, ← e.toEquiv.tsum_eq]
  refine tsum_congr fun x ↦ ?_
  have he : (e x : mixedSpace K) = traceToEuclidean K x :=
    Submodule.coe_equivMapOfInjective_apply _ _ _ x
  rw [LinearEquiv.coe_toEquiv, he]
  simp only [archGaussian_apply, normAtPlace_traceToEuclidean, Pi.mul_apply]
  congr 4 with w
  ring

/-- The factor $`N(y)^{-1/2}` at the constant parameter $`t > 0` is $`t^{-[K : \mathbb{Q}] / 2}`. -/
private theorem ofReal_inv_sqrt_archNorm_const {t : ℝ} (ht : 0 < t) :
    (((√(archNorm (fun _ ↦ t : realSpace K)))⁻¹ : ℝ) : ℂ) =
      (t : ℂ) ^ (-(Module.finrank ℚ K : ℂ) / 2) := by
  push_cast [archNorm_const, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ht.le,
    ← Real.rpow_neg ht.le, Complex.ofReal_cpow ht.le]
  congr 1
  ring

/-- *Self-duality of the one-parameter Gaussian*: for $`t > 0`,
$`\mathcal{F}(\operatorname{mixedGaussian}(K, t)) = t^{-[K : \mathbb{Q}] / 2} \cdot \operatorname{mixedGaussian}(K, t^{-1})`.
-/
theorem mixedFourier_mixedGaussian {t : ℝ} (ht : 0 < t) (ξ : mixedSpace K) :
    mixedFourier K (mixedGaussian K t) ξ =
      (t : ℂ) ^ (-(Module.finrank ℚ K : ℂ) / 2) * mixedGaussian K t⁻¹ ξ := by
  have h := mixedFourier_archGaussian (fun _ ↦ t) (fun _ ↦ ht) ξ
  rw [ofReal_inv_sqrt_archNorm_const ht] at h
  simpa only [funext (archGaussian_const (K := K) t), Pi.inv_def, archGaussian_const] using h

open scoped Classical in
/-- *The theta transformation with one parameter*, Neukirch VII (3.6) on the imaginary axis: for
every full lattice {lean}`L` of the mixed space and $`t > 0`,
$`\sum_{x \in L} e^{-\pi t \langle x, x \rangle} = \operatorname{covol}(L)^{-1} t^{-[K : \mathbb{Q}] / 2} \sum_{y \in L^\vee} e^{-\pi t^{-1} \langle y, y \rangle}`,
the dual being the Euclidean dual {name}`mixedDual`. -/
theorem tsum_mixedGaussian_eq_tsum_mixedDual (L : Submodule ℤ (mixedSpace K))
    [DiscreteTopology L] [IsZLattice ℝ L] {t : ℝ} (ht : 0 < t) :
    ∑' x : L, mixedGaussian K t x = (ZLattice.covolume L : ℂ)⁻¹ *
      (t : ℂ) ^ (-(Module.finrank ℚ K : ℂ) / 2) *
        ∑' y : mixedDual K L, mixedGaussian K t⁻¹ y := by
  have h := latticeTheta_inv L (fun _ ↦ t) fun _ ↦ ht
  rw [ofReal_inv_sqrt_archNorm_const ht] at h
  simpa only [latticeTheta_def, Pi.inv_def, archGaussian_const] using h

end TauCeti.LFunctions
