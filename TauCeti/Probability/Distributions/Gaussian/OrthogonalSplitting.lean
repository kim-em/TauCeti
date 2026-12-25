/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.Projection
public import Mathlib.Probability.CDF
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.InnerProductSpace.Reflection
import scripts.DocRoles

set_option doc.verso true

/-!
# Orthogonal splitting of the standard Gaussian measure

For a subspace $`F` of a finite-dimensional real inner product space $`E`, the standard Gaussian
$`\operatorname{stdGaussian}(E)` is the image of the product
$`\operatorname{stdGaussian}(F) \otimes \operatorname{stdGaussian}(F^\perp)` under the addition map
$`F \times F^\perp \to E`, $`(y, z) \mapsto y + z`. Equivalently, the pair of orthogonal projections
onto $`F` and $`F^\perp` has the product law. This is the form in which Fubini over $`F^\perp` is
applied to $`\gamma_E`.

In one dimension: the coordinate $`\langle x, \nu \rangle` along a vector $`\nu` has law
$`\operatorname{gaussianReal}(0, \|\nu\|^2)` under $`\operatorname{stdGaussian}(E)`, so for a unit
vector $`\nu` the half-space $`\{x \mid \langle x, \nu \rangle < s\}` has measure
$`\Phi(s) = \operatorname{cdf}(\operatorname{gaussianReal}(0, 1), s)`, and for $`\nu \ne 0` the
hyperplane $`\{x \mid \langle x, \nu \rangle = 0\}` is null. More generally, the coordinates along
an orthonormal family are independent standard Gaussians.

Over $`\mathbb{k} = \mathbb{R}` or $`\mathbb{C}`, two vectors of equal norm are related by a
$`\mathbb{k}`-linear isometry, which is a real isometry and so preserves
$`\operatorname{stdGaussian}(E)`. Hence the law of the scalar $`\langle g, v \rangle_{\mathbb{k}}`
depends on $`v` only through $`\|v\|`; over $`\mathbb{C}` this says that a circular complex Gaussian
coordinate is rotation invariant. Consequently, for every real $`r`, the integral of
$`\|\langle g, v \rangle_{\mathbb{k}}\|_e^r` is $`\|v\|_e^r` times the same integral for a unit
vector, a constant that is positive and, for $`r \ge 0`, finite. These identities turn a norm into
an average of scalar moduli.

## Main declarations

* {forward}`Submodule.map_orthogonalProjectionOnto_prod_stdGaussian`: the joint law of the
  projections onto $`F` and $`F^\perp` is
  $`\operatorname{stdGaussian}(F) \otimes \operatorname{stdGaussian}(F^\perp)`.
* {forward}`Submodule.map_add_prod_stdGaussian`: the addition map carries
  $`\operatorname{stdGaussian}(F) \otimes \operatorname{stdGaussian}(F^\perp)` to
  $`\operatorname{stdGaussian}(E)`.
* {forward}`Submodule.stdGaussian_preimage_orthogonalProjectionOnto`: for any $`U \subseteq F`, the
  cylinder $`U \oplus F^\perp`, the preimage of $`U` under the orthogonal projection onto $`F` (see
  {name (scope := "TauCeti.Analysis.InnerProductSpace.Projection.Basic")}`Submodule.preimage_orthogonalProjectionOnto_eq`),
  has Gaussian measure $`\gamma_F(U)`.
* {forward}`TauCeti.Probability.map_inner_stdGaussian`: the law of $`\langle x, \nu \rangle` is
  $`\operatorname{gaussianReal}(0, \|\nu\|^2)`, and $`\operatorname{gaussianReal}(0, 1)` for a unit
  vector
  ({forward (full := TauCeti.Probability.map_inner_stdGaussian_of_norm_eq_one)}`map_inner_stdGaussian_of_norm_eq_one`).
* {forward}`TauCeti.Probability.stdGaussian_real`: the standard Gaussian on $`\mathbb{R}` is
  $`\operatorname{gaussianReal}(0, 1)`.
* {forward}`TauCeti.Probability.map_const_mul_stdGaussian_real`: scaling it by $`c` gives
  $`\operatorname{gaussianReal}(0, c^2)`.
* {forward}`TauCeti.Probability.map_cdf_inner_stdGaussian_of_norm_eq_one`: for a unit vector $`\nu`,
  the level $`\Phi(\langle x, \nu \rangle)` is uniform on $`[0, 1]`.
* {forward}`TauCeti.Probability.map_inner_stdGaussian_eq_of_norm_eq`: the law of
  $`\langle g, v \rangle_{\mathbb{k}}` depends only on $`\|v\|`, and
  {forward}`TauCeti.Probability.lintegral_eNorm_inner_rpow_stdGaussian` gives its absolute moments
  as $`\|v\|_e^r` times those for a unit vector.
* {forward}`TauCeti.Probability.stdGaussian_setOf_inner_eq`: affine hyperplanes
  $`\{x \mid \langle x, \nu \rangle = a\}` are null.
* {forward}`Orthonormal.map_inner_stdGaussian`: the coordinates $`\langle x, e(i) \rangle` along an
  orthonormal family $`e` have the standard Gaussian law of {forward_lean}`EuclideanSpace ℝ ι`.
* {forward}`TauCeti.Probability.measureReal_stdGaussian_setOf_inner_lt`,
  {forward}`TauCeti.Probability.measureReal_stdGaussian_setOf_inner_le`: for a unit vector $`\nu`,
  the open and the closed half-spaces $`\{x \mid \langle x, \nu \rangle < s\}` and
  $`\{x \mid \langle x, \nu \rangle \le s\}` have measure $`\Phi(s)`.
* {forward}`TauCeti.Probability.measureReal_stdGaussian_setOf_inner_add_smul_le`: for
  $`\sigma \ne 0`, the shifted and scaled half-space
  $`\{z \mid \langle x + \sigma \cdot z, \nu \rangle \le s\}` has measure
  $`\Phi((s - \langle x, \nu \rangle) / |\sigma|)`.

## References

* E. Milman and J. Neeman, _The Gaussian double-bubble and multi-bubble conjectures_,
  Ann. of Math. 195 (2022), Section 2.
* M. Ledoux, _Isoperimetry and Gaussian analysis_, Lectures on probability theory and
  statistics (Saint-Flour, 1994), Lecture Notes in Math. 1648, Springer, 1996.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace InnerProductSpace ENNReal NNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

namespace Submodule

/-- The orthogonal projections of a standard Gaussian onto a subspace {lean}`F` and onto its
orthogonal complement have the product law
$`\operatorname{stdGaussian}(F) \otimes \operatorname{stdGaussian}(F^\perp)`. -/
@[simp]
theorem map_orthogonalProjectionOnto_prod_stdGaussian (F : Submodule ℝ E) :
    (stdGaussian E).map (fun x ↦ (F.orthogonalProjectionOnto x, Fᗮ.orthogonalProjectionOnto x)) =
      (stdGaussian F).prod (stdGaussian Fᗮ) := by
  let K : Fin 2 → Submodule ℝ E := ![F, Fᗮ]
  have hK : Pairwise fun i j ↦ K i ⟂ K j := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact F.isOrtho_orthogonal_right
    · exact F.isOrtho_orthogonal_left
    · exact absurd rfl hij
  have hind : IndepFun (fun x ↦ F.orthogonalProjectionOnto x)
      (fun x ↦ Fᗮ.orthogonalProjectionOnto x) (stdGaussian E) :=
    (TauCeti.Probability.iIndepFun_orthogonalProjectionOnto_stdGaussian K hK).indepFun
      (i := 0) (j := 1) (by decide)
  rw [(indepFun_iff_map_prod_eq_prod_map_map (by fun_prop) (by fun_prop)).1 hind,
    F.map_orthogonalProjectionOnto_stdGaussian, Fᗮ.map_orthogonalProjectionOnto_stdGaussian]

/-- *Orthogonal splitting of the standard Gaussian.* For a subspace {lean}`F`, the addition map
{lean}`F × Fᗮ → E`, $`(y, z) \mapsto y + z`, carries
$`\operatorname{stdGaussian}(F) \otimes \operatorname{stdGaussian}(F^\perp)` to
{lean}`stdGaussian E`. -/
@[simp]
theorem map_add_prod_stdGaussian (F : Submodule ℝ E) :
    ((stdGaussian F).prod (stdGaussian Fᗮ)).map (fun p ↦ (p.1 : E) + p.2) = stdGaussian E := by
  rw [← F.map_orthogonalProjectionOnto_prod_stdGaussian,
    Measure.map_map (by fun_prop) (by fun_prop)]
  convert Measure.map_id
  funext x
  exact F.starProjection_add_starProjection_orthogonal x

/-- *The Gaussian measure of a cylinder.* For any $`U \subseteq F`, the cylinder {lean}`U ⊕ Fᗮ`, the
preimage of {lean}`U` under the orthogonal projection onto {lean}`F`, has standard Gaussian measure
$`\gamma_E(U \oplus F^\perp) = \gamma_F(U)`. No measurability of {lean}`U` is needed, since the
addition map {lean}`F × Fᗮ → E` is a measurable embedding. -/
theorem stdGaussian_preimage_orthogonalProjectionOnto (F : Submodule ℝ E) (U : Set F) :
    stdGaussian E (F.orthogonalProjectionOnto ⁻¹' U) = stdGaussian F U := by
  have he : MeasurableEmbedding (fun p : F × Fᗮ ↦ (p.1 : E) + p.2) := by
    convert (F.prodEquivOfIsCompl Fᗮ F.isCompl_orthogonal).toContinuousLinearEquiv.toHomeomorph
      |>.measurableEmbedding using 1
    funext p
    simp [Submodule.coe_prodEquivOfIsCompl']
  have hpre : (fun p : F × Fᗮ ↦ (p.1 : E) + p.2) ⁻¹' (F.orthogonalProjectionOnto ⁻¹' U) =
      U ×ˢ univ := by
    ext ⟨y, z⟩
    simp [F.orthogonalProjectionOnto_eq_zero_iff.2 z.property]
  rw [← F.map_add_prod_stdGaussian, he.map_apply, hpre, Measure.prod_prod, measure_univ, mul_one]

end Submodule

namespace TauCeti.Probability

/-- Under the standard Gaussian, the coordinate $`\langle x, \nu \rangle` along a vector {lean}`ν`
has law $`\operatorname{gaussianReal}(0, \|\nu\|^2)`. -/
@[simp]
theorem map_inner_stdGaussian (ν : E) :
    (stdGaussian E).map (fun x ↦ ⟪x, ν⟫) = gaussianReal 0 (‖ν‖₊ ^ 2) := by
  have h := IsGaussian.map_eq_gaussianReal (μ := stdGaussian E) (innerSL ℝ ν)
  rw [integral_strongDual_stdGaussian, variance_dual_stdGaussian, innerSL_apply_norm] at h
  have hfun : (fun x ↦ ⟪x, ν⟫) = innerSL ℝ ν := by
    funext x
    simp [real_inner_comm]
  rw [hfun, h]
  congr 1
  ext
  simp

/-- Under the standard Gaussian, the coordinate $`\langle x, \nu \rangle` along a unit vector
{lean}`ν` has the standard normal law. -/
theorem map_inner_stdGaussian_of_norm_eq_one {ν : E} (hν : ‖ν‖ = 1) :
    (stdGaussian E).map (fun x ↦ ⟪x, ν⟫) = gaussianReal 0 1 := by
  have hν' : ‖ν‖₊ ^ 2 = 1 := by simp [← NNReal.coe_inj, hν]
  rw [map_inner_stdGaussian, hν']

/-- The standard Gaussian measure on $`\mathbb{R}` is the standard normal law
{lean}`gaussianReal 0 1`: it is the law of the coordinate along the unit vector $`1`. -/
theorem stdGaussian_real : stdGaussian ℝ = gaussianReal 0 1 := by
  simpa using map_inner_stdGaussian_of_norm_eq_one (E := ℝ) norm_one

/-- Scaling the standard Gaussian measure on $`\mathbb{R}` by {lean}`c` gives the centered normal
law of variance $`c^2`. -/
theorem map_const_mul_stdGaussian_real (c : ℝ) :
    (stdGaussian ℝ).map (c * ·) = gaussianReal 0 (.mk (c ^ 2) (sq_nonneg c)) := by
  rw [stdGaussian_real, gaussianReal_map_const_mul, mul_zero, mul_one]

/-- *Probability integral transform along a unit vector.* Under the standard Gaussian, the level
$`\Phi(\langle x, \nu \rangle)` along a unit vector {lean}`ν` is uniformly distributed on $`[0, 1]`.
-/
theorem map_cdf_inner_stdGaussian_of_norm_eq_one {ν : E} (hν : ‖ν‖ = 1) :
    (stdGaussian E).map (fun x ↦ cdf (gaussianReal 0 1) ⟪x, ν⟫) =
      volume.restrict (Icc (0 : ℝ) 1) := by
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have hmap := Measure.map_map (μ := stdGaussian E) (cdf (gaussianReal 0 1)).mono.measurable
    (by fun_prop : Measurable fun x : E ↦ ⟪x, ν⟫)
  rw [map_inner_stdGaussian_of_norm_eq_one hν, Measure.cdf_map_eq_volume_restrict] at hmap
  exact hmap.symm

/-- Under the standard Gaussian, an affine hyperplane {lean}`{x | ⟪x, ν⟫ = a}` orthogonal to a
nonzero vector {lean}`ν` is a null set. -/
theorem stdGaussian_setOf_inner_eq {ν : E} (hν : ν ≠ 0) (a : ℝ) :
    stdGaussian E {x | ⟪x, ν⟫ = a} = 0 := by
  have : NullSingletonClass (gaussianReal 0 (‖ν‖₊ ^ 2)) :=
    nullSingletonClass_gaussianReal (pow_ne_zero 2 (nnNorm_ne_zero_iff.2 hν))
  have hset : {x : E | ⟪x, ν⟫ = a} = (fun x ↦ ⟪x, ν⟫) ⁻¹' {a} := by
    ext
    simp
  rw [hset, ← Measure.map_apply (by fun_prop) (measurableSet_singleton a), map_inner_stdGaussian,
    measure_singleton]

/-- *Coordinates along an orthonormal family.* Under the standard Gaussian, the coordinates
$`\langle x, e(i) \rangle` along an orthonormal family {lean}`e` are independent standard Gaussians:
the vector of coordinates has the standard Gaussian law of {lean}`EuclideanSpace ℝ ι`. -/
theorem _root_.Orthonormal.map_inner_stdGaussian {ι : Type*} [Fintype ι] {e : ι → E}
    (he : Orthonormal ℝ e) :
    (stdGaussian E).map (fun x ↦ WithLp.toLp 2 fun i ↦ ⟪x, e i⟫) =
      stdGaussian (EuclideanSpace ℝ ι) := by
  have hinner (x : E) (t : EuclideanSpace ℝ ι) :
      ⟪WithLp.toLp 2 (fun i ↦ ⟪x, e i⟫), t⟫ = ⟪x, ∑ i, t i • e i⟫ := by
    simp [PiLp.inner_apply, inner_sum, real_inner_smul_right, mul_comm]
  have hnorm (t : EuclideanSpace ℝ ι) : ‖∑ i, t i • e i‖ = ‖t‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      he.inner_sum, EuclideanSpace.norm_sq_eq]
    simp [sq]
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_apply, integral_map (by fun_prop) (by fun_prop), charFun_stdGaussian]
  simp_rw [hinner, ← charFun_apply, charFun_stdGaussian, hnorm]

/-- *Gaussian measure of a closed half-space.* For a unit vector {lean}`ν` and a real {lean}`s`, the
standard Gaussian measure of {lean}`{x | ⟪x, ν⟫ ≤ s}` is $`\Phi(s)`, the standard normal
distribution function at {lean}`s`. -/
theorem measureReal_stdGaussian_setOf_inner_le {ν : E} (hν : ‖ν‖ = 1) (s : ℝ) :
    (stdGaussian E).real {x | ⟪x, ν⟫ ≤ s} = cdf (gaussianReal 0 1) s := by
  rw [← preimage_ofPred_eq (p := (· ≤ s)) (f := fun x ↦ ⟪x, ν⟫), Iic_def,
    ← map_measureReal_apply (by fun_prop) measurableSet_Iic,
    map_inner_stdGaussian_of_norm_eq_one hν, cdf_eq_real]

/-- *Gaussian measure of an open half-space.* For a unit vector {lean}`ν` and a real {lean}`s`, the
standard Gaussian measure of {lean}`{x | ⟪x, ν⟫ < s}` is $`\Phi(s)`. -/
theorem measureReal_stdGaussian_setOf_inner_lt {ν : E} (hν : ‖ν‖ = 1) (s : ℝ) :
    (stdGaussian E).real {x | ⟪x, ν⟫ < s} = cdf (gaussianReal 0 1) s := by
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  rw [← preimage_ofPred_eq (p := (· < s)) (f := fun x ↦ ⟪x, ν⟫), Iio_def,
    ← map_measureReal_apply (by fun_prop) measurableSet_Iio,
    map_inner_stdGaussian_of_norm_eq_one hν, cdf_eq_real]
  exact measureReal_congr Iio_ae_eq_Iic

/-- *Gaussian measure of a shifted and scaled closed half-space.* For a unit vector {lean}`ν`, a
real {lean}`s`, $`\sigma \ne 0` and $`x : E`, the point $`x + \sigma \cdot z` lies in the closed
half-space {lean}`{y | ⟪y, ν⟫ ≤ s}` with standard Gaussian probability
$`\Phi((s - \langle x, \nu \rangle) / |\sigma|)`. -/
theorem measureReal_stdGaussian_setOf_inner_add_smul_le {σ : ℝ} {ν : E} (hν : ‖ν‖ = 1) (s : ℝ)
    (hσ : σ ≠ 0) (x : E) :
    (stdGaussian E).real {z | ⟪x + σ • z, ν⟫ ≤ s} =
      cdf (gaussianReal 0 1) ((s - ⟪x, ν⟫) / |σ|) := by
  have hσ' : 0 < |σ| := abs_pos.2 hσ
  -- `x + σ • z` lies in the half-space exactly when `z` lies in the half-space with unit normal
  -- `(|σ|⁻¹ * σ) • ν` and threshold `(s - ⟪x, ν⟫) / |σ|`.
  have hset : {z : E | ⟪x + σ • z, ν⟫ ≤ s} =
      {z : E | ⟪z, (|σ|⁻¹ * σ) • ν⟫ ≤ (s - ⟪x, ν⟫) / |σ|} := by
    ext z
    simp only [mem_ofPred_eq, inner_add_left, real_inner_smul_left, real_inner_smul_right]
    -- Put the scaled inner product over `|σ|`, so both sides share the positive denominator.
    have hdiv : |σ|⁻¹ * σ * ⟪z, ν⟫ = σ * ⟪z, ν⟫ / |σ| := by ring
    rw [hdiv, div_le_div_iff_of_pos_right hσ']
    constructor <;> intro h <;> linarith
  have hnorm : ‖(|σ|⁻¹ * σ) • ν‖ = 1 := by
    rw [norm_smul, hν, mul_one, Real.norm_eq_abs, abs_mul, abs_inv, abs_abs,
      inv_mul_cancel₀ hσ'.ne']
  rw [hset, measureReal_stdGaussian_setOf_inner_le hnorm]


section RCLike

/-! ### Inner products over $`\mathbb{R}` or $`\mathbb{C}`

Here $`E` is also an inner product space over $`\mathbb{k} = \mathbb{R}` or $`\mathbb{C}`, and its
real structure is the restriction of scalars (an {name}`IsScalarTower` instance for
$`\mathbb{R}`, $`\mathbb{k}` and $`E`). -/

variable {𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] [InnerProductSpace 𝕜 E]
  [IsScalarTower ℝ 𝕜 E]

/-- Under the standard Gaussian, the law of the scalar $`\langle g, v \rangle_{\mathbb{k}}` depends
on {lean}`v` only through its norm. -/
theorem map_inner_stdGaussian_eq_of_norm_eq {v w : E} (h : ‖v‖ = ‖w‖) :
    (stdGaussian E).map (fun g ↦ ⟪g, v⟫_𝕜) = (stdGaussian E).map (fun g ↦ ⟪g, w⟫_𝕜) := by
  obtain ⟨U, rfl⟩ := TauCeti.exists_linearIsometryEquiv_apply_eq_of_norm_eq 𝕜 h
  -- `U⁻¹` is also a real linear isometry, so it preserves the standard Gaussian measure.
  have hU : (stdGaussian E).map U.symm = stdGaussian E :=
    stdGaussian_map { U.symm.toLinearEquiv.restrictScalars ℝ with norm_map' := U.symm.norm_map }
  have hcomp : (fun g ↦ ⟪g, U v⟫_𝕜) = (fun g ↦ ⟪g, v⟫_𝕜) ∘ U.symm := by
    ext g
    simpa using U.inner_map_map (U.symm g) v
  rw [hcomp, ← Measure.map_map (by fun_prop) U.symm.continuous.measurable, hU]

omit [MeasurableSpace 𝕜] [BorelSpace 𝕜] in
/-- For a nonzero vector {lean}`e`, every real power of $`\|\langle g, e \rangle_{\mathbb{k}}\|_e`
has positive integral under the standard Gaussian: $`\langle g, e \rangle_{\mathbb{k}}` does not
vanish almost surely. -/
theorem lintegral_eNorm_inner_rpow_stdGaussian_pos {e : E} (he : e ≠ 0) (r : ℝ) :
    0 < ∫⁻ g, ‖⟪g, e⟫_𝕜‖ₑ ^ r ∂stdGaussian E := by
  refine pos_iff_ne_zero.2 fun h ↦ he ?_
  rw [lintegral_eq_zero_iff (by fun_prop)] at h
  -- The real functional `L g = re ⟪e, g⟫_𝕜` would vanish almost surely, hence so would its
  -- variance `‖L‖ ^ 2`. But `L e = ‖e‖ ^ 2`.
  let L : StrongDual ℝ E := RCLike.reCLM.comp ((innerSL 𝕜 e).restrictScalars ℝ)
  have hL : L =ᵐ[stdGaussian E] 0 := by
    filter_upwards [h] with g hg
    have hg' : ‖⟪g, e⟫_𝕜‖ₑ ^ r = 0 := hg
    simp only [ENNReal.rpow_eq_zero_iff, eNorm_ne_top, false_and, or_false, eNorm_eq_zero] at hg'
    simp [L, ← inner_conj_symm e g, hg'.1]
  have hnorm : ‖L‖ ^ 2 = 0 := by
    rw [← variance_dual_stdGaussian L, variance_congr hL, variance_zero]
  have hLe : L e = ‖e‖ ^ 2 := by simp [L]
  simpa [show L = 0 by simpa using hnorm, eq_comm] using hLe

omit [MeasurableSpace 𝕜] [BorelSpace 𝕜] [IsScalarTower ℝ 𝕜 E] in
/-- Every nonnegative absolute moment of $`\langle g, e \rangle_{\mathbb{k}}` under the standard
Gaussian is finite. -/
theorem lintegral_eNorm_inner_rpow_stdGaussian_lt_top (e : E) {r : ℝ} (hr : 0 ≤ r) :
    ∫⁻ g, ‖⟪g, e⟫_𝕜‖ₑ ^ r ∂stdGaussian E < ∞ := by
  rcases hr.eq_or_lt with rfl | hr
  · simp
  have hm : MemLp (fun g : E ↦ ⟪g, e⟫_𝕜) (ENNReal.ofReal r) (stdGaussian E) :=
    (IsGaussian.memLp_id _ _ ENNReal.ofReal_ne_top).inner_const e
  simpa [ENNReal.toReal_ofReal hr.le] using
    lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top (ENNReal.ofReal_pos.2 hr).ne'
      ENNReal.ofReal_ne_top hm.eLpNorm_lt_top

/-- Every real power of $`\|\langle g, v \rangle_{\mathbb{k}}\|_e` has, under the standard Gaussian,
integral {lean}`‖v‖ₑ ^ r` times that for any fixed unit vector {lean}`e`. -/
theorem lintegral_eNorm_inner_rpow_stdGaussian {e : E} (he : ‖e‖ = 1) (v : E) (r : ℝ) :
    ∫⁻ g, ‖⟪g, v⟫_𝕜‖ₑ ^ r ∂stdGaussian E =
      ‖v‖ₑ ^ r * ∫⁻ g, ‖⟪g, e⟫_𝕜‖ₑ ^ r ∂stdGaussian E := by
  rcases eq_or_ne v 0 with rfl | hv
  · rcases lt_trichotomy r 0 with hr | rfl | hr
    · have he0 : e ≠ 0 := ne_zero_of_norm_ne_zero (by simp [he])
      simp [ENNReal.zero_rpow_of_neg hr,
        ENNReal.top_mul (lintegral_eNorm_inner_rpow_stdGaussian_pos (𝕜 := 𝕜) he0 r).ne']
    · simp
    · simp [ENNReal.zero_rpow_of_pos hr]
  -- Write `v` as its norm times the unit vector `u`, which has the same law as `e`.
  set u : E := (‖v‖⁻¹ : 𝕜) • v
  have hu : ‖u‖ = ‖e‖ := by
    rw [he]
    exact norm_smul_inv_norm hv
  have hvu : v = (‖v‖ : 𝕜) • u := by
    rw [smul_smul, mul_inv_cancel₀ (RCLike.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hv)), one_smul]
  have hmeas (w : E) : Measurable fun g : E ↦ ⟪g, w⟫_𝕜 := by fun_prop
  calc ∫⁻ g, ‖⟪g, v⟫_𝕜‖ₑ ^ r ∂stdGaussian E
      = ∫⁻ g, ‖v‖ₑ ^ r * ‖⟪g, u⟫_𝕜‖ₑ ^ r ∂stdGaussian E := by
        refine lintegral_congr fun g ↦ ?_
        conv_lhs => rw [hvu, inner_smul_right, eNorm_mul,
          ENNReal.mul_rpow_of_ne_top eNorm_ne_top eNorm_ne_top]
        simp
    _ = ‖v‖ₑ ^ r * ∫⁻ z, ‖z‖ₑ ^ r ∂(stdGaussian E).map (fun g ↦ ⟪g, u⟫_𝕜) := by
        rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_ne_zero (by simpa using hv)
          eNorm_ne_top), lintegral_map (by fun_prop) (hmeas u)]
    _ = _ := by
        rw [map_inner_stdGaussian_eq_of_norm_eq hu, lintegral_map (by fun_prop) (hmeas e)]

end RCLike

end TauCeti.Probability
