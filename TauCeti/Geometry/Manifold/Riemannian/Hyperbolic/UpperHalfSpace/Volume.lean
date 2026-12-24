/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.UpperHalfSpace.Basic
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Measure.Lebesgue.Complex
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import scripts.DocRoles

set_option doc.verso true

/-!
# The volume of the upper half-space model

The Riemannian volume of the upper half-space model $`\operatorname{UpperHalfSpace}(E)` of
hyperbolic space, of dimension $`n = \dim E + 1`, has density $`t^{-n}` against Lebesgue measure of
$`E \times \mathbb{R}`:

$`dV = t^{-n} \, dx \, dt`.

The hyperbolic metric is the Euclidean metric divided by $`t^2`, so in the inclusion chart its Gram
matrix is $`t^{-2}` times the Euclidean Gram matrix, and the square root of its determinant is
$`t^{-n}` times the Euclidean one. This chart computation and the proof of
{forward}`TauCeti.UpperHalfSpace.map_coe_riemannianVolume` generalize the proof of
{name (scope := "TauCeti.Analysis.Complex.UpperHalfPlane.Riemannian.Basic")}`UpperHalfPlane.riemannianVolume_eq_volume`
(in {module -checked}`TauCeti.Analysis.Complex.UpperHalfPlane.Riemannian.Basic`) from the upper
half-plane $`\mathbb{H}` to a finite-dimensional inner product space $`E`.

## Main results

* {forward}`TauCeti.UpperHalfSpace.map_coe_riemannianVolume`: the image of the Riemannian volume in
  $`E \times \mathbb{R}` is Lebesgue measure on the open half-space $`\{0 < t\}` with density
  $`t^{-n}`.
* {forward}`TauCeti.UpperHalfSpace.riemannianVolume_eq_withDensity`: the Riemannian volume is the
  pullback of Lebesgue measure with density $`t^{-n}`.
* {forward}`TauCeti.UpperHalfSpace.riemannianVolume_setOf_fst_mem_and_height_mem`: the product form
  $`\operatorname{vol} \{(x, t) \mid x \in A, t \in T\} = \operatorname{vol} A \cdot \int_{T \cap (0, \infty)} t^{-n} \, dt`.
* {forward}`TauCeti.UpperHalfSpace.riemannianVolume_setOf_fst_mem_and_le_height`: a cusp region
  $`\{(x, t) \mid x \in A, c \le t\}` has volume
  $`\operatorname{vol} A \cdot c^{-(n - 1)} / (n - 1)` when $`n \ge 2`; for hyperbolic three-space
  and a horizontal region of area $`a` above height $`1`, this is $`a / 2`.
* {forward}`TauCeti.UpperHalfSpace.riemannianVolume_setOf_fst_mem_and_height_mem_Icc`: a slab region
  $`\{(x, t) \mid x \in A, t_0 \le t \le t_1\}`, $`0 < t_0 \le t_1`, has volume
  $`\operatorname{vol} A \cdot (t_0^{-(n - 1)} - t_1^{-(n - 1)}) / (n - 1)` when $`n \ge 2`.
* {forward}`TauCeti.UpperHalfSpace.instMeasureSpace`: the Riemannian volume as the
  {name (full := MeasureTheory.MeasureSpace)}`MeasureSpace` instance, so that
  {name (full := MeasureTheory.MeasureSpace.volume)}`volume` on $`\operatorname{UpperHalfSpace}(E)`
  is the hyperbolic volume; it is locally finite and positive on nonempty open sets.
* {forward}`TauCeti.UpperHalfSpace.map_coe_volume_absolutelyContinuous`,
  {forward}`TauCeti.UpperHalfSpace.absolutelyContinuous_map_coe_volume`: the hyperbolic volume and
  Lebesgue measure on the open half-space $`\{0 < t\}` are mutually absolutely continuous.
* {forward}`TauCeti.UpperHalfSpace.volume_preimage_coe_null`: a set of points of the upper
  half-space whose image in $`E \times \mathbb{R}` lies in a Lebesgue-null set is null.
* {forward}`TauCeti.UpperHalfSpace.volume_eq_withDensity`: the volume of hyperbolic three-space
  $`\mathbb{H}^3 = \operatorname{UpperHalfSpace}(\mathbb{C})` is the pullback of Lebesgue measure of
  $`\mathbb{C} \times \mathbb{R}` with density $`t^{-3}`.
* {forward}`TauCeti.UpperHalfSpace.volume_setOf_fst_mem_reProdIm_and_height_mem_Icc`: the box
  $`[x_0, x_1] \times [y_0, y_1] \times [t_0, t_1]` in $`\mathbb{H}^3`, $`x_0 \le x_1`,
  $`y_0 \le y_1`, $`0 < t_0 \le t_1`, has volume $`(x_1 - x_0)(y_1 - y_0)(t_0^{-2} - t_1^{-2}) / 2`.
* {forward}`TauCeti.UpperHalfSpace.volume_setOf_fst_mem_reProdIm_and_le_height`: the cusp box
  $`[x_0, x_1] \times [y_0, y_1] \times [t_0, \infty)` in $`\mathbb{H}^3`, $`x_0 \le x_1`,
  $`y_0 \le y_1`, $`0 < t_0`, has volume $`(x_1 - x_0)(y_1 - y_0) t_0^{-2} / 2`; for the unit square
  above height $`1` this is $`1 / 2`.

## References

* J. M. Lee, _Introduction to Riemannian Manifolds_, 2nd ed., Springer GTM 176 (2018), Chapter 2
  (the Riemannian volume form in coordinates) and Chapter 3 (the upper half-space model).
* J. Ratcliffe, _Foundations of Hyperbolic Manifolds_, 3rd ed., Springer GTM 149 (2019), §4.6
  (the hyperbolic volume element of the upper half-space model).
-/

public section

open Bundle MeasureTheory Riemannian.Tensor Set
open scoped Manifold

noncomputable section

namespace TauCeti.UpperHalfSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

local notation "P" => WithLp 2 (E × ℝ)
local notation "J" => 𝓘(ℝ, WithLp 2 (E × ℝ))

/-- In every chart, the Gram matrix of the hyperbolic metric at {lean}`x` is
$`\operatorname{height}(x^{-2})` times the Euclidean Gram matrix of the model basis. -/
private theorem chartGramMatrix_eq (α x : UpperHalfSpace E) :
    chartGramMatrix (I := J) α x = (height x ^ 2)⁻¹ • Matrix.gram ℝ (Module.finBasis ℝ P) := by
  ext i j
  rw [chartGramMatrix_apply, chartLocalFrame_eq_symmL, chartLocalFrame_eq_symmL, inner_def]
  simp [Matrix.gram_apply, div_eq_inv_mul]

/-- In every chart, the Riemannian volume density at {lean}`x` is $`\operatorname{height}(x^{-n})`
times the Euclidean volume density of the model basis. -/
private theorem chartVolumeDensity_eq (α x : UpperHalfSpace E) :
    chartVolumeDensity (I := J) α x =
      (height x ^ (Module.finrank ℝ E + 1))⁻¹ * √(Matrix.gram ℝ (Module.finBasis ℝ P)).det := by
  have h : ((height x ^ 2)⁻¹) ^ Module.finrank ℝ P =
      ((height x ^ (Module.finrank ℝ E + 1))⁻¹) ^ 2 := by
    rw [finrank_model E, ← inv_pow, ← inv_pow, ← pow_mul, ← pow_mul, mul_comm]
  have := (height_pos x).le
  rw [chartVolumeDensity_def, chartGramMatrix_eq, Matrix.det_smul, Fintype.card_fin, h,
    Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]

section MeasurableSpace

variable [MeasurableSpace (UpperHalfSpace E)] [BorelSpace (UpperHalfSpace E)]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- The inclusion of the upper half-space into $`E \times \mathbb{R}` is a measurable embedding. -/
theorem measurableEmbedding_coe [MeasurableSpace P] [BorelSpace P] :
    MeasurableEmbedding (coe : UpperHalfSpace E → P) :=
  isOpenEmbedding_coe.measurableEmbedding

/-- {forward}`map_coe_riemannianVolume` for a measurable structure on $`E \times \mathbb{R}` equal
to the Borel one. The chart volumes are built on the Borel structure of the model space, while the
volume of $`E \times \mathbb{R}` lives on the product structure of {name}`WithLp`; taking the
structure as a variable lets the two be identified. -/
private theorem map_coe_riemannianVolume_of_eq_borel [m : MeasurableSpace P] [BorelSpace P]
    (hm : m = borel P) :
    (riemannianVolume J (UpperHalfSpace E)).map coe =
      (volume.restrict {p : P | 0 < p.snd}).withDensity
        fun p ↦ ENNReal.ofReal (p.snd ^ (Module.finrank ℝ E + 1))⁻¹ := by
  subst hm
  let : MeasurableSpace P := borel P
  have hemb : MeasurableEmbedding (coe : UpperHalfSpace E → P) := measurableEmbedding_coe
  have hpos : MeasurableSet {p : P | 0 < p.snd} :=
    (isOpen_lt continuous_const (WithLp.continuous_snd 2 E ℝ)).measurableSet
  -- Every chart of the upper half-space is defined everywhere; use the one at `(0, 1)`.
  let α : UpperHalfSpace E := basePoint
  ext t ht
  rw [hemb.map_apply, withDensity_apply _ ht, Measure.restrict_restrict ht,
    riemannianVolume_apply_of_subset (α := α) (by simp), chartRiemannianVolume_apply _
      (hemb.measurable ht), (Module.finBasis ℝ P).volume_eq_smul_addHaar,
    Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hsrc : (extChartAt J α).source = univ := by simp
  have hcoe : ⇑(extChartAt J α) = coe := by ext1 x; simp
  rw [hsrc, inter_univ, hcoe, image_preimage_eq_inter_range, range_coe]
  refine setLIntegral_congr_fun (ht.inter hpos) fun p hp ↦ ?_
  obtain ⟨x, rfl⟩ : p ∈ range coe := by simpa using hp.2
  have hx : (extChartAt J α).symm x = x := by
    simpa [hcoe] using (extChartAt J α).left_inv (x := x) (by simp)
  rw [hx, chartVolumeDensity_eq, snd_coe, mul_comm, ENNReal.ofReal_mul (by positivity)]

variable [MeasurableSpace E] [BorelSpace E]

/-- *The volume form of the upper half-space*: the image in $`E \times \mathbb{R}` of the Riemannian
volume of the upper half-space model of hyperbolic $`n`-space is Lebesgue measure on the half-space
$`\{0 < t\}` with density $`t^{-n}`, $`n = \dim E + 1`. -/
theorem map_coe_riemannianVolume :
    (riemannianVolume J (UpperHalfSpace E)).map coe =
      (volume.restrict {p : P | 0 < p.snd}).withDensity
        fun p ↦ ENNReal.ofReal (p.snd ^ (Module.finrank ℝ E + 1))⁻¹ :=
  map_coe_riemannianVolume_of_eq_borel BorelSpace.measurable_eq

/-- *The volume form of the upper half-space*: the Riemannian volume of the upper half-space model
of hyperbolic $`n`-space, $`n = \dim E + 1`, is the pullback of Lebesgue measure of
$`E \times \mathbb{R}` with density $`t^{-n}`. -/
theorem riemannianVolume_eq_withDensity :
    riemannianVolume J (UpperHalfSpace E) =
      (volume.comap coe).withDensity
        fun x ↦ ENNReal.ofReal (height x ^ (Module.finrank ℝ E + 1))⁻¹ := by
  have hemb : MeasurableEmbedding (coe : UpperHalfSpace E → P) := measurableEmbedding_coe
  rw [← hemb.comap_map (riemannianVolume J _), map_coe_riemannianVolume, ← range_coe,
    ← hemb.map_comap, ← hemb.map_withDensity_comp, hemb.comap_map]
  -- The density `t⁻ⁿ` composed with `coe` is `height⁻ⁿ`.
  simp [Function.comp_def]

/-- *The volume of a product region of the upper half-space*: the points $`(x, t)` with $`x \in A`
and $`t \in T` have volume $`\operatorname{vol} A \cdot \int_{T \cap (0, \infty)} t^{-n} dt`,
$`n = \dim E + 1`. -/
theorem riemannianVolume_setOf_fst_mem_and_height_mem {A : Set E} (hA : MeasurableSet A)
    {T : Set ℝ} (hT : MeasurableSet T) :
    riemannianVolume J (UpperHalfSpace E) {x | (x : P).fst ∈ A ∧ height x ∈ T} =
      volume A * ∫⁻ t in T ∩ Ioi 0, ENNReal.ofReal (t ^ (Module.finrank ℝ E + 1))⁻¹ := by
  have hemb : MeasurableEmbedding (coe : UpperHalfSpace E → P) := measurableEmbedding_coe
  have hS : MeasurableSet (WithLp.ofLp ⁻¹' (A ×ˢ T) : Set P) :=
    (hA.prod hT).preimage (by fun_prop)
  have hT' : MeasurableSet (T ∩ Ioi 0) := hT.inter measurableSet_Ioi
  have hset : {x : UpperHalfSpace E | (x : P).fst ∈ A ∧ height x ∈ T} =
      coe ⁻¹' (WithLp.ofLp ⁻¹' (A ×ˢ T)) := by
    ext x
    simp
  have hset' : (WithLp.ofLp ⁻¹' (A ×ˢ T) : Set P) ∩ {p | 0 < p.snd} =
      WithLp.ofLp ⁻¹' (A ×ˢ (T ∩ Ioi 0)) := by
    ext p
    simp [and_assoc]
  rw [hset, ← hemb.map_apply, map_coe_riemannianVolume, withDensity_apply _ hS,
    Measure.restrict_restrict hS, hset']
  simp only [← WithLp.ofLp_snd]
  rw [(WithLp.volume_preserving_ofLp E ℝ).setLIntegral_comp_preimage (hA.prod hT')
      (f := fun q : E × ℝ ↦ ENNReal.ofReal (q.2 ^ (Module.finrank ℝ E + 1))⁻¹) (by fun_prop),
    Measure.volume_eq_prod, ← Measure.prod_restrict]
  simpa using lintegral_prod_mul (μ := volume.restrict A) (ν := volume.restrict (T ∩ Ioi 0))
    (f := fun _ ↦ 1) (g := fun t ↦ ENNReal.ofReal (t ^ (Module.finrank ℝ E + 1))⁻¹)
    aemeasurable_const (by fun_prop)

/-- *The volume of a cusp region*: for $`0 < c` and $`\dim E \ne 0`, the points $`(x, t)` with
$`x \in A` and $`c \le t` have volume $`\operatorname{vol} A \cdot c^{-(n - 1)} / (n - 1)`,
$`n = \dim E + 1`. -/
theorem riemannianVolume_setOf_fst_mem_and_le_height (hE : Module.finrank ℝ E ≠ 0)
    {A : Set E} (hA : MeasurableSet A) {c : ℝ} (hc : 0 < c) :
    riemannianVolume J (UpperHalfSpace E) {x | (x : P).fst ∈ A ∧ c ≤ height x} =
      volume A * ENNReal.ofReal ((c ^ Module.finrank ℝ E)⁻¹ / Module.finrank ℝ E) := by
  set m := Module.finrank ℝ E
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hE
  have ha : -((m : ℝ) + 1) < -1 := by linarith
  -- On `(c, ∞)` the density `t⁻ⁿ` is the real power `t ^ (-(m + 1))`.
  have hrpow : EqOn (fun t : ℝ ↦ (t ^ (m + 1))⁻¹) (fun t ↦ t ^ (-((m : ℝ) + 1))) (Ioi c) :=
    fun t ht ↦ by
      dsimp only
      rw [Real.rpow_neg (hc.trans ht).le, ← Nat.cast_add_one, Real.rpow_natCast]
  have hint : IntegrableOn (fun t : ℝ ↦ (t ^ (m + 1))⁻¹) (Ioi c) :=
    (integrableOn_Ioi_rpow_of_lt ha hc).congr_fun hrpow.symm measurableSet_Ioi
  have h := riemannianVolume_setOf_fst_mem_and_height_mem hA (measurableSet_Ici (a := c))
  simp only [mem_Ici] at h
  rw [h, inter_eq_left.2 (Ici_subset_Ioi.2 hc), Measure.restrict_congr_set Ioi_ae_eq_Ici.symm,
    ← ofReal_integral_eq_lintegral_ofReal hint
      ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun t ht ↦
        (inv_pos.2 (pow_pos (hc.trans ht) _)).le)),
    setIntegral_congr_fun measurableSet_Ioi hrpow, integral_Ioi_rpow_of_lt ha hc]
  have hexp : -((m : ℝ) + 1) + 1 = -m := by ring
  congr 2
  rw [hexp, Real.rpow_neg hc.le, Real.rpow_natCast, neg_div_neg_eq]

/-- *The volume of a slab region*: for $`0 < t_0`, $`0 < t_1` and $`\dim E \ne 0`, the points
$`(x, t)` with $`x \in A` and $`t_0 \le t \le t_1` have volume
$`\operatorname{vol} A \cdot (t_0^{-(n - 1)} - t_1^{-(n - 1)}) / (n - 1)`, $`n = \dim E + 1`; when
$`t_1 < t_0` both sides vanish. -/
theorem riemannianVolume_setOf_fst_mem_and_height_mem_Icc (hE : Module.finrank ℝ E ≠ 0)
    {A : Set E} (hA : MeasurableSet A) {t₀ t₁ : ℝ} (ht₀ : 0 < t₀) (ht₁ : 0 < t₁) :
    riemannianVolume J (UpperHalfSpace E) {x | (x : P).fst ∈ A ∧ height x ∈ Icc t₀ t₁} =
      volume A * ENNReal.ofReal
        (((t₀ ^ Module.finrank ℝ E)⁻¹ - (t₁ ^ Module.finrank ℝ E)⁻¹) / Module.finrank ℝ E) := by
  set m := Module.finrank ℝ E
  rw [riemannianVolume_setOf_fst_mem_and_height_mem hA measurableSet_Icc]
  congr 1
  rcases lt_or_ge t₁ t₀ with ht | ht
  · -- The slab is empty, and `t₀^{-m} ≤ t₁^{-m}`.
    rw [Icc_eq_empty ht.not_ge, empty_inter, Measure.restrict_empty, lintegral_zero_measure,
      ENNReal.ofReal_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 <|
        inv_anti₀ (pow_pos ht₁ m) (pow_le_pow_left₀ ht₁.le ht.le m)) m.cast_nonneg)]
  -- The density `t⁻ⁿ` is continuous on `[t₀, t₁]`, away from `0`, where it is `t ^ (-(m + 1))`.
  have hcont : ContinuousOn (fun t : ℝ ↦ (t ^ (m + 1))⁻¹) (Icc t₀ t₁) :=
    (continuousOn_pow (m + 1)).inv₀ (f := fun t : ℝ ↦ t ^ (m + 1)) fun t ht' ↦
      pow_ne_zero _ (ht₀.trans_le ht'.1).ne'
  have hzpow : (fun t : ℝ ↦ (t ^ (m + 1))⁻¹) = fun t ↦ t ^ (-((m : ℤ) + 1)) := by
    ext t
    rw [zpow_neg, ← Nat.cast_add_one, zpow_natCast]
  rw [inter_eq_left.2 ((Icc_subset_Ioi_iff ht).2 ht₀),
    ← ofReal_integral_eq_lintegral_ofReal hcont.integrableOn_Icc
      ((ae_restrict_iff' measurableSet_Icc).2 (.of_forall fun t ht' ↦
        (inv_pos.2 (pow_pos (ht₀.trans_le ht'.1) _)).le)),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht, hzpow,
    integral_zpow (Or.inr ⟨by omega, notMem_uIcc_of_lt ht₀ ht₁⟩)]
  congr 1
  push_cast
  have hexpZ : -((m : ℤ) + 1) + 1 = -(m : ℤ) := by ring
  have hexpR : -((m : ℝ) + 1) + 1 = -m := by ring
  rw [hexpZ, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, hexpR, div_neg, ← neg_div, neg_sub]

end MeasurableSpace

/-! ### The volume as a {name}`MeasureSpace` instance -/

/-- The volume of the upper half-space model of hyperbolic space is its Riemannian volume, as for
the upper half-plane
{name (scope := "Mathlib.Analysis.Complex.UpperHalfPlane.Basic")}`UpperHalfPlane`. -/
instance instMeasureSpace : MeasureSpace (UpperHalfSpace E) where
  volume := riemannianVolume J (UpperHalfSpace E)

/-- The measure {name}`volume` on the upper half-space is the Riemannian volume of the hyperbolic
metric. -/
theorem volume_eq_riemannianVolume :
    (volume : Measure (UpperHalfSpace E)) = riemannianVolume J (UpperHalfSpace E) :=
  (rfl)

instance : IsLocallyFiniteMeasure (volume : Measure (UpperHalfSpace E)) :=
  isLocallyFiniteMeasure_riemannianVolume

instance : (volume : Measure (UpperHalfSpace E)).IsOpenPosMeasure :=
  isOpenPosMeasure_riemannianVolume

variable [MeasurableSpace E] [BorelSpace E]

/-- The image in $`E \times \mathbb{R}` of the hyperbolic volume is absolutely continuous with
respect to Lebesgue measure on the half-space $`\{0 < t\}`. -/
theorem map_coe_volume_absolutelyContinuous :
    (volume : Measure (UpperHalfSpace E)).map coe ≪ volume.restrict {p : P | 0 < p.snd} := by
  rw [volume_eq_riemannianVolume, map_coe_riemannianVolume]
  exact withDensity_absolutelyContinuous _ _

/-- Lebesgue measure on the half-space $`\{0 < t\}` of $`E \times \mathbb{R}` is absolutely
continuous with respect to the image of the hyperbolic volume, since the density $`t^{-n}` is
positive there.
-/
theorem absolutelyContinuous_map_coe_volume :
    volume.restrict {p : P | 0 < p.snd} ≪ (volume : Measure (UpperHalfSpace E)).map coe := by
  rw [volume_eq_riemannianVolume, map_coe_riemannianVolume]
  refine withDensity_absolutelyContinuous' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem (measurableSet_lt measurable_const (by fun_prop))] with p hp
  exact (ENNReal.ofReal_pos.2 (inv_pos.2 (pow_pos hp _))).ne'

/-- *Lebesgue-null sets are hyperbolically null*: if a set $`S \subseteq E \times \mathbb{R}` has
Lebesgue measure zero, then the points of the upper half-space lying in {lean}`S` have hyperbolic
volume zero. -/
theorem volume_preimage_coe_null {S : Set P} (hS : volume S = 0) :
    volume (coe ⁻¹' S : Set (UpperHalfSpace E)) = 0 := by
  rw [← measurableEmbedding_coe.map_apply]
  exact map_coe_volume_absolutelyContinuous
    (nonpos_iff_eq_zero.mp (hS ▸ Measure.restrict_apply_le _ S))

/-! ### Hyperbolic three-space -/

/-- *The volume form of hyperbolic three-space*: the volume of $`\mathbb{H}^3` is the pullback of
Lebesgue measure of $`\mathbb{C} \times \mathbb{R}` with density $`t^{-3}`. -/
theorem volume_eq_withDensity :
    (volume : Measure (UpperHalfSpace ℂ)) =
      (volume.comap coe).withDensity fun p ↦ ENNReal.ofReal (height p ^ 3)⁻¹ := by
  rw [volume_eq_riemannianVolume, riemannianVolume_eq_withDensity, Complex.finrank_real_complex]

/-- *The volume of a box in $`\mathbb{H}^3`*: for $`0 < t_0` and $`0 < t_1`, the points
$`(x + y i, t)` with $`x \in [x_0, x_1]`, $`y \in [y_0, y_1]` and $`t \in [t_0, t_1]` have volume
$`(x_1 - x_0)(y_1 - y_0)(t_0^{-2} - t_1^{-2}) / 2`, where a negative factor counts as $`0`. -/
theorem volume_setOf_fst_mem_reProdIm_and_height_mem_Icc {x₀ x₁ y₀ y₁ t₀ t₁ : ℝ} (ht₀ : 0 < t₀)
    (ht₁ : 0 < t₁) :
    volume {p : UpperHalfSpace ℂ |
        (p : WithLp 2 (ℂ × ℝ)).fst ∈ Icc x₀ x₁ ×ℂ Icc y₀ y₁ ∧ height p ∈ Icc t₀ t₁} =
      ENNReal.ofReal (x₁ - x₀) * ENNReal.ofReal (y₁ - y₀) *
        ENNReal.ofReal (((t₀ ^ 2)⁻¹ - (t₁ ^ 2)⁻¹) / 2) := by
  rw [volume_eq_riemannianVolume, riemannianVolume_setOf_fst_mem_and_height_mem_Icc (by simp)
    (measurableSet_Icc.reProdIm measurableSet_Icc) ht₀ ht₁, Complex.volume_reProdIm,
    Real.volume_Icc, Real.volume_Icc, Complex.finrank_real_complex, Nat.cast_ofNat]

/-- *The volume of a cusp box in $`\mathbb{H}^3`*: for $`0 < t_0`, the points $`(x + y i, t)` with
$`x \in [x_0, x_1]`, $`y \in [y_0, y_1]` and $`t_0 \le t` have volume
$`(x_1 - x_0)(y_1 - y_0) t_0^{-2} / 2`, where a negative factor counts as $`0`. -/
theorem volume_setOf_fst_mem_reProdIm_and_le_height {x₀ x₁ y₀ y₁ t₀ : ℝ} (ht₀ : 0 < t₀) :
    volume {p : UpperHalfSpace ℂ |
        (p : WithLp 2 (ℂ × ℝ)).fst ∈ Icc x₀ x₁ ×ℂ Icc y₀ y₁ ∧ t₀ ≤ height p} =
      ENNReal.ofReal (x₁ - x₀) * ENNReal.ofReal (y₁ - y₀) * ENNReal.ofReal ((t₀ ^ 2)⁻¹ / 2) := by
  rw [volume_eq_riemannianVolume, riemannianVolume_setOf_fst_mem_and_le_height (by simp)
    (measurableSet_Icc.reProdIm measurableSet_Icc) ht₀, Complex.volume_reProdIm,
    Real.volume_Icc, Real.volume_Icc, Complex.finrank_real_complex, Nat.cast_ofNat]

end TauCeti.UpperHalfSpace
