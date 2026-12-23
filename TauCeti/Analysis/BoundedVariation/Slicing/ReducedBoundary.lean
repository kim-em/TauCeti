/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoundedVariation.ReducedBoundary.Basic
public import TauCeti.Geometry.MeasureTheory.Rectifiable.TangentialFDeriv
import TauCeti.Analysis.BoundedVariation.HausdorffMeasure
import TauCeti.Analysis.BoundedVariation.Rectifiable
import TauCeti.Analysis.BoundedVariation.ReducedBoundary.Tangent
import TauCeti.Analysis.InnerProductSpace.LinearIsometry
import TauCeti.Analysis.InnerProductSpace.NormDet.Hyperplane
import TauCeti.Analysis.InnerProductSpace.Projection.Basic
import TauCeti.Geometry.MeasureTheory.Rectifiable.AreaFormula
import TauCeti.MeasureTheory.Function.Coarea.LineSection
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import scripts.DocRoles

set_option doc.verso true

/-!
# Lines parallel to a direction meet the reduced boundary transversally

Let $`E` be a real inner product space of dimension $`n \ge 2`, $`\Omega \subseteq E` open, and $`s`
a set of finite perimeter in $`\Omega`, with reduced boundary $`\partial\cdot s`
({name}`TauCeti.reducedBoundary` applied to volume, Ω and s) and measure-theoretic outer normal
$`\nu_s` ({name}`TauCeti.outerNormal` applied to volume, Ω and s). Fix a unit vector $`e`.
Every point of $`E` is $`y + t \cdot e` for a unique $`y \in (\mathbb{R} \cdot e)^{\perp}` and
$`t : \mathbb{R}`, and the line through $`y` meets $`\partial\cdot s` in the points with parameters
in the line section $`\{t \mid y + t \cdot e \in \partial\cdot s\}`.

This file proves the area formula for the projection of $`\partial\cdot s` onto the hyperplane
$`(\mathbb{R} \cdot e)^{\perp}`:

$`\int_{\partial\cdot s} |\langle \nu_s, e\rangle| \, w \, dH^{n-1} = \int_{(\mathbb{R} \cdot e)^{\perp}} \sum_{t : y + t \cdot e \in \partial\cdot s} w(y + t \cdot e) \, dy`

for every a.e. measurable weight $`w \ge 0`
({forward}`TauCeti.setLIntegral_abs_inner_outerNormal_mul_eq_lintegral_tsum`), and draws its
consequences for almost every line:

* the number of points in which the line through $`y` meets $`\partial\cdot s` integrates to
  $`\int_{\partial\cdot s} |\langle \nu_s, e\rangle| \, dH^{n-1} \le P(s; \Omega)`
  ({forward}`TauCeti.setLIntegral_abs_inner_outerNormal_eq_lintegral_encard`,
  {forward}`TauCeti.lintegral_encard_lineSection_reducedBoundary_le_perimeter`); that almost every
  line meets $`\partial\cdot s` in finitely many points already follows from
  $`H^{n-1}(\partial\cdot s) \le P(s; \Omega)`
  ({name}`TauCeti.euclideanHausdorffMeasure_reducedBoundary_le_perimeter`) and
  {name}`TauCeti.ae_finite_lineSection_of_euclideanHausdorffMeasure`;
* for almost every $`y` the line meets $`\partial\cdot s` only transversally,
  $`\langle \nu_s(y + t \cdot e), e\rangle \ne 0` at each point of intersection
  ({forward}`TauCeti.ae_inner_outerNormal_add_smul_ne_zero`), although the part of
  $`\partial\cdot s` where $`\nu_s` is orthogonal to $`e` may have positive $`H^{n-1}`-measure;
* over a Borel set $`G` of the hyperplane, the reciprocal cosines $`|\langle \nu_s, e\rangle|^{-1}`
  summed over the intersection points integrate to the $`H^{n-1}`-measure of the transversal part of
  $`\partial\cdot s` above $`G` ({forward}`TauCeti.setLIntegral_tsum_inv_abs_inner_outerNormal_eq`).

These are the transversality and counting statements of the slicing theorem for sets of finite
perimeter. The reduced boundary depends only on the a.e. class of $`s` in $`\Omega`
({name}`TauCeti.reducedBoundary_congr_ae`), so all of them pass unchanged to a.e. equal sets.

The proof applies the tangential area formula on countably rectifiable sets
({name}`LocallyLipschitzOn.lintegral_tangentialJacobian_mul_eq_lintegral_tsum`) to the orthogonal
projection onto $`(\mathbb{R} \cdot e)^{\perp}`. De Giorgi's theorem makes $`\partial\cdot s`
countably $`(n - 1)`-rectifiable ({name}`TauCeti.countablyRectifiable_reducedBoundary`) with
approximate tangent plane $`(\mathbb{R} \cdot \nu_s)^{\perp}`
({name}`TauCeti.isApproximateTangentPlane_reducedBoundary`), so the tangential Jacobian of the
projection is the Jacobian of the projection between the hyperplanes
$`(\mathbb{R} \cdot \nu_s)^{\perp}` and $`(\mathbb{R} \cdot e)^{\perp}`, which is
$`|\langle \nu_s, e\rangle|` ({name}`LinearMap.normDet_domRestrict_orthogonalProjectionOnto`). The
fibre of the projection over $`y` is the line through $`y` parallel to $`e`, and on the hyperplane
$`(\mathbb{R} \cdot e)^{\perp}` the $`(n - 1)`-dimensional Hausdorff measure is its volume.

## References

* F. Maggi, _Sets of Finite Perimeter and Geometric Variational Problems_, Cambridge University
  Press, 2012, §18.3 (slicing sets of finite perimeter by lines).
* L. Ambrosio, N. Fusco, D. Pallara, *Functions of Bounded Variation and Free Discontinuity
  Problems*, Oxford University Press, 2000, §3.11 and Theorem 2.93 (area formula on rectifiable
  sets).
* H. Federer, _Geometric Measure Theory_, Springer, 1969, 3.2.20 and 4.5.9.
-/

public section

open MeasureTheory Set Module TopologicalSpace
open scoped ENNReal RealInnerProductSpace

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Opens E} {s : Set E}

/-- A set of finite perimeter has reduced boundary of finite $`H^{n-1}`-measure. -/
private theorem isFiniteMeasure_restrict_reducedBoundary (hP : perimeter volume Ω s ≠ ∞) :
    IsFiniteMeasure (μHE[finrank ℝ E - 1].restrict (reducedBoundary volume Ω s)) :=
  isFiniteMeasure_restrict.2
    (ne_top_of_le_ne_top hP euclideanHausdorffMeasure_reducedBoundary_le_perimeter)

/-- *The tangential Jacobian of the projection onto a hyperplane along the reduced boundary.* In
dimension $`n \ge 2`, at $`H^{n-1}`-almost every point $`x` of the reduced boundary of a set of
finite perimeter, the orthogonal projection onto {lean}`(ℝ ∙ e)ᗮ` has tangential Jacobian
$`|\langle \nu_s(x), e\rangle|` along $`\partial\cdot s`. -/
theorem ae_tangentialJacobian_orthogonalProjectionOnto_reducedBoundary
    (hn : 2 ≤ finrank ℝ E) (hP : perimeter volume Ω s ≠ ∞) {e : E} (he : ‖e‖ = 1) :
    ∀ᵐ x ∂μHE[finrank ℝ E - 1], x ∈ reducedBoundary volume Ω s →
      tangentialJacobian (finrank ℝ E - 1) (reducedBoundary volume Ω s)
        (ℝ ∙ e)ᗮ.orthogonalProjectionOnto x = |⟪outerNormal volume Ω s x, e⟫| := by
  have := isFiniteMeasure_restrict_reducedBoundary hP
  filter_upwards [(countablyRectifiable_reducedBoundary (μ := volume) (Ω := Ω) (s := s)
    ).ae_existsUnique_isApproximateTangentPlane
    measurableSet_reducedBoundary.nullMeasurableSet] with x hu hx
  have hT := isApproximateTangentPlane_reducedBoundary hn hx
  rw [(ℝ ∙ e)ᗮ.orthogonalProjectionOnto.hasFDerivAt.hasFDerivWithinAt.tangentialJacobian_eq
      (hu hx), hT.approximateTangentPlane_eq fun Q hQ => (hu hx).unique hQ hT,
    LinearMap.normDet_domRestrict_orthogonalProjectionOnto (norm_outerNormal hx) he]

/-- The tangential area formula for the projection onto {lean}`(ℝ ∙ e)ᗮ` along $`\partial\cdot s`,
with the fibres written as line sections and the target measure as volume, together with the
measurability of its right side. -/
private theorem aemeasurable_tsum_and_setLIntegral_eq_lintegral_tsum
    (hP : perimeter volume Ω s ≠ ∞) {e : E} (he : e ≠ 0) {w : E → ℝ≥0∞}
    (hw : AEMeasurable w (μHE[finrank ℝ E - 1].restrict (reducedBoundary volume Ω s))) :
    AEMeasurable (fun y : (ℝ ∙ e)ᗮ =>
        ∑' t : {t : ℝ | (y : E) + t • e ∈ reducedBoundary volume Ω s}, w ((y : E) + (t : ℝ) • e))
        volume ∧
      ∫⁻ x in reducedBoundary volume Ω s, ENNReal.ofReal (tangentialJacobian (finrank ℝ E - 1)
          (reducedBoundary volume Ω s) (ℝ ∙ e)ᗮ.orthogonalProjectionOnto x) * w x
          ∂μHE[finrank ℝ E - 1] =
        ∫⁻ y : (ℝ ∙ e)ᗮ, ∑' t : {t : ℝ | (y : E) + t • e ∈ reducedBoundary volume Ω s},
          w ((y : E) + (t : ℝ) • e) := by
  have := isFiniteMeasure_restrict_reducedBoundary hP
  have hvol : (μHE[finrank ℝ E - 1] : Measure (ℝ ∙ e)ᗮ) = volume := by
    rw [← Submodule.finrank_orthogonal_span_singleton_eq_finrank_sub_one he,
      InnerProductSpace.euclideanHausdorffMeasure_eq_volume]
  have hg : LocallyLipschitzOn (reducedBoundary volume Ω s) (ℝ ∙ e)ᗮ.orthogonalProjectionOnto :=
    (ℝ ∙ e)ᗮ.orthogonalProjectionOnto.lipschitzWith.locallyLipschitz.locallyLipschitzOn
  have hE := countablyRectifiable_reducedBoundary (μ := volume) (Ω := Ω) (s := s)
  have hEm : NullMeasurableSet (reducedBoundary volume Ω s) μHE[finrank ℝ E - 1] :=
    measurableSet_reducedBoundary.nullMeasurableSet
  have hm := hg.aemeasurable_tsum_fiber hE hEm hw
  have heq := hg.lintegral_tangentialJacobian_mul_eq_lintegral_tsum hE hEm hw
  rw [hvol] at hm heq
  simp_rw [tsum_inter_preimage_orthogonalProjectionOnto_singleton he _ w] at hm heq
  exact ⟨hm, heq⟩

/-- The line sums of an a.e. measurable weight over the points where the lines parallel to {lean}`e`
meet the reduced boundary form an a.e. measurable function on {lean}`(ℝ ∙ e)ᗮ`, for any nonzero
{lean}`e`. -/
theorem aemeasurable_tsum_lineSection_reducedBoundary (hP : perimeter volume Ω s ≠ ∞)
    {e : E} (he : e ≠ 0) {w : E → ℝ≥0∞}
    (hw : AEMeasurable w (μHE[finrank ℝ E - 1].restrict (reducedBoundary volume Ω s))) :
    AEMeasurable (fun y : (ℝ ∙ e)ᗮ =>
      ∑' t : {t : ℝ | (y : E) + t • e ∈ reducedBoundary volume Ω s}, w ((y : E) + (t : ℝ) • e))
      volume :=
  (aemeasurable_tsum_and_setLIntegral_eq_lintegral_tsum hP he hw).1

/-- *The area formula for the projection of the reduced boundary onto a hyperplane.* In dimension
$`n \ge 2`, for a set {lean}`s` of finite perimeter in {lean}`Ω`, a unit vector {lean}`e` and an
a.e. measurable weight $`w \ge 0` on $`\partial\cdot s`,

$`\int_{\partial\cdot s} |\langle \nu_s, e\rangle| \, w \, dH^{n-1} = \int_{(\mathbb{R} \cdot e)^{\perp}} \sum_{t : y + t \cdot e \in \partial\cdot s} w(y + t \cdot e) \, dy`.
-/
theorem setLIntegral_abs_inner_outerNormal_mul_eq_lintegral_tsum (hn : 2 ≤ finrank ℝ E)
    (hP : perimeter volume Ω s ≠ ∞) {e : E} (he : ‖e‖ = 1) {w : E → ℝ≥0∞}
    (hw : AEMeasurable w (μHE[finrank ℝ E - 1].restrict (reducedBoundary volume Ω s))) :
    ∫⁻ x in reducedBoundary volume Ω s,
        ENNReal.ofReal |⟪outerNormal volume Ω s x, e⟫| * w x ∂μHE[finrank ℝ E - 1] =
      ∫⁻ y : (ℝ ∙ e)ᗮ, ∑' t : {t : ℝ | (y : E) + t • e ∈ reducedBoundary volume Ω s},
        w ((y : E) + (t : ℝ) • e) := by
  rw [← (aemeasurable_tsum_and_setLIntegral_eq_lintegral_tsum hP (ne_zero_of_norm_ne_zero
    (he ▸ one_ne_zero)) hw).2]
  refine setLIntegral_congr_fun_ae measurableSet_reducedBoundary ?_
  filter_upwards [ae_tangentialJacobian_orthogonalProjectionOnto_reducedBoundary hn hP he]
    with x hx hxs
  rw [hx hxs]

/-- *Counting the intersections of lines with the reduced boundary.* In dimension $`n \ge 2`, for a
set {lean}`s` of finite perimeter in {lean}`Ω` and a unit vector {lean}`e`, the number of points in
which the line through $`y` parallel to {lean}`e` meets $`\partial\cdot s` integrates over
{lean}`(ℝ ∙ e)ᗮ` to $`\int_{\partial\cdot s} |\langle \nu_s, e\rangle| \, dH^{n-1}`. -/
theorem setLIntegral_abs_inner_outerNormal_eq_lintegral_encard (hn : 2 ≤ finrank ℝ E)
    (hP : perimeter volume Ω s ≠ ∞) {e : E} (he : ‖e‖ = 1) :
    ∫⁻ x in reducedBoundary volume Ω s,
        ENNReal.ofReal |⟪outerNormal volume Ω s x, e⟫| ∂μHE[finrank ℝ E - 1] =
      ∫⁻ y : (ℝ ∙ e)ᗮ, {t : ℝ | (y : E) + t • e ∈ reducedBoundary volume Ω s}.encard := by
  simpa only [Pi.one_apply, mul_one, ENNReal.tsum_set_one] using
    setLIntegral_abs_inner_outerNormal_mul_eq_lintegral_tsum hn hP he (w := 1) aemeasurable_const

/-- In dimension $`n \ge 2`, the number of points in which the lines parallel to a unit vector
{lean}`e` meet the reduced boundary of a set {lean}`s` integrates over {lean}`(ℝ ∙ e)ᗮ` to at most
the perimeter of {lean}`s` in {lean}`Ω`. -/
theorem lintegral_encard_lineSection_reducedBoundary_le_perimeter (hn : 2 ≤ finrank ℝ E)
    (hP : perimeter volume Ω s ≠ ∞) {e : E} (he : ‖e‖ = 1) :
    ∫⁻ y : (ℝ ∙ e)ᗮ, {t : ℝ | (y : E) + t • e ∈ reducedBoundary volume Ω s}.encard ≤
      perimeter volume Ω s := by
  rw [← setLIntegral_abs_inner_outerNormal_eq_lintegral_encard hn hP he]
  refine (setLIntegral_mono' measurableSet_reducedBoundary fun x hx => ?_).trans
    ((setLIntegral_one _).trans_le euclideanHausdorffMeasure_reducedBoundary_le_perimeter)
  refine ENNReal.ofReal_le_one.2 ((abs_real_inner_le_norm _ _).trans ?_)
  rw [norm_outerNormal hx, he, one_mul]

/-- *Almost every line meets the reduced boundary transversally.* In dimension $`n \ge 2`, for a set
{lean}`s` of finite perimeter in {lean}`Ω` and a unit vector {lean}`e`, for almost every
$`y \in (\mathbb{R} \cdot e)^{\perp}` the outer normal is not orthogonal to {lean}`e` at any point
in which the line through $`y` parallel to {lean}`e` meets $`\partial\cdot s`. -/
theorem ae_inner_outerNormal_add_smul_ne_zero (hn : 2 ≤ finrank ℝ E)
    (hP : perimeter volume Ω s ≠ ∞) {e : E} (he : ‖e‖ = 1) :
    ∀ᵐ y : (ℝ ∙ e)ᗮ, ∀ t : ℝ, (y : E) + t • e ∈ reducedBoundary volume Ω s →
      ⟪outerNormal volume Ω s ((y : E) + t • e), e⟫ ≠ 0 := by
  set Z := {x : E | ⟪outerNormal volume Ω s x, e⟫ = 0}
  have hZ : MeasurableSet Z :=
    measurableSet_eq_fun measurable_outerNormal.inner_const measurable_const
  have hw : AEMeasurable (Z.indicator (1 : E → ℝ≥0∞))
      (μHE[finrank ℝ E - 1].restrict (reducedBoundary volume Ω s)) :=
    (measurable_one.indicator hZ).aemeasurable
  have h0 := setLIntegral_abs_inner_outerNormal_mul_eq_lintegral_tsum hn hP he hw
  -- The weight vanishes where `|⟪ν_s, e⟫|` does not, so the left side of the area formula is `0`.
  have hzero (x : E) : ENNReal.ofReal |⟪outerNormal volume Ω s x, e⟫| * Z.indicator 1 x = 0 := by
    by_cases hx : ⟪outerNormal volume Ω s x, e⟫ = 0 <;> simp [Z, hx]
  rw [lintegral_congr hzero, lintegral_zero, eq_comm, lintegral_eq_zero_iff'
    (aemeasurable_tsum_lineSection_reducedBoundary hP
      (ne_zero_of_norm_ne_zero (he ▸ one_ne_zero)) hw)] at h0
  filter_upwards [h0] with y hy t ht
  simpa [Z] using tsum_eq_zero_iff.1 hy ⟨t, ht⟩

/-- *Reciprocal cosines integrate to the transversal area.* In dimension $`n \ge 2`, for a set
{lean}`s` of finite perimeter in {lean}`Ω`, a unit vector {lean}`e` and a measurable set
$`G \subseteq (\mathbb{R} \cdot e)^{\perp}`, summing $`|\langle \nu_s, e\rangle|^{-1}` over the
points in which the line through $`y` parallel to {lean}`e` meets $`\partial\cdot s` and integrating
over $`y \in G` gives the $`H^{n-1}`-measure of the part of $`\partial\cdot s` above {lean}`G` at
which $`\nu_s` is not orthogonal to {lean}`e`. -/
theorem setLIntegral_tsum_inv_abs_inner_outerNormal_eq (hn : 2 ≤ finrank ℝ E)
    (hP : perimeter volume Ω s ≠ ∞) {e : E} (he : ‖e‖ = 1) {G : Set (ℝ ∙ e)ᗮ}
    (hG : MeasurableSet G) :
    ∫⁻ y in G, ∑' t : {t : ℝ | (y : E) + t • e ∈ reducedBoundary volume Ω s},
        ENNReal.ofReal |⟪outerNormal volume Ω s ((y : E) + (t : ℝ) • e), e⟫|⁻¹ =
      μHE[finrank ℝ E - 1] (reducedBoundary volume Ω s ∩
        (ℝ ∙ e)ᗮ.orthogonalProjectionOnto ⁻¹' G ∩ {x | ⟪outerNormal volume Ω s x, e⟫ ≠ 0}) := by
  have hc : Measurable fun x => ⟪outerNormal volume Ω s x, e⟫ :=
    measurable_outerNormal.inner_const
  have hπ : Measurable (ℝ ∙ e)ᗮ.orthogonalProjectionOnto :=
    (ℝ ∙ e)ᗮ.orthogonalProjectionOnto.continuous.measurable
  have hw : Measurable fun x => G.indicator 1 ((ℝ ∙ e)ᗮ.orthogonalProjectionOnto x) *
      ENNReal.ofReal |⟪outerNormal volume Ω s x, e⟫|⁻¹ :=
    ((measurable_one.indicator hG).comp hπ).mul
      (continuous_abs.measurable.comp hc).inv.ennreal_ofReal
  set T := (ℝ ∙ e)ᗮ.orthogonalProjectionOnto ⁻¹' G ∩ {x | ⟪outerNormal volume Ω s x, e⟫ ≠ 0}
  have hT : MeasurableSet T :=
    (hG.preimage hπ).inter (measurableSet_eq_fun hc measurable_const).compl
  -- On the left of the area formula, the weight times `|⟪ν_s, e⟫|` is the indicator of `T`.
  have hleft (x : E) : ENNReal.ofReal |⟪outerNormal volume Ω s x, e⟫| *
      (G.indicator 1 ((ℝ ∙ e)ᗮ.orthogonalProjectionOnto x) *
        ENNReal.ofReal |⟪outerNormal volume Ω s x, e⟫|⁻¹) = T.indicator 1 x := by
    by_cases hx : (ℝ ∙ e)ᗮ.orthogonalProjectionOnto x ∈ G
    · by_cases hcx : ⟪outerNormal volume Ω s x, e⟫ = 0
      · simp [T, hx, hcx]
      · simp [T, hx, hcx, ENNReal.mul_inv_cancel]
    · simp [T, hx]
  -- On the right, every point of the line through `y` projects to `y`.
  have h := setLIntegral_abs_inner_outerNormal_mul_eq_lintegral_tsum hn hP he hw.aemeasurable
  simp only [hleft, Submodule.orthogonalProjectionOnto_add_smul, ENNReal.tsum_mul_left] at h
  rw [lintegral_indicator_one hT, Measure.restrict_apply hT] at h
  have hset : reducedBoundary volume Ω s ∩ (ℝ ∙ e)ᗮ.orthogonalProjectionOnto ⁻¹' G ∩
      {x | ⟪outerNormal volume Ω s x, e⟫ ≠ 0} = T ∩ reducedBoundary volume Ω s := by
    ext x
    simp only [T, mem_inter_iff]
    tauto
  rw [← lintegral_indicator hG, hset, h]
  congr 1 with y
  by_cases hy : y ∈ G <;> simp [hy]

end TauCeti
