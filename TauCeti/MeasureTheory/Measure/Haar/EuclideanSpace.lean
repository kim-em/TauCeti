/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import TauCeti.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Normed.Lp.PiLp.Basic
import Mathlib.MeasureTheory.Integral.Prod
import scripts.DocRoles

set_option doc.verso true

/-!
# Additive Haar measures on Euclidean space and Lebesgue measure on $`\iota \to \mathbb{R}`

Every additive Haar measure $`\mu` on {forward_lean}`EuclideanSpace ℝ ι` is a positive finite
multiple $`a \cdot \operatorname{volume}` of the volume measure, and
{name (full := WithLp.ofLp)}`ofLp` carries the volume measure to Lebesgue measure on
$`\iota \to \mathbb{R}`. So {name (full := WithLp.ofLp)}`ofLp` carries $`\mu` to
$`a \cdot \operatorname{volume}`, and $`\mu` gives the preimage under
{name (full := WithLp.ofLp)}`ofLp` of a set $`S \subseteq \iota \to \mathbb{R}` the measure
$`a \cdot \operatorname{volume}(S)`. In particular a cube, the preimage of a sup-norm closed ball,
can be compared with the concentric Euclidean ball: the cube of half-side $`r` has measure at most
$`\sqrt{n}^n` times that of the Euclidean ball of radius $`r`, since that ball contains the cube of
half-side $`r / \sqrt{n}`.

## Main results

* {forward}`EuclideanSpace.exists_map_toLp_symm_eq_smul`: an additive Haar measure is carried by
  {name (full := WithLp.ofLp)}`ofLp` to a positive finite multiple of Lebesgue measure.
* {forward}`EuclideanSpace.measure_preimage_ofLp`: the measure of a preimage under
  {name (full := WithLp.ofLp)}`ofLp`.
* {forward}`EuclideanSpace.measure_preimage_ofLp_closedBall`,
  {forward}`EuclideanSpace.measure_preimage_ofLp_ball`: the measure of a cube.
* {forward}`EuclideanSpace.measure_preimage_ofLp_closedBall_le`: a cube has measure at most
  $`\sqrt{n}^n` times that of the Euclidean ball of the same radius.
* {forward}`EuclideanSpace.measurePreserving_consEquivL`: splitting off the first coordinate
  identifies the volume of $`\mathbb{R}^{n+1}` with the product of the volumes of $`\mathbb{R}` and
  $`\mathbb{R}^n`.
* {forward}`EuclideanSpace.quasiMeasurePreserving_toLp_mul`: scaling the coordinates by nonzero
  factors is quasi-measure-preserving.
* {forward}`EuclideanSpace.ae_forall_apply_ne_zero`: almost every point has no vanishing coordinate.
* {forward}`TauCeti.measurePreserving_euclideanPlaneEquivProd`: the coordinates of the Euclidean
  plane identify its volume with the product of Lebesgue measures on
  $`\mathbb{R} \times \mathbb{R}`.
* {forward}`TauCeti.measurePreserving_euclideanSpaceEquivProd`: splitting off the $`i`-th
  coordinate, {forward_lean}`TauCeti.euclideanSpaceEquivProd i`, identifies the volume of
  $`\mathbb{R}^{n+1}` with the product of the volumes of $`\mathbb{R}` and $`\mathbb{R}^n`.
* {forward}`TauCeti.euclideanSpaceEquivProd_symm_eq_add_smul_single`: along its first argument, the
  inverse chart is the coordinate line in the direction of the $`i`-th basis vector.
* {forward}`TauCeti.integrable_comp_euclideanSpaceEquivProd_symm`: integrable functions stay
  integrable in these coordinates.
* {forward}`TauCeti.lintegral_eq_lintegral_euclideanSpaceEquivProd_symm`,
  {forward}`TauCeti.integral_eq_integral_euclideanSpaceEquivProd_symm`: Fubini's theorem in these
  coordinates, integrating first along the $`i`-th coordinate line.
-/

public section

open MeasureTheory Metric WithLp
open scoped ENNReal

namespace EuclideanSpace

variable {ι : Type*} [Fintype ι]

/-- An additive Haar measure on {lean}`EuclideanSpace ℝ ι` is carried by {name}`ofLp` to a positive
finite multiple of Lebesgue measure on $`\iota \to \mathbb{R}`. -/
theorem exists_map_toLp_symm_eq_smul (μ : Measure (EuclideanSpace ℝ ι)) [μ.IsAddHaarMeasure] :
    ∃ a : ℝ≥0∞, a ≠ 0 ∧ a ≠ ⊤ ∧ μ.map (MeasurableEquiv.toLp 2 (ι → ℝ)).symm = a • volume := by
  refine ⟨Measure.addHaarScalarFactor μ volume, ENNReal.coe_ne_zero.2
    (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure μ volume).ne', ENNReal.coe_ne_top, ?_⟩
  conv_lhs => rw [Measure.isAddLeftInvariant_eq_smul μ volume]
  rw [Measure.map_smul, (volume_preserving_symm_measurableEquiv_toLp ι).map_eq,
    Measure.coe_nnreal_smul]
  exact (MeasurableEquiv.toLp 2 (ι → ℝ)).symm.measurable.aemeasurable

/-- If {name}`ofLp` carries {lean}`μ` to $`a \cdot \operatorname{volume}`, then {lean}`μ` gives the
preimage of {lean}`S` the measure {lean}`a * volume S`. -/
theorem measure_preimage_ofLp {μ : Measure (EuclideanSpace ℝ ι)} {a : ℝ≥0∞}
    (he : μ.map (MeasurableEquiv.toLp 2 (ι → ℝ)).symm = a • volume) (S : Set (ι → ℝ)) :
    μ (ofLp ⁻¹' S) = a * volume S := by
  rw [← MeasurableEquiv.coe_toLp_symm, ← MeasurableEquiv.map_apply, he, _root_.smul_apply,
    smul_eq_mul]

/-- If {name}`ofLp` carries {lean}`μ` to $`a \cdot \operatorname{volume}`, then {lean}`μ` gives the
cube of half-side $`r \ge 0` the measure $`a (2r)^n`. -/
theorem measure_preimage_ofLp_closedBall {μ : Measure (EuclideanSpace ℝ ι)} {a : ℝ≥0∞}
    (he : μ.map (MeasurableEquiv.toLp 2 (ι → ℝ)).symm = a • volume) (y : ι → ℝ) {r : ℝ}
    (hr : 0 ≤ r) :
    μ (ofLp ⁻¹' closedBall y r) = a * ENNReal.ofReal ((2 * r) ^ Fintype.card ι) := by
  rw [measure_preimage_ofLp he, Real.volume_pi_closedBall _ hr]

/-- If {name}`ofLp` carries {lean}`μ` to $`a \cdot \operatorname{volume}`, then {lean}`μ` gives the
open cube of half-side $`r > 0` the measure $`a (2r)^n`. -/
theorem measure_preimage_ofLp_ball {μ : Measure (EuclideanSpace ℝ ι)} {a : ℝ≥0∞}
    (he : μ.map (MeasurableEquiv.toLp 2 (ι → ℝ)).symm = a • volume) (y : ι → ℝ) {r : ℝ}
    (hr : 0 < r) :
    μ (ofLp ⁻¹' ball y r) = a * ENNReal.ofReal ((2 * r) ^ Fintype.card ι) := by
  rw [measure_preimage_ofLp he, Real.volume_pi_ball _ hr]

/-- The Euclidean ball $`B(x, r)` lies in the cube of half-side {lean}`r` centred at {lean}`x`,
whose measure is at most $`\sqrt{n}^n` times that of the ball. -/
theorem measure_preimage_ofLp_closedBall_le [Nonempty ι] (μ : Measure (EuclideanSpace ℝ ι))
    [μ.IsAddHaarMeasure] (x : EuclideanSpace ℝ ι) (r : ℝ) :
    μ (ofLp ⁻¹' closedBall (ofLp x) r) ≤
      ENNReal.ofReal (√(Fintype.card ι) ^ Fintype.card ι) * μ (ball x r) := by
  obtain ⟨a, -, -, he⟩ := exists_map_toLp_symm_eq_smul μ
  -- For `r ≤ 0` the cube is empty or a point, hence null.
  rcases le_or_gt r 0 with hr | hr
  · rw [measure_preimage_ofLp he, measure_mono_null (closedBall_subset_closedBall hr)
      (by rw [closedBall_zero]; exact measure_singleton _), mul_zero]
    exact zero_le
  have hs : 0 < √(Fintype.card ι : ℝ) := sqrt_card_pos
  -- The ball contains the cube of half-side `r / √n`.
  have hsub : ofLp ⁻¹' ball (ofLp x) (r / √(Fintype.card ι)) ⊆ ball x r := by
    convert PiLp.preimage_ofLp_ball_subset_ball x (r / √(Fintype.card ι)) using 2
    field_simp
  refine le_trans (le_of_eq ?_) (mul_le_mul_right (measure_mono hsub) _)
  rw [measure_preimage_ofLp_closedBall he _ hr.le, measure_preimage_ofLp_ball he _ (by positivity),
    mul_left_comm, ← ENNReal.ofReal_mul (by positivity), ← mul_pow]
  congr 3
  field_simp

/-- Splitting off the first coordinate carries the product of Lebesgue measure on $`\mathbb{R}` and
the volume of $`\mathbb{R}^n` to the volume of $`\mathbb{R}^{n+1}`. -/
theorem measurePreserving_consEquivL (n : ℕ) : MeasurePreserving (consEquivL ℝ n) := by
  have h : MeasurePreserving (fun z : ℝ × EuclideanSpace ℝ (Fin n) => (z.1, ofLp z.2)) :=
    (MeasurePreserving.id volume).prod (PiLp.volume_preserving_ofLp (Fin n))
  have hcons : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm
      ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ)))
      (volume : Measure (Fin (n + 1) → ℝ)) := by
    simpa [volume_pi] using
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => (volume : Measure ℝ)) 0).symm
  convert ((PiLp.volume_preserving_toLp (Fin (n + 1))).comp hcons).comp h using 1
  ext z i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp

/-- Scaling each coordinate of {lean}`EuclideanSpace ℝ ι` by a nonzero factor is
quasi-measure-preserving for the volume: it is the linear map of a diagonal matrix with nonzero
determinant. -/
theorem quasiMeasurePreserving_toLp_mul {c : ι → ℝ} (hc : ∀ i, c i ≠ 0) :
    QuasiMeasurePreserving (fun ξ : EuclideanSpace ℝ ι ↦ WithLp.toLp 2 fun i ↦ c i * ξ i)
      volume volume := by
  classical
  have hdiag := Measure.LinearMap.quasiMeasurePreserving volume (Matrix.diagonal c).mulVecLin
    (by
      rw [Matrix.det_mulVecLin, Matrix.det_diagonal]
      exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hc i)
  convert (PiLp.volume_preserving_toLp ι).quasiMeasurePreserving.comp
    (hdiag.comp (PiLp.volume_preserving_ofLp ι).quasiMeasurePreserving) using 1
  ext ξ i
  simp [Matrix.mulVec_diagonal]

/-- Almost every point of {lean}`EuclideanSpace ℝ ι` has no vanishing coordinate: the coordinate
hyperplanes are null. -/
theorem ae_forall_apply_ne_zero : ∀ᵐ ξ : EuclideanSpace ℝ ι, ∀ i, ξ i ≠ 0 :=
  ae_all_iff.2 fun i ↦
    (PiLp.volume_preserving_ofLp ι).quasiMeasurePreserving.ae (p := fun x ↦ x i ≠ 0)
      (by simpa only [volume_pi] using Measure.ae_eval_ne (fun _ ↦ volume) i 0)

end EuclideanSpace

namespace TauCeti

open MeasureTheory EuclideanSpace

/-- Projection onto the unique coordinate of a Euclidean line preserves actual volume. -/
theorem volume_preserving_euclideanSpace_proj {ι : Type*} [hι : Fintype ι] [Unique ι] (i : ι) :
    MeasurePreserving (proj (𝕜 := ℝ) i) volume volume := by
  have he : hι = Unique.fintype := Subsingleton.elim _ _
  cases he
  have hm := (volume_preserving_funUnique ι ℝ).comp (PiLp.volume_preserving_ofLp ι)
  convert hm using 1
  funext z
  exact congrArg (fun j ↦ z j) (Subsingleton.elim i default)

/-- The unique-coordinate projection is a measurable embedding, so normalized volume
transport also applies to arbitrary restricted integrals. -/
theorem measurableEmbedding_euclideanSpace_proj {ι : Type*} [Unique ι] (i : ι) :
    MeasurableEmbedding (proj (𝕜 := ℝ) i) := by
  have hm := (PiLp.equivOfUnique 2 ℝ (fun _ : ι ↦ ℝ)).toHomeomorph.isClosedEmbedding
    |>.measurableEmbedding
  convert hm using 1
  funext z
  exact congrArg (fun j ↦ z j) (Subsingleton.elim i default)

/-- Integrating a function of the unique coordinate of a Euclidean line over the preimage of
{lean}`s` is integrating it over {lean}`s`. -/
theorem setIntegral_comp_euclideanSpace_proj_preimage {ι : Type*} [Fintype ι] [Unique ι]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (g : ℝ → G) (s : Set ℝ) (i : ι) :
    ∫ z in proj (𝕜 := ℝ) i ⁻¹' s, g (z i) = ∫ t in s, g t :=
  (volume_preserving_euclideanSpace_proj i).setIntegral_preimage_emb
    (measurableEmbedding_euclideanSpace_proj i) g s

/-- The coordinates $`(y_0, y_1)` of a point of the Euclidean plane, as a measurable equivalence
onto $`\mathbb{R} \times \mathbb{R}`. It preserves volume
({forward}`TauCeti.measurePreserving_euclideanPlaneEquivProd`). -/
noncomputable def euclideanPlaneEquivProd : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow

@[simp]
theorem euclideanPlaneEquivProd_apply (y : EuclideanSpace ℝ (Fin 2)) :
    euclideanPlaneEquivProd y = (y 0, y 1) :=
  (rfl)

@[simp]
theorem euclideanPlaneEquivProd_symm_apply (z : ℝ × ℝ) :
    euclideanPlaneEquivProd.symm z = WithLp.toLp 2 ![z.1, z.2] :=
  (rfl)

theorem coe_euclideanPlaneEquivProdL :
    ⇑euclideanPlaneEquivProdL = euclideanPlaneEquivProd := by
  funext y
  simp only [euclideanPlaneEquivProdL_apply, euclideanPlaneEquivProd_apply]

theorem coe_euclideanPlaneEquivProdL_symm :
    ⇑euclideanPlaneEquivProdL.symm = euclideanPlaneEquivProd.symm := by
  funext z
  simp only [euclideanPlaneEquivProdL_symm_apply, euclideanPlaneEquivProd_symm_apply]

/-- The coordinates of the Euclidean plane carry its volume to the product of Lebesgue measures. -/
theorem measurePreserving_euclideanPlaneEquivProd :
    MeasurePreserving euclideanPlaneEquivProd :=
  (volume_preserving_finTwoArrow ℝ).comp (volume_preserving_symm_measurableEquiv_toLp (Fin 2))

/-- Euclidean plane coordinates transport set integrals to product Lebesgue measure. -/
theorem setIntegral_preimage_euclideanPlaneEquivProd_eq_prod
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {S : Set (ℝ × ℝ)}
    (g : EuclideanSpace ℝ (Fin 2) → G) :
    (∫ z in euclideanPlaneEquivProd ⁻¹' S, g z) =
      ∫ z in S, (g ∘ euclideanPlaneEquivProdL.symm) z ∂(volume : Measure ℝ).prod volume := by
  rw [← Measure.volume_eq_prod,
    ← measurePreserving_euclideanPlaneEquivProd.setIntegral_preimage_emb
      euclideanPlaneEquivProd.measurableEmbedding]
  simp only [Function.comp_apply, coe_euclideanPlaneEquivProdL_symm,
    MeasurableEquiv.symm_apply_apply]

/-- On the preimage of a product set in the Euclidean plane, a set integral is the iterated
Lebesgue integral with the first coordinate as the outer variable. -/
theorem setIntegral_preimage_euclideanPlaneEquivProd_eq_iterated
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {s t : Set ℝ}
    {g : EuclideanSpace ℝ (Fin 2) → G}
    (hg : IntegrableOn (g ∘ euclideanPlaneEquivProdL.symm) (s ×ˢ t)
      ((volume : Measure ℝ).prod volume)) :
    (∫ z in euclideanPlaneEquivProd ⁻¹' (s ×ˢ t), g z) =
      ∫ x in s, ∫ y in t, g (euclideanPlaneEquivProdL.symm (x, y)) := by
  rw [setIntegral_preimage_euclideanPlaneEquivProd_eq_prod]
  exact setIntegral_prod _ hg

/-- On the preimage of a product set in the Euclidean plane, a set integral is the iterated
Lebesgue integral with the second coordinate as the outer variable. -/
theorem setIntegral_preimage_euclideanPlaneEquivProd_eq_iterated_swap
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {s t : Set ℝ}
    {g : EuclideanSpace ℝ (Fin 2) → G}
    (hg : IntegrableOn (g ∘ euclideanPlaneEquivProdL.symm) (s ×ˢ t)
      ((volume : Measure ℝ).prod volume)) :
    (∫ z in euclideanPlaneEquivProd ⁻¹' (s ×ˢ t), g z) =
      ∫ y in t, ∫ x in s, g (euclideanPlaneEquivProdL.symm (x, y)) := by
  rw [setIntegral_preimage_euclideanPlaneEquivProd_eq_prod,
    ← setIntegral_prod_swap s t (g ∘ euclideanPlaneEquivProdL.symm)]
  exact setIntegral_prod _ hg.swap

/-- The coordinates $`(x_i, (x_j)_{j \ne i})` of a point $`x` of $`\mathbb{R}^{n+1}`, splitting off
the {lean}`i`-th coordinate, as a measurable equivalence onto $`\mathbb{R} \times \mathbb{R}^n`. It
preserves volume ({forward}`TauCeti.measurePreserving_euclideanSpaceEquivProd`). -/
noncomputable def euclideanSpaceEquivProd {n : ℕ} (i : Fin (n + 1)) :
    EuclideanSpace ℝ (Fin (n + 1)) ≃ᵐ ℝ × (Fin n → ℝ) :=
  (MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℝ) i)

/-- The chart {lean}`euclideanSpaceEquivProd i` sends {lean}`x` to its {lean}`i`-th coordinate and
the remaining coordinates. -/
@[simp]
theorem euclideanSpaceEquivProd_apply {n : ℕ} (i : Fin (n + 1))
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    euclideanSpaceEquivProd i x = (x i, i.removeNth (WithLp.ofLp x)) := by
  simp [euclideanSpaceEquivProd, MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv]

@[simp]
theorem euclideanSpaceEquivProd_symm_apply {n : ℕ} (i : Fin (n + 1)) (p : ℝ × (Fin n → ℝ)) :
    (euclideanSpaceEquivProd i).symm p = WithLp.toLp 2 (i.insertNth p.1 p.2) := by
  simp [euclideanSpaceEquivProd, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]

/-- Splitting off the {lean}`i`-th coordinate carries the volume of $`\mathbb{R}^{n+1}` to the
product of the volumes of $`\mathbb{R}` and $`\mathbb{R}^n`. -/
theorem measurePreserving_euclideanSpaceEquivProd {n : ℕ} (i : Fin (n + 1)) :
    MeasurePreserving (euclideanSpaceEquivProd i) volume volume :=
  (volume_preserving_piFinSuccAbove (fun _ ↦ ℝ) i).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (n + 1)))

/-- Read along its first argument, the inverse of the chart {lean}`euclideanSpaceEquivProd i` is the
straight line through the point with {lean}`i`-th coordinate $`0` and remaining coordinates
{lean}`y`, in the direction of the {lean}`i`-th basis vector. -/
theorem euclideanSpaceEquivProd_symm_eq_add_smul_single {n : ℕ} (i : Fin (n + 1))
    (y : Fin n → ℝ) (t : ℝ) :
    (euclideanSpaceEquivProd i).symm (t, y) =
      WithLp.toLp 2 (i.insertNth (0 : ℝ) y) + t • EuclideanSpace.single i (1 : ℝ) := by
  rw [euclideanSpaceEquivProd_symm_apply,
    EuclideanSpace.toLp_insertNth_eq_add_sub_smul_single i 0 t y]
  simp

/-- Moving along the {lean}`i`-th basis vector by {lean}`s` from the point with {lean}`i`-th
coordinate {lean}`t` and remaining coordinates {lean}`y` gives the point with {lean}`i`-th
coordinate $`t + s` and the same {lean}`y`. -/
theorem euclideanSpaceEquivProd_symm_add_smul_single {n : ℕ} (i : Fin (n + 1))
    (y : Fin n → ℝ) (t s : ℝ) :
    (euclideanSpaceEquivProd i).symm (t, y) + s • EuclideanSpace.single i 1 =
      (euclideanSpaceEquivProd i).symm (t + s, y) := by
  rw [euclideanSpaceEquivProd_symm_eq_add_smul_single,
    euclideanSpaceEquivProd_symm_eq_add_smul_single, add_assoc, add_smul]

/-- After swapping the factors, the inverse of the chart {lean}`euclideanSpaceEquivProd i` sends
$`(y, t)` to the point with {lean}`i`-th coordinate $`t` and remaining coordinates $`y`. -/
theorem euclideanSpaceEquivProd_trans_prodComm_symm_apply {n : ℕ} (i : Fin (n + 1))
    (q : (Fin n → ℝ) × ℝ) :
    ((euclideanSpaceEquivProd i).trans MeasurableEquiv.prodComm).symm q =
      (euclideanSpaceEquivProd i).symm (q.2, q.1) := by
  simp [MeasurableEquiv.prodComm]

/-- Fubini's theorem in the coordinates supplied by {lean}`euclideanSpaceEquivProd i`: the integral
of a measurable function over $`\mathbb{R}^{n+1}` is the iterated integral, first along the
{lean}`i`-th coordinate and then over the remaining coordinates. -/
theorem lintegral_eq_lintegral_euclideanSpaceEquivProd_symm {n : ℕ} (i : Fin (n + 1))
    {w : EuclideanSpace ℝ (Fin (n + 1)) → ℝ≥0∞} (hw : Measurable w) :
    ∫⁻ x, w x = ∫⁻ y, ∫⁻ t, w ((euclideanSpaceEquivProd i).symm (t, y)) := by
  have he := (measurePreserving_euclideanSpaceEquivProd i).symm
  rw [← he.lintegral_comp hw]
  exact lintegral_prod_symm (fun z => w ((euclideanSpaceEquivProd i).symm z))
    (hw.comp he.measurable).aemeasurable

/-- An integrable function on $`\mathbb{R}^{n+1}` is integrable in the coordinates supplied by
{lean}`euclideanSpaceEquivProd i`. -/
theorem integrable_comp_euclideanSpaceEquivProd_symm {n : ℕ} (i : Fin (n + 1))
    {E : Type*} [NormedAddCommGroup E] {g : EuclideanSpace ℝ (Fin (n + 1)) → E}
    (hg : Integrable g) :
    Integrable (fun p : ℝ × (Fin n → ℝ) ↦ g ((euclideanSpaceEquivProd i).symm p))
      (volume.prod volume) := by
  rw [← Measure.volume_eq_prod]
  exact ((measurePreserving_euclideanSpaceEquivProd i).symm.integrable_comp_emb
    (euclideanSpaceEquivProd i).symm.measurableEmbedding).2 hg

/-- Fubini's theorem in the coordinates supplied by {lean}`euclideanSpaceEquivProd i`: the integral
of an integrable function over $`\mathbb{R}^{n+1}` is the iterated integral, first along the
{lean}`i`-th coordinate and then over the remaining coordinates. -/
theorem integral_eq_integral_euclideanSpaceEquivProd_symm {n : ℕ} (i : Fin (n + 1))
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : EuclideanSpace ℝ (Fin (n + 1)) → E}
    (hg : Integrable g) :
    ∫ x, g x = ∫ y, ∫ t, g ((euclideanSpaceEquivProd i).symm (t, y)) := by
  rw [← (measurePreserving_euclideanSpaceEquivProd i).symm.integral_comp' g]
  exact integral_prod_symm (fun z => g ((euclideanSpaceEquivProd i).symm z))
    (integrable_comp_euclideanSpaceEquivProd_symm i hg)

end TauCeti
