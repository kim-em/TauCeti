/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.CoreChart.GluedDisc
import TauCeti.MeasureTheory.Function.Jacobian.Plane
import TauCeti.Topology.Algebra.Module.Determinant
import TauCeti.Analysis.SpecialFunctions.SmoothLowerTruncation
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Prod
import scripts.DocRoles

set_option doc.verso true

/-!
# The end annuli of the pair of pants as cylinders

The truncation $`S_R` = {name}`TauCeti.ThricePuncturedSphere.truncation` $`R` of the pair of pants
$`S = \mathbb{C} \setminus \{0, 1\}` is what remains of $`S` after removing the three cylindrical
ends beyond the height $`R`. For $`0 \le a \le b`, the part of $`S_b` beyond the height $`a` on the
end $`q`, the points whose signed longitudinal coordinate $`\pm s` on that end lies in $`(a, b]`, is
an annulus swept out by the end chart {forward_lean}`TauCeti.Floer.endChart q`, which sends
$`(s, t)` to the end lift at $`s + i t`. This file describes these annuli, and with them the whole
truncation $`S_R`, through the cylinders of the end charts.

For a map $`u` of the pair of pants into a manifold $`M`:

* *The area of an end annulus.* If $`u` is $`C^1` on $`S`, then for every continuous two-form
  $`\varphi` the integral of $`\varphi` over $`u` composed with the end chart on
  $`[\pm a, \pm b] \times [0, 1]` is $`\pm` the integral of $`u^* \varphi` over the annulus between
  the heights $`a` and $`b` of the end ({forward}`TauCeti.Floer.rectangleIntegral_comp_endChart`).
  The sign is that of the end: the end chart preserves orientation, and on the output end $`\infty`
  the heights $`\pm s` grow as $`s` decreases.
* *The end annuli as cylinders.* The *end annulus chart*
  {forward_lean}`TauCeti.Floer.endAnnulusChart q a b` runs through the end chart from the circle at
  height $`a` to the circle at height $`b`, reparametrized by the smooth transition in its first
  variable. If $`u` is $`C^2` on $`S`, then $`u` composed with it is a cylinder
  ({name}`TauCeti.IsLoopCylinder`) from the loop of $`u` along the circle $`\pm s = a` of the end to
  its loop along the circle $`\pm s = b`
  ({forward}`TauCeti.Floer.isLoopCylinder_comp_endAnnulusChart`), with the area of the end annulus
  ({forward}`TauCeti.Floer.rectangleIntegral_comp_endAnnulusChart`). These loops are the loops
  $`t \mapsto u(\varphi_q(\pm R + i t))` whose limits as $`R \to \infty` are the asymptotic orbits
  of a Floer pair of pants.
* *The truncation as core and annuli.* For $`0 \le a \le b` the truncation $`S_b` is the disjoint
  union of $`S_a` and of the three annuli between the heights $`a` and $`b`
  ({forward}`TauCeti.Floer.setIntegral_preimage_truncation_eq_add_sum`), and $`S` itself is the
  disjoint union of $`S_a` and of its three parts beyond the height $`a` on the ends
  ({forward}`TauCeti.Floer.setIntegral_thricePuncturedSphereReal_eq_add_sum`); both are cases of
  {forward}`TauCeti.Floer.setIntegral_eq_setIntegral_preimage_truncation_add_sum`. With the core
  chart of {module}`TauCeti.Geometry.Symplectic.Floer.PairOfPants.CoreChart`, which describes
  $`S_0`, the integral of $`u^* \varphi` over $`S_R` is minus the integral over $`u` composed with
  the core chart plus the signed integrals over $`u` composed with the three end charts on
  $`[0, \pm R] \times [0, 1]`
  ({forward}`TauCeti.Floer.setIntegral_preimage_truncation_eq_neg_rectangleIntegral_add_sum`).
* *The whole ends.* If $`u` is differentiable on $`S`, then for every two-form $`\varphi` the
  pullback $`u^* \varphi` is integrable over the part of $`S` beyond the height $`0` on an input end
  $`q` exactly when the pullback of $`\varphi` by $`u \circ \varphi_q` is integrable over the
  half-cylinder $`[0, \infty) \times [0, 1]`, and then the two integrals agree
  ({forward}`TauCeti.Floer.integrableOn_comp_endChart_iff`,
  {forward}`TauCeti.Floer.setIntegral_comp_endChart`). On the output end, read with its height
  $`s \ge 0` growing towards the puncture as $`(s, t) \mapsto u (\varphi_{\infty} (-s, t))`, the
  reading reverses the orientation and the integral changes sign
  ({forward}`TauCeti.Floer.integrableOn_comp_endChart_inf_iff`,
  {forward}`TauCeti.Floer.setIntegral_comp_endChart_inf`). These are the end readings of the area of
  the caps glued along $`u` in
  {module -checked}`TauCeti.Geometry.Symplectic.Floer.Cap.Asymptotic.PairOfPants`.
* *Caps at height $`R`.* Following a map $`D` ending at the loop of $`u` at height $`0` of the end
  $`q` by $`u` along the end annulus between the heights $`0` and $`R` adds $`\pm` the integral of
  $`u^* \varphi` over that annulus to the integral of $`\varphi`
  ({forward}`TauCeti.Floer.rectangleIntegral_rectangleTrans_comp_endAnnulusChart`). Following maps
  $`D_0`, $`D_1` ending at the input loops of $`u` at height $`0` and sharing their seam, and the
  disc {forward_lean}`TauCeti.Floer.pairOfPantsGluedDisc D₀ D₁ u` glued from them, in this way gives
  maps ending at the loops of $`u` at height $`R` of the three ends. The integral of a two-form over
  the third is the sum of the integrals over the first two minus the integral of $`u^* \varphi` over
  $`S_R`
  ({forward}`TauCeti.Floer.rectangleIntegral_rectangleTrans_pairOfPantsGluedDisc_comp_endAnnulusChart`).

This is the form in which the topological term $`\int u^* \omega` of the energy identity of a Floer
pair of pants is carried from the core $`S_0` out to the circles at height $`R`, where the loops of
a Floer solution converge to its asymptotic orbits: the caps of the input loops are transported
along the input annuli, and the cap of the output loop along the output annulus, by the gluing of
cylinders
({name (scope := "TauCeti.Geometry.Symplectic.Hamiltonian.ContractibleAction.Capped")}`TauCeti.cappedLoopAction_rectangleTrans_sub_cappedLoopAction`).
The output loop of the core chart is joined to the circle at height $`0` of the output end by the
zero-area cylinder
{name (scope := "TauCeti.Geometry.Symplectic.Floer.PairOfPants.CoreChart.OutputLoop")}`TauCeti.Floer.pairOfPantsOutputRotation`.

The area formula is the change of variables formula for the end chart, a holomorphic map whose
Jacobian $`|\varphi_q'|^2` is positive ({name}`TauCeti.Floer.det_fderiv_endChart_pos`), together
with the Jacobian rule for the pullback of a two-form
({name}`TauCeti.mpullback_comp_apply_eq_det_smul`). The end chart stays in $`S` a little below the
circle at height $`0`
({name}`TauCeti.ThricePuncturedSphere.Puncture.cylindricalEndLift_ne_zero_and_ne_one_of_neg_log_two_lt`),
so the composites with $`u` are first replaced by globally $`C^1` maps that agree with them on the
closed annuli, through the clamped end charts {forward}`TauCeti.Floer.endClampChart`.

## References

* M. Schwarz, _Cohomology operations from S¹-cobordisms in Floer homology_, PhD thesis,
  ETH Zürich (1995), on the pair-of-pants product and the energy of its solutions.
* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in _Contact and symplectic geometry_, Publ. Newton Inst. 8 (1996), 171–200, on
  capped orbits and the action of glued caps.
-/

public section

noncomputable section

open Set Real Function MeasureTheory Manifold Filter TauCeti.ThricePuncturedSphere
open scoped Topology

namespace TauCeti.Floer

/-! ### The end charts near the circles at height $`0` -/

/-- The end chart of {lean}`q` sends the half-plane $`2\pi (\pm s) > -\log 2`, which contains the
circle at height $`0` of the end, into $`S`. This extends
{name}`TauCeti.Floer.endChart_mem_thricePuncturedSphereReal`, for the part $`\pm s \ge 0` of the
end, a little beyond that circle. -/
theorem endChart_mem_thricePuncturedSphereReal_of_neg_log_two_lt {q : Puncture}
    {z : ℝ × ℝ} (hz : -Real.log 2 < 2 * π * (q.endSign * z.1)) :
    endChart q z ∈ thricePuncturedSphereReal := by
  rw [mem_thricePuncturedSphereReal_iff, equivRealProdCLM_symm_endChart]
  exact q.cylindricalEndLift_ne_zero_and_ne_one_of_neg_log_two_lt (by simpa using hz)

/-- A smooth height that is the identity on $`[0, \infty)` and stays above $`-1/10`. -/
private def heightClamp (x : ℝ) : ℝ :=
  x * smoothTransition (1 + 10 * x)

private theorem heightClamp_of_nonneg {x : ℝ} (hx : 0 ≤ x) : heightClamp x = x := by
  rw [heightClamp, smoothTransition.one_of_one_le (by linarith), mul_one]

private theorem neg_tenth_le_heightClamp (x : ℝ) : -(1 / 10) ≤ heightClamp x := by
  rcases le_or_gt x (-(1 / 10)) with h | h
  · rw [heightClamp, smoothTransition.zero_of_nonpos (by linarith), mul_zero]
    norm_num
  · have h₀ := smoothTransition.nonneg (1 + 10 * x)
    have h₁ := smoothTransition.le_one (1 + 10 * x)
    rw [heightClamp]
    rcases le_or_gt 0 x with hx | hx
    · nlinarith [mul_nonneg hx h₀]
    · nlinarith [mul_le_mul_of_nonpos_left h₁ hx.le]

private theorem contDiff_heightClamp {n : ℕ∞} : ContDiff ℝ n heightClamp :=
  contDiff_id.mul (smoothTransition.contDiff.comp (contDiff_const.add (contDiff_const.mul
    contDiff_id)))

/-- The *clamped end chart* of {lean}`q`: the end chart with its signed height $`\pm s` replaced by
a smooth function of it which is the identity on $`[0, \infty)` and stays above $`-1/10`. It agrees
with the end chart where $`\pm s \ge 0` ({forward}`TauCeti.Floer.endClampChart_of_nonneg`), lies in
$`S` everywhere ({forward}`TauCeti.Floer.endClampChart_mem_thricePuncturedSphereReal`) and is smooth
({forward}`TauCeti.Floer.contDiff_endClampChart`), so a map $`C^n` on $`S` composed with it is
$`C^n` on the whole plane ({forward}`TauCeti.Floer.contMDiff_comp_endClampChart`). -/
def endClampChart (q : Puncture) (z : ℝ × ℝ) : ℝ × ℝ :=
  endChart q (q.endSign * heightClamp (q.endSign * z.1), z.2)

/-- The clamped end chart agrees with the end chart where $`\pm s \ge 0`. -/
theorem endClampChart_of_nonneg {q : Puncture} {z : ℝ × ℝ} (hz : 0 ≤ q.endSign * z.1) :
    endClampChart q z = endChart q z := by
  rw [endClampChart, heightClamp_of_nonneg hz, Puncture.endSign_mul_endSign_mul]

/-- Along an input end the clamped end chart is the end chart at the heights $`s \ge 0`. -/
theorem endClampChart_of_ne_inf_of_nonneg {q : Puncture} (hq : q ≠ .inf) {z : ℝ × ℝ}
    (hz : 0 ≤ z.1) : endClampChart q z = endChart q z :=
  endClampChart_of_nonneg (by rwa [Puncture.endSign_eq_one hq, one_mul])

/-- The clamped end chart agrees with the end chart near every point with $`\pm s > 0`. -/
theorem endClampChart_eventuallyEq {q : Puncture} {z : ℝ × ℝ}
    (hz : 0 < q.endSign * z.1) : endClampChart q =ᶠ[𝓝 z] endChart q := by
  have hc : Continuous fun w : ℝ × ℝ ↦ q.endSign * w.1 := continuous_const.mul continuous_fst
  exact Filter.eventually_of_mem (hc.isOpen_preimage _ isOpen_Ioi |>.mem_nhds hz) fun w hw ↦
    endClampChart_of_nonneg (le_of_lt hw)

/-- Along an input end the clamped end chart agrees with the end chart near every point with
$`s > 0`. -/
theorem endClampChart_eventuallyEq_of_ne_inf {q : Puncture} (hq : q ≠ .inf) {z : ℝ × ℝ}
    (hz : 0 < z.1) : endClampChart q =ᶠ[𝓝 z] endChart q :=
  endClampChart_eventuallyEq (by rwa [Puncture.endSign_eq_one hq, one_mul])

/-- The clamped end chart takes values in the pair of pants. -/
theorem endClampChart_mem_thricePuncturedSphereReal (q : Puncture) (z : ℝ × ℝ) :
    endClampChart q z ∈ thricePuncturedSphereReal := by
  refine endChart_mem_thricePuncturedSphereReal_of_neg_log_two_lt ?_
  rw [Puncture.endSign_mul_endSign_mul]
  have h := neg_tenth_le_heightClamp (q.endSign * z.1)
  have hπ := Real.pi_lt_d2
  have hl := Real.log_two_gt_d9
  nlinarith [Real.pi_pos]

/-- The clamped end chart has period one in the angular coordinate. -/
theorem endClampChart_add_one (q : Puncture) (s t : ℝ) :
    endClampChart q (s, t + 1) = endClampChart q (s, t) := by
  simp only [endClampChart, endChart_add_one]

/-- The clamped end chart is smooth. -/
theorem contDiff_endClampChart (q : Puncture) {n : ℕ∞} :
    ContDiff ℝ n (endClampChart q) :=
  (contDiff_endChart q n).comp
    ((contDiff_const.mul (contDiff_heightClamp.comp (contDiff_const.mul contDiff_fst))).prodMk
      contDiff_snd)

variable {E HM M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace HM]
  {I : ModelWithCorners ℝ E HM} [TopologicalSpace M] [ChartedSpace HM M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A map $`C^n` on the pair of pants composed with the clamped end chart is $`C^n` on the whole
plane. -/
theorem contMDiff_comp_endClampChart {n : ℕ∞} {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I n u thricePuncturedSphereReal) (q : Puncture) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) I n (u ∘ endClampChart q) :=
  hu.comp_contMDiff (contDiff_endClampChart q).contMDiff
    (endClampChart_mem_thricePuncturedSphereReal q)

/-- Between two circles $`\pm s = a` and $`\pm s = b` of nonnegative heights the clamp does nothing,
so the integrals over {lean}`u` composed with the clamped end chart and with the end chart agree. -/
private theorem rectangleIntegral_comp_endClampChart {φ : RoughForm I M F 2} {u : ℝ × ℝ → M}
    (q : Puncture) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    rectangleIntegral φ (u ∘ endClampChart q) (q.endSign * a, 0) (q.endSign * b, 1) =
      rectangleIntegral φ (u ∘ endChart q) (q.endSign * a, 0) (q.endSign * b, 1) := by
  refine rectangleIntegral_congr fun z hz ↦ ?_
  simp only [Function.comp_apply]
  rw [endClampChart_of_nonneg]
  have h₁ := hz.1
  rcases q.endSign_eq_one_or_eq_neg_one with h | h <;>
    simp only [h, one_mul, neg_one_mul, mem_uIcc] at h₁ ⊢ <;>
    rcases h₁ with h₁ | h₁ <;> linarith [h₁.1, h₁.2]

/-! ### The area of an end annulus -/

/-- On the open part $`\pm s > 0` of an end, the integrand along {lean}`u` composed with the clamped
end chart is the Jacobian of the end chart times the area density of {lean}`u` at the image point.
-/
private theorem mpullback_comp_endClampChart_apply (φ : RoughForm I M F 2) {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u thricePuncturedSphereReal) {q : Puncture} {z : ℝ × ℝ}
    (hz : 0 < q.endSign * z.1) :
    mpullback 𝓘(ℝ, ℝ × ℝ) I (u ∘ endClampChart q) φ z ![(1, 0), (0, 1)] =
      |(fderiv ℝ (endChart q) z).det| • φ (u (endChart q z))
        ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u (endChart q z) (1, 0),
          mfderiv 𝓘(ℝ, ℝ × ℝ) I u (endChart q z) (0, 1)] := by
  have hmem := endChart_mem_thricePuncturedSphereReal hz.le
  have hud : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u (endChart q z) :=
    (hu.contMDiffAt (isOpen_thricePuncturedSphereReal.mem_nhds hmem)).mdifferentiableAt
      one_ne_zero
  rw [((endClampChart_eventuallyEq hz).fun_comp u).mpullback_eq φ,
    mpullback_comp_apply_eq_det_smul φ
      ((contDiff_endChart q 1).differentiable one_ne_zero z).hasFDerivAt hud,
    abs_of_pos (det_fderiv_endChart_pos q z)]
  exact congrArg₂ (· • ·) rfl (mpullback_apply_pair u φ _ _ _)

/-- The area of the annulus over a set {lean}`P` of heights a.e. equal to {lean}`[lo, hi]`, in the
coordinates of the end. -/
private theorem setIntegral_image_endChart_eq_rectangleIntegral [IsManifold I 1 M]
    {φ : RoughForm I M F 2} (hφ : IsSmoothForm I 0 φ) {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u thricePuncturedSphereReal) (q : Puncture)
    {P : Set ℝ} (hP : MeasurableSet P) (hPpos : ∀ s ∈ P, 0 < q.endSign * s) {lo hi : ℝ}
    (hlo : lo ≤ hi) (hPae : P =ᵐ[volume] Icc lo hi) :
    ∫ z in endChart q '' (P ×ˢ Ico 0 1), φ (u z)
        ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)] =
      rectangleIntegral φ (u ∘ endClampChart q) (lo, 0) (hi, 1) := by
  have hs : MeasurableSet (P ×ˢ Ico (0 : ℝ) 1) := hP.prod measurableSet_Ico
  have hinj : InjOn (endChart q) (P ×ˢ Ico (0 : ℝ) 1) :=
    (injOn_endChart_univ_prod_Ico q 0).mono (prod_mono (subset_univ _) (by norm_num))
  rw [integral_image_eq_integral_of_eq_abs_det_smul (f := fun z ↦
      mpullback 𝓘(ℝ, ℝ × ℝ) I (u ∘ endClampChart q) φ z ![(1, 0), (0, 1)]) hs hinj
      (fun z _ ↦ (contDiff_endChart q 1).differentiable one_ne_zero z)
      (fun z hz ↦ mpullback_comp_endClampChart_apply φ hu (hPpos _ hz.1)),
    ← hφ.setIntegral_eq_rectangleIntegral (contMDiff_comp_endClampChart hu q)
      (Prod.mk_le_mk.2 ⟨hlo, zero_le_one⟩)]
  have hae : (P ×ˢ Ico (0 : ℝ) 1 : Set (ℝ × ℝ)) =ᵐ[volume] Icc ((lo, 0) : ℝ × ℝ) (hi, 1) := by
    rw [← Icc_prod_Icc, Measure.volume_eq_prod]
    exact Measure.set_prod_ae_eq hPae Ico_ae_eq_Icc
  rw [setIntegral_congr_set hae]
  exact setIntegral_congr_fun measurableSet_Icc fun z _ ↦ mpullback_apply_pair _ φ z _ _

/-- *The area of an end annulus.* For a continuous two-form {lean}`φ` on a manifold {lean}`M`, a map
{lean}`u` of the pair of pants $`S` into {lean}`M` which is $`C^1` on $`S`, and heights
$`0 \le a \le b`, the integral of {lean}`φ` over {lean}`u` composed with the end chart of {lean}`q`
on $`[\pm a, \pm b] \times [0, 1]` is $`\pm` the integral of $`u^* \varphi` over the annulus of the
points of the truncation $`S_b` beyond the height {lean}`a` on the end {lean}`q`. The sign $`\pm` is
that of the end. -/
theorem rectangleIntegral_comp_endChart [IsManifold I 1 M] {φ : RoughForm I M F 2}
    (hφ : IsSmoothForm I 0 φ) {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u thricePuncturedSphereReal) (q : Puncture) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) :
    rectangleIntegral φ (u ∘ endChart q) (q.endSign * a, 0) (q.endSign * b, 1) =
      q.endSign • ∫ z in Complex.equivRealProdCLM.symm ⁻¹' truncation b ∩
          {z | a < (positiveEndCoord q z).1},
        φ (u z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)] := by
  simp_rw [fst_positiveEndCoord]
  rw [preimage_truncation_inter_eq_image_endChart q ha b]
  have hmeas (c : ℝ) : MeasurableSet {s : ℝ | c < q.endSign * s} :=
    measurableSet_lt measurable_const (measurable_const.mul measurable_id)
  have hmeas' : MeasurableSet {s : ℝ | q.endSign * s ≤ b} :=
    measurableSet_le (measurable_const.mul measurable_id) measurable_const
  have hP : MeasurableSet {s : ℝ | a < q.endSign * s ∧ q.endSign * s ≤ b} :=
    (hmeas a).inter hmeas'
  have hPpos (s : ℝ) (hs : s ∈ {s : ℝ | a < q.endSign * s ∧ q.endSign * s ≤ b}) :
      0 < q.endSign * s := ha.trans_lt hs.1
  rw [← rectangleIntegral_comp_endClampChart q ha (ha.trans hab)]
  rcases q.endSign_eq_one_or_eq_neg_one with h | h
  · have hPae : {s : ℝ | a < q.endSign * s ∧ q.endSign * s ≤ b} =ᵐ[volume] Icc a b := by
      simp only [h, one_mul]
      exact Ioc_ae_eq_Icc
    rw [setIntegral_image_endChart_eq_rectangleIntegral hφ hu q hP hPpos hab hPae, h, one_mul,
      one_mul, one_smul]
  · have hPae :
        {s : ℝ | a < q.endSign * s ∧ q.endSign * s ≤ b} =ᵐ[volume] Icc (-b) (-a) := by
      have hset : {s : ℝ | a < q.endSign * s ∧ q.endSign * s ≤ b} = Ico (-b) (-a) := by
        ext s
        simp only [h, neg_one_mul, mem_ofPred_eq, mem_Ico]
        constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
      rw [hset]
      exact Ico_ae_eq_Icc
    rw [setIntegral_image_endChart_eq_rectangleIntegral hφ hu q hP hPpos (neg_le_neg hab) hPae, h,
      neg_one_mul, neg_one_mul, rectangleIntegral_symm_fst, neg_one_smul]

/-! ### The end annuli as cylinders -/

/-- The *end annulus chart* of the end {lean}`q` between the heights {lean}`a` and {lean}`b`: the
end chart of {lean}`q` at the signed height $`\pm(a + (b - a) \beta (s))` and the angle $`t`, where
{forward_lean}`β = Real.smoothTransition` rests at $`0` for $`s \le 0` and at $`1` for $`s \ge 1`.
It runs from the circle $`\pm s = a` of the end to the circle $`\pm s = b`, and is $`1`-periodic in
$`t`. -/
def endAnnulusChart (q : Puncture) (a b : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  endChart q (q.endSign * (a + (b - a) * smoothTransition z.1), z.2)

theorem endAnnulusChart_apply (q : Puncture) (a b : ℝ) (z : ℝ × ℝ) :
    endAnnulusChart q a b z =
      endChart q (q.endSign * (a + (b - a) * smoothTransition z.1), z.2) := (rfl)

/-- The end annulus chart starts at the circle $`\pm s = a` of the end. -/
@[simp]
theorem endAnnulusChart_mk_zero (q : Puncture) (a b t : ℝ) :
    endAnnulusChart q a b (0, t) = endChart q (q.endSign * a, t) := by
  simp [endAnnulusChart_apply]

/-- The end annulus chart ends at the circle $`\pm s = b` of the end. -/
@[simp]
theorem endAnnulusChart_mk_one (q : Puncture) (a b t : ℝ) :
    endAnnulusChart q a b (1, t) = endChart q (q.endSign * b, t) := by
  simp [endAnnulusChart_apply]

/-- The end annulus chart is $`1`-periodic in its second variable. -/
@[simp]
theorem endAnnulusChart_apply_add_one (q : Puncture) (a b s t : ℝ) :
    endAnnulusChart q a b (s, t + 1) = endAnnulusChart q a b (s, t) := by
  simp only [endAnnulusChart_apply, endChart_add_one]

/-- The signed height $`\pm(a + (b - a) \beta (s))` of the end annulus chart at the parameter
{lean}`s`. -/
private def endAnnulusHeight (q : Puncture) (a b s : ℝ) : ℝ :=
  q.endSign * (a + (b - a) * smoothTransition s)

private theorem contDiff_endAnnulusHeight (q : Puncture) (a b : ℝ) {n : ℕ∞} :
    ContDiff ℝ n (endAnnulusHeight q a b) := by
  unfold endAnnulusHeight
  exact contDiff_const.mul (contDiff_const.add (contDiff_const.mul smoothTransition.contDiff))

/-- The end annulus chart is the end chart reparametrized in its first variable. -/
private theorem endAnnulusChart_eq_endChart_comp (q : Puncture) (a b : ℝ) :
    endAnnulusChart q a b = endChart q ∘ Prod.map (endAnnulusHeight q a b) id := by
  funext z
  rw [endAnnulusChart_apply, Function.comp_apply, Prod.map_apply', id_eq, endAnnulusHeight]

/-- The end annulus chart is smooth. -/
theorem contDiff_endAnnulusChart (q : Puncture) (a b : ℝ) {n : ℕ∞} :
    ContDiff ℝ n (endAnnulusChart q a b) := by
  rw [endAnnulusChart_eq_endChart_comp]
  exact (contDiff_endChart q n).comp ((contDiff_endAnnulusHeight q a b).prodMap contDiff_id)

/-- The signed height of the end annulus chart lies between {lean}`a` and {lean}`b`. -/
private theorem endSign_mul_endAnnulusHeight_mem (q : Puncture) {a b : ℝ} (s : ℝ) :
    q.endSign * endAnnulusHeight q a b s ∈ uIcc a b := by
  rw [endAnnulusHeight, Puncture.endSign_mul_endSign_mul]
  exact add_sub_mul_smoothTransition_mem_uIcc a b s

/-- The end annulus chart of {lean}`q` between the heights {lean}`a` and {lean}`b` lies at heights
between {lean}`a` and {lean}`b` on the end {lean}`q`. -/
theorem fst_positiveEndCoord_endAnnulusChart_mem_uIcc (q : Puncture) (a b : ℝ) (y : ℝ × ℝ) :
    (positiveEndCoord q (endAnnulusChart q a b y)).1 ∈ uIcc a b := by
  rw [endAnnulusChart_eq_endChart_comp, Function.comp_apply, Prod.map_apply',
    fst_positiveEndCoord_endChart]
  exact endSign_mul_endAnnulusHeight_mem q y.1

/-- The end annulus chart of {lean}`q` between heights $`a, b \ge 0` takes values in $`S`. -/
theorem endAnnulusChart_mem_thricePuncturedSphereReal (q : Puncture) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (y : ℝ × ℝ) : endAnnulusChart q a b y ∈ thricePuncturedSphereReal := by
  rw [endAnnulusChart_eq_endChart_comp, Function.comp_apply, Prod.map_apply']
  exact endChart_mem_thricePuncturedSphereReal
    ((le_min ha hb).trans (endSign_mul_endAnnulusHeight_mem q y.1).1)

/-- The end annulus chart is the clamped end chart reparametrized in its first variable. -/
private theorem endAnnulusChart_eq_endClampChart_comp {q : Puncture} {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) :
    endAnnulusChart q a b = endClampChart q ∘ Prod.map (endAnnulusHeight q a b) id := by
  funext z
  have h := endSign_mul_endAnnulusHeight_mem q (a := a) (b := b) z.1
  rw [endAnnulusChart_eq_endChart_comp, Function.comp_apply, Function.comp_apply,
    endClampChart_of_nonneg]
  rw [Prod.map_apply']
  exact le_trans (le_min ha hb) h.1

/-- For a map {lean}`u` of the pair of pants $`S` into a manifold {lean}`M` which is $`C^n` on $`S`,
and heights $`a, b \ge 0`, the composite of {lean}`u` with the end annulus chart of {lean}`q` is
$`C^n` on the whole plane. -/
theorem contMDiff_comp_endAnnulusChart {n : ℕ∞} {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I n u thricePuncturedSphereReal) (q : Puncture) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) : ContMDiff 𝓘(ℝ, ℝ × ℝ) I n (u ∘ endAnnulusChart q a b) := by
  rw [endAnnulusChart_eq_endClampChart_comp ha hb, ← Function.comp_assoc]
  exact (contMDiff_comp_endClampChart hu q).comp
    ((contDiff_endAnnulusHeight q a b).prodMap contDiff_id).contMDiff

/-- *An end annulus as a cylinder.* For a map {lean}`u` of the pair of pants $`S` into a manifold
{lean}`M` which is $`C^2` on $`S`, and heights $`a, b \ge 0`, the composite of {lean}`u` with the
end annulus chart of {lean}`q` is a cylinder from the loop of {lean}`u` along the circle
$`\pm s = a` of the end {lean}`q` to its loop along the circle $`\pm s = b`. -/
theorem isLoopCylinder_comp_endAnnulusChart {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 2 u thricePuncturedSphereReal) (q : Puncture) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IsLoopCylinder I (u ∘ endAnnulusChart q a b) (fun t ↦ u (endChart q (q.endSign * a, t)))
      fun t ↦ u (endChart q (q.endSign * b, t)) where
  contMDiff := contMDiff_comp_endAnnulusChart hu q ha hb
  apply_add_one z := by
    simp only [Function.comp_apply, endAnnulusChart_apply_add_one]
  apply_zero t := by
    simp only [Function.comp_apply, endAnnulusChart_mk_zero]
  apply_one t := by
    simp only [Function.comp_apply, endAnnulusChart_mk_one]

/-- *The area of an end annulus cylinder.* For a continuous two-form {lean}`φ`, a map {lean}`u` of
the pair of pants which is $`C^1` on $`S`, and heights $`a, b \ge 0`, the integral of {lean}`φ` over
{lean}`u` composed with the end annulus chart of {lean}`q` is the integral over {lean}`u` composed
with the end chart of {lean}`q` on $`[\pm a, \pm b] \times [0, 1]`; for $`a \le b` this is $`\pm`
the integral of $`u^* \varphi` over the annulus between the heights {lean}`a` and {lean}`b`
({name}`TauCeti.Floer.rectangleIntegral_comp_endChart`). -/
theorem rectangleIntegral_comp_endAnnulusChart [IsManifold I 1 M] {φ : RoughForm I M F 2}
    (hφ : IsSmoothForm I 0 φ) {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u thricePuncturedSphereReal) (q : Puncture) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    rectangleIntegral φ (u ∘ endAnnulusChart q a b) (0, 0) (1, 1) =
      rectangleIntegral φ (u ∘ endChart q) (q.endSign * a, 0) (q.endSign * b, 1) := by
  rw [endAnnulusChart_eq_endClampChart_comp ha hb, ← Function.comp_assoc,
    rectangleIntegral_comp_prodMap_of_contDiff hφ (contMDiff_comp_endClampChart hu q)
      (contDiff_endAnnulusHeight q a b)]
  simp only [endAnnulusHeight, smoothTransition.zero, smoothTransition.one, mul_zero, add_zero,
    mul_one, add_sub_cancel]
  exact rectangleIntegral_comp_endClampChart q ha hb

/-! ### The truncation as its core and its end annuli -/

/-- *A region of $`S` as a truncation and the parts of the region beyond it.* Let {lean}`T` be a
measurable subset of the pair of pants $`S` which contains the truncation $`S_a`, $`a \ge 0`, such
as a larger truncation or $`S` itself. Then {lean}`T` is the disjoint union of $`S_a` and of the
three parts of {lean}`T` beyond the height {lean}`a` on the ends $`q`, so the integral over
{lean}`T` of every function integrable on {lean}`T` splits accordingly. -/
theorem setIntegral_eq_setIntegral_preimage_truncation_add_sum {f : ℝ × ℝ → F} {a : ℝ}
    (ha : 0 ≤ a) {T : Set (ℝ × ℝ)} (hT : MeasurableSet T) (hTS : T ⊆ thricePuncturedSphereReal)
    (haT : Complex.equivRealProdCLM.symm ⁻¹' truncation a ⊆ T) (hf : IntegrableOn f T) :
    ∫ z in T, f z =
      (∫ z in Complex.equivRealProdCLM.symm ⁻¹' truncation a, f z) +
        ∑ q : Puncture, ∫ z in T ∩ {z | a < (positiveEndCoord q z).1}, f z := by
  set Sa := Complex.equivRealProdCLM.symm ⁻¹' truncation a
  set A : Puncture → Set (ℝ × ℝ) := fun q ↦ T ∩ {z | a < (positiveEndCoord q z).1}
  have hA (q : Puncture) : MeasurableSet (A q) :=
    hT.inter (measurableSet_lt measurable_const (measurable_positiveEndCoord q).fst)
  have hunion : T = Sa ∪ ⋃ q, A q := by
    refine Subset.antisymm (fun z hz ↦ ?_) (union_subset haT (iUnion_subset fun q ↦
      inter_subset_left))
    by_cases h : ∀ q : Puncture, (positiveEndCoord q z).1 ≤ a
    · exact .inl (mem_preimage_truncation_iff.2 ⟨hTS hz, h⟩)
    · simp only [not_forall, not_le] at h
      obtain ⟨q, hq⟩ := h
      exact .inr (mem_iUnion.2 ⟨q, hz, hq⟩)
  have hdisj : Disjoint Sa (⋃ q, A q) := by
    refine disjoint_iUnion_right.2 fun q ↦ disjoint_left.2 fun z hz hzA ↦ ?_
    exact (not_lt.2 ((mem_preimage_truncation_iff.1 hz).2 q)) hzA.2
  have hpair : Pairwise (Disjoint on A) := by
    intro q r hqr
    refine disjoint_left.2 fun z hzq hzr ↦ ?_
    exact (not_lt.2 (fst_positiveEndCoord_nonpos_of_ne hqr (ha.trans_lt hzq.2))) (ha.trans_lt
      hzr.2)
  have hfA (q : Puncture) : IntegrableOn f (A q) := hf.mono_set inter_subset_left
  conv_lhs => rw [hunion]
  rw [setIntegral_union hdisj (MeasurableSet.iUnion hA) (hf.mono_set haT)
    (hf.mono_set (iUnion_subset fun q ↦ inter_subset_left)), integral_iUnion_fintype hA hpair hfA]

/-- *The truncation as a smaller truncation and annuli.* For heights $`0 \le a \le b`, the
truncation $`S_b` of the pair of pants is the disjoint union of $`S_a` and of the three annuli of
the points of $`S_b` beyond the height {lean}`a` on the end $`q`, so the integral of every function
integrable on $`S_b` splits accordingly. -/
theorem setIntegral_preimage_truncation_eq_add_sum {f : ℝ × ℝ → F} {a b : ℝ} (ha : 0 ≤ a)
    (hab : a ≤ b) (hf : IntegrableOn f (Complex.equivRealProdCLM.symm ⁻¹' truncation b)) :
    ∫ z in Complex.equivRealProdCLM.symm ⁻¹' truncation b, f z =
      (∫ z in Complex.equivRealProdCLM.symm ⁻¹' truncation a, f z) +
        ∑ q : Puncture, ∫ z in Complex.equivRealProdCLM.symm ⁻¹' truncation b ∩
          {z | a < (positiveEndCoord q z).1}, f z :=
  setIntegral_eq_setIntegral_preimage_truncation_add_sum ha
    (isCompact_preimage_truncation b).isClosed.measurableSet
    (preimage_truncation_subset_thricePuncturedSphereReal b) (fun _ hz ↦ truncation_mono hab hz) hf

/-- *The pair of pants as its core and its ends.* For $`a \ge 0`, the pair of pants $`S` is the
disjoint union of the truncation $`S_a` and of its three parts beyond the height {lean}`a` on the
ends $`q`, so the integral over $`S` of every function integrable on $`S` splits accordingly. -/
theorem setIntegral_thricePuncturedSphereReal_eq_add_sum {f : ℝ × ℝ → F} {a : ℝ} (ha : 0 ≤ a)
    (hf : IntegrableOn f thricePuncturedSphereReal) :
    ∫ z in thricePuncturedSphereReal, f z =
      (∫ z in Complex.equivRealProdCLM.symm ⁻¹' truncation a, f z) +
        ∑ q : Puncture,
          ∫ z in thricePuncturedSphereReal ∩ {z | a < (positiveEndCoord q z).1}, f z :=
  setIntegral_eq_setIntegral_preimage_truncation_add_sum ha
    isOpen_thricePuncturedSphereReal.measurableSet subset_rfl
    (preimage_truncation_subset_thricePuncturedSphereReal a) hf

/-- For a continuous two-form {lean}`φ` and a map {lean}`u` of the pair of pants which is $`C^1` on
$`S`, the pullback $`u^* \varphi` is integrable over each truncation $`S_R`, a compact subset of
$`S`. -/
private theorem integrableOn_preimage_truncation_apply_mfderiv [IsManifold I 1 M]
    {φ : RoughForm I M F 2} (hφ : IsSmoothForm I 0 φ) {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u thricePuncturedSphereReal) (R : ℝ) :
    IntegrableOn (fun z ↦ φ (u z)
      ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)])
      (Complex.equivRealProdCLM.symm ⁻¹' truncation R) :=
  ((hφ.continuousOn_apply_mfderiv isOpen_thricePuncturedSphereReal hu (1, 0) (0, 1)).mono
    (preimage_truncation_subset_thricePuncturedSphereReal R)).integrableOn_compact
    (isCompact_preimage_truncation R)

/-- *The area of a truncation through its core and its end annuli.* For a continuous two-form
{lean}`φ` on a manifold {lean}`M`, a map {lean}`u` of the pair of pants $`S` into {lean}`M` which is
$`C^1` on $`S`, and $`R \ge 0`, the integral of $`u^* \varphi` over the truncation $`S_R` is minus
the integral of {lean}`φ` over {lean}`u` composed with the core chart, plus, for each end $`q`,
$`\pm` the integral of {lean}`φ` over {lean}`u` composed with the end chart of $`q` on
$`[0, \pm R] \times [0, 1]`, with the sign of the end. -/
theorem setIntegral_preimage_truncation_eq_neg_rectangleIntegral_add_sum [IsManifold I 1 M]
    {φ : RoughForm I M F 2} (hφ : IsSmoothForm I 0 φ) {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u thricePuncturedSphereReal) {R : ℝ} (hR : 0 ≤ R) :
    ∫ z in Complex.equivRealProdCLM.symm ⁻¹' truncation R,
        φ (u z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)] =
      -rectangleIntegral φ (u ∘ pairOfPantsCoreChart) (0, 0) (1, 1) +
        ∑ q : Puncture,
          q.endSign • rectangleIntegral φ (u ∘ endChart q) (0, 0) (q.endSign * R, 1) := by
  rw [setIntegral_preimage_truncation_eq_add_sum le_rfl hR
      (integrableOn_preimage_truncation_apply_mfderiv hφ hu R),
    rectangleIntegral_comp_pairOfPantsCoreChart hφ hu, neg_neg]
  refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun q _ ↦ ?_)
  have h := rectangleIntegral_comp_endChart hφ hu q le_rfl hR
  rw [mul_zero] at h
  rw [h, smul_smul, Puncture.endSign_mul_self, one_smul]

/-! ### Discs of the end loops at height $`R` -/

/-- *A disc carried along an end annulus.* For a map {lean}`u` of the pair of pants which is $`C^1`
on $`S`, a $`C^1` map {lean}`D` of the plane ending at $`s = 1` at the loop of {lean}`u` along the
circle at height $`0` of the end {lean}`q`, and $`R \ge 0`, following {lean}`D` by {lean}`u` along
the end annulus between the heights $`0` and {lean}`R` adds $`\pm` the integral of $`u^* \varphi`
over that annulus to the integral of {lean}`φ`, with the sign of the end. -/
theorem rectangleIntegral_rectangleTrans_comp_endAnnulusChart [IsManifold I 1 M]
    {φ : RoughForm I M F 2} (hφ : IsSmoothForm I 0 φ) {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u thricePuncturedSphereReal) (q : Puncture)
    {D : ℝ × ℝ → M} (hD : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 D) (h : ∀ t, D (1, t) = u (endChart q (0, t)))
    {R : ℝ} (hR : 0 ≤ R) :
    rectangleIntegral φ (rectangleTrans D (u ∘ endAnnulusChart q 0 R)) (0, 0) (1, 1) =
      rectangleIntegral φ D (0, 0) (1, 1) +
        q.endSign • ∫ z in Complex.equivRealProdCLM.symm ⁻¹' truncation R ∩
          {z | 0 < (positiveEndCoord q z).1},
          φ (u z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)] := by
  rw [rectangleIntegral_rectangleTrans hφ hD (contMDiff_comp_endAnnulusChart hu q le_rfl hR)
      (fun t ↦ by rw [h, Function.comp_apply, endAnnulusChart_mk_zero, mul_zero]) 0 1,
    rectangleIntegral_comp_endAnnulusChart hφ hu q le_rfl hR,
    rectangleIntegral_comp_endChart hφ hu q le_rfl hR]

/-- *The area of the glued disc at height {lean}`R`.* Let {lean}`u` be a map of the pair of pants
into a manifold {lean}`M`, $`C^1` on $`S`, let {lean}`D₀` and {lean}`D₁` be $`C^1` maps of the plane
which end at $`s = 1` at the loops of {lean}`u` along the input ends $`0` and $`1` at height $`0`
and share their seam, and let $`R \ge 0`. Carry {lean}`D₀`, {lean}`D₁` and the glued disc
{lean}`TauCeti.Floer.pairOfPantsGluedDisc D₀ D₁ u` of the output end loop out to the circles at
height {lean}`R` of their ends, by following each of them by {lean}`u` along the end annulus between
the heights $`0` and {lean}`R`. Then for every continuous two-form {lean}`φ` the integral of
{lean}`φ` over the glued disc carried out to height {lean}`R` is the sum of the integrals over the
two input discs carried out to height {lean}`R`, minus the integral of $`u^* \varphi` over the
truncation $`S_R`. When {lean}`D₀` and {lean}`D₁` are discs, the three maps are discs bounding the
loops of {lean}`u` along the circles at height {lean}`R` of the three ends, and this is the area of
the cap of the output end loop at height {lean}`R` obtained by gluing caps of the input end loops to
{lean}`u` over $`S_R`. -/
theorem rectangleIntegral_rectangleTrans_pairOfPantsGluedDisc_comp_endAnnulusChart
    [IsManifold I 1 M] {φ : RoughForm I M F 2} (hφ : IsSmoothForm I 0 φ) {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u thricePuncturedSphereReal) {D₀ D₁ : ℝ × ℝ → M}
    (hD₀ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 D₀) (hD₁ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 D₁)
    (h₀₁ : ∀ s, D₀ (s, 1) = D₁ (s, 0)) (h₁₀ : ∀ s, D₁ (s, 1) = D₀ (s, 0))
    (h₀ : ∀ t, D₀ (1, t) = u (endChart Puncture.zero (0, t)))
    (h₁ : ∀ t, D₁ (1, t) = u (endChart Puncture.one (0, t))) {R : ℝ} (hR : 0 ≤ R) :
    rectangleIntegral φ
        (rectangleTrans (pairOfPantsGluedDisc D₀ D₁ u) (u ∘ endAnnulusChart Puncture.inf 0 R))
        (0, 0) (1, 1) =
      rectangleIntegral φ (rectangleTrans D₀ (u ∘ endAnnulusChart Puncture.zero 0 R))
          (0, 0) (1, 1) +
        rectangleIntegral φ (rectangleTrans D₁ (u ∘ endAnnulusChart Puncture.one 0 R))
          (0, 0) (1, 1) -
        ∫ z in Complex.equivRealProdCLM.symm ⁻¹' truncation R,
          φ (u z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)] := by
  -- `S_R` is `S₀` together with the three end annuli between the heights `0` and `R`.
  rw [rectangleIntegral_rectangleTrans_comp_endAnnulusChart hφ hu _
      (contMDiff_pairOfPantsGluedDisc hu hD₀ hD₁ h₀₁ h₁₀
        (fun t _ ↦ h₀ t) (fun t _ ↦ h₁ t))
      (pairOfPantsGluedDisc_mk_one D₀ D₁ u) hR,
    rectangleIntegral_rectangleTrans_comp_endAnnulusChart hφ hu _ hD₀ h₀ hR,
    rectangleIntegral_rectangleTrans_comp_endAnnulusChart hφ hu _ hD₁ h₁ hR,
    rectangleIntegral_pairOfPantsGluedDisc hφ hu hD₀ hD₁ h₀₁ h₁₀ (fun t _ ↦ h₀ t) (fun t _ ↦ h₁ t),
    setIntegral_preimage_truncation_eq_add_sum le_rfl hR
      (integrableOn_preimage_truncation_apply_mfderiv hφ hu R), Puncture.sum_univ]
  simp only [Puncture.endSign_zero, Puncture.endSign_one, Puncture.endSign_inf, one_smul,
    neg_one_smul]
  abel

/-! ### The whole ends -/

/-- The part of $`S` beyond the height $`0` on the end {lean}`q`. -/
private abbrev endHalf (q : Puncture) : Set (ℝ × ℝ) :=
  thricePuncturedSphereReal ∩ {z | 0 < (positiveEndCoord q z).1}

/-- *Change of variables over a whole end.* Let {lean}`v` be a differentiable map of the plane, with
derivative $`A(z)` at $`z`, which is injective on the half-cylinder $`(0, \infty) \times [0, 1)` and
maps it onto the part of $`S` beyond the height $`0` on the end {lean}`q`, with Jacobian of the sign
of the end. Then for a map {lean}`u` differentiable on $`S` and a two-form {lean}`φ`, the pullback
$`u^* \varphi` is integrable over that part of $`S` exactly when $`(u \circ v)^* \varphi` is
integrable over $`[0, \infty) \times [0, 1]`, and its integral there is $`\pm` that of
$`(u \circ v)^* \varphi`, with the sign of the end. -/
private theorem integrableOn_iff_and_setIntegral_eq_of_image {φ : RoughForm I M F 2}
    {u : ℝ × ℝ → M} (hu : MDifferentiableOn 𝓘(ℝ, ℝ × ℝ) I u thricePuncturedSphereReal)
    (q : Puncture) {v : ℝ × ℝ → ℝ × ℝ} {A : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ × ℝ}
    (hv : ∀ z, HasFDerivAt v (A z) z) (himage : v '' (Ioi 0 ×ˢ Ico 0 1) = endHalf q)
    (hinj : InjOn v (Ioi 0 ×ˢ Ico 0 1)) (hdet : ∀ z, |(A z).det| = q.endSign * (A z).det) :
    (IntegrableOn (fun z ↦ φ (u z)
        ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)]) (endHalf q) ↔
      IntegrableOn (fun z ↦ φ (u (v z))
        ![mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ v) z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ v) z (0, 1)])
        (Ici 0 ×ˢ Icc 0 1)) ∧
    ∫ z in endHalf q,
        φ (u z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)] =
      q.endSign • ∫ z in Ici 0 ×ˢ Icc 0 1, φ (u (v z))
        ![mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ v) z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ v) z (0, 1)] := by
  set s : Set (ℝ × ℝ) := Ioi 0 ×ˢ Ico 0 1
  have hs : MeasurableSet s := measurableSet_Ioi.prod measurableSet_Ico
  have hae : s =ᵐ[volume] (Ici 0 ×ˢ Icc 0 1 : Set (ℝ × ℝ)) := by
    rw [Measure.volume_eq_prod]
    exact Measure.set_prod_ae_eq Ioi_ae_eq_Ici Ico_ae_eq_Icc
  have hvd : ∀ z ∈ s, DifferentiableAt ℝ v z := fun z _ ↦ (hv z).differentiableAt
  -- On the half-cylinder, `|det dv|` times the density of `u` at the image point is `±` the
  -- integrand along `u ∘ v`.
  have hf (z : ℝ × ℝ) (hz : z ∈ s) :
      q.endSign • φ (u (v z)) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ v) z (1, 0),
        mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ v) z (0, 1)] =
      |(fderiv ℝ v z).det| • φ (u (v z)) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u (v z) (1, 0),
        mfderiv 𝓘(ℝ, ℝ × ℝ) I u (v z) (0, 1)] := by
    have hmem : v z ∈ thricePuncturedSphereReal := (himage ▸ mem_image_of_mem v hz).1
    have hud : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u (v z) :=
      hu.mdifferentiableAt (isOpen_thricePuncturedSphereReal.mem_nhds hmem)
    have h₁ : mpullback 𝓘(ℝ, ℝ × ℝ) I (u ∘ v) φ z ![(1, 0), (0, 1)] =
        φ (u (v z)) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ v) z (1, 0),
          mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ v) z (0, 1)] :=
      mpullback_apply_pair _ φ _ _ _
    have h₂ : mpullback 𝓘(ℝ, ℝ × ℝ) I u φ (v z) ![(1, 0), (0, 1)] =
        φ (u (v z)) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u (v z) (1, 0),
          mfderiv 𝓘(ℝ, ℝ × ℝ) I u (v z) (0, 1)] :=
      mpullback_apply_pair _ φ _ _ _
    rw [(hv z).fderiv, hdet, mul_smul, ← h₁, ← h₂, mpullback_comp_apply_eq_det_smul φ (hv z) hud]
  refine ⟨?_, ?_⟩
  · rw [← himage, integrableOn_image_iff_of_eq_abs_det_smul hs hinj hvd hf,
      ← integrableOn_congr_set_ae hae]
    exact integrable_smul_iff q.endSign_ne_zero _
  · rw [← himage, integral_image_eq_integral_of_eq_abs_det_smul hs hinj hvd hf,
      setIntegral_congr_set hae, integral_smul]

/-- For a map {lean}`u` differentiable on $`S` and a two-form {lean}`φ`, the pullback $`u^* \varphi`
is integrable over the part of $`S` beyond the height $`0` on an input end {lean}`q` exactly when
the pullback of {lean}`φ` by $`u \circ \varphi_q` is integrable over $`[0, \infty) \times [0, 1]`,
and the two integrals agree. -/
private theorem integrableOn_iff_and_setIntegral_eq_comp_endChart {φ : RoughForm I M F 2}
    {u : ℝ × ℝ → M} (hu : MDifferentiableOn 𝓘(ℝ, ℝ × ℝ) I u thricePuncturedSphereReal)
    {q : Puncture} (hq : q ≠ .inf) :
    (IntegrableOn (fun z ↦ φ (u z)
        ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)]) (endHalf q) ↔
      IntegrableOn (fun z ↦ φ (u (endChart q z))
        ![mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ endChart q) z (1, 0),
          mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ endChart q) z (0, 1)]) (Ici 0 ×ˢ Icc 0 1)) ∧
    ∫ z in endHalf q,
        φ (u z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)] =
      ∫ z in Ici 0 ×ˢ Icc 0 1, φ (u (endChart q z))
        ![mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ endChart q) z (1, 0),
          mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ endChart q) z (0, 1)] := by
  -- The end chart maps the half-cylinder `(0, ∞) × [0, 1)` injectively onto the part of `S`
  -- beyond the height `0` on the end, with positive Jacobian.
  have hsign := Puncture.endSign_eq_one hq
  have h := integrableOn_iff_and_setIntegral_eq_of_image (φ := φ) hu q
    (fun z ↦ ((contDiff_endChart q 1).differentiable one_ne_zero z).hasFDerivAt) ?_
    ((injOn_endChart_univ_prod_Ico q 0).mono (prod_mono (subset_univ _) (by norm_num)))
    fun z ↦ by rw [abs_of_pos (det_fderiv_endChart_pos q z), hsign, one_mul]
  · rwa [hsign, one_smul] at h
  · rw [image_endChart_prod_Ico fun s hs ↦ by rwa [hsign, one_mul]]
    ext z
    simp [fst_positiveEndCoord, hsign]

/-- *The integrability of the pullback over an input end.* For a map {lean}`u` of the pair of pants
differentiable on $`S`, a two-form {lean}`φ` and an input end {lean}`q`, the pullback of {lean}`φ`
by {lean}`u` read in the end chart of {lean}`q` is integrable over the half-cylinder
$`[0, \infty) \times [0, 1]` exactly when $`u^* \varphi` is integrable over the part of $`S` beyond
the height $`0` on the end {lean}`q`. -/
theorem integrableOn_comp_endChart_iff {φ : RoughForm I M F 2} {u : ℝ × ℝ → M}
    (hu : MDifferentiableOn 𝓘(ℝ, ℝ × ℝ) I u thricePuncturedSphereReal) {q : Puncture}
    (hq : q ≠ .inf) :
    IntegrableOn (fun z ↦ φ (u (endChart q z))
        ![mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ endChart q) z (1, 0),
          mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ endChart q) z (0, 1)]) (Ici 0 ×ˢ Icc 0 1) ↔
      IntegrableOn (fun z ↦ φ (u z)
        ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)])
        (thricePuncturedSphereReal ∩ {z | 0 < (positiveEndCoord q z).1}) :=
  (integrableOn_iff_and_setIntegral_eq_comp_endChart hu hq).1.symm

/-- *The area of an input end.* For a map {lean}`u` of the pair of pants differentiable on $`S`, a
two-form {lean}`φ` and an input end {lean}`q`, the integral of the pullback of {lean}`φ` by
{lean}`u` read in the end chart of {lean}`q` over the half-cylinder $`[0, \infty) \times [0, 1]` is
the integral of $`u^* \varphi` over the part of $`S` beyond the height $`0` on the end {lean}`q`. -/
theorem setIntegral_comp_endChart {φ : RoughForm I M F 2} {u : ℝ × ℝ → M}
    (hu : MDifferentiableOn 𝓘(ℝ, ℝ × ℝ) I u thricePuncturedSphereReal) {q : Puncture}
    (hq : q ≠ .inf) :
    ∫ z in Ici 0 ×ˢ Icc 0 1, φ (u (endChart q z))
        ![mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ endChart q) z (1, 0),
          mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ endChart q) z (0, 1)] =
      ∫ z in thricePuncturedSphereReal ∩ {z | 0 < (positiveEndCoord q z).1},
        φ (u z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)] :=
  (integrableOn_iff_and_setIntegral_eq_comp_endChart hu hq).2.symm

/-- For a map {lean}`u` differentiable on $`S` and a two-form {lean}`φ`, the pullback $`u^* \varphi`
is integrable over the part of $`S` beyond the height $`0` on the output end exactly when the
pullback of {lean}`φ` by $`(s, t) \mapsto u(\varphi_{\infty}(-s, t))` is integrable over
$`[0, \infty) \times [0, 1]`, and the integral of $`u^* \varphi` is minus that of the latter. -/
private theorem integrableOn_iff_and_setIntegral_eq_comp_endChart_inf {φ : RoughForm I M F 2}
    {u : ℝ × ℝ → M} (hu : MDifferentiableOn 𝓘(ℝ, ℝ × ℝ) I u thricePuncturedSphereReal) :
    (IntegrableOn (fun z ↦ φ (u z)
        ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)])
        (endHalf .inf) ↔
      IntegrableOn (fun z ↦ φ (u (endChart .inf (-z.1, z.2)))
        ![mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun z : ℝ × ℝ ↦ u (endChart .inf (-z.1, z.2))) z (1, 0),
          mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun z : ℝ × ℝ ↦ u (endChart .inf (-z.1, z.2))) z (0, 1)])
        (Ici 0 ×ˢ Icc 0 1)) ∧
    ∫ z in endHalf .inf,
        φ (u z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)] =
      -∫ z in Ici 0 ×ˢ Icc 0 1, φ (u (endChart .inf (-z.1, z.2)))
        ![mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun z : ℝ × ℝ ↦ u (endChart .inf (-z.1, z.2))) z (1, 0),
          mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun z : ℝ × ℝ ↦ u (endChart .inf (-z.1, z.2))) z (0, 1)] := by
  -- The reflection `(s, t) ↦ (-s, t)` and its derivative.
  set L : ℝ × ℝ →L[ℝ] ℝ × ℝ := (-ContinuousLinearMap.id ℝ ℝ).prodMap (ContinuousLinearMap.id ℝ ℝ)
  have hL (z : ℝ × ℝ) : HasFDerivAt (fun z : ℝ × ℝ ↦ (-z.1, z.2)) L z := L.hasFDerivAt
  have hLdet : L.det = -1 := by
    simp [L, ContinuousLinearMap.det_prodMap]
  -- The reflected end chart `(s, t) ↦ φ_∞(-s, t)` maps the half-cylinder `(0, ∞) × [0, 1)`
  -- injectively onto the part of `S` beyond the height `0` on the output end, with negative
  -- Jacobian.
  have h := integrableOn_iff_and_setIntegral_eq_of_image (φ := φ) hu .inf
    (v := fun z ↦ endChart .inf (-z.1, z.2))
    (fun z ↦ ((contDiff_endChart .inf 1).differentiable one_ne_zero _).hasFDerivAt.comp z (hL z))
    ?_ ?_ fun z ↦ by
      rw [ContinuousLinearMap.det_comp, hLdet, Puncture.endSign_inf, abs_mul, abs_neg, abs_one,
        abs_of_pos (det_fderiv_endChart_pos _ _)]
      ring
  · rwa [Puncture.endSign_inf, neg_one_smul] at h
  · have himage : (fun z : ℝ × ℝ ↦ endChart .inf (-z.1, z.2)) '' (Ioi 0 ×ˢ Ico 0 1) =
        endChart .inf '' (Iio 0 ×ˢ Ico 0 1) := by
      ext z
      simp only [mem_image, mem_prod, mem_Ioi, mem_Iio, Prod.exists]
      constructor
      · rintro ⟨a, b, ⟨ha, hb⟩, rfl⟩
        exact ⟨-a, b, ⟨neg_lt_zero.2 ha, hb⟩, rfl⟩
      · rintro ⟨a, b, ⟨ha, hb⟩, rfl⟩
        exact ⟨-a, b, ⟨neg_pos.2 ha, hb⟩, by rw [neg_neg]⟩
    rw [himage, image_endChart_prod_Ico fun s hs ↦ by
      rw [Puncture.endSign_inf, neg_one_mul]; exact neg_pos.2 hs]
    ext z
    simp [fst_positiveEndCoord]
  · intro z hz w hw h
    have h' := injOn_endChart_univ_prod_Ico .inf 0 (x₁ := (-z.1, z.2)) (x₂ := (-w.1, w.2))
      ⟨mem_univ _, by simpa using hz.2⟩ ⟨mem_univ _, by simpa using hw.2⟩ h
    simp only [Prod.mk.injEq, neg_inj] at h'
    exact Prod.ext h'.1 h'.2

/-- *The integrability of the pullback over the output end.* For a map {lean}`u` of the pair of
pants differentiable on $`S` and a two-form {lean}`φ`, the pullback of {lean}`φ` by the output end
of {lean}`u` read with its height $`s \ge 0` growing towards the puncture,
$`(s, t) \mapsto u (\varphi_{\infty} (-s, t))`, is integrable over the half-cylinder
$`[0, \infty) \times [0, 1]` exactly when $`u^* \varphi` is integrable over the part of $`S` beyond
the height $`0` on the output end. -/
theorem integrableOn_comp_endChart_inf_iff {φ : RoughForm I M F 2} {u : ℝ × ℝ → M}
    (hu : MDifferentiableOn 𝓘(ℝ, ℝ × ℝ) I u thricePuncturedSphereReal) :
    IntegrableOn (fun z ↦ φ (u (endChart .inf (-z.1, z.2)))
        ![mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun z : ℝ × ℝ ↦ u (endChart .inf (-z.1, z.2))) z (1, 0),
          mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun z : ℝ × ℝ ↦ u (endChart .inf (-z.1, z.2))) z (0, 1)])
        (Ici 0 ×ˢ Icc 0 1) ↔
      IntegrableOn (fun z ↦ φ (u z)
        ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)])
        (thricePuncturedSphereReal ∩ {z | 0 < (positiveEndCoord .inf z).1}) :=
  (integrableOn_iff_and_setIntegral_eq_comp_endChart_inf hu).1.symm

/-- *The area of the output end.* For a map {lean}`u` of the pair of pants differentiable on $`S`
and a two-form {lean}`φ`, the integral over the half-cylinder $`[0, \infty) \times [0, 1]` of the
pullback of {lean}`φ` by the output end of {lean}`u` read with its height $`s \ge 0` growing towards
the puncture, $`(s, t) \mapsto u (\varphi_{\infty} (-s, t))`, is minus the integral of
$`u^* \varphi` over the part of $`S` beyond the height $`0` on the output end: this reading reverses
the orientation of $`S`. -/
theorem setIntegral_comp_endChart_inf {φ : RoughForm I M F 2} {u : ℝ × ℝ → M}
    (hu : MDifferentiableOn 𝓘(ℝ, ℝ × ℝ) I u thricePuncturedSphereReal) :
    ∫ z in Ici 0 ×ˢ Icc 0 1, φ (u (endChart .inf (-z.1, z.2)))
        ![mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun z : ℝ × ℝ ↦ u (endChart .inf (-z.1, z.2))) z (1, 0),
          mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun z : ℝ × ℝ ↦ u (endChart .inf (-z.1, z.2))) z (0, 1)] =
      -∫ z in thricePuncturedSphereReal ∩ {z | 0 < (positiveEndCoord .inf z).1},
        φ (u z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)] := by
  rw [(integrableOn_iff_and_setIntegral_eq_comp_endChart_inf hu).2, neg_neg]

end TauCeti.Floer
