/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Billiard.ConvexTable.InvariantMeasure
import Mathlib.MeasureTheory.Function.Jacobian
import TauCeti.Dynamics.Billiard.ConvexTable.Jacobian
import TauCeti.Dynamics.Billiard.ConvexTable.Smooth
import TauCeti.MeasureTheory.Measure.Haar.Prod.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The billiard lift preserves $`ds \otimes \sin \delta \, d\delta` on the strip

Let $`\gamma` be a convex table of perimeter $`\mathcal{l}`, of class $`C^k` with $`k \ge 2`, and
$`F(s, \delta) = (s_1, \delta_1)` its billiard lift on $`\mathbb{R} \times \mathbb{R}`
({name}`TauCeti.ConvexTable.billiardLift`). Write $`ds \otimes \sin \delta \, d\delta` for the
measure {lean}`(MeasureTheory.volume : MeasureTheory.Measure ℝ).prod TauCeti.sinAngleMeasure` on
$`\mathbb{R} \times \mathbb{R}`: Lebesgue measure on the open strip $`\mathbb{R} \times (0, \pi)`
with density $`\sin \delta` ({name}`TauCeti.volume_prod_sinAngleMeasure`). Then $`F` preserves it
({forward}`TauCeti.ConvexTable.measurePreserving_billiardLift`): $`F` is a $`C^1` bijection of the
strip with Jacobian determinant $`\sin \delta / \sin \delta_1`
({name}`TauCeti.ConvexTable.det_fderiv_billiardLift`), so the change of variables formula turns
$`\sin \delta_1 \, d\delta_1 \, ds_1` into $`\sin \delta \, d\delta \, ds`. This is the area
preservation of the billiard lift, as a twist map of the strip, for the density
$`\rho = \sin \delta` (Bialy–Mironov, Section 2). Off the strip the measure vanishes and the values
of $`F` carry no meaning.

In the coordinates $`(s, y)`, $`y = -\cos \delta`, where the lift reads
$`(s, y) \mapsto (s_1, -\cos \delta_1)` with $`(s_1, \delta_1) = F(s, \operatorname{arccos}(-y))`,
the density becomes $`\rho = 1`: the lift preserves Lebesgue measure on the open strip
$`\mathbb{R} \times (-1, 1)` ({forward}`TauCeti.ConvexTable.measurePreserving_billiardLift_negCos`),
since $`\delta \mapsto -\cos \delta` carries $`\sin \delta \, d\delta` to $`dy`
({name}`TauCeti.map_neg_cos_sinAngleMeasure`).

## References

* M. Bialy and A. E. Mironov, *The Birkhoff–Poritsky conjecture for centrally-symmetric billiard
  tables*, Ann. of Math. 196 (2022), Section 2.
-/

public section

noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace TauCeti

namespace ConvexTable

variable {k : ℕ∞} {ℓ : ℝ} [Fact (0 < ℓ)] (T : ConvexTable k ℓ)

/-- *The billiard lift preserves $`ds \otimes \sin \delta \, d\delta`.* For a table of class $`C^2`,
the billiard lift preserves the measure {lean}`(volume : Measure ℝ).prod sinAngleMeasure`, Lebesgue
measure on the open strip $`\mathbb{R} \times (0, \pi)` with density $`\sin \delta`. -/
theorem measurePreserving_billiardLift (hk : 2 ≤ k) :
    MeasurePreserving T.billiardLift ((volume : Measure ℝ).prod sinAngleMeasure)
      ((volume : Measure ℝ).prod sinAngleMeasure) := by
  refine ⟨T.measurable_billiardLift, Measure.ext fun B hB => ?_⟩
  set S : Set (ℝ × ℝ) := univ ×ˢ Ioo 0 Real.pi with hS
  have hSm : MeasurableSet S := MeasurableSet.univ.prod measurableSet_Ioo
  have hs : MeasurableSet (T.billiardLift ⁻¹' B ∩ S) :=
    (T.measurable_billiardLift hB).inter hSm
  have hn : (1 : WithTop ℕ∞) + 1 ≤ k := by
    simpa [one_add_one_eq_two] using (WithTop.coe_le_coe.2 hk : ((2 : ℕ∞) : WithTop ℕ∞) ≤ k)
  have hC := T.contDiffOn_billiardLift hn
  have hd : ∀ x ∈ T.billiardLift ⁻¹' B ∩ S,
      HasFDerivWithinAt T.billiardLift (fderiv ℝ T.billiardLift x)
        (T.billiardLift ⁻¹' B ∩ S) x := fun x hx =>
    ((hC.differentiableOn one_ne_zero).differentiableAt
      ((isOpen_univ.prod isOpen_Ioo).mem_nhds hx.2)).hasFDerivAt.hasFDerivWithinAt
  have hinj : InjOn T.billiardLift (T.billiardLift ⁻¹' B ∩ S) := by
    have h : InjOn (T.billiardLiftPartialDiffeomorph hn)
        (T.billiardLiftPartialDiffeomorph hn).source :=
      (T.billiardLiftPartialDiffeomorph hn).toPartialEquiv.injOn
    rw [coe_billiardLiftPartialDiffeomorph, billiardLiftPartialDiffeomorph_source] at h
    exact h.mono inter_subset_right
  have himage : T.billiardLift '' (T.billiardLift ⁻¹' B ∩ S) = B ∩ S := by
    have h : (T.billiardLiftPartialDiffeomorph hn) '' (T.billiardLiftPartialDiffeomorph hn).source =
        (T.billiardLiftPartialDiffeomorph hn).target :=
      (T.billiardLiftPartialDiffeomorph hn).toPartialEquiv.image_source_eq_target
    rw [coe_billiardLiftPartialDiffeomorph, billiardLiftPartialDiffeomorph_source,
      billiardLiftPartialDiffeomorph_target] at h
    rw [image_preimage_inter, h]
  rw [Measure.map_apply T.measurable_billiardLift hB, volume_prod_sinAngleMeasure_apply hB,
    volume_prod_sinAngleMeasure_apply (T.measurable_billiardLift hB), ← hS,
    ← himage, lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hs hd hinj]
  refine setLIntegral_congr_fun hs fun x hx => ?_
  obtain ⟨s, δ⟩ := x
  have hδ : δ ∈ Ioo 0 Real.pi := hx.2.2
  have hδ₁ := T.billiardLift_snd_mem_Ioo (s := s) hδ
  have hsin := Real.sin_pos_of_pos_of_lt_pi hδ.1 hδ.2
  have hsin₁ := Real.sin_pos_of_pos_of_lt_pi hδ₁.1 hδ₁.2
  rw [T.det_fderiv_billiardLift hk hδ, abs_of_pos (div_pos hsin hsin₁),
    ← ENNReal.ofReal_mul (div_pos hsin hsin₁).le, div_mul_cancel₀ _ hsin₁.ne']

/-- *The billiard lift preserves $`ds \, dy` in the coordinates $`(s, y)`, $`y = -\cos \delta`.* For
a table of class $`C^2`, the lift read through $`(s, \delta) \mapsto (s, -\cos \delta)`, that is
$`(s, y) \mapsto (s_1, -\cos \delta_1)` with $`(s_1, \delta_1) = F(s, \operatorname{arccos}(-y))`,
preserves Lebesgue measure on the open strip $`\mathbb{R} \times (-1, 1)`: the density
$`\rho = \sin \delta` of {name}`TauCeti.ConvexTable.measurePreserving_billiardLift` becomes
$`\rho = 1`. -/
theorem measurePreserving_billiardLift_negCos (hk : 2 ≤ k) :
    MeasurePreserving
      ((fun p : ℝ × ℝ => (p.1, -Real.cos p.2)) ∘ T.billiardLift ∘
        fun q : ℝ × ℝ => (q.1, Real.arccos (-q.2)))
      ((volume : Measure (ℝ × ℝ)).restrict (univ ×ˢ Ioo (-1) 1))
      ((volume : Measure (ℝ × ℝ)).restrict (univ ×ˢ Ioo (-1) 1)) :=
  measurePreserving_prodMap_neg_cos.comp
    ((T.measurePreserving_billiardLift hk).comp measurePreserving_prodMap_arccos_neg)

end ConvexTable

end TauCeti
