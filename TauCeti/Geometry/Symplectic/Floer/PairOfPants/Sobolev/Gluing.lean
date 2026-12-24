/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Conformal.BandChart.Gluing
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Transfer
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.W1p
import scripts.DocRoles

set_option doc.verso true

/-!
# Gluing a cylinder operator into an end of a pair-of-pants operator

At the boundary of a one-parameter family of Floer pairs of pants, a pair of pants $`u` breaks off a
Floer cylinder $`v` at one of its three ends. Gluing reverses the breaking: for every long neck it
produces a pair of pants near the broken configuration, by a Newton iteration starting from the
pre-glued map
({name (scope := "TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Pregluing")}`TauCeti.Floer.preglueEnd`).
Its linear input is a right inverse of the linearized operator along the pre-glued map, bounded
independently of the neck length. This file states that estimate for first-order operators on the
pair of pants $`S = \mathbb{C} \setminus \{0, 1\}` into one of whose ends the operator of a cylinder
is glued.

The operator $`D` of the pair of pants is realized from $`W^{1,2}_0(S, V)` to $`L^2(S, W)` through
an essentially bounded coefficient field $`M` on the conformal jets of the cylindrical weight, as
for
{name (scope := "TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal")}`TauCeti.SymplecticForm.floerConformalSobolevOperator`,
and the operator $`D_N` of the cylinder from $`W^{1,2}(\mathbb{R} \times S^1, V)` to $`L^2` through
an essentially bounded coefficient field $`N` ({name}`TauCeti.jetOperator`). Their ends match at the
end $`q`: read along the positive end chart $`\varphi'_q` ({name}`TauCeti.Floer.positiveEndChart`)
with the jet coefficient of the transfer ({name}`TauCeti.ConformalBandChart.transferCoeff`), the
coefficient field of $`D` tends to $`G(t)` as the height $`s \to +\infty`, and $`N(s, t)` tends to
$`G(t)` as $`s \to -\infty`, uniformly in $`t`. Gluing along a neck of length $`2R` gives an
operator $`D'` on $`S` whose coefficient field $`M'` is $`M` below the height $`R` of the end $`q`
and, read along $`\varphi'_q`, the translate $`N(s - 2R, t)` beyond it. If the pieces, or their
stabilized operators, have bounded right inverses, then so do the glued operators, with a bound
independent of $`R`
({forward}`TauCeti.Floer.exists_forall_ge_exists_rightInverse_coprod_jetOperator_endGluing`,
{forward}`TauCeti.Floer.exists_forall_ge_exists_rightInverse_jetOperator_endGluing`).

The same holds on $`W^{1,p}`, $`2 \le p < \infty`, the setting of the Newton iteration for $`p > 2`:
for $`D` realized from $`W^{1,p}_0(S, V)` to $`L^p(S, W)` of the cylindrical metric through a
coefficient field $`M` on orthonormal jets ({name}`TauCeti.ConformalSobolev.W1p`), as for
{name (scope := "TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Section")}`TauCeti.SymplecticForm.floerConformalW1pOperator`,
and $`D_N` from $`W^{1,p}(\mathbb{R} \times S^1, V)` to $`L^p`, with the ends compared through the
$`W^{1,p}` jet coefficient of the transfer ({name}`TauCeti.ConformalBandChart.areaTransferCoeff`)
({forward}`TauCeti.Floer.exists_forall_ge_exists_rightInverse_jetOperator_endGluing_w1p`).

These are the gluing estimate for a cylinder glued into the end of a domain with a conformal band
chart,
{name}`TauCeti.ConformalBandChart.exists_forall_ge_exists_rightInverse_coprod_jetOperator_endGluing`,
for the positive end chart of $`q` ({name}`TauCeti.Floer.positiveEndBandChart`) and the far-end
transfer with the end cutoff at the height $`1` ({name}`TauCeti.Floer.farEndTransfer`), whose jet
coefficient is that of the cutoff $`1` beyond the height $`2`
({name}`TauCeti.Floer.transferCoeff_endCutoff_of_add_one_le`). On $`W^{1,p}` it is the general
estimate
{name}`TauCeti.ConformalBandChart.IsLpScale.exists_forall_ge_exists_rightInverse_jetOperator_endGluing`
for the area scale of the cylindrical weight and the far-end transfer on $`W^{1,p}`
({name}`TauCeti.Floer.farEndTransferW1p`). The stabilizer of the glued operator is
{name}`TauCeti.ConformalBandChart.endGluedStabilizer` of
{name (full := TauCeti.Floer.positiveEndBandChart)}`positiveEndBandChart` $`q` applied to ι₁, ι₂ and
$`R` ({name}`TauCeti.ConformalBandChart.endGluedStabilizer`).

## References

* M. Schwarz, _Cohomology operations from S¹-cobordisms in Floer homology_, PhD thesis,
  ETH Zürich (1995), on gluing Floer cylinders to the ends of a pair of pants.
* D. McDuff and D. Salamon, _J-holomorphic curves and symplectic topology_, 2nd ed., Chapter 10,
  on uniformly bounded right inverses of the linearized operators along pre-glued maps.
-/

public section

noncomputable section

open Set Function Filter MeasureTheory TauCeti.ThricePuncturedSphere
open scoped ENNReal Topology

namespace TauCeti.Floer

open StripSobolev

variable {V W S₁ S₂ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup S₁] [NormedSpace ℝ S₁] [NormedAddCommGroup S₂] [NormedSpace ℝ S₂]

variable [CompleteSpace W]

/-- *Gluing a stabilized cylinder operator into an end of a stabilized pair-of-pants operator.* Let
$`D` be a first-order operator on the pair of pants $`S = \mathbb{C} \setminus \{0, 1\}`, realized
from $`W^{1,2}_0(S, V)` to $`L^2(S, W)` through an essentially bounded coefficient field {lean}`M`
on the conformal jets of the cylindrical weight, and let $`D_N` be a first-order operator on the
cylinder $`\mathbb{R} \times S^1` with an essentially bounded coefficient field {lean}`N`. Suppose
that their ends match at the end {lean}`q` of $`S`: read along the positive end chart $`\varphi'_q`,
the coefficient field of $`D` converges to $`G(t)` as $`s \to +\infty`, and $`N(s, t)` converges to
$`G(t)` as $`s \to -\infty`, uniformly in $`t`. Let $`\iota_1 : S_1 \to L^2(S)` and
$`\iota_2 : S_2 \to L^2` be bounded linear maps, the sections $`\iota_2 \sigma_2` vanishing for
$`s < -T`, and suppose that the stabilized operators $`(\xi, \sigma) \mapsto D \xi + \iota_1 \sigma`
and $`(\xi, \sigma) \mapsto D_N \xi + \iota_2 \sigma` have bounded linear right inverses {lean}`Q₁`
and {lean}`Q₂`.

Then for every bound {lean}`B` there are $`\delta > 0`, $`R_0` and $`C` such that for every
$`R \ge R_0` and every first-order operator $`D'` on $`S` whose coefficient field $`M'` is bounded
by {lean}`B`, is within $`\delta` of {lean}`M` where the height $`s` on the end {lean}`q` is below
$`R`, and, read along $`\varphi'_q`, is within $`\delta` of the translate $`N(s - 2R, t)` where
$`s \ge R`, almost everywhere, the stabilized operator
$`(\xi, \sigma_1, \sigma_2) \mapsto D' \xi + j_R (\sigma_1, \sigma_2)` with the glued stabilizer
$`j_R (\sigma_1, \sigma_2) = \iota_1 \sigma_1 + (\iota_2 \sigma_2)(\cdot - 2R, \cdot)`
({name}`TauCeti.ConformalBandChart.endGluedStabilizer`) has a bounded linear right inverse of norm
at most $`C`. So the stabilized operators obtained by gluing the cylinder into the end {lean}`q`
along a neck of length $`2R` have right inverses bounded independently of $`R`. -/
theorem exists_forall_ge_exists_rightInverse_coprod_jetOperator_endGluing (q : Puncture)
    {M : ℝ × ℝ → V × V × V →L[ℝ] W}
    (hM : MemLp M ∞ (volume.restrict thricePuncturedSphereReal))
    {N : ℝ × ℝ → V × V × V →L[ℝ] W} (hN : MemLp N ∞ stripMeasure)
    {G : ℝ → V × V × V →L[ℝ] W}
    (hMG : TendstoUniformlyOn (fun s t ↦ (M (positiveEndChart q (s, t))).comp
      ((positiveEndBandChart q).transferCoeff cylindricalWeight (fun _ ↦ 1) (s, t))) G atTop
        (Icc 0 1))
    (hNG : TendstoUniformlyOn (Function.curry N) G atBot (Icc 0 1))
    {ι₁ : S₁ →L[ℝ] Lp W 2 (volume.restrict thricePuncturedSphereReal)}
    {ι₂ : S₂ →L[ℝ] Lp W 2 stripMeasure} {T : ℝ}
    (hι₂ : ∀ σ, ∀ᵐ ζ ∂stripMeasure, ζ.1 < -T → ι₂ σ ζ = 0)
    {Q₁ : Lp W 2 (volume.restrict thricePuncturedSphereReal) →L[ℝ]
      ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight × S₁}
    (hQ₁ : (((jetOperator 2 (volume.restrict thricePuncturedSphereReal) M).comp
      (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).coprod
        ι₁).comp Q₁ = ContinuousLinearMap.id ℝ _)
    {Q₂ : Lp W 2 stripMeasure →L[ℝ] CylinderSobolev.H1 V × S₂}
    (hQ₂ : (((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).coprod ι₂).comp
      Q₂ = ContinuousLinearMap.id ℝ _)
    (B : ℝ) :
    ∃ δ > 0, ∃ R₀ C : ℝ, ∀ R ≥ R₀, ∀ M' : ℝ × ℝ → V × V × V →L[ℝ] W,
      MemLp M' ∞ (volume.restrict thricePuncturedSphereReal) →
      (∀ᵐ z ∂(volume.restrict thricePuncturedSphereReal), ‖M' z‖ ≤ B) →
      (∀ᵐ z ∂(volume.restrict thricePuncturedSphereReal),
        (positiveEndCoord q z).1 < R → ‖M' z - M z‖ ≤ δ) →
      (∀ᵐ ζ ∂stripMeasure, R ≤ ζ.1 →
        ‖(M' (positiveEndChart q ζ)).comp
            ((positiveEndBandChart q).transferCoeff cylindricalWeight (fun _ ↦ 1) ζ) -
          N (ζ.1 - 2 * R, ζ.2)‖ ≤ δ) →
      ∃ Q : Lp W 2 (volume.restrict thricePuncturedSphereReal) →L[ℝ]
          ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight × (S₁ × S₂),
        (((jetOperator 2 (volume.restrict thricePuncturedSphereReal) M').comp
          (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).coprod
            ((positiveEndBandChart q).endGluedStabilizer ι₁ ι₂ R)).comp Q =
          ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ C := by
  obtain ⟨τ, -, hτ⟩ := exists_forall_norm_transferCoeff_endCutoff_le (V := V) q
  simpa only [positiveEndBandChart_chart, positiveEndBandChart_bandCoord, endBandCoord_apply] using
    (positiveEndBandChart q).exists_forall_ge_exists_rightInverse_coprod_jetOperator_endGluing
    (coe_farEndTransfer q) (memLp_transferCoeff_endCutoff q le_rfl) (hτ 1 le_rfl)
    (fun _ hζ ↦ transferCoeff_endCutoff_of_add_one_le hζ) hM hN
    (by simpa only [positiveEndBandChart_chart] using hMG) hNG hι₂ hQ₁ hQ₂ B

/-- *Gluing a cylinder operator into an end of a pair-of-pants operator.* Let $`D` be a first-order
operator on the pair of pants $`S = \mathbb{C} \setminus \{0, 1\}`, realized from $`W^{1,2}_0(S, V)`
to $`L^2(S, W)` through an essentially bounded coefficient field {lean}`M` on the conformal jets of
the cylindrical weight, and let $`D_N` be a first-order operator on the cylinder
$`\mathbb{R} \times S^1` with an essentially bounded coefficient field {lean}`N`. Suppose that their
ends match at the end {lean}`q` of $`S`: read along the positive end chart $`\varphi'_q`, the
coefficient field of $`D` converges to $`G(t)` as $`s \to +\infty`, and $`N(s, t)` converges to
$`G(t)` as $`s \to -\infty`, uniformly in $`t`. Suppose that $`D` and $`D_N` have bounded linear
right inverses {lean}`Q₁` and {lean}`Q₂`.

Then for every bound {lean}`B` there are $`\delta > 0`, $`R_0` and $`C` such that for every
$`R \ge R_0`, every first-order operator $`D'` on $`S` whose coefficient field $`M'` is bounded by
{lean}`B`, is within $`\delta` of {lean}`M` where the height $`s` on the end {lean}`q` is below
$`R`, and, read along $`\varphi'_q`, is within $`\delta` of the translate $`N(s - 2R, t)` where
$`s \ge R`, almost everywhere, has a bounded linear right inverse of norm at most $`C`. So the
operators obtained by gluing the cylinder into the end {lean}`q` along a neck of length $`2R` have
right inverses bounded independently of $`R`. This is the case of zero stabilizers in
{name}`exists_forall_ge_exists_rightInverse_coprod_jetOperator_endGluing`. -/
theorem exists_forall_ge_exists_rightInverse_jetOperator_endGluing (q : Puncture)
    {M : ℝ × ℝ → V × V × V →L[ℝ] W}
    (hM : MemLp M ∞ (volume.restrict thricePuncturedSphereReal))
    {N : ℝ × ℝ → V × V × V →L[ℝ] W} (hN : MemLp N ∞ stripMeasure)
    {G : ℝ → V × V × V →L[ℝ] W}
    (hMG : TendstoUniformlyOn (fun s t ↦ (M (positiveEndChart q (s, t))).comp
      ((positiveEndBandChart q).transferCoeff cylindricalWeight (fun _ ↦ 1) (s, t))) G atTop
        (Icc 0 1))
    (hNG : TendstoUniformlyOn (Function.curry N) G atBot (Icc 0 1))
    {Q₁ : Lp W 2 (volume.restrict thricePuncturedSphereReal) →L[ℝ]
      ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight}
    (hQ₁ : ((jetOperator 2 (volume.restrict thricePuncturedSphereReal) M).comp
      (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).comp Q₁ =
        ContinuousLinearMap.id ℝ _)
    {Q₂ : Lp W 2 stripMeasure →L[ℝ] CylinderSobolev.H1 V}
    (hQ₂ : ((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).comp Q₂ =
      ContinuousLinearMap.id ℝ _)
    (B : ℝ) :
    ∃ δ > 0, ∃ R₀ C : ℝ, ∀ R ≥ R₀, ∀ M' : ℝ × ℝ → V × V × V →L[ℝ] W,
      MemLp M' ∞ (volume.restrict thricePuncturedSphereReal) →
      (∀ᵐ z ∂(volume.restrict thricePuncturedSphereReal), ‖M' z‖ ≤ B) →
      (∀ᵐ z ∂(volume.restrict thricePuncturedSphereReal),
        (positiveEndCoord q z).1 < R → ‖M' z - M z‖ ≤ δ) →
      (∀ᵐ ζ ∂stripMeasure, R ≤ ζ.1 →
        ‖(M' (positiveEndChart q ζ)).comp
            ((positiveEndBandChart q).transferCoeff cylindricalWeight (fun _ ↦ 1) ζ) -
          N (ζ.1 - 2 * R, ζ.2)‖ ≤ δ) →
      ∃ Q : Lp W 2 (volume.restrict thricePuncturedSphereReal) →L[ℝ]
          ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight,
        ((jetOperator 2 (volume.restrict thricePuncturedSphereReal) M').comp
          (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).comp Q =
          ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ C := by
  obtain ⟨τ, -, hτ⟩ := exists_forall_norm_transferCoeff_endCutoff_le (V := V) q
  simpa only [positiveEndBandChart_chart, positiveEndBandChart_bandCoord, endBandCoord_apply] using
    (positiveEndBandChart q).exists_forall_ge_exists_rightInverse_jetOperator_endGluing
    (coe_farEndTransfer q) (memLp_transferCoeff_endCutoff q le_rfl) (hτ 1 le_rfl)
    (fun _ hζ ↦ transferCoeff_endCutoff_of_add_one_le hζ) hM hN
    (by simpa only [positiveEndBandChart_chart] using hMG) hNG hQ₁ hQ₂ B

/-- *Gluing a cylinder operator into an end of a pair-of-pants operator, on $`W^{1,p}`.* Let
$`2 \le p < \infty`. Let $`D` be a first-order operator on the pair of pants
$`S = \mathbb{C} \setminus \{0, 1\}`, realized from $`W^{1,p}_0(S, V)` to $`L^p(S, W)` of the
cylindrical metric through a coefficient field {lean}`M` on orthonormal jets, essentially bounded
for the area measure, as for
{name (scope := "TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Section")}`TauCeti.SymplecticForm.floerConformalW1pOperator`,
and let $`D_N` be a first-order operator on the cylinder $`\mathbb{R} \times S^1`, realized from
$`W^{1,p}(\mathbb{R} \times S^1, V)` to $`L^p` through an essentially bounded coefficient field
{lean}`N`. Suppose that their ends match at the end {lean}`q` of $`S`: read along the positive end
chart $`\varphi'_q` with the $`W^{1,p}` jet coefficient of the transfer with the cutoff $`1`, the
coefficient field of $`D` converges to $`G(t)` as $`s \to +\infty`, and $`N(s, t)` converges to
$`G(t)` as $`s \to -\infty`, uniformly in $`t`. Suppose that $`D` and $`D_N` have bounded linear
right inverses {lean}`Q₁` and {lean}`Q₂`.

Then for every bound {lean}`B` there are $`\delta > 0`, $`R_0` and $`C` such that for every
$`R \ge R_0`, every first-order operator $`D'` on $`S` whose coefficient field $`M'` is bounded by
{lean}`B`, is within $`\delta` of {lean}`M` where the height $`s` on the end {lean}`q` is below
$`R`, and, read along $`\varphi'_q`, is within $`\delta` of the translate $`N(s - 2R, t)` where
$`s \ge R`, almost everywhere, has a bounded linear right inverse $`L^p(S, W) \to W^{1,p}_0(S, V)`
of norm at most $`C`. So the operators obtained by gluing the cylinder into the end {lean}`q` along
a neck of length $`2R` have right inverses on $`W^{1,p}` bounded independently of $`R`. -/
theorem exists_forall_ge_exists_rightInverse_jetOperator_endGluing_w1p (q : Puncture)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 ≤ p) (hpt : p ≠ ∞) {M : ℝ × ℝ → V × V × V →L[ℝ] W}
    (hM : MemLp M ∞ (ConformalSobolev.areaMeasure thricePuncturedSphereReal cylindricalWeight))
    {N : ℝ × ℝ → V × V × V →L[ℝ] W} (hN : MemLp N ∞ stripMeasure)
    {G : ℝ → V × V × V →L[ℝ] W}
    (hMG : TendstoUniformlyOn (fun s t ↦ (M (positiveEndChart q (s, t))).comp
      ((positiveEndBandChart q).areaTransferCoeff p cylindricalWeight (fun _ ↦ 1) (s, t))) G atTop
        (Icc 0 1))
    (hNG : TendstoUniformlyOn (Function.curry N) G atBot (Icc 0 1))
    {Q₁ : Lp W p (ConformalSobolev.areaMeasure thricePuncturedSphereReal cylindricalWeight) →L[ℝ]
      ConformalSobolev.W1p V thricePuncturedSphereReal cylindricalWeight p}
    (hQ₁ : ((jetOperator p
      (ConformalSobolev.areaMeasure thricePuncturedSphereReal cylindricalWeight) M).comp
        (ConformalSobolev.W1p V thricePuncturedSphereReal cylindricalWeight p).subtypeL).comp Q₁ =
          ContinuousLinearMap.id ℝ _)
    {Q₂ : Lp W p stripMeasure →L[ℝ] CylinderSobolev.W1p V p}
    (hQ₂ : ((jetOperator p stripMeasure N).comp (CylinderSobolev.W1p V p).subtypeL).comp Q₂ =
      ContinuousLinearMap.id ℝ _)
    (B : ℝ) :
    ∃ δ > 0, ∃ R₀ C : ℝ, ∀ R ≥ R₀, ∀ M' : ℝ × ℝ → V × V × V →L[ℝ] W,
      MemLp M' ∞ (ConformalSobolev.areaMeasure thricePuncturedSphereReal cylindricalWeight) →
      (∀ᵐ z ∂(ConformalSobolev.areaMeasure thricePuncturedSphereReal cylindricalWeight),
        ‖M' z‖ ≤ B) →
      (∀ᵐ z ∂(ConformalSobolev.areaMeasure thricePuncturedSphereReal cylindricalWeight),
        (positiveEndCoord q z).1 < R → ‖M' z - M z‖ ≤ δ) →
      (∀ᵐ ζ ∂stripMeasure, R ≤ ζ.1 →
        ‖(M' (positiveEndChart q ζ)).comp
            ((positiveEndBandChart q).areaTransferCoeff p cylindricalWeight (fun _ ↦ 1) ζ) -
          N (ζ.1 - 2 * R, ζ.2)‖ ≤ δ) →
      ∃ Q : Lp W p (ConformalSobolev.areaMeasure thricePuncturedSphereReal cylindricalWeight) →L[ℝ]
          ConformalSobolev.W1p V thricePuncturedSphereReal cylindricalWeight p,
        ((jetOperator p
          (ConformalSobolev.areaMeasure thricePuncturedSphereReal cylindricalWeight) M').comp
            (ConformalSobolev.W1p V thricePuncturedSphereReal cylindricalWeight p).subtypeL).comp
              Q = ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ C := by
  obtain ⟨τ, -, hτ⟩ := exists_forall_norm_transferCoeff_endCutoff_le (V := V) q
  have ha := (positiveEndBandChart q).isLpScale_areaScale isWeight_cylindricalWeight
    (zero_lt_one.trans_le Fact.out).ne' hpt
  simpa only [positiveEndBandChart_chart, positiveEndBandChart_bandCoord, endBandCoord_apply] using
    ha.exists_forall_ge_exists_rightInverse_jetOperator_endGluing (Tr := farEndTransferW1p q hp hpt)
    (fun x ↦ by rw [coe_farEndTransferW1p, ConformalBandChart.areaTransfer_apply,
      ConformalBandChart.areaLpEquiv_def])
    (memLp_areaTransferCoeff_endCutoff q hp le_rfl)
    (fun ζ ↦ (norm_areaTransferCoeff_positiveEndBandChart_le q hp _ ζ).trans (hτ 1 le_rfl ζ))
    (fun _ hζ ↦ areaTransferCoeff_endCutoff_of_add_one_le hζ) hM hN
    (by simpa only [positiveEndBandChart_chart] using hMG) hNG hQ₁ hQ₂ B

end TauCeti.Floer
