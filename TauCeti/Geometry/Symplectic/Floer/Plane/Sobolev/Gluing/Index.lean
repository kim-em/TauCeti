/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Conformal.BandChart.Gluing.Index
public import TauCeti.Geometry.Symplectic.Floer.Plane.Sobolev.Transfer
import scripts.DocRoles

set_option doc.verso true

/-!
# The index of a cylinder operator glued into the end of a PSS-plane operator

At the ends of the unit families of the pair-of-pants product and at the long-neck end of the
comparison family of multiplicative PSS, a PSS plane breaks off a Floer cylinder at its end. This
file proves that the Fredholm index of the linearized operators is additive under this degeneration:
gluing the operator of a cylinder into the end of the operator of a plane along a long neck adds the
indices. So the index of the linearized operator along a PSS plane with any asymptotic orbit follows
from one reference computation, such as the quadratic model plane
({name (scope := "TauCeti.Geometry.Symplectic.Floer.Plane.Index")}`TauCeti.SymplecticForm.index_floerConformalSobolevOperator_positive_div_two_mul_norm_sq`),
and the indices of cylinders.

The setting is that of {module -checked}`TauCeti.Geometry.Symplectic.Floer.Plane.Sobolev.Gluing`.
The operator $`D` of the plane acts from $`W^{1,2}(\mathbb{C}, V)` to $`L^2(\mathbb{C}, W)` through
an essentially bounded coefficient field $`M` on the conformal jets of the cylindrical weight
{name}`TauCeti.Floer.PSSPlane.cylindricalWeight`, and the operator $`D_N` of the cylinder
$`\mathbb{R} \times S^1` from $`W^{1,2}` to $`L^2` through an essentially bounded coefficient field
$`N`. Their ends match: read along the end lift $`\varphi(s, t) = \exp(2\pi (s + i t))`, the
coefficient field of $`D` converges to $`G(t)` as $`s \to +\infty`, and $`N(s, t)` converges to
$`G(t)` as $`s \to -\infty`, uniformly in $`t`. A first-order operator $`D'` on the plane is _glued
along the neck $`R`_ when its coefficient field is close to $`M` below the height
$`\log \|w\| / 2\pi = R` (the first end coordinate {name}`TauCeti.Floer.PSSPlane.endLiftCoord`) and,
read along $`\varphi`, to the translated cylinder field $`N(s - 2R, t)` beyond it. All four results
below are the instances, for the end lift as a band chart of the plane
({name}`TauCeti.Floer.PSSPlane.endLiftBandChart`) and the far-end transfer
{name}`TauCeti.Floer.PSSPlane.farEndTransfer`, of the results of
{module}`TauCeti.Analysis.Sobolev.Conformal.BandChart.Gluing.Index` for any domain with a band
chart.

* *Stabilizers.* If $`D` and $`D_N` are Fredholm, they have finite-dimensional stabilizers $`S_1`
  and $`S_2`, topological complements of their ranges, whose sections vanish beyond a common height
  on the plane and for $`s < -T` on the cylinder; with these, the stabilized glued operators
  $`(\xi, \sigma_1, \sigma_2) \mapsto D' \xi + j_R (\sigma_1, \sigma_2)` have right inverses bounded
  independently of the neck
  ({forward (full := TauCeti.Floer.PSSPlane.exists_forall_ge_exists_rightInverse_coprod_jetOperator_endGluing_of_isFredholm)}`exists_forall_ge_exists_rightInverse_coprod_jetOperator_endGluing_of_isFredholm`,
  in the namespace {name}`TauCeti.Floer.PSSPlane`). The stabilizer of the plane vanishes where the
  height exceeds a bound, by the general
  {name (scope := "TauCeti.Analysis.Fredholm.VanishingStabilizer")}`ContinuousLinearMap.IsFredholm.exists_isTopCompl_forall_ae_eq_zero_of_measurable`
  applied to the height of the band chart.
* *Kernels.* For stabilizers vanishing in this way whose stabilized operators are onto with
  finite-dimensional kernels $`E_1` and $`E_2`, the kernel $`E'` of the stabilized glued operator
  has dimension $`\dim E_1 + \dim E_2` for long necks
  ({forward}`TauCeti.Floer.PSSPlane.exists_forall_ge_finiteDimensional_and_finrank_ker_endGluing_eq`):
  this combines the upper bound from cutting
  ({name (scope := "TauCeti.Geometry.Symplectic.Floer.Plane.Sobolev.Gluing.Cut")}`TauCeti.Floer.PSSPlane.exists_forall_ge_finiteDimensional_and_finrank_ker_endGluing_le`)
  with the lower bound from pregluing
  ({name (scope := "TauCeti.Geometry.Symplectic.Floer.Plane.Sobolev.Gluing.Kernel")}`TauCeti.Floer.PSSPlane.exists_forall_ge_finrank_add_finrank_le_finrank_ker_endGluing`).
  Hence the gluing map $`E_1 \times E_2 \to E'` ({name}`TauCeti.ConformalBandChart.endGluingKerMap`)
  along any uniformly bounded right inverse is a linear isomorphism
  ({forward}`TauCeti.Floer.PSSPlane.exists_forall_ge_forall_endGluingKerMap_bijective`). When $`D`
  and $`D_N` are onto with finite-dimensional kernels, the kernel of $`D'` itself is a copy of
  $`\ker D \times \ker D_N`, through the pregluing followed by the projection
  $`p \mapsto p - Q (D' p)` along any uniformly bounded right inverse $`Q` of $`D'`
  ({forward}`TauCeti.Floer.PSSPlane.exists_forall_ge_forall_projKerOfRightInverse_endPreglue_bijective`).
* *The index.* If $`D` and $`D_N` are Fredholm, every operator $`D'` glued along a long neck is
  Fredholm with $`\operatorname{ind}(D') = \operatorname{ind}(D) + \operatorname{ind}(D_N)`
  ({forward}`TauCeti.Floer.PSSPlane.exists_forall_ge_isFredholm_and_index_jetOperator_endGluing_eq`).
  The index is read off as $`\operatorname{ind} = \dim E - \dim \Lambda` from a surjective
  stabilization by a space $`\Lambda` of parameters
  ({name (scope := "TauCeti.Analysis.Fredholm.Stabilization")}`ContinuousLinearMap.isFredholm_and_index_eq_add_of_surjective_coprod`),
  with $`\Lambda = S_1 \times S_2` for the glued operator.

This is the analogue, for a cylinder glued into the end of a PSS plane, of the additivity of the
index for a cylinder glued into an end of the pair of pants
({name (scope := "TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Gluing.Index")}`TauCeti.Floer.exists_forall_ge_isFredholm_and_index_jetOperator_endGluing_eq`).

## Main results

* {forward (full := TauCeti.Floer.PSSPlane.exists_forall_ge_exists_rightInverse_coprod_jetOperator_endGluing_of_isFredholm)}`exists_forall_ge_exists_rightInverse_coprod_jetOperator_endGluing_of_isFredholm`,
  in the namespace {name}`TauCeti.Floer.PSSPlane`: Fredholm pieces have stabilizers of bounded
  support that stabilize every glued operator, with right inverses bounded independently of the
  neck.
* {forward}`TauCeti.Floer.PSSPlane.exists_forall_ge_finiteDimensional_and_finrank_ker_endGluing_eq`:
  for long necks the kernel of the stabilized glued operator has dimension $`\dim E_1 + \dim E_2`.
* {forward}`TauCeti.Floer.PSSPlane.exists_forall_ge_forall_endGluingKerMap_bijective`: for long
  necks the gluing map of the stabilized kernels along a uniformly bounded right inverse is
  bijective.
* {forward}`TauCeti.Floer.PSSPlane.exists_forall_ge_forall_projKerOfRightInverse_endPreglue_bijective`:
  the same without stabilizers, for operators that are onto.
* {forward}`TauCeti.Floer.PSSPlane.exists_forall_ge_isFredholm_and_index_jetOperator_endGluing_eq`:
  an operator glued from Fredholm pieces along a long neck is Fredholm, of index
  $`\operatorname{ind}(D) + \operatorname{ind}(D_N)`.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in _Contact and symplectic geometry_, Publ. Newton Inst. 8 (1996), 171–200, on the
  gluing of Floer cylinders to the ends of the PSS planes.
* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, 2nd ed., Section 3.1
  (stabilizing a Fredholm operator) and Chapter 10 (linear gluing, and the kernel of the glued
  operator through pregluing and cutting).
-/

public section

noncomputable section

open Set Function Filter MeasureTheory Module
open TauCeti.Complex (realChart)
open scoped ENNReal Topology

namespace TauCeti.Floer.PSSPlane

open StripSobolev

variable {V W S₁ S₂ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup S₁] [NormedSpace ℝ S₁] [NormedAddCommGroup S₂] [NormedSpace ℝ S₂]

/-- *The kernel of an operator glued into the end of a PSS plane.* Let $`D` be a first-order
operator on the plane, realized from $`W^{1,2}(\mathbb{C}, V)` to $`L^2(\mathbb{C}, W)` through an
essentially bounded coefficient field {lean}`M` on the conformal jets of the cylindrical weight, and
let $`D_N` be a first-order operator on the cylinder $`\mathbb{R} \times S^1` with an essentially
bounded coefficient field {lean}`N`. Suppose that their ends match: read along the end lift
$`\varphi(s, t) = \exp(2\pi (s + i t))`, the coefficient field of $`D` converges to $`G(t)` as
$`s \to +\infty`, and $`N(s, t)` converges to $`G(t)` as $`s \to -\infty`, uniformly in $`t`. Let
$`\iota_1 : S_1 \to L^2(\mathbb{C})` and $`\iota_2 : S_2 \to L^2` be bounded linear maps, the
sections $`\iota_1 \sigma_1` vanishing beyond the height $`\log \|w\| / 2\pi = T` and the sections
$`\iota_2 \sigma_2` for $`s < -T`, such that the stabilized operators
$`(\xi, \sigma) \mapsto D \xi + \iota_1 \sigma` and
$`(\xi, \sigma) \mapsto D_N \xi + \iota_2 \sigma` have bounded linear right inverses and
finite-dimensional kernels $`E_1` and $`E_2`.

Then for every bound {lean}`B` there are $`\delta > 0` and $`R_0` such that for every $`R \ge R_0`
and every first-order operator $`D'` on the plane whose coefficient field $`M'` is bounded by
{lean}`B`, is within $`\delta` of {lean}`M` where the height is below $`R`, and, read along
$`\varphi`, is within $`\delta` of the translate $`N(s - 2R, t)` where $`s \ge R`, almost
everywhere, the kernel $`E'` of the stabilized operator
$`(\xi, \sigma_1, \sigma_2) \mapsto D' \xi + j_R (\sigma_1, \sigma_2)`
({name}`TauCeti.ConformalBandChart.endGluedStabilizer`) is finite-dimensional, with
$`\dim E' = \dim E_1 + \dim E_2`. -/
theorem exists_forall_ge_finiteDimensional_and_finrank_ker_endGluing_eq
    {M : ℝ × ℝ → V × V × V →L[ℝ] W} (hM : MemLp M ∞ (volume.restrict (univ : Set (ℝ × ℝ))))
    {N : ℝ × ℝ → V × V × V →L[ℝ] W} (hN : MemLp N ∞ stripMeasure)
    {G : ℝ → V × V × V →L[ℝ] W}
    (hMG : TendstoUniformlyOn (fun s t ↦ (M (realChart positive.cylindricalEndLift (s, t))).comp
      (endLiftBandChart.transferCoeff cylindricalWeight (fun _ ↦ 1) (s, t))) G atTop (Icc 0 1))
    (hNG : TendstoUniformlyOn (Function.curry N) G atBot (Icc 0 1))
    {ι₁ : S₁ →L[ℝ] Lp W 2 (volume.restrict (univ : Set (ℝ × ℝ)))}
    {ι₂ : S₂ →L[ℝ] Lp W 2 stripMeasure} {T : ℝ}
    (hι₁ : ∀ σ, ∀ᵐ z ∂(volume.restrict (univ : Set (ℝ × ℝ))),
      T < (endLiftCoord z).1 → ι₁ σ z = 0)
    (hι₂ : ∀ σ, ∀ᵐ ζ ∂stripMeasure, ζ.1 < -T → ι₂ σ ζ = 0)
    {Q₁ : Lp W 2 (volume.restrict (univ : Set (ℝ × ℝ))) →L[ℝ]
      ConformalSobolev.H1 V univ cylindricalWeight × S₁}
    (hQ₁ : (((jetOperator 2 (volume.restrict (univ : Set (ℝ × ℝ))) M).comp
      (ConformalSobolev.H1 V univ cylindricalWeight).subtypeL).coprod ι₁).comp Q₁ =
        ContinuousLinearMap.id ℝ _)
    {Q₂ : Lp W 2 stripMeasure →L[ℝ] CylinderSobolev.H1 V × S₂}
    (hQ₂ : (((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).coprod ι₂).comp
      Q₂ = ContinuousLinearMap.id ℝ _)
    [FiniteDimensional ℝ (((jetOperator 2 (volume.restrict (univ : Set (ℝ × ℝ))) M).comp
      (ConformalSobolev.H1 V univ cylindricalWeight).subtypeL).coprod ι₁).ker]
    [FiniteDimensional ℝ (((jetOperator 2 stripMeasure N).comp
      (CylinderSobolev.H1 V).subtypeL).coprod ι₂).ker]
    (B : ℝ) :
    ∃ δ > 0, ∃ R₀ : ℝ, ∀ R ≥ R₀, ∀ M' : ℝ × ℝ → V × V × V →L[ℝ] W,
      MemLp M' ∞ (volume.restrict (univ : Set (ℝ × ℝ))) →
      (∀ᵐ z ∂(volume.restrict (univ : Set (ℝ × ℝ))), ‖M' z‖ ≤ B) →
      (∀ᵐ z ∂(volume.restrict (univ : Set (ℝ × ℝ))),
        (endLiftCoord z).1 < R → ‖M' z - M z‖ ≤ δ) →
      (∀ᵐ ζ ∂stripMeasure, R ≤ ζ.1 →
        ‖(M' (realChart positive.cylindricalEndLift ζ)).comp
            (endLiftBandChart.transferCoeff cylindricalWeight (fun _ ↦ 1) ζ) -
          N (ζ.1 - 2 * R, ζ.2)‖ ≤ δ) →
      FiniteDimensional ℝ (((jetOperator 2 (volume.restrict (univ : Set (ℝ × ℝ))) M').comp
        (ConformalSobolev.H1 V univ cylindricalWeight).subtypeL).coprod
          (endLiftBandChart.endGluedStabilizer ι₁ ι₂ R)).ker ∧
      finrank ℝ (((jetOperator 2 (volume.restrict (univ : Set (ℝ × ℝ))) M').comp
        (ConformalSobolev.H1 V univ cylindricalWeight).subtypeL).coprod
          (endLiftBandChart.endGluedStabilizer ι₁ ι₂ R)).ker =
        finrank ℝ (((jetOperator 2 (volume.restrict (univ : Set (ℝ × ℝ))) M).comp
          (ConformalSobolev.H1 V univ cylindricalWeight).subtypeL).coprod ι₁).ker +
          finrank ℝ (((jetOperator 2 stripMeasure N).comp
            (CylinderSobolev.H1 V).subtypeL).coprod ι₂).ker := by
  obtain ⟨τ, -, hτ⟩ := exists_forall_norm_transferCoeff_endCutoff_le (V := V)
  simpa only [endLiftBandChart_chart, endLiftBandChart_bandCoord, endBandCoord_apply] using
    endLiftBandChart.exists_forall_ge_finiteDimensional_and_finrank_ker_endGluing_eq
      continuous_cylindricalWeight.measurable contDiff_endLiftBandChart_chart
      (fun K _ hK ↦ exists_forall_le_fst_endLiftBandChart_chart_notMem K hK)
      coe_farEndTransfer (memLp_transferCoeff_endCutoff 1) (hτ 1)
      (fun _ hζ ↦ transferCoeff_endCutoff_of_add_one_le hζ)
      (fun _ hζ ↦ one_le_endLiftBandChart_scale_mul_sqrt_cylindricalWeight (by linarith)) hM hN
      (by simpa only [endLiftBandChart_chart] using hMG) hNG
      (by simpa only [endLiftBandChart_bandCoord, endBandCoord_apply] using hι₁) hι₂ hQ₁ hQ₂ B

/-- *The gluing isomorphism of the stabilized kernels at the end of a PSS plane.* Under the
hypotheses of
{name}`TauCeti.Floer.PSSPlane.exists_forall_ge_finiteDimensional_and_finrank_ker_endGluing_eq`, for
every bound {lean}`B` and every bound {lean}`C` there are $`\delta > 0` and $`R_0` such that for
every $`R \ge R_0` and every operator $`D'` glued along the neck $`R` as there, with coefficient
field bounded by {lean}`B`, the gluing map $`E_1 \times E_2 \to E'`
({name}`TauCeti.ConformalBandChart.endGluingKerMap`) along the far-end transfer
{name}`TauCeti.Floer.PSSPlane.farEndTransfer`, which preglues and corrects along the range of a
right inverse $`Q` of $`(\xi, \sigma_1, \sigma_2) \mapsto D' \xi + j_R (\sigma_1, \sigma_2)`, is a
linear isomorphism whenever $`\|Q\| \le C`. Right inverses bounded independently of $`R` exist
({name (scope := "TauCeti.Geometry.Symplectic.Floer.Plane.Sobolev.Gluing")}`TauCeti.Floer.PSSPlane.exists_forall_ge_exists_rightInverse_coprod_jetOperator_endGluing`).
-/
theorem exists_forall_ge_forall_endGluingKerMap_bijective
    {M : ℝ × ℝ → V × V × V →L[ℝ] W} (hM : MemLp M ∞ (volume.restrict (univ : Set (ℝ × ℝ))))
    {N : ℝ × ℝ → V × V × V →L[ℝ] W} (hN : MemLp N ∞ stripMeasure)
    {G : ℝ → V × V × V →L[ℝ] W}
    (hMG : TendstoUniformlyOn (fun s t ↦ (M (realChart positive.cylindricalEndLift (s, t))).comp
      (endLiftBandChart.transferCoeff cylindricalWeight (fun _ ↦ 1) (s, t))) G atTop (Icc 0 1))
    (hNG : TendstoUniformlyOn (Function.curry N) G atBot (Icc 0 1))
    {ι₁ : S₁ →L[ℝ] Lp W 2 (volume.restrict (univ : Set (ℝ × ℝ)))}
    {ι₂ : S₂ →L[ℝ] Lp W 2 stripMeasure} {T : ℝ}
    (hι₁ : ∀ σ, ∀ᵐ z ∂(volume.restrict (univ : Set (ℝ × ℝ))),
      T < (endLiftCoord z).1 → ι₁ σ z = 0)
    (hι₂ : ∀ σ, ∀ᵐ ζ ∂stripMeasure, ζ.1 < -T → ι₂ σ ζ = 0)
    {Q₁ : Lp W 2 (volume.restrict (univ : Set (ℝ × ℝ))) →L[ℝ]
      ConformalSobolev.H1 V univ cylindricalWeight × S₁}
    (hQ₁ : (((jetOperator 2 (volume.restrict (univ : Set (ℝ × ℝ))) M).comp
      (ConformalSobolev.H1 V univ cylindricalWeight).subtypeL).coprod ι₁).comp Q₁ =
        ContinuousLinearMap.id ℝ _)
    {Q₂ : Lp W 2 stripMeasure →L[ℝ] CylinderSobolev.H1 V × S₂}
    (hQ₂ : (((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).coprod ι₂).comp
      Q₂ = ContinuousLinearMap.id ℝ _)
    [FiniteDimensional ℝ (((jetOperator 2 (volume.restrict (univ : Set (ℝ × ℝ))) M).comp
      (ConformalSobolev.H1 V univ cylindricalWeight).subtypeL).coprod ι₁).ker]
    [FiniteDimensional ℝ (((jetOperator 2 stripMeasure N).comp
      (CylinderSobolev.H1 V).subtypeL).coprod ι₂).ker]
    (B C : ℝ) :
    ∃ δ > 0, ∃ R₀ : ℝ, ∀ R ≥ R₀, ∀ M' : ℝ × ℝ → V × V × V →L[ℝ] W,
      MemLp M' ∞ (volume.restrict (univ : Set (ℝ × ℝ))) →
      (∀ᵐ z ∂(volume.restrict (univ : Set (ℝ × ℝ))), ‖M' z‖ ≤ B) →
      (∀ᵐ z ∂(volume.restrict (univ : Set (ℝ × ℝ))),
        (endLiftCoord z).1 < R → ‖M' z - M z‖ ≤ δ) →
      (∀ᵐ ζ ∂stripMeasure, R ≤ ζ.1 →
        ‖(M' (realChart positive.cylindricalEndLift ζ)).comp
            (endLiftBandChart.transferCoeff cylindricalWeight (fun _ ↦ 1) ζ) -
          N (ζ.1 - 2 * R, ζ.2)‖ ≤ δ) →
      ∀ (Q : Lp W 2 (volume.restrict (univ : Set (ℝ × ℝ))) →L[ℝ]
          ConformalSobolev.H1 V univ cylindricalWeight × (S₁ × S₂))
        (hQ : Function.RightInverse Q (((jetOperator 2 (volume.restrict (univ : Set (ℝ × ℝ)))
          M').comp (ConformalSobolev.H1 V univ cylindricalWeight).subtypeL).coprod
            (endLiftBandChart.endGluedStabilizer ι₁ ι₂ R))),
        ‖Q‖ ≤ C → Function.Bijective (endLiftBandChart.endGluingKerMap farEndTransfer M N hQ) := by
  obtain ⟨τ, -, hτ⟩ := exists_forall_norm_transferCoeff_endCutoff_le (V := V)
  simpa only [endLiftBandChart_chart, endLiftBandChart_bandCoord, endBandCoord_apply] using
    endLiftBandChart.exists_forall_ge_forall_endGluingKerMap_bijective
      continuous_cylindricalWeight.measurable contDiff_endLiftBandChart_chart
      (fun K _ hK ↦ exists_forall_le_fst_endLiftBandChart_chart_notMem K hK)
      coe_farEndTransfer (memLp_transferCoeff_endCutoff 1) (hτ 1)
      (fun _ hζ ↦ transferCoeff_endCutoff_of_add_one_le hζ)
      (fun _ hζ ↦ one_le_endLiftBandChart_scale_mul_sqrt_cylindricalWeight (by linarith)) hM hN
      (by simpa only [endLiftBandChart_chart] using hMG) hNG
      (by simpa only [endLiftBandChart_bandCoord, endBandCoord_apply] using hι₁) hι₂ hQ₁ hQ₂ B C

/-- *The gluing isomorphism of the kernels at the end of a PSS plane, without stabilizers.* Let $`D`
and $`D_N` be as in
{name}`TauCeti.Floer.PSSPlane.exists_forall_ge_forall_endGluingKerMap_bijective`, onto with right
inverses {lean}`Q₁` and {lean}`Q₂` and with finite-dimensional kernels, as for regular pieces. Then
for every bound {lean}`B` and every bound {lean}`C` there are $`\delta > 0` and $`R_0` such that for
every $`R \ge R_0`, every operator $`D'` glued along the neck $`R` as there, with coefficient field
bounded by {lean}`B`, and every right inverse $`Q` of $`D'` with $`\|Q\| \le C`, the map sending
$`(\xi_1, \xi_2) \in \ker D \times \ker D_N` to $`p - Q(D'(p))`, for the pregluing
$`p = \xi_1 + \operatorname{transfer}(\beta_R \xi_2(\cdot - 2R, \cdot))`
({name}`TauCeti.ConformalBandChart.endPreglue` along the far-end transfer
{name}`TauCeti.Floer.PSSPlane.farEndTransfer`, with the zero stabilizers on {name}`Unit`), is a
bijection onto $`\ker D'`. -/
theorem exists_forall_ge_forall_projKerOfRightInverse_endPreglue_bijective
    {M : ℝ × ℝ → V × V × V →L[ℝ] W} (hM : MemLp M ∞ (volume.restrict (univ : Set (ℝ × ℝ))))
    {N : ℝ × ℝ → V × V × V →L[ℝ] W} (hN : MemLp N ∞ stripMeasure)
    {G : ℝ → V × V × V →L[ℝ] W}
    (hMG : TendstoUniformlyOn (fun s t ↦ (M (realChart positive.cylindricalEndLift (s, t))).comp
      (endLiftBandChart.transferCoeff cylindricalWeight (fun _ ↦ 1) (s, t))) G atTop (Icc 0 1))
    (hNG : TendstoUniformlyOn (Function.curry N) G atBot (Icc 0 1))
    {Q₁ : Lp W 2 (volume.restrict (univ : Set (ℝ × ℝ))) →L[ℝ]
      ConformalSobolev.H1 V univ cylindricalWeight}
    (hQ₁ : ((jetOperator 2 (volume.restrict (univ : Set (ℝ × ℝ))) M).comp
      (ConformalSobolev.H1 V univ cylindricalWeight).subtypeL).comp Q₁ =
        ContinuousLinearMap.id ℝ _)
    {Q₂ : Lp W 2 stripMeasure →L[ℝ] CylinderSobolev.H1 V}
    (hQ₂ : ((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).comp Q₂ =
      ContinuousLinearMap.id ℝ _)
    [FiniteDimensional ℝ ((jetOperator 2 (volume.restrict (univ : Set (ℝ × ℝ))) M).comp
      (ConformalSobolev.H1 V univ cylindricalWeight).subtypeL).ker]
    [FiniteDimensional ℝ ((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).ker]
    (B C : ℝ) :
    ∃ δ > 0, ∃ R₀ : ℝ, ∀ R ≥ R₀, ∀ M' : ℝ × ℝ → V × V × V →L[ℝ] W,
      MemLp M' ∞ (volume.restrict (univ : Set (ℝ × ℝ))) →
      (∀ᵐ z ∂(volume.restrict (univ : Set (ℝ × ℝ))), ‖M' z‖ ≤ B) →
      (∀ᵐ z ∂(volume.restrict (univ : Set (ℝ × ℝ))),
        (endLiftCoord z).1 < R → ‖M' z - M z‖ ≤ δ) →
      (∀ᵐ ζ ∂stripMeasure, R ≤ ζ.1 →
        ‖(M' (realChart positive.cylindricalEndLift ζ)).comp
            (endLiftBandChart.transferCoeff cylindricalWeight (fun _ ↦ 1) ζ) -
          N (ζ.1 - 2 * R, ζ.2)‖ ≤ δ) →
      ∀ (Q : Lp W 2 (volume.restrict (univ : Set (ℝ × ℝ))) →L[ℝ]
          ConformalSobolev.H1 V univ cylindricalWeight)
        (hQ : Function.RightInverse Q
          ((jetOperator 2 (volume.restrict (univ : Set (ℝ × ℝ))) M').comp
            (ConformalSobolev.H1 V univ cylindricalWeight).subtypeL)),
        ‖Q‖ ≤ C →
        Function.Bijective fun k :
            ((jetOperator 2 (volume.restrict (univ : Set (ℝ × ℝ))) M).comp
              (ConformalSobolev.H1 V univ cylindricalWeight).subtypeL).ker ×
            ((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).ker ↦
          ((jetOperator 2 (volume.restrict (univ : Set (ℝ × ℝ))) M').comp
            (ConformalSobolev.H1 V univ cylindricalWeight).subtypeL).projKerOfRightInverse Q hQ
              (ConformalBandChart.endPreglue (S₁ := Unit) (S₂ := Unit) farEndTransfer R
                (((k.1 : _), ()), ((k.2 : _), ()))).1 := by
  obtain ⟨τ, -, hτ⟩ := exists_forall_norm_transferCoeff_endCutoff_le (V := V)
  simpa only [endLiftBandChart_chart, endLiftBandChart_bandCoord, endBandCoord_apply] using
    endLiftBandChart.exists_forall_ge_forall_projKerOfRightInverse_endPreglue_bijective
      continuous_cylindricalWeight.measurable contDiff_endLiftBandChart_chart
      (fun K _ hK ↦ exists_forall_le_fst_endLiftBandChart_chart_notMem K hK)
      coe_farEndTransfer (memLp_transferCoeff_endCutoff 1) (hτ 1)
      (fun _ hζ ↦ transferCoeff_endCutoff_of_add_one_le hζ)
      (fun _ hζ ↦ one_le_endLiftBandChart_scale_mul_sqrt_cylindricalWeight (by linarith)) hM hN
      (by simpa only [endLiftBandChart_chart] using hMG) hNG hQ₁ hQ₂ B C

variable [CompleteSpace V]

/-- *Gluing Fredholm pieces into the end of a PSS plane.* Let $`D` be a first-order operator on the
plane, realized from $`W^{1,2}(\mathbb{C}, V)` to $`L^2(\mathbb{C}, W)` through an essentially
bounded coefficient field {lean}`M` on the conformal jets of the cylindrical weight, and let $`D_N`
be a first-order operator on the cylinder $`\mathbb{R} \times S^1` with an essentially bounded
coefficient field {lean}`N`, from $`W^{1,2}` to $`L^2`. Suppose that their ends match: read along
the end lift $`\varphi(s, t) = \exp(2\pi (s + i t))`, the coefficient field of $`D` converges to
$`G(t)` as $`s \to +\infty`, and $`N(s, t)` converges to $`G(t)` as $`s \to -\infty`, uniformly in
$`t`. Suppose that $`D` and $`D_N` are Fredholm.

Then there are finite-dimensional stabilizers $`S_1` and $`S_2`, topological complements of the
ranges of $`D` and $`D_N`, and a height $`T`, such that the sections of $`S_1` vanish beyond the
height $`\log \|w\| / 2\pi = T`, those of $`S_2` vanish for $`s < -T`, and the stabilized operators
$`(\xi, \sigma) \mapsto D \xi + \sigma` and $`(\xi, \sigma) \mapsto D_N \xi + \sigma` have bounded
linear right inverses $`Q_1` and $`Q_2`. With these stabilizers, for every bound $`B` there are
$`\delta > 0`, $`R_0` and $`C` such that for every $`R \ge R_0` and every first-order operator $`D'`
on the plane whose coefficient field $`M'` is bounded by $`B`, is within $`\delta` of {lean}`M`
where the height is below $`R`, and, read along $`\varphi`, is within $`\delta` of the translate
$`N(s - 2R, t)` where $`s \ge R`, almost everywhere, the stabilized operator
$`(\xi, \sigma_1, \sigma_2) \mapsto D' \xi + j_R (\sigma_1, \sigma_2)` with the glued stabilizer
$`j_R (\sigma_1, \sigma_2) = \sigma_1 + \sigma_2(\cdot - 2R, \cdot)`
({name}`TauCeti.ConformalBandChart.endGluedStabilizer`) has a bounded linear right inverse of norm
at most $`C`. No surjectivity of the pieces is assumed. -/
theorem exists_forall_ge_exists_rightInverse_coprod_jetOperator_endGluing_of_isFredholm
    {M : ℝ × ℝ → V × V × V →L[ℝ] W} (hM : MemLp M ∞ (volume.restrict (univ : Set (ℝ × ℝ))))
    {N : ℝ × ℝ → V × V × V →L[ℝ] W} (hN : MemLp N ∞ stripMeasure)
    {G : ℝ → V × V × V →L[ℝ] W}
    (hMG : TendstoUniformlyOn (fun s t ↦ (M (realChart positive.cylindricalEndLift (s, t))).comp
      (endLiftBandChart.transferCoeff cylindricalWeight (fun _ ↦ 1) (s, t))) G atTop (Icc 0 1))
    (hNG : TendstoUniformlyOn (Function.curry N) G atBot (Icc 0 1))
    (hD : ((jetOperator 2 (volume.restrict (univ : Set (ℝ × ℝ))) M).comp
      (ConformalSobolev.H1 V univ cylindricalWeight).subtypeL).IsFredholm)
    (hDN : ((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).IsFredholm) :
    ∃ (S₁ : Submodule ℝ (Lp W 2 (volume.restrict (univ : Set (ℝ × ℝ)))))
      (S₂ : Submodule ℝ (Lp W 2 stripMeasure)),
      S₁.IsTopCompl ((jetOperator 2 (volume.restrict (univ : Set (ℝ × ℝ))) M).comp
        (ConformalSobolev.H1 V univ cylindricalWeight).subtypeL).range ∧
      S₂.IsTopCompl ((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).range ∧
      FiniteDimensional ℝ S₁ ∧ FiniteDimensional ℝ S₂ ∧
      ∃ T : ℝ, (∀ σ, ∀ᵐ z ∂(volume.restrict (univ : Set (ℝ × ℝ))),
          T < (endLiftCoord z).1 → S₁.subtypeL σ z = 0) ∧
        (∀ σ, ∀ᵐ ζ ∂stripMeasure, ζ.1 < -T → S₂.subtypeL σ ζ = 0) ∧
      ∃ (Q₁ : Lp W 2 (volume.restrict (univ : Set (ℝ × ℝ))) →L[ℝ]
          ConformalSobolev.H1 V univ cylindricalWeight × S₁)
        (Q₂ : Lp W 2 stripMeasure →L[ℝ] CylinderSobolev.H1 V × S₂),
        (((jetOperator 2 (volume.restrict (univ : Set (ℝ × ℝ))) M).comp
          (ConformalSobolev.H1 V univ cylindricalWeight).subtypeL).coprod S₁.subtypeL).comp Q₁ =
            ContinuousLinearMap.id ℝ _ ∧
        (((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).coprod
          S₂.subtypeL).comp Q₂ = ContinuousLinearMap.id ℝ _ ∧
        ∀ B : ℝ, ∃ δ > 0, ∃ R₀ C : ℝ, ∀ R ≥ R₀, ∀ M' : ℝ × ℝ → V × V × V →L[ℝ] W,
          MemLp M' ∞ (volume.restrict (univ : Set (ℝ × ℝ))) →
          (∀ᵐ z ∂(volume.restrict (univ : Set (ℝ × ℝ))), ‖M' z‖ ≤ B) →
          (∀ᵐ z ∂(volume.restrict (univ : Set (ℝ × ℝ))),
            (endLiftCoord z).1 < R → ‖M' z - M z‖ ≤ δ) →
          (∀ᵐ ζ ∂stripMeasure, R ≤ ζ.1 →
            ‖(M' (realChart positive.cylindricalEndLift ζ)).comp
                (endLiftBandChart.transferCoeff cylindricalWeight (fun _ ↦ 1) ζ) -
              N (ζ.1 - 2 * R, ζ.2)‖ ≤ δ) →
          ∃ Q : Lp W 2 (volume.restrict (univ : Set (ℝ × ℝ))) →L[ℝ]
              ConformalSobolev.H1 V univ cylindricalWeight × (S₁ × S₂),
            (((jetOperator 2 (volume.restrict (univ : Set (ℝ × ℝ))) M').comp
              (ConformalSobolev.H1 V univ cylindricalWeight).subtypeL).coprod
                (endLiftBandChart.endGluedStabilizer S₁.subtypeL S₂.subtypeL R)).comp Q =
              ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ C := by
  obtain ⟨τ, -, hτ⟩ := exists_forall_norm_transferCoeff_endCutoff_le (V := V)
  simpa only [endLiftBandChart_chart, endLiftBandChart_bandCoord, endBandCoord_apply] using
    endLiftBandChart.exists_forall_ge_exists_rightInverse_coprod_jetOperator_endGluing_of_isFredholm
      coe_farEndTransfer (memLp_transferCoeff_endCutoff 1) (hτ 1)
      (fun _ hζ ↦ transferCoeff_endCutoff_of_add_one_le hζ)
      hM hN (by simpa only [endLiftBandChart_chart] using hMG) hNG hD hDN

/-- *Index additivity for a cylinder glued into the end of a PSS plane.* Let $`D` be a first-order
operator on the plane, from $`W^{1,2}(\mathbb{C}, V)` to $`L^2(\mathbb{C}, W)`, with an essentially
bounded coefficient field {lean}`M` on the conformal jets of the cylindrical weight, and $`D_N` a
first-order operator on the cylinder $`\mathbb{R} \times S^1`, from $`W^{1,2}` to $`L^2`, with an
essentially bounded coefficient field {lean}`N`, whose ends match: read along the end lift
$`\varphi(s, t) = \exp(2\pi (s + i t))`, the coefficient field of $`D` converges to $`G(t)` as
$`s \to +\infty`, and $`N(s, t)` converges to $`G(t)` as $`s \to -\infty`, uniformly in $`t`.
Suppose that $`D` and $`D_N` are Fredholm.

Then for every bound {lean}`B` there are $`\delta > 0` and $`R_0` such that for every $`R \ge R_0`
and every first-order operator $`D'` on the plane whose coefficient field $`M'` is bounded by
{lean}`B`, is within $`\delta` of {lean}`M` where the height $`\log \|w\| / 2\pi` is below $`R`,
and, read along $`\varphi`, is within $`\delta` of the translate $`N(s - 2R, t)` where $`s \ge R`,
almost everywhere, $`D'` is Fredholm and
$`\operatorname{ind}(D') = \operatorname{ind}(D) + \operatorname{ind}(D_N)`. -/
theorem exists_forall_ge_isFredholm_and_index_jetOperator_endGluing_eq
    {M : ℝ × ℝ → V × V × V →L[ℝ] W} (hM : MemLp M ∞ (volume.restrict (univ : Set (ℝ × ℝ))))
    {N : ℝ × ℝ → V × V × V →L[ℝ] W} (hN : MemLp N ∞ stripMeasure)
    {G : ℝ → V × V × V →L[ℝ] W}
    (hMG : TendstoUniformlyOn (fun s t ↦ (M (realChart positive.cylindricalEndLift (s, t))).comp
      (endLiftBandChart.transferCoeff cylindricalWeight (fun _ ↦ 1) (s, t))) G atTop (Icc 0 1))
    (hNG : TendstoUniformlyOn (Function.curry N) G atBot (Icc 0 1))
    (hD : ((jetOperator 2 (volume.restrict (univ : Set (ℝ × ℝ))) M).comp
      (ConformalSobolev.H1 V univ cylindricalWeight).subtypeL).IsFredholm)
    (hDN : ((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).IsFredholm)
    (B : ℝ) :
    ∃ δ > 0, ∃ R₀ : ℝ, ∀ R ≥ R₀, ∀ M' : ℝ × ℝ → V × V × V →L[ℝ] W,
      MemLp M' ∞ (volume.restrict (univ : Set (ℝ × ℝ))) →
      (∀ᵐ z ∂(volume.restrict (univ : Set (ℝ × ℝ))), ‖M' z‖ ≤ B) →
      (∀ᵐ z ∂(volume.restrict (univ : Set (ℝ × ℝ))),
        (endLiftCoord z).1 < R → ‖M' z - M z‖ ≤ δ) →
      (∀ᵐ ζ ∂stripMeasure, R ≤ ζ.1 →
        ‖(M' (realChart positive.cylindricalEndLift ζ)).comp
            (endLiftBandChart.transferCoeff cylindricalWeight (fun _ ↦ 1) ζ) -
          N (ζ.1 - 2 * R, ζ.2)‖ ≤ δ) →
      ((jetOperator 2 (volume.restrict (univ : Set (ℝ × ℝ))) M').comp
        (ConformalSobolev.H1 V univ cylindricalWeight).subtypeL).IsFredholm ∧
      ((jetOperator 2 (volume.restrict (univ : Set (ℝ × ℝ))) M').comp
        (ConformalSobolev.H1 V univ cylindricalWeight).subtypeL).index =
        ((jetOperator 2 (volume.restrict (univ : Set (ℝ × ℝ))) M).comp
          (ConformalSobolev.H1 V univ cylindricalWeight).subtypeL).index +
        ((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).index := by
  obtain ⟨τ, -, hτ⟩ := exists_forall_norm_transferCoeff_endCutoff_le (V := V)
  simpa only [endLiftBandChart_chart, endLiftBandChart_bandCoord, endBandCoord_apply] using
    endLiftBandChart.exists_forall_ge_isFredholm_and_index_jetOperator_endGluing_eq
      continuous_cylindricalWeight.measurable contDiff_endLiftBandChart_chart
      (fun K _ hK ↦ exists_forall_le_fst_endLiftBandChart_chart_notMem K hK)
      coe_farEndTransfer (memLp_transferCoeff_endCutoff 1) (hτ 1)
      (fun _ hζ ↦ transferCoeff_endCutoff_of_add_one_le hζ)
      (fun _ hζ ↦ one_le_endLiftBandChart_scale_mul_sqrt_cylindricalWeight (by linarith)) hM hN
      (by simpa only [endLiftBandChart_chart] using hMG) hNG hD hDN B

end TauCeti.Floer.PSSPlane
