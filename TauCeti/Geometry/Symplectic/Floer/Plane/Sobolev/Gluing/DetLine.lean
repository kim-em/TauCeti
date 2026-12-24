/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Conformal.BandChart.Gluing.DetLine
public import TauCeti.Geometry.Symplectic.Floer.Plane.Sobolev.Transfer
import scripts.DocRoles

set_option doc.verso true

/-!
# The determinant line of a cylinder operator glued into the end of a PSS-plane operator

At the ends of the unit families of the pair-of-pants product and at the long-neck end of the
comparison family of multiplicative PSS, a PSS plane breaks off a Floer cylinder at its end, and
the moduli spaces near the broken configuration are oriented through the determinant lines of the
linearized operators. The orientation of the glued planes must be the product of the orientations
of the pieces, through the isomorphism of determinant lines

$`\det D \otimes \det D_N \simeq \det D'`

of the gluing map of the stabilized kernels, the gluing isomorphism
{name}`TauCeti.ConformalBandChart.endGluingDetLineEquiv` of the end lift
$`\varphi(s, t) = \exp(2\pi (s + i t))` of the plane as a band chart
({name}`TauCeti.Floer.PSSPlane.endLiftBandChart`), along the far-end transfer
{name}`TauCeti.Floer.PSSPlane.farEndTransfer`. This file proves that for long necks the orientation
it transports depends neither on the right inverse
({forward}`TauCeti.Floer.PSSPlane.exists_forall_ge_exists_pos_endGluingDetLineEquiv_apply_eq_smul`)
nor on the stabilizers
({forward (full := TauCeti.Floer.PSSPlane.exists_forall_ge_exists_pos_endGluingDetLineEquiv_apply_eq_smul_of_stabilizers)}`PSSPlane.exists_forall_ge_exists_pos_endGluingDetLineEquiv_apply_eq_smul_of_stabilizers`).

The setting is that of
{module -checked}`TauCeti.Geometry.Symplectic.Floer.Plane.Sobolev.Gluing.Index`, whose bijectivity
of the gluing map for long necks
({name (scope := "TauCeti.Geometry.Symplectic.Floer.Plane.Sobolev.Gluing.Index")}`TauCeti.Floer.PSSPlane.exists_forall_ge_forall_endGluingKerMap_bijective`)
makes the gluing isomorphism defined. Both results are the band-chart results
{name}`TauCeti.ConformalBandChart.exists_forall_ge_exists_pos_endGluingDetLineEquiv_apply_eq_smul`
and
{name (full := TauCeti.ConformalBandChart.exists_forall_ge_exists_pos_endGluingDetLineEquiv_apply_eq_smul_of_stabilizers)}`ConformalBandChart.exists_forall_ge_exists_pos_endGluingDetLineEquiv_apply_eq_smul_of_stabilizers`
for the end lift and the far-end transfer with the end cutoff at the height $`1`, stated with the
end coordinate {name}`TauCeti.Floer.PSSPlane.endLiftCoord`: on the part $`s \ge 0` of the end the
conformal scale $`r` of the end lift and the cylindrical weight $`\rho` satisfy
$`r \sqrt{\rho} \ge 1`
({name}`TauCeti.Floer.PSSPlane.one_le_endLiftBandChart_scale_mul_sqrt_cylindricalWeight`).

## Main results

* {forward}`TauCeti.Floer.PSSPlane.exists_forall_ge_exists_pos_endGluingDetLineEquiv_apply_eq_smul`:
  for long necks, any two right inverses of norm at most a given bound give gluing isomorphisms
  differing by a positive factor.
* {forward (full := TauCeti.Floer.PSSPlane.exists_forall_ge_exists_pos_endGluingDetLineEquiv_apply_eq_smul_of_stabilizers)}`PSSPlane.exists_forall_ge_exists_pos_endGluingDetLineEquiv_apply_eq_smul_of_stabilizers`:
  for long necks, the gluing isomorphisms of any two choices of stabilizers differ by a positive
  factor.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in _Contact and symplectic geometry_, Publ. Newton Inst. 8 (1996), 171–200, on the
  gluing of Floer cylinders to the ends of the PSS planes.
* D. McDuff and D. Salamon, _J-holomorphic curves and symplectic topology_, 2nd ed., Sections 3.3
  and A.2 (linear gluing, stabilization and determinant line bundles).
-/

public section

open Set Filter MeasureTheory
open TauCeti.Complex (realChart)
open scoped ENNReal

namespace TauCeti.Floer.PSSPlane

open StripSobolev ContinuousLinearMap

-- Stabilized kernels `(D₁.coprod D₂).ker` are finite-dimensional when `D₁.ker` and `Λ` are.
attribute [local instance] finiteDimensional_ker_coprod

-- The theorems below take their parameters as binders rather than from `variable`: the check for
-- unused section variables walks the whole proof term once per section variable, without sharing,
-- which on these proofs took minutes.

/-- *For long necks the glued orientation at the end of a PSS plane does not depend on the right
inverse.* Let $`D` be a first-order operator on the plane, realized from $`W^{1,2}(\mathbb{C}, V)`
to $`L^2(\mathbb{C}, W)` through an essentially bounded coefficient field {lean}`M` on the conformal
jets of the cylindrical weight, and $`D_N` a first-order operator on the cylinder with an
essentially bounded coefficient field {lean}`N`, whose ends match along the end lift
$`\varphi(s, t) = \exp(2\pi (s + i t))`. Let {lean}`ι₁`, {lean}`ι₂` be finite-dimensional
stabilizers, the sections $`\iota_1 \sigma_1` vanishing beyond the height $`\log \|w\| / 2\pi = T`
and the sections $`\iota_2 \sigma_2` for $`s < -T`, such that the stabilized operators have bounded
right inverses. Fix bounds {lean}`B` and {lean}`C`. Then there are $`\delta > 0` and $`R_0` such
that for every $`R \ge R_0`, every operator $`D'` glued from $`D` and $`D_N` along the neck $`R` up
to $`\delta` with coefficient field bounded by {lean}`B`, and any two right inverses $`Q`, $`Q'` of
the stabilized operator $`A'` of norm at most {lean}`C`, the gluing maps along $`Q` and $`Q'` are
isomorphisms $`E_1 \times E_2 \simeq E'`, and the gluing isomorphisms
$`\det D \otimes \det D_N \simeq \det D'` ({name}`TauCeti.ConformalBandChart.endGluingDetLineEquiv`)
that they induce differ by a positive factor. -/
theorem exists_forall_ge_exists_pos_endGluingDetLineEquiv_apply_eq_smul
    {V W S₁ S₂ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup S₁] [NormedSpace ℝ S₁] [NormedAddCommGroup S₂] [NormedSpace ℝ S₂]
    [FiniteDimensional ℝ S₁] [FiniteDimensional ℝ S₂] {M N : ℝ × ℝ → V × V × V →L[ℝ] W}
    {ι₁ : S₁ →L[ℝ] Lp W 2 (volume.restrict (univ : Set (ℝ × ℝ)))}
    {ι₂ : S₂ →L[ℝ] Lp W 2 stripMeasure}
    [FiniteDimensional ℝ ((jetOperator 2 (volume.restrict (univ : Set (ℝ × ℝ))) M).comp
      (ConformalSobolev.H1 V univ cylindricalWeight).subtypeL).ker]
    [FiniteDimensional ℝ ((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).ker]
    (hM : MemLp M ∞ (volume.restrict (univ : Set (ℝ × ℝ)))) (hN : MemLp N ∞ stripMeasure)
    {G : ℝ → V × V × V →L[ℝ] W}
    (hMG : TendstoUniformlyOn (fun s t ↦ (M (realChart positive.cylindricalEndLift (s, t))).comp
      (endLiftBandChart.transferCoeff cylindricalWeight (fun _ ↦ 1) (s, t))) G atTop
        (Icc 0 1))
    (hNG : TendstoUniformlyOn (Function.curry N) G atBot (Icc 0 1)) {T : ℝ}
    (hι₁ : ∀ σ, ∀ᵐ z ∂(volume.restrict (univ : Set (ℝ × ℝ))),
      T < (endLiftCoord z).1 → ι₁ σ z = 0)
    (hι₂ : ∀ σ, ∀ᵐ ζ ∂stripMeasure, ζ.1 < -T → ι₂ σ ζ = 0)
    {Q₁ : Lp W 2 (volume.restrict (univ : Set (ℝ × ℝ))) →L[ℝ]
      ConformalSobolev.H1 V univ cylindricalWeight × S₁}
    (hQ₁ : (((jetOperator 2 (volume.restrict (univ : Set (ℝ × ℝ))) M).comp
      (ConformalSobolev.H1 V univ cylindricalWeight).subtypeL).coprod
        ι₁).comp Q₁ = ContinuousLinearMap.id ℝ _)
    {Q₂ : Lp W 2 stripMeasure →L[ℝ] CylinderSobolev.H1 V × S₂}
    (hQ₂ : (((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).coprod ι₂).comp
      Q₂ = ContinuousLinearMap.id ℝ _) (B C : ℝ) :
    ∃ δ > 0, ∃ R₀ : ℝ, ∀ R ≥ R₀, ∀ M' : ℝ × ℝ → V × V × V →L[ℝ] W,
      MemLp M' ∞ (volume.restrict (univ : Set (ℝ × ℝ))) →
      (∀ᵐ z ∂(volume.restrict (univ : Set (ℝ × ℝ))), ‖M' z‖ ≤ B) →
      (∀ᵐ z ∂(volume.restrict (univ : Set (ℝ × ℝ))),
        (endLiftCoord z).1 < R → ‖M' z - M z‖ ≤ δ) →
      (∀ᵐ ζ ∂stripMeasure, R ≤ ζ.1 →
        ‖(M' (realChart positive.cylindricalEndLift ζ)).comp
            (endLiftBandChart.transferCoeff cylindricalWeight (fun _ ↦ 1) ζ) -
          N (ζ.1 - 2 * R, ζ.2)‖ ≤ δ) →
      ∀ (Q Q' : Lp W 2 (volume.restrict (univ : Set (ℝ × ℝ))) →L[ℝ]
          ConformalSobolev.H1 V univ cylindricalWeight × (S₁ × S₂))
        (hQ : Function.RightInverse Q (((jetOperator 2
          (volume.restrict (univ : Set (ℝ × ℝ))) M').comp
            (ConformalSobolev.H1 V univ cylindricalWeight).subtypeL).coprod
              (endLiftBandChart.endGluedStabilizer ι₁ ι₂ R)))
        (hQ' : Function.RightInverse Q' (((jetOperator 2
          (volume.restrict (univ : Set (ℝ × ℝ))) M').comp
            (ConformalSobolev.H1 V univ cylindricalWeight).subtypeL).coprod
              (endLiftBandChart.endGluedStabilizer ι₁ ι₂ R))),
        ‖Q‖ ≤ C → ‖Q'‖ ≤ C →
          ∃ (h : Function.Bijective
              (endLiftBandChart.endGluingKerMap farEndTransfer M N hQ))
            (h' : Function.Bijective
              (endLiftBandChart.endGluingKerMap farEndTransfer M N hQ'))
            (c : ℝ), 0 < c ∧
            ∀ (hA₁ : Function.Surjective (((jetOperator 2
                (volume.restrict (univ : Set (ℝ × ℝ))) M).comp
                  (ConformalSobolev.H1 V univ cylindricalWeight).subtypeL).coprod ι₁))
              (hA₂ : Function.Surjective
                (((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).coprod ι₂))
              t, endLiftBandChart.endGluingDetLineEquiv hQ' hA₁ hA₂ h' t =
                c • endLiftBandChart.endGluingDetLineEquiv hQ hA₁ hA₂ h t := by
  obtain ⟨τ, -, hτ⟩ := exists_forall_norm_transferCoeff_endCutoff_le (V := V)
  have hb : endBandCoord = fun z ↦ ((endLiftCoord z).1, Int.fract (endLiftCoord z).2) :=
    funext endBandCoord_apply
  have h :=
    endLiftBandChart.exists_forall_ge_exists_pos_endGluingDetLineEquiv_apply_eq_smul
      continuous_cylindricalWeight.measurable contDiff_endLiftBandChart_chart
      (fun K _ hK ↦ exists_forall_le_fst_endLiftBandChart_chart_notMem K hK)
      coe_farEndTransfer (memLp_transferCoeff_endCutoff 1) (hτ 1)
      (fun _ hζ ↦ transferCoeff_endCutoff_of_add_one_le hζ)
      (fun _ hζ ↦ one_le_endLiftBandChart_scale_mul_sqrt_cylindricalWeight (by linarith)) hM hN
      (by simpa only [endLiftBandChart_chart] using hMG) hNG
      (by simpa only [endLiftBandChart_bandCoord, endBandCoord_apply] using hι₁) hι₂ hQ₁ hQ₂ B C
  rw [endLiftBandChart_chart, endLiftBandChart_bandCoord, hb] at h
  exact h

/-- *For long necks the glued orientation at the end of a PSS plane does not depend on the
stabilizers.* In the setting of
{name}`TauCeti.Floer.PSSPlane.exists_forall_ge_exists_pos_endGluingDetLineEquiv_apply_eq_smul`, let
$`(\iota_1, \iota_2)` and $`(\iota_1', \iota_2')` be two choices of finite-dimensional stabilizers
supported away from the glued ends, each making the stabilized pieces onto with bounded right
inverses. Fix bounds {lean}`B` and {lean}`C`. Then there are $`\delta > 0` and $`R_0` such that for
every $`R \ge R_0`, every operator $`D'` glued along the neck $`R` up to $`\delta` with coefficient
field bounded by {lean}`B`, and any right inverses $`Q` and $`Q'` of norm at most {lean}`C` of $`D'`
stabilized by the glued stabilizers of the first and of the second choice, the gluing maps along
$`Q` and $`Q'` are isomorphisms, and the gluing isomorphisms
$`\det D \otimes \det D_N \simeq \det D'` that they induce differ by a positive factor. So the
orientation of $`\det D'` glued from orientations of $`\det D` and $`\det D_N` depends neither on
the stabilizers nor on the right inverses. -/
theorem exists_forall_ge_exists_pos_endGluingDetLineEquiv_apply_eq_smul_of_stabilizers
    {V W S₁ S₂ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup S₁] [NormedSpace ℝ S₁] [NormedAddCommGroup S₂] [NormedSpace ℝ S₂]
    [FiniteDimensional ℝ S₁] [FiniteDimensional ℝ S₂] {M N : ℝ × ℝ → V × V × V →L[ℝ] W}
    {ι₁ : S₁ →L[ℝ] Lp W 2 (volume.restrict (univ : Set (ℝ × ℝ)))}
    {ι₂ : S₂ →L[ℝ] Lp W 2 stripMeasure}
    [FiniteDimensional ℝ ((jetOperator 2 (volume.restrict (univ : Set (ℝ × ℝ))) M).comp
      (ConformalSobolev.H1 V univ cylindricalWeight).subtypeL).ker]
    [FiniteDimensional ℝ ((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).ker]
    {S₁' S₂' : Type*} [NormedAddCommGroup S₁'] [NormedSpace ℝ S₁']
    [NormedAddCommGroup S₂'] [NormedSpace ℝ S₂'] [FiniteDimensional ℝ S₁'] [FiniteDimensional ℝ S₂']
    {ι₁' : S₁' →L[ℝ] Lp W 2 (volume.restrict (univ : Set (ℝ × ℝ)))}
    {ι₂' : S₂' →L[ℝ] Lp W 2 stripMeasure}
    (hM : MemLp M ∞ (volume.restrict (univ : Set (ℝ × ℝ))))
    (hN : MemLp N ∞ stripMeasure) {G : ℝ → V × V × V →L[ℝ] W}
    (hMG : TendstoUniformlyOn (fun s t ↦ (M (realChart positive.cylindricalEndLift (s, t))).comp
      (endLiftBandChart.transferCoeff cylindricalWeight (fun _ ↦ 1) (s, t))) G atTop
        (Icc 0 1))
    (hNG : TendstoUniformlyOn (Function.curry N) G atBot (Icc 0 1)) {T T' : ℝ}
    (hι₁ : ∀ σ, ∀ᵐ z ∂(volume.restrict (univ : Set (ℝ × ℝ))),
      T < (endLiftCoord z).1 → ι₁ σ z = 0)
    (hι₂ : ∀ σ, ∀ᵐ ζ ∂stripMeasure, ζ.1 < -T → ι₂ σ ζ = 0)
    (hι₁' : ∀ σ, ∀ᵐ z ∂(volume.restrict (univ : Set (ℝ × ℝ))),
      T' < (endLiftCoord z).1 → ι₁' σ z = 0)
    (hι₂' : ∀ σ, ∀ᵐ ζ ∂stripMeasure, ζ.1 < -T' → ι₂' σ ζ = 0)
    {Q₁ : Lp W 2 (volume.restrict (univ : Set (ℝ × ℝ))) →L[ℝ]
      ConformalSobolev.H1 V univ cylindricalWeight × S₁}
    {Q₂ : Lp W 2 stripMeasure →L[ℝ] CylinderSobolev.H1 V × S₂}
    {Q₁' : Lp W 2 (volume.restrict (univ : Set (ℝ × ℝ))) →L[ℝ]
      ConformalSobolev.H1 V univ cylindricalWeight × S₁'}
    {Q₂' : Lp W 2 stripMeasure →L[ℝ] CylinderSobolev.H1 V × S₂'}
    (hQ₁ : (((jetOperator 2 (volume.restrict (univ : Set (ℝ × ℝ))) M).comp
      (ConformalSobolev.H1 V univ cylindricalWeight).subtypeL).coprod
        ι₁).comp Q₁ = ContinuousLinearMap.id ℝ _)
    (hQ₂ : (((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).coprod ι₂).comp
      Q₂ = ContinuousLinearMap.id ℝ _)
    (hQ₁' : (((jetOperator 2 (volume.restrict (univ : Set (ℝ × ℝ))) M).comp
      (ConformalSobolev.H1 V univ cylindricalWeight).subtypeL).coprod
        ι₁').comp Q₁' = ContinuousLinearMap.id ℝ _)
    (hQ₂' : (((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).coprod
      ι₂').comp Q₂' = ContinuousLinearMap.id ℝ _) (B C : ℝ) :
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
        (Q' : Lp W 2 (volume.restrict (univ : Set (ℝ × ℝ))) →L[ℝ]
          ConformalSobolev.H1 V univ cylindricalWeight × (S₁' × S₂'))
        (hQ : Function.RightInverse Q (((jetOperator 2
          (volume.restrict (univ : Set (ℝ × ℝ))) M').comp
            (ConformalSobolev.H1 V univ cylindricalWeight).subtypeL).coprod
              (endLiftBandChart.endGluedStabilizer ι₁ ι₂ R)))
        (hQ' : Function.RightInverse Q' (((jetOperator 2
          (volume.restrict (univ : Set (ℝ × ℝ))) M').comp
            (ConformalSobolev.H1 V univ cylindricalWeight).subtypeL).coprod
              (endLiftBandChart.endGluedStabilizer ι₁' ι₂' R))),
        ‖Q‖ ≤ C → ‖Q'‖ ≤ C →
          ∃ (h : Function.Bijective
              (endLiftBandChart.endGluingKerMap farEndTransfer M N hQ))
            (h' : Function.Bijective
              (endLiftBandChart.endGluingKerMap farEndTransfer M N hQ'))
            (c : ℝ), 0 < c ∧
            ∀ (hA₁ : Function.Surjective (((jetOperator 2
                (volume.restrict (univ : Set (ℝ × ℝ))) M).comp
                  (ConformalSobolev.H1 V univ cylindricalWeight).subtypeL).coprod ι₁))
              (hA₂ : Function.Surjective
                (((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).coprod ι₂))
              (hA₁' : Function.Surjective (((jetOperator 2
                (volume.restrict (univ : Set (ℝ × ℝ))) M).comp
                  (ConformalSobolev.H1 V univ cylindricalWeight).subtypeL).coprod ι₁'))
              (hA₂' : Function.Surjective
                (((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).coprod ι₂'))
              t, endLiftBandChart.endGluingDetLineEquiv hQ' hA₁' hA₂' h' t =
                c • endLiftBandChart.endGluingDetLineEquiv hQ hA₁ hA₂ h t := by
  obtain ⟨τ, -, hτ⟩ := exists_forall_norm_transferCoeff_endCutoff_le (V := V)
  have hb : endBandCoord = fun z ↦ ((endLiftCoord z).1, Int.fract (endLiftCoord z).2) :=
    funext endBandCoord_apply
  have h :=
    endLiftBandChart.exists_forall_ge_exists_pos_endGluingDetLineEquiv_apply_eq_smul_of_stabilizers
      continuous_cylindricalWeight.measurable contDiff_endLiftBandChart_chart
      (fun K _ hK ↦ exists_forall_le_fst_endLiftBandChart_chart_notMem K hK)
      coe_farEndTransfer (memLp_transferCoeff_endCutoff 1) (hτ 1)
      (fun _ hζ ↦ transferCoeff_endCutoff_of_add_one_le hζ)
      (fun _ hζ ↦ one_le_endLiftBandChart_scale_mul_sqrt_cylindricalWeight (by linarith)) hM hN
      (by simpa only [endLiftBandChart_chart] using hMG) hNG
      (by simpa only [endLiftBandChart_bandCoord, endBandCoord_apply] using hι₁) hι₂
      (by simpa only [endLiftBandChart_bandCoord, endBandCoord_apply] using hι₁') hι₂'
      hQ₁ hQ₂ hQ₁' hQ₂' B C
  rw [endLiftBandChart_chart, endLiftBandChart_bandCoord, hb] at h
  exact h

end TauCeti.Floer.PSSPlane
