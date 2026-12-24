/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.Basic
public import TauCeti.Analysis.Sobolev.Conformal.BandChart.Gluing.Index
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Gluing.Kernel
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Restriction
import scripts.DocRoles

set_option doc.verso true

/-!
# The index of a cylinder operator glued into an end of a pair-of-pants operator

At the boundary of a one-dimensional moduli space of Floer pairs of pants, a pair of pants breaks
off a Floer cylinder at one of its three ends. This file proves that the Fredholm index of the
linearized operators is additive under this degeneration: gluing the operator of a cylinder into an
end of the operator of a pair of pants along a long neck adds the indices.

The setting is that of {module}`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Gluing`. The
operator $`D` of the pair of pants $`S = \mathbb{C} \setminus \{0, 1\}` acts from $`W^{1,2}_0(S, V)`
to $`L^2(S, W)` through an essentially bounded coefficient field $`M`, the operator $`D_N` of the
cylinder $`\mathbb{R} \times S^1` from $`W^{1,2}` to $`L^2` through an essentially bounded
coefficient field $`N`, and their ends match at the end $`q`: read along the positive end chart
$`\varphi'_q`, the coefficient field of $`D` converges to $`G(t)` as $`s \to +\infty`, and
$`N(s, t)` converges to $`G(t)` as $`s \to -\infty`, uniformly in $`t`. A first-order operator $`D'`
on $`S` is _glued along the neck $`R`_ when its coefficient field is close to $`M` below the height
$`R` of the end $`q` and, read along $`\varphi'_q`, to the translated cylinder field $`N(s - 2R, t)`
beyond it.

* *Kernels.* For stabilizers $`\iota_1 : S_1 \to L^2(S)` and $`\iota_2 : S_2 \to L^2`, the sections
  $`\iota_1 \sigma_1` vanishing beyond the height $`T` of the end $`q` and $`\iota_2 \sigma_2` for
  $`s < -T`, whose stabilized operators $`(\xi, \sigma) \mapsto D \xi + \iota_1 \sigma` and
  $`(\xi, \sigma) \mapsto D_N \xi + \iota_2 \sigma` are onto with finite-dimensional kernels $`E_1`
  and $`E_2`, the kernel $`E'` of the stabilized glued operator
  $`(\xi, \sigma_1, \sigma_2) \mapsto D' \xi + j_R (\sigma_1, \sigma_2)`
  ({name}`TauCeti.ConformalBandChart.endGluedStabilizer`) has dimension $`\dim E_1 + \dim E_2` for
  long necks
  ({forward}`TauCeti.Floer.exists_forall_ge_finiteDimensional_and_finrank_ker_endGluing_eq`). Hence
  the gluing map $`E_1 \times E_2 \to E'` ({name}`TauCeti.ConformalBandChart.endGluingKerMap`) along
  any uniformly bounded right inverse is a linear isomorphism
  ({forward}`TauCeti.Floer.exists_forall_ge_forall_endGluingKerMap_bijective`). When $`D` and $`D_N`
  are onto with finite-dimensional kernels, the zero stabilizers on {name}`Unit` can be used, and
  the kernel of $`D'` itself is a copy of $`\ker D \times \ker D_N`, through the pregluing followed
  by the projection $`p \mapsto p - Q (D' p)` along any uniformly bounded right inverse $`Q` of
  $`D'`
  ({forward}`TauCeti.Floer.exists_forall_ge_forall_projKerOfRightInverse_endPreglue_bijective`).
* *The index.* If $`D` and $`D_N` are Fredholm, every operator $`D'` glued along a long neck is
  Fredholm with $`\operatorname{ind}(D') = \operatorname{ind}(D) + \operatorname{ind}(D_N)`
  ({forward}`TauCeti.Floer.exists_forall_ge_isFredholm_and_index_jetOperator_endGluing_eq`).

The four results are instances of those for a domain with a conformal band chart
({module}`TauCeti.Analysis.Sobolev.Conformal.BandChart.Gluing.Index`), for the positive end chart
$`\varphi'_q` as a band chart of the pair of pants ({name}`TauCeti.Floer.positiveEndBandChart`) and
the far-end transfer with the end cutoff at the height $`1` ({name}`TauCeti.Floer.farEndTransfer`).
They relate the index of the linearized operator along a pair of pants to the index along the pair
of pants obtained by gluing a Floer cylinder into one of its ends, so that the index of every pair
of pants with given asymptotic data follows from one reference computation and the indices of
cylinders.

## Main results

* {forward}`TauCeti.Floer.exists_forall_ge_finiteDimensional_and_finrank_ker_endGluing_eq`: for long
  necks the kernel of the stabilized glued operator has dimension $`\dim E_1 + \dim E_2`.
* {forward}`TauCeti.Floer.exists_forall_ge_forall_endGluingKerMap_bijective`: for long necks the
  gluing map of the stabilized kernels along a uniformly bounded right inverse is bijective.
* {forward}`TauCeti.Floer.exists_forall_ge_forall_projKerOfRightInverse_endPreglue_bijective`: the
  same without stabilizers, for operators that are onto.
* {forward}`TauCeti.Floer.exists_forall_ge_isFredholm_and_index_jetOperator_endGluing_eq`: an
  operator glued from Fredholm pieces along a long neck is Fredholm, of index
  $`\operatorname{ind}(D) + \operatorname{ind}(D_N)`.

## References

* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, 2nd ed., Chapter 10
  (linear gluing).
* M. Schwarz, _Cohomology operations from S¹-cobordisms in Floer homology_, PhD thesis,
  ETH Zürich (1995), on gluing Floer cylinders to the ends of a pair of pants and the additivity of
  the index.
-/

public section

open Set Function Filter MeasureTheory TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped ENNReal

namespace TauCeti.Floer

open StripSobolev Module

variable {V W S₁ S₂ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup S₁] [NormedSpace ℝ S₁] [NormedAddCommGroup S₂] [NormedSpace ℝ S₂]

/-- *The kernel of an operator glued into an end of the pair of pants.* Let $`D` be a first-order
operator on the pair of pants $`S = \mathbb{C} \setminus \{0, 1\}`, from $`W^{1,2}_0(S, V)` to
$`L^2(S, W)`, with an essentially bounded coefficient field {lean}`M`, and $`D_N` a first-order
operator on the cylinder $`\mathbb{R} \times S^1`, from $`W^{1,2}` to $`L^2`, with an essentially
bounded coefficient field {lean}`N`, whose ends match at the end {lean}`q`: read along the positive
end chart $`\varphi'_q`, the coefficient field of $`D` converges to $`G(t)` as $`s \to +\infty`, and
$`N(s, t)` converges to $`G(t)` as $`s \to -\infty`, uniformly in $`t`. Let
$`\iota_1 : S_1 \to L^2(S)` and $`\iota_2 : S_2 \to L^2` be bounded linear maps, the sections
$`\iota_1 \sigma_1` vanishing beyond the height {lean}`T` of the end {lean}`q` and the sections
$`\iota_2 \sigma_2` for $`s < -T`, such that the stabilized operators
$`(\xi, \sigma) \mapsto D \xi + \iota_1 \sigma` and
$`(\xi, \sigma) \mapsto D_N \xi + \iota_2 \sigma` have bounded linear right inverses and
finite-dimensional kernels $`E_1` and $`E_2`.

Then for every bound {lean}`B` there are $`\delta > 0` and $`R_0` such that for every $`R \ge R_0`
and every first-order operator $`D'` on $`S` whose coefficient field $`M'` is bounded by {lean}`B`,
is within $`\delta` of {lean}`M` where the height on the end {lean}`q` is below $`R`, and, read
along $`\varphi'_q`, is within $`\delta` of the translate $`N(s - 2R, t)` where $`s \ge R`, almost
everywhere, the kernel $`E'` of the stabilized operator
$`(\xi, \sigma_1, \sigma_2) \mapsto D' \xi + j_R (\sigma_1, \sigma_2)`
({name}`TauCeti.ConformalBandChart.endGluedStabilizer`) is finite-dimensional, with
$`\dim E' = \dim E_1 + \dim E_2`. -/
theorem exists_forall_ge_finiteDimensional_and_finrank_ker_endGluing_eq (q : Puncture)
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
    (hι₁ : ∀ σ, ∀ᵐ z ∂(volume.restrict thricePuncturedSphereReal),
      T < (positiveEndCoord q z).1 → ι₁ σ z = 0)
    (hι₂ : ∀ σ, ∀ᵐ ζ ∂stripMeasure, ζ.1 < -T → ι₂ σ ζ = 0)
    {Q₁ : Lp W 2 (volume.restrict thricePuncturedSphereReal) →L[ℝ]
      ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight × S₁}
    (hQ₁ : (((jetOperator 2 (volume.restrict thricePuncturedSphereReal) M).comp
      (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).coprod
        ι₁).comp Q₁ = ContinuousLinearMap.id ℝ _)
    {Q₂ : Lp W 2 stripMeasure →L[ℝ] CylinderSobolev.H1 V × S₂}
    (hQ₂ : (((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).coprod ι₂).comp
      Q₂ = ContinuousLinearMap.id ℝ _)
    [FiniteDimensional ℝ (((jetOperator 2 (volume.restrict thricePuncturedSphereReal) M).comp
      (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).coprod ι₁).ker]
    [FiniteDimensional ℝ
      (((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).coprod ι₂).ker]
    (B : ℝ) :
    ∃ δ > 0, ∃ R₀ : ℝ, ∀ R ≥ R₀, ∀ M' : ℝ × ℝ → V × V × V →L[ℝ] W,
      MemLp M' ∞ (volume.restrict thricePuncturedSphereReal) →
      (∀ᵐ z ∂(volume.restrict thricePuncturedSphereReal), ‖M' z‖ ≤ B) →
      (∀ᵐ z ∂(volume.restrict thricePuncturedSphereReal),
        (positiveEndCoord q z).1 < R → ‖M' z - M z‖ ≤ δ) →
      (∀ᵐ ζ ∂stripMeasure, R ≤ ζ.1 →
        ‖(M' (positiveEndChart q ζ)).comp
            ((positiveEndBandChart q).transferCoeff cylindricalWeight (fun _ ↦ 1) ζ) -
          N (ζ.1 - 2 * R, ζ.2)‖ ≤ δ) →
      FiniteDimensional ℝ (((jetOperator 2 (volume.restrict thricePuncturedSphereReal) M').comp
        (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).coprod
          ((positiveEndBandChart q).endGluedStabilizer ι₁ ι₂ R)).ker ∧
      finrank ℝ (((jetOperator 2 (volume.restrict thricePuncturedSphereReal) M').comp
        (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).coprod
          ((positiveEndBandChart q).endGluedStabilizer ι₁ ι₂ R)).ker =
        finrank ℝ (((jetOperator 2 (volume.restrict thricePuncturedSphereReal) M).comp
          (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).coprod
            ι₁).ker +
          finrank ℝ
            (((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).coprod
              ι₂).ker := by
  obtain ⟨τ, -, hτ⟩ := exists_forall_norm_transferCoeff_endCutoff_le (V := V) q
  simpa only [positiveEndBandChart_chart, positiveEndBandChart_bandCoord, endBandCoord_apply] using
    (positiveEndBandChart q).exists_forall_ge_finiteDimensional_and_finrank_ker_endGluing_eq
      measurable_cylindricalWeight (contDiff_positiveEndBandChart_chart q)
      (fun _ ↦ exists_forall_le_fst_positiveEndBandChart_chart_notMem q)
      (coe_farEndTransfer q) (memLp_transferCoeff_endCutoff q le_rfl) (hτ 1 le_rfl)
      (fun _ hζ ↦ transferCoeff_endCutoff_of_add_one_le hζ)
      (fun ζ _ ↦ one_le_positiveEndBandChart_scale_mul_sqrt_cylindricalWeight q ζ) hM hN
      (by simpa only [positiveEndBandChart_chart] using hMG) hNG
      (by simpa only [positiveEndBandChart_bandCoord, endBandCoord_apply] using hι₁) hι₂ hQ₁ hQ₂ B

/-- *The gluing isomorphism of the stabilized kernels at an end.* Under the hypotheses of
{name}`TauCeti.Floer.exists_forall_ge_finiteDimensional_and_finrank_ker_endGluing_eq`, for every
bound {lean}`B` and every bound {lean}`C` there are $`\delta > 0` and $`R_0` such that for every
$`R \ge R_0` and every operator $`D'` glued along the neck $`R` as there, with coefficient field
bounded by {lean}`B`, the gluing map $`E_1 \times E_2 \to E'`
({name}`TauCeti.ConformalBandChart.endGluingKerMap`) along the far-end transfer
{name}`TauCeti.Floer.farEndTransfer`, which preglues and corrects along the range of a right inverse
$`Q` of $`(\xi, \sigma_1, \sigma_2) \mapsto D' \xi + j_R (\sigma_1, \sigma_2)`, is a linear
isomorphism whenever $`\|Q\| \le C`. Right inverses bounded independently of $`R` exist
({name}`TauCeti.Floer.exists_forall_ge_exists_rightInverse_coprod_jetOperator_endGluing`). -/
theorem exists_forall_ge_forall_endGluingKerMap_bijective (q : Puncture)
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
    (hι₁ : ∀ σ, ∀ᵐ z ∂(volume.restrict thricePuncturedSphereReal),
      T < (positiveEndCoord q z).1 → ι₁ σ z = 0)
    (hι₂ : ∀ σ, ∀ᵐ ζ ∂stripMeasure, ζ.1 < -T → ι₂ σ ζ = 0)
    {Q₁ : Lp W 2 (volume.restrict thricePuncturedSphereReal) →L[ℝ]
      ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight × S₁}
    (hQ₁ : (((jetOperator 2 (volume.restrict thricePuncturedSphereReal) M).comp
      (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).coprod
        ι₁).comp Q₁ = ContinuousLinearMap.id ℝ _)
    {Q₂ : Lp W 2 stripMeasure →L[ℝ] CylinderSobolev.H1 V × S₂}
    (hQ₂ : (((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).coprod ι₂).comp
      Q₂ = ContinuousLinearMap.id ℝ _)
    [FiniteDimensional ℝ (((jetOperator 2 (volume.restrict thricePuncturedSphereReal) M).comp
      (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).coprod ι₁).ker]
    [FiniteDimensional ℝ
      (((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).coprod ι₂).ker]
    (B C : ℝ) :
    ∃ δ > 0, ∃ R₀ : ℝ, ∀ R ≥ R₀, ∀ M' : ℝ × ℝ → V × V × V →L[ℝ] W,
      MemLp M' ∞ (volume.restrict thricePuncturedSphereReal) →
      (∀ᵐ z ∂(volume.restrict thricePuncturedSphereReal), ‖M' z‖ ≤ B) →
      (∀ᵐ z ∂(volume.restrict thricePuncturedSphereReal),
        (positiveEndCoord q z).1 < R → ‖M' z - M z‖ ≤ δ) →
      (∀ᵐ ζ ∂stripMeasure, R ≤ ζ.1 →
        ‖(M' (positiveEndChart q ζ)).comp
            ((positiveEndBandChart q).transferCoeff cylindricalWeight (fun _ ↦ 1) ζ) -
          N (ζ.1 - 2 * R, ζ.2)‖ ≤ δ) →
      ∀ (Q : Lp W 2 (volume.restrict thricePuncturedSphereReal) →L[ℝ]
          ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight × (S₁ × S₂))
        (hQ : Function.RightInverse Q (((jetOperator 2
          (volume.restrict thricePuncturedSphereReal) M').comp
            (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).coprod
              ((positiveEndBandChart q).endGluedStabilizer ι₁ ι₂ R))),
        ‖Q‖ ≤ C → Function.Bijective
          ((positiveEndBandChart q).endGluingKerMap (farEndTransfer q) M N hQ) := by
  obtain ⟨τ, -, hτ⟩ := exists_forall_norm_transferCoeff_endCutoff_le (V := V) q
  simpa only [positiveEndBandChart_chart, positiveEndBandChart_bandCoord, endBandCoord_apply] using
    (positiveEndBandChart q).exists_forall_ge_forall_endGluingKerMap_bijective
      measurable_cylindricalWeight (contDiff_positiveEndBandChart_chart q)
      (fun _ ↦ exists_forall_le_fst_positiveEndBandChart_chart_notMem q)
      (coe_farEndTransfer q) (memLp_transferCoeff_endCutoff q le_rfl) (hτ 1 le_rfl)
      (fun _ hζ ↦ transferCoeff_endCutoff_of_add_one_le hζ)
      (fun ζ _ ↦ one_le_positiveEndBandChart_scale_mul_sqrt_cylindricalWeight q ζ) hM hN
      (by simpa only [positiveEndBandChart_chart] using hMG) hNG
      (by simpa only [positiveEndBandChart_bandCoord, endBandCoord_apply] using hι₁) hι₂ hQ₁ hQ₂ B C

/-- *The gluing isomorphism of the kernels at an end, without stabilizers.* Let $`D` and $`D_N` be
as in {name}`TauCeti.Floer.exists_forall_ge_forall_endGluingKerMap_bijective`, onto with right
inverses {lean}`Q₁` and {lean}`Q₂` and with finite-dimensional kernels, as for regular pieces. Then
for every bound {lean}`B` and every bound {lean}`C` there are $`\delta > 0` and $`R_0` such that for
every $`R \ge R_0`, every operator $`D'` glued along the neck $`R` as there, with coefficient field
bounded by {lean}`B`, and every right inverse $`Q` of $`D'` with $`\|Q\| \le C`, the map sending
$`(\xi_1, \xi_2) \in \ker D \times \ker D_N` to $`p - Q(D'(p))`, for the pregluing
$`p = \xi_1 + \operatorname{transfer}(\beta_R \xi_2(\cdot - 2R, \cdot))`
({name}`TauCeti.ConformalBandChart.endPreglue` along the far-end transfer
{name}`TauCeti.Floer.farEndTransfer`, with the zero stabilizers on {name}`Unit`), is a bijection
onto $`\ker D'`. -/
theorem exists_forall_ge_forall_projKerOfRightInverse_endPreglue_bijective (q : Puncture)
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
    [FiniteDimensional ℝ ((jetOperator 2 (volume.restrict thricePuncturedSphereReal) M).comp
      (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).ker]
    [FiniteDimensional ℝ ((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).ker]
    (B C : ℝ) :
    ∃ δ > 0, ∃ R₀ : ℝ, ∀ R ≥ R₀, ∀ M' : ℝ × ℝ → V × V × V →L[ℝ] W,
      MemLp M' ∞ (volume.restrict thricePuncturedSphereReal) →
      (∀ᵐ z ∂(volume.restrict thricePuncturedSphereReal), ‖M' z‖ ≤ B) →
      (∀ᵐ z ∂(volume.restrict thricePuncturedSphereReal),
        (positiveEndCoord q z).1 < R → ‖M' z - M z‖ ≤ δ) →
      (∀ᵐ ζ ∂stripMeasure, R ≤ ζ.1 →
        ‖(M' (positiveEndChart q ζ)).comp
            ((positiveEndBandChart q).transferCoeff cylindricalWeight (fun _ ↦ 1) ζ) -
          N (ζ.1 - 2 * R, ζ.2)‖ ≤ δ) →
      ∀ (Q : Lp W 2 (volume.restrict thricePuncturedSphereReal) →L[ℝ]
          ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight)
        (hQ : Function.RightInverse Q
          ((jetOperator 2 (volume.restrict thricePuncturedSphereReal) M').comp
          (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL)),
        ‖Q‖ ≤ C →
        Function.Bijective fun k :
            ((jetOperator 2 (volume.restrict thricePuncturedSphereReal) M).comp
            (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).ker ×
            ((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).ker ↦
          ((jetOperator 2 (volume.restrict thricePuncturedSphereReal) M').comp
            (ConformalSobolev.H1 V thricePuncturedSphereReal
              cylindricalWeight).subtypeL).projKerOfRightInverse Q hQ
              (ConformalBandChart.endPreglue (S₁ := Unit) (S₂ := Unit) (farEndTransfer q) R
                (((k.1 : _), ()), ((k.2 : _), ()))).1 := by
  obtain ⟨τ, -, hτ⟩ := exists_forall_norm_transferCoeff_endCutoff_le (V := V) q
  simpa only [positiveEndBandChart_chart, positiveEndBandChart_bandCoord, endBandCoord_apply] using
    (positiveEndBandChart q).exists_forall_ge_forall_projKerOfRightInverse_endPreglue_bijective
      measurable_cylindricalWeight (contDiff_positiveEndBandChart_chart q)
      (fun _ ↦ exists_forall_le_fst_positiveEndBandChart_chart_notMem q)
      (coe_farEndTransfer q) (memLp_transferCoeff_endCutoff q le_rfl) (hτ 1 le_rfl)
      (fun _ hζ ↦ transferCoeff_endCutoff_of_add_one_le hζ)
      (fun ζ _ ↦ one_le_positiveEndBandChart_scale_mul_sqrt_cylindricalWeight q ζ) hM hN
      (by simpa only [positiveEndBandChart_chart] using hMG) hNG hQ₁ hQ₂ B C

variable [CompleteSpace V]

/-- *Index additivity for a cylinder glued into an end of the pair of pants.* Let $`D` be a
first-order operator on the pair of pants $`S = \mathbb{C} \setminus \{0, 1\}`, from
$`W^{1,2}_0(S, V)` to $`L^2(S, W)`, with an essentially bounded coefficient field {lean}`M`, and
$`D_N` a first-order operator on the cylinder $`\mathbb{R} \times S^1`, from $`W^{1,2}` to $`L^2`,
with an essentially bounded coefficient field {lean}`N`, whose ends match at the end {lean}`q`: read
along the positive end chart $`\varphi'_q`, the coefficient field of $`D` converges to $`G(t)` as
$`s \to +\infty`, and $`N(s, t)` converges to $`G(t)` as $`s \to -\infty`, uniformly in $`t`.
Suppose that $`D` and $`D_N` are Fredholm.

Then for every bound {lean}`B` there are $`\delta > 0` and $`R_0` such that for every $`R \ge R_0`
and every first-order operator $`D'` on $`S` whose coefficient field $`M'` is bounded by {lean}`B`,
is within $`\delta` of {lean}`M` where the height on the end {lean}`q` is below $`R`, and, read
along $`\varphi'_q`, is within $`\delta` of the translate $`N(s - 2R, t)` where $`s \ge R`, almost
everywhere, $`D'` is Fredholm and
$`\operatorname{ind}(D') = \operatorname{ind}(D) + \operatorname{ind}(D_N)`. -/
theorem exists_forall_ge_isFredholm_and_index_jetOperator_endGluing_eq (q : Puncture)
    {M : ℝ × ℝ → V × V × V →L[ℝ] W}
    (hM : MemLp M ∞ (volume.restrict thricePuncturedSphereReal))
    {N : ℝ × ℝ → V × V × V →L[ℝ] W} (hN : MemLp N ∞ stripMeasure)
    {G : ℝ → V × V × V →L[ℝ] W}
    (hMG : TendstoUniformlyOn (fun s t ↦ (M (positiveEndChart q (s, t))).comp
      ((positiveEndBandChart q).transferCoeff cylindricalWeight (fun _ ↦ 1) (s, t))) G atTop
        (Icc 0 1))
    (hNG : TendstoUniformlyOn (Function.curry N) G atBot (Icc 0 1))
    (hD : ((jetOperator 2 (volume.restrict thricePuncturedSphereReal) M).comp
      (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).IsFredholm)
    (hDN : ((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).IsFredholm)
    (B : ℝ) :
    ∃ δ > 0, ∃ R₀ : ℝ, ∀ R ≥ R₀, ∀ M' : ℝ × ℝ → V × V × V →L[ℝ] W,
      MemLp M' ∞ (volume.restrict thricePuncturedSphereReal) →
      (∀ᵐ z ∂(volume.restrict thricePuncturedSphereReal), ‖M' z‖ ≤ B) →
      (∀ᵐ z ∂(volume.restrict thricePuncturedSphereReal),
        (positiveEndCoord q z).1 < R → ‖M' z - M z‖ ≤ δ) →
      (∀ᵐ ζ ∂stripMeasure, R ≤ ζ.1 →
        ‖(M' (positiveEndChart q ζ)).comp
            ((positiveEndBandChart q).transferCoeff cylindricalWeight (fun _ ↦ 1) ζ) -
          N (ζ.1 - 2 * R, ζ.2)‖ ≤ δ) →
      ((jetOperator 2 (volume.restrict thricePuncturedSphereReal) M').comp
        (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).IsFredholm ∧
      ((jetOperator 2 (volume.restrict thricePuncturedSphereReal) M').comp
        (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).index =
        ((jetOperator 2 (volume.restrict thricePuncturedSphereReal) M).comp
          (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).index +
        ((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).index := by
  obtain ⟨τ, -, hτ⟩ := exists_forall_norm_transferCoeff_endCutoff_le (V := V) q
  simpa only [positiveEndBandChart_chart, positiveEndBandChart_bandCoord, endBandCoord_apply] using
    (positiveEndBandChart q).exists_forall_ge_isFredholm_and_index_jetOperator_endGluing_eq
      measurable_cylindricalWeight (contDiff_positiveEndBandChart_chart q)
      (fun _ ↦ exists_forall_le_fst_positiveEndBandChart_chart_notMem q)
      (coe_farEndTransfer q) (memLp_transferCoeff_endCutoff q le_rfl) (hτ 1 le_rfl)
      (fun _ hζ ↦ transferCoeff_endCutoff_of_add_one_le hζ)
      (fun ζ _ ↦ one_le_positiveEndBandChart_scale_mul_sqrt_cylindricalWeight q ζ) hM hN
      (by simpa only [positiveEndBandChart_chart] using hMG) hNG hD hDN B

end TauCeti.Floer
