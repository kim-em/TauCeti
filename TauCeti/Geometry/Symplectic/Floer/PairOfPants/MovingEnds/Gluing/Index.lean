/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.Basic
public import TauCeti.Analysis.Sobolev.Conformal.BandChart.Gluing.Index
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.Gluing
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index
import scripts.DocRoles

set_option doc.verso true

/-!
# The index of a cylinder operator glued into an end of a sphere with moving input ends

A sphere with moving input ends is the plane minus the centers $`c(i)` of its input ends, with
nonzero scales $`a(i)`, and an output end at $`\infty`; the associativity family of the
pair-of-pants product lives on such spheres. At the boundary of its one-dimensional moduli spaces a
member breaks off a Floer cylinder at one of its ends. This file proves that the Fredholm index of
the linearized operators is additive under this degeneration, and identifies the kernel of the glued
operator with the kernels of the pieces.

The setting is that of {module}`TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.Gluing`.
The discs $`|w - c(i)| < |a(i)| / 2` of the input ends are pairwise disjoint and contained in the
disc $`|w| \le 2 \exp (2\pi)`. The operator $`D` on the sphere minus the centers acts from
$`W^{1,2}_0` to $`L^2` of the cylindrical weight $`\rho`, given by
{name}`TauCeti.Floer.movingEndsWeight` of $`c` through an essentially bounded coefficient field
$`M`, the operator $`D_N` of the cylinder $`\mathbb{R} \times S^1` from $`W^{1,2}` to $`L^2` through
an essentially bounded coefficient field $`N`, and their ends match at the end $`e`: read along the
chart of $`e` ({name}`TauCeti.Floer.movingEndChart`), the coefficient field of $`D` converges to
$`G(t)` as $`s \to +\infty`, and $`N(s, t)` converges to $`G(t)` as $`s \to -\infty`, uniformly in
$`t`. A first-order operator $`D'` on the sphere minus the centers is _glued along the neck $`R`_
when its coefficient field is close to $`M` below the height $`R` of the end $`e` and, read along
the chart of $`e`, to the translated cylinder field $`N(s - 2R, t)` beyond it.

* *Kernels.* For stabilizers $`\iota_1` and $`\iota_2`, the sections $`\iota_1 \sigma_1` vanishing
  beyond the height $`T` of the end $`e` and $`\iota_2 \sigma_2` for $`s < -T`, whose stabilized
  operators $`(\xi, \sigma) \mapsto D \xi + \iota_1 \sigma` and
  $`(\xi, \sigma) \mapsto D_N \xi + \iota_2 \sigma` are onto with finite-dimensional kernels $`E_1`
  and $`E_2`, the kernel $`E'` of the stabilized glued operator
  $`(\xi, \sigma_1, \sigma_2) \mapsto D' \xi + j_R (\sigma_1, \sigma_2)`
  ({name}`TauCeti.ConformalBandChart.endGluedStabilizer`) has dimension $`\dim E_1 + \dim E_2` for
  long necks
  ({forward}`TauCeti.Floer.exists_forall_ge_finiteDimensional_and_finrank_ker_movingEndGluing_eq`).
  Hence the gluing map $`E_1 \times E_2 \to E'` ({name}`TauCeti.ConformalBandChart.endGluingKerMap`)
  along any uniformly bounded right inverse is a linear isomorphism
  ({forward}`TauCeti.Floer.exists_forall_ge_forall_endGluingKerMap_bijective_of_movingEnds`). When
  $`D` and $`D_N` are onto with finite-dimensional kernels, the kernel of $`D'` itself is a copy of
  $`\ker D \times \ker D_N`, through the pregluing followed by the projection
  $`p \mapsto p - Q (D' p)` along any uniformly bounded right inverse $`Q` of $`D'`, by
  {forward}`TauCeti.Floer.exists_forall_ge_forall_projKerOfRightInverse_endPreglue_bijective_of_movingEnds`.
* *The index.* If $`D` and $`D_N` are Fredholm, every operator $`D'` glued along a long neck is
  Fredholm with $`\operatorname{ind}(D') = \operatorname{ind}(D) + \operatorname{ind}(D_N)`
  ({forward}`TauCeti.Floer.exists_forall_ge_isFredholm_and_index_jetOperator_movingEndGluing_eq`).

The four results are instances of those for a domain with a conformal band chart
({module}`TauCeti.Analysis.Sobolev.Conformal.BandChart.Gluing.Index`), for the chart of the end $`e`
as a band chart of the sphere minus the centers ({name}`TauCeti.Floer.movingEndBandChart`) and its
far-end transfer with the cutoff at the height $`3` ({name}`TauCeti.Floer.movingEndFarTransfer`).
Beyond the bounds already used for the uniformly bounded right inverses along the glued operators
({name}`TauCeti.Floer.exists_forall_ge_exists_rightInverse_jetOperator_movingEndGluing`), they need
that the cylindrical weight is measurable ({name}`TauCeti.Floer.measurable_movingEndsWeight`), that
the chart of the end leaves every compact subset of the sphere minus the centers
({name}`TauCeti.Floer.exists_forall_le_fst_movingEndBandChart_chart_notMem`), and that the weighted
conformal scale $`r \sqrt{\rho}` is at least $`1` far out on the end
({name}`TauCeti.Floer.one_le_movingEndBandChart_scale_mul_sqrt`). They relate the index of the
linearized operator along a member of the associativity family to the index along the member
obtained by gluing a Floer cylinder into one of its ends, so that the index of every sphere with
moving input ends with given asymptotic data follows from one reference computation and the indices
of cylinders, as for the pair of pants
({name (scope := "TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Gluing.Index")}`TauCeti.Floer.exists_forall_ge_isFredholm_and_index_jetOperator_endGluing_eq`).

## Main results

* {forward}`TauCeti.Floer.exists_forall_ge_finiteDimensional_and_finrank_ker_movingEndGluing_eq`:
  for long necks the kernel of the stabilized glued operator has dimension $`\dim E_1 + \dim E_2`.
* {forward}`TauCeti.Floer.exists_forall_ge_forall_endGluingKerMap_bijective_of_movingEnds`: for long
  necks the gluing map of the stabilized kernels along a uniformly bounded right inverse is
  bijective.
* {forward}`TauCeti.Floer.exists_forall_ge_forall_projKerOfRightInverse_endPreglue_bijective_of_movingEnds`:
  the same without stabilizers, for operators that are onto.
* {forward}`TauCeti.Floer.exists_forall_ge_isFredholm_and_index_jetOperator_movingEndGluing_eq`: an
  operator glued from Fredholm pieces along a long neck is Fredholm, of index
  $`\operatorname{ind}(D) + \operatorname{ind}(D_N)`.

## References

* M. Schwarz, _Cohomology operations from S¹-cobordisms in Floer homology_, PhD thesis,
  ETH Zürich (1995), on the associativity of the pair-of-pants product through spheres with moving
  input ends, and on gluing Floer cylinders to their ends and the additivity of the index.
* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, 2nd ed., Chapter 10
  (linear gluing).
-/

public section

open Set Function Filter MeasureTheory Real
open scoped ENNReal

namespace TauCeti.Floer

open StripSobolev Module

variable {ι : Type*} [Fintype ι] {c a : ι → ℂ}
  {V W S₁ S₂ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup S₁] [NormedSpace ℝ S₁] [NormedAddCommGroup S₂] [NormedSpace ℝ S₂]

/-- *The kernel of an operator glued into an end of a sphere with moving input ends.* Let the discs
$`|w - c(i)| < |a(i)| / 2` of the input ends be pairwise disjoint and contained in the disc
$`|w| \le 2 \exp (2\pi)`. Let $`D` be a first-order operator on the sphere minus the centers
$`c(i)`, from $`W^{1,2}_0` to $`L^2` of the cylindrical weight
{lean}`TauCeti.Floer.movingEndsWeight c`, with an essentially bounded coefficient field {lean}`M`,
and $`D_N` a first-order operator on the cylinder $`\mathbb{R} \times S^1`, from $`W^{1,2}` to
$`L^2`, with an essentially bounded coefficient field {lean}`N`, whose ends match at the end
{lean}`e`: read along the chart of {lean}`e`, the coefficient field of $`D` converges to $`G(t)` as
$`s \to +\infty`, and $`N(s, t)` converges to $`G(t)` as $`s \to -\infty`, uniformly in $`t`. Let
{lean}`ι₁` and {lean}`ι₂` be bounded linear maps into $`L^2`, the sections $`\iota_1 \sigma_1`
vanishing beyond the height {lean}`T` of the end {lean}`e` and the sections $`\iota_2 \sigma_2` for
$`s < -T`, such that the stabilized operators $`(\xi, \sigma) \mapsto D \xi + \iota_1 \sigma` and
$`(\xi, \sigma) \mapsto D_N \xi + \iota_2 \sigma` have bounded linear right inverses and
finite-dimensional kernels $`E_1` and $`E_2`.

Then for every bound {lean}`B` there are $`\delta > 0` and $`R_0` such that for every $`R \ge R_0`
and every first-order operator $`D'` on the sphere minus the centers whose coefficient field $`M'`
is bounded by {lean}`B`, is within $`\delta` of {lean}`M` where the height on the end {lean}`e` is
below $`R`, and, read along the chart of {lean}`e`, is within $`\delta` of the translate
$`N(s - 2R, t)` where $`s \ge R`, almost everywhere, the kernel $`E'` of the stabilized operator
$`(\xi, \sigma_1, \sigma_2) \mapsto D' \xi + j_R (\sigma_1, \sigma_2)`
({name}`TauCeti.ConformalBandChart.endGluedStabilizer`) is finite-dimensional, with
$`\dim E' = \dim E_1 + \dim E_2`. -/
theorem exists_forall_ge_finiteDimensional_and_finrank_ker_movingEndGluing_eq
    (ha : ∀ i, a i ≠ 0) (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π)) (e : Option ι)
    {M : ℝ × ℝ → V × V × V →L[ℝ] W}
    (hM : MemLp M ∞ (volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}))
    {N : ℝ × ℝ → V × V × V →L[ℝ] W} (hN : MemLp N ∞ stripMeasure)
    {G : ℝ → V × V × V →L[ℝ] W}
    (hMG : TendstoUniformlyOn (fun s t ↦ (M (movingEndChart c a e (s, t))).comp
      ((movingEndBandChart c a e fun i _ ↦ ha i).transferCoeff (movingEndsWeight c) (fun _ ↦ 1)
        (s, t))) G atTop (Icc 0 1))
    (hNG : TendstoUniformlyOn (Function.curry N) G atBot (Icc 0 1))
    {ι₁ : S₁ →L[ℝ] Lp W 2
      (volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i})}
    {ι₂ : S₂ →L[ℝ] Lp W 2 stripMeasure} {T : ℝ}
    (hι₁ : ∀ σ, ∀ᵐ z ∂(volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}),
      T < movingEndCoord c a e z → ι₁ σ z = 0)
    (hι₂ : ∀ σ, ∀ᵐ ζ ∂stripMeasure, ζ.1 < -T → ι₂ σ ζ = 0)
    {Q₁ : Lp W 2 (volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}) →L[ℝ]
      ConformalSobolev.H1 V {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}
        (movingEndsWeight c) × S₁}
    (hQ₁ : (((jetOperator 2
      (volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}) M).comp
      (ConformalSobolev.H1 V {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}
        (movingEndsWeight c)).subtypeL).coprod ι₁).comp Q₁ = ContinuousLinearMap.id ℝ _)
    {Q₂ : Lp W 2 stripMeasure →L[ℝ] CylinderSobolev.H1 V × S₂}
    (hQ₂ : (((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).coprod ι₂).comp
      Q₂ = ContinuousLinearMap.id ℝ _)
    [FiniteDimensional ℝ (((jetOperator 2
      (volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}) M).comp
      (ConformalSobolev.H1 V {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}
        (movingEndsWeight c)).subtypeL).coprod ι₁).ker]
    [FiniteDimensional ℝ
      (((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).coprod ι₂).ker]
    (B : ℝ) :
    ∃ δ > 0, ∃ R₀ : ℝ, ∀ R ≥ R₀, ∀ M' : ℝ × ℝ → V × V × V →L[ℝ] W,
      MemLp M' ∞ (volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}) →
      (∀ᵐ z ∂(volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}),
        ‖M' z‖ ≤ B) →
      (∀ᵐ z ∂(volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}),
        movingEndCoord c a e z < R → ‖M' z - M z‖ ≤ δ) →
      (∀ᵐ ζ ∂stripMeasure, R ≤ ζ.1 →
        ‖(M' (movingEndChart c a e ζ)).comp
            ((movingEndBandChart c a e fun i _ ↦ ha i).transferCoeff (movingEndsWeight c)
              (fun _ ↦ 1) ζ) -
          N (ζ.1 - 2 * R, ζ.2)‖ ≤ δ) →
      FiniteDimensional ℝ (((jetOperator 2
        (volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}) M').comp
        (ConformalSobolev.H1 V {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}
          (movingEndsWeight c)).subtypeL).coprod
          ((movingEndBandChart c a e fun i _ ↦ ha i).endGluedStabilizer ι₁ ι₂ R)).ker ∧
      finrank ℝ (((jetOperator 2
        (volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}) M').comp
        (ConformalSobolev.H1 V {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}
          (movingEndsWeight c)).subtypeL).coprod
          ((movingEndBandChart c a e fun i _ ↦ ha i).endGluedStabilizer ι₁ ι₂ R)).ker =
        finrank ℝ (((jetOperator 2
          (volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}) M).comp
          (ConformalSobolev.H1 V {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}
            (movingEndsWeight c)).subtypeL).coprod ι₁).ker +
          finrank ℝ
            (((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).coprod
              ι₂).ker := by
  obtain ⟨τ, hτ⟩ := exists_forall_norm_transferCoeff_movingEndFarCutoff_le (V := V) ha hsep hout e
  set Φ := movingEndBandChart c a e fun i _ ↦ ha i
  have hc : Φ.chart = movingEndChart c a e := movingEndBandChart_chart e _
  have hb (z : ℝ × ℝ) : (Φ.bandCoord z).1 = movingEndCoord c a e z :=
    fst_movingEndBandChart_bandCoord e _ z
  simpa only [hc, hb] using
    Φ.exists_forall_ge_finiteDimensional_and_finrank_ker_endGluing_eq
      (measurable_movingEndsWeight c) (by rw [hc]; exact contDiff_movingEndChart c a e)
      (fun _ hKU hK ↦ exists_forall_le_fst_movingEndBandChart_chart_notMem e _ hKU hK)
      (coe_movingEndFarTransfer ha hsep hout e)
      (memLp_transferCoeff_movingEndFarCutoff ha hsep hout e) hτ
      (fun _ hζ ↦ transferCoeff_movingEndFarCutoff_of_four_le _ _ hζ)
      (fun _ hζ ↦ by rw [hc]; exact one_le_movingEndBandChart_scale_mul_sqrt e _ (by linarith))
      hM hN (by rwa [hc]) hNG (by simpa only [hb] using hι₁) hι₂ hQ₁ hQ₂ B

/-- *The gluing isomorphism of the stabilized kernels at an end of a sphere with moving input ends.*
Under the hypotheses of
{name}`TauCeti.Floer.exists_forall_ge_finiteDimensional_and_finrank_ker_movingEndGluing_eq`, for
every bound {lean}`B` and every bound {lean}`C` there are $`\delta > 0` and $`R_0` such that for
every $`R \ge R_0` and every operator $`D'` glued along the neck $`R` as there, with coefficient
field bounded by {lean}`B`, the gluing map $`E_1 \times E_2 \to E'`
({name}`TauCeti.ConformalBandChart.endGluingKerMap`) along the far-end transfer
{name}`TauCeti.Floer.movingEndFarTransfer`, which preglues and corrects along the range of a right
inverse $`Q` of $`(\xi, \sigma_1, \sigma_2) \mapsto D' \xi + j_R (\sigma_1, \sigma_2)`, is a linear
isomorphism whenever $`\|Q\| \le C`. -/
theorem exists_forall_ge_forall_endGluingKerMap_bijective_of_movingEnds
    (ha : ∀ i, a i ≠ 0) (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π)) (e : Option ι)
    {M : ℝ × ℝ → V × V × V →L[ℝ] W}
    (hM : MemLp M ∞ (volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}))
    {N : ℝ × ℝ → V × V × V →L[ℝ] W} (hN : MemLp N ∞ stripMeasure)
    {G : ℝ → V × V × V →L[ℝ] W}
    (hMG : TendstoUniformlyOn (fun s t ↦ (M (movingEndChart c a e (s, t))).comp
      ((movingEndBandChart c a e fun i _ ↦ ha i).transferCoeff (movingEndsWeight c) (fun _ ↦ 1)
        (s, t))) G atTop (Icc 0 1))
    (hNG : TendstoUniformlyOn (Function.curry N) G atBot (Icc 0 1))
    {ι₁ : S₁ →L[ℝ] Lp W 2
      (volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i})}
    {ι₂ : S₂ →L[ℝ] Lp W 2 stripMeasure} {T : ℝ}
    (hι₁ : ∀ σ, ∀ᵐ z ∂(volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}),
      T < movingEndCoord c a e z → ι₁ σ z = 0)
    (hι₂ : ∀ σ, ∀ᵐ ζ ∂stripMeasure, ζ.1 < -T → ι₂ σ ζ = 0)
    {Q₁ : Lp W 2 (volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}) →L[ℝ]
      ConformalSobolev.H1 V {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}
        (movingEndsWeight c) × S₁}
    (hQ₁ : (((jetOperator 2
      (volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}) M).comp
      (ConformalSobolev.H1 V {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}
        (movingEndsWeight c)).subtypeL).coprod ι₁).comp Q₁ = ContinuousLinearMap.id ℝ _)
    {Q₂ : Lp W 2 stripMeasure →L[ℝ] CylinderSobolev.H1 V × S₂}
    (hQ₂ : (((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).coprod ι₂).comp
      Q₂ = ContinuousLinearMap.id ℝ _)
    [FiniteDimensional ℝ (((jetOperator 2
      (volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}) M).comp
      (ConformalSobolev.H1 V {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}
        (movingEndsWeight c)).subtypeL).coprod ι₁).ker]
    [FiniteDimensional ℝ
      (((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).coprod ι₂).ker]
    (B C : ℝ) :
    ∃ δ > 0, ∃ R₀ : ℝ, ∀ R ≥ R₀, ∀ M' : ℝ × ℝ → V × V × V →L[ℝ] W,
      MemLp M' ∞ (volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}) →
      (∀ᵐ z ∂(volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}),
        ‖M' z‖ ≤ B) →
      (∀ᵐ z ∂(volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}),
        movingEndCoord c a e z < R → ‖M' z - M z‖ ≤ δ) →
      (∀ᵐ ζ ∂stripMeasure, R ≤ ζ.1 →
        ‖(M' (movingEndChart c a e ζ)).comp
            ((movingEndBandChart c a e fun i _ ↦ ha i).transferCoeff (movingEndsWeight c)
              (fun _ ↦ 1) ζ) -
          N (ζ.1 - 2 * R, ζ.2)‖ ≤ δ) →
      ∀ (Q : Lp W 2 (volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}) →L[ℝ]
          ConformalSobolev.H1 V {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}
            (movingEndsWeight c) × (S₁ × S₂))
        (hQ : Function.RightInverse Q (((jetOperator 2
          (volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}) M').comp
          (ConformalSobolev.H1 V {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}
            (movingEndsWeight c)).subtypeL).coprod
            ((movingEndBandChart c a e fun i _ ↦ ha i).endGluedStabilizer ι₁ ι₂ R))),
        ‖Q‖ ≤ C → Function.Bijective
          ((movingEndBandChart c a e fun i _ ↦ ha i).endGluingKerMap
            (movingEndFarTransfer ha hsep hout e) M N hQ) := by
  obtain ⟨τ, hτ⟩ := exists_forall_norm_transferCoeff_movingEndFarCutoff_le (V := V) ha hsep hout e
  set Φ := movingEndBandChart c a e fun i _ ↦ ha i
  have hc : Φ.chart = movingEndChart c a e := movingEndBandChart_chart e _
  have hb (z : ℝ × ℝ) : (Φ.bandCoord z).1 = movingEndCoord c a e z :=
    fst_movingEndBandChart_bandCoord e _ z
  simpa only [hc, hb] using
    Φ.exists_forall_ge_forall_endGluingKerMap_bijective
      (measurable_movingEndsWeight c) (by rw [hc]; exact contDiff_movingEndChart c a e)
      (fun _ hKU hK ↦ exists_forall_le_fst_movingEndBandChart_chart_notMem e _ hKU hK)
      (coe_movingEndFarTransfer ha hsep hout e)
      (memLp_transferCoeff_movingEndFarCutoff ha hsep hout e) hτ
      (fun _ hζ ↦ transferCoeff_movingEndFarCutoff_of_four_le _ _ hζ)
      (fun _ hζ ↦ by rw [hc]; exact one_le_movingEndBandChart_scale_mul_sqrt e _ (by linarith))
      hM hN (by rwa [hc]) hNG
      (by simpa only [hb] using hι₁) hι₂ hQ₁ hQ₂ B C

/-- *The gluing isomorphism of the kernels at an end of a sphere with moving input ends, without
stabilizers.* Let $`D` and $`D_N` be as in
{name}`TauCeti.Floer.exists_forall_ge_forall_endGluingKerMap_bijective_of_movingEnds`, onto with
right inverses {lean}`Q₁` and {lean}`Q₂` and with finite-dimensional kernels, as for regular pieces.
Then for every bound {lean}`B` and every bound {lean}`C` there are $`\delta > 0` and $`R_0` such
that for every $`R \ge R_0`, every operator $`D'` glued along the neck $`R` as there, with
coefficient field bounded by {lean}`B`, and every right inverse $`Q` of $`D'` with $`\|Q\| \le C`,
the map sending $`(\xi_1, \xi_2) \in \ker D \times \ker D_N` to $`p - Q(D'(p))`, for the pregluing
$`p = \xi_1 + \operatorname{transfer}(\beta_R \xi_2(\cdot - 2R, \cdot))`
({name}`TauCeti.ConformalBandChart.endPreglue` along the far-end transfer
{name}`TauCeti.Floer.movingEndFarTransfer`, with the zero stabilizers on {name}`Unit`), is a
bijection onto $`\ker D'`. -/
theorem exists_forall_ge_forall_projKerOfRightInverse_endPreglue_bijective_of_movingEnds
    (ha : ∀ i, a i ≠ 0) (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π)) (e : Option ι)
    {M : ℝ × ℝ → V × V × V →L[ℝ] W}
    (hM : MemLp M ∞ (volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}))
    {N : ℝ × ℝ → V × V × V →L[ℝ] W} (hN : MemLp N ∞ stripMeasure)
    {G : ℝ → V × V × V →L[ℝ] W}
    (hMG : TendstoUniformlyOn (fun s t ↦ (M (movingEndChart c a e (s, t))).comp
      ((movingEndBandChart c a e fun i _ ↦ ha i).transferCoeff (movingEndsWeight c) (fun _ ↦ 1)
        (s, t))) G atTop (Icc 0 1))
    (hNG : TendstoUniformlyOn (Function.curry N) G atBot (Icc 0 1))
    {Q₁ : Lp W 2 (volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}) →L[ℝ]
      ConformalSobolev.H1 V {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}
        (movingEndsWeight c)}
    (hQ₁ : ((jetOperator 2
      (volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}) M).comp
      (ConformalSobolev.H1 V {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}
        (movingEndsWeight c)).subtypeL).comp Q₁ = ContinuousLinearMap.id ℝ _)
    {Q₂ : Lp W 2 stripMeasure →L[ℝ] CylinderSobolev.H1 V}
    (hQ₂ : ((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).comp Q₂ =
      ContinuousLinearMap.id ℝ _)
    [FiniteDimensional ℝ ((jetOperator 2
      (volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}) M).comp
      (ConformalSobolev.H1 V {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}
        (movingEndsWeight c)).subtypeL).ker]
    [FiniteDimensional ℝ ((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).ker]
    (B C : ℝ) :
    ∃ δ > 0, ∃ R₀ : ℝ, ∀ R ≥ R₀, ∀ M' : ℝ × ℝ → V × V × V →L[ℝ] W,
      MemLp M' ∞ (volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}) →
      (∀ᵐ z ∂(volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}),
        ‖M' z‖ ≤ B) →
      (∀ᵐ z ∂(volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}),
        movingEndCoord c a e z < R → ‖M' z - M z‖ ≤ δ) →
      (∀ᵐ ζ ∂stripMeasure, R ≤ ζ.1 →
        ‖(M' (movingEndChart c a e ζ)).comp
            ((movingEndBandChart c a e fun i _ ↦ ha i).transferCoeff (movingEndsWeight c)
              (fun _ ↦ 1) ζ) -
          N (ζ.1 - 2 * R, ζ.2)‖ ≤ δ) →
      ∀ (Q : Lp W 2 (volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}) →L[ℝ]
          ConformalSobolev.H1 V {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}
            (movingEndsWeight c))
        (hQ : Function.RightInverse Q
          ((jetOperator 2
            (volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}) M').comp
            (ConformalSobolev.H1 V {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}
              (movingEndsWeight c)).subtypeL)),
        ‖Q‖ ≤ C →
        Function.Bijective fun k :
            ((jetOperator 2
              (volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}) M).comp
              (ConformalSobolev.H1 V {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}
                (movingEndsWeight c)).subtypeL).ker ×
            ((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).ker ↦
          ((jetOperator 2
            (volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}) M').comp
            (ConformalSobolev.H1 V {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}
              (movingEndsWeight c)).subtypeL).projKerOfRightInverse Q hQ
              (ConformalBandChart.endPreglue (S₁ := Unit) (S₂ := Unit)
                (movingEndFarTransfer ha hsep hout e) R
                (((k.1 : _), ()), ((k.2 : _), ()))).1 := by
  obtain ⟨τ, hτ⟩ := exists_forall_norm_transferCoeff_movingEndFarCutoff_le (V := V) ha hsep hout e
  set Φ := movingEndBandChart c a e fun i _ ↦ ha i
  have hc : Φ.chart = movingEndChart c a e := movingEndBandChart_chart e _
  have hb (z : ℝ × ℝ) : (Φ.bandCoord z).1 = movingEndCoord c a e z :=
    fst_movingEndBandChart_bandCoord e _ z
  simpa only [hc, hb] using
    Φ.exists_forall_ge_forall_projKerOfRightInverse_endPreglue_bijective
      (measurable_movingEndsWeight c) (by rw [hc]; exact contDiff_movingEndChart c a e)
      (fun _ hKU hK ↦ exists_forall_le_fst_movingEndBandChart_chart_notMem e _ hKU hK)
      (coe_movingEndFarTransfer ha hsep hout e)
      (memLp_transferCoeff_movingEndFarCutoff ha hsep hout e) hτ
      (fun _ hζ ↦ transferCoeff_movingEndFarCutoff_of_four_le _ _ hζ)
      (fun _ hζ ↦ by rw [hc]; exact one_le_movingEndBandChart_scale_mul_sqrt e _ (by linarith))
      hM hN (by rwa [hc]) hNG hQ₁ hQ₂ B C

variable [CompleteSpace V]

/-- *Index additivity for a cylinder glued into an end of a sphere with moving input ends.* Let the
discs $`|w - c(i)| < |a(i)| / 2` of the input ends be pairwise disjoint and contained in the disc
$`|w| \le 2 \exp (2\pi)`. Let $`D` be a first-order operator on the sphere minus the centers
$`c(i)`, from $`W^{1,2}_0` to $`L^2` of the cylindrical weight
{lean}`TauCeti.Floer.movingEndsWeight c`, with an essentially bounded coefficient field {lean}`M`,
and $`D_N` a first-order operator on the cylinder $`\mathbb{R} \times S^1`, from $`W^{1,2}` to
$`L^2`, with an essentially bounded coefficient field {lean}`N`, whose ends match at the end
{lean}`e`: read along the chart of {lean}`e`, the coefficient field of $`D` converges to $`G(t)` as
$`s \to +\infty`, and $`N(s, t)` converges to $`G(t)` as $`s \to -\infty`, uniformly in $`t`.
Suppose that $`D` and $`D_N` are Fredholm.

Then for every bound {lean}`B` there are $`\delta > 0` and $`R_0` such that for every $`R \ge R_0`
and every first-order operator $`D'` on the sphere minus the centers whose coefficient field $`M'`
is bounded by {lean}`B`, is within $`\delta` of {lean}`M` where the height on the end {lean}`e` is
below $`R`, and, read along the chart of {lean}`e`, is within $`\delta` of the translate
$`N(s - 2R, t)` where $`s \ge R`, almost everywhere, $`D'` is Fredholm and
$`\operatorname{ind}(D') = \operatorname{ind}(D) + \operatorname{ind}(D_N)`. -/
theorem exists_forall_ge_isFredholm_and_index_jetOperator_movingEndGluing_eq
    (ha : ∀ i, a i ≠ 0) (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π)) (e : Option ι)
    {M : ℝ × ℝ → V × V × V →L[ℝ] W}
    (hM : MemLp M ∞ (volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}))
    {N : ℝ × ℝ → V × V × V →L[ℝ] W} (hN : MemLp N ∞ stripMeasure)
    {G : ℝ → V × V × V →L[ℝ] W}
    (hMG : TendstoUniformlyOn (fun s t ↦ (M (movingEndChart c a e (s, t))).comp
      ((movingEndBandChart c a e fun i _ ↦ ha i).transferCoeff (movingEndsWeight c) (fun _ ↦ 1)
        (s, t))) G atTop (Icc 0 1))
    (hNG : TendstoUniformlyOn (Function.curry N) G atBot (Icc 0 1))
    (hD : ((jetOperator 2
      (volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}) M).comp
      (ConformalSobolev.H1 V {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}
        (movingEndsWeight c)).subtypeL).IsFredholm)
    (hDN : ((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).IsFredholm)
    (B : ℝ) :
    ∃ δ > 0, ∃ R₀ : ℝ, ∀ R ≥ R₀, ∀ M' : ℝ × ℝ → V × V × V →L[ℝ] W,
      MemLp M' ∞ (volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}) →
      (∀ᵐ z ∂(volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}),
        ‖M' z‖ ≤ B) →
      (∀ᵐ z ∂(volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}),
        movingEndCoord c a e z < R → ‖M' z - M z‖ ≤ δ) →
      (∀ᵐ ζ ∂stripMeasure, R ≤ ζ.1 →
        ‖(M' (movingEndChart c a e ζ)).comp
            ((movingEndBandChart c a e fun i _ ↦ ha i).transferCoeff (movingEndsWeight c)
              (fun _ ↦ 1) ζ) -
          N (ζ.1 - 2 * R, ζ.2)‖ ≤ δ) →
      ((jetOperator 2
        (volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}) M').comp
        (ConformalSobolev.H1 V {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}
          (movingEndsWeight c)).subtypeL).IsFredholm ∧
      ((jetOperator 2
        (volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}) M').comp
          (ConformalSobolev.H1 V {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}
          (movingEndsWeight c)).subtypeL).index =
        ((jetOperator 2
          (volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}) M).comp
            (ConformalSobolev.H1 V {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}
            (movingEndsWeight c)).subtypeL).index +
        ((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).index := by
  obtain ⟨τ, hτ⟩ := exists_forall_norm_transferCoeff_movingEndFarCutoff_le (V := V) ha hsep hout e
  set Φ := movingEndBandChart c a e fun i _ ↦ ha i
  have hc : Φ.chart = movingEndChart c a e := movingEndBandChart_chart e _
  have hb (z : ℝ × ℝ) : (Φ.bandCoord z).1 = movingEndCoord c a e z :=
    fst_movingEndBandChart_bandCoord e _ z
  simpa only [hc, hb] using
    Φ.exists_forall_ge_isFredholm_and_index_jetOperator_endGluing_eq
      (measurable_movingEndsWeight c) (by rw [hc]; exact contDiff_movingEndChart c a e)
      (fun _ hKU hK ↦ exists_forall_le_fst_movingEndBandChart_chart_notMem e _ hKU hK)
      (coe_movingEndFarTransfer ha hsep hout e)
      (memLp_transferCoeff_movingEndFarCutoff ha hsep hout e) hτ
      (fun _ hζ ↦ transferCoeff_movingEndFarCutoff_of_four_le _ _ hζ)
      (fun _ hζ ↦ by rw [hc]; exact one_le_movingEndBandChart_scale_mul_sqrt e _ (by linarith))
      hM hN (by rwa [hc]) hNG hD hDN B

end TauCeti.Floer
