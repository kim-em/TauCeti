/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Topology.Algebra.Group.Units
public import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.MultHaar
public import TauCeti.NumberTheory.NumberField.Global.Adeles.BorelSpace
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The archimedean factor of the Haar measure on the ideles

For a number field $`K` with infinite adeles $`K_{\infty} = \prod_{w | \infty} K_w`, the archimedean
factor $`d^{\times}x_{\infty}` of the normalized Haar measure on the ideles is the Haar measure on
the infinite ideles $`K_{\infty}^x` which is the product of $`dx / |x|` at the real places and
$`2 dx dy / (x^2 + y^2)` at the complex places. Through the isomorphism of topological groups

$`K_{\infty}^x \simeq (\mathbb{R}^{r_1} \times \mathbb{C}^{r_2})^x \simeq (\mathbb{R}^x)^{r_1} \times (\mathbb{C}^x)^{r_2}`

({name}`TauCeti.GlobalNumberFields.infiniteIdeleContinuousMulEquiv`) it is the product of the Haar
measures {name}`TauCeti.realUnitsMultHaar` and {name}`TauCeti.complexUnitsMultHaar`, so it is a Haar
measure. Carried to $`K_{\infty}` it is the measure {name}`TauCeti.mixedMultHaar` of the mixed
space, which is the additive measure $`\mu_{\infty}` ($`dx`, $`2 dx dy`) with density
$`\prod_w |x_w|_w^{-1}` ({name}`TauCeti.mixedMultHaar_eq_withDensity`): this is the defining
equation of $`d^{\times}x_{\infty}`.

## Main definitions

* {forward}`TauCeti.GlobalNumberFields.infiniteIdeleHaar`: the Haar measure $`d^{\times}x_{\infty}`
  on $`K_{\infty}^x`.

## Main results

* {forward}`TauCeti.GlobalNumberFields.isHaarMeasure_infiniteIdeleHaar`: $`d^{\times}x_{\infty}` is
  a Haar measure.
* {forward}`TauCeti.GlobalNumberFields.continuous_ringEquiv_mixedSpace_units`,
  {forward}`TauCeti.GlobalNumberFields.isOpenEmbedding_ringEquiv_mixedSpace_units`,
  {forward}`TauCeti.GlobalNumberFields.mixedEmbedding_norm_ringEquiv_mixedSpace_units_pos`: the
  infinite ideles sit in the mixed space as an open subset, with positive norm.
* {forward}`TauCeti.GlobalNumberFields.measurable_ringEquiv_mixedSpace_units`: reading an infinite
  idele in the mixed space is measurable.
* {forward}`TauCeti.GlobalNumberFields.map_infiniteIdeleHaar`: its pushforward to the mixed space is
  {name}`TauCeti.mixedMultHaar`.
* {forward}`TauCeti.GlobalNumberFields.infiniteIdeleHaar_preimage`: the $`d^{\times}x_{\infty}` mass
  of the units in a measurable set of the mixed space is its {name}`TauCeti.mixedMultHaar` mass.
* {forward}`TauCeti.GlobalNumberFields.infiniteIdeleHaar_box_one_exp_one`: the box with $`[1, e]` at
  the real places and $`1 \le |z| \le e` at the complex places has mass $`(4\pi)^r_2`.
-/

public section

noncomputable section

open MeasureTheory Measure NumberField NumberField.InfinitePlace NumberField.mixedEmbedding

namespace TauCeti.GlobalNumberFields

variable (K : Type*) [Field K] [NumberField K]

open scoped Classical in
/-- *The archimedean factor $`d^{\times}x_{\infty}` of the Haar measure on the ideles*: the product
of $`dx / |x|` at the real places and $`2 dx dy / (x^2 + y^2)` at the complex places, on the
infinite ideles $`K_{\infty}^x`. -/
def infiniteIdeleHaar : Measure (InfiniteAdeleRing K)ˣ :=
  ((Measure.pi fun _ : {w : InfinitePlace K // IsReal w} ↦ realUnitsMultHaar).prod
    (Measure.pi fun _ : {w : InfinitePlace K // IsComplex w} ↦ complexUnitsMultHaar)).map
    (infiniteIdeleContinuousMulEquiv K).symm

open scoped Classical in
/-- The defining formula of $`d^{\times}x_{\infty}`, as the transport of a product of Haar measures
on the real and complex units. -/
theorem infiniteIdeleHaar_def : infiniteIdeleHaar K =
    ((Measure.pi fun _ : {w : InfinitePlace K // IsReal w} ↦ realUnitsMultHaar).prod
      (Measure.pi fun _ : {w : InfinitePlace K // IsComplex w} ↦ complexUnitsMultHaar)).map
      (infiniteIdeleContinuousMulEquiv K).symm :=
  (rfl)

open scoped Classical in
instance isHaarMeasure_infiniteIdeleHaar : (infiniteIdeleHaar K).IsHaarMeasure := by
  -- Instance search does not find the product instance through the units of the pi types.
  have := Measure.prod.instIsHaarMeasure
    (Measure.pi fun _ : {w : InfinitePlace K // IsReal w} ↦ realUnitsMultHaar)
    (Measure.pi fun _ : {w : InfinitePlace K // IsComplex w} ↦ complexUnitsMultHaar)
  rw [infiniteIdeleHaar_def]
  exact ContinuousMulEquiv.isHaarMeasure_map _ _

omit [NumberField K] in
/-- Reading an infinite idele in the mixed space $`\mathbb{R}^{r_1} \times \mathbb{C}^{r_2}` is
continuous. -/
theorem continuous_ringEquiv_mixedSpace_units :
    Continuous fun x : (InfiniteAdeleRing K)ˣ ↦ InfiniteAdeleRing.ringEquiv_mixedSpace K x :=
  (InfiniteAdeleRing.continuous_ringEquiv_mixedSpace K).comp Units.continuous_val

omit [NumberField K] in
/-- With finitely many infinite places, reading an infinite idele in the mixed space is an open
embedding. -/
theorem isOpenEmbedding_ringEquiv_mixedSpace_units [Finite (InfinitePlace K)] :
    Topology.IsOpenEmbedding fun x : (InfiniteAdeleRing K)ˣ ↦
      InfiniteAdeleRing.ringEquiv_mixedSpace K x := by
  simpa only [Function.comp_def, InfiniteAdeleRing.homeomorphMixedSpace_apply] using
    (InfiniteAdeleRing.homeomorphMixedSpace K).isOpenEmbedding.comp
      (IsOpenUnits.isOpenEmbedding_unitsVal (M := InfiniteAdeleRing K))

/-- Reading an infinite idele in the mixed space $`\mathbb{R}^{r_1} \times \mathbb{C}^{r_2}` is
measurable. -/
theorem measurable_ringEquiv_mixedSpace_units :
    Measurable fun x : (InfiniteAdeleRing K)ˣ ↦ InfiniteAdeleRing.ringEquiv_mixedSpace K x :=
  (continuous_ringEquiv_mixedSpace_units K).measurable

/-- An infinite idele has positive norm $`\prod_w |x_w|_w` in the mixed space. -/
theorem mixedEmbedding_norm_ringEquiv_mixedSpace_units_pos (x : (InfiniteAdeleRing K)ˣ) :
    0 < mixedEmbedding.norm (InfiniteAdeleRing.ringEquiv_mixedSpace K x) :=
  (mixedEmbedding.norm_nonneg _).lt_of_ne' <|
    (x.isUnit.map (InfiniteAdeleRing.ringEquiv_mixedSpace K)).map mixedEmbedding.norm |>.ne_zero

open scoped Classical in
/-- *The defining equation of $`d^{\times}x_{\infty}`.* Carried to the mixed space
$`\mathbb{R}^{r_1} \times \mathbb{C}^{r_2}`, the Haar measure $`d^{\times}x_{\infty}` on
$`K_{\infty}^x` is {name}`TauCeti.mixedMultHaar`, that is the additive measure $`\mu_{\infty}`
($`dx` at the real places, $`2 dx dy` at the complex places) with density $`\prod_w |x_w|_w^{-1}`
({name}`TauCeti.mixedMultHaar_eq_withDensity`). -/
theorem map_infiniteIdeleHaar :
    (infiniteIdeleHaar K).map
        (fun x : (InfiniteAdeleRing K)ˣ ↦ InfiniteAdeleRing.ringEquiv_mixedSpace K x) =
      mixedMultHaar K := by
  have hcomp : (fun x : (InfiniteAdeleRing K)ˣ ↦ InfiniteAdeleRing.ringEquiv_mixedSpace K x) ∘
      (infiniteIdeleContinuousMulEquiv K).symm =
      Prod.map (fun f w ↦ ((f w : ℝˣ) : ℝ)) (fun g w ↦ ((g w : ℂˣ) : ℂ)) := by
    ext y : 1
    rw [Function.comp_apply, coe_infiniteIdeleContinuousMulEquiv_symm_apply,
      RingEquiv.apply_symm_apply, Prod.map_apply]
  have hℝ : SigmaFinite (realUnitsMultHaar.map Units.val) := by
    rw [map_val_realUnitsMultHaar]
    infer_instance
  have hℂ : SigmaFinite (complexUnitsMultHaar.map Units.val) := by
    rw [map_val_complexUnitsMultHaar]
    infer_instance
  rw [infiniteIdeleHaar_def,
    map_map (measurable_ringEquiv_mixedSpace_units K) (map_continuous _).measurable, hcomp,
    ← map_prod_map _ _ (by fun_prop) (by fun_prop),
    pi_map_pi fun _ ↦ Units.continuous_val.measurable.aemeasurable,
    pi_map_pi fun _ ↦ Units.continuous_val.measurable.aemeasurable]
  simp_rw [map_val_realUnitsMultHaar, map_val_complexUnitsMultHaar]
  rw [mixedMultHaar_def]

open scoped Classical in
/-- *$`d^{\times}x_{\infty}` of a set of units.* For a measurable set {lean}`s` of the mixed space,
the infinite ideles whose image in the mixed space lies in {lean}`s` have $`d^{\times}x_{\infty}`
mass {lean}`TauCeti.mixedMultHaar K s`. -/
theorem infiniteIdeleHaar_preimage {s : Set (mixedSpace K)} (hs : MeasurableSet s) :
    infiniteIdeleHaar K
        ((fun x : (InfiniteAdeleRing K)ˣ ↦ InfiniteAdeleRing.ringEquiv_mixedSpace K x) ⁻¹' s) =
      mixedMultHaar K s := by
  rw [← map_apply (measurable_ringEquiv_mixedSpace_units K) hs, map_infiniteIdeleHaar]

open scoped Classical in
/-- *The unit box of the infinite ideles.* The infinite ideles with $`x_w \in [1, e]` at every real
place and $`1 \le |x_w| \le e` at every complex place have $`d^{\times}x_{\infty}` mass
$`(4\pi)^r_2`; over $`\mathbb{Q}` this is $`[1, e]`, of mass $`1`. -/
theorem infiniteIdeleHaar_box_one_exp_one :
    infiniteIdeleHaar K
        ((fun x : (InfiniteAdeleRing K)ˣ ↦ InfiniteAdeleRing.ringEquiv_mixedSpace K x) ⁻¹'
          (Set.univ.pi (fun _ ↦ Set.Icc 1 (Real.exp 1)) ×ˢ
            Set.univ.pi fun _ ↦ {z : ℂ | ‖z‖ ∈ Set.Icc 1 (Real.exp 1)})) =
      ENNReal.ofReal (4 * Real.pi) ^ nrComplexPlaces K := by
  rw [infiniteIdeleHaar_preimage, mixedMultHaar_box_one_exp_one]
  exact (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).prod
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc.preimage continuous_norm.measurable)

end TauCeti.GlobalNumberFields
