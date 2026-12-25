/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Adeles.NormalizedHaar
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Congruence
public import TauCeti.NumberTheory.NumberField.Global.Ideles.InfiniteHaar
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Basic
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Units.Haar.FormMeasure
import scripts.DocRoles

set_option doc.verso true

/-!
# The normalized Haar measure on the ideles

For a number field $`K`, the normalized Haar measure $`d^{\times}x` on the idele group
$`\mathbb{A}_K^{\times}` is the product of the archimedean factor $`d^{\times}x_{\infty}` on the
infinite ideles $`K_{\infty}^x` ({name}`TauCeti.GlobalNumberFields.infiniteIdeleHaar`: $`dx / |x|`
at the real places and $`2 dx dy / (x^2 + y^2)` at the complex places) and the Haar measure
$`d^{\times}x_f` on the finite ideles $`\mathbb{A}_{K,f}^x` giving the everywhere-integral finite
ideles $`\hat{O}^{\times} = \prod_v \mathcal{O}_v^{\times}` mass one, carried to
$`\mathbb{A}_K^{\times}` by the isomorphism of topological groups
$`\mathbb{A}_K^{\times} \simeq K_{\infty}^{\times} \times \mathbb{A}_{K,f}^{\times}`
({name}`ContinuousMulEquiv.prodUnits`). By
{name}`IsDedekindDomain.FiniteAdeleRing.haarMeasure_integralUnits_eq_map_restrictedHaar`,
$`d^{\times}x_f` is the restricted product of the local Haar measures $`d^{\times}x_v` on $`K_v^x`
with $`d^{\times}x_v(\mathcal{O}_v^{\times}) = 1`, so $`d^{\times}x` is the product of
$`d^{\times}x_{\infty}` and the restricted product of these normalized local measures.

## Main definitions

* {forward}`TauCeti.GlobalNumberFields.ideleHaar` of $`K`: the Haar measure $`d^{\times}x` on
  $`\mathbb{A}_K^{\times}`.

## Main results

* {forward}`TauCeti.GlobalNumberFields.isHaarMeasure_ideleHaar`: $`d^{\times}x` is a Haar measure.
* {forward}`TauCeti.GlobalNumberFields.map_ideleHaar`: carried to
  $`K_{\infty}^x \times \mathbb{A}_{K,f}^x`, $`d^{\times}x` is the product measure of
  $`d^{\times}x_{\infty}` and $`d^{\times}x_f`.
* {forward}`TauCeti.GlobalNumberFields.ideleHaar_eq_map_prod_restrictedHaar`: its finite factor is
  the restricted product of local Haar measures $`d^{\times}x_v` with
  $`d^{\times}x_v(\mathcal{O}_v^{\times}) = 1`.
* {forward}`TauCeti.GlobalNumberFields.ideleHaar_preimage_prod`: the ideles with infinite part in
  $`s` and finite part in $`t` have mass $`d^{\times}x_{\infty}(s) \cdot d^{\times}x_f(t)`.
* {forward}`TauCeti.GlobalNumberFields.ideleHaar_eq_map_prod_restrictedHaar_unitsFormMeasure` and
  {forward}`TauCeti.GlobalNumberFields.ideleHaar_preimage_prod_box`: the finite factors are the form
  measures $`|dx/x|` corrected by $`(1 - (N v)^{-1})^{-1}`, where $`N v` is the residue cardinality.
  On boxes prescribing $`\mathcal{O}_v^x` outside a finite set, all but finitely many corrected
  masses are one.
* {forward}`TauCeti.GlobalNumberFields.ideleHaar_preimage_prod_integralUnits`: $`d^{\times}x` of
  $`\hat{O}^{\times}` times a set $`s` of infinite ideles is $`d^{\times}x_{\infty}(s)`; in the
  mixed space, it is the {name}`TauCeti.mixedMultHaar` mass of the box
  ({forward (full := TauCeti.GlobalNumberFields.ideleHaar_preimage_mixedSpace_prod_integralUnits)}`ideleHaar_preimage_mixedSpace_prod_integralUnits`).
* {forward}`TauCeti.GlobalNumberFields.ideleHaar_box_one_exp_one`: $`\hat{O}^{\times}` times the box
  with $`[1, e]` at the real places and $`1 \le |z| \le e` at the complex places has mass
  $`(4\pi)^r_2`.
* {forward}`TauCeti.GlobalNumberFields.coe_ideleNorm_prodUnits_symm`: on $`(x_{\infty}, x_f)`, the
  idele norm splits as the product of {name}`NumberField.mixedEmbedding.norm` at $`x_{\infty}` and
  {name}`MeasureTheory.distribHaarChar` of $`\mathbb{A}_K^f` at $`x_f`.
* {forward}`TauCeti.GlobalNumberFields.measureReal_integralUnits_inter_finiteIdeleCongruenceNbhd_ne_zero`:
  the intersection of $`\hat{O}^{\times}` with any finite-idele congruence neighbourhood
  $`\operatorname{finiteIdeleCongruenceNbhd}(d)` has nonzero finite-idele Haar measure.
-/
public section

noncomputable section

open MeasureTheory Measure NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
  IsDedekindDomain

namespace TauCeti.GlobalNumberFields

variable (K : Type*) [Field K] [NumberField K]

/-- *The normalized Haar measure $`d^{\times}x` on the ideles*: the product of the archimedean
factor $`d^{\times}x_{\infty}` and the Haar measure on the finite ideles giving
$`\hat{O}^{\times} = \prod_v \mathcal{O}_v^{\times}` mass one, through
$`\mathbb{A}_K^{\times} \simeq K_{\infty}^{\times} \times \mathbb{A}_{K,f}^{\times}`. -/
def ideleHaar : Measure (IdeleGroup (𝓞 K) K) :=
  ((infiniteIdeleHaar K).prod
    (haarMeasure (FiniteAdeleRing.integralUnitsPositiveCompacts (𝓞 K) K))).map
    (ContinuousMulEquiv.prodUnits _ _).symm

theorem ideleHaar_def : ideleHaar K =
    ((infiniteIdeleHaar K).prod
      (haarMeasure (FiniteAdeleRing.integralUnitsPositiveCompacts (𝓞 K) K))).map
      (ContinuousMulEquiv.prodUnits _ _).symm :=
  (rfl)

instance isHaarMeasure_ideleHaar : (ideleHaar K).IsHaarMeasure := by
  rw [ideleHaar_def]
  exact ContinuousMulEquiv.isHaarMeasure_map _ _

/-- *$`d^{\times}x` is a product measure.* Carried to $`K_{\infty}^x \times \mathbb{A}_{K,f}^x`,
$`d^{\times}x` is the product of $`d^{\times}x_{\infty}` and the Haar measure $`d^{\times}x_f`
giving $`\hat{O}^{\times}` mass one. -/
theorem map_ideleHaar :
    (ideleHaar K).map (ContinuousMulEquiv.prodUnits _ _) =
      (infiniteIdeleHaar K).prod
        (haarMeasure (FiniteAdeleRing.integralUnitsPositiveCompacts (𝓞 K) K)) := by
  rw [ideleHaar_def, map_map (map_continuous _).measurable (map_continuous _).measurable,
    ContinuousMulEquiv.self_comp_symm, map_id]

open RestrictedProduct in
/-- *The finite factor of $`d^{\times}x` is a restricted product.* For local Haar measures $`\mu v`
on $`K_v^x` with $`\mu v (\mathcal{O}_v^x) = 1` at every finite place, $`d^{\times}x` is the product
of $`d^{\times}x_{\infty}` and the restricted product of the $`\mu v`, carried to
$`\mathbb{A}_K^{\times}` by
$`\mathbb{A}_K^{\times} \simeq K_{\infty}^{\times} \times \Pi^{r}_v [K_v^{\times}, \mathcal{O}_v^{\times}]`.
-/
theorem ideleHaar_eq_map_prod_restrictedHaar
    [∀ v : HeightOneSpectrum (𝓞 K), MeasurableSpace (v.adicCompletion K)]
    [∀ v : HeightOneSpectrum (𝓞 K), BorelSpace (v.adicCompletion K)]
    (μ : ∀ v : HeightOneSpectrum (𝓞 K), Measure (v.adicCompletion K)ˣ) [∀ v, (μ v).IsHaarMeasure]
    (hμ : ∀ v, μ v (Submonoid.ofClass (v.adicCompletionIntegers K)).units = 1) :
    ideleHaar K = ((infiniteIdeleHaar K).prod
      ((restrictedHaar (fun v : HeightOneSpectrum (𝓞 K) ↦
        (Submonoid.ofClass (v.adicCompletionIntegers K)).units) μ (.of_forall hμ)).map
          (FiniteAdeleRing.unitsContinuousMulEquiv (𝓞 K) K).symm)).map
      (ContinuousMulEquiv.prodUnits _ _).symm := by
  rw [ideleHaar_def, FiniteAdeleRing.haarMeasure_integralUnits_eq_map_restrictedHaar _ K μ hμ]

variable {K}

/-- *$`d^{\times}x` of a product set.* The ideles whose infinite part lies in {lean}`s` and whose
finite part lies in {lean}`t` have mass $`d^{\times}x_{\infty}(s) \cdot d^{\times}x_f(t)`. -/
theorem ideleHaar_preimage_prod (s : Set (InfiniteAdeleRing K)ˣ)
    (t : Set (FiniteAdeleRing (𝓞 K) K)ˣ) :
    ideleHaar K (ContinuousMulEquiv.prodUnits _ _ ⁻¹' s ×ˢ t) =
      infiniteIdeleHaar K s *
        haarMeasure (FiniteAdeleRing.integralUnitsPositiveCompacts (𝓞 K) K) t := by
  rw [← prod_prod, ← map_ideleHaar]
  exact ((ContinuousMulEquiv.prodUnits _ _).toHomeomorph.measurableEmbedding.map_apply _ _).symm

section FormMeasure

open scoped ENNReal

variable [∀ v : HeightOneSpectrum (𝓞 K), MeasurableSpace (v.adicCompletion K)]
  [∀ v : HeightOneSpectrum (𝓞 K), BorelSpace (v.adicCompletion K)]

variable (K) in
/-- The normalized idele measure is the product of its archimedean part and the restricted
product of the local form measures $`|dx/x|` with convergence factors $`(1 - (N v)^{-1})^{-1}`.
Here $`dx` gives $`\mathcal{O}_v` mass one and $`N v` is the residue cardinality. -/
theorem ideleHaar_eq_map_prod_restrictedHaar_unitsFormMeasure :
    ideleHaar K = ((infiniteIdeleHaar K).prod
      ((restrictedHaar (fun v : HeightOneSpectrum (𝓞 K) ↦
        (Submonoid.ofClass (v.adicCompletionIntegers K)).units)
        (fun v ↦ (1 - (Ideal.absNorm v.asIdeal : ℝ≥0∞)⁻¹)⁻¹ •
          unitsFormMeasure (v.adicCompletion K) (localAddHaar (v.adicCompletion K)))
        (hμ := fun v ↦ by
          rw [← v.unitsHaar_adicCompletion_eq_smul_unitsFormMeasure]
          infer_instance)
        ((FiniteAdeleRing.eventually_smul_unitsFormMeasure_eq_one_iff _ K _).mpr
          (.of_forall fun _ ↦ rfl))).map
          (FiniteAdeleRing.unitsContinuousMulEquiv (𝓞 K) K).symm)).map
      (ContinuousMulEquiv.prodUnits _ _).symm := by
  simpa only [← HeightOneSpectrum.unitsHaar_adicCompletion_eq_smul_unitsFormMeasure] using
    ideleHaar_eq_map_prod_restrictedHaar K (fun v ↦ unitsHaar (v.adicCompletion K))
      (fun v ↦ v.unitsHaar_units_adicCompletionIntegers)

/-- For a box with $`C v = \mathcal{O}_v^x` outside a finite set, the normalized idele measure is
the archimedean mass times the product of the corrected local form masses. The cofinite condition
makes all but finitely many corrected factors equal to one. -/
theorem ideleHaar_preimage_prod_box (s : Set (InfiniteAdeleRing K)ˣ)
    {C : ∀ v : HeightOneSpectrum (𝓞 K), Set (v.adicCompletion K)ˣ}
    (hC : ∀ᶠ v in Filter.cofinite, C v = (Submonoid.ofClass (v.adicCompletionIntegers K)).units) :
    ideleHaar K (ContinuousMulEquiv.prodUnits _ _ ⁻¹' s ×ˢ
        (FiniteAdeleRing.unitsContinuousMulEquiv (𝓞 K) K ⁻¹' RestrictedProduct.box C)) =
      infiniteIdeleHaar K s * ∏ᶠ v, (1 - (Ideal.absNorm v.asIdeal : ℝ≥0∞)⁻¹)⁻¹ *
        unitsFormMeasure (v.adicCompletion K) (localAddHaar (v.adicCompletion K)) (C v) := by
  rw [ideleHaar_preimage_prod,
    FiniteAdeleRing.haarMeasure_preimage_box_eq_finprod_unitsFormMeasure _ K hC]

end FormMeasure

/-- *$`d^{\times}x` of $`\hat{O}^{\times}` times a set of infinite ideles.* The ideles with infinite
part in {lean}`s` and every finite component in $`\mathcal{O}_v^x` have mass
$`d^{\times}x_{\infty}(s)`. -/
theorem ideleHaar_preimage_prod_integralUnits (s : Set (InfiniteAdeleRing K)ˣ) :
    ideleHaar K
        (ContinuousMulEquiv.prodUnits _ _ ⁻¹' s ×ˢ (FiniteAdeleRing.integralUnits (𝓞 K) K)) =
      infiniteIdeleHaar K s := by
  rw [ideleHaar_preimage_prod, ← FiniteAdeleRing.coe_integralUnitsPositiveCompacts,
    haarMeasure_self, mul_one]

open scoped Classical in
/-- *$`d^{\times}x` of $`\hat{O}^{\times}` times a box at infinity.* For a measurable set {lean}`s`
of the mixed space $`\mathbb{R}^{r_1} \times \mathbb{C}^{r_2}`, the ideles whose infinite part lies
in {lean}`s` and whose finite components are all units $`\mathcal{O}_v^x` have mass
{lean}`TauCeti.mixedMultHaar K s`, the archimedean volume of {lean}`s`. -/
theorem ideleHaar_preimage_mixedSpace_prod_integralUnits {s : Set (mixedSpace K)}
    (hs : MeasurableSet s) :
    ideleHaar K (ContinuousMulEquiv.prodUnits _ _ ⁻¹'
        ((fun x : (InfiniteAdeleRing K)ˣ ↦ InfiniteAdeleRing.ringEquiv_mixedSpace K x) ⁻¹' s) ×ˢ
          (FiniteAdeleRing.integralUnits (𝓞 K) K)) =
      mixedMultHaar K s := by
  rw [ideleHaar_preimage_prod_integralUnits, infiniteIdeleHaar_preimage K hs]

open scoped Classical in
/-- *The unit box of the ideles.* The ideles with every finite component in $`\mathcal{O}_v^x`,
$`x_w \in [1, e]` at every real place and $`1 \le |x_w| \le e` at every complex place have
$`d^{\times}x` mass $`(4\pi)^r_2`. -/
theorem ideleHaar_box_one_exp_one :
    ideleHaar K (ContinuousMulEquiv.prodUnits _ _ ⁻¹'
        ((fun x : (InfiniteAdeleRing K)ˣ ↦ InfiniteAdeleRing.ringEquiv_mixedSpace K x) ⁻¹'
          (Set.univ.pi (fun _ ↦ Set.Icc 1 (Real.exp 1)) ×ˢ
            Set.univ.pi fun _ ↦ {z : ℂ | ‖z‖ ∈ Set.Icc 1 (Real.exp 1)})) ×ˢ
          (FiniteAdeleRing.integralUnits (𝓞 K) K)) =
      ENNReal.ofReal (4 * Real.pi) ^ nrComplexPlaces K := by
  rw [ideleHaar_preimage_prod_integralUnits, infiniteIdeleHaar_box_one_exp_one]

section NormAndCutoff

open scoped NNReal NumberField.AdeleRing

open scoped Classical in
/-- Through {name}`ContinuousMulEquiv.prodUnits`, the idele norm splits as the product of the
mixed-space norm on the infinite component and the Haar module {name}`distribHaarChar` on the finite
component. -/
theorem coe_ideleNorm_prodUnits_symm (x : (InfiniteAdeleRing K)ˣ × 𝔸ᶠ[K]ˣ) :
    ((ideleNorm (((ContinuousMulEquiv.prodUnits (InfiniteAdeleRing K) 𝔸ᶠ[K]).symm x :
        IdeleGroup (𝓞 K) K)) : ℝ≥0) : ℝ) =
      mixedEmbedding.norm (InfiniteAdeleRing.ringEquiv_mixedSpace K x.1) *
        (distribHaarChar 𝔸ᶠ[K] x.2 : ℝ) := by
  rw [coe_ideleNorm_eq_mixedEmbedding_norm_mul, distribHaarChar_finiteAdeleRing]
  have hfin : ((∏ᶠ v : HeightOneSpectrum (𝓞 K), ‖(x.2 : 𝔸ᶠ[K]) v‖₊ : ℝ≥0) : ℝ) =
      ∏ᶠ v : HeightOneSpectrum (𝓞 K), ‖(x.2 : 𝔸ᶠ[K]) v‖ :=
    ((NNReal.toRealHom : ℝ≥0 →* ℝ).map_finprod_of_injective NNReal.coe_injective
      (fun v : HeightOneSpectrum (𝓞 K) ↦ ‖(x.2 : 𝔸ᶠ[K]) v‖₊))
  rw [hfin]
  congr 1
  refine finprod_congr fun v ↦ ?_
  simp [HeightOneSpectrum.coe_ideleFiniteCoord]

/-- For every finite idele {lean}`d`, the open neighbourhood $`\hat{O}^{\times} \cap`
{lean}`finiteIdeleCongruenceNbhd d` of $`1` has nonzero finite-idele Haar measure. -/
theorem measureReal_integralUnits_inter_finiteIdeleCongruenceNbhd_ne_zero (d : 𝔸ᶠ[K]ˣ) :
    (haarMeasure (FiniteAdeleRing.integralUnitsPositiveCompacts (𝓞 K) K)).real
      ((FiniteAdeleRing.integralUnits (𝓞 K) K : Set 𝔸ᶠ[K]ˣ) ∩
        finiteIdeleCongruenceNbhd d) ≠ 0 := by
  set μ := haarMeasure (FiniteAdeleRing.integralUnitsPositiveCompacts (𝓞 K) K)
  have hopen : IsOpen
      ((FiniteAdeleRing.integralUnits (𝓞 K) K : Set 𝔸ᶠ[K]ˣ) ∩ finiteIdeleCongruenceNbhd d) :=
    (isOpen_integralUnits (𝓞 K) K).inter (isOpen_finiteIdeleCongruenceNbhd d)
  have h1 : (1 : 𝔸ᶠ[K]ˣ) ∈
      (FiniteAdeleRing.integralUnits (𝓞 K) K : Set 𝔸ᶠ[K]ˣ) ∩ finiteIdeleCongruenceNbhd d :=
    ⟨one_mem _, by simp [zero_mem]⟩
  have hpos : 0 < μ
      ((FiniteAdeleRing.integralUnits (𝓞 K) K : Set 𝔸ᶠ[K]ˣ) ∩ finiteIdeleCongruenceNbhd d) :=
    hopen.measure_pos μ ⟨1, h1⟩
  have hfin : μ
      ((FiniteAdeleRing.integralUnits (𝓞 K) K : Set 𝔸ᶠ[K]ˣ) ∩ finiteIdeleCongruenceNbhd d) < ⊤ :=
    (measure_mono Set.inter_subset_left).trans_lt
      (isCompact_integralUnits (𝓞 K) K).measure_lt_top
  exact (ENNReal.toReal_pos hpos.ne' hfin.ne).ne'

end NormAndCutoff

end TauCeti.GlobalNumberFields
