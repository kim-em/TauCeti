/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Constructions.Polish.Units
public import TauCeti.MeasureTheory.Measure.Haar.RestrictedProduct.Basic
public import TauCeti.NumberTheory.LocalField.Topology
public import TauCeti.NumberTheory.LocalField.Units.Haar.Basic
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.BorelSpace
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.ClassGroup
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Topology
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Units
import scripts.DocRoles

set_option doc.verso true

/-!
# The normalized Haar measure on the finite ideles

Let $`R` be a Dedekind domain with fraction field $`K`, countably many places and finite residue
fields, for instance the ring of integers of a number field. The everywhere-integral finite ideles
$`\hat{\mathcal{O}}^x = \prod_v \mathcal{O}_v^x`
({name}`IsDedekindDomain.FiniteAdeleRing.integralUnits`) are a compact open subgroup of the finite
idele group $`\mathbb{A}^{fx}`, so there is exactly one Haar measure $`d^\times x_f` on
$`\mathbb{A}^{fx}` with $`d^\times x_f(\hat{\mathcal{O}}^x) = 1`, namely Mathlib's
{name}`MeasureTheory.Measure.haarMeasure` at $`\hat{\mathcal{O}}^x`. This file shows that it is the
restricted product of the local Haar measures $`d^\times x_v` on $`K_v^x` normalized by
$`d^\times x_v(\mathcal{O}_v^x) = 1`, carried to $`\mathbb{A}^{fx}` by the isomorphism of
topological groups {name}`IsDedekindDomain.FiniteAdeleRing.unitsContinuousMulEquiv` between the
finite ideles and the restricted product of the $`K_v^x` with respect to the $`\mathcal{O}_v^x`.
This is the finite part of the normalized Haar measure on the ideles; it is the multiplicative
counterpart of
{name (scope := "TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Haar")}`IsDedekindDomain.FiniteAdeleRing.addHaarMeasure_eq_restrictedAddHaar`
for the finite adeles.

## Main definitions

* {forward}`IsDedekindDomain.FiniteAdeleRing.integralUnitsPositiveCompacts`: the everywhere-integral
  finite ideles $`\hat{\mathcal{O}}^x` as a compact set with nonempty interior, at which
  {name (full := MeasureTheory.Measure.haarMeasure)}`haarMeasure` is normalized.

## Main results

* {forward}`IsDedekindDomain.FiniteAdeleRing.haarMeasure_integralUnits_eq_map_restrictedHaar`: the
  Haar measure on the finite ideles giving $`\hat{\mathcal{O}}^x` mass one is the restricted product
  of local Haar measures giving each $`\mathcal{O}_v^x` mass one.
* {forward}`IsDedekindDomain.HeightOneSpectrum.unitsHaar_units_adicCompletionIntegers`: the
  normalized local Haar measure gives $`\mathcal{O}_v^x` mass one.
* {forward}`TauCeti.FiniteAdeleRing.haarMeasure_preimage_box`: if $`C v = \mathcal{O}_v^x` outside a
  finite set, the corresponding box of finite ideles has mass $`\prod_v d^\times x_v(C(v))`.

## References

* V. Platonov, A. Rapinchuk and I. Rapinchuk, _Algebraic Groups and Number Theory_, Vol. 1,
  2nd ed., Cambridge University Press (2023), Lemma 3.63 and the measure construction following
  it, pp. 188–189.
-/

public section
noncomputable section

open MeasureTheory Measure RestrictedProduct TauCeti
open scoped RestrictedProduct

namespace IsDedekindDomain.FiniteAdeleRing

open HeightOneSpectrum

variable (R : Type*) [CommRing R] [IsDedekindDomain R]
variable (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]

section PositiveCompacts

variable [∀ v : HeightOneSpectrum R, Finite (R ⧸ v.asIdeal)]

/-- The everywhere-integral finite ideles $`\hat{\mathcal{O}}^x = \prod_v \mathcal{O}_v^x`, as a
compact set with nonempty interior: they form a compact open subgroup of the finite ideles.
Mathlib's {name}`MeasureTheory.Measure.haarMeasure` at this set is the Haar measure on the finite
ideles giving $`\hat{\mathcal{O}}^x` mass one. -/
def integralUnitsPositiveCompacts : TopologicalSpace.PositiveCompacts 𝔸ᶠ[R, K]ˣ where
  carrier := integralUnits R K
  isCompact' := isCompact_integralUnits R K
  interior_nonempty' := ⟨1, by
    rw [(isOpen_integralUnits R K).interior_eq]
    exact one_mem _⟩

/-- The compact set {lean}`integralUnitsPositiveCompacts R K` is the set of everywhere-integral
finite ideles. -/
@[simp]
theorem coe_integralUnitsPositiveCompacts :
    (integralUnitsPositiveCompacts R K : Set 𝔸ᶠ[R, K]ˣ) = integralUnits R K :=
  (rfl)

end PositiveCompacts

variable [Countable (HeightOneSpectrum R)] [∀ v : HeightOneSpectrum R, Finite (R ⧸ v.asIdeal)]
  [∀ v : HeightOneSpectrum R, MeasurableSpace (v.adicCompletion K)]
  [∀ v : HeightOneSpectrum R, BorelSpace (v.adicCompletion K)]

/-- *The normalized Haar measure on the finite ideles is a restricted product.* The Haar measure on
the finite ideles giving the everywhere-integral finite ideles $`\hat{\mathcal{O}}^x` mass one is
the restricted product of local Haar measures $`\mu v` on $`K_v^x` with
$`\mu v \mathcal{O}_v^x = 1`, carried to the finite ideles by {name}`unitsContinuousMulEquiv`. -/
theorem haarMeasure_integralUnits_eq_map_restrictedHaar
    (μ : ∀ v : HeightOneSpectrum R, Measure (v.adicCompletion K)ˣ) [∀ v, (μ v).IsHaarMeasure]
    (hμ : ∀ v, μ v (Submonoid.ofClass (v.adicCompletionIntegers K)).units = 1) :
    haarMeasure (integralUnitsPositiveCompacts R K) =
      (restrictedHaar (fun v : HeightOneSpectrum R ↦
        (Submonoid.ofClass (v.adicCompletionIntegers K)).units) μ (.of_forall hμ)).map
          (unitsContinuousMulEquiv R K).symm := by
  refine (haarMeasure_eq_iff (integralUnitsPositiveCompacts R K) _).2 ?_
  rw [coe_integralUnitsPositiveCompacts,
    map_apply (map_continuous (unitsContinuousMulEquiv R K).symm).measurable
      (isOpen_integralUnits R K).measurableSet, ← preimage_unitsContinuousMulEquiv_box,
    ← Set.preimage_comp]
  simp [hμ]

end IsDedekindDomain.FiniteAdeleRing

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- At a place with finite residue field, the normalized multiplicative Haar measure gives
mass one to the units of the completed integer ring. -/
@[simp]
theorem IsDedekindDomain.HeightOneSpectrum.unitsHaar_units_adicCompletionIntegers
    (v : HeightOneSpectrum R) [Finite (R ⧸ v.asIdeal)]
    [MeasurableSpace (v.adicCompletion K)] [BorelSpace (v.adicCompletion K)] :
    unitsHaar (v.adicCompletion K) (Submonoid.ofClass (v.adicCompletionIntegers K)).units = 1 := by
  rw [v.units_adicCompletionIntegers_eq_unitFiltration_zero, unitsHaar_unitFiltration_zero]

namespace TauCeti.FiniteAdeleRing

variable (R K) [Countable (HeightOneSpectrum R)] [∀ v : HeightOneSpectrum R, Finite (R ⧸ v.asIdeal)]
  [∀ v : HeightOneSpectrum R, MeasurableSpace (v.adicCompletion K)]
  [∀ v : HeightOneSpectrum R, BorelSpace (v.adicCompletion K)]

/-- The Haar measure on the finite ideles giving $`\hat{\mathcal{O}}^x` mass one assigns to any box
whose factors are $`\mathcal{O}_v^x` outside a finite set the product of the normalized local
masses. -/
theorem haarMeasure_preimage_box {C : ∀ v : HeightOneSpectrum R, Set (v.adicCompletion K)ˣ}
    (hC : ∀ᶠ v in Filter.cofinite, C v = (Submonoid.ofClass (v.adicCompletionIntegers K)).units) :
    haarMeasure (integralUnitsPositiveCompacts R K) (unitsContinuousMulEquiv R K ⁻¹' box C) =
      ∏ᶠ v, unitsHaar (v.adicCompletion K) (C v) := by
  have he : MeasurableEmbedding (unitsContinuousMulEquiv R K).symm :=
    (unitsContinuousMulEquiv R K).symm.toHomeomorph.measurableEmbedding
  rw [haarMeasure_integralUnits_eq_map_restrictedHaar R K _
    (fun v ↦ v.unitsHaar_units_adicCompletionIntegers), he.map_apply,
    Function.LeftInverse.preimage_preimage (unitsContinuousMulEquiv R K).apply_symm_apply,
    restrictedHaar_box_eq_finprod _ _ _ hC]

end TauCeti.FiniteAdeleRing
