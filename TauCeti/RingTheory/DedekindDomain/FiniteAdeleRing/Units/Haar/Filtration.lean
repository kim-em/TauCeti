/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.Units.Haar.Filtration
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Units.Haar.Basic
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Units.UnitFiltration
import TauCeti.NumberTheory.LocalField.UnitFiltration.Graded
import scripts.DocRoles

set_option doc.verso true

/-!
# The Haar mass of the finite ideles congruent to one at a place

Let $`R` be a Dedekind domain with fraction field $`K`, countably many places and finite residue
fields, and let $`d^\times x_f` be the Haar measure on the finite ideles giving the
everywhere-integral finite ideles $`\hat{O}^\times = \prod_w \mathcal{O}_w^\times` mass one. Fix a
place $`v` and $`n : \mathbb{N}`. The finite ideles whose component at $`v` lies in the $`n`-th unit
group $`U(K_v,n)` and whose component at every other place lies in $`\mathcal{O}_w^x` form the box
$`\operatorname{unitFiltrationBox}(K, v, n)` of the restricted product, of $`d^\times x_f` mass
$`[U(K_v,0) : U(K_v,n)]^{-1}`: by
{name (full := IsDedekindDomain.FiniteAdeleRing.haarMeasure_integralUnits_eq_map_restrictedHaar)}`haarMeasure_integralUnits_eq_map_restrictedHaar`,
$`d^\times x_f` is the restricted product of the local measures $`d^\times x_w` with
$`d^\times x_w(\mathcal{O}_w^\times) = 1`, so a box with factor $`S` at $`v` and $`\mathcal{O}_w^x`
elsewhere has mass $`\prod_w d^\times x_w(C_w) = d^\times x_v(S)`, where $`C_v = S` and
$`C_w = \mathcal{O}_w^x` for $`w \ne v`. When $`v` has absolute norm $`q` and $`n = m + 1`, the mass
is $`((q - 1) q^m)^{-1}`.

## Main results

* {forward}`IsDedekindDomain.FiniteAdeleRing.haarMeasure_preimage_box_update`: a box with an
  arbitrary factor $`S` at $`v` and $`\mathcal{O}_w^x` elsewhere has mass $`d^\times x_v(S)`.
* {forward}`IsDedekindDomain.FiniteAdeleRing.haarMeasure_unitFiltrationBox`: the box has mass
  $`[U(K_v,0) : U(K_v,n)]^{-1}`.
* {forward}`IsDedekindDomain.FiniteAdeleRing.haarMeasure_unitFiltrationBox_succ`: in positive depth
  $`m + 1` the mass is $`((N v - 1) N v^m)^{-1}`, $`N v = \operatorname{absNorm}(v)`, the absolute
  norm {name}`Ideal.absNorm` of the ideal {name}`IsDedekindDomain.HeightOneSpectrum.asIdeal` of
  $`v`.
-/

public section
noncomputable section

open MeasureTheory Measure RestrictedProduct TauCeti
open scoped RestrictedProduct ENNReal WithZero

namespace IsDedekindDomain.FiniteAdeleRing

open HeightOneSpectrum

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

variable [Countable (HeightOneSpectrum R)] [∀ v : HeightOneSpectrum R, Finite (R ⧸ v.asIdeal)]
  [∀ v : HeightOneSpectrum R, MeasurableSpace (v.adicCompletion K)]
  [∀ v : HeightOneSpectrum R, BorelSpace (v.adicCompletion K)]

variable (R K) in
/-- *The mass of a box with one prescribed factor.* The Haar measure on the finite ideles giving
$`\hat{O}^\times` mass one gives the finite ideles in a set {lean}`S` at the place {lean}`v` and in
$`\mathcal{O}_w^x` at every other place $`w` the mass $`d^\times x_v(S)`, for the Haar measure
$`d^\times x_v` = {lean}`unitsHaar (v.adicCompletion K)` giving $`\mathcal{O}_v^x` mass one. -/
theorem haarMeasure_preimage_box_update [DecidableEq (HeightOneSpectrum R)]
    (v : HeightOneSpectrum R) (S : Set (v.adicCompletion K)ˣ) :
    haarMeasure (integralUnitsPositiveCompacts R K) (unitsContinuousMulEquiv R K ⁻¹'
      box (Function.update (fun w : HeightOneSpectrum R ↦
        ((Submonoid.ofClass (w.adicCompletionIntegers K)).units : Set (w.adicCompletion K)ˣ))
        v S)) =
      unitsHaar (v.adicCompletion K) S := by
  rw [TauCeti.FiniteAdeleRing.haarMeasure_preimage_box R K
    ((Filter.eventually_cofinite_ne v).mono fun w hw ↦ Function.update_of_ne hw _ _),
    finprod_eq_single _ v, Function.update_self]
  intro w hw
  simp [Function.update_of_ne hw]

variable (R K) in
/-- *The mass of the finite ideles congruent to one at {lean}`v`.* The Haar measure on the finite
ideles giving $`\hat{O}^\times` mass one gives the finite ideles in $`U(K_v,n)` at {lean}`v` and in
$`\mathcal{O}_w^x` at every other place $`w` the mass $`[U(K_v,0) : U(K_v,n)]^{-1}`. -/
theorem haarMeasure_unitFiltrationBox (v : HeightOneSpectrum R) (n : ℕ) :
    haarMeasure (integralUnitsPositiveCompacts R K) (unitFiltrationBox K v n) =
      ((unitFiltration (v.adicCompletion K) n).relIndex
        (unitFiltration (v.adicCompletion K) 0) : ℝ≥0∞)⁻¹ := by
  classical
  rw [coe_unitFiltrationBox_eq_preimage_box, haarMeasure_preimage_box_update,
    unitsHaar_unitFiltration]

variable (R K) in
/-- *The mass of the finite ideles congruent to one modulo $`v^{m + 1}`.* If {lean}`v` has absolute
norm $`q` = {lean}`Ideal.absNorm v.asIdeal`, the Haar measure on the finite ideles giving
$`\hat{O}^\times` mass one gives the finite ideles in $`U(K_v,m+1)` at {lean}`v` and in
$`\mathcal{O}_w^x` at every other place the mass $`((q - 1) q^m)^{-1}`. -/
theorem haarMeasure_unitFiltrationBox_succ (v : HeightOneSpectrum R) (m : ℕ) :
    haarMeasure (integralUnitsPositiveCompacts R K) (unitFiltrationBox K v (m + 1)) =
      (((Ideal.absNorm v.asIdeal - 1) * Ideal.absNorm v.asIdeal ^ m : ℕ) : ℝ≥0∞)⁻¹ := by
  rw [haarMeasure_unitFiltrationBox, relIndex_unitFiltration_succ_zero,
    natCard_residueField_adicCompletion_eq_absNorm]

end IsDedekindDomain.FiniteAdeleRing
