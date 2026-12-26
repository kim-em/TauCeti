/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Haar
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.PiIntegralAdeles
import scripts.DocRoles

set_option doc.verso true

/-!
# Means over the integral vectors $`\hat{O}^n`

Let $`R` be a Dedekind domain with fraction field $`K`, countably many places and finite residue
fields, and let $`\lambda =`
{forward_lean (ns := IsDedekindDomain.FiniteAdeleRing)}`finiteVectorMeasure R K n` be the additive
Haar measure on $`(\mathbb{A}^f)^n` giving the integral vectors $`\hat{O}^n` mass one. This file
restates that normalization for the additive subgroup $`\hat{O}^n =`
{forward_lean (ns := IsDedekindDomain.FiniteAdeleRing)}`piIntegralAdeles R K n`, so that the set
integral over $`\hat{O}^n` against $`\lambda` is a mean: a function constant on $`\hat{O}^n` has
that constant as its integral.

## Main results

* {forward}`IsDedekindDomain.FiniteAdeleRing.finiteVectorMeasure_piIntegralAdeles`,
  {forward}`IsDedekindDomain.FiniteAdeleRing.measureReal_piIntegralAdeles`:
  $`\lambda(\hat{O}^n) = 1`.
* {forward}`IsDedekindDomain.FiniteAdeleRing.setIntegral_piIntegralAdeles_of_forall_eq`: a function
  equal to $`c` on $`\hat{O}^n` has integral $`c` over $`\hat{O}^n`.
-/

public section

noncomputable section

open MeasureTheory

namespace IsDedekindDomain.FiniteAdeleRing

variable (R : Type*) [CommRing R] [IsDedekindDomain R]
  (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
  [Countable (HeightOneSpectrum R)] [∀ v : HeightOneSpectrum R, Finite (R ⧸ v.asIdeal)]
  (n : Type*) [Fintype n]

/-- The integral vectors $`\hat{O}^n` have mass one for the finite vector measure. -/
theorem finiteVectorMeasure_piIntegralAdeles :
    finiteVectorMeasure R K n (piIntegralAdeles R K n) = 1 := by
  rw [coe_piIntegralAdeles]
  exact finiteVectorMeasure_integral R K n

/-- The integral vectors $`\hat{O}^n` have real mass one for the finite vector measure. -/
theorem measureReal_piIntegralAdeles :
    (finiteVectorMeasure R K n).real (piIntegralAdeles R K n) = 1 := by
  rw [Measure.real, finiteVectorMeasure_piIntegralAdeles, ENNReal.toReal_one]

variable {R K n} in
/-- A function that is constantly {lean}`c` on $`\hat{O}^n` has mean {lean}`c` over $`\hat{O}^n`. -/
theorem setIntegral_piIntegralAdeles_of_forall_eq {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [CompleteSpace Y] {g : (n → FiniteAdeleRing R K) → Y} {c : Y}
    (hc : ∀ x ∈ piIntegralAdeles R K n, g x = c) :
    ∫ x in (piIntegralAdeles R K n : Set (n → FiniteAdeleRing R K)), g x
      ∂finiteVectorMeasure R K n = c := by
  rw [setIntegral_congr_fun (isOpen_piIntegralAdeles R K n).measurableSet hc, setIntegral_const,
    measureReal_piIntegralAdeles, one_smul]

end IsDedekindDomain.FiniteAdeleRing
