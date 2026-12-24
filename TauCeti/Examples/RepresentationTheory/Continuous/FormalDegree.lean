/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Compact.Circle
public import TauCeti.RepresentationTheory.Compact.FormalDegree.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Checks for formal degrees

* _The circle._ For the normalized Haar measure on $`\operatorname{AddCircle}(T)`, the Fourier
  characters $`x \mapsto \operatorname{fourier}(n, x)` (the characters $`z \mapsto z^n` of
  $`\mathbb{T}`) have formal degree $`1`
  ({forward (full := TauCeti.FormalDegreeExamples.hasFormalDegree_fourierRep_one)}`hasFormalDegree_fourierRep_one`,
  {forward (full := TauCeti.FormalDegreeExamples.formalDegree_fourierRep)}`formalDegree_fourierRep`):
  this is the compact-group statement {name}`ContRepresentation.hasFormalDegree_haarProb_finrank` in
  dimension one. Doubling the measure halves the formal degree
  ({forward (full := TauCeti.FormalDegreeExamples.hasFormalDegree_fourierRep_two_smul)}`hasFormalDegree_fourierRep_two_smul`).
* _The real line._ For any Haar measure on $`\mathbb{R}`, no unitary representation of $`\mathbb{R}`
  on $`\mathbb{C}` (a unitary character), continuous in the operator norm, has a formal degree, and
  its {name}`ContRepresentation.formalDegree` is $`0`
  ({forward (full := TauCeti.FormalDegreeExamples.not_hasFormalDegree_real)}`not_hasFormalDegree_real`,
  {forward (full := TauCeti.FormalDegreeExamples.formalDegree_real_eq_zero)}`formalDegree_real_eq_zero`):
  $`|\langle \pi(t) v, w\rangle| = |v| |w|` is constant and $`\mathbb{R}` has infinite Haar measure.
-/

public section

open MeasureTheory TauCeti ContRepresentation

namespace TauCeti.FormalDegreeExamples

section Circle

variable (T : ℝ) [Fact (0 < T)]

/-- The Fourier characters of the circle have formal degree $`1` for normalized Haar measure. -/
theorem hasFormalDegree_fourierRep_one (n : ℤ) :
    HasFormalDegree (fourierRep T n) (haarProb (Multiplicative (AddCircle T))) 1 := by
  simpa using hasFormalDegree_haarProb_finrank (fourierRep T n) (continuous_fourierRep T n)
    (isUnitary_fourierRep T n) (isIrreducible_fourierRep T n)

/-- {lean}`formalDegree (fourierRep T n) (haarProb _) = 1`. -/
@[simp]
theorem formalDegree_fourierRep (n : ℤ) :
    formalDegree (fourierRep T n) (haarProb (Multiplicative (AddCircle T))) = 1 :=
  (hasFormalDegree_fourierRep_one T n).formalDegree_eq

/-- For twice the normalized Haar measure the Fourier characters have formal degree $`1 / 2`. -/
theorem hasFormalDegree_fourierRep_two_smul (n : ℤ) :
    HasFormalDegree (fourierRep T n)
      (ENNReal.ofReal 2 • haarProb (Multiplicative (AddCircle T))) (1 / 2) :=
  (hasFormalDegree_fourierRep_one T n).smul_measure two_pos

end Circle

section Real

variable (μ : Measure (Multiplicative ℝ)) [μ.IsHaarMeasure]
  (π : ContRepresentation ℂ (Multiplicative ℝ) ℂ)

/-- No unitary character of $`\mathbb{R}` has a formal degree for a Haar measure. -/
theorem not_hasFormalDegree_real (hπ : Continuous π) (hunitary : IsUnitary π) (d : ℝ) :
    ¬HasFormalDegree π μ d :=
  not_hasFormalDegree_of_noncompactSpace hπ hunitary d

/-- The formal degree of a unitary character of $`\mathbb{R}` is $`0`: there is none. -/
theorem formalDegree_real_eq_zero (hπ : Continuous π) (hunitary : IsUnitary π) :
    formalDegree π μ = 0 :=
  formalDegree_eq_zero (not_hasFormalDegree_real μ π hπ hunitary)

end Real

end TauCeti.FormalDegreeExamples
