/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.SpectralObject.StrongConvergence
import TauCeti.Algebra.Homology.SpectralSequence.FiniteConvergence
import scripts.DocRoles

set_option doc.verso true

/-!
# Mathlib's quadrant spectral sequences converge strongly

Let $`X` be a spectral object indexed by {name}`EInt` in an abelian category. Besides the spectral
sequence {name}`CategoryTheory.Abelian.SpectralObject.spectralSequence` of $`X` with
{name}`CategoryTheory.Abelian.SpectralObject.coreE₂Cohomological` on
$`\mathbb{Z} \times \mathbb{Z}`, Mathlib builds two spectral sequences on
$`\mathbb{N} \times \mathbb{N}` from the same objects $`E^n(i_0 \le i_1 \le i_2 \le i_3)`:

* {name}`CategoryTheory.Abelian.SpectralObject.spectralSequence` of $`X` with
  {name}`CategoryTheory.Abelian.SpectralObject.coreE₂CohomologicalNat`, the first-quadrant $`E_2`
  cohomological spectral sequence, which exists under Mathlib's class
  {name (full := CategoryTheory.Abelian.SpectralObject.HasSpectralSequence)}`HasSpectralSequence`,
  for instance when {name}`CategoryTheory.Abelian.SpectralObject.IsFirstQuadrant` holds for $`X`;
  its object at $`(p, q)` on page $`r` is the object at $`(p, q)` on page $`r` on
  $`\mathbb{Z} \times \mathbb{Z}`
  ({forward}`CategoryTheory.Abelian.SpectralObject.spectralSequenceCohomologicalNatPageXIso`);
* {name}`CategoryTheory.Abelian.SpectralObject.spectralSequence` of $`X` with
  {name}`CategoryTheory.Abelian.SpectralObject.coreE₂HomologicalNat`, the first-quadrant $`E_2`
  homological spectral sequence, which exists under
  {name (full := CategoryTheory.Abelian.SpectralObject.HasSpectralSequence)}`HasSpectralSequence`,
  for instance when {name}`CategoryTheory.Abelian.SpectralObject.IsThirdQuadrant` holds for $`X`;
  its object at $`(p, q)` on page $`r` is the object at $`(-p, -q)` on page $`r` on
  $`\mathbb{Z} \times \mathbb{Z}`
  ({forward}`CategoryTheory.Abelian.SpectralObject.spectralSequenceHomologicalNatPageXIso`).

This file proves that both converge strongly in every degree to the filtered abutment
{name}`CategoryTheory.Abelian.SpectralObject.filteredAbutment` of $`X`, which in degree $`n` filters
$`H^n(\bot \le \top)`, whose step $`p` in degree $`n` is the image of
$`H^n(\bot \le n - p + 1)`. The first converges with the bidegree assignment
$`(p, q) \mapsto (p, p + q)`
({forward}`CategoryTheory.Abelian.SpectralObject.strongConvergenceOfIsFirstQuadrant`). Its
filtration in degree $`n` is the whole abutment from step $`0` down and zero from step $`n + 1` up.
The second converges with the assignment $`(p, q) \mapsto (-p, -p - q)` in cohomological degrees
({forward}`CategoryTheory.Abelian.SpectralObject.strongConvergenceOfIsThirdQuadrant`), so that the
position $`(p, q)` carries the graded piece $`gr^{-p} H^{-p-q}`.

The route goes through the spectral sequence on $`\mathbb{Z} \times \mathbb{Z}`, which converges
strongly by {name}`CategoryTheory.Abelian.SpectralObject.strongConvergenceOfHasConvergenceBounds`,
first- and third-quadrant spectral objects having convergence bounds in every degree. A position
$`(p, q)` of $`\mathbb{N} \times \mathbb{N}` stabilises in the spectral sequence on
$`\mathbb{N} \times \mathbb{N}` from the page $`p + q + 2` on, because no differential of a later
page can leave or enter it inside $`\mathbb{N} \times \mathbb{N}`, and the corresponding position of
$`\mathbb{Z} \times \mathbb{Z}` stabilises from the same page by the convergence bounds. The two
limit pages are therefore the common object of that page, and the graded pieces of the abutment not
reached from $`\mathbb{N} \times \mathbb{N}` vanish by the convergence bounds.

This is the spectral-object form of the Stacks Project, Tag 0BK5, Lemma 24.13, for first- and
third-quadrant spectral sequences.

## Main definitions

* {forward}`CategoryTheory.Abelian.SpectralObject.strongConvergenceOfIsFirstQuadrant`,
  {forward}`CategoryTheory.Abelian.SpectralObject.strongConvergenceOfIsThirdQuadrant`: the strong
  convergence structures of the two spectral sequences on $`\mathbb{N} \times \mathbb{N}`.
* {forward}`CategoryTheory.Abelian.SpectralObject.spectralSequenceCohomologicalNatLimitPageIsoGr`,
  {forward}`CategoryTheory.Abelian.SpectralObject.spectralSequenceHomologicalNatLimitPageIsoGr`:
  their comparisons of the limit page with the graded abutment.

## Main results

* {forward}`CategoryTheory.Abelian.SpectralObject.filteredAbutment_step_eq_top_of_isFirstQuadrant`,
  {forward}`CategoryTheory.Abelian.SpectralObject.filteredAbutment_step_eq_bot_of_isFirstQuadrant`:
  for a first-quadrant spectral object, $`F^0 H^n = H^n` and $`F^{n+1} H^n = 0`.
-/

public section

open CategoryTheory Limits Opposite

namespace CategoryTheory.Abelian.SpectralObject

variable {C : Type*} [Category* C] [Abelian C] (X : SpectralObject C EInt)

section PageX

/-- At a position $`(p, q)` of $`\mathbb{N} \times \mathbb{N}`, the object of page {lean}`r` of the
spectral sequence of the recipe {name}`coreE₂CohomologicalNat` is the object at $`(p, q)` of page
{lean}`r` of the spectral sequence of {name}`coreE₂Cohomological`: both are
$`E^{p+q}(q - r + 2 \le q \le q + 1 \le q + r - 1)`. -/
noncomputable def spectralSequenceCohomologicalNatPageXIso
    [X.HasSpectralSequence coreE₂CohomologicalNat] (r : ℤ) (hr : 2 ≤ r) (pq : ℕ × ℕ) :
    ((X.spectralSequence coreE₂CohomologicalNat).page r hr).X pq ≅
      ((X.spectralSequence coreE₂Cohomological).page r hr).X ((pq.1 : ℤ), (pq.2 : ℤ)) :=
  X.spectralSequencePageXIso coreE₂CohomologicalNat r hr pq ((pq.2 - r + 2 : ℤ) : EInt)
      ((pq.2 : ℤ) : EInt) ((pq.2 + 1 : ℤ) : EInt) ((pq.2 + r - 1 : ℤ) : EInt)
      (by simp) (by simp) (by simp) (by simp)
      (pq.1 + pq.2 - 1) (pq.1 + pq.2) (pq.1 + pq.2 + 1) (by simp) ≪≫
    (X.spectralSequencePageXIso coreE₂Cohomological r hr _ ((pq.2 - r + 2 : ℤ) : EInt)
      ((pq.2 : ℤ) : EInt) ((pq.2 + 1 : ℤ) : EInt) ((pq.2 + r - 1 : ℤ) : EInt)
      (by simp) (by simp) (by simp) (by simp)
      (pq.1 + pq.2 - 1) (pq.1 + pq.2) (pq.1 + pq.2 + 1) (by simp)).symm

/-- Read through Mathlib's identifications of the two page objects with the same object {name}`E`,
{name}`spectralSequenceCohomologicalNatPageXIso` is the identity. -/
@[reassoc (attr := simp)]
lemma spectralSequenceCohomologicalNatPageXIso_hom_comp
    [X.HasSpectralSequence coreE₂CohomologicalNat] (r : ℤ) (hr : 2 ≤ r) (pq : ℕ × ℕ) :
    (X.spectralSequenceCohomologicalNatPageXIso r hr pq).hom ≫
      (X.spectralSequencePageXIso coreE₂Cohomological r hr _ ((pq.2 - r + 2 : ℤ) : EInt)
        ((pq.2 : ℤ) : EInt) ((pq.2 + 1 : ℤ) : EInt) ((pq.2 + r - 1 : ℤ) : EInt)
        (by simp) (by simp) (by simp) (by simp)
        (pq.1 + pq.2 - 1) (pq.1 + pq.2) (pq.1 + pq.2 + 1) (by simp)).hom =
      (X.spectralSequencePageXIso coreE₂CohomologicalNat r hr pq ((pq.2 - r + 2 : ℤ) : EInt)
        ((pq.2 : ℤ) : EInt) ((pq.2 + 1 : ℤ) : EInt) ((pq.2 + r - 1 : ℤ) : EInt)
        (by simp) (by simp) (by simp) (by simp)
        (pq.1 + pq.2 - 1) (pq.1 + pq.2) (pq.1 + pq.2 + 1) (by simp)).hom := by
  simp [spectralSequenceCohomologicalNatPageXIso]

/-- At a position $`(p, q)` of $`\mathbb{N} \times \mathbb{N}`, the object of page {lean}`r` of the
spectral sequence of the recipe {name}`coreE₂HomologicalNat` is the object at $`(-p, -q)` of page
{lean}`r` of the spectral sequence of {name}`coreE₂Cohomological`: both are
$`E^{-p-q}(-q - r + 2 \le -q \le -q + 1 \le -q + r - 1)`. -/
noncomputable def spectralSequenceHomologicalNatPageXIso
    [X.HasSpectralSequence coreE₂HomologicalNat] (r : ℤ) (hr : 2 ≤ r) (pq : ℕ × ℕ) :
    ((X.spectralSequence coreE₂HomologicalNat).page r hr).X pq ≅
      ((X.spectralSequence coreE₂Cohomological).page r hr).X (-(pq.1 : ℤ), -(pq.2 : ℤ)) :=
  X.spectralSequencePageXIso coreE₂HomologicalNat r hr pq ((-pq.2 - r + 2 : ℤ) : EInt)
      ((-pq.2 : ℤ) : EInt) ((-pq.2 + 1 : ℤ) : EInt) ((-pq.2 + r - 1 : ℤ) : EInt)
      (by simp) (by simp) (by simp) (by simp)
      (-pq.1 - pq.2 - 1) (-pq.1 - pq.2) (-pq.1 - pq.2 + 1) (by simp) ≪≫
    (X.spectralSequencePageXIso coreE₂Cohomological r hr _ ((-pq.2 - r + 2 : ℤ) : EInt)
      ((-pq.2 : ℤ) : EInt) ((-pq.2 + 1 : ℤ) : EInt) ((-pq.2 + r - 1 : ℤ) : EInt)
      (by simp) (by simp) (by simp) (by simp)
      (-pq.1 - pq.2 - 1) (-pq.1 - pq.2) (-pq.1 - pq.2 + 1) (by simp; lia)).symm

/-- Read through Mathlib's identifications of the two page objects with the same object {name}`E`,
{name}`spectralSequenceHomologicalNatPageXIso` is the identity. -/
@[reassoc (attr := simp)]
lemma spectralSequenceHomologicalNatPageXIso_hom_comp
    [X.HasSpectralSequence coreE₂HomologicalNat] (r : ℤ) (hr : 2 ≤ r) (pq : ℕ × ℕ) :
    (X.spectralSequenceHomologicalNatPageXIso r hr pq).hom ≫
      (X.spectralSequencePageXIso coreE₂Cohomological r hr _ ((-pq.2 - r + 2 : ℤ) : EInt)
        ((-pq.2 : ℤ) : EInt) ((-pq.2 + 1 : ℤ) : EInt) ((-pq.2 + r - 1 : ℤ) : EInt)
        (by simp) (by simp) (by simp) (by simp)
        (-pq.1 - pq.2 - 1) (-pq.1 - pq.2) (-pq.1 - pq.2 + 1) (by simp; lia)).hom =
      (X.spectralSequencePageXIso coreE₂HomologicalNat r hr pq ((-pq.2 - r + 2 : ℤ) : EInt)
        ((-pq.2 : ℤ) : EInt) ((-pq.2 + 1 : ℤ) : EInt) ((-pq.2 + r - 1 : ℤ) : EInt)
        (by simp) (by simp) (by simp) (by simp)
        (-pq.1 - pq.2 - 1) (-pq.1 - pq.2) (-pq.1 - pq.2 + 1) (by simp)).hom := by
  simp [spectralSequenceHomologicalNatPageXIso]

/-- The spectral sequence of the recipe {name}`coreE₂CohomologicalNat` on
$`\mathbb{N} \times \mathbb{N}` stabilises at $`(p, q)` from page $`p + q + 2`. -/
lemma stabilisesAt_spectralSequenceCohomologicalNat
    [X.HasSpectralSequence coreE₂CohomologicalNat] (pq : ℕ × ℕ) :
    (X.spectralSequence coreE₂CohomologicalNat).StabilisesAt pq (pq.1 + pq.2 + 2) (by lia) :=
  SpectralSequence.stabilisesAt_of_cohomologicalNat _ pq _ (by lia) (by lia)

/-- The spectral sequence of the recipe {name}`coreE₂HomologicalNat` on
$`\mathbb{N} \times \mathbb{N}` stabilises at $`(p, q)` from page $`p + q + 2`. -/
lemma stabilisesAt_spectralSequenceHomologicalNat
    [X.HasSpectralSequence coreE₂HomologicalNat] (pq : ℕ × ℕ) :
    (X.spectralSequence coreE₂HomologicalNat).StabilisesAt pq (pq.1 + pq.2 + 2) (by lia) :=
  SpectralSequence.stabilisesAt_of_homologicalNat _ pq _ (by lia) (by lia)

end PageX

section FirstQuadrant

variable [X.IsFirstQuadrant]

/-- The limit page of the first-quadrant spectral sequence on $`\mathbb{N} \times \mathbb{N}` at
$`(p, q)` is the graded piece $`gr^p H^{p+q}` of the filtered abutment. -/
noncomputable def spectralSequenceCohomologicalNatLimitPageIsoGr (pq : ℕ × ℕ) :
    letI := SpectralSequence.hasLimitPageAt_of_stabilisesAt _ pq _
      (X.stabilisesAt_spectralSequenceCohomologicalNat pq)
    (X.spectralSequence coreE₂CohomologicalNat).limitPage pq ≅
      (FilteredObject.gr (pq.1 : ℤ)).obj (X.filteredAbutment (pq.1 + pq.2)) :=
  (X.hasConvergenceBounds_of_isFirstQuadrant (pq.1 + pq.2)).limitPageIsoGrOfPageXIso pq
    ((pq.1 : ℤ), (pq.2 : ℤ)) rfl (by lia) (by lia) (by lia)
    (X.stabilisesAt_spectralSequenceCohomologicalNat pq)
    (X.spectralSequenceCohomologicalNatPageXIso _ _ pq)

/-- {name}`spectralSequenceCohomologicalNatLimitPageIsoGr` is the identification of the limit page
with page $`p + q + 2`, followed by the comparison of page objects
{name}`spectralSequenceCohomologicalNatPageXIso` and the canonical map from page $`p + q + 2` of the
spectral sequence on $`\mathbb{Z} \times \mathbb{Z}` to {lean}`X.EInfty`, identified with the graded
piece of the abutment. -/
lemma spectralSequenceCohomologicalNatLimitPageIsoGr_hom (pq : ℕ × ℕ) :
    letI := SpectralSequence.hasLimitPageAt_of_stabilisesAt _ pq _
      (X.stabilisesAt_spectralSequenceCohomologicalNat pq)
    (X.spectralSequenceCohomologicalNatLimitPageIsoGr pq).hom =
      ((X.spectralSequence coreE₂CohomologicalNat).limitPageIsoPageX pq _ _
        (X.stabilisesAt_spectralSequenceCohomologicalNat pq)).hom ≫
        (X.spectralSequenceCohomologicalNatPageXIso _ _ pq).hom ≫
        X.spectralSequencePageXToEInfty _ (by lia) ((pq.1 : ℤ), (pq.2 : ℤ)) (pq.1 + pq.2) rfl
          ((X.hasConvergenceBounds_of_isFirstQuadrant (pq.1 + pq.2)).isZero_H_add_one _
            (by lia)) ≫
        eqToHom (by simp) ≫ (X.EInftyIsoGr _ _).hom :=
  (X.hasConvergenceBounds_of_isFirstQuadrant (pq.1 + pq.2)).limitPageIsoGrOfPageXIso_hom pq
    ((pq.1 : ℤ), (pq.2 : ℤ)) rfl (by lia) (by lia) (by lia)
    (X.stabilisesAt_spectralSequenceCohomologicalNat pq)
    (X.spectralSequenceCohomologicalNatPageXIso _ _ pq)

/-- *Mathlib's first-quadrant spectral sequence converges strongly.* For a first-quadrant spectral
object {lean}`X`, the $`E_2` cohomological spectral sequence
{lean}`X.spectralSequence coreE₂CohomologicalNat` on $`\mathbb{N} \times \mathbb{N}` converges
strongly in every degree to the filtered abutment, with the assignment $`(p, q) \mapsto (p, p + q)`.
-/
noncomputable def strongConvergenceOfIsFirstQuadrant :
    (X.spectralSequence coreE₂CohomologicalNat).StrongConvergence
      (TauCeti.BidegreeAssignment.cohomologicalNat 2) Set.univ X.filteredAbutment :=
  SpectralSequence.WeakConvergence.toStrongConvergence
    { hasLimitPageAt pq _ := SpectralSequence.hasLimitPageAt_of_stabilisesAt _ pq _
        (X.stabilisesAt_spectralSequenceCohomologicalNat pq)
      comparison pq _ := X.spectralSequenceCohomologicalNatLimitPageIsoGr pq
      isZero_gr n _ p hp := by
        have h := X.hasConvergenceBounds_of_isFirstQuadrant n
        rcases lt_or_ge p 0 with hp₀ | hp₀
        · exact h.isZero_gr_filteredAbutment_of_le_sub (by lia)
        · refine h.isZero_gr_filteredAbutment_of_sub_lt (lt_min ?_ (by lia))
          by_contra! hpn
          exact hp ⟨(p.toNat, (n - p).toNat), by simp; lia⟩ }
    fun n _ ↦ (X.hasConvergenceBounds_of_isFirstQuadrant n).isFinite_filteredAbutment

@[simp]
lemma strongConvergenceOfIsFirstQuadrant_comparison (pq : ℕ × ℕ) :
    (X.strongConvergenceOfIsFirstQuadrant).comparison pq (Set.mem_univ _) =
      X.spectralSequenceCohomologicalNatLimitPageIsoGr pq := by
  unfold strongConvergenceOfIsFirstQuadrant
  rw [SpectralSequence.WeakConvergence.toWeakConvergence_toStrongConvergence]

/-- The filtration of the abutment of a first-quadrant spectral object is the whole abutment in
every step $`p \le 0`. -/
lemma filteredAbutment_step_eq_top_of_isFirstQuadrant (n : ℤ) {p : ℤ} (hp : p ≤ 0) :
    (X.filteredAbutment n).step (op p) = ⊤ := by
  rw [FilteredObject.step_eq_top_iff, filteredAbutment_stepι]
  exact (X.hasConvergenceBounds_of_isFirstQuadrant n).isIso_abutmentFiltrationι (by lia)

/-- The filtration of the abutment of a first-quadrant spectral object in degree {lean}`n` vanishes
in every step $`p > n`. -/
lemma filteredAbutment_step_eq_bot_of_isFirstQuadrant {n p : ℤ} (hp : n < p) :
    (X.filteredAbutment n).step (op p) = ⊥ := by
  rw [FilteredObject.step_eq_bot_iff]
  rcases lt_or_ge n 0 with hn | hn
  · exact IsZero.of_mono ((X.filteredAbutment n).stepι (op p))
      (X.isZero_abutment_of_isFirstQuadrant hn)
  · exact (X.hasConvergenceBounds_of_isFirstQuadrant n).isZero_abutmentFiltration (by lia)

end FirstQuadrant

section ThirdQuadrant

variable [X.IsThirdQuadrant]

/-- The limit page of the homological spectral sequence on $`\mathbb{N} \times \mathbb{N}` of a
third-quadrant spectral object at $`(p, q)` is the graded piece $`gr^{-p} H^{-p-q}` of the filtered
abutment. -/
noncomputable def spectralSequenceHomologicalNatLimitPageIsoGr (pq : ℕ × ℕ) :
    letI := SpectralSequence.hasLimitPageAt_of_stabilisesAt _ pq _
      (X.stabilisesAt_spectralSequenceHomologicalNat pq)
    (X.spectralSequence coreE₂HomologicalNat).limitPage pq ≅
      (FilteredObject.gr (-(pq.1 : ℤ))).obj (X.filteredAbutment (-pq.1 - pq.2)) :=
  (X.hasConvergenceBounds_of_isThirdQuadrant (-pq.1 - pq.2)).limitPageIsoGrOfPageXIso pq
    (-(pq.1 : ℤ), -(pq.2 : ℤ)) (by dsimp; lia) (by lia) (by lia) (by lia)
    (X.stabilisesAt_spectralSequenceHomologicalNat pq)
    (X.spectralSequenceHomologicalNatPageXIso _ _ pq)

/-- {name}`spectralSequenceHomologicalNatLimitPageIsoGr` is the identification of the limit page
with page $`p + q + 2`, followed by the comparison of page objects
{name}`spectralSequenceHomologicalNatPageXIso` and the canonical map from page $`p + q + 2` of the
spectral sequence on $`\mathbb{Z} \times \mathbb{Z}` to {lean}`X.EInfty`, identified with the graded
piece of the abutment. -/
lemma spectralSequenceHomologicalNatLimitPageIsoGr_hom (pq : ℕ × ℕ) :
    letI := SpectralSequence.hasLimitPageAt_of_stabilisesAt _ pq _
      (X.stabilisesAt_spectralSequenceHomologicalNat pq)
    (X.spectralSequenceHomologicalNatLimitPageIsoGr pq).hom =
      ((X.spectralSequence coreE₂HomologicalNat).limitPageIsoPageX pq _ _
        (X.stabilisesAt_spectralSequenceHomologicalNat pq)).hom ≫
        (X.spectralSequenceHomologicalNatPageXIso _ _ pq).hom ≫
        X.spectralSequencePageXToEInfty _ (by lia) (-(pq.1 : ℤ), -(pq.2 : ℤ)) (-pq.1 - pq.2)
          (by dsimp; lia)
          ((X.hasConvergenceBounds_of_isThirdQuadrant (-pq.1 - pq.2)).isZero_H_add_one _
            (by lia)) ≫
        eqToHom (by congr 1; lia) ≫ (X.EInftyIsoGr _ _).hom :=
  (X.hasConvergenceBounds_of_isThirdQuadrant (-pq.1 - pq.2)).limitPageIsoGrOfPageXIso_hom pq
    (-(pq.1 : ℤ), -(pq.2 : ℤ)) (by dsimp; lia) (by lia) (by lia) (by lia)
    (X.stabilisesAt_spectralSequenceHomologicalNat pq)
    (X.spectralSequenceHomologicalNatPageXIso _ _ pq)

/-- *Mathlib's first-quadrant homological spectral sequence converges strongly.* For a
third-quadrant spectral object {lean}`X`, the $`E_2` homological spectral sequence
{lean}`X.spectralSequence coreE₂HomologicalNat` on $`\mathbb{N} \times \mathbb{N}` converges
strongly in every cohomological degree to the filtered abutment, with the assignment
$`(p, q) \mapsto (-p, -p - q)`. -/
noncomputable def strongConvergenceOfIsThirdQuadrant :
    (X.spectralSequence coreE₂HomologicalNat).StrongConvergence
      (TauCeti.BidegreeAssignment.homologicalNat 2) Set.univ X.filteredAbutment :=
  SpectralSequence.WeakConvergence.toStrongConvergence
    { hasLimitPageAt pq _ := SpectralSequence.hasLimitPageAt_of_stabilisesAt _ pq _
        (X.stabilisesAt_spectralSequenceHomologicalNat pq)
      comparison pq _ := X.spectralSequenceHomologicalNatLimitPageIsoGr pq
      isZero_gr n _ p hp := by
        have h := X.hasConvergenceBounds_of_isThirdQuadrant n
        rcases lt_or_ge p n with hpn | hpn
        · exact h.isZero_gr_filteredAbutment_of_le_sub (by lia)
        · refine h.isZero_gr_filteredAbutment_of_sub_lt (lt_min ?_ (by lia))
          by_contra! hp₀
          exact hp ⟨((-p).toNat, (p - n).toNat), by simp; lia⟩ }
    fun n _ ↦ (X.hasConvergenceBounds_of_isThirdQuadrant n).isFinite_filteredAbutment

@[simp]
lemma strongConvergenceOfIsThirdQuadrant_comparison (pq : ℕ × ℕ) :
    (X.strongConvergenceOfIsThirdQuadrant).comparison pq (Set.mem_univ _) =
      X.spectralSequenceHomologicalNatLimitPageIsoGr pq := by
  unfold strongConvergenceOfIsThirdQuadrant
  rw [SpectralSequence.WeakConvergence.toWeakConvergence_toStrongConvergence]

end ThirdQuadrant

end CategoryTheory.Abelian.SpectralObject
