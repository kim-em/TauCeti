/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.SpectralSequence.Convergence.Hom
public import TauCeti.CategoryTheory.Filtration.Comparison
import scripts.DocRoles

set_option doc.verso true

/-!
# The comparison theorem for weakly converging spectral sequences

Let $`(f, h)` be a morphism of weakly converging spectral sequences in degrees $`I`, and let
$`n \in I`. If $`f` is an isomorphism on the limit page $`E_{\infty}` at every position of total
degree $`n`, then through the comparison isomorphisms $`\beta : E_{\infty} \cong gr`, the filtered
morphism $`h_n` is an isomorphism on every graded piece $`gr^p H^n`: at a position of total degree
$`n` and filtration degree $`p` it is $`\beta^{-1} \gg E_{\infty}(f) \gg \beta'`, and otherwise both
graded pieces vanish. When the filtrations of $`H^n` and $`H'^n` are finite, the five-lemma
induction makes $`h_n` an isomorphism. When they are exhaustive and complete, as for strongly
converging spectral sequences, $`h_n` is an isomorphism provided the category has exact sequential
colimits ({name}`CategoryTheory.FilteredObject.isIso_of_isIso_gr_of_isComplete`). Completeness
cannot be dropped: the inclusion $`\mathbb{Z} \longrightarrow \mathbb{Z}_{\mathcal{l}}` of
$`\mathcal{l}`-adically filtered abutments is an isomorphism on graded pieces. This applies in
particular when $`f` is an isomorphism at every position of some page $`s`, since then it is an
isomorphism on limit pages
({name}`CategoryTheory.SpectralSequence.Hom.isIso_limitPageMap_of_isIso_hom_f`).

## Main results

* {forward}`TauCeti.WeaklyConvergingSpectralSequence.Hom.isIso_gr_map_h_of_isIso_limitPageMap`,
  {forward}`TauCeti.WeaklyConvergingSpectralSequence.Hom.isIso_gr_map_h`: the induced morphism on
  every graded piece of the abutment in degree $`n \in I` is an isomorphism.
* {forward}`TauCeti.WeaklyConvergingSpectralSequence.Hom.isIso_h_of_isFinite_of_isIso_limitPageMap`,
  {forward}`TauCeti.WeaklyConvergingSpectralSequence.Hom.isIso_h_of_isFinite`: *the comparison
  theorem* for finite filtrations: $`h_n` is an isomorphism of filtered objects.
* {forward}`TauCeti.WeaklyConvergingSpectralSequence.Hom.isIso_h_of_isComplete_of_isIso_limitPageMap`,
  {forward}`TauCeti.WeaklyConvergingSpectralSequence.Hom.isIso_h_of_isComplete`: *the comparison
  theorem* for exhaustive and complete filtrations, over an abelian category with exact sequential
  colimits: $`h_n` is an isomorphism of filtered objects.

## References

* C. A. Weibel, _An Introduction to Homological Algebra_, Cambridge University Press, 1994,
  Theorem 5.2.12 (Comparison Theorem) and its proof.
-/

@[expose] public section

open CategoryTheory Limits

universe v u w

namespace TauCeti.WeaklyConvergingSpectralSequence

variable {C : Type u} [Category.{v} C] [Abelian C] {κ : Type w}
  {c : ℤ → ComplexShape κ} {r₀ : ℤ} {A : BidegreeAssignment c r₀} {I : Set ℤ}
  {X Y : WeaklyConvergingSpectralSequence C A I}

/-- A morphism of weakly converging spectral sequences which is an isomorphism on the limit page
at every position of total degree $`n \in I` is an isomorphism on the graded pieces $`gr^p H^n` of
the abutments. -/
theorem Hom.isIso_gr_map_h_of_isIso_limitPageMap (φ : X ⟶ Y) {n : ℤ} (hn : n ∈ I)
    (hE : ∀ pq (hpq : A.deg pq = n),
      letI := X.V.hasLimitPageAt pq (hpq ▸ hn)
      letI := Y.V.hasLimitPageAt pq (hpq ▸ hn)
      IsIso (φ.f.limitPageMap pq)) (p : ℤ) :
    IsIso ((FilteredObject.gr p).map (φ.h n)) := by
  by_cases hpn : ∃ pq, A.fil pq = p ∧ A.deg pq = n
  · obtain ⟨pq, rfl, rfl⟩ := hpn
    have := X.V.hasLimitPageAt pq hn
    have := Y.V.hasLimitPageAt pq hn
    have := hE pq rfl
    have hcomm : (FilteredObject.gr (A.fil pq)).map (φ.h (A.deg pq)) =
        (X.V.comparison pq hn).inv ≫ φ.f.limitPageMap pq ≫ (Y.V.comparison pq hn).hom := by
      rw [Iso.eq_inv_comp]
      exact (φ.comm pq hn).symm
    rw [hcomm]
    infer_instance
  · exact isIso_of_source_target_iso_zero _
      ((X.V.isZero_gr n hn p hpn).isoZero) ((Y.V.isZero_gr n hn p hpn).isoZero)

/-- A morphism of weakly converging spectral sequences which is an isomorphism at every position of
some page {lean}`s` is an isomorphism on the graded pieces $`gr^p H^n` of the abutments for every
$`n \in I`. -/
theorem Hom.isIso_gr_map_h (φ : X ⟶ Y) (s : ℤ) (hs : r₀ ≤ s)
    (h : ∀ pq, IsIso ((φ.f.hom s hs).f pq)) {n : ℤ} (hn : n ∈ I) (p : ℤ) :
    IsIso ((FilteredObject.gr p).map (φ.h n)) :=
  φ.isIso_gr_map_h_of_isIso_limitPageMap hn (fun pq hpq ↦
    letI := X.V.hasLimitPageAt pq (hpq ▸ hn)
    letI := Y.V.hasLimitPageAt pq (hpq ▸ hn)
    φ.f.isIso_limitPageMap_of_isIso_hom_f s hs h pq) p

/-- *The comparison theorem for finite filtrations*, from the limit page. Let $`(f, h)` be a
morphism of weakly converging spectral sequences in degrees {lean}`I`, let $`n \in I`, and let $`f`
be an isomorphism on the limit page at every position of total degree {lean}`n`. If the filtrations
of $`H^n` and $`H'^n` are finite, then $`h_n` is an isomorphism of filtered objects (Weibel, Theorem
5.2.12). -/
theorem Hom.isIso_h_of_isFinite_of_isIso_limitPageMap (φ : X ⟶ Y) {n : ℤ} (hn : n ∈ I)
    (hE : ∀ pq (hpq : A.deg pq = n),
      letI := X.V.hasLimitPageAt pq (hpq ▸ hn)
      letI := Y.V.hasLimitPageAt pq (hpq ▸ hn)
      IsIso (φ.f.limitPageMap pq))
    (hX : (X.H n).IsFinite) (hY : (Y.H n).IsFinite) : IsIso (φ.h n) :=
  FilteredObject.isIso_of_isIso_gr (φ.h n) hX hY (φ.isIso_gr_map_h_of_isIso_limitPageMap hn hE)

/-- *The comparison theorem for finite filtrations.* Let $`(f, h)` be a morphism of weakly
converging spectral sequences in degrees {lean}`I`, with $`f` an isomorphism at every position of
some page {lean}`s`. If $`n \in I` and the filtrations of $`H^n` and $`H'^n` are finite, then $`h_n`
is an isomorphism of filtered objects (Weibel, Theorem 5.2.12). -/
theorem Hom.isIso_h_of_isFinite (φ : X ⟶ Y) (s : ℤ) (hs : r₀ ≤ s)
    (h : ∀ pq, IsIso ((φ.f.hom s hs).f pq)) {n : ℤ} (hn : n ∈ I) (hX : (X.H n).IsFinite)
    (hY : (Y.H n).IsFinite) : IsIso (φ.h n) :=
  FilteredObject.isIso_of_isIso_gr (φ.h n) hX hY (φ.isIso_gr_map_h s hs h hn)

/-- *The comparison theorem for complete filtrations*, from the limit page. Let {lean}`C` have exact
sequential colimits, let $`(f, h)` be a morphism of weakly converging spectral sequences in degrees
{lean}`I`, let $`n \in I`, and let $`f` be an isomorphism on the limit page at every position of
total degree {lean}`n`. If the filtrations of $`H^n` and $`H'^n` are exhaustive and complete, as for
strongly converging spectral sequences, then $`h_n` is an isomorphism of filtered objects (Weibel,
Theorem 5.2.12). -/
theorem Hom.isIso_h_of_isComplete_of_isIso_limitPageMap [HasColimitsOfShape ℕ C]
    [HasExactColimitsOfShape ℕ C] (φ : X ⟶ Y) {n : ℤ} (hn : n ∈ I)
    (hE : ∀ pq (hpq : A.deg pq = n),
      letI := X.V.hasLimitPageAt pq (hpq ▸ hn)
      letI := Y.V.hasLimitPageAt pq (hpq ▸ hn)
      IsIso (φ.f.limitPageMap pq))
    (hX : (X.H n).IsExhaustive) (hY : (Y.H n).IsExhaustive) (hX' : (X.H n).IsComplete)
    (hY' : (Y.H n).IsComplete) : IsIso (φ.h n) :=
  FilteredObject.isIso_of_isIso_gr_of_isComplete (φ.h n) hX hY hX' hY'
    (φ.isIso_gr_map_h_of_isIso_limitPageMap hn hE)

/-- *The comparison theorem for complete filtrations.* Let {lean}`C` have exact sequential colimits,
and let $`(f, h)` be a morphism of weakly converging spectral sequences in degrees {lean}`I`, with
$`f` an isomorphism at every position of some page {lean}`s`. If $`n \in I` and the filtrations of
$`H^n` and $`H'^n` are exhaustive and complete, as for strongly converging spectral sequences, then
$`h_n` is an isomorphism of filtered objects (Weibel, Theorem 5.2.12). -/
theorem Hom.isIso_h_of_isComplete [HasColimitsOfShape ℕ C] [HasExactColimitsOfShape ℕ C]
    (φ : X ⟶ Y) (s : ℤ) (hs : r₀ ≤ s) (h : ∀ pq, IsIso ((φ.f.hom s hs).f pq)) {n : ℤ}
    (hn : n ∈ I) (hX : (X.H n).IsExhaustive) (hY : (Y.H n).IsExhaustive)
    (hX' : (X.H n).IsComplete) (hY' : (Y.H n).IsComplete) : IsIso (φ.h n) :=
  FilteredObject.isIso_of_isIso_gr_of_isComplete (φ.h n) hX hY hX' hY'
    (φ.isIso_gr_map_h s hs h hn)

end TauCeti.WeaklyConvergingSpectralSequence
