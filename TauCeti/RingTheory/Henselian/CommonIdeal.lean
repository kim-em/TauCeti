/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Henselian
import TauCeti.RingTheory.Henselian.Ideal
import TauCeti.RingTheory.Henselian.NonUnitalSubring
import scripts.DocRoles

set_option doc.verso true

/-!
# Henselian pairs sharing an ideal

Whether a pair $`(A, I)` is henselian depends only on the ideal $`I` viewed as a non-unital ring,
not on the ambient ring $`A`. Precisely, if a ring map $`\varphi` from $`A` to $`A'` restricts to a
bijection from $`I` onto an ideal $`I'` of $`A'`, then $`(A, I)` is henselian if and only if
$`(A', I')` is ({forward}`RingHom.henselianRing_iff_of_bijOn`). One direction needs only that every
element of $`I'` is the image of an element of $`I` ({forward}`RingHom.henselianRing_of_surjOn`).

The main application compares a ring with a subring: if $`J` is an ideal of $`R'` contained in a
subring $`R`, then $`(R, J)` is henselian if and only if $`(R', J)` is
({forward}`Subring.henselianRing_comap_subtype_iff`). For instance, if $`\varpi \in R` and
$`\varpi^n R' \subseteq R`, as for two rings of definition of a Tate ring with pseudouniformizer
$`\varpi`, then $`\varpi^{n+1} R'` is such a common ideal, and since henselianity depends only on
the radical, $`(R, \varpi R)` is henselian if and only if $`(R', \varpi R')` is
({forward}`Subring.henselianRing_span_singleton_iff`).

The proof uses Gabber's criterion: $`(A, I)` is henselian exactly when $`I` lies in the Jacobson
radical and every polynomial $`X^n (X - 1) + a_n X^n + \cdots + a_0` with all $`a_i \in I` has a
root in $`1 + I`. Both conditions only involve elements of $`1 + I` and equations between elements
of $`I`; the two results are the cases of ideals of
{name}`RingHom.isHenselianNonunitalSubring_of_surjOn` and
{name}`RingHom.henselianRing_iff_isHenselianNonunitalSubring_of_bijOn`.

## Main results

* {forward}`RingHom.henselianRing_of_surjOn`: if every element of $`I'` is the image of an element
  of $`I` and $`(A, I)` is henselian, then so is $`(A', I')`.
* {forward}`RingHom.henselianRing_iff_of_bijOn`: if $`\varphi` restricts to a bijection $`I \to I'`,
  then $`(A, I)` is henselian if and only if $`(A', I')` is.
* {forward}`Subring.henselianRing_comap_subtype_iff`: an ideal of $`R'` contained in a subring $`R`
  is henselian in $`R` if and only if it is henselian in $`R'`.
* {forward}`Subring.henselianRing_span_singleton_iff`: if $`\varpi \in R` and
  $`\varpi^n R' \subseteq R`, then $`(R, \varpi R)` is henselian if and only if $`(R', \varpi R')`
  is.

## References

* O. Gabber, L. Ramero, _Almost ring theory_, arXiv v3, §5.1, Remark 5.1.9(ii).
* B. Bhatt, _Lecture notes for a class on perfectoid spaces_, proof of Lemma 7.2.3(3).
* [Stacks Project, Lemma 15.11.6](https://stacks.math.columbia.edu/tag/09XI), condition (5).
-/

public section

namespace RingHom

variable {A A' : Type*} [CommRing A] [CommRing A'] (φ : A →+* A') {I : Ideal A} {I' : Ideal A'}

/-- If every element of {lean}`I'` is the image under a ring map {lean}`φ` of an element of
{lean}`I`, and $`(A, I)` is henselian, then $`(A', I')` is henselian. Neither injectivity nor
surjectivity of {lean}`φ` is needed, and {lean}`φ` need not map {lean}`I` into {lean}`I'`. -/
theorem henselianRing_of_surjOn (hφ : Set.SurjOn φ I I') [HenselianRing A I] :
    HenselianRing A' I' := by
  -- The smaller ideal `K = I ∩ φ⁻¹(I')` is still henselian, and `φ` maps it onto `I'`.
  set K := I ⊓ I'.comap φ
  have : HenselianRing A K := Ideal.henselianRing_of_le inf_le_left
  refine I'.henselianRing_iff_isHenselianNonunitalSubring.2
    (φ.isHenselianNonunitalSubring_of_surjOn (I := K) ?_ ?_) <;>
    rw [NonUnitalSubring.ofClass_carrier]
  · exact fun _ hx ↦ Ideal.mem_comap.1 (Ideal.mem_inf.1 hx).2
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := hφ hy
    exact ⟨x, Ideal.mem_inf.2 ⟨hx, Ideal.mem_comap.2 hy⟩, rfl⟩

/-- *Henselian pairs depend only on the ideal.* If a ring map {lean}`φ : A →+* A'` restricts to a
bijection from {lean}`I` onto {lean}`I'`, then $`(A, I)` is henselian if and only if $`(A', I')` is.
-/
theorem henselianRing_iff_of_bijOn (hφ : Set.BijOn φ I I') :
    HenselianRing A I ↔ HenselianRing A' I' :=
  (φ.henselianRing_iff_isHenselianNonunitalSubring_of_bijOn
    (by rwa [NonUnitalSubring.ofClass_carrier])).trans
    I'.henselianRing_iff_isHenselianNonunitalSubring.symm

end RingHom

namespace Subring

variable {R' : Type*} [CommRing R'] (R : Subring R')

/-- *Henselian pairs and subrings.* If an ideal {lean}`J` of {lean}`R'` is contained in a subring
{lean}`R`, then $`(R, J)` is henselian if and only if $`(R', J)` is. -/
theorem henselianRing_comap_subtype_iff {J : Ideal R'} (hJ : (J : Set R') ⊆ R) :
    HenselianRing R (J.comap R.subtype) ↔ HenselianRing R' J :=
  R.subtype.henselianRing_iff_of_bijOn
    ⟨fun _ hx ↦ hx, R.subtype_injective.injOn, fun y hy ↦ ⟨⟨y, hJ hy⟩, hy, rfl⟩⟩

/-- *Henselian pairs along a principal ideal and subrings.* Let {lean}`R` be a subring of {lean}`R'`
and $`\varpi \in R` with $`\varpi^n R' \subseteq R`, for instance two rings of definition of a Tate
ring with pseudouniformizer {lean}`ϖ`. Then $`(R, \varpi R)` is henselian if and only if
$`(R', \varpi R')` is. -/
theorem henselianRing_span_singleton_iff (ϖ : R) {n : ℕ}
    (hn : ∀ x : R', (ϖ : R') ^ n * x ∈ R) :
    HenselianRing R (Ideal.span {ϖ}) ↔ HenselianRing R' (Ideal.span {(ϖ : R')}) := by
  -- `J = ϖⁿ⁺¹ R'` is an ideal of `R'` contained in `ϖ R`.
  set J : Ideal R' := Ideal.span {(ϖ : R') ^ (n + 1)}
  have hJ : ∀ y ∈ J, ∃ r ∈ Ideal.span {ϖ}, (r : R') = y := fun y hy ↦ by
    obtain ⟨x, rfl⟩ := Ideal.mem_span_singleton'.mp hy
    exact ⟨ϖ * ⟨_, hn x⟩, Ideal.mem_span_singleton'.mpr ⟨_, mul_comm _ _⟩,
      by simp only [coe_mul]; ring⟩
  -- In `R`, the ideal `J ∩ R` lies between `ϖⁿ⁺¹ R` and `ϖ R`, so it has the radical of `ϖ R`.
  have hradR : (J.comap R.subtype).radical = (Ideal.span {ϖ}).radical := by
    refine le_antisymm (Ideal.radical_mono fun r hr ↦ ?_) (Ideal.radical_le_radical_iff.mpr
      (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ⟨n + 1, by simp [J]⟩)))
    obtain ⟨s, hs, hsr⟩ := hJ _ hr
    rwa [← R.subtype_injective hsr]
  have hradR' : J.radical = (Ideal.span {(ϖ : R')}).radical := by
    rw [← Ideal.radical_pow (.span {(ϖ : R')}) n.succ_ne_zero, Ideal.span_singleton_pow]
  have hsub : (J : Set R') ⊆ R := fun y hy ↦ by
    obtain ⟨r, -, rfl⟩ := hJ y hy
    exact r.property
  -- Henselianity depends only on the radical.
  exact (Ideal.henselianRing_iff_of_radical_eq hradR).symm.trans
    ((R.henselianRing_comap_subtype_iff hsub).trans (Ideal.henselianRing_iff_of_radical_eq hradR'))

end Subring
