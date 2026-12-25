/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Arakelov.HermitianVectorBundle
import Mathlib.RingTheory.Flat.TorsionFree
import scripts.DocRoles

set_option doc.verso true

/-!
# The Arakelov degree of a hermitian line bundle does not depend on the section

Let $`K` be a number field and $`L` a hermitian line bundle over
$`\operatorname{Spec} \mathcal{O} K`, that is a hermitian vector bundle of rank one. For a nonzero
section $`s` of $`L`, the expression
$`\log \#(L / \mathcal{O}_K \cdot s) - \sum_{\sigma} \log \|s\|_{\sigma}`
({name (full := TauCeti.HermitianVectorBundle.sectionDegree)}`HermitianVectorBundle.sectionDegree`)
does not depend on $`s`, so it is an invariant of the hermitian line bundle: its Arakelov degree.

Two nonzero sections of a line bundle are commensurable, $`a \cdot t = b \cdot s` for nonzero
integers $`a, b` of $`K`
({name (scope := "TauCeti.Algebra.Module.Torsion.GenericRankOne")}`Module.exists_smul_eq_smul_of_finrank_eq_one`).
Replacing $`s` by $`a \cdot s` multiplies the index $`\#(L / \mathcal{O}_K \cdot s)`, which is
finite
({name (scope := "TauCeti.Algebra.Module.Torsion.GenericRankOne")}`Module.finite_quotient_span_singleton_of_finrank_eq_one`),
by the absolute norm $`\#(\mathcal{O}_K / (a)) = |N(a)|`, and multiplies each $`\|s\|_{\sigma}` by
$`|\sigma(a)|`; since $`\prod_{\sigma} |\sigma(a)| = |N(a)|`, the two changes cancel. This is the
product formula for the element $`a`.

The expression is also invariant under isometries, so the degree descends to isometry classes of
hermitian line bundles.

## Main results

* {forward}`TauCeti.HermitianVectorBundle.sectionDegree_smul`: in a bundle of rank one, the degree
  computed with $`a \cdot s` equals the one computed with $`s`, for $`a \ne 0`.
* {forward}`TauCeti.HermitianVectorBundle.sectionDegree_eq_sectionDegree`: in a bundle of rank one,
  any two nonzero sections compute the same degree.
* {forward}`TauCeti.HermitianVectorBundle.Isometry.sectionDegree_apply`: isometries preserve the
  degree computed with corresponding sections.
* {forward}`TauCeti.HermitianVectorBundle.sectionDegree_trivial`: every nonzero section computes the
  degree $`0` of the trivial bundle $`\bar{\mathcal{O}}_K`.

## References

* P. Deligne, _Preuve des conjectures de Tate et de Shafarevitch_, Séminaire Bourbaki 616
  (1983/84), §1.1, p. 25.
* G. Faltings, _Endlichkeitssätze für abelsche Varietäten über Zahlkörpern_, Invent. Math. 73
  (1983), §3, p. 354.
* L. Szpiro, _Degrés, intersections, hauteurs_, Astérisque 127 (1985), §1.2, Proposition 1.1 and
  Corollaire, pp. 13–14.
-/

public section

open NumberField Module Submodule

namespace TauCeti.HermitianVectorBundle

variable {K : Type*} [Field K] [NumberField K] (E : HermitianVectorBundle K)

/-- *Independence of the multiple.* In a hermitian vector bundle of rank one, the degree computed
with $`a \cdot s` equals the one computed with {lean}`s`, for every nonzero integer {lean}`a` of
{lean}`K`: the index of the multiples of {lean}`s` grows by $`|N(a)|` and the norms of {lean}`s` by
$`|\sigma(a)|`, and $`\prod_{\sigma} |\sigma(a)| = |N(a)|`. -/
theorem sectionDegree_smul (hE : E.rank = 1) {a : 𝓞 K} (ha : a ≠ 0) (s : E) :
    E.sectionDegree (a • s) = E.sectionDegree s := by
  obtain rfl | hs := eq_or_ne s 0
  · rw [smul_zero]
  rw [sectionDegree_eq_sectionDegreeOfNorms, sectionDegree_eq_sectionDegreeOfNorms]
  exact sectionDegreeOfNorms_smul (E.rank_def ▸ hE) E.norm_smul hs
    (fun σ ↦ (E.norm_pos σ hs).ne') ha

/-- *Independence of the section.* In a hermitian vector bundle of rank one, any two nonzero
sections compute the same degree
$`\log \#(L / \mathcal{O}_K \cdot s) - \sum_{\sigma} \log \|s\|_{\sigma}`. This is the product
formula, and it makes this expression an invariant of the line bundle: its Arakelov degree. -/
theorem sectionDegree_eq_sectionDegree (hE : E.rank = 1) {s t : E} (hs : s ≠ 0) (ht : t ≠ 0) :
    E.sectionDegree s = E.sectionDegree t := by
  rw [sectionDegree_eq_sectionDegreeOfNorms, sectionDegree_eq_sectionDegreeOfNorms]
  exact sectionDegreeOfNorms_eq_of_finrank_eq_one (E.rank_def ▸ hE) E.norm_smul
    (fun σ _ hx ↦ (E.norm_pos σ hx).ne') hs ht

variable {E} {F : HermitianVectorBundle K}

/-- An isometry preserves the degree computed with corresponding sections: both the index of the
multiples of a section and its norms are preserved. -/
@[simp]
theorem Isometry.sectionDegree_apply (f : Isometry E F) (s : E) :
    F.sectionDegree (f.toLinearEquiv s) = E.sectionDegree s := by
  have hq : (span (𝓞 K) {f.toLinearEquiv s}).cardQuot = (span (𝓞 K) {s}).cardQuot := by
    rw [cardQuot_apply, cardQuot_apply]
    exact Nat.card_congr (Quotient.equiv _ _ f.toLinearEquiv (by simp [map_span])).toEquiv.symm
  simp only [sectionDegree_def, hq, Isometry.norm_apply]

/-- Every nonzero section computes the degree $`0` of the trivial bundle $`\bar{\mathcal{O}}_K`. -/
theorem sectionDegree_trivial {s : 𝓞 K} (hs : s ≠ 0) : (trivial K).sectionDegree s = 0 := by
  rw [sectionDegree_eq_sectionDegree _ rank_trivial hs one_ne_zero, sectionDegree_trivial_one]

end TauCeti.HermitianVectorBundle
