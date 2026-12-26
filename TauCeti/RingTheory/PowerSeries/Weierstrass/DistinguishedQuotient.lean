/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.WeierstrassPreparation
import TauCeti.RingTheory.Polynomial.Distinguished
import TauCeti.RingTheory.PowerSeries.Weierstrass.Charpoly
import scripts.DocRoles

set_option doc.verso true

/-!
# Nonzerodivisors on the quotient by a distinguished polynomial

Let $`A` be a ring complete for an ideal $`I` and $`g \in A[u]` a polynomial distinguished at $`I`.
By Weierstrass division, $`A[[u]] / (g) \simeq A[u] / (g)` is a free $`A`-module
({name}`PowerSeries.IsWeierstrassFactorizationAt.free_quotient`). Hence every nonzerodivisor of $`A`
stays a nonzerodivisor on $`A[[u]] / (g)`. The same holds for a weakly Eisenstein polynomial at $`I`
whose leading coefficient is a unit, since scaling it by the inverse of that unit makes it
distinguished without changing the ideal it generates. This is the transversality of prisms whose
ring is a power series ring, such as the Breuil–Kisin prism $`(W(k)[[u]], (E))` and the $`q`-de Rham
prism $`(\mathbb{Z}_p[[q - 1]], ([p]_q))` (Bhatt and Scholze, Example 2.20 and Example 3.3).

## Main results

* {forward}`Polynomial.IsDistinguishedAt.isLeftRegular_algebraMap_quotient_span_coe`:
  nonzerodivisors of $`A` stay nonzerodivisors on $`A[[u]] / (g)` for a distinguished polynomial
  $`g`.
* {forward}`Polynomial.IsWeaklyEisensteinAt.isLeftRegular_algebraMap_quotient_span_coe`: the same
  for a weakly Eisenstein polynomial whose leading coefficient is a unit.

## References

* B. Bhatt and P. Scholze, _Prisms and prismatic cohomology_, Ann. of Math. 196 (2022),
  Example 2.20 and Example 3.3.
-/

public section

open scoped PowerSeries

namespace Polynomial.IsDistinguishedAt

variable {A : Type*} [CommRing A] {I : Ideal A} [IsAdicComplete I A] {g : Polynomial A}

/-- *Nonzerodivisors of {lean}`A` stay nonzerodivisors on $`A[[u]] / (g)`* for a polynomial
{lean}`g` distinguished at an ideal {lean}`I` for which {lean}`A` is complete: by Weierstrass
division the quotient is $`A[u] / (g)`, a free {lean}`A`-module. -/
theorem isLeftRegular_algebraMap_quotient_span_coe (hg : g.IsDistinguishedAt I) {a : A}
    (ha : IsRegular a) :
    IsLeftRegular (algebraMap A (A⟦X⟧ ⧸ Ideal.span {(g : A⟦X⟧)}) a) := by
  have := hg.isWeierstrassFactorizationAt.free_quotient
  exact (isSMulRegular_algebraMap_iff (A⟦X⟧ ⧸ Ideal.span {(g : A⟦X⟧)})).mpr
    (Module.IsTorsionFree.isSMulRegular ha)

end Polynomial.IsDistinguishedAt

namespace Polynomial.IsWeaklyEisensteinAt

variable {A : Type*} [CommRing A] {I : Ideal A} [IsAdicComplete I A] {f : Polynomial A}

/-- *Nonzerodivisors of {lean}`A` stay nonzerodivisors on $`A[[u]] / (f)`* for a polynomial
{lean}`f` weakly Eisenstein at an ideal {lean}`I` for which {lean}`A` is complete, whose leading
coefficient is a unit: scaled by the inverse of that unit, {lean}`f` is distinguished at {lean}`I`
and generates the same ideal. -/
theorem isLeftRegular_algebraMap_quotient_span_coe (hf : f.IsWeaklyEisensteinAt I)
    (hu : IsUnit f.leadingCoeff) {a : A} (ha : IsRegular a) :
    IsLeftRegular (algebraMap A (A⟦X⟧ ⧸ Ideal.span {(f : A⟦X⟧)}) a) := by
  obtain ⟨u, hu⟩ := hu
  have hF := hf.isDistinguishedAt_C_mul (u := ↑u⁻¹) (by simp [← hu])
  have hspan : Ideal.span {((C (↑u⁻¹ : A) * f : Polynomial A) : A⟦X⟧)} =
      Ideal.span {(f : A⟦X⟧)} := by
    rw [coe_mul, coe_C, Ideal.span_singleton_mul_left_unit]
    exact (Units.isUnit _).map PowerSeries.C
  rw [← hspan]
  exact hF.isLeftRegular_algebraMap_quotient_span_coe ha

end Polynomial.IsWeaklyEisensteinAt
