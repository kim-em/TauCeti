/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.PadicInt.Basic
public import TauCeti.RingTheory.DeltaRing.QDeRham
public import TauCeti.RingTheory.Prismatic.Orientation
public import TauCeti.RingTheory.PowerSeries.DerivedComplete
public import TauCeti.RingTheory.PowerSeries.QInteger
public import TauCeti.RingTheory.PowerSeries.Weierstrass.DistinguishedQuotient
import TauCeti.RingTheory.Polynomial.QInteger
import scripts.DocRoles

set_option doc.verso true

/-!
# The $`q`-de Rham prism

Write $`t` for the variable of $`\mathbb{Z}_p[[t]]` and $`q = 1 + t`. With the $`\delta`-structure
{name}`TauCeti.DeltaRing.qDeRham`, for which $`\varphi(q) = q^p`, the pair
$`(\mathbb{Z}_p[[q - 1]], ([p]_q))` is an oriented prism, the *$`q`-de Rham prism* (Bhatt and
Scholze, Example 2.20 (2); {forward}`TauCeti.Prism.qDeRham`), where
$`[p]_q = 1 + q + \cdots + q^{p - 1}`. The prism conditions:

* $`[p]_q` is distinguished ({name}`TauCeti.DeltaRing.isDistinguished_qInteger_qDeRham`);
* it is a nonzerodivisor, since $`\mathbb{Z}_p[[t]]` is a domain and its constant coefficient is
  $`p \ne 0` ({name}`TauCeti.isRegular_qInteger_one_add_X`);
* $`\mathbb{Z}_p[[t]]` is derived $`(p, [p]_q)`-complete
  ({name}`TauCeti.isDerivedComplete_powerSeries`), since $`\mathbb{Z}_p` is $`p`-adically complete
  and the constant coefficient of $`[p]_q` is $`p`.

The prism is transversal, hence bounded: as a polynomial in $`t`, $`[p]_q` is the image of the
Eisenstein polynomial $`\Phi_p(t + 1)` over $`\mathbb{Z}`, so it is distinguished at $`(p)`
({name}`TauCeti.isDistinguishedAt_qInteger_one_add_X`) and
{name}`Polynomial.IsDistinguishedAt.isLeftRegular_algebraMap_quotient_span_coe` applies.

For the same $`\delta`-structure, the ideal $`(q - 1)` does not give a prism: $`q - 1 = t` is not
distinguished, its constant coefficient being $`0`
({forward}`TauCeti.Prism.ideal_ne_span_X_qDeRham`).

## Main definitions

* {forward}`TauCeti.Prism.qDeRham`: the $`q`-de Rham prism $`(\mathbb{Z}_p[[q - 1]], ([p]_q))`.
* {forward}`TauCeti.Prism.Orientation.qDeRham`: its orientation $`[p]_q`.

## Main results

* {forward}`TauCeti.Prism.qDeRham_ideal`: the ideal of the $`q`-de Rham prism is $`([p]_q)`.
* {forward}`TauCeti.Prism.isTransversal_qDeRham`, {forward}`TauCeti.Prism.isBounded_qDeRham`: it is
  transversal, hence bounded.
* {forward}`TauCeti.Prism.ideal_ne_span_X_qDeRham`: no prism on $`\mathbb{Z}_p[[q - 1]]` for the
  $`\delta`-structure {name}`TauCeti.DeltaRing.qDeRham` has ideal $`(q - 1)`.

## References

* B. Bhatt and P. Scholze, _Prisms and prismatic cohomology_, Ann. of Math. 196 (2022),
  Example 2.20 (2) and Example 3.3.
-/

public section

noncomputable section

open scoped PowerSeries

namespace TauCeti

open DeltaRing

variable {p : ℕ} [hp : Fact p.Prime]

namespace Prism

variable (p) in
/-- *The $`q`-de Rham prism* $`(\mathbb{Z}_p[[q - 1]], ([p]_q))`, for the $`\delta`-structure
{name}`TauCeti.DeltaRing.qDeRham` with $`\varphi(q) = q^p` (Bhatt and Scholze, Example 2.20 (2)). -/
def qDeRham : letI := DeltaRing.qDeRham p; Prism p ℤ_[p]⟦X⟧ :=
  letI := DeltaRing.qDeRham p
  ofIsDistinguished (isRegular_qInteger_one_add_X (Nat.cast_ne_zero.mpr hp.out.ne_zero))
    isDistinguished_qInteger_qDeRham
    (by
      simpa only [map_natCast] using isDerivedComplete_powerSeries (p : ℤ_[p])
        (by rw [constantCoeff_qInteger_one_add_X]; exact Ideal.mem_span_singleton_self _))

/-- The ideal of the $`q`-de Rham prism is $`([p]_q)`. -/
@[simp]
theorem qDeRham_ideal :
    letI := DeltaRing.qDeRham p
    (qDeRham p).ideal = Ideal.span {QCrys.qInteger (1 + PowerSeries.X : ℤ_[p]⟦X⟧) p} :=
  letI := DeltaRing.qDeRham p
  ofIsDistinguished_ideal _ _ _

variable (p) in
/-- The orientation $`[p]_q` of the $`q`-de Rham prism. -/
def Orientation.qDeRham : letI := DeltaRing.qDeRham p; Orientation (Prism.qDeRham p) :=
  letI := DeltaRing.qDeRham p
  Orientation.ofIsDistinguished _ _ _

@[simp]
theorem Orientation.qDeRham_gen :
    letI := DeltaRing.qDeRham p
    (Orientation.qDeRham p).gen = QCrys.qInteger (1 + PowerSeries.X : ℤ_[p]⟦X⟧) p :=
  letI := DeltaRing.qDeRham p
  Orientation.ofIsDistinguished_gen _ _ _

/-- *The $`q`-de Rham prism is transversal*: {lean}`p` is a nonzerodivisor on
$`\mathbb{Z}_p[[q - 1]] / ([p]_q)`.
-/
theorem isTransversal_qDeRham : letI := DeltaRing.qDeRham p; (qDeRham p).IsTransversal := by
  let := DeltaRing.qDeRham p
  rw [isTransversal_iff, qDeRham_ideal,
    show QCrys.qInteger (1 + PowerSeries.X : ℤ_[p]⟦X⟧) p =
      ((QCrys.qInteger (1 + Polynomial.X) p : Polynomial ℤ_[p]) : ℤ_[p]⟦X⟧) by simp,
    ← map_natCast (algebraMap ℤ_[p] _)]
  exact (isDistinguishedAt_qInteger_one_add_X p
    (Ideal.mem_span_singleton_self _)).isLeftRegular_algebraMap_quotient_span_coe
    PadicInt.isRegular_natCast_p

/-- *The $`q`-de Rham prism is bounded.* -/
theorem isBounded_qDeRham : letI := DeltaRing.qDeRham p; (qDeRham p).IsBounded :=
  letI := DeltaRing.qDeRham p
  isTransversal_qDeRham.isBounded

/-- *For the $`q`-de Rham $`\delta`-structure, $`(q - 1)` is not the ideal of a prism*: for the
$`\delta`-structure {name}`TauCeti.DeltaRing.qDeRham` (with $`\varphi(q) = q^p`), $`q - 1 = t` is
not distinguished, its constant coefficient being $`0`, while the generator of an oriented prism is
distinguished. -/
theorem ideal_ne_span_X_qDeRham :
    letI := DeltaRing.qDeRham p
    ∀ P : Prism p ℤ_[p]⟦X⟧, P.ideal ≠ Ideal.span {PowerSeries.X} := fun P h ↦ by
  let := DeltaRing.qDeRham p
  have hd := (Orientation.mk (P := P) PowerSeries.X h).isDistinguished
  rw [isDistinguished_qDeRham_iff, PowerSeries.constantCoeff_X, isDistinguished_iff,
    delta_zero] at hd
  exact not_isUnit_zero hd

end Prism

end TauCeti
