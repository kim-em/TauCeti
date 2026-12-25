/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Unramified.LocalizationAway
import scripts.DocRoles

set_option doc.verso true

/-!
# The trace inversion condition

For a number field $`F` and an integer $`\Delta`, the trace inversion condition
{forward}`TauCeti.TraceInversion`, applied to $`F` and $`\Delta`, asks that $`\Delta` is positive
and divisible by $`6` and by the discriminant $`\operatorname{discr}(F)`. The coefficient ring
attached to such a pair is $`R = \mathcal{O}_F[1/\Delta]`, a localization of the ring of integers
away from $`\Delta`.

This is the hypothesis under which Wagner realises the Habiro ring of $`R` relative to $`\mathbb{Z}`
through genuine fixed points of topological Hochschild homology over periodic complex K-theory. That
realisation needs an étale coefficient ring in which $`2` is invertible: divisibility by
$`\operatorname{discr}(F)` makes $`R` étale over $`\mathbb{Z}`, and divisibility by $`6` inverts
$`2` and $`3`. Positivity excludes $`\Delta = 0`, for which $`R` would be the zero ring. The
condition is on the chosen integer, not on the ring: for $`F = \mathbb{Q}(i)` the integers $`6` and
$`12` give the same ring $`\mathbb{Z}[i][1/6]`, but only $`12` is divisible by
$`\operatorname{discr}(F) = -4`.

## Main definitions and results

* {forward}`TauCeti.TraceInversion` applied to $`F` and $`\Delta`: $`0 < \Delta`,
  $`6 \mid \Delta` and $`\operatorname{discr}(F) \mid \Delta`.
* {forward}`TauCeti.TraceInversion.isUnit_two_three`: $`2` and $`3` are units in every localization
  of a ring away from $`\Delta`, in particular in $`\mathcal{O}_F[1/\Delta]`.
* {forward}`TauCeti.TraceInversion.finiteEtale`: $`\mathcal{O}_F[1/\Delta]` is finite étale over
  $`\mathbb{Z}[1/\Delta]`.
* {forward}`TauCeti.traceInversion_rat_iff`: for $`F = \mathbb{Q}` the condition reads
  $`0 < \Delta \land 6 \mid \Delta`.

The rank of $`\mathcal{O}_F[1/\Delta]` over $`\mathbb{Z}[1/\Delta]` is $`[F : \mathbb{Q}]`, by
{name}`NumberField.finrank_localizationLocalization`.

## References

* Ferdinand Wagner, _q-de Rham cohomology and topological Hochschild homology over ku_,
  arXiv:2510.06057v1, Theorem 5.63 and Corollary 6.15 (p. 86).
* Stavros Garoufalidis, Peter Scholze, Campbell Wheeler and Don Zagier,
  _The Habiro ring of a number field_, arXiv:2412.04241v2, Definition 1.1.
-/

public section

open NumberField

namespace TauCeti

/-- The *trace inversion condition* on a number field {lean}`F` and an integer {lean}`Δ`: {lean}`Δ`
is positive and divisible by $`6` and by the discriminant of {lean}`F`. Its coefficient ring
$`\mathcal{O}_F[1/\Delta]` is then finite étale over $`\mathbb{Z}[1/\Delta]`
({forward}`TraceInversion.finiteEtale`) and has $`2` and $`3` invertible
({forward}`TraceInversion.isUnit_two_three`). -/
@[mk_iff]
structure TraceInversion (F : Type*) [Field F] [NumberField F] (Δ : ℤ) : Prop where
  /-- The integer {lean}`Δ` is positive. -/
  pos : 0 < Δ
  /-- The integer {lean}`Δ` is divisible by $`6`. -/
  six_dvd : 6 ∣ Δ
  /-- The integer {lean}`Δ` is divisible by the discriminant of {lean}`F`. -/
  discr_dvd : discr F ∣ Δ

/-- For $`F = \mathbb{Q}` the discriminant condition is automatic, since {lean}`discr ℚ = 1`. -/
@[simp]
theorem traceInversion_rat_iff {Δ : ℤ} : TraceInversion ℚ Δ ↔ 0 < Δ ∧ 6 ∣ Δ := by
  simp [traceInversion_iff]

namespace TraceInversion

variable {F : Type*} [Field F] [NumberField F] {Δ : ℤ}

/-- An integer satisfying the trace inversion condition is nonzero. -/
theorem ne_zero (h : TraceInversion F Δ) : Δ ≠ 0 :=
  h.pos.ne'

/-- *$`2` and $`3` are units of the coefficient ring.* Under the trace inversion condition, $`2` and
$`3` are units in every localization {lean}`R` of a ring {lean}`𝒪` away from {lean}`Δ`; the case of
interest is $`\mathcal{O} = \mathcal{O} F` and $`R = \mathcal{O}_F[1/\Delta]`. -/
theorem isUnit_two_three (h : TraceInversion F Δ) {𝒪 R : Type*} [CommRing 𝒪] [CommRing R]
    [Algebra 𝒪 R] [IsLocalization.Away (algebraMap ℤ 𝒪 Δ) R] :
    IsUnit (2 : R) ∧ IsUnit (3 : R) := by
  have h6 : IsUnit (algebraMap 𝒪 R (algebraMap ℤ 𝒪 6)) :=
    IsLocalization.Away.isUnit_of_dvd _ (map_dvd _ h.six_dvd)
  rw [map_ofNat, map_ofNat, show (6 : R) = 2 * 3 by norm_num] at h6
  exact IsUnit.mul_iff.mp h6

/-- *The coefficient ring is finite étale over $`\mathbb{Z}[1/\Delta]`.* Under the trace inversion
condition, every localization {lean}`R` of the ring of integers {lean}`𝒪` of {lean}`F` away from
{lean}`Δ` is finite étale over every localization {lean}`A` of $`\mathbb{Z}` away from {lean}`Δ`. -/
theorem finiteEtale (h : TraceInversion F Δ) {𝒪 A R : Type*} [CommRing 𝒪] [Algebra 𝒪 F]
    [IsIntegralClosure 𝒪 ℤ F] [CommRing A] [Algebra ℤ A] [CommRing R] [Algebra 𝒪 R] [Algebra A R]
    [IsLocalization.Away Δ A] [IsLocalization.Away (algebraMap ℤ 𝒪 Δ) R] :
    Module.Finite A R ∧ Algebra.Etale A R := by
  refine ⟨?_, etale_localizationLocalization_of_discr_dvd F 𝒪 h.discr_dvd⟩
  -- There is only one `ℤ`-algebra structure on `A`; use the canonical one.
  obtain rfl : ‹Algebra ℤ A› = Ring.toIntAlgebra A := Subsingleton.elim _ _
  have := IsIntegralClosure.finite ℤ ℚ F 𝒪
  exact .of_isLocalization ℤ 𝒪 (.powers Δ)

end TraceInversion

end TauCeti
