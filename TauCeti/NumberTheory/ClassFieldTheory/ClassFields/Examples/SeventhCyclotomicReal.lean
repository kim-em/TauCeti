/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.RingClass.Field
public import TauCeti.NumberTheory.NumberField.Cyclotomic.SeventhCyclotomic.MaximalRealSubfield
import scripts.DocRoles

set_option doc.verso true

/-!
# The ring class field of the cubic field $`\mathbb{Q}(\zeta_7)^+`

Let $`L` be a seventh cyclotomic field over $`\mathbb{Q}` and let $`K = L^+` be its maximal real
subfield, classically $`\mathbb{Q}(\zeta_7 + \zeta_7^{-1})`, a cubic field of discriminant $`49`. It
has class number one ({name}`TauCeti.NumberField.classNumber_maximalRealSubfield_seven`), so the
ring class field of its maximal order, which is the Hilbert class field, is $`K` itself, and the
Picard group of the maximal order is trivial.

The ring class field $`\operatorname{ringClassField}(O)` is defined for an order $`O` in a number
field of any degree, and this is an example in degree three.

## Main results

* {forward}`TauCeti.ClassFieldTheory.ringClassField_maximalNumberFieldOrder_maximalRealSubfield_seven`:
  the ring class field of the maximal order of $`\mathbb{Q}(\zeta_7)^+` is $`\mathbb{Q}(\zeta_7)^+`.
* {forward}`TauCeti.ClassFieldTheory.subsingleton_pic_maximalNumberFieldOrder_maximalRealSubfield_seven`:
  the Picard group of that order is trivial.

## References

* G. S. Kopp and J. C. Lagarias, _Class Field Theory for Orders of Number Fields_, Theorem 1.1.
* L. C. Washington, _Introduction to Cyclotomic Fields_, Chapter 11 §1.
-/

public section

open NumberField TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.NumberFieldOrder

namespace TauCeti.ClassFieldTheory

variable (L : Type) [Field L] [NumberField L] [IsCyclotomicExtension {7} ℚ L]

/-- *The ring class field of the maximal order of $`\mathbb{Q}(\zeta_7)^+` is trivial.* The maximal
real subfield of a seventh cyclotomic field has class number one, so its ring class field at the
maximal order is the field itself. -/
theorem ringClassField_maximalNumberFieldOrder_maximalRealSubfield_seven :
    ringClassField (maximalNumberFieldOrder (maximalRealSubfield L)) = ⊥ := by
  rw [ringClassField_maximalNumberFieldOrder, hilbertClassField_eq_bot_iff]
  exact TauCeti.NumberField.classNumber_maximalRealSubfield_seven L

/-- *The maximal order of $`\mathbb{Q}(\zeta_7)^+` has trivial Picard group*, read through
ring-class reciprocity {name}`ringClassArtinEquiv`, the multiplicative isomorphism
$`\operatorname{Pic}(O) \simeq_{*} \operatorname{Gal}(\operatorname{ringClassField}(O) / K)`. -/
theorem subsingleton_pic_maximalNumberFieldOrder_maximalRealSubfield_seven :
    Subsingleton (Pic (maximalNumberFieldOrder (maximalRealSubfield L))) :=
  (ringClassField_eq_bot_iff _).1
    (ringClassField_maximalNumberFieldOrder_maximalRealSubfield_seven L)

end TauCeti.ClassFieldTheory
