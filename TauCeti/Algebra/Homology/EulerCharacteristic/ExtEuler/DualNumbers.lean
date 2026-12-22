/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.EulerCharacteristic.ExtEuler.Basic
public import TauCeti.Algebra.Homology.Ext.DualNumbers
import scripts.DocRoles

set_option doc.verso true

/-!
# The dual numbers: $`\operatorname{Ext}`-finite but not $`\operatorname{Ext}`-bounded

Let $`k` be a field, let $`A = k[\varepsilon]` be the dual numbers
$`k[\varepsilon]/(\varepsilon^2)`, and let $`S = A/(\varepsilon)` be the residue field of $`A`,
viewed as an $`A`-module. Every {name (full := CategoryTheory.Abelian.Ext)}`Ext` group of the pair
$`(S, S)` is a one-dimensional $`k`-vector space ({name}`TauCeti.extDualNumberResidueEquiv`), so
{name}`TauCeti.IsExtFinite` holds while none of the groups vanishes and
{name}`TauCeti.IsExtBounded` fails: the alternating sum
$`\sum_n (-1)^n \dim_k \operatorname{Ext}^n(S, S)` is not a finite sum. This is the example that
separates the two halves of {name}`TauCeti.IsEulerAdmissible`. Since {name}`TauCeti.extEuler` takes
a proof of {name}`TauCeti.IsEulerAdmissible` as an argument, it cannot be instantiated for this pair
and exposes no totalised fallback value.

## Main results

* {forward}`TauCeti.not_isExtBounded_dualNumberResidue`: no degree bounds the
  {name (full := CategoryTheory.Abelian.Ext)}`Ext`-support of $`(S, S)`. This half needs only a
  nontrivial commutative ring of coefficients.
* {forward}`TauCeti.isExtFinite_dualNumberResidue`: every $`\operatorname{Ext}^n(S, S)` is a
  finite-dimensional $`k`-vector space.
* {forward}`TauCeti.not_isEulerAdmissible_dualNumberResidue`: the pair $`(S, S)` is not
  Euler-admissible.

## References

* Charles A. Weibel, _An Introduction to Homological Algebra_, Cambridge Studies in Advanced
  Mathematics 38, Cambridge University Press (1994), Section 2.5 and Chapter 4.
-/

open CategoryTheory CategoryTheory.Abelian

open scoped ModuleCat.Algebra

public section

namespace TauCeti

universe u

variable (k : Type u)

section Nontrivial

variable [CommRing k] [Nontrivial k]

/-- No degree is a vanishing bound for the $`\operatorname{Ext}` groups of
$`k[\varepsilon]/(\varepsilon)` against itself, because none of them vanishes. -/
theorem not_isExtBoundedBy_dualNumberResidue (N : ℕ) :
    ¬ IsExtBoundedBy.{u} (dualNumberResidue k) (dualNumberResidue k) N := by
  intro h
  have hsub : Subsingleton (Ext.{u} (dualNumberResidue k) (dualNumberResidue k) N) :=
    h.subsingleton (le_refl N)
  have : Subsingleton k := (extDualNumberResidueEquiv k N).symm.injective.subsingleton
  exact false_of_nontrivial_of_subsingleton k

/-- *The dual-numbers rejection.* $`\operatorname{Ext}^n(S, S)` never vanishes, so the pair
$`(S, S)` is not $`\operatorname{Ext}`-bounded. -/
theorem not_isExtBounded_dualNumberResidue :
    ¬ IsExtBounded.{u} (dualNumberResidue k) (dualNumberResidue k) := by
  rintro ⟨N, hN⟩
  exact not_isExtBoundedBy_dualNumberResidue k N hN

end Nontrivial

section Field

variable [Field k]

/-- Every $`\operatorname{Ext}` group of $`k[\varepsilon]/(\varepsilon)` against itself is a
finite-dimensional {lean}`k`-vector space. -/
theorem isExtFinite_dualNumberResidue :
    IsExtFinite.{u} k (dualNumberResidue k) (dualNumberResidue k) :=
  ⟨fun n => (extDualNumberResidueEquiv k n).symm.finiteDimensional⟩

/-- *The dual-numbers rejection.* The residue field $`S` of $`k[\varepsilon]` is not
Euler-admissible against itself: its $`\operatorname{Ext}` groups are all one-dimensional, so
$`\operatorname{Ext}`-finiteness holds ({name}`TauCeti.isExtFinite_dualNumberResidue`), but none of
them vanishes, so the alternating sum $`\sum_n (-1)^n \dim_k \operatorname{Ext}^n(S, S)` is not a
finite sum. Because {name}`TauCeti.extEuler` consumes a proof of {name}`TauCeti.IsEulerAdmissible`,
it cannot be instantiated for this pair and exposes no totalised fallback value. -/
theorem not_isEulerAdmissible_dualNumberResidue :
    ¬ IsEulerAdmissible.{u} k (dualNumberResidue k) (dualNumberResidue k) :=
  fun h => not_isExtBounded_dualNumberResidue k h.isExtBounded

end Field

end TauCeti
