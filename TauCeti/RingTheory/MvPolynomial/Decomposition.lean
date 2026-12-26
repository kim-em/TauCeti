/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.Algebra.DirectSum.Component
import scripts.DocRoles

set_option doc.verso true

/-!
# Projections onto the forms of a fixed degree

Mathlib's {name}`MvPolynomial.decomposition` decomposes a polynomial ring into its submodules of
forms of each degree. For this decomposition the projection {name}`TauCeti.homogeneousProj` onto the
forms of degree $`n`, followed by the inclusion, is Mathlib's homogeneous component
{name}`MvPolynomial.homogeneousComponent` $`n`.

These statements live in their own module rather than in
{module -checked}`TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic`: they need
{module}`TauCeti.Algebra.DirectSum.Component` imported publicly, whose
{name}`TauCeti.homogeneousComponent` would make the name
{name (full := MvPolynomial.homogeneousComponent)}`homogeneousComponent` ambiguous in the modules
downstream of that file that open both the namespace TauCeti and {name}`MvPolynomial`.

## Main results

* {forward}`MvPolynomial.coe_homogeneousProj_homogeneousSubmodule`: the projection of $`\varphi`
  onto the forms of degree $`n` is $`\operatorname{homogeneousComponent}(n, \varphi)`.
* {forward}`MvPolynomial.subtype_comp_homogeneousProj`: the same statement as an equality of linear
  maps.
-/

public section

namespace MvPolynomial

attribute [local instance] decomposition

variable {σ R : Type*} [CommSemiring R]

/-- The projection of {lean}`φ` onto the forms of degree {lean}`n` is the homogeneous component of
degree {lean}`n` of {lean}`φ`. -/
theorem coe_homogeneousProj_homogeneousSubmodule (n : ℕ) (φ : MvPolynomial σ R) :
    (TauCeti.homogeneousProj (homogeneousSubmodule σ R) n φ : MvPolynomial σ R) =
      homogeneousComponent n φ := by
  rw [TauCeti.homogeneousProj_apply, ← DirectSum.Decomposition.decompose'_eq,
    decomposition.decompose'_apply]

/-- The projection {name}`TauCeti.homogeneousProj` onto the forms of degree {lean}`n`, followed by
the inclusion, is the homogeneous component of degree {lean}`n`. -/
theorem subtype_comp_homogeneousProj (n : ℕ) :
    (homogeneousSubmodule σ R n).subtype ∘ₗ TauCeti.homogeneousProj (homogeneousSubmodule σ R) n =
      homogeneousComponent n :=
  LinearMap.ext fun φ ↦ by
    rw [LinearMap.comp_apply, Submodule.subtype_apply, coe_homogeneousProj_homogeneousSubmodule]

end MvPolynomial
